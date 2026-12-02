import Mathlib
import ExactMinCut.Model.Programs.KKTNode11

/-!
# Compacted-list KKT node, part 16: list-based selection and output stages

The stages of `KKTNode14` keep the Borůvka selection and the node output as flag arrays over all
`m` edge identifiers, so zeroing and unioning them costs `O(m)` per node. This file replaces them
by passes whose cost is linear in the **node's own list length**:

* `flagProg L F v rc`: for each of the `c = reg rc` triples of the list at `L`, store `v` at
  `F + id`. `flagProg_triple`: the memory becomes `setMem S0.mem F v (listAt S0.mem L c)` (the old
  memory with exactly the listed flags set to `v`), at cost `44c + 8`. With `v = 1` it sets the
  forest flags the light filter reads from the inner output list; with `v = 0` it clears exactly
  the flags it set, so no `O(m)` clearing pass is needed.
* `appProg B O ra rb`: append the `cb = reg rb` triples of the list at `B` to the list of length
  `ca = reg ra` at `O` (run-time offset). `appProg_triple`: the list at `O` of length `ca + cb` is
  the concatenation, at cost `O(cb)`. This is the union of the Borůvka selection and the inner
  output as lists (`idSet_append`).
* `selList`: the Borůvka selection as a list. The keep pass of `KKTNode7` keeps the node's
  triples whose identifier flag is set, then `flagProg` clears exactly those flags
  (`selList_triple`), at cost `O(M)`.
* The leaf outputs the empty list (`leaf_triple`), at constant cost.
-/

namespace ExactMinCut.Model.Programs.KKTNode16

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Model.Programs.KKTNode
open ExactMinCut.Model.Programs.KKTFull (eval_bin eval_load eval_const)
open ExactMinCut.Model.Programs.KKTMachine (Disj)
open Classical

noncomputable section

/-! ### Setting flags indexed by a list -/

/-- The memory with the flags `F + id` of every triple of `l` set to `v`. -/
def setMem (mem : ℕ → ℕ) (F v : ℕ) (l : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ :=
  if ∃ t ∈ l, F + t.2.2 = x then v else mem x

lemma setMem_nil (mem : ℕ → ℕ) (F v : ℕ) : setMem mem F v [] = mem := by
  funext x; simp [setMem]

lemma setMem_snoc (mem : ℕ → ℕ) (F v : ℕ) (l : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) :
    setMem mem F v (l ++ [t]) = Function.update (setMem mem F v l) (F + t.2.2) v := by
  funext x
  by_cases hx : x = F + t.2.2
  · subst hx; simp [setMem]
  · rw [Function.update_of_ne hx]
    simp only [setMem, List.mem_append, List.mem_singleton]
    congr 1
    apply propext
    constructor
    · rintro ⟨t', h1 | h1, h2⟩
      · exact ⟨t', h1, h2⟩
      · subst h1; exact absurd h2.symm hx
    · rintro ⟨t', h1, h2⟩; exact ⟨t', Or.inl h1, h2⟩

lemma setMem_of_mem {mem : ℕ → ℕ} {F v : ℕ} {l : List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ l) : setMem mem F v l (F + t.2.2) = v := by
  unfold setMem
  split_ifs with h
  · rfl
  · exact absurd ⟨t, ht, rfl⟩ h

lemma setMem_of_not {mem : ℕ → ℕ} {F v : ℕ} {l : List (ℕ × ℕ × ℕ)} {x : ℕ}
    (hx : ∀ t ∈ l, F + t.2.2 ≠ x) : setMem mem F v l x = mem x := by
  unfold setMem
  split_ifs with h
  · obtain ⟨t, ht, h'⟩ := h; exact absurd h' (hx t ht)
  · rfl

lemma mem_listAt {mem : ℕ → ℕ} {L c : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ listAt mem L c) :
    ∃ i < c, t = entry mem L i := by
  unfold listAt at ht
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 ht
  exact ⟨i, i.2, hi.symm⟩

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Read the identifier of triple `reg 240`, set its flag, advance. -/
def flagBody (L F v : ℕ) : Stmt :=
  .seq (.assign 241 (.load (aT L 240 2)))
    (.seq (.store (.bin .add (.const F) (.reg 241)) (.const v))
      (.assign 240 (.bin .add (.reg 240) (.const 1))))

/-- **Set the flags of a list.** For each of the `reg rc` triples of the list at `L`, store `v`
at `F + id`. -/
def flagProg (L F v rc : ℕ) : Stmt :=
  .seq (.assign 240 (.const 0)) (.loop (.bin .lt (.reg 240) (.reg rc)) (flagBody L F v))

/-- The invariant after `j` steps. -/
def FI (L F v rc c : ℕ) (S0 : State) (j : ℕ) (st : State) : Prop :=
  st.regs 240 = j ∧ st.regs rc = c ∧ j ≤ c ∧
    st.mem = setMem S0.mem F v (listAt S0.mem L j) ∧ st.rmem = S0.rmem ∧ st.pos = S0.pos ∧
    ∀ r, r ≠ 240 → r ≠ 241 → st.regs r = S0.regs r

/-- The list stays readable: no flag address of the list falls inside the list. -/
def FlagsAway (mem : ℕ → ℕ) (L F c : ℕ) : Prop :=
  ∀ i < c, F + (entry mem L i).2.2 < L ∨ L + 3 * c ≤ F + (entry mem L i).2.2

theorem flagBody_T {L F v rc c : ℕ} {S0 : State} (hrc : rc ≠ 240 ∧ rc ≠ 241)
    (hL : L + 3 * c + 3 < 2 ^ w) (hv : v < 2 ^ w)
    (hF : ∀ i < c, F + (entry S0.mem L i).2.2 < 2 ^ w) (hFL : FlagsAway S0.mem L F c)
    (j : ℕ) (hj : j < c) :
    Triple w p ω (FI L F v rc c S0 j) (flagBody L F v)
      (fun o st => o = .normal ∧ FI L F v rc c S0 (j + 1) st) 40 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨g240, grc, gjc, gmem, grm, gpos, gregs⟩ := hst
  -- the list is still intact
  have rd : ∀ t ≤ 2, st.mem (ad L j t) = S0.mem (ad L j t) := by
    intro t ht
    rw [gmem]
    refine setMem_of_not fun t' ht' heq => ?_
    obtain ⟨i, hi, rfl⟩ := mem_listAt ht'
    have := hFL i (by omega)
    simp only [ad] at heq; omega
  set idj := S0.mem (ad L j 2) with hidj
  have hentry : (entry S0.mem L j).2.2 = idj := by simp [entry, idj]
  have hFj : F + idj < 2 ^ w := hentry ▸ hF j hj
  set s1 : State := { st with regs := Function.update st.regs 241 idj } with hs1
  set s2 : State := { s1 with mem := Function.update s1.mem (F + idj) v,
                              touched := s1.touch (F + idj) } with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 240 (j + 1) } with hs3
  have e1 : (Expr.load (aT L 240 2)).eval w st = some idj := by
    rw [eval_load st (aT_ev st g240 (by norm_num) (by omega))]
    simp [rd 2 (by norm_num), idj]
  have e2 : (Expr.bin .add (.const F) (.reg 241)).eval w s1 = some (F + idj) := by
    have hF0 : F < 2 ^ w := by omega
    have hi0 : idj < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs1, hF0, hFj]
  have e2v : (Expr.const v).eval w s1 = some v := eval_const s1 hv
  have e3 : (Expr.bin .add (.reg 240) (.const 1)).eval w s2 = some (j + 1) := by
    have h1 : (1 : ℕ) < 2 ^ w := by omega
    have hj1 : j + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs2, hs1, g240, h1, hj1]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign e1)
    (CCLin.T_seq (CCLin.T_store e2 e2v) (CCLin.T_fin (CCLin.T_assign e3) ?_))) ?_
  · refine ⟨rfl, by simp, by simp [hrc.1, hrc.2, grc], by omega, ?_,
      by simp [grm], by simp [gpos], ?_⟩
    · show s3.mem = _
      rw [listAt_succ, setMem_snoc, hentry, ← gmem]
    · intro r h0 h1
      simp [h0, h1, gregs r h0 h1]
  · simp [Expr.size, aT]

/-- **Setting the flags of a list.** From `S0` with the list length `c` in register `rc`, the
memory ends as `setMem S0.mem F v (listAt S0.mem L c)`: exactly the flags of the listed
identifiers are set to `v`. Real memory, the stream position and every register other than 240,
241 are unchanged; the cost is linear in `c`. -/
theorem flagProg_triple {L F v rc c : ℕ} (S0 : State) (hrc : rc ≠ 240 ∧ rc ≠ 241)
    (h_rc : S0.regs rc = c) (hL : L + 3 * c + 3 < 2 ^ w) (hv : v < 2 ^ w)
    (hF : ∀ i < c, F + (entry S0.mem L i).2.2 < 2 ^ w) (hFL : FlagsAway S0.mem L F c) :
    Triple w p ω (· = S0) (flagProg L F v rc)
      (fun o st => o = .normal ∧ st.mem = setMem S0.mem F v (listAt S0.mem L c) ∧
        st.rmem = S0.rmem ∧ st.pos = S0.pos ∧
        ∀ r, r ≠ 240 → r ≠ 241 → st.regs r = S0.regs r)
      (c * 44 + 8) := by
  have hw1 : 1 < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  set S1 : State := { st with regs := Function.update st.regs 240 0 } with hS1
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := FI L F v rc c st) (r := 240)
    (rb := rc) (N := c) (body := flagBody L F v) (b := 40) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => flagBody_T hrc hL hv hF hFL j hj)
  have h0 : FI L F v rc c st 0 S1 := by
    refine ⟨by simp [hS1], by simp [hS1, hrc.1, h_rc], by omega, ?_, by simp [hS1],
      by simp [hS1], ?_⟩
    · simp [hS1, listAt_zero, setMem_nil]
    · intro r h0 _; simp [hS1, h0]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (triple_conseq hl (fun x hx => hx ▸ h0) (fun o x ⟨ho, hJ⟩ => ⟨ho, hJ.2.2.2.1, hJ.2.2.2.2.1,
      hJ.2.2.2.2.2.1, hJ.2.2.2.2.2.2⟩) le_rfl)) ?_
  simp [Expr.size]; omega

/-! ### Appending a list at a run-time offset -/

/-- Copy triple `reg 242` of the list at `B` to slot `reg 243` of the list at `O`, advance both. -/
def appBody (B O : ℕ) : Stmt :=
  .seq (.assign 244 (.load (aT B 242 0))) (.seq (.store (aT O 243 0) (.reg 244))
  (.seq (.assign 244 (.load (aT B 242 1))) (.seq (.store (aT O 243 1) (.reg 244))
  (.seq (.assign 244 (.load (aT B 242 2))) (.seq (.store (aT O 243 2) (.reg 244))
  (.seq (.assign 242 (.bin .add (.reg 242) (.const 1)))
    (.assign 243 (.bin .add (.reg 243) (.const 1)))))))))

/-- **Append** the `reg rb` triples of the list at `B` after the `reg ra` triples at `O`. -/
def appProg (B O ra rb : ℕ) : Stmt :=
  .seq (.assign 242 (.const 0)) (.seq (.assign 243 (.reg ra))
    (.loop (.bin .lt (.reg 242) (.reg rb)) (appBody B O)))

/-- The invariant after `j` copied triples. -/
def AI (B O rb ca cb : ℕ) (S0 : State) (j : ℕ) (st : State) : Prop :=
  st.regs 242 = j ∧ st.regs rb = cb ∧ st.regs 243 = ca + j ∧ j ≤ cb ∧
    listAt st.mem O (ca + j) = listAt S0.mem O ca ++ listAt S0.mem B j ∧
    (∀ x, (x < O + 3 * ca ∨ O + 3 * (ca + cb) ≤ x) → st.mem x = S0.mem x) ∧
    st.rmem = S0.rmem ∧ st.pos = S0.pos ∧
    ∀ r, r ≠ 242 → r ≠ 243 → r ≠ 244 → st.regs r = S0.regs r

theorem appBody_T {B O rb ca cb : ℕ} {S0 : State} (hrb : rb ≠ 242 ∧ rb ≠ 243 ∧ rb ≠ 244)
    (hB : B + 3 * cb + 3 < 2 ^ w) (hO : O + 3 * (ca + cb) + 3 < 2 ^ w)
    (dBO : Disj B (3 * cb) (O + 3 * ca) (3 * cb)) (j : ℕ) (hj : j < cb) :
    Triple w p ω (AI B O rb ca cb S0 j) (appBody B O)
      (fun o st => o = .normal ∧ AI B O rb ca cb S0 (j + 1) st) 120 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨g242, grb, g243, gjc, glist, gF, grm, gpos, gregs⟩ := hst
  unfold Disj at dBO
  have rd : ∀ t ≤ 2, st.mem (ad B j t) = S0.mem (ad B j t) := fun t ht =>
    gF _ (by simp only [ad]; omega)
  set a0 := S0.mem (ad B j 0) with ha0
  set a1 := S0.mem (ad B j 1) with ha1
  set a2 := S0.mem (ad B j 2) with ha2
  set o0 := ad O (ca + j) 0 with ho0
  set o1 := ad O (ca + j) 1 with ho1
  set o2 := ad O (ca + j) 2 with ho2
  have hbB : B + 3 * j + 3 < 2 ^ w := by omega
  have hbO : O + 3 * (ca + j) + 3 < 2 ^ w := by nlinarith
  -- the output slots avoid the input list
  have nB : ∀ t ≤ 2, ∀ t' ≤ 2, ad O (ca + j) t ≠ ad B j t' := by
    intro t ht t' ht'; simp only [ad]; omega
  set s1 : State := { st with regs := Function.update st.regs 244 a0 } with hs1
  set s2 : State := { s1 with mem := Function.update s1.mem o0 a0, touched := s1.touch o0 }
    with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 244 a1 } with hs3
  set s4 : State := { s3 with mem := Function.update s3.mem o1 a1, touched := s3.touch o1 }
    with hs4
  set s5 : State := { s4 with regs := Function.update s4.regs 244 a2 } with hs5
  set s6 : State := { s5 with mem := Function.update s5.mem o2 a2, touched := s5.touch o2 }
    with hs6
  set s7 : State := { s6 with regs := Function.update s6.regs 242 (j + 1) } with hs7
  set s8 : State := { s7 with regs := Function.update s7.regs 243 (ca + j + 1) } with hs8
  have e1 : (Expr.load (aT B 242 0)).eval w st = some a0 := by
    rw [eval_load st (aT_ev st g242 (by norm_num) hbB)]; simp [rd 0 (by norm_num), a0]
  have f1 : (aT O 243 0).eval w s1 = some o0 := aT_ev s1 (by simp [hs1, g243]) (by norm_num) hbO
  have v1 : (Expr.reg 244).eval w s1 = some a0 := by simp [Expr.eval, hs1]
  have n10 : ad B j 1 ≠ o0 := by simp only [ho0, ad]; omega
  have n20 : ad B j 2 ≠ o0 := by simp only [ho0, ad]; omega
  have n21 : ad B j 2 ≠ o1 := by simp only [ho1, ad]; omega
  have e2 : (Expr.load (aT B 242 1)).eval w s2 = some a1 := by
    rw [eval_load s2 (aT_ev s2 (by simp [hs2, hs1, g242]) (by norm_num) hbB)]
    simp only [hs2, hs1]
    rw [Function.update_of_ne n10, rd 1 (by norm_num)]
  have f2 : (aT O 243 1).eval w s3 = some o1 :=
    aT_ev s3 (by simp [hs3, hs2, hs1, g243]) (by norm_num) hbO
  have v2 : (Expr.reg 244).eval w s3 = some a1 := by simp [Expr.eval, hs3]
  have e3 : (Expr.load (aT B 242 2)).eval w s4 = some a2 := by
    rw [eval_load s4 (aT_ev s4 (by simp [hs4, hs3, hs2, hs1, g242]) (by norm_num) hbB)]
    simp only [hs4, hs3, hs2, hs1]
    rw [Function.update_of_ne n21, Function.update_of_ne n20, rd 2 (by norm_num)]
  have f3 : (aT O 243 2).eval w s5 = some o2 :=
    aT_ev s5 (by simp [hs5, hs4, hs3, hs2, hs1, g243]) (by norm_num) hbO
  have v3 : (Expr.reg 244).eval w s5 = some a2 := by simp [Expr.eval, hs5]
  have h1w : (1 : ℕ) < 2 ^ w := by omega
  have e4 : (Expr.bin .add (.reg 242) (.const 1)).eval w s6 = some (j + 1) := by
    have : j + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs6, hs5, hs4, hs3, hs2, hs1, g242, this, h1w]
  have e5 : (Expr.bin .add (.reg 243) (.const 1)).eval w s7 = some (ca + j + 1) := by
    have : ca + j + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs7, hs6, hs5, hs4, hs3, hs2, hs1, g243, this, h1w]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign e1) (CCLin.T_seq (CCLin.T_store f1 v1)
    (CCLin.T_seq (CCLin.T_assign e2) (CCLin.T_seq (CCLin.T_store f2 v2)
    (CCLin.T_seq (CCLin.T_assign e3) (CCLin.T_seq (CCLin.T_store f3 v3)
    (CCLin.T_seq (CCLin.T_assign e4) (CCLin.T_fin (CCLin.T_assign e5) ?_)))))))) ?_
  · have mem8 : s8.mem = Function.update (Function.update (Function.update st.mem o0 a0) o1 a1)
        o2 a2 := by simp [hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
    have d01 : o0 ≠ o1 := by simp [ho0, ho1, ad]
    have d02 : o0 ≠ o2 := by simp [ho0, ho2, ad]
    have d12 : o1 ≠ o2 := by simp [ho1, ho2, ad]
    have far : ∀ x, x ≠ o0 → x ≠ o1 → x ≠ o2 → s8.mem x = st.mem x := by
      intro x h0 h1 h2
      rw [mem8, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h0]
    have pre_eq : listAt s8.mem O (ca + j) = listAt st.mem O (ca + j) :=
      listAt_congr fun i hi t ht => far _ (by simp [ho0, ad]; omega) (by simp [ho1, ad]; omega)
        (by simp [ho2, ad]; omega)
    have ent : entry s8.mem O (ca + j) = (a0, a1, a2) := by
      simp only [entry]
      rw [show ad O (ca + j) 0 = o0 from rfl, show ad O (ca + j) 1 = o1 from rfl,
        show ad O (ca + j) 2 = o2 from rfl, mem8, Function.update_of_ne d02,
        Function.update_of_ne d01, Function.update_self, Function.update_of_ne d12,
        Function.update_self, Function.update_self]
    have entB : entry S0.mem B j = (a0, a1, a2) := rfl
    refine ⟨rfl, by simp, by simp [hrb.1, hrb.2.1, hrb.2.2, grb], by simp; omega, by omega, ?_,
      ?_, by simp [grm], by simp [gpos], ?_⟩
    · rw [show ca + (j + 1) = (ca + j) + 1 by ring, listAt_succ, pre_eq, glist, ent,
        listAt_succ, entB, List.append_assoc]
    · intro x hx
      rw [far x (by simp [ho0, ad]; omega) (by simp [ho1, ad]; omega)
        (by simp [ho2, ad]; omega)]
      exact gF x hx
    · intro r h2 h3 h4
      simp [h2, h3, h4, gregs r h2 h3 h4]
  · simp [Expr.size, aT]

/-- **Appending at a run-time offset.** From `S0` with `ca` in register `ra` and `cb` in register
`rb`, the list at `O` of length `ca + cb` ends as the old first `ca` triples followed by the `cb`
triples of the list at `B`; register 243 holds `ca + cb`. Memory outside the appended slots, real
memory, the stream position and every register other than 242–244 are unchanged. -/
theorem appProg_triple {B O ra rb ca cb : ℕ} (S0 : State) (hra : ra ≠ 242)
    (hrb : rb ≠ 242 ∧ rb ≠ 243 ∧ rb ≠ 244) (h_ra : S0.regs ra = ca) (h_rb : S0.regs rb = cb)
    (hB : B + 3 * cb + 3 < 2 ^ w) (hO : O + 3 * (ca + cb) + 3 < 2 ^ w)
    (dBO : Disj B (3 * cb) (O + 3 * ca) (3 * cb)) :
    Triple w p ω (· = S0) (appProg B O ra rb)
      (fun o st => o = .normal ∧ st.regs 243 = ca + cb ∧
        listAt st.mem O (ca + cb) = listAt S0.mem O ca ++ listAt S0.mem B cb ∧
        (∀ x, (x < O + 3 * ca ∨ O + 3 * (ca + cb) ≤ x) → st.mem x = S0.mem x) ∧
        st.rmem = S0.rmem ∧ st.pos = S0.pos ∧
        ∀ r, r ≠ 242 → r ≠ 243 → r ≠ 244 → st.regs r = S0.regs r)
      (cb * 124 + 12) := by
  have hw1 : 1 < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  have cca : ca < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  set S1 : State := { st with regs := Function.update st.regs 242 0 } with hS1
  set S2 : State := { S1 with regs := Function.update S1.regs 243 ca } with hS2
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := AI B O rb ca cb st) (r := 242)
    (rb := rb) (N := cb) (body := appBody B O) (b := 120) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => appBody_T hrb hB hO dBO j hj)
  have h0 : AI B O rb ca cb st 0 S2 := by
    refine ⟨by simp [hS2, hS1], by simp [hS2, hS1, hrb.1, hrb.2.1, h_rb], by simp [hS2],
      by omega, by simp [hS2, hS1, listAt_zero], fun x _ => by simp [hS2, hS1],
      by simp [hS2, hS1], by simp [hS2, hS1], ?_⟩
    intro r h2 h3 _; simp [hS2, hS1, h2, h3]
  have eA : (Expr.reg ra).eval w S1 = some ca := by simp [Expr.eval, hS1, hra, h_ra]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign eA)
    (triple_conseq hl (fun x hx => hx ▸ h0) (fun o x ⟨ho, hJ⟩ => ⟨ho, by rw [hJ.2.2.1],
      hJ.2.2.2.2.1, hJ.2.2.2.2.2.1, hJ.2.2.2.2.2.2.1, hJ.2.2.2.2.2.2.2.1,
      hJ.2.2.2.2.2.2.2.2⟩) le_rfl))) ?_
  simp [Expr.size]; omega

/-! ### Identifier sets of lists -/

lemma idSet_append {m : ℕ} (l1 l2 : List (ℕ × ℕ × ℕ)) :
    idSet m (l1 ++ l2) = idSet m l1 ∪ idSet m l2 := by
  ext e
  simp only [idSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    List.mem_append]
  constructor
  · rintro ⟨t, h | h, h'⟩
    · exact Or.inl ⟨t, h, h'⟩
    · exact Or.inr ⟨t, h, h'⟩
  · rintro (⟨t, h, h'⟩ | ⟨t, h, h'⟩)
    · exact ⟨t, Or.inl h, h'⟩
    · exact ⟨t, Or.inr h, h'⟩

/-! ### The Borůvka selection as a list -/

/-- The node triples whose identifier flag at `FL` is set, in order. -/
def selOf (mem : ℕ → ℕ) (L FL M : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range M).filterMap (fun j =>
    if kbOf mem L FL 56 j = 1 then some (entry mem L j) else none)

lemma mem_selOf {mem : ℕ → ℕ} {L FL M : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ selOf mem L FL M) :
    ∃ j < M, t = entry mem L j ∧ kbOf mem L FL 56 j = 1 := by
  unfold selOf at ht
  obtain ⟨j, hj, hjt⟩ := List.mem_filterMap.1 ht
  split_ifs at hjt with h
  · exact ⟨j, List.mem_range.1 hj, (Option.some.inj hjt).symm, h⟩

lemma length_listAt (mem : ℕ → ℕ) (O c : ℕ) : (listAt mem O c).length = c := by
  simp [listAt]

/-- The selection pass: keep the flagged node triples, then clear exactly their flags. -/
def selList (L FL O M : ℕ) : Stmt := .seq (keepList L FL 56 O M) (flagProg O FL 0 57)

/-- **The Borůvka selection as a list, in time `O(M)`.** From `S0` holding the node list at `L`
(length `M`) and 0/1 identifier flags at `FL`, `selList` writes at `O` the list of the flagged
node triples (its length in register 57), then clears exactly their flags. Memory outside the
output slots and those flags, real memory and the stream position are unchanged. -/
theorem selList_triple {L FL O M : ℕ} (S0 : State)
    (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M))
    (hK : ∀ j < M, FL + keyOf S0.mem L 56 j < 2 ^ w)
    (hKO : ∀ j < M, FL + keyOf S0.mem L 56 j < O ∨ O + 3 * M ≤ FL + keyOf S0.mem L 56 j)
    (h01 : ∀ j < M, kbOf S0.mem L FL 56 j ≤ 1) :
    Triple w p ω (· = S0) (selList L FL O M)
      (fun o st => o = .normal ∧ listAt st.mem O (st.regs 57) = selOf S0.mem L FL M ∧
        (∀ t ∈ selOf S0.mem L FL M, st.mem (FL + t.2.2) = 0) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → (∀ t ∈ selOf S0.mem L FL M, FL + t.2.2 ≠ x) →
          st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧ st.pos = S0.pos)
      (M * 148 + 29) := by
  have hkeep := keepList_triple (w := w) (p := p) (ω := ω) (L := L) (K := FL) (r := 56) (O := O)
    (M := M) S0 (Or.inr rfl) hO hL dLO hK hKO h01
  -- facts about the selected triples
  have key2 : ∀ j, keyOf S0.mem L 56 j = (entry S0.mem L j).2.2 := fun j => by
    simp [keyOf, entry]
  have selF : ∀ t ∈ selOf S0.mem L FL M, FL + t.2.2 < 2 ^ w ∧
      (FL + t.2.2 < O ∨ O + 3 * M ≤ FL + t.2.2) := by
    intro t ht
    obtain ⟨j, hj, rfl, _⟩ := mem_selOf ht
    rw [← key2]; exact ⟨hK j hj, hKO j hj⟩
  have hlen : (selOf S0.mem L FL M).length ≤ M := by
    unfold selOf
    simpa using List.length_filterMap_le _ (List.range M)
  refine triple_cost_mono (triple_seq (B₂ := M * 44 + 8) hkeep
    (Boruvka.lift fun st ⟨hl, hF, hR, hp⟩ => ?_)) ?_
  · set c := st.regs 57 with hc
    have hl' : listAt st.mem O c = selOf S0.mem L FL M := hl
    have hcM : c ≤ M := by
      have := congrArg List.length hl'; rw [length_listAt] at this; omega
    have mem_c : ∀ i < c, entry st.mem O i ∈ selOf S0.mem L FL M := fun i hi =>
      hl' ▸ entry_mem_listAt hi
    have hFw : ∀ i < c, FL + (entry st.mem O i).2.2 < 2 ^ w := fun i hi =>
      (selF _ (mem_c i hi)).1
    have hFA : FlagsAway st.mem O FL c := fun i hi => by
      rcases (selF _ (mem_c i hi)).2 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hf := flagProg_triple (w := w) (p := p) (ω := ω) (L := O) (F := FL) (v := 0) (rc := 57)
      (c := c) st (by decide) rfl (by omega) (by omega) hFw hFA
    refine triple_conseq hf (fun _ h => h) (fun o st' ⟨ho, hm, hr, hp', hreg⟩ => ?_)
      (by nlinarith)
    have h57 : st'.regs 57 = c := by rw [hreg 57 (by decide) (by decide)]
    -- the output list survives the flag stores
    have keepO : ∀ i < c, ∀ t ≤ 2, st'.mem (ad O i t) = st.mem (ad O i t) := by
      intro i hi t ht
      rw [hm]
      refine setMem_of_not fun t' ht' heq => ?_
      obtain ⟨i', hi', rfl⟩ := mem_listAt ht'
      rcases hFA i' hi' with h | h <;> simp only [ad] at heq <;> omega
    have hlist : listAt st'.mem O c = listAt st.mem O c := listAt_congr keepO
    refine ⟨ho, by rw [h57, hlist, hl'], ?_, ?_, by rw [hr, hR], by rw [hp', hp]⟩
    · intro t ht
      rw [hm]
      exact setMem_of_mem (hl' ▸ ht)
    · intro x hx hnf
      rw [hm, setMem_of_not (fun t' ht' => hnf t' (hl' ▸ ht')), hF x hx]
  · omega

/-! ### The leaf: the empty output list -/

/-- The leaf writes the empty list: its length register `r` becomes `0`. -/
def leafS (r : ℕ) : Stmt := .assign r (.const 0)

theorem leafS_triple {r O : ℕ} (S0 : State) (hw : 0 < 2 ^ w) :
    Triple w p ω (· = S0) (leafS r)
      (fun o st => o = .normal ∧ listAt st.mem O (st.regs r) = [] ∧ st.mem = S0.mem ∧
        st.rmem = S0.rmem ∧ st.pos = S0.pos ∧ ∀ r', r' ≠ r → st.regs r' = S0.regs r')
      2 :=
  triple_conseq (CCLin.T_assign (r := r) (v := 0) (by simp [Expr.eval, hw])) (fun _ h => h)
    (fun o st ⟨ho, hst⟩ => by
      subst hst
      refine ⟨ho, by simp [listAt_zero], rfl, rfl, rfl, fun r' h => by simp [h]⟩)
    (by simp [Expr.size])

end

end ExactMinCut.Model.Programs.KKTNode16

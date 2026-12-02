import Mathlib
import ExactMinCut.Section10.LevelChain

/-!
# The level table chain, part 2: gathering the initial-tree edges

`LevelTables.tauProg` writes the denominator `2^{R_f} c_f` of every initial-tree edge `f` at real
address `TD + f` (indexed by edge), while `LevelTables2.sortProg` expects a *compacted* list: the
tree edges' identifiers at `IA + x` and their denominators at `DA + x` for `x < k`, where `k` is
the number of tree edges. `gatherProg` bridges the two.

## Mathematics

* `trs fl j`: the list of `f < j` whose flag `fl f` is nonzero, in increasing order.
  `trs_succ` (one more edge), `mem_trs` (membership), `trs_sorted` (strictly increasing),
  `trs_nodup`, `length_trs_le`.

## The machine program (`gatherProg`), verified

One loop over `f < m`: read the flag at `TF + f`; if it is nonzero, store `f` at `IA + k`, copy the
real value at `TD + f` to `DA + k`, and increment `k`.

`gather_run`: for every bit stream it halts with register `116 = |trs fl m|` and, for every
`x < |trs fl m|`, `mem (IA + x) = (trs fl m)[x]` and `rmem (DA + x) = rmem₀ (TD + (trs fl m)[x])`;
word memory outside `[IA, IA + m)`, real memory outside `[DA, DA + m)` and the stream position
are unchanged; only registers `110`, `116`, `117` change; cost `≤ 50 m + 4`.

`gather_sortInput` restates the result in exactly the shape of `LevelTables2.sortProg_sorted`'s
input hypotheses (`hrm`, `hmem` with `d x = rmem₀ (TD + idf x)` and `idf x = (trs fl m)[x]`).

## Not done

`frontA` composes tree times, gather and sort. The composition of the rest of the chain (tie groups,
group-end store, merge, tree tables, slot means) under one global layout, and the end-to-end theorem
establishing `TabInE` and `SlotIn`, are not proved here.
-/

namespace ExactMinCut.Section10.LevelChain2

open ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram

noncomputable section

/-! ## The list of tree edges -/

section Lists

/-- The tree edges among `0, …, j−1` (nonzero flag), increasing. -/
def trs (fl : ℕ → ℕ) (j : ℕ) : List ℕ := (List.range j).filter (fun f => fl f ≠ 0)

lemma trs_zero (fl : ℕ → ℕ) : trs fl 0 = [] := rfl

lemma trs_succ (fl : ℕ → ℕ) (j : ℕ) :
    trs fl (j + 1) = if fl j = 0 then trs fl j else trs fl j ++ [j] := by
  unfold trs
  rw [List.range_succ, List.filter_append]
  by_cases h : fl j = 0 <;> simp [h]

lemma mem_trs {fl : ℕ → ℕ} {j f : ℕ} : f ∈ trs fl j ↔ f < j ∧ fl f ≠ 0 := by
  simp [trs, List.mem_filter, List.mem_range]

lemma trs_sorted (fl : ℕ → ℕ) (j : ℕ) : (trs fl j).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_range)

lemma trs_nodup (fl : ℕ → ℕ) (j : ℕ) : (trs fl j).Nodup :=
  (trs_sorted fl j).imp (fun h => ne_of_lt h)

lemma length_trs_le (fl : ℕ → ℕ) (j : ℕ) : (trs fl j).length ≤ j := by
  unfold trs
  exact (List.length_filter_le _ _).trans (by simp)

lemma getD_append_of_lt {l : List ℕ} {a x : ℕ} (hx : x < l.length) :
    (l ++ [a]).getD x 0 = l.getD x 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hx,
    List.getElem_append_left hx]

lemma getD_append_length {l : List ℕ} {a : ℕ} : (l ++ [a]).getD l.length 0 = a := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

lemma getD_trs_lt {fl : ℕ → ℕ} {j x : ℕ} (hx : x < (trs fl j).length) :
    (trs fl j).getD x 0 < j := by
  rw [List.getD_eq_getElem _ _ hx]
  exact (mem_trs.1 (List.getElem_mem hx)).1

end Lists

/-! ## The gathering pass -/

section Prog

variable {w : ℕ} {p : Program}

/-- One edge. Registers: `110 = f`, `111 = m`, `112 = TF` (flags), `113 = TD` (real base of the
denominators by edge), `114 = IA` (output identifiers), `115 = DA` (real base of the output
denominators), `116 = k` (count), `117` (flag). -/
def gatherBody : Stmt :=
  .seq (.assign 117 (.load (.bin .add (.reg 112) (.reg 110)))) <|
  .seq (.cond (.reg 117)
    (.seq (.store (.bin .add (.reg 114) (.reg 116)) (.reg 110)) <|
     .seq (.rstore (.bin .add (.reg 115) (.reg 116)) (.load (.bin .add (.reg 113) (.reg 110)))) <|
     .assign 116 (.bin .add (.reg 116) (.const 1)))
    .nop) <|
  .assign 110 (.bin .add (.reg 110) (.const 1))

/-- The guard `f < m`. -/
def gatherGuard : Expr := .bin .lt (.reg 110) (.reg 111)

/-- **The gathering pass.** -/
def gatherProg : Stmt := .loop gatherGuard gatherBody

/-- **The gathering pass, run.** -/
theorem gather_run (hw : 1 ≤ w) {ω : ℕ → Bool} {m TF TD IA DA : ℕ} {fl : ℕ → ℕ} {dd : ℕ → ℝ}
    (hTF : TF + m < 2 ^ w) (hTD : TD + m < 2 ^ w) (hIA : IA + m < 2 ^ w) (hDA : DA + m < 2 ^ w)
    (hIT : ∀ x f, x < m → f < m → IA + x ≠ TF + f)
    (hDT : ∀ x f, x < m → f < m → DA + x ≠ TD + f) :
    ∀ (n j : ℕ) (st : State), j + n = m → st.regs 110 = j → st.regs 111 = m →
      st.regs 112 = TF → st.regs 113 = TD → st.regs 114 = IA → st.regs 115 = DA →
      st.regs 116 = (trs fl j).length →
      (∀ f, f < m → st.mem (TF + f) = fl f) → (∀ f, f < m → st.rmem (TD + f) = dd f) →
      (∀ x, x < (trs fl j).length → st.mem (IA + x) = (trs fl j).getD x 0 ∧
        st.rmem (DA + x) = dd ((trs fl j).getD x 0)) →
      ∃ st' cst, Run w p gatherProg st ω st' cst ∧
        st'.regs 116 = (trs fl m).length ∧
        (∀ x, x < (trs fl m).length → st'.mem (IA + x) = (trs fl m).getD x 0 ∧
          st'.rmem (DA + x) = dd ((trs fl m).getD x 0)) ∧
        (∀ a, (∀ x, x < m → a ≠ IA + x) → st'.mem a = st.mem a) ∧
        (∀ a, (∀ x, x < m → a ≠ DA + x) → st'.rmem a = st.rmem a) ∧
        (∀ r, r ≠ 110 → r ≠ 116 → r ≠ 117 → st'.regs r = st.regs r) ∧
        st'.pos = st.pos ∧ cst ≤ 50 * n + 4 := by
  have h1 := pow_pos_one hw
  intro n
  induction n with
  | zero =>
    intro j st hjn h110 h111 _ _ _ _ h116 _ _ hin
    have hjm : j = m := by omega
    subst hjm
    have hg : gatherGuard.eval w st = some 0 := by
      simp [gatherGuard, Expr.eval, BinOp.eval, h110, h111, (show (0 : ℕ) < 2 ^ w by omega)]
    refine ⟨st, _, Run.loop_exit hg, h116, hin, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ _ => rfl, rfl, ?_⟩
    simp [gatherGuard, Expr.size]
  | succ n ih =>
    intro j st hjn h110 h111 h112 h113 h114 h115 h116 hfl hdd hin
    have hjm : j < m := by omega
    have hlen : (trs fl j).length ≤ j := length_trs_le fl j
    -- 1. flag
    set u1 : State := { st with regs := Function.update st.regs 117 (fl j) } with hu1
    have q1 : Run w p (.assign 117 (.load (.bin .add (.reg 112) (.reg 110)))) st ω u1 5 := by
      have := Run.assign (w := w) (p := p) (r := 117) (ω := ω) (st := st)
        (e := .load (.bin .add (.reg 112) (.reg 110))) (v := fl j)
        (by simp [Expr.eval, BinOp.eval, h112, h110, show TF + j < 2 ^ w by omega, hfl j hjm])
      simpa [Expr.size] using this
    have he : (Expr.reg 117).eval w u1 = some (fl j) := by simp [Expr.eval, u1]
    -- 2. the conditional
    obtain ⟨u5, c5, q5, hu5reg116, hu5reg, hu5pos, hmem5, hrm5, hin5, hc5⟩ :
        ∃ u5 c5, Run w p (.cond (.reg 117)
          (.seq (.store (.bin .add (.reg 114) (.reg 116)) (.reg 110)) <|
           .seq (.rstore (.bin .add (.reg 115) (.reg 116))
              (.load (.bin .add (.reg 113) (.reg 110)))) <|
           .assign 116 (.bin .add (.reg 116) (.const 1))) .nop) u1 ω u5 c5 ∧
        u5.regs 116 = (trs fl (j + 1)).length ∧
        (∀ r, r ≠ 116 → r ≠ 117 → u5.regs r = st.regs r) ∧ u5.pos = st.pos ∧
        (∀ a, a ≠ IA + (trs fl j).length → u5.mem a = st.mem a) ∧
        (∀ a, a ≠ DA + (trs fl j).length → u5.rmem a = st.rmem a) ∧
        (∀ x, x < (trs fl (j + 1)).length → u5.mem (IA + x) = (trs fl (j + 1)).getD x 0 ∧
          u5.rmem (DA + x) = dd ((trs fl (j + 1)).getD x 0)) ∧
        c5 ≤ 25 := by
      by_cases hz : fl j = 0
      · have qn : Run w p .nop u1 ω u1 1 := ⟨1, by simp [exec]⟩
        have hts : trs fl (j + 1) = trs fl j := by rw [trs_succ]; simp [hz]
        refine ⟨u1, _, Run.cond he (by simp only [hz, ↓reduceIte]; exact qn), ?_,
          fun r h a => by simp [u1, Function.update_of_ne a], rfl, fun _ _ => rfl, fun _ _ => rfl,
          ?_, ?_⟩
        · simp [u1, h116, hts]
        · rw [hts]; exact hin
        · simp [Expr.size]
      · have hts : trs fl (j + 1) = trs fl j ++ [j] := by rw [trs_succ]; simp [hz]
        set k := (trs fl j).length with hk
        have hkm : k < m := by omega
        -- store id
        set u2 : State := { u1 with mem := Function.update u1.mem (IA + k) j,
                                    touched := u1.touch (IA + k) } with hu2
        have q2 : Run w p (.store (.bin .add (.reg 114) (.reg 116)) (.reg 110)) u1 ω u2 5 := by
          have := Run.store (w := w) (p := p) (ω := ω) (st := u1)
            (a := .bin .add (.reg 114) (.reg 116)) (e := .reg 110) (x := IA + k) (v := j)
            (by simp [Expr.eval, BinOp.eval, u1, h114, h116, show IA + k < 2 ^ w by omega])
            (by simp [Expr.eval, u1, h110])
          simpa [Expr.size] using this
        -- store denominator
        set u3 : State := { u2 with rmem := Function.update u2.rmem (DA + k) (dd j),
                                    touched := u2.touch (DA + k) } with hu3
        have q3 : Run w p (.rstore (.bin .add (.reg 115) (.reg 116))
            (.load (.bin .add (.reg 113) (.reg 110)))) u2 ω u3 8 := by
          have := ExactMinCut.Section10.LevelInputs.run_rstore (w := w) (p := p) (ω := ω)
            (st := u2) (a := .bin .add (.reg 115) (.reg 116))
            (e := .load (.bin .add (.reg 113) (.reg 110))) (x := DA + k) (v := dd j)
            (by simp [Expr.eval, BinOp.eval, u2, u1, h115, h116, show DA + k < 2 ^ w by omega])
            (by simp [RExpr.eval, Expr.eval, BinOp.eval, u2, u1, h113, h110,
                  show TD + j < 2 ^ w by omega, hdd j hjm])
          simpa [Expr.size, RExpr.size] using this
        -- k := k + 1
        set u4 : State := { u3 with regs := Function.update u3.regs 116 (k + 1) } with hu4
        have q4 : Run w p (.assign 116 (.bin .add (.reg 116) (.const 1))) u3 ω u4 4 := by
          have := Run.assign (w := w) (p := p) (r := 116) (ω := ω) (st := u3)
            (e := .bin .add (.reg 116) (.const 1)) (v := k + 1)
            (by simp [Expr.eval, BinOp.eval, u3, u2, u1, h116, h1,
                  show k + 1 < 2 ^ w by omega])
          simpa [Expr.size] using this
        refine ⟨u4, _, Run.cond he (by simp only [hz, ↓reduceIte]; exact q2.seq (q3.seq q4)),
          ?_, fun r h a => ?_, rfl, fun a ha => ?_, fun a ha => ?_, fun x hx => ?_, ?_⟩
        · simp [u4, hts, hk]
        · simp [u4, u3, u2, u1, Function.update_of_ne h, Function.update_of_ne a]
        · simp [u4, u3, u2, u1, Function.update_of_ne ha]
        · simp [u4, u3, u2, u1, Function.update_of_ne ha]
        · rw [hts] at hx ⊢
          simp only [List.length_append, List.length_singleton] at hx
          rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx' | hx'
          · rw [getD_append_of_lt hx']
            obtain ⟨e1, e2⟩ := hin x hx'
            have hne : IA + x ≠ IA + k := by omega
            have hne' : DA + x ≠ DA + k := by omega
            refine ⟨?_, ?_⟩
            · simp [u4, u3, u2, u1, Function.update_of_ne hne, e1]
            · simp [u4, u3, u2, Function.update_of_ne hne', u1, e2]
          · subst hx'
            rw [getD_append_length]
            simp [u4, u3, u2, u1, hk]
        · simp [Expr.size]
    -- 3. f := f + 1
    set u6 : State := { u5 with regs := Function.update u5.regs 110 (j + 1) } with hu6
    have q6 : Run w p (.assign 110 (.bin .add (.reg 110) (.const 1))) u5 ω u6 4 := by
      have := Run.assign (w := w) (p := p) (r := 110) (ω := ω) (st := u5)
        (e := .bin .add (.reg 110) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, hu5reg 110 (by norm_num) (by norm_num), h110, h1,
              show j + 1 < 2 ^ w by omega])
      simpa [Expr.size] using this
    have rb : Run w p gatherBody st ω u6 (5 + (c5 + 4 + 1) + 1) := q1.seq (q5.seq q6)
    have hgo : gatherGuard.eval w st = some 1 := by
      simp [gatherGuard, Expr.eval, BinOp.eval, h110, h111, hjm, h1]
    have g : ∀ r, r ≠ 110 → r ≠ 116 → r ≠ 117 → u6.regs r = st.regs r := fun r a b c => by
      simp only [u6, Function.update_of_ne a]; exact hu5reg r b c
    have hlen' : (trs fl j).length < m := by omega
    obtain ⟨st', c', hr', h116', hout', hm', hrm', hreg', hp', hc'⟩ :=
      ih (j + 1) u6 (by omega) (by simp [u6])
        (by rw [g 111 (by norm_num) (by norm_num) (by norm_num), h111])
        (by rw [g 112 (by norm_num) (by norm_num) (by norm_num), h112])
        (by rw [g 113 (by norm_num) (by norm_num) (by norm_num), h113])
        (by rw [g 114 (by norm_num) (by norm_num) (by norm_num), h114])
        (by rw [g 115 (by norm_num) (by norm_num) (by norm_num), h115])
        (by simp only [u6]; rw [Function.update_of_ne (by norm_num)]; exact hu5reg116)
        (fun f hf => by
          simp only [u6]
          rw [hmem5 _ (hIT _ f hlen' hf).symm, hfl f hf])
        (fun f hf => by
          simp only [u6]
          rw [hrm5 _ (hDT _ f hlen' hf).symm, hdd f hf])
        (fun x hx => by simp only [u6]; exact hin5 x hx)
    refine ⟨st', _, Run.loop_iter hgo one_ne_zero rb hr', h116', hout', fun a ha => ?_,
      fun a ha => ?_, fun r a b c => ?_, by rw [hp']; simp [u6, hu5pos], ?_⟩
    · rw [hm' a ha]; simp only [u6]; exact hmem5 a (ha _ hlen')
    · rw [hrm' a ha]; simp only [u6]; exact hrm5 a (ha _ hlen')
    · rw [hreg' r a b c, g r a b c]
    · simp only [gatherGuard, Expr.size] at hc' ⊢
      omega

/-- **The gathering pass in `sortProg`'s input shape.** From `f = 0`, `k = 0`, the pass leaves the
tree edges' identifiers (increasing) at `IA + x` and their denominators at `DA + x` for
`x < k = |trs fl m|`, exactly the hypotheses `hmem`, `hrm` of `LevelTables2.sortProg_sorted` with
`idf x = (trs fl m).getD x 0` and `d x = dd (idf x)`. -/
theorem gather_sortInput (hw : 1 ≤ w) {ω : ℕ → Bool} {m TF TD IA DA : ℕ} {fl : ℕ → ℕ}
    {dd : ℕ → ℝ} (hTF : TF + m < 2 ^ w) (hTD : TD + m < 2 ^ w) (hIA : IA + m < 2 ^ w)
    (hDA : DA + m < 2 ^ w) (hIT : ∀ x f, x < m → f < m → IA + x ≠ TF + f)
    (hDT : ∀ x f, x < m → f < m → DA + x ≠ TD + f) (st : State)
    (h110 : st.regs 110 = 0) (h111 : st.regs 111 = m) (h112 : st.regs 112 = TF)
    (h113 : st.regs 113 = TD) (h114 : st.regs 114 = IA) (h115 : st.regs 115 = DA)
    (h116 : st.regs 116 = 0)
    (hfl : ∀ f, f < m → st.mem (TF + f) = fl f) (hdd : ∀ f, f < m → st.rmem (TD + f) = dd f) :
    ∃ st' cst, Run w p gatherProg st ω st' cst ∧
      st'.regs 116 = (trs fl m).length ∧
      (∀ x, x < (trs fl m).length → st'.mem (IA + x) = (trs fl m).getD x 0) ∧
      (∀ x, x < (trs fl m).length → st'.rmem (DA + x) = dd ((trs fl m).getD x 0)) ∧
      (trs fl m).Pairwise (· < ·) ∧ (∀ f, f ∈ trs fl m ↔ f < m ∧ fl f ≠ 0) ∧
      (∀ a, (∀ x, x < m → a ≠ IA + x) → st'.mem a = st.mem a) ∧
      (∀ a, (∀ x, x < m → a ≠ DA + x) → st'.rmem a = st.rmem a) ∧
      (∀ r, r ≠ 110 → r ≠ 116 → r ≠ 117 → st'.regs r = st.regs r) ∧
      st'.pos = st.pos ∧ cst ≤ 50 * m + 4 := by
  obtain ⟨st', cst, hr, h116', hout, hm, hrm, hreg, hp, hc⟩ :=
    gather_run (p := p) (ω := ω) (fl := fl) (dd := dd) hw hTF hTD hIA hDA hIT hDT m 0 st
      (by omega) h110 h111 h112 h113 h114 h115 (by simp [trs_zero, h116]) hfl hdd
      (fun x hx => by simp [trs_zero] at hx)
  exact ⟨st', cst, hr, h116', fun x hx => (hout x hx).1, fun x hx => (hout x hx).2,
    trs_sorted fl m, fun f => mem_trs, hm, hrm, hreg, hp, hc⟩

end Prog

/-! ## Tree times → gather → sort, as one program -/

section Front

variable {w : ℕ} {p : Program}

open ExactMinCut.Section09.ProcessProgram (setL setRegs)
open ExactMinCut.Section10.LevelTables (tauProg tau_run)
open ExactMinCut.Section10.LevelTables2 (sortProg sortProg_sorted rank bef)

/-- Registers of `tauProg`. -/
def tauRegs (m FB CB PB TD : ℕ) : List (ℕ × ℕ) :=
  [(80, 0), (81, m), (82, FB), (83, CB), (84, PB), (85, TD)]

/-- Registers of `gatherProg`. -/
def gatherRegs (m FB TD IA DA : ℕ) : List (ℕ × ℕ) :=
  [(110, 0), (111, m), (112, FB), (113, TD), (114, IA), (115, DA), (116, 0)]

/-- Registers of `sortProg` (the count `k` is copied from register `116` afterwards). -/
def sortRegs (DA IA OA : ℕ) : List (ℕ × ℕ) := [(90, 0), (92, DA), (93, IA), (94, OA)]

/-- **Tree times, gather, sort.** -/
def frontA (m FB CB PB TD IA DA OA : ℕ) : Stmt :=
  .seq (setL (tauRegs m FB CB PB TD)) <|
  .seq tauProg <|
  .seq (setL (gatherRegs m FB TD IA DA)) <|
  .seq gatherProg <|
  .seq (setL (sortRegs DA IA OA)) <|
  .seq (.assign 91 (.reg 116)) sortProg

/-- The denominator of the `x`-th tree edge. -/
def dTree (fl R : ℕ → ℕ) (c : ℕ → ℝ) (m x : ℕ) : ℝ :=
  2 ^ R ((trs fl m).getD x 0) * c ((trs fl m).getD x 0)

/-- **Tree times, gather and sort, run.** From the tree flags `fl` (at `FB + f`), priorities
`R` (at `PB + f`) and capacities `c` (real, at `CB + f`), the program halts, for every bit stream,
with the tree edges `idf x = (trs fl m).getD x 0` (`x < k = |trs fl m|`, increasing identifiers)
sorted by time `1024K / (2^{R} c)` with identifier tie-break at `OA, …, OA + k − 1` (in the
`rank`/`bef` form of `LevelTables2.sortProg_sorted`), their denominators at real `DA + x`, their
identifiers at `IA + x`, the denominators `2^{R_f} c_f` of all tree edges still at real
`TD + f` (as `LevelTables3.tie_groups` reads them), and the stream position unchanged. -/
theorem frontA_run (hw : 2 ≤ w) {ω : ℕ → Bool} {m FB CB PB TD IA DA OA Rmax : ℕ}
    {fl R : ℕ → ℕ} {c : ℕ → ℝ} (st : State)
    (hRm : Rmax < 2 ^ w) (hR : ∀ f, R f ≤ Rmax)
    (hFB : FB + m < 2 ^ w) (hPB : PB + m < 2 ^ w) (hCB : CB + m < 2 ^ w) (hTD : TD + m < 2 ^ w)
    (hIA : IA + m < 2 ^ w) (hDA : DA + m < 2 ^ w) (hOA : OA + m < 2 ^ w)
    (hTC : ∀ f f', f < m → f' < m → TD + f ≠ CB + f')
    (hIT : ∀ x f, x < m → f < m → IA + x ≠ FB + f)
    (hDT : ∀ x f, x < m → f < m → DA + x ≠ TD + f)
    (hIO : ∀ x r, x < m → r < m → IA + x ≠ OA + r)
    (hin : ∀ f, f < m → st.mem (FB + f) = fl f ∧ st.mem (PB + f) = R f ∧
      st.rmem (CB + f) = c f) :
    ∃ st' cst, Run w p (frontA m FB CB PB TD IA DA OA) st ω st' cst ∧
      (∀ r, r < (trs fl m).length → ∃ x, x < (trs fl m).length ∧
        rank (dTree fl R c m) (trs fl m).length x = r ∧ st'.mem (OA + r) = (trs fl m).getD x 0) ∧
      (∀ x y, x < (trs fl m).length → y < (trs fl m).length →
        (rank (dTree fl R c m) (trs fl m).length x < rank (dTree fl R c m) (trs fl m).length y ↔
          bef (dTree fl R c m) x y)) ∧
      (∀ x, x < (trs fl m).length → st'.rmem (DA + x) = dTree fl R c m x) ∧
      (∀ x, x < (trs fl m).length → st'.mem (IA + x) = (trs fl m).getD x 0) ∧
      (trs fl m).Pairwise (· < ·) ∧ (∀ f, f ∈ trs fl m ↔ f < m ∧ fl f ≠ 0) ∧
      (∀ f, f < m → fl f ≠ 0 → st'.rmem (TD + f) = 2 ^ R f * c f) ∧
      st'.pos = st.pos := by
  have hw1 : 1 ≤ w := by omega
  have h1 := pow_pos_one hw1
  have hmw : m < 2 ^ w := by omega
  -- 1. tau registers
  have q1 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (tauRegs m FB CB PB TD) st (by
      intro x hx; simp only [tauRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s1 : State := { st with regs := setRegs st.regs (tauRegs m FB CB PB TD) } with hs1
  -- 2. tau
  obtain ⟨s2, c2, q2, hTDout, -, hm2, hp2, -⟩ :=
    tau_run (p := p) (ω := ω) (fl := fl) (R := R) (c := c) hw1 hRm hR hFB hPB hCB hTD hTC m 0 s1
      (by omega) (by simp [s1, tauRegs, setRegs]) (by simp [s1, tauRegs, setRegs])
      (by simp [s1, tauRegs, setRegs]) (by simp [s1, tauRegs, setRegs])
      (by simp [s1, tauRegs, setRegs]) (by simp [s1, tauRegs, setRegs])
      (fun f _ hf => by simpa [s1] using hin f hf)
  set dd : ℕ → ℝ := fun f => if fl f = 0 then s1.rmem (TD + f) else 2 ^ R f * c f with hdd
  -- 3. gather registers
  have q3 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (gatherRegs m FB TD IA DA) s2 (by
      intro x hx; simp only [gatherRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s3 : State := { s2 with regs := setRegs s2.regs (gatherRegs m FB TD IA DA) } with hs3
  -- 4. gather
  obtain ⟨s4, c4, q4, h116, hidx, hrmD, hsorted, hmemb, hm4, hrm4, hreg4, hp4, -⟩ :=
    gather_sortInput (p := p) (ω := ω) (fl := fl) (dd := dd) hw1 hFB hTD hIA hDA hIT hDT s3
      (by simp [s3, gatherRegs, setRegs]) (by simp [s3, gatherRegs, setRegs])
      (by simp [s3, gatherRegs, setRegs]) (by simp [s3, gatherRegs, setRegs])
      (by simp [s3, gatherRegs, setRegs]) (by simp [s3, gatherRegs, setRegs])
      (by simp [s3, gatherRegs, setRegs])
      (fun f hf => by simp only [s3]; rw [hm2]; simpa [s1] using (hin f hf).1)
      (fun f hf => by simp only [s3]; rw [hTDout f (Nat.zero_le _) hf])
  have hk : (trs fl m).length ≤ m := length_trs_le fl m
  have hdx : ∀ x, x < (trs fl m).length → s4.rmem (DA + x) = dTree fl R c m x := by
    intro x hx
    rw [hrmD x hx]
    have hmem : (trs fl m).getD x 0 ∈ trs fl m := by
      rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
    have hne : fl ((trs fl m).getD x 0) ≠ 0 := (mem_trs.1 hmem).2
    simp only [hdd, dTree, hne, ↓reduceIte]
  -- 5. sort registers
  have q5 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (sortRegs DA IA OA) s4 (by
      intro x hx; simp only [sortRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s5 : State := { s4 with regs := setRegs s4.regs (sortRegs DA IA OA) } with hs5
  have h116' : s5.regs 116 = (trs fl m).length := by
    simp [s5, sortRegs, setRegs, Function.update_of_ne, h116]
  -- 6. k := r116
  set s6 : State := { s5 with regs := Function.update s5.regs 91 (trs fl m).length } with hs6
  have q6 : Run w p (.assign 91 (.reg 116)) s5 ω s6 2 := by
    have := Run.assign (w := w) (p := p) (r := 91) (ω := ω) (st := s5) (e := .reg 116)
      (v := (trs fl m).length) (by simp [Expr.eval, h116'])
    simpa [Expr.size] using this
  -- 7. sort
  obtain ⟨s7, c7, q7, hsort, hord, hmfr, hrm7, hp7, -⟩ :=
    sortProg_sorted (p := p) (ω := ω) (d := dTree fl R c m) (idf := fun x => (trs fl m).getD x 0)
      (k := (trs fl m).length) (DA := DA) (IA := IA) (OA := OA) hw (by omega) (by omega) (by omega) (by omega)
      (fun x r hx hr => hIO x r (by omega) (by omega)) s6
      (by simp [s6, s5, sortRegs, setRegs]) (by simp [s6])
      (by simp [s6, s5, sortRegs, setRegs]) (by simp [s6, s5, sortRegs, setRegs])
      (by simp [s6, s5, sortRegs, setRegs])
      (fun x hx => by simp only [s6, s5]; exact hdx x hx)
      (fun x hx => by simp only [s6, s5]; exact hidx x hx)
  refine ⟨s7, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7))))), hsort, hord,
    fun x hx => ?_, fun x hx => ?_, hsorted, hmemb, fun f hf hne => ?_, ?_⟩
  · rw [hrm7]; simp only [s6, s5]; exact hdx x hx
  · rw [hmfr _ (fun r hr => hIO x r (by omega) (by omega))]
    simp only [s6, s5]; exact hidx x hx
  · rw [hrm7]; simp only [s6, s5]
    rw [hrm4 _ (fun x hx h => hDT x f hx hf h.symm)]; simp only [s3]
    rw [hTDout f (Nat.zero_le _) hf]; simp [hne]
  · rw [hp7]; simp only [s6, s5]; rw [hp4]; simp only [s3]; rw [hp2]

end Front

end

end ExactMinCut.Section10.LevelChain2

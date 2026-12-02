import Mathlib
import ExactMinCut.Model.Programs.KKTNode
import ExactMinCut.Model.Programs.KKTMachine4
import ExactMinCut.Model.Programs.BoruvkaMSF

/-!
# Compacted-list KKT node, part 2: the list adaptor and the list Borůvka selection

This file continues `KKTNode.lean`. A node of the compacted-list KKT recursion holds its edges as a
list of word triples `(u, v, id)` (`KKTNode.listAt`): `u, v` are the labels of the contracted ends
and `id` is the original edge. The verified Borůvka step (`Boruvka.boruvkaStep`) reads an edge
array of pairs at `A + 2j`, `A + 2j + 1` with the weight of edge `j` at real address `j`.

* `adaptProg L A RB M` (`adapt_triple`): copies the `M` listed ends into that layout and the weight
  of each listed edge, kept at real address `RB + id` by original identifier, to real address `j`
  (one real load through a computed address per edge). Cost `≤ 64 M + 12`.
* **The list selection theorem** (`list_sel_iff`): suppose the list represents a node `(B, Y)` of
  the recursion over `G` — its identifiers are distinct, each listed edge's ends are the labels
  `L` of the `B`-components of the original ends (`L x = L y ↔ G.Joined B x y`), and the listed
  identifiers are exactly the edges of `Y` that are not loops modulo `B`. With injective weights
  `w`, edge `j` of the list is selected by the Borůvka pass on the list graph
  (`u_j ≠ v_j` and `best` at one end names `j`) iff its original edge `id_j` lies in
  `KKTRec.boruvkaSel G w B Y`.
* `recProg` (`rec_triple`, `rec_flags`): after a Borůvka step on the list graph, a pass reading the
  auxiliary graph `H` (edge `k` selected iff `H` stores different ends, `BoruvkaMSF.sel_iff_H`)
  sets the flag `FL + id_k := 1` of every selected listed edge. With the list selection theorem the
  flag of an original edge `e` ends as `1` iff `e ∈ boruvkaSel G w B Y` (or it was already `1`).
  Cost `≤ 64 M + 12`.

All three are linear in the list length `M`.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTFull (eval_bin eval_load eval_const)
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### The adaptor -/

section Adapt

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem X_rstore {st : State} {a : Expr} {e : RExpr} {x : ℕ} {v : ℝ}
    (ha : a.eval w st = some x) (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.rstore a e)
      (fun o st' => o = .normal ∧
        st' = { st with rmem := Function.update st.rmem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_rstore a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

/-- `A + (2 · reg r + t)`. -/
def aD (A r t : ℕ) : Expr :=
  .bin .add (.const A) (.bin .add (.bin .mul (.const 2) (.reg r)) (.const t))

lemma aD_ev (st : State) {A r t c : ℕ} (h : st.regs r = c) (ht : t ≤ 1)
    (hb : A + 2 * c + 2 < 2 ^ w) : (aD A r t).eval w st = some (A + 2 * c + t) := by
  have h2 := eval_const (w := w) st (show 2 < 2 ^ w by omega)
  have hr : (Expr.reg r).eval w st = some c := by simp [Expr.eval, h]
  have m := eval_bin .mul st h2 hr (show BinOp.eval .mul 2 c < 2 ^ w by
    simp only [BinOp.eval]; omega)
  have ht' := eval_const (w := w) st (show t < 2 ^ w by omega)
  have a := eval_bin .add st m ht' (show BinOp.eval .add (BinOp.eval .mul 2 c) t < 2 ^ w by
    simp only [BinOp.eval]; omega)
  have hA := eval_const (w := w) st (show A < 2 ^ w by omega)
  have r' := eval_bin .add st hA a (show BinOp.eval .add A (BinOp.eval .add
    (BinOp.eval .mul 2 c) t) < 2 ^ w by simp only [BinOp.eval]; omega)
  simpa [aD, BinOp.eval, Nat.add_assoc] using r'

/-- Copy the ends of triple `reg 70` to `A + 2·reg 70 (+1)` and its weight (real address
`RB + id`) to real address `reg 70`; advance. -/
def adBody (L A RB : ℕ) : Stmt :=
  .seq (.store (aD A 70 0) (.load (aT L 70 0)))
    (.seq (.store (aD A 70 1) (.load (aT L 70 1)))
      (.seq (.rstore (.reg 70) (.load (.bin .add (.const RB) (.load (aT L 70 2)))))
        (.assign 70 (.bin .add (.reg 70) (.const 1)))))

/-- **The adaptor.** -/
def adaptProg (L A RB M : ℕ) : Stmt :=
  .seq (.assign 70 (.const 0)) (.seq (.assign 71 (.const M))
    (.loop (.bin .lt (.reg 70) (.reg 71)) (adBody L A RB)))

/-- The adaptor's invariant after `j` edges. -/
def AJ (L A RB M : ℕ) (S0 : State) (j : ℕ) (st : State) : Prop :=
  st.regs 70 = j ∧ st.regs 71 = M ∧ j ≤ M ∧
    (∀ k < j, st.mem (A + 2 * k) = (entry S0.mem L k).1 ∧
      st.mem (A + 2 * k + 1) = (entry S0.mem L k).2.1 ∧
      st.rmem k = S0.rmem (RB + (entry S0.mem L k).2.2)) ∧
    (∀ x, (x < A ∨ A + 2 * M ≤ x) → st.mem x = S0.mem x) ∧
    (∀ x, M ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos

theorem adBody_T {L A RB M : ℕ} {S0 : State} (hA : A + 2 * M + 2 < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (dLA : Disj L (3 * M) A (2 * M)) (hRB : M ≤ RB)
    (hid : ∀ k < M, RB + (entry S0.mem L k).2.2 < 2 ^ w) (j : ℕ) (hj : j < M) :
    Triple w p ω (AJ L A RB M S0 j) (adBody L A RB)
      (fun o st => o = .normal ∧ AJ L A RB M S0 (j + 1) st) 60 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨g70, g71, gjM, gdone, gF, gR, gpos⟩ := hst
  unfold Disj at dLA
  have rd : ∀ t ≤ 2, st.mem (ad L j t) = S0.mem (ad L j t) := fun t ht =>
    gF _ (by simp [ad]; omega)
  have hb : L + 3 * j + 3 < 2 ^ w := by omega
  have hbA : A + 2 * j + 2 < 2 ^ w := by omega
  set s1 : State := { st with mem := Function.update st.mem (A + 2 * j + 0) (S0.mem (ad L j 0)),
                              touched := st.touch (A + 2 * j + 0) } with hs1
  set s2 : State := { s1 with mem := Function.update s1.mem (A + 2 * j + 1) (S0.mem (ad L j 1)),
                              touched := s1.touch (A + 2 * j + 1) } with hs2
  set s3 : State := { s2 with rmem := Function.update s2.rmem j (S0.rmem (RB + S0.mem (ad L j 2))),
                              touched := s2.touch j } with hs3
  set s4 : State := { s3 with regs := Function.update s3.regs 70 (j + 1) } with hs4
  have a1 : (aD A 70 0).eval w st = some (A + 2 * j + 0) := aD_ev st g70 (by norm_num) hbA
  have l1 : (Expr.load (aT L 70 0)).eval w st = some (S0.mem (ad L j 0)) := by
    rw [eval_load st (aT_ev st g70 (by norm_num) hb), rd 0 (by norm_num)]
  have a2 : (aD A 70 1).eval w s1 = some (A + 2 * j + 1) :=
    aD_ev s1 (by simp [hs1, g70]) le_rfl hbA
  have l2 : (Expr.load (aT L 70 1)).eval w s1 = some (S0.mem (ad L j 1)) := by
    rw [eval_load s1 (aT_ev s1 (by simp [hs1, g70]) (by norm_num) hb)]
    have hne : ad L j 1 ≠ A + 2 * j + 0 := by simp [ad]; omega
    simp only [hs1, Function.update_of_ne hne]; rw [rd 1 (by norm_num)]
  have rj : (Expr.reg 70).eval w s2 = some j := by simp [Expr.eval, hs2, hs1, g70]
  have li : (Expr.load (aT L 70 2)).eval w s2 = some (S0.mem (ad L j 2)) := by
    rw [eval_load s2 (aT_ev s2 (by simp [hs2, hs1, g70]) (by norm_num) hb)]
    have hne0 : ad L j 2 ≠ A + 2 * j + 0 := by simp [ad]; omega
    have hne1 : ad L j 2 ≠ A + 2 * j + 1 := by simp [ad]; omega
    simp only [hs2, hs1, Function.update_of_ne hne0, Function.update_of_ne hne1]
    rw [rd 2 (by norm_num)]
  have hRBi : RB + S0.mem (ad L j 2) < 2 ^ w := hid j hj
  have ai : (Expr.bin .add (.const RB) (.load (aT L 70 2))).eval w s2 =
      some (RB + S0.mem (ad L j 2)) :=
    eval_bin .add s2 (eval_const s2 (show RB < 2 ^ w by omega)) li
      (by simp only [BinOp.eval]; omega)
  have rv : (RExpr.load (.bin .add (.const RB) (.load (aT L 70 2)))).eval w s2 =
      some (S0.rmem (RB + S0.mem (ad L j 2))) := by
    have hR2 : s2.rmem (RB + S0.mem (ad L j 2)) = S0.rmem (RB + S0.mem (ad L j 2)) := by
      simp only [hs2, hs1]; exact gR _ (by omega)
    simp [RExpr.eval, ai, hR2]
  have e4 : (Expr.bin .add (.reg 70) (.const 1)).eval w s3 = some (j + 1) := by
    have h1 : (1 : ℕ) < 2 ^ w := by omega
    have : j + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs3, hs2, hs1, g70, this, h1]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store a1 l1) (CCLin.T_seq (CCLin.T_store a2 l2)
    (CCLin.T_seq (X_rstore rj rv) (CCLin.T_fin (CCLin.T_assign e4) ?_)))) ?_
  · have mem4 : s4.mem = Function.update (Function.update st.mem (A + 2 * j + 0)
        (S0.mem (ad L j 0))) (A + 2 * j + 1) (S0.mem (ad L j 1)) := by simp [hs4, hs3, hs2, hs1]
    have rmem4 : s4.rmem = Function.update st.rmem j (S0.rmem (RB + S0.mem (ad L j 2))) := by
      simp [hs4, hs3, hs2, hs1]
    refine ⟨rfl, by simp, by simp [g71], by omega, fun k hk => ?_,
      fun x hx => ?_, fun x hx => ?_, by simp [gpos]⟩
    · rw [mem4, rmem4]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨d1, d2, d3⟩ := gdone k hk
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact d1
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact d2
        · rw [Function.update_of_ne (by omega)]; exact d3
      · refine ⟨?_, ?_, ?_⟩ <;> simp [entry]
    · rw [mem4, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact gF x hx
    · rw [rmem4, Function.update_of_ne (by omega)]; exact gR x hx
  · simp [Expr.size, RExpr.size, aD, aT]

/-- **The adaptor.** From `S0`, the loop halts with the listed ends at `A + 2k`, `A + 2k + 1` and
the weight `S0.rmem (RB + id_k)` at real address `k`, for every `k < M`; word memory outside
`[A, A + 2M)` and real memory at addresses `≥ M` are unchanged, and no bit is read. -/
theorem adapt_triple {L A RB M : ℕ} (S0 : State) (hA : A + 2 * M + 2 < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (dLA : Disj L (3 * M) A (2 * M)) (hRB : M ≤ RB)
    (hid : ∀ k < M, RB + (entry S0.mem L k).2.2 < 2 ^ w) :
    Triple w p ω (· = S0) (adaptProg L A RB M)
      (fun o st => o = .normal ∧
        (∀ k < M, st.mem (A + 2 * k) = (entry S0.mem L k).1 ∧
          st.mem (A + 2 * k + 1) = (entry S0.mem L k).2.1 ∧
          st.rmem k = S0.rmem (RB + (entry S0.mem L k).2.2)) ∧
        (∀ x, (x < A ∨ A + 2 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, M ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos)
      (64 * M + 12) := by
  have hw1 : 1 < 2 ^ w := by omega
  have cm : M < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  set S1 : State := { st with regs := Function.update st.regs 70 0 } with hS1
  set S2 : State := { S1 with regs := Function.update S1.regs 71 M } with hS2
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := AJ L A RB M st) (r := 70) (rb := 71) (N := M) (body := adBody L A RB)
    (b := 60) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => adBody_T hA hL dLA hRB hid j hj)
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := M) (by simp [Expr.eval, cm]))
      (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ?_) le_rfl))) ?_
  · subst hx
    refine ⟨by simp, by simp, Nat.zero_le _,
      fun k hk => absurd hk (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  · obtain ⟨-, -, -, hdone, hF, hR, hpos⟩ := h
    exact ⟨ho, hdone, hF, hR, hpos⟩
  · simp [Expr.size]; omega

end Adapt

/-! ### The list selection theorem -/

section ListSel

variable {n m M : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {w : Fin m → ℝ}
  {L : Fin n → ℕ} {u v id : ℕ → ℕ} {R : ℕ → ℝ}

/-- **A list represents the node `(B, Y)`.** The identifiers are distinct original edges, each
listed edge's ends are the `B`-component labels of its original ends, the listed identifiers are
exactly the edges of `Y` that are not loops modulo `B`, and the list weights are the original
weights. -/
structure Rep (G : Multigraph (Fin n) (Fin m)) (B Y : Finset (Fin m)) (w : Fin m → ℝ)
    (L : Fin n → ℕ) (M : ℕ) (u v id : ℕ → ℕ) (R : ℕ → ℝ) : Prop where
  lab : ∀ x y, L x = L y ↔ G.Joined B x y
  idlt : ∀ j < M, id j < m
  inj : ∀ j < M, ∀ j' < M, id j = id j' → j = j'
  hu : ∀ j (hj : j < M), u j = L (G.ends ⟨id j, idlt j hj⟩).1
  hv : ∀ j (hj : j < M), v j = L (G.ends ⟨id j, idlt j hj⟩).2
  cover : ∀ e : Fin m, (e ∈ Y ∧ L (G.ends e).1 ≠ L (G.ends e).2) ↔ ∃ j < M, id j = e
  wt : ∀ j (hj : j < M), R j = w ⟨id j, idlt j hj⟩

/-- On a represented list, crossing the component of a label is being a non-loop edge at it. -/
lemma Rep.cross_iff (hR : Rep G B Y w L M u v id R) (x : Fin n) (j : ℕ) (hj : j < M) :
    G.Crosses (comp G B x) ⟨id j, hR.idlt j hj⟩ ↔ Boruvka.AtV u v j (L x) := by
  rw [KKTMachine.crosses_lab hR.lab, Boruvka.AtV, ← hR.hu j hj, ← hR.hv j hj]
  by_cases h1 : u j = L x <;> by_cases h2 : v j = L x <;> simp [h1, h2]
  omega

/-- The heaviest-edge condition at a label, through the list. -/
lemma Rep.max_iff (hR : Rep G B Y w L M u v id R) (x : Fin n) (j : ℕ) (hj : j < M) :
    (¬∃ f ∈ Y, G.Crosses (comp G B x) f ∧ w ⟨id j, hR.idlt j hj⟩ < w f) ↔
      ∀ j' < M, Boruvka.AtV u v j' (L x) → R j' ≤ R j := by
  constructor
  · intro h j' hj' hat
    rw [hR.wt j hj, hR.wt j' hj']
    by_contra hlt
    have hmem := (hR.cover ⟨id j', hR.idlt j' hj'⟩).2 ⟨j', hj', rfl⟩
    exact h ⟨_, hmem.1, (hR.cross_iff x j' hj').2 hat, not_le.1 hlt⟩
  · rintro h ⟨f, hfY, hfc, hlt⟩
    have hne : L (G.ends f).1 ≠ L (G.ends f).2 := by
      intro he
      rw [KKTMachine.crosses_lab hR.lab, he] at hfc
      exact hfc rfl
    obtain ⟨j', hj', hjf⟩ := (hR.cover f).1 ⟨hfY, hne⟩
    have hf : f = ⟨id j', hR.idlt j' hj'⟩ := Fin.ext hjf.symm
    subst hf
    have := h j' hj' ((hR.cross_iff x j' hj').1 hfc)
    rw [hR.wt j hj, hR.wt j' hj'] at this
    exact absurd this (not_le.2 hlt)

/-- With injective weights, `best` at a label names `j` iff `j` is a heaviest non-loop edge
there. -/
lemma Rep.best_iff (hR : Rep G B Y w L M u v id R) (hw : Function.Injective w) (X j : ℕ)
    (hj : j < M) :
    Boruvka.bestP u v R M X = j + 1 ↔
      Boruvka.AtV u v j X ∧ ∀ j' < M, Boruvka.AtV u v j' X → R j' ≤ R j := by
  constructor
  · intro hb
    rcases Boruvka.bestP_spec (EU := u) (EV := v) (R := R) M X with ⟨h0, -⟩ | ⟨j0, hj0, h0, hat, hmax⟩
    · omega
    · have : j0 = j := by omega
      subst this; exact ⟨hat, hmax⟩
  · rintro ⟨hat, hmax⟩
    rcases Boruvka.bestP_spec (EU := u) (EV := v) (R := R) M X with ⟨-, hno⟩ | ⟨j0, hj0, h0, hat0, hmax0⟩
    · exact absurd hat (hno j hj)
    · have e1 := hmax j0 hj0 hat0
      have e2 := hmax0 j hj hat
      have heq : R j0 = R j := le_antisymm e1 e2
      rw [hR.wt j0 hj0, hR.wt j hj] at heq
      have := hR.inj j0 hj0 j hj (by have := hw heq; simpa using congrArg Fin.val this)
      rw [h0, this]

/-- **The list selection theorem.** -/
theorem list_sel_iff (hR : Rep G B Y w L M u v id R) (hw : Function.Injective w) (j : ℕ)
    (hj : j < M) :
    (u j ≠ v j ∧ (Boruvka.bestP u v R M (u j) = j + 1 ∨ Boruvka.bestP u v R M (v j) = j + 1)) ↔
      (⟨id j, hR.idlt j hj⟩ : Fin m) ∈ KKTRec.boruvkaSel G w B Y := by
  rw [KKTMachine.mem_boruvkaSel_iff hR.lab, ← hR.hu j hj, ← hR.hv j hj,
    hR.max_iff _ j hj, hR.max_iff _ j hj, ← hR.hu j hj, ← hR.hv j hj,
    hR.best_iff hw _ j hj, hR.best_iff hw _ j hj]
  have hY := ((hR.cover ⟨id j, hR.idlt j hj⟩).2 ⟨j, hj, rfl⟩).1
  have atu : u j ≠ v j → Boruvka.AtV u v j (u j) := fun h => ⟨h, Or.inl rfl⟩
  have atv : u j ≠ v j → Boruvka.AtV u v j (v j) := fun h => ⟨h, Or.inr rfl⟩
  constructor
  · rintro ⟨hne, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact ⟨hY, hne, Or.inl h⟩
    · exact ⟨hY, hne, Or.inr h⟩
  · rintro ⟨-, hne, h | h⟩
    · exact ⟨hne, Or.inl ⟨atu hne, h⟩⟩
    · exact ⟨hne, Or.inr ⟨atv hne, h⟩⟩

end ListSel

/-! ### Recording the selected identifiers -/

section Record

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `4 · reg r + t`. -/
def a4 (r t : ℕ) : Expr :=
  .bin .add (.bin .mul (.const 4) (.reg r)) (.const t)

/-- If `H` stores different ends for edge `reg 72`, set the flag of its identifier. -/
def recBody (L FL : ℕ) : Stmt :=
  .seq (.cond (.bin .eq (.load (a4 72 0)) (.load (a4 72 1))) .nop
      (.store (.bin .add (.const FL) (.load (aT L 72 2))) (.const 1)))
    (.assign 72 (.bin .add (.reg 72) (.const 1)))

/-- **The recording pass.** -/
def recProg (L FL M : ℕ) : Stmt :=
  .seq (.assign 72 (.const 0)) (.seq (.assign 73 (.const M))
    (.loop (.bin .lt (.reg 72) (.reg 73)) (recBody L FL)))

/-- The flag of address `x` after `k` steps. -/
def recFlag (sel : ℕ → Prop) [DecidablePred sel] (idf : ℕ → ℕ) (f0 : ℕ → ℕ) (k x : ℕ) : ℕ :=
  if ∃ j < k, sel j ∧ idf j = x then 1 else f0 x

/-- The recording invariant. `sel j` is the selection bit of list edge `j`, read from the
`H` array. -/
def RJ (L FL M : ℕ) (sel : ℕ → Prop) [DecidablePred sel] (S0 : State) (k : ℕ) (st : State) :
    Prop :=
  st.regs 72 = k ∧ st.regs 73 = M ∧ k ≤ M ∧
    (∀ x, st.mem (FL + x) = recFlag sel (fun j => (entry S0.mem L j).2.2)
      (fun x => S0.mem (FL + x)) k x) ∧
    (∀ x, x < FL → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧ st.pos = S0.pos

theorem recBody_T {L FL M : ℕ} {sel : ℕ → Prop} [DecidablePred sel] {S0 : State}
    (hW : 4 * M + 2 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w) (hLF : L + 3 * M ≤ FL)
    (hHF : 4 * M ≤ FL) (hid : ∀ k < M, FL + (entry S0.mem L k).2.2 < 2 ^ w)
    (hsel : ∀ k < M, (S0.mem (4 * k) ≠ S0.mem (4 * k + 1) ↔ sel k)) (k : ℕ) (hk : k < M) :
    Triple w p ω (RJ L FL M sel S0 k) (recBody L FL)
      (fun o st => o = .normal ∧ RJ L FL M sel S0 (k + 1) st) 60 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨g72, g73, gkM, gfl, glo, gR, gpos⟩ := hst
  have hb : L + 3 * k + 3 < 2 ^ w := by omega
  have r4 : ∀ t ≤ 1, (a4 72 t).eval w st = some (4 * k + t) := by
    intro t ht
    have h4 := eval_const (w := w) st (show 4 < 2 ^ w by omega)
    have hr : (Expr.reg 72).eval w st = some k := by simp [Expr.eval, g72]
    have m := eval_bin .mul st h4 hr (show BinOp.eval .mul 4 k < 2 ^ w by
      simp only [BinOp.eval]; omega)
    have ht' := eval_const (w := w) st (show t < 2 ^ w by omega)
    have r' := eval_bin .add st m ht' (show BinOp.eval .add (BinOp.eval .mul 4 k) t < 2 ^ w by
      simp only [BinOp.eval]; omega)
    simpa [a4, BinOp.eval] using r'
  have m0 : st.mem (4 * k + 0) = S0.mem (4 * k) := by simpa using glo _ (by omega)
  have m1 : st.mem (4 * k + 1) = S0.mem (4 * k + 1) := glo _ (by omega)
  have lu := eval_load st (r4 0 (by norm_num))
  have lv := eval_load st (r4 1 le_rfl)
  rw [m0] at lu; rw [m1] at lv
  set c := BinOp.eval .eq (S0.mem (4 * k)) (S0.mem (4 * k + 1)) with hc
  have ec : (Expr.bin .eq (.load (a4 72 0)) (.load (a4 72 1))).eval w st = some c :=
    eval_bin .eq st lu lv (lt_of_le_of_lt (KKTFull.eq_le_one _ _) (by omega))
  have rid : st.mem (ad L k 2) = (entry S0.mem L k).2.2 := by
    rw [glo _ (by simp [ad]; omega)]; rfl
  set i := (entry S0.mem L k).2.2
  have hFi : FL + i < 2 ^ w := hid k hk
  have adI : (Expr.bin .add (.const FL) (.load (aT L 72 2))).eval w st = some (FL + i) := by
    refine eval_bin .add st (eval_const st (show FL < 2 ^ w by omega)) ?_
      (by simp only [BinOp.eval]; omega)
    rw [eval_load st (aT_ev st g72 (by norm_num) hb), rid]
  have one : (Expr.const 1).eval w st = some 1 := eval_const st (by omega)
  -- the two branches end in states differing only in the stored flag
  by_cases hs : sel k
  · have hne : S0.mem (4 * k) ≠ S0.mem (4 * k + 1) := (hsel k hk).2 hs
    have c0 : c = 0 := by simp [hc, BinOp.eval, hne]
    set s1 : State := { st with mem := Function.update st.mem (FL + i) 1,
                                touched := st.touch (FL + i) } with hs1
    have e2 : (Expr.bin .add (.reg 72) (.const 1)).eval w s1 = some (k + 1) := by
      have h1 : (1 : ℕ) < 2 ^ w := by omega
      have : k + 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hs1, g72, this, h1]
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_condF (c0 ▸ ec) (CCLin.T_store adI one))
      (CCLin.T_fin (CCLin.T_assign e2) ?_)) ?_
    · refine ⟨rfl, by simp, by simp [g73], by omega, fun x => ?_, fun x hx => ?_,
        by simp [gR], by simp [gpos]⟩
      · simp only
        by_cases hx : x = i
        · subst hx
          rw [Function.update_self, recFlag]
          exact (ite_eq_left_iff.2 fun hh => absurd ⟨k, by omega, hs, rfl⟩ hh).symm
        · rw [Function.update_of_ne (by omega), gfl x]
          simp only [recFlag]
          congr 1
          apply propext
          constructor
          · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, by omega, h1, h2⟩
          · rintro ⟨j, hj, h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact ⟨j, hj, h1, h2⟩
            · exact absurd h2.symm hx
      · simp only; rw [Function.update_of_ne (by omega)]; exact glo x hx
    · simp [Expr.size, a4, aT]
  · have heq : S0.mem (4 * k) = S0.mem (4 * k + 1) := by
      by_contra h; exact hs ((hsel k hk).1 h)
    have c1 : c = 1 := by simp [hc, BinOp.eval, heq]
    have e2 : (Expr.bin .add (.reg 72) (.const 1)).eval w st = some (k + 1) := by
      have h1 : (1 : ℕ) < 2 ^ w := by omega
      have : k + 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, g72, this, h1]
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_condT ec (by omega) CCLin.T_nop)
      (CCLin.T_fin (CCLin.T_assign e2) ?_)) ?_
    · refine ⟨rfl, by simp, by simp [g73], by omega, fun x => ?_, fun x hx => glo x hx, gR, gpos⟩
      simp only
      rw [gfl x]
      simp only [recFlag]
      congr 1
      apply propext
      constructor
      · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, by omega, h1, h2⟩
      · rintro ⟨j, hj, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact ⟨j, hj, h1, h2⟩
        · exact absurd h1 hs
    · simp [Expr.size, a4]

/-- **The recording pass.** -/
theorem rec_triple {L FL M : ℕ} {sel : ℕ → Prop} [DecidablePred sel] (S0 : State)
    (hW : 4 * M + 2 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w) (hLF : L + 3 * M ≤ FL)
    (hHF : 4 * M ≤ FL) (hid : ∀ k < M, FL + (entry S0.mem L k).2.2 < 2 ^ w)
    (hsel : ∀ k < M, (S0.mem (4 * k) ≠ S0.mem (4 * k + 1) ↔ sel k)) :
    Triple w p ω (· = S0) (recProg L FL M)
      (fun o st => o = .normal ∧
        (∀ x, st.mem (FL + x) = recFlag sel (fun j => (entry S0.mem L j).2.2)
          (fun x => S0.mem (FL + x)) M x) ∧
        (∀ x, x < FL → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧ st.pos = S0.pos)
      (64 * M + 12) := by
  have hw1 : 1 < 2 ^ w := by omega
  have cm : M < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  set S1 : State := { st with regs := Function.update st.regs 72 0 } with hS1
  set S2 : State := { S1 with regs := Function.update S1.regs 73 M } with hS2
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := RJ L FL M sel st) (r := 72) (rb := 73) (N := M) (body := recBody L FL)
    (b := 60) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => recBody_T hW hL hLF hHF hid hsel j hj)
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := M) (by simp [Expr.eval, cm]))
      (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ?_) le_rfl))) ?_
  · subst hx
    refine ⟨by simp, by simp, Nat.zero_le _, fun x => ?_, fun _ _ => rfl,
      rfl, rfl⟩
    simp [recFlag]
  · obtain ⟨-, -, -, hfl, hlo, hR, hpos⟩ := h
    exact ⟨ho, hfl, hlo, hR, hpos⟩
  · simp [Expr.size]; omega

/-- **The recorded flags are the Borůvka selection.** If the list represents `(B, Y)` and the
selection bits are those of the list graph's Borůvka pass, then after the recording pass the flag
of an original edge `e` is `1` if `e ∈ boruvkaSel G w B Y`, and otherwise keeps its old value. -/
theorem rec_flags {n m M : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)}
    {wt : Fin m → ℝ} {Lb : Fin n → ℕ} {u v id : ℕ → ℕ} {R : ℕ → ℝ}
    (hR : Rep G B Y wt Lb M u v id R) (hw : Function.Injective wt) (f0 : ℕ → ℕ) (e : Fin m) :
    recFlag (fun j => u j ≠ v j ∧ (Boruvka.bestP u v R M (u j) = j + 1 ∨
        Boruvka.bestP u v R M (v j) = j + 1)) id f0 M e =
      if e ∈ KKTRec.boruvkaSel G wt B Y then 1 else f0 e := by
  classical
  unfold recFlag
  congr 1
  apply propext
  constructor
  · rintro ⟨j, hj, hs, hid⟩
    have := (list_sel_iff hR hw j hj).1 hs
    have he : (⟨id j, hR.idlt j hj⟩ : Fin m) = e := Fin.ext hid
    rwa [he] at this
  · intro he
    obtain ⟨hY, hne, -⟩ := (KKTMachine.mem_boruvkaSel_iff hR.lab wt Y e).1 he
    obtain ⟨j, hj, hjid⟩ := (hR.cover e).1 ⟨hY, hne⟩
    refine ⟨j, hj, (list_sel_iff hR hw j hj).2 ?_, hjid⟩
    have : (⟨id j, hR.idlt j hj⟩ : Fin m) = e := Fin.ext hjid
    rwa [this]

end Record

end

end ExactMinCut.Model.Programs.KKTNode

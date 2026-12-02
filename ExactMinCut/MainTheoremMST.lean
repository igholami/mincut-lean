import Mathlib
import ExactMinCut.MainTheoremOrder
import ExactMinCut.Graph.Kruskal

/-!
# The faithful tower: initial trees as the maximum spanning tree of the step's own priorities

Paper reference: §9 (after (7): "Use the construction of Lemma 7.1 … `T` is a maximum spanning tree
for these priorities"), Lemma 7.1 (`κ_e = 2^{R_e} c_e`, `T` a maximum spanning tree with the
integer-identifier tie-break), Theorem 9.9's proof ("the work bound follows from the outer
estimate and the single predecessor call").

`OrderMain.lawAtOrd` draws the initial trees `T₀` of the step at depth `r + 1` from the full
depth-`r` law on the same graph (`mixLaw`). The paper instead takes `T₀` to be the maximum spanning
tree for the step's own priorities `κ_e = 2^{R_e} c_e`. The tree times are then
`τ_f = 1024K/κ_f` for the *same* priorities, and the step makes a single predecessor call (on the
quotients, through `kernelOf`). This file defines that tower and proves its guarantees.

**Where `T₀` enters the guarantee proof.** In `algOuterSO_guarantee`, `T₀` enters only through
the avoidance event `Disjoint (introU c K λ T₀ ω) B` (no initial-tree edge of `B` is introduced by
the horizon), bounded by `avoidU_B` (the union bound (12)). That bound holds for **every** `T₀`, in
particular for `T₀ = univ`, and `introU` is monotone in `T₀`. So the event "no edge of `B` is
introduced by the horizon" (`T₀ = univ`) implies the avoidance event for any data-dependent
`T₀(ω) ⊆ univ`. The per-configuration bounds (`alg_49SO`, `alg_74SO`, `alg_cutSO`) hold for every
fixed configuration `ω` and every initial-tree set. Hence the proof needs **no independence**
between `T₀` and the priorities: `algOuterSel_guarantee` holds for every selection
`sel : ω ↦ T₀(ω)`.

* `mstSel H K ids ω`: the Kruskal pass over the edges sorted by tree time `1024K/κ` (increasing,
  i.e. priority `κ` decreasing), ties by the identifier listing `ids` (stable sort): the greedy
  construction of the maximum spanning tree with the identifier tie-break (for distinct
  priorities `Graph.kruskal_eq_maxST` identifies it with every maximum spanning tree; this file
  does not re-prove that identification, and the guarantees below hold for any selection).
* `algOuterSel`, **`algOuterSel_guarantee`**: the step with initial trees `sel ω`, for any `sel`.
* `algStepMST`, `stepFamMST`, `lawAtMST`, `mainLawMST`, `mainLawMST_guarantee`: the faithful
  tower (single predecessor call per level) and its guarantee `targetProb s`.
* `main_correctness_mst`, `main_correctness_mst_cap`, `finalLawMST`, `main_faithful_mst_all`, and
  **`main_faithful_mst`** (edges `Fin m`, occurrence and tie order by edge identifier, MST
  tie-break by identifier): the same conclusions as `main_faithful_order_id`.
-/

namespace ExactMinCut.MSTMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Probability
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStep ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.TieMain ExactMinCut.StopMain ExactMinCut.StopExact
  ExactMinCut.Section09.CompSched ExactMinCut.Section10.LevelStopE4 ExactMinCut.OrderMain Real
open scoped ENNReal NNReal

noncomputable section

/-! ### The maximum spanning tree of the priorities -/

section MST

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-- **The initial tree of the step**: the Kruskal pass over the edges in increasing tree time
`1024K/(2^{R_e} c_e)` (decreasing priority), ties by the identifier listing `ids`. -/
def mstSel (H : Multigraph W E) (K : ℕ) (ids : List E) (ω : (E → ℕ) × (E → E)) : Finset E :=
  kruskal H (ids.mergeSort fun a b => decide (timesU H.cap K ω a ≤ timesU H.cap K ω b))

end MST

/-! ### The step with data-dependent initial trees -/

section Outer

variable {V : Type} {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Nonempty E]
variable (σ : E ≃ E) {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ}
  (lst : Finset E → List E)

/-- **The recursive step with initial trees `sel ω`** chosen from the priorities `ω` themselves
(for the faithful algorithm, `sel = mstSel`), occurrence order `σ ∘ slotEdge`. -/
def algOuterSel (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hpos : ∀ a, 0 < G.cap a) (qc : ℝ) (sel : (E → ℕ) × (E → E) → Finset E)
    (P : ForestKernel G p) : TreeLaw G :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  pmfMix (nuU G.cap hpos) (fun ω => algLawSO σ lst hK hΓ qc (sel ω) (timesU G.cap K ω) P)

omit [Nonempty E] [DecidableEq E] in
/-- The avoidance event for all edges implies it for any initial-tree set. -/
lemma disjoint_introU_mono (cap : E → ℝ) (K : ℕ) (lam : ℝ) (T₀ B : Finset E)
    (ω : (E → ℕ) × (E → E)) (h : Disjoint (introU cap K lam univ ω) B) :
    Disjoint (introU cap K lam T₀ ω) B :=
  Finset.disjoint_of_subset_left (fun f hf => by
    simp only [introU, mem_filter] at hf ⊢; exact ⟨mem_univ _, hf.2⟩) h

variable {lst} in
/-- **Theorem 9.9 for the step with initial trees chosen from its own priorities.** For every
selection `sel` (in particular the maximum spanning tree of the priorities), the step has the
common guarantee `p/1000`. No independence of `T₀` from the priorities is used: the avoidance
bound (12) is applied to all edges (`T₀ = univ`), which dominates every `sel ω`. -/
theorem algOuterSel_guarantee (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) [Nonempty V] (hK : 1 ≤ K)
    (hKn : 1000 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
    (hpos : ∀ a, 0 < G.cap a) (sel : (E → ℕ) × (E → E) → Finset E) (P : ForestKernel G p)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) :
    HasCommonGuarantee G (algOuterSel σ lst hK hΓ hpos qc sel P) (p / 1000) := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  have hnum : p / 1000 ≤ 998 / 1000 * (p / 200 - 2 * (p / 10000)) := by nlinarith
  have hK0 : 0 < K := by omega
  have hτ : ∀ ω, ∀ f ∈ sel ω, 0 < timesU G.cap K ω f := fun ω f _ => timesU_pos hK hpos ω f
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun C hC => ?_⟩
  · have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut univ ω) B)
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam univ B hBl).trans (ite_conv _ _ _ _)))
    have hg' := disjoint_introU_mono G.cap K G.minCut (sel ω) B ω hg
    exact alg_49SO σ hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hB
      (fun e he heB => Finset.disjoint_left.1 hg' he heB)
  · have hB' : G.capOf B ≤ 74 / 100 * G.minCut := by
      rw [show (74 : ℝ) / 100 = 37 / 50 by norm_num]; exact hB
    have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut univ ω) B)
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam univ B hBl).trans (ite_conv _ _ _ _)))
    have hg' := disjoint_introU_mono G.cap K G.minCut (sel ω) B ω hg
    exact alg_74SO σ hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hB'
      (fun e he heB => Finset.disjoint_left.1 hg' he heB)
  · have hBC : ∑ b ∈ univ.filter (G.Crosses C), G.cap b ≤ G.minCut := le_of_eq hC.2
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut univ ω) (univ.filter (G.Crosses C)))
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam univ _ hBC).trans (ite_conv _ _ _ _)))
    have hg' := disjoint_introU_mono G.cap K G.minCut (sel ω) _ ω hg
    exact alg_cutSO σ hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hC
      (fun e he hcr => Finset.disjoint_left.1 hg' he (by simp [hcr]))

end Outer

/-! ### The faithful tower -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (σ : E ≃ E)
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (ids : List E)

/-- **The faithful step at depth `r`**: priorities from (12)'s law, initial trees the maximum
spanning tree of those priorities (identifier tie-break `ids`), tree times from the same
priorities, and the depth-`r` family on the quotients (single predecessor call). -/
def algStepMST (lst : Finset E → List E) (s r : ℕ) (v : ℕ → ℕ) (prev : Family E (targetProb r))
    {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H) : TreeLaw H :=
  algOuterSel σ lst (one_le_Kof s r v) (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v))
    (fun _ => grid_ok _ (one_le_Kof s r v)) hH.2.1 (qcOf W s r v)
    (mstSel H (Kof towerC s r v) ids) (kernelOf prev hH)

include hlst in
lemma algStepMST_guarantee (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r))
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H)
    (hlam : 0 < H.minCut) :
    HasCommonGuarantee H (algStepMST σ ids lst s r v prev H hH) (targetProb (r + 1)) := by
  have hb := step_budget.choose_spec.2 s r (v r) hrs (targetProb r) le_rfl
  have hg := algOuterSel_guarantee σ hlst (one_le_Kof s r v) (Kof_ge s r v)
    (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v)) (fun _ => grid_ok _ (one_le_Kof s r v))
    hlam hH.2.1 (mstSel H (Kof towerC s r v) ids) (kernelOf prev hH) (targetProb_pos r).le
    (targetProb_le_one r) (one_le_Rof v hrs) (by unfold Kof Rof; exact hb) (qc := qcOf W s r v)
    le_rfl
  rw [targetProb_succ]
  exact hg

/-- One faithful recursive step on families. -/
def stepFamMST (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨algStepMST σ ids lst s r v prev H hH,
      algStepMST_guarantee σ hlst ids s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam), diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

/-- **The faithful tower**: the completed-prefix Section 6 base, then at every level the step with
the maximum spanning tree of its own priorities as initial trees and a single predecessor call. -/
def lawAtMST (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFamLitAlg
  | r + 1, _ => stepFamMST σ hlst ids s r v (by omega) (lawAtMST s v r (by omega))

theorem lawAtMST_succ_of_pos (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAtMST σ hlst ids s v (r + 1) h W H hH).1 =
      algStepMST σ ids lst s r v (lawAtMST σ hlst ids s v r (by omega)) H hH := by
  show (stepFamMST σ hlst ids s r v _ (lawAtMST σ hlst ids s v r _) W H hH).1 = _
  unfold stepFamMST
  simp only [hlam, ↓reduceDIte]

end Tower

/-! ### The main theorems -/

section Main

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (ids : List E)

/-- The faithful tree law at depth `s`. -/
def mainLawMST (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtMST σ hlst ids s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawMST_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawMST σ hlst ids s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact (lawAtMST σ hlst ids s v s le_rfl V G _).2

theorem main_correctness_mst (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawMST σ hlst ids s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawMST σ hlst ids s v G hpos hlam) (mainLawMST_guarantee σ hlst ids s v G hpos hlam)
    hmin hlam (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  exact ⟨h1, h2, h5⟩

theorem main_correctness_mst_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawMST σ hlst ids s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawMST σ hlst ids s v G hpos hlam) (trialsCount s)) ≤ W) :
    2 / 3 < (trials G (mainLawMST σ hlst ids s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨-, -, h5⟩ := main_correctness_mst σ hlst ids s v G hpos hlam r
  set μ := trials G (mainLawMST σ hlst ids s v G hpos hlam) (trialsCount s)
  set A := {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
    (trialsCount_pos s) ω = G.minCut}
  set C := {ω | 6 * W ≤ work ω}
  set P := {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
    (trialsCount_pos s) work W ω = G.minCut}
  have hsub : A ⊆ P ∪ C := by
    intro ω hω
    by_cases hc : 6 * W ≤ work ω
    · exact Or.inr hc
    · left
      show cappedOut _ _ _ _ _ _ _ ω = _
      unfold cappedOut
      simp only [hc, ite_false]
      exact hω
  have hA : μ.real A ≤ μ.real P + μ.real C :=
    (measureReal_mono hsub).trans (measureReal_union_le P C)
  have hC := cap_prob_le μ work hwm hW0 hWt hW
  linarith

/-- The complete procedure's law with the faithful tower. -/
noncomputable def finalLawMST (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLawMST σ hlst ids s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (finalLawMST σ hlst ids s v G hpos hV) := by
  unfold finalLawMST; split_ifs <;> infer_instance

/-- **Main correctness theorem with the faithful tower.** -/
theorem main_faithful_mst_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawMST σ hlst ids s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawMST σ hlst ids s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawMST σ hlst ids s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} := by
  refine ⟨finalOut_isCut G hV r s work W, minCut_le_finalOut G hV r s work W, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hL : finalLawMST σ hlst ids s v G hpos hV =
        trials G (mainLawMST σ hlst ids s v G hpos hlam) (trialsCount s) := by
      rw [finalLawMST, dite_eq_left h]
    rw [hL] at hwm hW
    have hm := main_correctness_mst_cap σ hlst ids s v G hpos hlam r work W hwm hW0 hWt hW
    have hset : {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} =
        {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) work W ω = G.minCut} := by
      ext ω; simp [finalOut, dite_eq_left h]
    rw [hset, hL]
    exact hm
  · have : {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} = Set.univ := by
      ext ω
      simp [finalOut, dite_eq_right h, minCut_eq_zero_of_not_spans G h]
    rw [this, probReal_univ]
    norm_num

end Main

section EdgeId

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **The faithful main theorem in the paper's order**, edges `Fin m`: occurrences and tree ties
ordered by edge identifier, and the initial trees of every step the maximum spanning tree of the
step's own priorities with the identifier tie-break (`ids = List.finRange m`). For every
multigraph with positive capacities and at least two vertices, the complete capped procedure
always returns a cut capacity (`≥ λ`) and returns `λ` with probability `> 2/3`, given the
expected-work bound. -/
theorem main_faithful_mst (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ (Fin m) s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work
      (finalLawMST (sigmaOf LevelStopE.eId) (mem_idL (m := m)) (List.finRange m) s v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawMST (sigmaOf LevelStopE.eId) (mem_idL (m := m))
      (List.finRange m) s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawMST (sigmaOf LevelStopE.eId) (mem_idL (m := m)) (List.finRange m) s v G
        hpos hV).real {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_faithful_mst_all (sigmaOf LevelStopE.eId) mem_idL (List.finRange m) s v G hpos hV r work W
    hwm hW0 hWt hW

end EdgeId

end

end ExactMinCut.MSTMain

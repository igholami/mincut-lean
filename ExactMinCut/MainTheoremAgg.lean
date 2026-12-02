import Mathlib
import ExactMinCut.Section08.AggStep
import ExactMinCut.MainTheoremPaper

/-!
# The faithful main theorem with aggregated pairs and the paper's cells

Paper reference: §7 (aggregated pairs, Lemmas 7.1–7.3), §8.2, §9, §10.

The tower of `AggStep.algOuterAgg`: at every level the instance is aggregated (non-loop endpoint
pairs, summed capacities, one geometric head count and one capacity-proportional representative
per pair, loops dropped), the initial tree is the maximum spanning tree of the pairs, and each
original edge reads its §8.2 cells. Mirrors `MainTheoremPaper`.

* `pairIds` (the pair tie-break listing), `close_algOuterAgg`, `rawStepAgg`, `algStepAgg`,
  `algStepAgg_guarantee`, `algStepAgg_apply` (the step law is the §8.2 generation pushed through
  the selection, loops generating nothing), `close_rawStepAgg`, `stepRefAgg`, `stepFamAgg`.
* `lawAtAggB B0`, `mainLawAggB`, `main_correctness_aggB`, `main_correctness_aggB_cap`,
  `finalLawAggB`, **`main_faithful_aggB_all`**, `tower_close_aggB`, `close_mainLawAggB`,
  `hclose_of_family_agg`.
* Base `baseFamLitAlg`: `lawAtAgg`, `mainLawAgg`, `main_correctness_agg`,
  `main_correctness_agg_cap`, `finalLawAgg`, **`main_faithful_paperAgg_all`**,
  **`main_faithful_paperAgg`**, `tower_close_agg`, `close_mainLawAgg`.

The pair tie-break listing `pairIds` is `Finset.univ.toList` of the pair type (a fixed listing; the
paper's "tree-edge identifiers" for pairs are not otherwise specified). As before, the sole
remaining hypothesis is the expected-work bound.
-/

namespace ExactMinCut.AggMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Probability
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStep ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.TieMain ExactMinCut.StopMain ExactMinCut.StopExact
  ExactMinCut.Section09.CompSched ExactMinCut.Section10.LevelStopE4 ExactMinCut.OrderMain
  ExactMinCut.MSTMain ExactMinCut.TowerMST ExactMinCut.Section10.RecursionProgram
  ExactMinCut.Section10.DepthConcrete ExactMinCut.Bridge82 ExactMinCut.AggStep Real
open scoped ENNReal NNReal

noncomputable section

/-- The pair tie-break listing: every pair once. -/
def pairIds {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (H : Multigraph W E) : List (Pairs H) :=
  (univ : Finset (Pairs H)).toList

lemma mem_pairIds {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (H : Multigraph W E) (f : Pairs H) : f ∈ pairIds H := by
  simp [pairIds]

section Step

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {p p' : ℝ} (lst : Finset E → List E)

/-- **The aggregated step is Lipschitz in its kernel.** -/
theorem close_algOuterAgg (σ : E ≃ E) {K : ℕ} (hK : 1 ≤ K) (hpos : ∀ a, 0 < G.cap a) (qc : ℝ)
    (ids : List (Pairs G)) {P : ForestKernel G p} {P' : ForestKernel G p'} {ε : ℝ≥0∞}
    (h : KClose P P' ε) :
    Close (algOuterAgg σ lst hK hpos qc ids P).μ (algOuterAgg σ lst hK hpos qc ids P').μ ε :=
  close_sum_pmf (aggLaw hpos) fun ω =>
    close_algLawSO lst σ hK (paper_grid_ok hK (aggA_pos hK hpos ids ω)) qc _ _ h

end Step

section RawStep

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) (lst : Finset E → List E)

/-- The aggregated step applied to **any** family. -/
def rawStepAgg (s r : ℕ) (v : ℕ → ℕ) {q : ℝ} (prev : Family E q) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hH : Good H) : TreeLaw H :=
  algOuterAgg σ lst (one_le_Kof s r v) hH.2.1 (qcOf W s r v) (pairIds H) (kernelOf prev hH)

/-- **The faithful aggregated step at depth `r`.** -/
abbrev algStepAgg (s r : ℕ) (v : ℕ → ℕ) (prev : Family E (targetProb r)) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hH : Good H) : TreeLaw H :=
  rawStepAgg σ lst s r v prev H hH

variable {lst} in
lemma algStepAgg_guarantee (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H (algStepAgg σ lst s r v prev H hH) (targetProb (r + 1)) := by
  have hb := step_budget.choose_spec.2 s r (v r) hrs (targetProb r) le_rfl
  have hg := algOuterAgg_guarantee σ hlst (one_le_Kof s r v) (Kof_ge s r v) hlam hH.2.1
    (pairIds H) (kernelOf prev hH) (targetProb_pos r).le (targetProb_le_one r) (one_le_Rof v hrs)
    (by unfold Kof Rof; exact hb) (qc := qcOf W s r v) le_rfl
  rw [targetProb_succ]
  exact hg

variable {lst} in
/-- **The aggregated step's law is the §8.2 generation pushed through the selection.** -/
theorem algStepAgg_apply (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (s r : ℕ) (v : ℕ → ℕ)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hH : Good H) (S : Set (Finset E)) :
    (algStepAgg σ lst s r v prev H hH).μ S =
      Ex (aggLaw hH.2.1) fun ω => ∫⁻ n, kerL (Kof towerC s r v) (kernelOf prev hH)
          (selListAllO (fun r => σ (slotEdge r)) lst lst H (Kof towerC s r v) (qcOf W s r v)
            (fun b => gridSet (aggA H (Kof towerC s r v) (pairIds H) ω b) (1024 * Kof towerC s r v))
            (aggTr H (Kof towerC s r v) (pairIds H) ω) (aggTimes H (Kof towerC s r v) ω)
            (embP (aggA H (Kof towerC s r v) (pairIds H) ω) (1024 * Kof towerC s r v)
              (dropRows (loops H) n))) S
        ∂(TZero.lowLaw (paperMean H.cap (aggA H (Kof towerC s r v) (pairIds H) ω)
          (1024 * Kof towerC s r v))) :=
  algOuterAgg_apply σ hlst (one_le_Kof s r v) hH.2.1 (qcOf W s r v) (mem_pairIds H)
    (kernelOf prev hH) S

/-- **The aggregated step is `1`-Lipschitz in its family.** -/
theorem close_rawStepAgg (s r : ℕ) (v : ℕ → ℕ) {q q' : ℝ} {F : Family E q} {F' : Family E q'}
    {ε : ℝ≥0∞} (h : FamClose F F' ε) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hH : Good H) :
    Close (rawStepAgg σ lst s r v F H hH).μ (rawStepAgg σ lst s r v F' H hH).μ ε :=
  close_algOuterAgg lst σ (one_le_Kof s r v) hH.2.1 _ _ (kclose_kernelOf h hH)

/-- The reference law for a machine level with inner laws `F`. -/
def stepRefAgg (s r : ℕ) (v : ℕ → ℕ) {q : ℝ} (F : Family E q) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hH : Good H) : Measure (Finset E) :=
  if hlam : 0 < H.minCut then (rawStepAgg σ lst s r v F H hH).μ
  else (diracLaw H (card_one_of_good hH hlam)).μ

variable {lst} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- One aggregated recursive step on families. -/
def stepFamAgg (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨algStepAgg σ lst s r v prev H hH, algStepAgg_guarantee σ hlst s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam), diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

end RawStep

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (σ : E ≃ E)
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **The faithful tower over the base family `B0`**: `B0` at depth `0`, then the faithful step
(MST initial trees, one predecessor call, aggregated pairs and the paper's §8.2 cells) at every level. -/
def lawAtAggB (B0 : Family E (targetProb 0)) (s : ℕ) (v : ℕ → ℕ) :
    (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => B0
  | r + 1, _ => stepFamAgg σ hlst s r v (by omega) (lawAtAggB B0 s v r (by omega))

end Tower

section Main

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
  (B0 : Family E (targetProb 0))

/-- The faithful tree law at depth `s`. -/
def mainLawAggB (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtAggB σ hlst B0 s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawAggB_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawAggB σ hlst B0 s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact (lawAtAggB σ hlst B0 s v s le_rfl V G _).2

theorem main_correctness_aggB (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawAggB σ hlst B0 s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawAggB σ hlst B0 s v G hpos hlam) (mainLawAggB_guarantee σ hlst B0 s v G hpos hlam)
    hmin hlam (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  exact ⟨h1, h2, h5⟩

theorem main_correctness_aggB_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawAggB σ hlst B0 s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawAggB σ hlst B0 s v G hpos hlam) (trialsCount s)) ≤ W) :
    2 / 3 < (trials G (mainLawAggB σ hlst B0 s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨-, -, h5⟩ := main_correctness_aggB σ hlst B0 s v G hpos hlam r
  set μ := trials G (mainLawAggB σ hlst B0 s v G hpos hlam) (trialsCount s)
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
noncomputable def finalLawAggB (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLawAggB σ hlst B0 s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (finalLawAggB σ hlst B0 s v G hpos hV) := by
  unfold finalLawAggB; split_ifs <;> infer_instance

/-- **Main correctness theorem with the faithful tower.** -/
theorem main_faithful_aggB_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawAggB σ hlst B0 s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawAggB σ hlst B0 s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawAggB σ hlst B0 s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} := by
  refine ⟨finalOut_isCut G hV r s work W, minCut_le_finalOut G hV r s work W, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hL : finalLawAggB σ hlst B0 s v G hpos hV =
        trials G (mainLawAggB σ hlst B0 s v G hpos hlam) (trialsCount s) := by
      rw [finalLawAggB, dite_eq_left h]
    rw [hL] at hwm hW
    have hm := main_correctness_aggB_cap σ hlst B0 s v G hpos hlam r work W hwm hW0 hWt hW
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


section TowerClose

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) {lst : Finset E → List E}
variable (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)


/-- **The one-call tower.** Let the machine's laws `M r` (families of tree laws, any guarantee
parameter) satisfy: depth `0` is `ε₀`-close to the base family, and each machine level is
`δ_r`-close to the faithful step applied to the machine's own depth-`r` laws (`stepRefAgg`). Then
depth `r ≤ s` is within `ε₀ + ∑_{l<r} δ_l` of the aggregated tower `lawAtAggB B0` on every
instance. -/
theorem tower_close_aggB (B0 : Family E (targetProb 0)) (s : ℕ) (v : ℕ → ℕ) {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r))
    {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (h0 : FamClose (M 0) B0 ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRefAgg σ lst s r v (M r) H hH) (δ r)) :
    ∀ r (hr : r ≤ s), FamClose (M r) (lawAtAggB σ hlst B0 s v r hr)
      (ε₀ + ∑ l ∈ Finset.range r, δ l) := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    exact h0
  | succ r ih =>
    intro hr W _ _ H hH
    have hprev := ih (by omega)
    have hm := hstep r (by omega) W H hH
    show Close (M (r + 1) W H hH).1.μ
      (stepFamAgg σ hlst s r v (by omega) (lawAtAggB σ hlst B0 s v r (by omega)) W H hH).1.μ _
    unfold stepFamAgg stepRefAgg at *
    by_cases hlam : 0 < H.minCut
    · simp only [hlam, ↓reduceDIte] at hm ⊢
      have hc := close_rawStepAgg σ lst s r v hprev H hH
      refine (Close.trans hm hc).mono (le_of_eq ?_)
      rw [Finset.sum_range_succ]; ring
    · simp only [hlam, ↓reduceDIte] at hm ⊢
      exact hm.mono (by rw [Finset.sum_range_succ]; exact le_add_self.trans le_add_self)

/-- **Closeness to the faithful main law.** Under the hypotheses of `tower_close_mst`, the machine's
depth-`s` law on `G` is within `ε₀ + ∑_{l<s} δ_l` of `mainLawAggB`. -/
theorem close_mainLawAggB (B0 : Family E (targetProb 0)) {V : Type} [Fintype V] [DecidableEq V] (s : ℕ) (v : ℕ → ℕ)
    {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r)) {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞}
    (h0 : FamClose (M 0) B0 ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRefAgg σ lst s r v (M r) H hH) (δ r))
    (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (hG : Good G) :
    Close (M s V G hG).1.μ (mainLawAggB σ hlst B0 s v G hpos hlam).μ
      (ε₀ + ∑ l ∈ Finset.range s, δ l) :=
  tower_close_aggB σ hlst B0 s v M h0 hstep s le_rfl V G hG

/-- **`hclose` from the machine family.** If the law of the machine's tree map `tr` on `G` is the
machine's depth-`s` law `M s` (on every `Good` proof), the tower hypotheses give the closeness
hypothesis `hclose` of `MainTheoremMachineMST.machine_prog_two_thirds_logG` against `mainLawAggB`,
with `ε = ε₀ + ∑_{l<s} δ_l`. -/
theorem hclose_of_family_agg (B0 : Family E (targetProb 0)) {V : Type} [Fintype V] [DecidableEq V]
    (s : ℕ) (v : ℕ → ℕ) {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r)) {ε₀ : ℝ≥0∞}
    {δ : ℕ → ℝ≥0∞} (h0 : FamClose (M 0) B0 ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRefAgg σ lst s r v (M r) H hH) (δ r))
    (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V)
    {tr : (ℕ → Bool) → Finset E}
    (htrM : ∀ hG : Good G, ExactMinCut.Model.coins.map tr = (M s V G hG).1.μ) :
    ∀ h : G.Spans univ, Close (ExactMinCut.Model.coins.map tr)
      (mainLawAggB σ hlst B0 s v G hpos (minCut_pos_of_spans G hpos hV h)).μ
      (ε₀ + ∑ l ∈ Finset.range s, δ l) := by
  intro h
  have hlam := minCut_pos_of_spans G hpos hV h
  have hG : Good G := ⟨Fintype.card_pos_iff.1 (by omega), hpos, Or.inr hlam⟩
  rw [htrM hG]
  exact close_mainLawAggB σ hlst B0 s v M h0 hstep G hpos hlam hG

end TowerClose




/-! ### The base `baseFamLitAlg` -/

section MainBase

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **The aggregated tower** over the base `baseFamLitAlg`. -/
abbrev lawAtAgg [Nonempty E] (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r) :=
  lawAtAggB σ hlst baseFamLitAlg s v

/-- The aggregated tree law at depth `s`. -/
abbrev mainLawAgg (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  mainLawAggB σ hlst baseFamLitAlg s v G hpos hlam

theorem main_correctness_agg (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawAgg σ hlst s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} :=
  main_correctness_aggB σ hlst baseFamLitAlg s v G hpos hlam r

theorem main_correctness_agg_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawAgg σ hlst s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawAgg σ hlst s v G hpos hlam) (trialsCount s)) ≤ W) :
    2 / 3 < (trials G (mainLawAgg σ hlst s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} :=
  main_correctness_aggB_cap σ hlst baseFamLitAlg s v G hpos hlam r work W hwm hW0 hWt hW

/-- The complete procedure's law with the aggregated tower. -/
abbrev finalLawAgg (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  finalLawAggB σ hlst baseFamLitAlg s v G hpos hV

/-- **Main correctness theorem with the aggregated tower.** -/
theorem main_faithful_paperAgg_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawAgg σ hlst s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawAgg σ hlst s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawAgg σ hlst s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_faithful_aggB_all σ hlst baseFamLitAlg s v G hpos hV r work W hwm hW0 hWt hW

end MainBase

section TowerBase

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) {lst : Finset E → List E}
variable (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **The one-call tower against `lawAtAgg`.** -/
theorem tower_close_agg (s : ℕ) (v : ℕ → ℕ) {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r))
    {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (h0 : FamClose (M 0) (baseFamLitAlg (E := E)) ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRefAgg σ lst s r v (M r) H hH) (δ r)) :
    ∀ r (hr : r ≤ s), FamClose (M r) (lawAtAgg σ hlst s v r hr)
      (ε₀ + ∑ l ∈ Finset.range r, δ l) :=
  tower_close_aggB σ hlst baseFamLitAlg s v M h0 hstep

/-- **Closeness to the aggregated main law.** -/
theorem close_mainLawAgg {V : Type} [Fintype V] [DecidableEq V] (s : ℕ) (v : ℕ → ℕ)
    {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r)) {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞}
    (h0 : FamClose (M 0) (baseFamLitAlg (E := E)) ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRefAgg σ lst s r v (M r) H hH) (δ r))
    (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (hG : Good G) :
    Close (M s V G hG).1.μ (mainLawAgg σ hlst s v G hpos hlam).μ
      (ε₀ + ∑ l ∈ Finset.range s, δ l) :=
  close_mainLawAggB σ hlst baseFamLitAlg s v M h0 hstep G hpos hlam hG

end TowerBase

section EdgeId

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **The faithful main theorem with aggregated pairs and the paper's §8.2 cells**, edges
`Fin m`: at every level the instance is aggregated into non-loop endpoint pairs (summed
capacities, one priority and one capacity-proportional representative per pair, loops dropped),
the initial tree is the maximum spanning tree of the pairs, occurrences and tree ties are ordered
by edge identifier, and every original edge's occurrences are generated on its own cells. For
every multigraph with positive capacities and at least two vertices, the complete capped procedure
always returns a cut capacity (`≥ λ`) and returns `λ` with probability `> 2/3`, given the
expected-work bound. -/
theorem main_faithful_paperAgg (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ (Fin m) s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work
      (finalLawAgg (sigmaOf LevelStopE.eId) (mem_idL (m := m)) s v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawAgg (sigmaOf LevelStopE.eId) (mem_idL (m := m)) s v G hpos hV)
      ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawAgg (sigmaOf LevelStopE.eId) (mem_idL (m := m)) s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_faithful_paperAgg_all (sigmaOf LevelStopE.eId) mem_idL s v G hpos hV r work W
    hwm hW0 hWt hW

end EdgeId

end

end ExactMinCut.AggMain

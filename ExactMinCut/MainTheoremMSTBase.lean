import Mathlib
import ExactMinCut.TowerMST

/-!
# The faithful tower over an arbitrary base family

Paper reference: §6 (the base distribution at depth `0`), §10.

`MSTMain.lawAtMST` uses the base family `baseFamLitAlg` (`CompletedPrefix`). That family runs
Section 6 on the aggregated loop-free graph with the *ideal* scale law `testPMF`, and its stored
tree `T₀` is a non-constructive choice (`hex.choose`, any spanning tree). The machine's Section 6
program (`Section6Raw2.sec6Raw2_law`) has an exact law, but a different one: the scale law is the
machine's `μ0W` and the stored tree is the maximum spanning tree `T.image firstRep`. These two
laws differ (an empty completed prefix returns the stored tree), so no closeness `h0` to
`baseFamLitAlg` holds in general.

The step and its guarantee do not depend on the base family beyond its guarantee `targetProb 0`.
This file makes the base family a parameter, so that `h0` can target a machine-faithful base
family.

* `lawAtB B0`, `lawAtB_baseFamLitAlg` (it is `lawAtMST` for `B0 = baseFamLitAlg`).
* `mainLawB`, `mainLawB_guarantee`, `main_correctness_B`, `main_correctness_B_cap`, `finalLawB`,
  `main_faithful_B_all`: the faithful main theorem for every base family with the guarantee.
* `tower_close_B`, `close_mainLawB`: the one-call tower against `lawAtB B0`.
* `hclose_of_family`: if `coins.map tr` is the machine's depth-`s` law, the tower hypotheses give
  `hclose` against `mainLawB B0` with `ε = ε₀ + ∑ δ_l`. This is the input of
  `MainTheoremMachineMST.machine_prog_two_thirds_logG`.

**What `h0` needs (not done).** A machine-faithful base family `B0` on every instance `H` of the
recursion (quotients, with loops and parallel edges), with its guarantee, and a machine base
program whose law is close to it:
1. **Aggregation on the machine** (missing). `sec6Raw2_law` takes a loop-free simple pair graph
   with its pair table and summed capacities. Deleting loops and aggregating parallel edges of the
   quotient (`loopDel`, `aggG`, `aggPair`) has no verified program.
2. **Distinct pair capacities** (resolved). `TieWeights.sec6Raw2_law_tie` removes the
   distinctness hypothesis (`msfB` breaks ties by edge index).
3. **The guarantee of the machine law.** `fullAlg` with the machine scale law `μ0W` has Corollary
   6.2 (`Section6Final.fullAlg_cor_6_2_machineW`). The remaining chain (repair, relabelling through
   the aggregation, `targetProb 0 = 1/200`) as in `baseLitPosAlg` has to be redone for `μ0W` and
   the MST stored tree.
-/

namespace ExactMinCut.MSTBase

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Probability
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStep ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.TieMain ExactMinCut.StopMain ExactMinCut.StopExact
  ExactMinCut.Section09.CompSched ExactMinCut.Section10.LevelStopE4 ExactMinCut.OrderMain
  ExactMinCut.MSTMain ExactMinCut.TowerMST ExactMinCut.Section10.RecursionProgram
  ExactMinCut.Section10.DepthConcrete Real
open scoped ENNReal NNReal

noncomputable section

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (σ : E ≃ E)
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (ids : List E)

/-- **The faithful tower over the base family `B0`**: `B0` at depth `0`, then the faithful step
(MST initial trees, one predecessor call) at every level. -/
def lawAtB (B0 : Family E (targetProb 0)) (s : ℕ) (v : ℕ → ℕ) :
    (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => B0
  | r + 1, _ => stepFamMST σ hlst ids s r v (by omega) (lawAtB B0 s v r (by omega))

/-- With the base family `baseFamLitAlg` it is `lawAtMST`. -/
theorem lawAtB_baseFamLitAlg (s : ℕ) (v : ℕ → ℕ) :
    ∀ r (h : r ≤ s), lawAtB σ hlst ids baseFamLitAlg s v r h = lawAtMST σ hlst ids s v r h
  | 0, _ => rfl
  | r + 1, h => by
    show stepFamMST σ hlst ids s r v _ (lawAtB σ hlst ids baseFamLitAlg s v r _) =
      stepFamMST σ hlst ids s r v _ (lawAtMST σ hlst ids s v r _)
    rw [lawAtB_baseFamLitAlg s v r]

end Tower

section Main

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (ids : List E)
  (B0 : Family E (targetProb 0))

/-- The faithful tree law at depth `s`. -/
def mainLawB (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtB σ hlst ids B0 s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawB_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawB σ hlst ids B0 s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact (lawAtB σ hlst ids B0 s v s le_rfl V G _).2

theorem main_correctness_B (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawB σ hlst ids B0 s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawB σ hlst ids B0 s v G hpos hlam) (mainLawB_guarantee σ hlst ids B0 s v G hpos hlam)
    hmin hlam (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  exact ⟨h1, h2, h5⟩

theorem main_correctness_B_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawB σ hlst ids B0 s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawB σ hlst ids B0 s v G hpos hlam) (trialsCount s)) ≤ W) :
    2 / 3 < (trials G (mainLawB σ hlst ids B0 s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨-, -, h5⟩ := main_correctness_B σ hlst ids B0 s v G hpos hlam r
  set μ := trials G (mainLawB σ hlst ids B0 s v G hpos hlam) (trialsCount s)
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
noncomputable def finalLawB (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLawB σ hlst ids B0 s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (finalLawB σ hlst ids B0 s v G hpos hV) := by
  unfold finalLawB; split_ifs <;> infer_instance

/-- **Main correctness theorem with the faithful tower.** -/
theorem main_faithful_B_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawB σ hlst ids B0 s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawB σ hlst ids B0 s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawB σ hlst ids B0 s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} := by
  refine ⟨finalOut_isCut G hV r s work W, minCut_le_finalOut G hV r s work W, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hL : finalLawB σ hlst ids B0 s v G hpos hV =
        trials G (mainLawB σ hlst ids B0 s v G hpos hlam) (trialsCount s) := by
      rw [finalLawB, dite_eq_left h]
    rw [hL] at hwm hW
    have hm := main_correctness_B_cap σ hlst ids B0 s v G hpos hlam r work W hwm hW0 hWt hW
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
variable (σ : E ≃ E) {lst : Finset E → List E} (ids : List E)
variable (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)


/-- **The one-call tower.** Let the machine's laws `M r` (families of tree laws, any guarantee
parameter) satisfy: depth `0` is `ε₀`-close to the base family, and each machine level is
`δ_r`-close to the faithful step applied to the machine's own depth-`r` laws (`stepRef`). Then
depth `r ≤ s` is within `ε₀ + ∑_{l<r} δ_l` of the faithful tower `lawAtMST` on every instance. -/
theorem tower_close_B (B0 : Family E (targetProb 0)) (s : ℕ) (v : ℕ → ℕ) {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r))
    {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (h0 : FamClose (M 0) B0 ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRef σ lst ids s r v (M r) H hH) (δ r)) :
    ∀ r (hr : r ≤ s), FamClose (M r) (lawAtB σ hlst ids B0 s v r hr)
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
      (stepFamMST σ hlst ids s r v (by omega) (lawAtB σ hlst ids B0 s v r (by omega)) W H hH).1.μ _
    unfold stepFamMST stepRef at *
    by_cases hlam : 0 < H.minCut
    · simp only [hlam, ↓reduceDIte] at hm ⊢
      have hc := close_rawStepMST σ lst ids s r v hprev H hH
      refine (Close.trans hm hc).mono (le_of_eq ?_)
      rw [Finset.sum_range_succ]; ring
    · simp only [hlam, ↓reduceDIte] at hm ⊢
      exact hm.mono (by rw [Finset.sum_range_succ]; exact le_add_self.trans le_add_self)

/-- **Closeness to the faithful main law.** Under the hypotheses of `tower_close_mst`, the machine's
depth-`s` law on `G` is within `ε₀ + ∑_{l<s} δ_l` of `mainLawMST` — the hypothesis `hclose` of
`MainTheoremMachineMST.machine_prog_two_thirds_log_mst`. -/
theorem close_mainLawB (B0 : Family E (targetProb 0)) {V : Type} [Fintype V] [DecidableEq V] (s : ℕ) (v : ℕ → ℕ)
    {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r)) {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞}
    (h0 : FamClose (M 0) B0 ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRef σ lst ids s r v (M r) H hH) (δ r))
    (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (hG : Good G) :
    Close (M s V G hG).1.μ (mainLawB σ hlst ids B0 s v G hpos hlam).μ
      (ε₀ + ∑ l ∈ Finset.range s, δ l) :=
  tower_close_B σ ids hlst B0 s v M h0 hstep s le_rfl V G hG

/-- **`hclose` from the machine family.** If the law of the machine's tree map `tr` on `G` is the
machine's depth-`s` law `M s` (on every `Good` proof), the tower hypotheses give the closeness
hypothesis `hclose` of `MainTheoremMachineMST.machine_prog_two_thirds_logG` against `mainLawB`,
with `ε = ε₀ + ∑_{l<s} δ_l`. -/
theorem hclose_of_family (B0 : Family E (targetProb 0)) {V : Type} [Fintype V] [DecidableEq V]
    (s : ℕ) (v : ℕ → ℕ) {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r)) {ε₀ : ℝ≥0∞}
    {δ : ℕ → ℝ≥0∞} (h0 : FamClose (M 0) B0 ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRef σ lst ids s r v (M r) H hH) (δ r))
    (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V)
    {tr : (ℕ → Bool) → Finset E}
    (htrM : ∀ hG : Good G, ExactMinCut.Model.coins.map tr = (M s V G hG).1.μ) :
    ∀ h : G.Spans univ, Close (ExactMinCut.Model.coins.map tr)
      (mainLawB σ hlst ids B0 s v G hpos (minCut_pos_of_spans G hpos hV h)).μ
      (ε₀ + ∑ l ∈ Finset.range s, δ l) := by
  intro h
  have hlam := minCut_pos_of_spans G hpos hV h
  have hG : Good G := ⟨Fintype.card_pos_iff.1 (by omega), hpos, Or.inr hlam⟩
  rw [htrM hG]
  exact close_mainLawB σ ids hlst B0 s v M h0 hstep G hpos hlam hG

end TowerClose

end

end ExactMinCut.MSTBase

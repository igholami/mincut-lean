import Mathlib

/-!
# Markov's inequality restricted to an analysis event

Paper reference: proof of Corollary 6.2 (§6.4): "For a nonnegative integer `r` and a fixed
original-edge set `B`, Markov's inequality on the event `E` gives
`P[|T ∩ B| ≤ r] ≥ 1 - 1/2000 - 101 c(B) / (50 (r+1) λ)`."

`markov_on_event`: if `P[Eᶜ] ≤ δ` and `E[1_E N] ≤ b` for a natural-valued `N`, then
`P[N ≤ r] ≥ 1 - δ - b/(r+1)`.
-/

namespace ExactMinCut.Section06

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Markov's inequality on an event. All quantities are real; `N` is natural-valued. -/
theorem markov_on_event {E : Set Ω} (_hE : MeasurableSet E) {N : Ω → ℕ} (hN : Measurable N)
    {δ b : ℝ} (hδ : μ.real Eᶜ ≤ δ) (hb : ∫ ω, E.indicator (fun ω => (N ω : ℝ)) ω ∂μ ≤ b)
    (hint : Integrable (E.indicator fun ω => (N ω : ℝ)) μ) (r : ℕ) :
    1 - δ - b / (r + 1) ≤ μ.real {ω | N ω ≤ r} := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  -- `{N > r} ⊆ Eᶜ ∪ (E ∩ {N ≥ r+1})`
  have hmeasN : MeasurableSet {ω | r + 1 ≤ N ω} := measurableSet_le measurable_const hN
  have hsplit : {ω | N ω ≤ r}ᶜ ⊆ Eᶜ ∪ (E ∩ {ω | r + 1 ≤ N ω}) := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    by_cases h : ω ∈ E
    · exact Or.inr ⟨h, show r + 1 ≤ N ω by omega⟩
    · exact Or.inl h
  -- Markov on the indicator
  have hmarkov : (r + 1 : ℝ) * μ.real (E ∩ {ω | r + 1 ≤ N ω}) ≤
      ∫ ω, E.indicator (fun ω => (N ω : ℝ)) ω ∂μ := by
    have hnn : 0 ≤ᵐ[μ] E.indicator (fun ω => (N ω : ℝ)) :=
      Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) ω
    have hM := mul_meas_ge_le_integral_of_nonneg hnn hint (r + 1 : ℝ)
    have hsub : E ∩ {ω | r + 1 ≤ N ω} ⊆
        {ω | (r + 1 : ℝ) ≤ E.indicator (fun ω => (N ω : ℝ)) ω} := by
      intro ω ⟨hωE, hωN⟩
      have hωN' : r + 1 ≤ N ω := hωN
      show (r + 1 : ℝ) ≤ E.indicator (fun ω => (N ω : ℝ)) ω
      rw [Set.indicator_of_mem hωE]
      exact_mod_cast hωN'
    have hmono := measureReal_mono hsub (μ := μ)
    nlinarith
  have hcomp : μ.real {ω | N ω ≤ r}ᶜ ≤ δ + b / (r + 1) := by
    calc μ.real {ω | N ω ≤ r}ᶜ ≤ μ.real (Eᶜ ∪ (E ∩ {ω | r + 1 ≤ N ω})) :=
          measureReal_mono hsplit
      _ ≤ μ.real Eᶜ + μ.real (E ∩ {ω | r + 1 ≤ N ω}) := measureReal_union_le _ _
      _ ≤ δ + b / (r + 1) := by
        gcongr
        rw [le_div_iff₀ hr]; linarith
  have hmeas : MeasurableSet {ω | N ω ≤ r} := measurableSet_le hN measurable_const
  have := probReal_compl_eq_one_sub hmeas (μ := μ)
  linarith

end ExactMinCut.Section06

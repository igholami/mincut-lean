import Mathlib
import ExactMinCut.Section06.MarkovOnEvent
import ExactMinCut.Section06.Numerics

/-!
# Corollary 6.2 (three base probabilities), from the bound of Lemma 6.1

Paper reference: §6.4, Corollary 6.2 and its proof. Lemma 6.1 provides an event `E` with
`P[Eᶜ] ≤ δ` and, for every fixed labelling `z ∈ [0,1]^E`, `E[1_E ∑_{e∈T} z_e] ≤ (101/(50λ)) ∑ c_e z_e`.
With `z = 1_B` this gives `E[1_E |T ∩ B|] ≤ 101 c(B)/(50λ)`; Markov's inequality on `E` gives
`P[|T ∩ B| ≤ r] ≥ 1 − δ − 101 c(B)/(50(r+1)λ)`.

This file proves the corollary **from the conclusion of Lemma 6.1 taken as a hypothesis**.

* `cor_6_2_general`: the displayed bound for every `r` and `B`.
* `cor_6_2`: with `δ = 1/2000`, the three probabilities `97/10000` (avoid sets of capacity
  `≤ .49λ`), `2521/10000` (at most one edge of sets of capacity `≤ .74λ`), and `> 326/1000`
  (at most two edges of a minimum cut).
-/

namespace ExactMinCut.Section06

open MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [DecidableEq α]

/-- The general bound. -/
theorem cor_6_2_general {E : Set Ω} (hE : MeasurableSet E) {T : Ω → Finset α} (B : Finset α)
    (hT : Measurable fun ω => (T ω ∩ B).card) {δ lam cB : ℝ} (hlam : 0 < lam)
    (hδ : μ.real Eᶜ ≤ δ)
    (h61 : ∫ ω, E.indicator (fun ω => ((T ω ∩ B).card : ℝ)) ω ∂μ ≤ 101 / (50 * lam) * cB)
    (hint : Integrable (E.indicator fun ω => ((T ω ∩ B).card : ℝ)) μ) (r : ℕ) :
    1 - δ - 101 * cB / (50 * (r + 1) * lam) ≤ μ.real {ω | (T ω ∩ B).card ≤ r} := by
  have h := markov_on_event hE hT hδ h61 hint r
  have : 101 / (50 * lam) * cB / (r + 1) = 101 * cB / (50 * (r + 1) * lam) := by
    field_simp
  linarith

/-- **Corollary 6.2.** -/
theorem cor_6_2 {E : Set Ω} (hE : MeasurableSet E) {T : Ω → Finset α} {lam : ℝ} (hlam : 0 < lam)
    (hδ : μ.real Eᶜ ≤ 1 / 2000)
    (B₀ B₁ B₂ : Finset α) {c₀ c₁ c₂ : ℝ}
    (hT₀ : Measurable fun ω => (T ω ∩ B₀).card) (hT₁ : Measurable fun ω => (T ω ∩ B₁).card)
    (hT₂ : Measurable fun ω => (T ω ∩ B₂).card)
    (hb₀ : ∫ ω, E.indicator (fun ω => ((T ω ∩ B₀).card : ℝ)) ω ∂μ ≤ 101 / (50 * lam) * c₀)
    (hb₁ : ∫ ω, E.indicator (fun ω => ((T ω ∩ B₁).card : ℝ)) ω ∂μ ≤ 101 / (50 * lam) * c₁)
    (hb₂ : ∫ ω, E.indicator (fun ω => ((T ω ∩ B₂).card : ℝ)) ω ∂μ ≤ 101 / (50 * lam) * c₂)
    (hi₀ : Integrable (E.indicator fun ω => ((T ω ∩ B₀).card : ℝ)) μ)
    (hi₁ : Integrable (E.indicator fun ω => ((T ω ∩ B₁).card : ℝ)) μ)
    (hi₂ : Integrable (E.indicator fun ω => ((T ω ∩ B₂).card : ℝ)) μ)
    (hc₀ : c₀ ≤ 49 / 100 * lam) (hc₁ : c₁ ≤ 37 / 50 * lam) (hc₂ : c₂ ≤ lam) :
    97 / 10000 ≤ μ.real {ω | (T ω ∩ B₀).card ≤ 0} ∧
      2521 / 10000 ≤ μ.real {ω | (T ω ∩ B₁).card ≤ 1} ∧
      326 / 1000 < μ.real {ω | (T ω ∩ B₂).card ≤ 2} := by
  have g₀ := cor_6_2_general hE B₀ hT₀ hlam hδ hb₀ hi₀ 0
  have g₁ := cor_6_2_general hE B₁ hT₁ hlam hδ hb₁ hi₁ 1
  have g₂ := cor_6_2_general hE B₂ hT₂ hlam hδ hb₂ hi₂ 2
  have k₀ : 101 * c₀ / (50 * ((0 : ℕ) + 1) * lam) ≤ 101 * (49 / 100) / (50 * 1) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; nlinarith
  have k₁ : 101 * c₁ / (50 * ((1 : ℕ) + 1) * lam) ≤ 101 * (37 / 50) / (50 * 2) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; nlinarith
  have k₂ : 101 * c₂ / (50 * ((2 : ℕ) + 1) * lam) ≤ 101 * 1 / (50 * 3) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; nlinarith
  have n₀ := cor_6_2_avoid
  have n₁ := cor_6_2_one
  have n₂ := cor_6_2_two
  refine ⟨by linarith, by linarith, by linarith⟩

end ExactMinCut.Section06

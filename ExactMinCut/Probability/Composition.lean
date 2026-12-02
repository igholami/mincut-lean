import Mathlib

/-!
# Composing an outer randomized stage with fresh inner randomness

Paper reference: §8 ("A recursive call receives a quotient determined by its parent's randomness and
uses fresh randomness of its own. Thus its guarantees apply conditionally on the complete parent
history."), proof of Theorem 9.9, §10.2 ("All expected local bounds hold uniformly conditional on
every quotient history, so no independence of work across levels is needed").

The law of a two-stage computation is `μ.bind κ`, where `μ` is the law of the outer history and
`κ h` is the law of the inner stage given history `h` (a Markov kernel: fresh randomness).

* `bind_ge_of_forall`: if `P_μ[G] ≥ a` and `κ h A ≥ b` for every `h ∈ G`, then `(μ.bind κ) A ≥ a b`.
* `bind_ge_setLIntegral`: `(μ.bind κ) A ≥ ∫⁻_{h ∈ G} κ h A`.
* `lintegral_bind_le`: expected total work is the outer expectation of the conditional expected
  inner work: `∫ f d(μ.bind κ) = ∫ (∫ f dκ h) dμ`; a uniform conditional bound needs no
  independence.
-/

namespace ExactMinCut.Probability

open MeasureTheory ProbabilityTheory

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- The two-stage law dominates the integral of the conditional probability over a good set. -/
theorem bind_ge_setLIntegral (μ : Measure Ω₁) (κ : Kernel Ω₁ Ω₂) {A : Set Ω₂}
    (hA : MeasurableSet A) (G : Set Ω₁) :
    ∫⁻ h in G, κ h A ∂μ ≤ (μ.bind κ) A := by
  rw [Measure.bind_apply hA κ.measurable.aemeasurable]
  exact setLIntegral_le_lintegral G _

/-- **Composition with a uniform conditional bound.** -/
theorem bind_ge_of_forall (μ : Measure Ω₁) (κ : Kernel Ω₁ Ω₂) {A : Set Ω₂}
    (hA : MeasurableSet A) {G : Set Ω₁} (hG : MeasurableSet G) {a b : ENNReal}
    (hGa : a ≤ μ G) (hb : ∀ h ∈ G, b ≤ κ h A) :
    a * b ≤ (μ.bind κ) A := by
  refine le_trans ?_ (bind_ge_setLIntegral μ κ hA G)
  calc a * b ≤ μ G * b := mul_le_mul_left hGa b
    _ = ∫⁻ _h in G, b ∂μ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ h in G, κ h A ∂μ := setLIntegral_mono' hG hb

/-- **Conditional expected work.** The expected total cost of a two-stage computation is the
outer expectation of the conditional expected inner cost. -/
theorem lintegral_bind_eq (μ : Measure Ω₁) (κ : Kernel Ω₁ Ω₂) {f : Ω₂ → ENNReal}
    (hf : Measurable f) : ∫⁻ x, f x ∂(μ.bind κ) = ∫⁻ h, ∫⁻ x, f x ∂(κ h) ∂μ :=
  Measure.lintegral_bind κ.measurable.aemeasurable hf.aemeasurable

/-- A uniform conditional bound on inner work gives the same bound on the total, with no
independence assumption. -/
theorem lintegral_bind_le (μ : Measure Ω₁) [IsProbabilityMeasure μ] (κ : Kernel Ω₁ Ω₂)
    {f : Ω₂ → ENNReal} (hf : Measurable f) {B : ENNReal} (hB : ∀ h, ∫⁻ x, f x ∂(κ h) ≤ B) :
    ∫⁻ x, f x ∂(μ.bind κ) ≤ B := by
  rw [lintegral_bind_eq μ κ hf]
  calc ∫⁻ h, ∫⁻ x, f x ∂(κ h) ∂μ ≤ ∫⁻ _h, B ∂μ := lintegral_mono hB
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

end ExactMinCut.Probability

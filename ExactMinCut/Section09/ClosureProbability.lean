import Mathlib
import ExactMinCut.Section09.Numerics

/-!
# The probability bookkeeping of Theorem 9.9 (closure under one recursive step)

Paper reference: §9.6, proof of Theorem 9.9: "Conditional on an outer history and a useful index,
the fresh predecessor succeeds with probability at least `p`. The common success probability is
thus at least `.998 (p/200 − p/10000) − p/10000 > p/1000`. The expression multiplies the
initial-tree avoidance probability by useful-index success, subtracts the conditional counting
failures, and then subtracts the unconditional cap failures."

This file proves exactly this composition, with the estimates of Lemma 9.8 and (12) as hypotheses. It is **not** Theorem 9.9.

* `average_over_index`: if at least `K/200` of `K` indices are useful and the child succeeds with
  probability at least `p` from each useful index, the uniform index succeeds with probability at
  least `p/200`.
* `closure_probability`: with an outer law `μ`, the avoidance event `G` (`μ G ≥ .998`), the
  counting failure `F` with `μ(G ∩ F) ≤ (p/10000) μ(G)`, a conditional success probability
  `s ≥ p/200` on `G \ F`, and a cap failure of probability at most `p/10000`, the success
  probability exceeds `p/1000`.
-/

namespace ExactMinCut.Section09

open MeasureTheory
open scoped ENNReal

/-- Averaging over a uniform index. -/
theorem average_over_index {K : ℕ} (hK : 0 < K) (useful : Finset (Fin K))
    (hcount : (K : ℝ) / 200 ≤ useful.card) (q : Fin K → ℝ) (hq0 : ∀ i, 0 ≤ q i) {p : ℝ}
    (hp : 0 ≤ p) (hq : ∀ i ∈ useful, p ≤ q i) :
    p / 200 ≤ (∑ i, q i) / K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  rw [le_div_iff₀ hKr]
  calc p / 200 * K = p * (K / 200) := by ring
    _ ≤ p * useful.card := mul_le_mul_of_nonneg_left hcount hp
    _ = ∑ i ∈ useful, p := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ useful, q i := Finset.sum_le_sum hq
    _ ≤ ∑ i, q i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hq0 i)

/-- **Composition of Theorem 9.9.** -/
theorem closure_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G F : Set Ω} (hGm : MeasurableSet G) (hFm : MeasurableSet F) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (hG : ENNReal.ofReal (998 / 1000) ≤ μ G)
    (hF : μ (G ∩ F) ≤ ENNReal.ofReal (p / 10000) * μ G)
    (s : Ω → ℝ≥0∞) (hs : ∀ ω ∈ G \ F, ENNReal.ofReal (p / 200) ≤ s ω)
    {capFail : ℝ≥0∞} (hcap : capFail ≤ ENNReal.ofReal (p / 10000)) :
    ENNReal.ofReal (p / 1000) < ∫⁻ ω, s ω ∂μ - capFail := by
  -- `∫ s ≥ (p/200) μ(G \ F)`
  have h1 : ENNReal.ofReal (p / 200) * μ (G \ F) ≤ ∫⁻ ω, s ω ∂μ := by
    calc ENNReal.ofReal (p / 200) * μ (G \ F) = ∫⁻ ω in G \ F, ENNReal.ofReal (p / 200) ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in G \ F, s ω ∂μ := setLIntegral_mono' (hGm.diff hFm) hs
      _ ≤ ∫⁻ ω, s ω ∂μ := setLIntegral_le_lintegral _ _
  -- pass to reals
  set g := (μ G).toReal
  have hGt : μ G ≠ ⊤ := measure_ne_top μ G
  have hg : 998 / 1000 ≤ g := by
    have := ENNReal.toReal_mono hGt hG
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hg1 : g ≤ 1 := by
    have := prob_le_one (μ := μ) (s := G)
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)
  have hdiff : μ (G \ F) = μ G - μ (G ∩ F) := by
    rw [← measure_sdiff (Set.inter_subset_left) ((hGm.inter hFm).nullMeasurableSet)
      (measure_ne_top _ _)]
    congr 1; ext ω; simp
  have hGF : (μ (G ∩ F)).toReal ≤ p / 10000 * g := by
    have := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGt) hF
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hdiffR : (μ (G \ F)).toReal = g - (μ (G ∩ F)).toReal := by
    rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono Set.inter_subset_left) hGt]
  have hlow : 998 / 1000 * (p / 200 - p / 10000) ≤ p / 200 * (μ (G \ F)).toReal := by
    rw [hdiffR]
    have hp200 : p / 200 * (p / 10000 * g) ≤ p / 10000 * g := by
      have : p / 200 ≤ 1 := by linarith
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ p / 10000) (by linarith : (0 : ℝ) ≤ g)]
    nlinarith
  have hnum := theorem_9_9_numeric hp
  -- assemble in `ℝ≥0∞`
  have hI : ENNReal.ofReal (998 / 1000 * (p / 200 - p / 10000)) ≤ ∫⁻ ω, s ω ∂μ := by
    refine le_trans ?_ h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (G \ F)), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hlow
  have hpos : (0 : ℝ) ≤ 998 / 1000 * (p / 200 - p / 10000) := by nlinarith
  calc ENNReal.ofReal (p / 1000)
      < ENNReal.ofReal (998 / 1000 * (p / 200 - p / 10000) - p / 10000) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hnum
    _ = ENNReal.ofReal (998 / 1000 * (p / 200 - p / 10000)) - ENNReal.ofReal (p / 10000) :=
        ENNReal.ofReal_sub _ (by positivity)
    _ ≤ ∫⁻ ω, s ω ∂μ - capFail := tsub_le_tsub hI hcap

end ExactMinCut.Section09

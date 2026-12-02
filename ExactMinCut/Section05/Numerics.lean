import Mathlib

/-!
# Numerical inequalities of Section 5

Paper reference: proof of Theorem 5.1 (§5.5):

* the abort probability `2m / (200(m+n)) ≤ 1/100`;
* `(1 - e^{-1/4})/2 - 1/100 > 1/10` ("lower-bounding the exponential `e^{1/4}` by the first four
  terms of its power series"). We derive it from the certified bound `e > 2.7182818283`
  (`Real.exp_one_gt_d9`) instead; the conclusion is the same inequality.
-/

namespace ExactMinCut.Section05

/-- `e^{-1/4} < 0.779`. -/
lemma exp_neg_quarter_lt : Real.exp (-(1 / 4)) < 779 / 1000 := by
  by_contra h
  push Not at h
  have hpos : 0 < Real.exp (-(1 / 4)) := Real.exp_pos _
  have hq : Real.exp (1 / 4) ≤ 1000 / 779 := by
    have : Real.exp (1 / 4) = (Real.exp (-(1 / 4)))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [this, inv_le_comm₀ hpos (by norm_num)]
    calc (1000 / 779 : ℝ)⁻¹ = 779 / 1000 := by norm_num
      _ ≤ Real.exp (-(1 / 4)) := h
  have h4 : Real.exp 1 = Real.exp (1 / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hq0 : 0 ≤ Real.exp (1 / 4) := (Real.exp_pos _).le
  have : Real.exp 1 ≤ (1000 / 779 : ℝ) ^ 4 := by
    rw [h4]; exact pow_le_pow_left₀ hq0 hq 4
  have he := Real.exp_one_gt_d9
  norm_num at this
  linarith

/-- The success-probability inequality of Theorem 5.1. -/
theorem success_numeric : (1 : ℝ) / 10 < (1 - Real.exp (-(1 / 4))) / 2 - 1 / 100 := by
  have := exp_neg_quarter_lt
  linarith

/-- The Markov abort bound of Theorem 5.1: `2m / (200 (m + n)) ≤ 1/100`. -/
theorem abort_numeric (m n : ℕ) (h : 0 < m + n) :
    (2 * m : ℝ) / (200 * (m + n)) ≤ 1 / 100 := by
  have hpos : (0 : ℝ) < m + n := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end ExactMinCut.Section05

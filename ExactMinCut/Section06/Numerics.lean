import Mathlib

/-!
# Numerical facts of Section 6

Paper references:
* §6.3: `k = ⌊199A/400⌋ ≤ (1 - 1/200)(A/2)`, the Chernoff exponent `(1/200)² (A/2)/2 = A/160000`,
  and (6): `A/k ≤ 101/50` once `A ≥ 1000`.
* Corollary 6.2: the three rational evaluations
  `1 - 1/2000 - (101/50)(49/100)/1 = 97/10000`,
  `1 - 1/2000 - (101/50)(37/50)/2 = 2521/10000`,
  `1 - 1/2000 - (101/50)(1)/3 > 326/1000`, and all three exceed `1/200`.
-/

namespace ExactMinCut.Section06

/-- §6.3: the prefix length is below the binomial mean by relative deviation `1/200`. -/
lemma prefix_below_mean (A : ℝ) : 199 * A / 400 = (1 - 1 / 200) * (A / 2) := by ring

/-- §6.3: the Chernoff exponent `ε² μ / 2` with `ε = 1/200`, `μ = A/2` equals `A/160000`. -/
lemma chernoff_exponent (A : ℝ) : (1 / 200 : ℝ) ^ 2 * (A / 2) / 2 = A / 160000 := by ring

/-- (6): if `A ≥ 1000` and `k = ⌊199A/400⌋` then `A/k ≤ 101/50`. -/
lemma ratio_6 {A : ℝ} (hA : 1000 ≤ A) : A / (⌊199 * A / 400⌋₊ : ℝ) ≤ 101 / 50 := by
  have hfl : 199 * A / 400 - 1 < (⌊199 * A / 400⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hkpos : 0 < (⌊199 * A / 400⌋₊ : ℝ) := by linarith
  rw [div_le_iff₀ hkpos]
  nlinarith

/-- Corollary 6.2, budget zero (avoid a set of capacity `≤ 49λ/100`). -/
lemma cor_6_2_avoid : (1 : ℝ) - 1 / 2000 - 101 * (49 / 100) / (50 * 1) = 97 / 10000 := by norm_num

/-- Corollary 6.2, budget one (at most one edge of a set of capacity `≤ 37λ/50`). -/
lemma cor_6_2_one : (1 : ℝ) - 1 / 2000 - 101 * (37 / 50) / (50 * 2) = 2521 / 10000 := by norm_num

/-- Corollary 6.2, budget two (cross a minimum cut at most twice). -/
lemma cor_6_2_two : (326 / 1000 : ℝ) < 1 - 1 / 2000 - 101 * 1 / (50 * 3) := by norm_num

/-- Corollary 6.2: all three exceed `1/200`. -/
lemma cor_6_2_common :
    (1 / 200 : ℝ) < 97 / 10000 ∧ (1 / 200 : ℝ) < 2521 / 10000 ∧ (1 / 200 : ℝ) < 326 / 1000 := by
  norm_num

end ExactMinCut.Section06

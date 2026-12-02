import Mathlib

/-!
# Numerical inequalities of Section 9

Paper references (all in Section 9):
* (12): `2.004/1024 < 0.002` (initial-tree avoidance).
* Lemma 9.3: `δ(1 + αt) ≤ (1 + (2.004/2002)K)/(1024K) < 2·10⁻⁶` for `K ≥ 1000`;
  `log(1001/1000) - (1 - 10⁻⁵)/1000 ≤ -1/3000000` ("its decay coefficient exceeds `4.89·10⁻⁷`");
  `(1 - ρ)/2 = 1/2002` for `ρ = 1000/1001`; `∑_{i<K} ρ^{i} ≤ 1001`.
* §9.4: `0.49 · 2.004 = 0.98196`; `(0.495 + 1.5η)·2.004 = 0.9922806` for `η = 10⁻⁴`; at least `K/200`
  useful indices for `K ≥ 1000`; the absorption `0.002 + ηK/8 ≤ ηK/4` (rounding error below
  `.002`, `ηK/8 ≥ .0125`).
* Lemma 9.6: `(1+β)h/4 + 0.004 < h` for `h ≥ 1`, `β ≤ 0.74`; `2βδλt < 0.004`.
* Lemma 9.4: the exponential Taylor bounds `e^θ - 1 - θ ≤ θ²` and `e^{-θ} - 1 + θ ≤ θ²` on `[0,1]`.
* Theorem 9.9: `0.998 (p/200 - p/10000) - p/10000 > p/1000`.
-/

namespace ExactMinCut.Section09

/-- (12): `2.004/1024 < 0.002`. -/
lemma initialTree_numeric : (2004 / 1000 : ℝ) / 1024 < 2 / 1000 := by norm_num

/-- Lemma 9.3, rounding slack: for `K ≥ 1000` and `0 ≤ s ≤ (2.004/2002) K`,
`δ (1 + s) < 2·10⁻⁶` with `δ = 1/(1024K + 1)`. -/
lemma lemma_9_3_mesh {K s : ℝ} (hK : 1000 ≤ K) (_hs0 : 0 ≤ s) (hs : s ≤ 2004 / 1000 / 2002 * K) :
    1 / (1024 * K + 1) * (1 + s) < 2 / 10 ^ 6 := by
  have hpos : 0 < 1024 * K + 1 := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ hpos (by norm_num)]
  nlinarith

/-- `log (1 + 1/1000) ≤ 1/1000 - 1/2000000 + 10⁻⁹ / 0.999`, from the alternating Taylor series. -/
lemma log_1001_div_1000_le :
    Real.log (1001 / 1000) ≤ 1 / 1000 - 1 / 2000000 + (1 / 1000) ^ 3 / (1 - 1 / 1000) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -(1 / 1000)) (by norm_num [abs_of_neg]) 2
  have hx : (1 : ℝ) - -(1 / 1000) = 1001 / 1000 := by norm_num
  rw [hx] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢
  have := (abs_le.1 h).2
  linarith

/-- Lemma 9.3, decay coefficient: `log(1001/1000) - (1 - 10⁻⁵)/1000 ≤ -1/3000000`. -/
lemma lemma_9_3_decay : Real.log (1001 / 1000) - (1 - 1 / 10 ^ 5) / 1000 ≤ -(1 / 3000000) := by
  have := log_1001_div_1000_le
  norm_num at this ⊢
  linarith

/-- The geometric coefficient: `(1 - ρ)/2 = 1/2002` for `ρ = 1000/1001`, so the drift rate is
`α₀ = λ/2002`. -/
lemma rho_rate : (1 - (1000 / 1001 : ℝ)) / 2 = 1 / 2002 := by norm_num

/-- "Initially the geometric weights sum to at most 1001." -/
lemma geom_weights_le (K : ℕ) : ∑ i ∈ Finset.range K, (1000 / 1001 : ℝ) ^ i ≤ 1001 := by
  have h := geom_sum_eq (x := (1000 / 1001 : ℝ)) (by norm_num) K
  rw [h]
  have hp : 0 ≤ (1000 / 1001 : ℝ) ^ K := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  nlinarith

/-- §9.4: the Poisson mean of a set of capacity `≤ 0.49λ` at `Tmax`: `0.49 · 2.004 = 0.98196`. -/
lemma arbitrary_049_mean : (49 / 100 : ℝ) * (2004 / 1000) = 98196 / 100000 := by norm_num

/-- §9.4: `(0.495 + 1.5 η) · 2.004 = 0.9922806` at `η = 10⁻⁴`. -/
lemma arbitrary_074_count :
    ((495 / 1000 : ℝ) + 3 / 2 * (1 / 10 ^ 4)) * (2004 / 1000) = 9922806 / 10 ^ 7 := by norm_num

/-- §9.4: with at most `0.9922806 K + 1` non-useful indices among `K ≥ 1000`, at least `K/200` are
useful. -/
lemma arbitrary_074_useful {K u : ℝ} (hK : 1000 ≤ K) (hu : K - u ≤ 9922806 / 10 ^ 7 * K + 1) :
    K / 200 ≤ u := by linarith

/-- §9.4: the piecewise charge bound. With `u = (0.49 - η) A` and `Z ≤ (0.74 + η) A`,
`½ min(Z, u) + max(0, Z - u) + 1 ≤ (0.495 + 1.5η) A + 1`, for `A ≥ 0`. -/
lemma arbitrary_charge {A Z η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) (hη' : η ≤ 49 / 100)
    (hZ : Z ≤ (74 / 100 + η) * A) (hZ0 : 0 ≤ Z) :
    1 / 2 * min Z ((49 / 100 - η) * A) + max 0 (Z - (49 / 100 - η) * A) + 1 ≤
      (495 / 1000 + 3 / 2 * η) * A + 1 := by
  have hu0 : 0 ≤ (49 / 100 - η) * A := mul_nonneg (by linarith) hA
  rcases le_total Z ((49 / 100 - η) * A) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    nlinarith
  · rw [min_eq_right h, max_eq_right (by linarith)]
    nlinarith

/-- §9.4 absorption of rounding and deviation (17): with `η = 10⁻⁴`, `K ≥ 1000`, a rounding error
below `0.002` and `ηK/8` are together at most `ηK/4`. -/
lemma absorption_17 {K : ℝ} (hK : 1000 ≤ K) :
    2 / 1000 + 1 / 10 ^ 4 * K / 8 ≤ 1 / 10 ^ 4 * K / 4 := by nlinarith

/-- Lemma 9.6: `(1+β) h/4 + 0.004 < h` for `h ≥ 1`, `0 ≤ β ≤ 0.74`. -/
lemma lemma_9_6_slack {h β : ℝ} (hh : 1 ≤ h) (_hβ0 : 0 ≤ β) (hβ : β ≤ 74 / 100) :
    (1 + β) * h / 4 + 4 / 1000 < h := by nlinarith

/-- Lemma 9.6: `2 β δ λ t < 0.004` when `λ t ≤ 2.004 K`, `δ = 1/(1024K+1)`, `β ≤ 0.74`,
`K ≥ 1000`. -/
lemma lemma_9_6_mesh {K β Λ : ℝ} (hK : 1000 ≤ K) (hβ0 : 0 ≤ β) (hβ : β ≤ 74 / 100)
    (_hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 2004 / 1000 * K) :
    2 * β * (1 / (1024 * K + 1)) * Λ < 4 / 1000 := by
  have hpos : 0 < 1024 * K + 1 := by linarith
  have : 2 * β * (1 / (1024 * K + 1)) * Λ = 2 * β * Λ / (1024 * K + 1) := by ring
  rw [this, div_lt_iff₀ hpos]
  nlinarith

/-- Lemma 9.4: `e^θ - 1 - θ ≤ θ²` for `0 ≤ θ ≤ 1`. -/
lemma exp_sub_one_sub_le_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp θ - 1 - θ ≤ θ ^ 2 := by
  have := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num at this
  nlinarith

/-- Lemma 9.4: `e^{-θ} - 1 + θ ≤ θ²` for `0 ≤ θ ≤ 1`. -/
lemma exp_neg_sub_one_add_le_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp (-θ) - 1 + θ ≤ θ ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -θ) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 h).2
  nlinarith

/-- Lemma 9.4: on a deviation of size `u ≤ 2v` with `θ = u/(2v)`, `θ u - θ² v = u²/(4v)`. -/
lemma lemma_9_4_exponent {u v : ℝ} (hv : 0 < v) :
    u / (2 * v) * u - (u / (2 * v)) ^ 2 * v = u ^ 2 / (4 * v) := by
  field_simp; ring

/-- Theorem 9.9: `0.998 (p/200 - p/10000) - p/10000 > p/1000` for `p > 0`. -/
lemma theorem_9_9_numeric {p : ℝ} (hp : 0 < p) :
    p / 1000 < 998 / 1000 * (p / 200 - p / 10000) - p / 10000 := by nlinarith

end ExactMinCut.Section09

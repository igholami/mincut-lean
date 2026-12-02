import Mathlib

/-!
# Lemma 9.1: the rounding grid and the envelope of cumulative means

Paper reference: §8.2 (8) and Lemma 8.3: an occurrence of a pair `e` gets time `L k/(2D 2^r τ_e)`
with `r ≥ 0` and `k ∈ {D+1, …, 2D}`; "Consecutive endpoints have ratio at most `1 + 1/D`." §9.1,
Lemma 9.1: "`(1 − δ) c_a t(s) ≤ μ_a(s) ≤ c_a t(s)`. The first inequality uses the preceding grid
endpoint and the relative mesh error; the second uses the current physical endpoint."
(`1/(1 + 1/D) = 1 − δ`, `δ = 1/(D+1)`; for the analysis the grid is extended beyond the lifetime.)

* `gridPt A D r k = A k / (2^r · 2D)` (`r : ℤ`, the extended grid).
* `grid_floor`: for every `t > 0` there is a grid point `p` with `(1 − δ) t ≤ p ≤ t`.
* `envelope`: hence the cumulative mean `c · p` of an edge of capacity `c` through the last grid
  point `p ≤ t` satisfies `(1 − δ) c t ≤ c p ≤ c t` (inequality (13)).
-/

namespace ExactMinCut.Section09

open Real

/-- The extended grid of a pair with scale `A = L/τ_e`. -/
noncomputable def gridPt (A : ℝ) (D : ℕ) (r : ℤ) (k : ℕ) : ℝ := A * k / ((2 : ℝ) ^ r * (2 * D))

/-- **Grid density.** For `t > 0` there is a grid point `p = A k/(2^r 2D)` with `D < k ≤ 2D` and
`(1 − 1/(D+1)) t ≤ p ≤ t`. -/
theorem grid_floor {A t : ℝ} (hA : 0 < A) (ht : 0 < t) {D : ℕ} (hD : 1 ≤ D) :
    ∃ r : ℤ, ∃ k : ℕ, D < k ∧ k ≤ 2 * D ∧
      (1 - 1 / ((D : ℝ) + 1)) * t ≤ gridPt A D r k ∧ gridPt A D r k ≤ t := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  -- choose the dyadic level with `s = t 2^r 2D / A ∈ (D, 2D]`
  set u : ℝ := t * (2 * D) / A
  have hu : 0 < u := by positivity
  -- `r = ⌈log₂ (D/u)⌉`-type choice via `exists_int_lt` on logarithms
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℤ, (D : ℝ) < u * 2 ^ r ∧ u * 2 ^ r ≤ 2 * D := by
    set x := Real.logb 2 (2 * D / u)
    refine ⟨⌊x⌋, ?_, ?_⟩
    · have h1 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
      have h2 : (2 : ℝ) ^ x = 2 * D / u := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      have h3 : (2 : ℝ) ^ x < (2 : ℝ) ^ ((⌊x⌋ : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_intCast, h2] at h3
      rw [div_lt_iff₀ hu] at h3
      linarith
    · have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
      have h2 : (2 : ℝ) ^ x = 2 * D / u := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      have h3 : (2 : ℝ) ^ (⌊x⌋ : ℝ) ≤ (2 : ℝ) ^ x :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      rw [Real.rpow_intCast, h2, le_div_iff₀ hu] at h3
      linarith
  set s := u * 2 ^ r
  have hs : 0 < s := by positivity
  -- grid point at level `r` with index `k` equals `t k / s`
  have hgrid : ∀ (r' : ℤ) (k : ℕ), gridPt A D r' k = t * k / (u * 2 ^ r') := by
    intro r' k
    simp only [gridPt, u]
    field_simp
  by_cases hk : (D : ℝ) + 1 ≤ s
  · -- `k = ⌊s⌋ ∈ [D+1, 2D]`
    refine ⟨r, ⌊s⌋₊, ?_, ?_, ?_, ?_⟩
    · have : ((D + 1 : ℕ) : ℝ) ≤ s := by push_cast; exact hk
      have := Nat.le_floor this
      omega
    · have : s ≤ ((2 * D : ℕ) : ℝ) := by push_cast; exact hr2
      exact Nat.floor_le_of_le this
    · rw [hgrid]
      have hfl : s < ⌊s⌋₊ + 1 := Nat.lt_floor_add_one s
      have hfD : (D : ℝ) + 1 ≤ ⌊s⌋₊ := by
        have : ((D + 1 : ℕ) : ℝ) ≤ s := by push_cast; exact hk
        exact_mod_cast Nat.le_floor this
      rw [le_div_iff₀ hs]
      -- `(1 − 1/(D+1)) s ≤ ⌊s⌋` since `s < ⌊s⌋ + 1 ≤ ⌊s⌋ (D+2)/(D+1)`
      have hD1 : (0 : ℝ) < D + 1 := by positivity
      have : (1 - 1 / ((D : ℝ) + 1)) * s ≤ ⌊s⌋₊ := by
        rw [one_sub_div hD1.ne', div_mul_eq_mul_div, div_le_iff₀ hD1]
        nlinarith
      nlinarith
    · rw [hgrid, div_le_iff₀ hs]
      have := Nat.floor_le hs.le
      nlinarith
  · -- `s ∈ (D, D+1)`: use the level `r + 1` endpoint with `k = 2D`, of value `t D / s`
    push Not at hk
    refine ⟨r + 1, 2 * D, by omega, le_rfl, ?_, ?_⟩
    · rw [hgrid, zpow_add₀ (by norm_num), zpow_one]
      have : t * ((2 * D : ℕ) : ℝ) / (u * (2 ^ r * 2)) = t * D / s := by
        simp only [s]; push_cast; field_simp
      rw [this, le_div_iff₀ hs]
      have hD1 : (0 : ℝ) < D + 1 := by positivity
      have : (1 - 1 / ((D : ℝ) + 1)) * s ≤ D := by
        rw [one_sub_div hD1.ne', div_mul_eq_mul_div, div_le_iff₀ hD1]
        nlinarith
      nlinarith
    · rw [hgrid, zpow_add₀ (by norm_num), zpow_one]
      have : t * ((2 * D : ℕ) : ℝ) / (u * (2 ^ r * 2)) = t * D / s := by
        simp only [s]; push_cast; field_simp
      rw [this, div_le_iff₀ hs]
      nlinarith

/-- **Lemma 9.1, envelope (13).** The cumulative mean through the last grid point `p ≤ t` of an
edge of capacity `c ≥ 0` lies between `(1 − δ) c t` and `c t`. -/
theorem envelope {A t c : ℝ} (hA : 0 < A) (ht : 0 < t) (hc : 0 ≤ c) {D : ℕ} (hD : 1 ≤ D) :
    ∃ p : ℝ, (∃ r : ℤ, ∃ k : ℕ, D < k ∧ k ≤ 2 * D ∧ p = gridPt A D r k) ∧
      (1 - 1 / ((D : ℝ) + 1)) * c * t ≤ c * p ∧ c * p ≤ c * t := by
  obtain ⟨r, k, hk1, hk2, hlo, hhi⟩ := grid_floor hA ht hD
  refine ⟨gridPt A D r k, ⟨r, k, hk1, hk2, rfl⟩, ?_, mul_le_mul_of_nonneg_left hhi hc⟩
  have := mul_le_mul_of_nonneg_left hlo hc
  linarith

end ExactMinCut.Section09

import Mathlib

/-!
# A one-dimensional estimate for the doubling priorities (used in Lemma 7.1)

Paper reference: §7, proof of Lemma 7.1. The paper compares the geometric priorities with
exponential arrivals. This file proves the one-dimensional inequality that replaces that coupling
in our proof of the same bound `E Z ≤ 2(n − 1)`:

if `R` has the law `P[R = j] = 2^{-j-1}` (fair heads before the first tail) and `D = 2^{-R}/c`
is the reciprocal priority, then for every deadline `S ∈ [0, ∞]`,

  `c · E[min(D, S)] ≤ 2 · P[D < S]`.

* `real_ineq`: the inequality for the normalized threshold `σ = c S` in `[0, ∞)`, in `ℝ`.
* `geom_race`: the `ℝ≥0∞` statement with weights `2^{-(j+1)}`, for every `S`.
-/

namespace ExactMinCut.Section07

open scoped ENNReal

lemma half_pow_summable : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) :=
  ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right
    (1 / 2)).congr fun j => by ring

lemma tsum_half_pow : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) = 1 := by
  have := tsum_geometric_two
  rw [show (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) = fun j => (1 / 2) ^ j * (1 / 2) by
    funext j; ring]
  rw [tsum_mul_right, this]; norm_num

/-- The inequality for a normalized threshold `σ ≥ 0`. -/
theorem real_ineq (σ : ℝ) (hσ : 0 ≤ σ) :
    ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * min ((1 / 2) ^ j) σ ≤
      2 * ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * (if (1 / 2 : ℝ) ^ j < σ then 1 else 0) := by
  have hb : ∀ j : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (j + 1) := fun j => by positivity
  have hp : ∀ j : ℕ, (1 / 2 : ℝ) ^ j ≤ 1 := fun j => pow_le_one₀ (by norm_num) (by norm_num)
  have hsL : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * min ((1 / 2) ^ j) σ := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hb j) (le_min (by positivity) hσ))
      (fun j => ?_) half_pow_summable
    calc (1 / 2 : ℝ) ^ (j + 1) * min ((1 / 2) ^ j) σ ≤ (1 / 2) ^ (j + 1) * 1 :=
          mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hp j)) (hb j)
      _ = _ := mul_one _
  have hsR : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (if (1 / 2 : ℝ) ^ j < σ then 1 else 0) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hb j) (by split_ifs <;> norm_num))
      (fun j => ?_) half_pow_summable
    calc _ ≤ (1 / 2 : ℝ) ^ (j + 1) * 1 :=
          mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hb j)
      _ = _ := mul_one _
  rcases lt_or_ge 1 σ with h1 | h1
  · -- every indicator is one
    have hfun : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (if (1 / 2 : ℝ) ^ j < σ then 1 else 0)) =
        fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) := by
      funext j; rw [ite_eq_left ((hp j).trans_lt h1), mul_one]
    rw [hfun, tsum_half_pow]
    have : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * min ((1 / 2) ^ j) σ ≤ 1 := by
      refine (hsL.tsum_le_tsum (fun j => ?_) half_pow_summable).trans_eq tsum_half_pow
      calc (1 / 2 : ℝ) ^ (j + 1) * min ((1 / 2) ^ j) σ ≤ (1 / 2) ^ (j + 1) * 1 :=
            mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hp j)) (hb j)
        _ = _ := mul_one _
    linarith
  · rcases hσ.eq_or_lt with h0 | h0
    · -- zero threshold
      subst h0
      have : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * min ((1 / 2) ^ j) 0 = 0 := fun j => by
        rw [min_eq_right (by positivity), mul_zero]
      simp only [this, tsum_zero]
      exact mul_nonneg (by norm_num) (tsum_nonneg fun j => mul_nonneg (hb j) (by
        split_ifs <;> norm_num))
    -- the dyadic interval `(2^{-k-1}, 2^{-k}]` containing `σ`
    have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < σ := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h0 (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨k, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hk⟩
    set k := Nat.find hex with hk
    have hk1 : (1 / 2 : ℝ) ^ (k + 1) < σ := Nat.find_spec hex
    have hk2 : σ ≤ (1 / 2 : ℝ) ^ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0, pow_zero]; exact h1
      · have := Nat.find_min hex (show k - 1 < k by omega)
        push Not at this
        rwa [show k - 1 + 1 = k by omega] at this
    have hind : ∀ j : ℕ, ((1 / 2 : ℝ) ^ j < σ ↔ k + 1 ≤ j) := by
      intro j
      constructor
      · intro h
        by_contra hj
        push Not at hj
        have : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      · intro hj
        exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) hk1
    -- split both sums at `k + 1`
    rw [← hsL.sum_add_tsum_nat_add (k + 1), ← hsR.sum_add_tsum_nat_add (k + 1)]
    have hR1 : ∑ j ∈ Finset.range (k + 1),
        (1 / 2 : ℝ) ^ (j + 1) * (if (1 / 2 : ℝ) ^ j < σ then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_right (fun h => by have := (hind j).1 h; omega), mul_zero]
    have hR2 : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (k + 1) + 1) *
        (if (1 / 2 : ℝ) ^ (i + (k + 1)) < σ then 1 else 0) = (1 / 2) ^ (k + 1) := by
      have : ∀ i : ℕ, (1 / 2 : ℝ) ^ (i + (k + 1) + 1) *
          (if (1 / 2 : ℝ) ^ (i + (k + 1)) < σ then 1 else 0) = (1 / 2) ^ (i + 1) * (1 / 2) ^ (k + 1) := by
        intro i; rw [ite_eq_left ((hind _).2 (by omega)), mul_one]; ring
      simp_rw [this]; rw [tsum_mul_right, tsum_half_pow, one_mul]
    have hL1 : ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (j + 1) * min ((1 / 2) ^ j) σ =
        σ * (1 - (1 / 2) ^ (k + 1)) := by
      have : ∀ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (j + 1) * min ((1 / 2) ^ j) σ =
          σ * (1 / 2) ^ (j + 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [min_eq_right (le_of_not_gt fun h => by have := (hind j).1 h; omega)]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
      congr 1
      induction k + 1 with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have hL2 : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (k + 1) + 1) * min ((1 / 2) ^ (i + (k + 1))) σ =
        (1 / 2) ^ (2 * k + 3) * (4 / 3) := by
      have : ∀ i : ℕ, (1 / 2 : ℝ) ^ (i + (k + 1) + 1) * min ((1 / 2) ^ (i + (k + 1))) σ =
          (1 / 2) ^ (2 * k + 3) * (1 / 4) ^ i := by
        intro i
        rw [min_eq_left (le_of_lt ((hind _).2 (by omega)))]
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; ring
      simp_rw [this]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hR1, hR2, hL1, hL2, zero_add]
    -- `σ (1 - x/2) + x²/6 ≤ x` with `x = 2^{-k}` and `σ ≤ x`
    set x := (1 / 2 : ℝ) ^ k with hx
    have e1 : (1 / 2 : ℝ) ^ (k + 1) = x / 2 := by rw [hx, pow_succ]; ring
    have e2 : (1 / 2 : ℝ) ^ (2 * k + 3) = x ^ 2 / 8 := by
      rw [hx, ← pow_mul, show 2 * k + 3 = k * 2 + 3 by ring, pow_add]; norm_num; ring
    rw [e1, e2]
    have hx1 : x ≤ 1 := hp k
    have hx0 : 0 ≤ x := by positivity
    nlinarith

/-- **The doubling-priority race inequality** (`ℝ≥0∞` form). For every normalized threshold
`T = c S`, `∑ⱼ 2^{-(j+1)} min(2^{-j}, T) ≤ 2 ∑ⱼ 2^{-(j+1)} [2^{-j} < T]`. -/
theorem geom_race_norm (T : ℝ≥0∞) :
    ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * min ((2⁻¹ : ℝ≥0∞) ^ j) T ≤
      2 * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * (if (2⁻¹ : ℝ≥0∞) ^ j < T then 1 else 0) := by
  have hw : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    rw [ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rcases lt_or_ge 1 T with h1 | h1
  · have hfun : (fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ (j + 1) *
          (if (2⁻¹ : ℝ≥0∞) ^ j < T then 1 else 0)) = fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
      funext j
      rw [ite_eq_left ((pow_le_one₀ (by norm_num) (by norm_num)).trans_lt h1), mul_one]
    rw [hfun, hw, mul_one]
    calc ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * min ((2⁻¹ : ℝ≥0∞) ^ j) T
          ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) :=
          ENNReal.tsum_le_tsum fun j =>
            mul_le_of_le_one_right' ((min_le_left _ _).trans (pow_le_one₀ (by norm_num) (by norm_num)))
      _ = 1 := hw
      _ ≤ 2 := by norm_num
  · -- finite threshold `T = ofReal σ`
    have hT : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
    set σ := T.toReal
    have hσ : 0 ≤ σ := ENNReal.toReal_nonneg
    have hTσ : T = ENNReal.ofReal σ := (ENNReal.ofReal_toReal hT).symm
    have hpow : ∀ j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      intro j; rw [ENNReal.ofReal_pow (by norm_num)]; congr 1
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    have hL : ∀ j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * min (2⁻¹ ^ j) T =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1) * min ((1 / 2) ^ j) σ) := by
      intro j
      rw [hpow, hpow, hTσ, ← ENNReal.ofReal_min, ← ENNReal.ofReal_mul (by positivity)]
    have hRt : ∀ j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * (if (2⁻¹ : ℝ≥0∞) ^ j < T then 1 else 0) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1) * (if (1 / 2 : ℝ) ^ j < σ then 1 else 0)) := by
      intro j
      have hiff : (2⁻¹ : ℝ≥0∞) ^ j < T ↔ (1 / 2 : ℝ) ^ j < σ := by
        rw [hpow, hTσ, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
      by_cases h : (1 / 2 : ℝ) ^ j < σ
      · rw [ite_eq_left (hiff.2 h), ite_eq_left h, mul_one, mul_one, hpow]
      · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h, mul_zero, mul_zero,
          ENNReal.ofReal_zero]
    simp_rw [hL, hRt]
    have hb : ∀ j : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (j + 1) := fun j => by positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hb j) (le_min (by positivity) hσ))
        (Summable.of_nonneg_of_le (fun j => mul_nonneg (hb j) (le_min (by positivity) hσ))
          (fun j => mul_le_of_le_one_right (hb j)
            ((min_le_left _ _).trans (pow_le_one₀ (by norm_num) (by norm_num))))
          half_pow_summable),
      ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hb j) (by split_ifs <;> norm_num))
        (Summable.of_nonneg_of_le (fun j => mul_nonneg (hb j) (by split_ifs <;> norm_num))
          (fun j => mul_le_of_le_one_right (hb j) (by split_ifs <;> norm_num)) half_pow_summable)]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (real_ineq σ hσ)

end ExactMinCut.Section07

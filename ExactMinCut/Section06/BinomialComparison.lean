import Mathlib
import ExactMinCut.Probability.Chernoff

/-!
# The binomial comparison (5)

Paper reference: §6.3, the recurrence `y_i(t+1) ≤ (1-p) y_i(t) + p y_{i-1}(t)` for the expected
prefix deficits, its solution (5) `E D_i(t) ≤ (n-1) E[(i - Bin(t,p))₊]`, and the consequence
`P[D_k((n-1)L) > 0] ≤ (n-1) k e^{-A/160000}`.

"The inequality follows by induction: the right side obeys the corresponding equality recurrence
under one extra independent Bernoulli trial, has the same initial value, and both recurrence
coefficients are nonnegative. No independence between the forests is assumed."

* `binomMass_succ_succ`: the one-extra-trial recurrence of the binomial mass.
* `posPartMean t p i = E[(i - Bin(t,p))₊] = ∑_{j<i} P[Bin = j] (i - j)` and
  `posPartMean_succ`: its equality recurrence.
* `comparison_5`: any `y` with `y₀ = 0`, `y_i(0) ≤ iN` obeying the inequality recurrence satisfies
  `y_i(t) ≤ N · E[(i - Bin(t,p))₊]`, which is (5).
* `incomplete_prefix_bound`: `N · E[(k - Bin(t,p))₊] ≤ N k exp(-ε² t p / 2)` when
  `k ≤ (1-ε) t p`; with `ε = 1/200`, `tp = A/2` this is `(n-1) k e^{-A/160000}`.
-/

namespace ExactMinCut.Section06

open Finset ExactMinCut.Probability

/-- One extra Bernoulli trial: `P[Bin(t+1) = j+1] = p P[Bin(t) = j] + (1-p) P[Bin(t) = j+1]`. -/
lemma binomMass_succ_succ (t j : ℕ) (p : ℝ) :
    binomMass (t + 1) p (j + 1) = p * binomMass t p j + (1 - p) * binomMass t p (j + 1) := by
  unfold binomMass
  rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
  push_cast
  rcases Nat.lt_or_ge j t with h | h
  · have : t - j = t - (j + 1) + 1 := by omega
    rw [this, pow_succ, pow_succ]; ring
  · rw [Nat.choose_eq_zero_of_lt (show t < j + 1 by omega)]
    simp; ring

lemma binomMass_succ_zero (t : ℕ) (p : ℝ) : binomMass (t + 1) p 0 = (1 - p) * binomMass t p 0 := by
  unfold binomMass; simp [pow_succ]; ring

lemma binomMass_zero (p : ℝ) (j : ℕ) : binomMass 0 p j = if j = 0 then 1 else 0 := by
  unfold binomMass
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp
  · simp [Nat.choose_eq_zero_of_lt h, h.ne']

/-- `E[(i - Bin(t,p))₊] = ∑_{j<i} P[Bin(t,p) = j] (i - j)`. -/
noncomputable def posPartMean (t : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range i, binomMass t p j * ((i : ℝ) - j)

lemma posPartMean_zero_left (p : ℝ) (i : ℕ) : posPartMean 0 p i = i := by
  unfold posPartMean
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [Finset.sum_eq_single 0]
    · simp [binomMass_zero]
    · intro j _ hj; simp [binomMass_zero, hj]
    · intro h; exact absurd (mem_range.2 hi) h

lemma posPartMean_zero_right (t : ℕ) (p : ℝ) : posPartMean t p 0 = 0 := by simp [posPartMean]

/-- The equality recurrence of the comparison: `f_{i+1}(t+1) = (1-p) f_{i+1}(t) + p f_i(t)`. -/
lemma posPartMean_succ (t : ℕ) (p : ℝ) (i : ℕ) :
    posPartMean (t + 1) p (i + 1) = (1 - p) * posPartMean t p (i + 1) + p * posPartMean t p i := by
  unfold posPartMean
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => binomMass t p j * _)]
  simp_rw [binomMass_succ_succ, binomMass_succ_zero]
  have hL : ∑ j ∈ range i, (p * binomMass t p j + (1 - p) * binomMass t p (j + 1)) *
      (((i + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) =
      ∑ j ∈ range i, (1 - p) * (binomMass t p (j + 1) * (((i + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ))) +
      ∑ j ∈ range i, p * (binomMass t p j * ((i : ℝ) - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hL, mul_add, Finset.mul_sum, Finset.mul_sum]
  ring

lemma posPartMean_nonneg {t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    0 ≤ posPartMean t p i := by
  unfold posPartMean
  refine Finset.sum_nonneg fun j hj => ?_
  have : (j : ℝ) < i := by exact_mod_cast mem_range.1 hj
  have := binomMass_nonneg (t := t) hp0 hp1 j
  nlinarith

/-- **Equation (5).** Let `y i t` be any real array (the expected prefix deficits) with
`y 0 t = 0`, `y i 0 ≤ i N`, and `y (i+1) (t+1) ≤ (1-p) y (i+1) t + p y i t`. Then
`y i t ≤ N · E[(i - Bin(t,p))₊]`. -/
theorem comparison_5 {p N : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : ℕ → ℕ → ℝ)
    (hy0 : ∀ t, y 0 t ≤ 0) (hinit : ∀ i, y i 0 ≤ i * N)
    (hrec : ∀ i t, y (i + 1) (t + 1) ≤ (1 - p) * y (i + 1) t + p * y i t) :
    ∀ t i, y i t ≤ N * posPartMean t p i := by
  intro t
  induction t with
  | zero => intro i; rw [posPartMean_zero_left]; linarith [hinit i]
  | succ t ih =>
    intro i
    rcases i with _ | i
    · rw [posPartMean_zero_right]; linarith [hy0 (t + 1)]
    · rw [posPartMean_succ]
      have h1 := ih (i + 1)
      have h2 := ih i
      have hq : 0 ≤ 1 - p := by linarith
      calc y (i + 1) (t + 1) ≤ (1 - p) * y (i + 1) t + p * y i t := hrec i t
        _ ≤ (1 - p) * (N * posPartMean t p (i + 1)) + p * (N * posPartMean t p i) := by
          gcongr
        _ = N * ((1 - p) * posPartMean t p (i + 1) + p * posPartMean t p i) := by ring

/-- (5) for finitely many indices: the recurrence is only needed for `i + 1 ≤ Lb`. -/
theorem comparison_5_le {p N : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : ℕ → ℕ → ℝ) (Lb : ℕ)
    (hy0 : ∀ t, y 0 t ≤ 0) (hinit : ∀ i ≤ Lb, y i 0 ≤ i * N)
    (hrec : ∀ i t, i + 1 ≤ Lb → y (i + 1) (t + 1) ≤ (1 - p) * y (i + 1) t + p * y i t) :
    ∀ t, ∀ i ≤ Lb, y i t ≤ N * posPartMean t p i := by
  intro t
  induction t with
  | zero => intro i hi; rw [posPartMean_zero_left]; linarith [hinit i hi]
  | succ t ih =>
    intro i hi
    rcases i with _ | i
    · rw [posPartMean_zero_right]; linarith [hy0 (t + 1)]
    · rw [posPartMean_succ]
      have h1 := ih (i + 1) hi
      have h2 := ih i (by omega)
      have hq : 0 ≤ 1 - p := by linarith
      calc y (i + 1) (t + 1) ≤ (1 - p) * y (i + 1) t + p * y i t := hrec i t hi
        _ ≤ (1 - p) * (N * posPartMean t p (i + 1)) + p * (N * posPartMean t p i) := by
          gcongr
        _ = N * ((1 - p) * posPartMean t p (i + 1) + p * posPartMean t p i) := by ring

/-- `E[(k - Bin)₊] ≤ k · P[Bin ≤ k]`. -/
lemma posPartMean_le (t : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    posPartMean t p k ≤ k * ∑ j ∈ range (k + 1), binomMass t p j := by
  unfold posPartMean
  rw [Finset.mul_sum]
  calc ∑ j ∈ range k, binomMass t p j * ((k : ℝ) - j)
      ≤ ∑ j ∈ range k, k * binomMass t p j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := binomMass_nonneg (t := t) hp0 hp1 j
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
    _ ≤ ∑ j ∈ range (k + 1), k * binomMass t p j :=
        Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun j _ _ => by have := binomMass_nonneg (t := t) hp0 hp1 j; positivity

/-- **The incomplete-prefix bound** of §6.3: with `k ≤ (1 - ε) t p`,
`N · E[(k - Bin(t,p))₊] ≤ N k exp(-ε² t p / 2)`. -/
theorem incomplete_prefix_bound {t k : ℕ} {p ε N : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hN : 0 ≤ N) (hk : (k : ℝ) ≤ (1 - ε) * (t * p)) :
    N * posPartMean t p k ≤ N * k * Real.exp (-(ε ^ 2 * (t * p) / 2)) := by
  have h1 := posPartMean_le t hp0 hp1 k
  have h2 := binom_lower_tail (t := t) hp0 hp1 hε0 hε1 hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc N * posPartMean t p k ≤ N * (k * ∑ j ∈ range (k + 1), binomMass t p j) :=
        mul_le_mul_of_nonneg_left h1 hN
    _ ≤ N * (k * Real.exp (-(ε ^ 2 * (t * p) / 2))) := by gcongr
    _ = N * k * Real.exp (-(ε ^ 2 * (t * p) / 2)) := by ring

end ExactMinCut.Section06

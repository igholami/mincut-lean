import Mathlib

/-!
# Lemma 8.2 (independent Poisson counts) — combinatorial and distributional core

Paper reference: Section 8.1, Lemma 8.2 and its proof.

**Statement.** Let `x₁, …, x_p` be nonnegative opaque masses with positive total `W`, `d > 0`, and `L`
a positive integer. Independent counts `Nᵢ ∼ Pois(L xᵢ / d)` can be generated in expected
`O(p + L + LW/d)` work, using only addition, subtraction and comparison on opaque registers.

**Proof structure.** Pad to a power-of-two length and partition the decreasing ranks into groups of
sizes `1, 1, 2, 4, …` by repeated selection (no sorting). With `b_g` the maximum of group `g` and
`s_g` its size,
  `∑_g s_g b_g ≤ 2W`                                   (`envelope_le`)
For each member `i` of group `g`, draw `Pois(L b_g / d)` and retain each occurrence with probability
`xᵢ / b_g`; thinning gives `Pois(L xᵢ / d)` (`thinning_general`). The register scalings cost
`O((1 + log(p+1))(1 + log(L+1)))`, which is `O(p + L)` (`log_mul_log_le`).

In this file ranks are `0, 1, 2, …`; the groups are `G₀ = {0}` and `G_k = [2^{k-1}, 2^k)` for
`k ≥ 1`, of sizes `1, 1, 2, 4, …`, and `x` is the mass by rank (nonincreasing, nonnegative,
extended by zero beyond the padded length).
-/

namespace ExactMinCut.Section08

open Finset Real

/-- `∑_g s_g b_g` over the groups `G₀, …, G_q` covering ranks `< 2^q`:
`x 0 + ∑_{k=1}^{q} 2^{k-1} x(2^{k-1})`. -/
noncomputable def envelopeSum (x : ℕ → ℝ) (q : ℕ) : ℝ :=
  x 0 + ∑ k ∈ range q, 2 ^ k * x (2 ^ k)

/-- Key step: the next group's envelope is charged to twice the mass of the current group. -/
lemma envelope_aux (x : ℕ → ℝ) (hanti : Antitone x) (_hnn : ∀ r, 0 ≤ x r) (q : ℕ) :
    envelopeSum x (q + 1) + 2 ^ (q + 1) * x (2 ^ (q + 1)) ≤
      2 * ∑ r ∈ range (2 ^ (q + 1)), x r := by
  induction q with
  | zero =>
    simp only [envelopeSum, zero_add, range_one, sum_singleton, pow_zero, one_mul, pow_one]
    rw [show (2 : ℕ) = 1 + 1 from rfl, sum_range_succ, sum_range_one]
    have h1 : x 1 ≤ x 0 := hanti (by norm_num)
    have h2 : x 2 ≤ x 1 := hanti (by norm_num)
    push_cast; linarith
  | succ q ih =>
    have hsplit : ∑ r ∈ range (2 ^ (q + 2)), x r =
        ∑ r ∈ range (2 ^ (q + 1)), x r + ∑ r ∈ Ico (2 ^ (q + 1)) (2 ^ (q + 2)), x r := by
      rw [sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (by omega))]
    -- every rank in `[2^{q+1}, 2^{q+2})` has mass at least `x (2^{q+2})`
    have hgroup : (2 : ℝ) ^ (q + 1) * x (2 ^ (q + 2)) ≤
        ∑ r ∈ Ico (2 ^ (q + 1)) (2 ^ (q + 2)), x r := by
      have hcard : (Ico (2 ^ (q + 1)) (2 ^ (q + 2))).card = 2 ^ (q + 1) := by
        rw [Nat.card_Ico, pow_succ 2 (q + 1)]; omega
      calc (2 : ℝ) ^ (q + 1) * x (2 ^ (q + 2))
          = ∑ _r ∈ Ico (2 ^ (q + 1)) (2 ^ (q + 2)), x (2 ^ (q + 2)) := by
            rw [sum_const, hcard, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ r ∈ Ico (2 ^ (q + 1)) (2 ^ (q + 2)), x r :=
            sum_le_sum fun r hr => hanti (mem_Ico.1 hr).2.le
    have hstep : envelopeSum x (q + 2) = envelopeSum x (q + 1) + 2 ^ (q + 1) * x (2 ^ (q + 1)) := by
      simp only [envelopeSum, sum_range_succ]; ring
    rw [hstep, hsplit]
    have : (2 : ℝ) ^ (q + 2) = 2 * 2 ^ (q + 1) := by ring
    rw [this]
    nlinarith [ih, hgroup]

/-- **The envelope bound** `∑_g s_g b_g ≤ 2W`. -/
theorem envelope_le (x : ℕ → ℝ) (hanti : Antitone x) (hnn : ∀ r, 0 ≤ x r) (q : ℕ) :
    envelopeSum x q ≤ 2 * ∑ r ∈ range (2 ^ q), x r := by
  rcases q with _ | q
  · simp [envelopeSum]; linarith [hnn 0]
  · have := envelope_aux x hanti hnn q
    have : 0 ≤ (2 : ℝ) ^ (q + 1) * x (2 ^ (q + 1)) := mul_nonneg (by positivity) (hnn _)
    linarith

/-- **Poisson thinning with a general mean.** Retaining each occurrence of a `Pois(μ)` count with
probability `r` gives `Pois(μ r)`:
`∑_{i ≥ 0} e^{-μ} μ^{j+i}/(j+i)! · C(j+i, j) r^j (1-r)^i = e^{-μr} (μr)^j / j!`. -/
theorem thinning_general (μ r : ℝ) (j : ℕ) :
    HasSum (fun i : ℕ => exp (-μ) * μ ^ (j + i) / (j + i).factorial * ((j + i).choose j) *
      r ^ j * (1 - r) ^ i) (exp (-(μ * r)) * (μ * r) ^ j / j.factorial) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (μ * (1 - r))
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := h.mul_left (exp (-μ) * (μ * r) ^ j / j.factorial)
  have hexp : exp (-μ) * (μ * r) ^ j / j.factorial * exp (μ * (1 - r)) =
      exp (-(μ * r)) * (μ * r) ^ j / j.factorial := by
    have : exp (-μ) * exp (μ * (1 - r)) = exp (-(μ * r)) := by rw [← exp_add]; ring_nf
    calc exp (-μ) * (μ * r) ^ j / j.factorial * exp (μ * (1 - r))
        = (exp (-μ) * exp (μ * (1 - r))) * (μ * r) ^ j / j.factorial := by ring
      _ = exp (-(μ * r)) * (μ * r) ^ j / j.factorial := by rw [this]
  rw [hexp] at h2
  refine h2.congr_fun fun i => ?_
  have hc : ((j + i).choose j : ℝ) = (j + i).factorial / (j.factorial * i.factorial) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := j + i) (k := j) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    have h' : ((j + i).choose j : ℝ) * j.factorial * i.factorial = (j + i).factorial := by
      exact_mod_cast h
    rw [eq_div_iff (by positivity), ← h']
    ring
  rw [hc]
  have hf1 : ((j + i).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : (j.factorial : ℝ) ≠ 0 := by positivity
  have hf3 : (i.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [mul_pow, mul_pow, pow_add]
  ring

/-- `(1 + k)² ≤ 4 · 2^k`. -/
lemma one_add_sq_le_four_pow (k : ℕ) : (1 + k) ^ 2 ≤ 4 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num
    · have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [h2]; nlinarith

/-- `(1 + log₂ a)² ≤ 4a` for `a ≥ 1`. -/
lemma one_add_log_sq_le {a : ℕ} (ha : 1 ≤ a) : (1 + Nat.log 2 a) ^ 2 ≤ 4 * a := by
  have hk : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
  have := one_add_sq_le_four_pow (Nat.log 2 a)
  omega

/-- The register-scaling cost `(1 + log(p+1))(1 + log(L+1)) ≤ 2((p+1) + (L+1))`. -/
theorem log_mul_log_le (p L : ℕ) :
    (1 + Nat.log 2 (p + 1)) * (1 + Nat.log 2 (L + 1)) ≤ 2 * ((p + 1) + (L + 1)) := by
  have h1 := one_add_log_sq_le (a := p + 1) (by omega)
  have h2 := one_add_log_sq_le (a := L + 1) (by omega)
  nlinarith [sq_nonneg ((1 + Nat.log 2 (p + 1) : ℤ) - (1 + Nat.log 2 (L + 1)))]

end ExactMinCut.Section08

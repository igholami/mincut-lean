import Mathlib

/-!
# Lemma 4.3 (ratio-Poisson sampling) — distributional core

Paper reference: Section 4.2, Lemma 4.3 and its proof.

**Statement.** For a nonnegative opaque register `y` and a positive opaque register `d`, an exact
Poisson variable of mean `y/d` can be generated in expected `O(1 + y/d)` time and fair bits.

**Construction.**
1. *Mean-one Poisson.* Propose `k` = number of heads before the first tail (probability
   `2^{-k-1}`); accept with the rational probability `2^{k-1}/k!` (an exact rational ratio coin
   on multiword integers); otherwise repeat.
2. *Whole units.* Starting from a copy of `y`, subtract `d` while the copy is `≥ d`, adding an
   independent mean-one Poisson count each time.
3. *Remainder.* For the remainder `x < d`, draw one more mean-one Poisson count and retain each of
   its units independently with probability `x/d` (Lemma 4.1).

**This file** proves the distributional facts used:
* `rejection_hasSum`: the first accepted proposal of independent rounds has law `q·a / s`,
  `s = ∑ q a` (rejection sampling).
* `accept_le_one`: the acceptance probabilities `2^{k-1}/k!` are at most one.
* `acceptance_total`: `∑_k 2^{-k-1} 2^{k-1}/k! = e/4`, so the accepted law is Poisson(1)
  (`meanOne_law`), and the expected number of rounds is `4/e < 2` (`rounds_lt_two`).
* `thinning_hasSum`: retaining each unit of a Poisson(1) count with probability `r` gives
  Poisson(`r`).
* Superposition (adding independent Poisson counts adds the means) is Mathlib's
  `ProbabilityTheory.poissonMeasure_conv_poissonMeasure`, re-exported as `superposition`.
* `proposal_moment_summable`: the geometric proposal has finite moments of every order, so the
  polynomial multiword factorial work has bounded expectation.
-/

namespace ExactMinCut.Section04

open Real Finset

/-- Rejection sampling: if a round proposes `k` with probability `q k` and accepts it with
probability `a k`, rounds being independent, then the probability that the first acceptance happens
at round `t` with value `k` is `(1 - s)^t q_k a_k`, where `s = ∑ q a`. Summing over `t` gives
`q_k a_k / s`. -/
theorem rejection_hasSum {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (qa : ℝ) :
    HasSum (fun t : ℕ => (1 - s) ^ t * qa) (qa / s) := by
  have hgeom := hasSum_geometric_of_lt_one (r := 1 - s) (by linarith) (by linarith)
  have := hgeom.mul_right qa
  convert this using 1
  rw [sub_sub_cancel]; field_simp

/-- The proposal law: `k` heads before the first tail. -/
noncomputable def proposal (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)

/-- The acceptance probability `2^{k-1}/k!`, written as `2^k / (2 k!)`. -/
noncomputable def accept (k : ℕ) : ℝ := 2 ^ k / (2 * (k.factorial : ℝ))

lemma two_pow_le_two_mul_factorial (k : ℕ) : (2 : ℝ) ^ k ≤ 2 * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ]; push_cast
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have : (2 : ℝ) ≤ k + 1 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                   linarith
      have hf : (0 : ℝ) ≤ k.factorial := by positivity
      nlinarith

/-- The acceptance probabilities are at most one ("the first three are one half, one, and one,
and each subsequent term decreases"). -/
lemma accept_le_one (k : ℕ) : accept k ≤ 1 := by
  unfold accept
  rw [div_le_one (by positivity)]
  exact two_pow_le_two_mul_factorial k

lemma accept_nonneg (k : ℕ) : 0 ≤ accept k := by unfold accept; positivity

/-- The unnormalized acceptance mass: `2^{-k-1} · 2^{k-1}/k! = 1/(4 k!)`. -/
lemma proposal_mul_accept (k : ℕ) : proposal k * accept k = 1 / (4 * k.factorial) := by
  unfold proposal accept
  rw [div_pow, one_pow, pow_succ]
  field_simp
  ring

/-- `∑_k 1/(4 k!) = e/4`. -/
lemma acceptance_total : HasSum (fun k => proposal k * accept k) (exp 1 / 4) := by
  simp_rw [proposal_mul_accept]
  have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  have := h.div_const 4
  convert this using 1
  ext k; simp; ring

/-- The accepted value has the mean-one Poisson law `e^{-1}/k!`. -/
lemma meanOne_law (k : ℕ) :
    proposal k * accept k / (exp 1 / 4) = exp (-1) / k.factorial := by
  rw [proposal_mul_accept, exp_neg]
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  field_simp

/-- The mean-one Poisson law is a probability distribution (it sums to one), so rejection sampling
terminates almost surely. -/
lemma meanOne_hasSum : HasSum (fun k : ℕ => exp (-1) / k.factorial) 1 := by
  have h := acceptance_total.div_const (exp 1 / 4)
  rw [div_self (by positivity)] at h
  exact h.congr_fun fun k => (meanOne_law k).symm

/-- The expected number of rounds is `4/e < 2`. -/
lemma rounds_lt_two : 1 / (exp 1 / 4) < 2 := by
  have := Real.exp_one_gt_d9
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Total acceptance probability lies in `(0, 1]`. -/
lemma acceptance_total_bounds : 0 < exp 1 / 4 ∧ exp 1 / 4 ≤ 1 := by
  have := Real.exp_one_lt_d9
  constructor <;> [positivity; linarith]

/-- **Poisson thinning.** Retaining each unit of a Poisson(1) count independently with probability
`r ∈ [0,1]` yields a Poisson(`r`) count:
`∑_{n ≥ j} e^{-1}/n! · C(n,j) r^j (1-r)^{n-j} = e^{-r} r^j / j!`. -/
theorem thinning_hasSum (r : ℝ) (j : ℕ) :
    HasSum (fun i : ℕ => exp (-1) / (j + i).factorial * ((j + i).choose j) * r ^ j * (1 - r) ^ i)
      (exp (-r) * r ^ j / j.factorial) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (1 - r)
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := h.mul_left (exp (-1) * r ^ j / j.factorial)
  have hexp : exp (-1) * r ^ j / j.factorial * exp (1 - r) = exp (-r) * r ^ j / j.factorial := by
    have : exp (-1) * exp (1 - r) = exp (-r) := by rw [← exp_add]; ring_nf
    calc exp (-1) * r ^ j / j.factorial * exp (1 - r)
        = (exp (-1) * exp (1 - r)) * r ^ j / j.factorial := by ring
      _ = exp (-r) * r ^ j / j.factorial := by rw [this]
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

/-- **Superposition.** Adding independent Poisson counts adds their means (Mathlib). -/
theorem superposition (r₁ r₂ : NNReal) :
    (ProbabilityTheory.poissonMeasure r₁).conv (ProbabilityTheory.poissonMeasure r₂) =
      ProbabilityTheory.poissonMeasure (r₁ + r₂) :=
  ProbabilityTheory.poissonMeasure_conv_poissonMeasure r₁ r₂

/-- The empty sum of counts: `Po(0)` is the point mass at zero. -/
lemma poisson_zero : ProbabilityTheory.poissonMeasure 0 = MeasureTheory.Measure.dirac 0 := by
  ext s _
  rw [ProbabilityTheory.poissonMeasure, MeasureTheory.Measure.sum_apply _ (by measurability)]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

/-- Law of the sum of `u` independent mean-one counts (steps 1–2 of the construction). -/
noncomputable def unitsLaw : ℕ → MeasureTheory.Measure ℕ
  | 0 => MeasureTheory.Measure.dirac 0
  | u + 1 => (unitsLaw u).conv (ProbabilityTheory.poissonMeasure 1)

lemma unitsLaw_eq (u : ℕ) : unitsLaw u = ProbabilityTheory.poissonMeasure u := by
  induction u with
  | zero => rw [unitsLaw, Nat.cast_zero, poisson_zero]
  | succ u ih => rw [unitsLaw, ih, superposition]; push_cast; rfl

/-- **Lemma 4.3, the output law.** If `y = u d + x` with `u` whole-unit subtractions and remainder
`0 ≤ x < d` (`d > 0`), the sum of `u` mean-one counts and the `x/d`-thinned last count (which is
`Po(x/d)` by `thinning_hasSum`) is `Po(y/d)`. -/
theorem ratio_poisson_law {y d x : NNReal} {u : ℕ} (hd : 0 < d) (hy : y = u * d + x) :
    (unitsLaw u).conv (ProbabilityTheory.poissonMeasure (x / d)) =
      ProbabilityTheory.poissonMeasure (y / d) := by
  rw [unitsLaw_eq, superposition]
  congr 1
  rw [hy, add_div, mul_div_assoc, div_self hd.ne', mul_one]

/-- The geometric proposal has finite moments of every fixed order: `∑ 2^{-k-1} (k+1)^c < ∞`.
Hence the work of the exact rational acceptance coin, polynomial in `k`, has bounded expectation. -/
theorem proposal_moment_summable (c : ℕ) :
    Summable (fun k : ℕ => proposal k * ((k : ℝ) + 1) ^ c) := by
  unfold proposal
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) c (r := 1 / 2) (by norm_num)
  have h' : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ c * (1 / 2) ^ (k + 1)) := by
    have := (summable_nat_add_iff 1).2 h
    refine (this.mul_left 1).congr fun k => ?_
    push_cast; ring
  exact h'.congr fun k => by ring

end ExactMinCut.Section04

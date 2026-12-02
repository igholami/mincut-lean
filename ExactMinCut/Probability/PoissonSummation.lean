import Mathlib
import ExactMinCut.Probability.StoppedPoisson

/-!
# Expected decrease over a Poisson slot

Paper reference: §9.1–9.2 (Lemma 9.2 and the drift in the proof of Lemma 9.3): the integrated
decrease of the potential uses the left limit `g(s−)` of a nonincreasing history-dependent weight
against the arrival measure.

In slot form: a slot has `X ∼ Po(m)` occurrences of one edge; the `s`-th occurrence lowers the
potential by `b s`, where `b` is nonincreasing and determined by the state before the slot (the weight
of the first separated index after `s − 1` acceptances), and the weight after the slot is `b (X+1)`.

* `pp_succ`: `m · Po_m(x) = (x+1) · Po_m(x+1)`.
* `expected_decrease_ge`: `m · E[b(X+1)] ≤ E[∑_{s ≤ X} b s]` for every nonincreasing `b ≥ 0`
  (the slot form of `∫ g(s−) dμ ≥ ∫ g dμ` with `g` evaluated after the slot).
-/

namespace ExactMinCut.Probability

open Real Finset
open scoped NNReal ENNReal

noncomputable section

lemma pp_succ (m : ℝ) (x : ℕ) : m * pp m x = (x + 1 : ℕ) * pp m (x + 1) := by
  unfold pp
  rw [Nat.factorial_succ]
  have hf : (x.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Expected decrease over a slot.** -/
theorem expected_decrease_ge (m : ℝ≥0) (b : ℕ → ℝ≥0∞) (hb : Antitone b) :
    ENNReal.ofReal m * ∑' x, poisPMF m x * b (x + 1) ≤
      ∑' x, poisPMF m x * ∑ s ∈ range x, b (s + 1) := by
  rw [← ENNReal.tsum_mul_left]
  -- `m · Po(x) = (x+1) Po(x+1)`
  have h1 : ∀ x, ENNReal.ofReal m * (poisPMF m x * b (x + 1)) =
      (fun y => ((y : ℕ) : ℝ≥0∞) * poisPMF m y * b y) (x + 1) := by
    intro x
    simp only [poisPMF_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul m.coe_nonneg, pp_succ, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
  simp_rw [h1]
  -- the `y = 0` term vanishes
  have hshift := tsum_eq_zero_add' (f := fun y => ((y : ℕ) : ℝ≥0∞) * poisPMF m y * b y)
    ENNReal.summable
  simp only [Nat.cast_zero, zero_mul, zero_add] at hshift
  rw [← hshift]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [mul_comm ((y : ℕ) : ℝ≥0∞), mul_assoc]
  gcongr
  -- `y · b y ≤ ∑_{s < y} b (s+1)`
  calc ((y : ℕ) : ℝ≥0∞) * b y = ∑ _s ∈ range y, b y := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ s ∈ range y, b (s + 1) :=
        sum_le_sum fun s hs => hb (Nat.succ_le_of_lt (mem_range.1 hs))

end

end ExactMinCut.Probability

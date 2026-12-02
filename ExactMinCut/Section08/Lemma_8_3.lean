import Mathlib
import ExactMinCut.Section07.Lemma_7_3

/-!
# Lemma 8.3 (cell distribution and total count) — the total-count bound (9)

Paper reference: §8.2, Lemma 8.3: conditional on priorities, an original edge `a` of the
aggregated pair `e` has a Poisson count of mean `L c_a / τ_e`; if `N` is the total occurrence
count then `E N ≤ 2L(n − 1)` (9): "Summing conditional means gives `EN = L E ∑_e c_e/τ_e ≤ 2L(n−1)`.
The equality aggregates original capacities within each pair; the inequality is Lemma 7.1."

**Formulation.** The priorities `R` have the product law `priorityLaw`; conditional on `R`, the
counts `(N_a)_a` are independent Poisson with means `L c_a t_{pr a}` where `t_e = 1/τ_e` is the
connection time of Lemma 7.1. The joint law is `priorityLaw.bind countLaw`.

* `lintegral_poisson_id`: a Poisson variable of rate `r` has mean `r`.
* `lemma_8_3_count` (**(9)**): `E N ≤ 2L(n − 1)` for a connected aggregated multigraph.

The cellwise Poisson splitting statement of Lemma 8.3 (independent Poisson counts in the rounded
cells) is outstanding.
-/

namespace ExactMinCut.Section08

open Finset Classical MeasureTheory ProbabilityTheory ExactMinCut.Graph ExactMinCut.Section07
open scoped ENNReal NNReal

noncomputable section

/-- The mean of a Poisson variable. -/
theorem lintegral_poisson_id (r : ℝ≥0) : ∫⁻ n, (n : ℝ≥0∞) ∂poissonMeasure r = r := by
  have hsum : HasSum (fun n : ℕ => Real.exp (-r) * (r : ℝ) ^ n / (n.factorial) * n) (r : ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
    have := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
    rw [mul_one] at this
    convert this using 1
    funext n
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [poissonMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  have hnn : ∀ n : ℕ, 0 ≤ Real.exp (-r) * (r : ℝ) ^ n / (n.factorial) * n :=
    fun n => by positivity
  calc ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / (n.factorial)) • (n : ℝ≥0∞)
      = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / (n.factorial) * n) := by
        refine tsum_congr fun n => ?_
        rw [smul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (∑' n : ℕ, Real.exp (-r) * (r : ℝ) ^ n / (n.factorial) * n) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable).symm
    _ = r := by rw [hsum.tsum_eq, ENNReal.ofReal_coe_nnreal]

variable {V E α : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype α]
  [DecidableEq α]

variable (G : Multigraph V E) (pr : α → E) (co : α → ℝ) (L : ℝ≥0)

/-- Conditional Poisson rates `L c_a t_{pr a}`. -/
def rate (R : E → ℕ) (a : α) : ℝ≥0 :=
  ((L : ℝ≥0∞) * ENNReal.ofReal (co a) * connTime G (recip (pairCap pr co) R) (pr a)).toNNReal

/-- Conditional law of the counts given the priorities. -/
def countLaw (R : E → ℕ) : Measure (α → ℕ) := Measure.pi fun a => poissonMeasure (rate G pr co L R a)

/-- Joint law of priorities and counts. -/
def priorityCountLaw : Measure ((E → ℕ) × (α → ℕ)) :=
  (priorityLaw (E := E)).bind fun R => (countLaw G pr co L R).map (fun N => (R, N))

variable {G pr co}

lemma connTime_lt_top (hconn : ∀ u v, G.Joined univ u v) (hco : ∀ a, 0 < co a)
    (hne : ∀ e, ∃ a, pr a = e) (R : E → ℕ) (e : E) :
    connTime G (recip (pairCap pr co) R) e < ⊤ := by
  have hpos : ∀ f, 0 < pairCap pr co f := by
    intro f; obtain ⟨b, hb⟩ := hne f
    exact Finset.sum_pos (fun b _ => hco b) ⟨b, by simp [hb]⟩
  calc connTime G (recip (pairCap pr co) R) e ≤ univ.sup (recip (pairCap pr co) R) :=
        btime_le (subset_refl _) (hconn _ _)
    _ < ⊤ := by
        rw [Finset.sup_lt_iff (by simp)]
        intro f _
        unfold recip kappa
        rw [ENNReal.inv_lt_top]
        exact ENNReal.mul_pos (by simp) (by simp [hpos f])

/-- **(9).** `E N ≤ 2L(n − 1)`. -/
theorem lemma_8_3_count [Nonempty V] (hconn : ∀ u v, G.Joined univ u v) (hco : ∀ a, 0 < co a)
    (hne : ∀ e, ∃ a, pr a = e) :
    ∫⁻ ω, ((∑ a, ω.2 a : ℕ) : ℝ≥0∞) ∂(priorityCountLaw G pr co L) ≤
      2 * L * ((Fintype.card V : ℝ≥0∞) - 1) := by
  have hpos : ∀ f, 0 < pairCap pr co f := by
    intro f; obtain ⟨b, hb⟩ := hne f
    exact Finset.sum_pos (fun b _ => hco b) ⟨b, by simp [hb]⟩
  unfold priorityCountLaw
  rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  -- conditional expectation of the total count
  have hinner : ∀ R : E → ℕ, ∫⁻ ω, ((∑ a, ω.2 a : ℕ) : ℝ≥0∞)
      ∂((countLaw G pr co L R).map fun N => (R, N)) = L * Zsum G (pairCap pr co) R := by
    intro R
    rw [lintegral_map Measurable.of_discrete Measurable.of_discrete]
    simp only [Nat.cast_sum]
    rw [lintegral_finsetSum _ fun a _ => Measurable.of_discrete]
    have hev : ∀ a, ∫⁻ N, (N a : ℝ≥0∞) ∂countLaw G pr co L R = rate G pr co L R a := by
      intro a
      unfold countLaw
      rw [← lintegral_map (f := fun n : ℕ => (n : ℝ≥0∞)) Measurable.of_discrete
        (measurable_pi_apply a), (measurePreserving_eval (μ := fun a =>
          poissonMeasure (rate G pr co L R a)) a).map_eq, lintegral_poisson_id]
    simp_rw [hev]
    unfold rate Zsum
    simp_rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.ofReal_ne_top) (connTime_lt_top hconn hco hne R _).ne)]
    -- aggregate original capacities within each pair
    rw [Finset.mul_sum, ← Finset.sum_fiberwise univ pr]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [pairCap, ENNReal.ofReal_sum_of_nonneg (fun a _ => (hco a).le), Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
    ring
  simp_rw [hinner]
  rw [lintegral_const_mul _ Measurable.of_discrete]
  calc (L : ℝ≥0∞) * ∫⁻ R, Zsum G (pairCap pr co) R ∂priorityLaw
      ≤ L * (2 * ((Fintype.card V : ℝ≥0∞) - 1)) := by
        gcongr
        exact lemma_7_1_expectation G hpos
    _ = 2 * L * ((Fintype.card V : ℝ≥0∞) - 1) := by ring

end

end ExactMinCut.Section08

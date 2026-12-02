import Mathlib
import ExactMinCut.Probability.Chernoff

/-!
# Chernoff bounds for the number of independent draws landing in a set

Paper references: §6.2 ("Each cut count is a sum of independent Bernoulli variables … Applying a
Chernoff bound …"; "A one-cut Chernoff bound makes that count at most `L_s/8`").

Independent draws `ω i ∼ μ i` (`i ∈ ι`, the product measure `Measure.pi μ`); `cnt B ω` is the number
of draws in the measurable set `B`; `m = ∑ᵢ μᵢ(B)` is its mean.

* `integral_exp_cnt`: `E e^{θ·cnt} = ∏ᵢ (1 + (e^θ − 1) μᵢ(B)) ≤ e^{(e^θ − 1) m}`.
* `cnt_lower_tail`: for `0 ≤ ε ≤ 1` and `k ≤ (1−ε)m`, `P[cnt ≤ k] ≤ e^{−ε² m/2}`.
* `cnt_upper_tail`: for `θ ≥ 0`, `P[cnt ≥ k] ≤ e^{−θk + (e^θ − 1)m}`.
-/

namespace ExactMinCut.Probability

open Real Finset MeasureTheory Classical

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]

/-- The number of draws in `B`. -/
def cnt (B : Set α) (ω : ι → α) : ℕ := (univ.filter fun i => ω i ∈ B).card

/-- The mean count. -/
def meanCnt (μ : ι → Measure α) (B : Set α) : ℝ := ∑ i, (μ i).real B

/-- One factor of the moment generating function. -/
def mfac (B : Set α) (θ : ℝ) (a : α) : ℝ := 1 + (exp θ - 1) * B.indicator (fun _ => (1 : ℝ)) a

lemma exp_cnt (B : Set α) (θ : ℝ) (ω : ι → α) :
    exp (θ * cnt B ω) = ∏ i, mfac B θ (ω i) := by
  have h : ∀ i, mfac B θ (ω i) = if ω i ∈ B then exp θ else 1 := by
    intro i; unfold mfac; by_cases hi : ω i ∈ B <;> simp [hi]
  simp_rw [h]
  rw [prod_ite, prod_const_one, mul_one, prod_const, ← exp_nat_mul, cnt, mul_comm]

variable (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {B : Set α}

lemma integrable_mfac (hB : MeasurableSet B) (θ : ℝ) (i : ι) : Integrable (mfac B θ) (μ i) :=
  (integrable_const 1).add (((integrable_const (1 : ℝ)).indicator hB).const_mul _)

lemma integral_mfac (hB : MeasurableSet B) (θ : ℝ) (i : ι) :
    ∫ a, mfac B θ a ∂(μ i) = 1 + (exp θ - 1) * (μ i).real B := by
  unfold mfac
  rw [integral_add (integrable_const 1) (((integrable_const (1 : ℝ)).indicator hB).const_mul _),
    integral_const, integral_const_mul, integral_indicator_const _ hB]
  simp

lemma mfac_factor_nonneg (θ : ℝ) (i : ι) : 0 ≤ 1 + (exp θ - 1) * (μ i).real B := by
  have hp0 : 0 ≤ (μ i).real B := measureReal_nonneg
  have hp1 : (μ i).real B ≤ 1 := measureReal_le_one
  have := exp_pos θ
  nlinarith

/-- **Exponential moment of the count.** -/
theorem integral_exp_cnt (hB : MeasurableSet B) (θ : ℝ) :
    ∫ ω, exp (θ * cnt B ω) ∂(Measure.pi μ) = ∏ i, (1 + (exp θ - 1) * (μ i).real B) ∧
      ∏ i, (1 + (exp θ - 1) * (μ i).real B) ≤ exp ((exp θ - 1) * meanCnt μ B) := by
  refine ⟨?_, ?_⟩
  · simp_rw [exp_cnt B θ]
    rw [integral_fintype_prod_eq_prod (fun _ => mfac B θ)]
    exact prod_congr rfl fun i _ => integral_mfac μ hB θ i
  · unfold meanCnt
    rw [mul_sum, exp_sum]
    refine prod_le_prod₀ (fun i _ => mfac_factor_nonneg μ θ i) fun i _ => ?_
    have := add_one_le_exp ((exp θ - 1) * (μ i).real B)
    linarith

lemma integrable_exp_cnt (hB : MeasurableSet B) (θ : ℝ) :
    Integrable (fun ω : ι → α => exp (θ * cnt B ω)) (Measure.pi μ) := by
  simp_rw [exp_cnt B θ]
  exact Integrable.fintype_prod fun i => integrable_mfac μ hB θ i

/-- Markov's inequality for the exponential of the count. -/
lemma markov_exp_cnt (hB : MeasurableSet B) (θ c : ℝ) :
    (Measure.pi μ).real {ω | 1 ≤ exp (θ * cnt B ω + c)} ≤
      exp c * ∏ i, (1 + (exp θ - 1) * (μ i).real B) := by
  have hint : Integrable (fun ω : ι → α => exp (θ * cnt B ω) * exp c) (Measure.pi μ) :=
    (integrable_exp_cnt μ hB θ).mul_const _
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => by positivity) hint 1
  rw [one_mul, integral_mul_const, (integral_exp_cnt μ hB θ).1] at h
  have hset : {ω : ι → α | 1 ≤ exp (θ * cnt B ω + c)} = {ω | 1 ≤ exp (θ * cnt B ω) * exp c} := by
    ext ω; simp only [Set.mem_ofPred_eq, exp_add]
  rw [hset]; linarith [h]

/-- **Chernoff lower tail.** -/
theorem cnt_lower_tail (hB : MeasurableSet B) {ε k : ℝ} (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
    (hk : k ≤ (1 - ε) * meanCnt μ B) :
    (Measure.pi μ).real {ω | (cnt B ω : ℝ) ≤ k} ≤ exp (-(ε ^ 2 * meanCnt μ B / 2)) := by
  have hsub : {ω : ι → α | (cnt B ω : ℝ) ≤ k} ⊆ {ω | 1 ≤ exp (-ε * cnt B ω + ε * k)} := by
    intro ω hω
    exact one_le_exp (by simp only [Set.mem_ofPred_eq] at hω; nlinarith)
  have hm := markov_exp_cnt μ hB (-ε) (ε * k)
  have hmgf := (integral_exp_cnt μ hB (-ε)).2
  have hm0 : 0 ≤ meanCnt μ B := sum_nonneg fun i _ => measureReal_nonneg
  have hquad := exp_neg_le_quadratic hε0
  calc (Measure.pi μ).real {ω | (cnt B ω : ℝ) ≤ k}
      ≤ (Measure.pi μ).real {ω | 1 ≤ exp (-ε * cnt B ω + ε * k)} := measureReal_mono hsub
    _ ≤ exp (ε * k) * exp ((exp (-ε) - 1) * meanCnt μ B) :=
        hm.trans (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le)
    _ = exp (ε * k + (exp (-ε) - 1) * meanCnt μ B) := by rw [← exp_add]
    _ ≤ exp (-(ε ^ 2 * meanCnt μ B / 2)) := by
        apply exp_le_exp.2
        have : ε * k ≤ ε * ((1 - ε) * meanCnt μ B) := mul_le_mul_of_nonneg_left hk hε0
        nlinarith

/-- **Chernoff upper tail.** -/
theorem cnt_upper_tail (hB : MeasurableSet B) {θ : ℝ} (hθ : 0 ≤ θ) (k : ℝ) :
    (Measure.pi μ).real {ω | k ≤ (cnt B ω : ℝ)} ≤ exp (-(θ * k) + (exp θ - 1) * meanCnt μ B) := by
  have hsub : {ω : ι → α | k ≤ (cnt B ω : ℝ)} ⊆ {ω | 1 ≤ exp (θ * cnt B ω + -(θ * k))} := by
    intro ω hω
    exact one_le_exp (by simp only [Set.mem_ofPred_eq] at hω; nlinarith)
  have hm := markov_exp_cnt μ hB θ (-(θ * k))
  have hmgf := (integral_exp_cnt μ hB θ).2
  calc (Measure.pi μ).real {ω | k ≤ (cnt B ω : ℝ)}
      ≤ (Measure.pi μ).real {ω | 1 ≤ exp (θ * cnt B ω + -(θ * k))} := measureReal_mono hsub
    _ ≤ exp (-(θ * k)) * exp ((exp θ - 1) * meanCnt μ B) :=
        hm.trans (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le)
    _ = exp (-(θ * k) + (exp θ - 1) * meanCnt μ B) := by rw [← exp_add]

end

end ExactMinCut.Probability

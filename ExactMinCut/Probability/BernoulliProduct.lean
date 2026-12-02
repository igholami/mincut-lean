import Mathlib

/-!
# Independent Bernoulli sampling of a finite set

Paper reference: §4 ("Elementary distributions"), §5.2 (independent edge sampling (2)).

`bernoulliSample p` is the law of a random subset of a finite type `α` that contains each `a`
independently with probability `p a ∈ [0,1]`: the product measure on `α → Bool`.

Main facts:
* `measure_allFalse`: `P[S ∩ C = ∅] = ∏_{a∈C} (1 - p a)`.
* `measure_missC_hitJ`: for disjoint `C`, `J`,
  `P[S ∩ C = ∅ ∧ S ∩ J ≠ ∅] = ∏_C (1-p) · (1 - ∏_J (1-p))` (as reals).
* `prod_one_sub_ge`: `∏ (1 - pᵢ) ≥ 1 - ∑ pᵢ` (the union bound for independent misses).
* `prod_one_sub_le_exp`: `∏ (1 - pᵢ) ≤ exp (-∑ pᵢ)`.
-/

namespace ExactMinCut.Probability

open MeasureTheory Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A probability vector on `α`: each entry in `[0,1]`. -/
structure ProbVec (α : Type*) where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  le_one : ∀ a, p a ≤ 1

set_option linter.deprecated false in
/-- The Bernoulli law on `Bool` with `P[true] = p`. -/
noncomputable def bernoulliBool (p : ℝ) (_h0 : 0 ≤ p) (h1 : p ≤ 1) : Measure Bool :=
  (PMF.bernoulli p.toNNReal (Real.toNNReal_le_one.2 h1)).toMeasure

instance (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (bernoulliBool p h0 h1) := by
  unfold bernoulliBool; infer_instance

set_option linter.deprecated false in
lemma bernoulliBool_false (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    bernoulliBool p h0 h1 {false} = ENNReal.ofReal (1 - p) := by
  unfold bernoulliBool
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bernoulli_apply]
  simp only [Bool.cond_false]
  rw [ENNReal.ofReal]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_sub (Real.toNNReal_le_one.2 h1), NNReal.coe_one, Real.coe_toNNReal p h0,
    Real.coe_toNNReal (1 - p) (by linarith)]

/-- The law of the independent sample. -/
noncomputable def bernoulliSample (P : ProbVec α) : Measure (α → Bool) :=
  Measure.pi fun a => bernoulliBool (P.p a) (P.nonneg a) (P.le_one a)

instance (P : ProbVec α) : IsProbabilityMeasure (bernoulliSample P) := by
  unfold bernoulliSample; infer_instance

/-- The event that the sample misses `C`. -/
def allFalse (C : Finset α) : Set (α → Bool) := {ω | ∀ a ∈ C, ω a = false}

lemma allFalse_eq_pi (C : Finset α) :
    allFalse C = Set.pi Set.univ (fun a => if a ∈ C then ({false} : Set Bool) else Set.univ) := by
  ext ω; simp only [allFalse, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h a; split_ifs with ha
    · exact h a ha
    · trivial
  · intro h a ha; have := h a; rw [ite_eq_left ha] at this; exact this

/-- `P[S ∩ C = ∅] = ∏_{a∈C} (1 - p a)`. -/
theorem measure_allFalse (P : ProbVec α) (C : Finset α) :
    bernoulliSample P (allFalse C) = ENNReal.ofReal (∏ a ∈ C, (1 - P.p a)) := by
  rw [allFalse_eq_pi, bernoulliSample, Measure.pi_pi]
  rw [ENNReal.ofReal_prod_of_nonneg (fun a _ => by linarith [P.le_one a])]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ C)]
  have h1 : ∏ a ∈ Finset.univ.filter (· ∈ C), bernoulliBool (P.p a) (P.nonneg a) (P.le_one a)
      (if a ∈ C then ({false} : Set Bool) else Set.univ) =
      ∏ a ∈ C, ENNReal.ofReal (1 - P.p a) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [ite_eq_left ha, bernoulliBool_false]
  have h2 : ∏ a ∈ Finset.univ.filter (fun a => ¬ a ∈ C),
      bernoulliBool (P.p a) (P.nonneg a) (P.le_one a)
      (if a ∈ C then ({false} : Set Bool) else Set.univ) = 1 := by
    refine Finset.prod_eq_one fun a ha => ?_
    rw [Finset.mem_filter] at ha
    rw [ite_eq_right ha.2, measure_univ]
  rw [h1, h2, mul_one]

lemma measurableSet_allFalse (C : Finset α) : MeasurableSet (allFalse C) := by
  rw [allFalse_eq_pi]
  exact MeasurableSet.univ_pi fun a => by split_ifs <;> simp

lemma prod_one_sub_nonneg (P : ProbVec α) (C : Finset α) : 0 ≤ ∏ a ∈ C, (1 - P.p a) :=
  Finset.prod_nonneg fun a _ => by linarith [P.le_one a]

lemma prod_one_sub_le_one (P : ProbVec α) (C : Finset α) : ∏ a ∈ C, (1 - P.p a) ≤ 1 :=
  Finset.prod_le_one₀ (fun a _ => by linarith [P.le_one a]) (fun a _ => by linarith [P.nonneg a])

/-- **Missing `C` and hitting `J`** (disjoint): the probability is
`∏_C (1-p) · (1 - ∏_J (1-p))`. Missing `C` and hitting `J` depend on disjoint coordinates. -/
theorem measure_missC_hitJ (P : ProbVec α) {C J : Finset α} (hCJ : Disjoint C J) :
    bernoulliSample P (allFalse C \ allFalse (C ∪ J)) =
      ENNReal.ofReal ((∏ a ∈ C, (1 - P.p a)) * (1 - ∏ a ∈ J, (1 - P.p a))) := by
  have hsub : allFalse (C ∪ J) ⊆ allFalse C := by
    intro ω h a ha; exact h a (Finset.mem_union_left _ ha)
  rw [measure_sdiff hsub (measurableSet_allFalse _).nullMeasurableSet (measure_ne_top _ _),
    measure_allFalse, measure_allFalse, Finset.prod_union hCJ,
    ← ENNReal.ofReal_sub _ (mul_nonneg (prod_one_sub_nonneg P C) (prod_one_sub_nonneg P J))]
  congr 1; ring

/-- The union bound for independent misses: `∏ (1 - pᵢ) ≥ 1 - ∑ pᵢ`. -/
theorem prod_one_sub_ge (P : ProbVec α) (C : Finset α) :
    1 - ∑ a ∈ C, P.p a ≤ ∏ a ∈ C, (1 - P.p a) := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert b C hb ih =>
    rw [Finset.sum_insert hb, Finset.prod_insert hb]
    have hp0 := P.nonneg b
    have hp1 := P.le_one b
    have hprod0 := prod_one_sub_nonneg P C
    have hprod1 := prod_one_sub_le_one P C
    nlinarith

/-- `∏ (1 - pᵢ) ≤ exp (-∑ pᵢ)`. -/
theorem prod_one_sub_le_exp (P : ProbVec α) (C : Finset α) :
    ∏ a ∈ C, (1 - P.p a) ≤ Real.exp (-∑ a ∈ C, P.p a) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun a _ => by linarith [P.le_one a])
  intro a _
  have := Real.add_one_le_exp (-P.p a)
  linarith

end ExactMinCut.Probability

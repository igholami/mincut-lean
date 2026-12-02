import Mathlib
import ExactMinCut.Section07.Lemma_7_1

/-!
# Lemma 7.3 (avoiding a fixed set of original edges)

Paper reference: Section 7, Lemma 7.3 and its proof.

**Setting.** Independently for each aggregate pair `e`: a priority `κₑ = 2^{Rₑ} cₑ`, where `Rₑ` is the
number of fair heads before the first tail (`P[R = j] = 2^{-j-1}`), and an original-edge
representative chosen with probability proportional to capacity. For a fixed set `B` of original
edges, `c_B(e)` is the capacity of the originals of `e` in `B`, so the representative of `e` lies in
`B` with probability `c_B(e)/cₑ`.

**Statement.** For a positive threshold `a`, the probability that some representative in `B`
belongs to a pair of priority at least `a` is at most `c(B)/a`.

**This file.**
* `geometric_tail`: `P[2^R c ≥ a] ≤ min {1, c/a} ≤ c/a` for the geometric head count.
* `lemma_7_3`: the union bound `∑ₑ P[κₑ ≥ a] · c_B(e)/cₑ ≤ ∑ₑ c_B(e)/a = c(B)/a`, using that the
  representative and the priority of a pair are independent (so the joint probability is the
  product), which is how the construction draws them.
-/

namespace ExactMinCut.Section07

open Finset

/-- Probability that the head count is at least `j`: `∑_{i ≥ j} 2^{-i-1} = 2^{-j}`. -/
lemma geometric_tail_hasSum (j : ℕ) :
    HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (j + i + 1)) ((1 / 2) ^ j) := by
  have h := (hasSum_geometric_two).mul_left ((1 / 2 : ℝ) ^ (j + 1))
  convert h using 1
  · ext i; rw [pow_add, pow_add]; ring_nf
  · rw [pow_succ]; ring

/-- The event `2^R c ≥ a` is `R ≥ j₀` for the least `j₀` with `2^{j₀} c ≥ a`, and its probability is
`2^{-j₀} ≤ c/a` when `a > c > 0`. Stated as: for every `j` with `2^j c ≥ a`, the least such `j`
has `2^{-j} ≤ 2c/a`, and the tail is at most `c/a` with the exact least exponent. -/
lemma geometric_tail {c a : ℝ} (_hc : 0 < c) (ha : 0 < a) (j₀ : ℕ)
    (hj₀ : a ≤ 2 ^ j₀ * c) (hmin : ∀ j < j₀, 2 ^ j * c < a) :
    (1 / 2 : ℝ) ^ j₀ ≤ min 1 (c / a) := by
  refine le_min (pow_le_one₀ (by norm_num) (by norm_num)) ?_
  rcases Nat.eq_zero_or_pos j₀ with rfl | hpos
  · simp at hj₀ ⊢; rw [le_div_iff₀ ha]; linarith
  · have := hmin (j₀ - 1) (by omega)
    -- `2^{j₀-1} c < a`, so `2^{-j₀} = 1/(2 · 2^{j₀-1}) ≤ c/a` iff `a ≤ 2^{j₀} c`
    rw [le_div_iff₀ ha, div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith

/-- **Lemma 7.3.** Let `prob e = P[κₑ ≥ a] ≤ cₑ/a` (`geometric_tail`) and let the representative
of `e` lie in `B` with probability `c_B(e)/cₑ`, independently of the priority. Then the probability
that some pair has priority `≥ a` and a marked representative is at most `c(B)/a`. -/
theorem lemma_7_3 {ι : Type*} (pairs : Finset ι) (c cB prob : ι → ℝ) {a : ℝ} (ha : 0 < a)
    (hc : ∀ e ∈ pairs, 0 < c e) (hcB0 : ∀ e ∈ pairs, 0 ≤ cB e)
    (hprob : ∀ e ∈ pairs, prob e ≤ c e / a) (_hprob0 : ∀ e ∈ pairs, 0 ≤ prob e)
    {p : ℝ} (hunion : p ≤ ∑ e ∈ pairs, prob e * (cB e / c e)) :
    p ≤ (∑ e ∈ pairs, cB e) / a := by
  refine hunion.trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun e he => ?_
  have hce := hc e he
  calc prob e * (cB e / c e) ≤ c e / a * (cB e / c e) :=
        mul_le_mul_of_nonneg_right (hprob e he) (div_nonneg (hcB0 e he) hce.le)
    _ = cB e / a := by field_simp

/-! ### The measure-theoretic statement

Original edges form a finite type `α`; `pr a` is the aggregated pair of `a` and `co a > 0` its
capacity, so `c e = ∑_{pr a = e} co a`. Representatives are drawn independently per pair from
`repPMF e` (probability `co a / c e` on the fiber of `e`), independently of the priorities. -/

section Measure

open MeasureTheory Classical
open scoped ENNReal

variable {E α : Type*} [Fintype E] [DecidableEq E] [Fintype α] [DecidableEq α]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]

variable (pr : α → E) (co : α → ℝ)

/-- Aggregate pair capacity. -/
noncomputable def pairCap (e : E) : ℝ := ∑ a ∈ univ.filter (fun a => pr a = e), co a

/-- Capacity of the originals of `e` lying in `B`. -/
noncomputable def pairCapIn (B : Finset α) (e : E) : ℝ :=
  ∑ a ∈ B.filter (fun a => pr a = e), co a

variable {pr co}

/-- The proportional representative law of a pair. -/
noncomputable def repPMF (hco : ∀ a, 0 < co a) (hne : ∀ e, ∃ a, pr a = e) (e : E) : PMF α :=
  PMF.ofFintype (fun a => if pr a = e then ENNReal.ofReal (co a / pairCap pr co e) else 0) (by
    have hpos : 0 < pairCap pr co e := by
      obtain ⟨a, ha⟩ := hne e
      exact Finset.sum_pos (fun b _ => hco b) ⟨a, by simp [ha]⟩
    rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => by
      exact div_nonneg (hco a).le hpos.le), ← Finset.sum_div]
    rw [show ∑ a ∈ univ.filter (fun a => pr a = e), co a = pairCap pr co e from rfl,
      div_self hpos.ne', ENNReal.ofReal_one])

/-- The joint law of priorities and representatives. -/
noncomputable def jointLaw (hco : ∀ a, 0 < co a) (hne : ∀ e, ∃ a, pr a = e) :
    Measure ((E → ℕ) × (E → α)) :=
  (priorityLaw (E := E)).prod (Measure.pi fun e => (repPMF hco hne e).toMeasure)

/-- The geometric tail as a measure: `P[R ≥ j₀] = 2^{-j₀}`. -/
lemma geomHalf_tail (j₀ : ℕ) : geomHalf {j | j₀ ≤ j} = (2⁻¹ : ℝ≥0∞) ^ j₀ := by
  have h := lintegral_geomHalf (Set.indicator {j | j₀ ≤ j} 1)
  rw [lintegral_indicator_one (MeasurableSet.of_discrete)] at h
  rw [h]
  have hsupp : Function.support (fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ (j + 1) *
      Set.indicator {j | j₀ ≤ j} 1 j) ⊆ Set.range (· + j₀) := by
    intro j hj
    by_contra hr
    apply hj
    have : ¬ j₀ ≤ j := fun h => hr ⟨j - j₀, by simp; omega⟩
    simp [Set.indicator, this]
  rw [← (add_left_injective j₀).tsum_eq hsupp]
  have : ∀ i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + j₀ + 1) * Set.indicator {j | j₀ ≤ j} 1 (i + j₀) =
      (2⁻¹ : ℝ≥0∞) ^ j₀ * ((2⁻¹) ^ i * 2⁻¹) := by
    intro i
    simp only [Set.indicator, Set.mem_ofPred_eq, le_add_iff_nonneg_left, zero_le, ite_true,
      Pi.one_apply, mul_one]
    ring
  simp_rw [this]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    mul_one]

/-- `P[2^R c ≥ a] ≤ c/a`. -/
lemma geomHalf_priority_tail {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    geomHalf {j : ℕ | ENNReal.ofReal a ≤ 2 ^ j * ENNReal.ofReal c} ≤ ENNReal.ofReal (c / a) := by
  have hiff : ∀ j : ℕ, (ENNReal.ofReal a ≤ 2 ^ j * ENNReal.ofReal c ↔ a ≤ 2 ^ j * c) := by
    intro j
    rw [show (2 : ℝ≥0∞) ^ j * ENNReal.ofReal c = ENNReal.ofReal (2 ^ j * c) by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal_iff (by positivity)
  have hex : ∃ j : ℕ, a ≤ 2 ^ j * c := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (a / c) (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, by rw [div_lt_iff₀ hc] at hj; linarith⟩
  set j₀ := Nat.find hex
  have hset : {j : ℕ | ENNReal.ofReal a ≤ 2 ^ j * ENNReal.ofReal c} = {j | j₀ ≤ j} := by
    ext j
    simp only [Set.mem_ofPred_eq, hiff]
    constructor
    · intro h; exact Nat.find_min' hex h
    · intro h
      calc a ≤ 2 ^ j₀ * c := Nat.find_spec hex
        _ ≤ 2 ^ j * c := by gcongr; norm_num
  rw [hset, geomHalf_tail]
  have hreal := geometric_tail hc ha j₀ (Nat.find_spec hex) (fun j hj => by
    have := Nat.find_min hex hj; push Not at this; exact this)
  calc (2⁻¹ : ℝ≥0∞) ^ j₀ = ENNReal.ofReal ((1 / 2 : ℝ) ^ j₀) := by
        rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp
    _ ≤ ENNReal.ofReal (c / a) := ENNReal.ofReal_le_ofReal (hreal.trans (min_le_right _ _))

/-- **Lemma 7.3 (measure-theoretic form).** Under the joint law, the probability that some pair has
priority at least `a` and a representative in `B` is at most `c(B)/a`. -/
theorem lemma_7_3_measure (hco : ∀ a, 0 < co a) (hne : ∀ e, ∃ a, pr a = e) (B : Finset α)
    {a : ℝ} (ha : 0 < a) :
    jointLaw hco hne {ω | ∃ e, ω.2 e ∈ B ∧ ENNReal.ofReal a ≤ kappa (pairCap pr co) ω.1 e} ≤
      ENNReal.ofReal ((∑ b ∈ B, co b) / a) := by
  have hpos : ∀ e, 0 < pairCap pr co e := by
    intro e; obtain ⟨b, hb⟩ := hne e
    exact Finset.sum_pos (fun b _ => hco b) ⟨b, by simp [hb]⟩
  -- union over pairs of product events
  have hsub : {ω : (E → ℕ) × (E → α) | ∃ e, ω.2 e ∈ B ∧
      ENNReal.ofReal a ≤ kappa (pairCap pr co) ω.1 e} ⊆
      ⋃ e ∈ (univ : Finset E), {R : E → ℕ | ENNReal.ofReal a ≤ kappa (pairCap pr co) R e} ×ˢ
        {ρ : E → α | ρ e ∈ B} := by
    rintro ⟨R, ρ⟩ ⟨e, h1, h2⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨e, mem_univ e, h2, h1⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  -- each pair contributes `P[κ_e ≥ a] P[ρ_e ∈ B] ≤ (c_e/a)(c_B(e)/c_e)`
  have hpair : ∀ e, jointLaw hco hne
      ({R : E → ℕ | ENNReal.ofReal a ≤ kappa (pairCap pr co) R e} ×ˢ {ρ : E → α | ρ e ∈ B}) ≤
      ENNReal.ofReal (pairCapIn pr co B e / a) := by
    intro e
    unfold jointLaw
    rw [Measure.prod_prod]
    have hR : priorityLaw (E := E) {R : E → ℕ | ENNReal.ofReal a ≤ kappa (pairCap pr co) R e} ≤
        ENNReal.ofReal (pairCap pr co e / a) := by
      have hpres := measurePreserving_eval (μ := fun _ : E => geomHalf) e
      have : {R : E → ℕ | ENNReal.ofReal a ≤ kappa (pairCap pr co) R e} =
          Function.eval e ⁻¹' {j : ℕ | ENNReal.ofReal a ≤ 2 ^ j * ENNReal.ofReal (pairCap pr co e)} :=
        rfl
      rw [this]
      unfold priorityLaw
      rw [hpres.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet]
      exact geomHalf_priority_tail (hpos e) ha
    have hρ : (Measure.pi fun e => (repPMF hco hne e).toMeasure) {ρ : E → α | ρ e ∈ B} =
        ENNReal.ofReal (pairCapIn pr co B e / pairCap pr co e) := by
      have hpres := measurePreserving_eval (μ := fun e : E => (repPMF hco hne e).toMeasure) e
      have : {ρ : E → α | ρ e ∈ B} = Function.eval e ⁻¹' (B : Set α) := rfl
      rw [this, hpres.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet,
        PMF.toMeasure_apply_finset]
      simp only [repPMF, PMF.ofFintype_apply]
      rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun b _ =>
        div_nonneg (hco b).le (hpos e).le), ← Finset.sum_div]
      rfl
    rw [hρ]
    calc priorityLaw {R : E → ℕ | ENNReal.ofReal a ≤ kappa (pairCap pr co) R e} *
          ENNReal.ofReal (pairCapIn pr co B e / pairCap pr co e)
        ≤ ENNReal.ofReal (pairCap pr co e / a) *
          ENNReal.ofReal (pairCapIn pr co B e / pairCap pr co e) := by gcongr
      _ = ENNReal.ofReal (pairCapIn pr co B e / a) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (hpos e).le ha.le)]
        congr 1
        field_simp [(hpos e).ne']
  refine (Finset.sum_le_sum fun e _ => hpair e).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun e => pairCapIn pr co B e / a) (fun e _ => div_nonneg
    (Finset.sum_nonneg fun b _ => (hco b).le) ha.le), ← Finset.sum_div]
  congr 2
  unfold pairCapIn
  rw [← Finset.sum_fiberwise B pr co]

end Measure

end ExactMinCut.Section07

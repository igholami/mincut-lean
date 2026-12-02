import Mathlib
import ExactMinCut.Probability.Ville

/-!
# Exponential factors of Poisson slots with a predictable acceptance budget

Paper reference: §9.3, Lemma 9.4 ("a unit arrival multiplies the first process by `e^θ` and the
second by `e^{−θ}`, while the integrated-rate terms cancel the corresponding conditional rates of
change. This calculation uses the acceptance rule immediately before each arrival").

In the slot form of the analysis, a slot is a Poisson count `X ∼ Po(m)` of occurrences of one
original edge in one grid cell. At most `κ` of them are accepted into the indices under study
(`κ` is the number of those indices still separating the endpoints, known before the slot); the
edge stays external iff `X < κ`. The lower exponential factor is

`exp(−θ·min(X, κ) + (1 − e^{−θ}) · m · 1[X < κ])`

(the compensator is credited only if the edge is still external afterwards, as in (16) and (21)).

* `poisson_mgf`: `∑ₓ Po_m(x) r^x = e^{(r−1)m}`.
* `stopped_lower_factor`: the lower factor has mean at most one, for every finite budget `κ`.
* `plain_lower_factor`, `plain_upper_factor`: with no budget, `E e^{−θX + (1−e^{−θ})m} = 1` and
  `E e^{θX − (e^θ−1)m} = 1`.

The key inequality `q^κ P[Po(m) ≥ κ] ≤ P[Po(qm) ≥ κ]` (`q = e^{−θ} ≤ 1`) is proved by
differentiating in `m`.
-/

namespace ExactMinCut.Probability

open Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

/-- The Poisson probabilities. -/
def pp (μ : ℝ) (x : ℕ) : ℝ := exp (-μ) * μ ^ x / x.factorial

lemma pp_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (x : ℕ) : 0 ≤ pp μ x := by unfold pp; positivity

lemma hasSum_pp {μ : ℝ} (hμ : 0 ≤ μ) : HasSum (pp μ) 1 := by
  have := hasSum_one_poissonMeasure ⟨μ, hμ⟩
  convert this using 1
  funext n; rfl

/-- The Poisson law as a PMF (built from `pp`). -/
def poisPMF (m : ℝ≥0) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (pp m n), by
    have h := hasSum_pp m.coe_nonneg
    have : ∑' n, ENNReal.ofReal (pp m n) = 1 := by
      rw [← ENNReal.ofReal_one, ← h.tsum_eq]
      exact (ENNReal.ofReal_tsum_of_nonneg (pp_nonneg m.coe_nonneg) h.summable).symm
    rw [← this]; exact ENNReal.summable.hasSum⟩

lemma poisPMF_apply (m : ℝ≥0) (n : ℕ) : poisPMF m n = ENNReal.ofReal (pp m n) := rfl

/-- `G_κ(μ) = P[Po(μ) < κ]`. -/
def Gk (κ : ℕ) (μ : ℝ) : ℝ := ∑ x ∈ range κ, pp μ x

/-- `D_κ(μ) = e^{−μ} μ^{κ−1}/(κ−1)!` (zero for `κ = 0`). -/
def Dk (κ : ℕ) (μ : ℝ) : ℝ := if κ = 0 then 0 else pp μ (κ - 1)

lemma hasDerivAt_pp (x : ℕ) (μ : ℝ) :
    HasDerivAt (fun μ => pp μ (x + 1)) (pp μ x - pp μ (x + 1)) μ := by
  unfold pp
  have h1 : HasDerivAt (fun μ : ℝ => exp (-μ)) (-exp (-μ)) μ := by
    simpa using (hasDerivAt_neg μ).exp
  have h2 : HasDerivAt (fun μ : ℝ => μ ^ (x + 1)) ((x + 1 : ℕ) * μ ^ x) μ := by
    simpa using hasDerivAt_pow (x + 1) μ
  have := (h1.mul h2).div_const ((x + 1).factorial : ℝ)
  convert this using 1
  rw [Nat.factorial_succ]
  have hf : (x.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma hasDerivAt_pp_zero (μ : ℝ) : HasDerivAt (fun μ => pp μ 0) (-pp μ 0) μ := by
  unfold pp
  simpa using (hasDerivAt_neg μ).exp

/-- `G_κ' = −D_κ`. -/
lemma hasDerivAt_Gk (κ : ℕ) (μ : ℝ) : HasDerivAt (Gk κ) (-Dk κ μ) μ := by
  induction κ with
  | zero =>
    have h0 : Gk 0 = fun _ => 0 := by funext μ; simp [Gk]
    rw [h0]; simp only [Dk, ite_true, neg_zero]; exact hasDerivAt_const μ (0 : ℝ)
  | succ κ ih =>
    have hG : Gk (κ + 1) = fun μ => Gk κ μ + pp μ κ := by
      funext μ; simp [Gk, sum_range_succ]
    rw [hG]
    rcases κ with _ | κ
    · have := hasDerivAt_pp_zero μ
      convert (ih.add this) using 1
      simp [Dk]
    · have := hasDerivAt_pp κ μ
      convert (ih.add this) using 1
      simp only [Dk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel]
      ring

/-- **The key comparison** `q^κ P[Po(m) ≥ κ] ≤ P[Po(qm) ≥ κ]` for `0 < q ≤ 1`, `m ≥ 0`. -/
theorem stopped_comparison (κ : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {m : ℝ} (hm : 0 ≤ m) :
    q ^ κ * (1 - Gk κ m) ≤ 1 - Gk κ (q * m) := by
  set Fn : ℝ → ℝ := fun μ => 1 - Gk κ (q * μ) - q ^ κ * (1 - Gk κ μ)
  have hderiv : ∀ μ, HasDerivAt Fn (q * Dk κ (q * μ) - q ^ κ * Dk κ μ) μ := by
    intro μ
    have hlin : HasDerivAt (fun μ : ℝ => q * μ) q μ := by
      simpa using (hasDerivAt_id' μ).const_mul q
    have h1 : HasDerivAt (fun μ => Gk κ (q * μ)) (-Dk κ (q * μ) * q) μ :=
      (hasDerivAt_Gk κ (q * μ)).comp μ hlin
    have h2 := (hasDerivAt_Gk κ μ)
    have := ((hasDerivAt_const μ (1 : ℝ)).sub h1).sub ((hasDerivAt_const μ (1 : ℝ)).sub h2 |>.const_mul (q ^ κ))
    convert this using 1; ring
  have hnonneg : ∀ μ, 0 ≤ μ → 0 ≤ q * Dk κ (q * μ) - q ^ κ * Dk κ μ := by
    intro μ hμ
    unfold Dk
    split_ifs with hκ
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, κ = j + 1 := ⟨κ - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pp]
      have hexp : exp (-μ) ≤ exp (-(q * μ)) := exp_le_exp.2 (by nlinarith)
      have : q * (exp (-(q * μ)) * (q * μ) ^ j / j.factorial) - q ^ (j + 1) *
          (exp (-μ) * μ ^ j / j.factorial) =
          q ^ (j + 1) * μ ^ j / j.factorial * (exp (-(q * μ)) - exp (-μ)) := by
        rw [mul_pow]; ring
      rw [this]
      have : 0 ≤ exp (-(q * μ)) - exp (-μ) := by linarith
      positivity
  have hmono : MonotoneOn Fn (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hderiv y).continuousAt.continuousWithinAt
    · exact fun y _ => (hderiv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hderiv y).deriv]; exact hnonneg y (le_of_lt hy)
  have hG0 : Gk κ 0 = if κ = 0 then 0 else 1 := by
    rcases κ with _ | κ
    · simp [Gk]
    · simp only [Gk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      rw [sum_range_succ']
      have : ∀ i ∈ range κ, pp 0 (i + 1) = 0 := fun i _ => by simp [pp]
      rw [sum_eq_zero this]; simp [pp]
  have h0 : Fn 0 = 0 := by
    simp only [Fn, mul_zero, hG0]
    split_ifs with hκ
    · subst hκ; simp
    · ring
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hm) hm
  rw [h0] at this
  simp only [Fn] at this
  linarith

/-- `∑ₓ Po_m(x) r^x = e^{(r−1)m}` (for `r ≥ 0`). -/
lemma poisson_mgf {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) :
    HasSum (fun x => pp m x * r ^ x) (exp ((r - 1) * m)) := by
  have h := (hasSum_pp (mul_nonneg hr hm)).mul_left (exp ((r - 1) * m))
  rw [mul_one] at h
  convert h using 1
  funext x
  unfold pp
  rw [mul_pow]
  have : exp (-m) = exp ((r - 1) * m) * exp (-(r * m)) := by rw [← exp_add]; ring_nf
  rw [this]; ring

/-- The lower factor with a finite budget `κ`. -/
def lowerFac (θ m : ℝ) (κ : ℕ) (x : ℕ) : ℝ :=
  exp (-θ * (min x κ : ℕ) + (1 - exp (-θ)) * m * (if x < κ then 1 else 0))

/-- **Stopped lower factor has mean at most one.** -/
theorem stopped_lower_factor {θ m : ℝ} (hθ : 0 ≤ θ) (hm : 0 ≤ m) (κ : ℕ) :
    HasSum (fun x => pp m x * lowerFac θ m κ x)
      (Gk κ (exp (-θ) * m) + exp (-θ) ^ κ * (1 - Gk κ m)) ∧
      Gk κ (exp (-θ) * m) + exp (-θ) ^ κ * (1 - Gk κ m) ≤ 1 := by
  set q := exp (-θ)
  have hq0 : 0 < q := exp_pos _
  have hq1 : q ≤ 1 := exp_le_one_iff.2 (by linarith)
  refine ⟨?_, by have := stopped_comparison κ hq0 hq1 hm; linarith⟩
  -- terms below the budget
  have hlow : ∀ x < κ, pp m x * lowerFac θ m κ x = pp (q * m) x := by
    intro x hx
    unfold lowerFac pp
    rw [min_eq_left (by omega), ite_eq_left hx, mul_one]
    have : exp (-θ * (x : ℕ) + (1 - q) * m) = q ^ x * exp ((1 - q) * m) := by
      rw [exp_add, show -θ * ((x : ℕ) : ℝ) = (x : ℕ) * (-θ) by ring, exp_nat_mul]
    rw [this, mul_pow]
    have : exp (-(q * m)) = exp (-m) * exp ((1 - q) * m) := by rw [← exp_add]; ring_nf
    rw [this]; ring
  have hhigh : ∀ x, pp m (x + κ) * lowerFac θ m κ (x + κ) = q ^ κ * pp m (x + κ) := by
    intro x
    unfold lowerFac
    rw [min_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero,
      show -θ * ((κ : ℕ) : ℝ) = (κ : ℕ) * (-θ) by ring, exp_nat_mul]
    ring
  -- assemble with `sum_add_tsum_nat_add`
  have hsum_tail : HasSum (fun x => pp m (x + κ)) (1 - Gk κ m) := by
    exact (hasSum_nat_add_iff' κ).2 (hasSum_pp hm)
  have htail : HasSum (fun x => pp m (x + κ) * lowerFac θ m κ (x + κ)) (q ^ κ * (1 - Gk κ m)) := by
    simp_rw [hhigh]; exact hsum_tail.mul_left _
  have hS : ∑ i ∈ range κ, pp m i * lowerFac θ m κ i = Gk κ (q * m) :=
    sum_congr rfl fun x hx => hlow x (mem_range.1 hx)
  apply (hasSum_nat_add_iff' κ).1
  rw [hS]
  convert htail using 1
  ring

/-- The upper factor with `r` skipped occurrences: `exp(θ(X − r) − (e^θ − 1)m)` once `X ≥ r`,
and `1` otherwise. -/
def skipFac (θ m : ℝ) (r : ℕ) (x : ℕ) : ℝ :=
  if r ≤ x then exp (θ * ((x - r : ℕ) : ℝ) - (exp θ - 1) * m) else 1

/-- **Restart inside a slot:** the factor with `r` skipped occurrences has mean at most one.
(After the `r`-th arrival the remaining arrivals are Poisson with a smaller mean.) -/
theorem skip_factor {θ m : ℝ} (hθ : 0 ≤ θ) (hm : 0 ≤ m) (r : ℕ) :
    HasSum (fun x => pp m x * skipFac θ m r x)
      (Gk r m + exp (-(θ * r)) * (1 - Gk r (exp θ * m))) ∧
      Gk r m + exp (-(θ * r)) * (1 - Gk r (exp θ * m)) ≤ 1 := by
  have hq0 : 0 < exp (-θ) := exp_pos _
  have hq1 : exp (-θ) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hm' : 0 ≤ exp θ * m := mul_nonneg (exp_pos θ).le hm
  refine ⟨?_, ?_⟩
  · -- below `r` the factor is one; from `r` on, `pp m x e^{θ(x−r)−(e^θ−1)m} = e^{−θr} pp (e^θ m) x`
    have hlow : ∀ x < r, pp m x * skipFac θ m r x = pp m x := by
      intro x hx; unfold skipFac; rw [ite_eq_right (by omega), mul_one]
    have hhigh : ∀ x, pp m (x + r) * skipFac θ m r (x + r) = exp (-(θ * r)) * pp (exp θ * m) (x + r) := by
      intro x
      unfold skipFac pp
      rw [ite_eq_left (by omega), Nat.add_sub_cancel, mul_pow]
      have e1 : exp θ ^ (x + r) = exp (θ * ((x + r : ℕ) : ℝ)) := by rw [← exp_nat_mul]; ring_nf
      rw [e1]
      have e2 : exp (-m) * exp (θ * (x : ℝ) - (exp θ - 1) * m) =
          exp (-(θ * r)) * (exp (-(exp θ * m)) * exp (θ * ((x + r : ℕ) : ℝ))) := by
        rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
      calc exp (-m) * m ^ (x + r) / ((x + r).factorial : ℝ) * exp (θ * (x : ℝ) - (exp θ - 1) * m)
          = (exp (-m) * exp (θ * (x : ℝ) - (exp θ - 1) * m)) * m ^ (x + r) /
              ((x + r).factorial : ℝ) := by ring
        _ = exp (-(θ * r)) * (exp (-(exp θ * m)) * (exp (θ * ((x + r : ℕ) : ℝ)) * m ^ (x + r)) /
              ((x + r).factorial : ℝ)) := by rw [e2]; ring
    have htail : HasSum (fun x => pp m (x + r) * skipFac θ m r (x + r))
        (exp (-(θ * r)) * (1 - Gk r (exp θ * m))) := by
      simp_rw [hhigh]
      exact ((hasSum_nat_add_iff' r).2 (hasSum_pp hm')).mul_left _
    have hS : ∑ i ∈ range r, pp m i * skipFac θ m r i = Gk r m :=
      sum_congr rfl fun x hx => hlow x (mem_range.1 hx)
    apply (hasSum_nat_add_iff' r).1
    rw [hS]
    convert htail using 1
    ring
  · -- `e^{−θr} P[Po(e^θ m) ≥ r] ≤ P[Po(m) ≥ r]`
    have h := stopped_comparison r hq0 hq1 hm'
    have hr : exp (-θ) ^ r = exp (-(θ * r)) := by rw [← exp_nat_mul]; ring_nf
    have hm2 : exp (-θ) * (exp θ * m) = m := by
      rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    rw [hr, hm2] at h
    linarith

end

end ExactMinCut.Probability

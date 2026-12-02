import Mathlib

/-!
# Lemma 9.2 in discrete form (summation by parts on a grid)

Paper reference: §9.1, Lemma 9.2: for a nonnegative nonincreasing history-determined `g` and
`w(t) = e^{αt}`, `∫ w(t(s)) g(s−) dμ_a(s) ≥ c_a ∫_0^T w(t)[1 − δ(1 + αt)] g(t) dt`, proved by
integration by parts using the bounds `(1 − δ)c_a t ≤ μ_a ≤ c_a t` of Lemma 9.1.

**Discrete form.** Batch times `t 0 ≤ t 1 ≤ … ≤ t M` with relative mesh `t(i+1) − t i ≤ δ t(i+1)`;
the edge's cumulative mean after batch `i` is `μ (i+1)` (`μ 0 = 0`), with
`(1 − δ) c t i ≤ μ (i+1) ≤ c t i`; `g i ≥ 0` is the weight after batch `i`, nonincreasing. Then,
for `α > 0` and `2δ(1 + α t M) ≤ ε ≤ 1` (`discrete_9_2`):

`(1 − ε) c ∑_{i<M} ((e^{α t(i+1)} − e^{α t i})/α) g i ≤ ∑_{i ≤ M} e^{α t i} (μ(i+1) − μ i) g i`.

The left side is `(1 − ε) c ∫_{t 0}^{t M} e^{αt} g(t) dt` for the right-continuous step function
`g`; the right side is the credit of the slots, each weighted by the value of `g` after its batch.
The proof: summation by parts gives the partial-sum bound
`∑_{i≤j} e^{αt_i}(μ_{i+1} − μ_i) ≥ c (1 − δ(1 + α t_j)) E(t_j)` with `E(t) = (e^{αt} − 1)/α`
(`partial_credit`), the mesh gives `E(t_j) ≥ (1 − δ(1 + α t_{j+1})) E(t_{j+1})`, and Abel summation
with the nonincreasing `g` concludes (`abel_nonneg`).
-/

namespace ExactMinCut.Section09

open Finset Real

/-- Abel summation: nonnegative partial sums and a nonincreasing nonnegative weight. -/
theorem abel_nonneg (d g : ℕ → ℝ) (M : ℕ) (hP : ∀ j ≤ M, 0 ≤ ∑ i ∈ range (j + 1), d i)
    (hg0 : ∀ i, 0 ≤ g i) (hg : ∀ i < M, g (i + 1) ≤ g i) :
    0 ≤ ∑ i ∈ range (M + 1), g i * d i := by
  -- `∑_{i≤M} g_i d_i = ∑_{j<M} (g_j − g_{j+1}) P_j + g_M P_M`
  have hform : ∀ N ≤ M, ∑ i ∈ range (N + 1), g i * d i =
      ∑ j ∈ range N, (g j - g (j + 1)) * ∑ i ∈ range (j + 1), d i +
        g N * ∑ i ∈ range (N + 1), d i := by
    intro N
    induction N with
    | zero => intro _; simp
    | succ N ih =>
      intro hN
      rw [sum_range_succ, ih (by omega), sum_range_succ (fun j => (g j - g (j + 1)) * _),
        sum_range_succ d (N + 1)]
      ring
  rw [hform M le_rfl]
  refine add_nonneg (sum_nonneg fun j hj => mul_nonneg ?_ (hP j ?_)) (mul_nonneg (hg0 M) (hP M le_rfl))
  · have := hg j (mem_range.1 hj); linarith
  · have := mem_range.1 hj; omega

/-- `e^b − e^a ≤ (b − a) e^b` (convexity). -/
lemma exp_sub_exp_le {a b : ℝ} : exp b - exp a ≤ (b - a) * exp b := by
  have := add_one_le_exp (a - b)
  have h : exp (a - b) * exp b = exp a := by rw [← exp_add]; ring_nf
  nlinarith [exp_pos b]

/-- `t e^{αt} ≤ (1 + αt) (e^{αt} − 1)/α`. -/
lemma t_exp_le {α t : ℝ} (hα : 0 < α) : t * exp (α * t) ≤ (1 + α * t) * ((exp (α * t) - 1) / α) := by
  rw [mul_div_assoc', le_div_iff₀ hα]
  have := add_one_le_exp (α * t)
  nlinarith [exp_pos (α * t)]

/-- The closed form `E(t) = (e^{αt} − 1)/α`. -/
noncomputable def Ecl (α t : ℝ) : ℝ := (exp (α * t) - 1) / α

/-- **Partial-sum bound.** -/
theorem partial_credit {t μ : ℕ → ℝ} {α c δ : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (_ht0 : 0 ≤ t 0) (hmono : ∀ i, t i ≤ t (i + 1)) (hμ0 : μ 0 = 0)
    (hlo : ∀ i, (1 - δ) * c * t i ≤ μ (i + 1)) (hhi : ∀ i, μ (i + 1) ≤ c * t i) (j : ℕ) :
    c * ((1 - δ * (1 + α * t j)) * Ecl α (t j)) ≤
      ∑ i ∈ range (j + 1), exp (α * t i) * (μ (i + 1) - μ i) := by
  -- summation by parts
  have hparts : ∀ j, ∑ i ∈ range (j + 1), exp (α * t i) * (μ (i + 1) - μ i) =
      exp (α * t j) * μ (j + 1) -
        ∑ i ∈ range j, μ (i + 1) * (exp (α * t (i + 1)) - exp (α * t i)) := by
    intro j
    induction j with
    | zero => simp [hμ0]
    | succ j ih =>
      rw [sum_range_succ, ih, sum_range_succ (fun i => μ (i + 1) * _)]
      ring
  -- the discrete integral of `t α e^{αt}`
  have hsum : ∀ j, ∑ i ∈ range j, t i * (exp (α * t (i + 1)) - exp (α * t i)) ≤
      t j * exp (α * t j) - t 0 * exp (α * t 0) - (exp (α * t j) - exp (α * t 0)) / α := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      have hstep : (exp (α * t (j + 1)) - exp (α * t j)) / α ≤
          (t (j + 1) - t j) * exp (α * t (j + 1)) := by
        rw [div_le_iff₀ hα]
        have := exp_sub_exp_le (a := α * t j) (b := α * t (j + 1))
        nlinarith
      have : (exp (α * t (j + 1)) - exp (α * t 0)) / α =
          (exp (α * t j) - exp (α * t 0)) / α + (exp (α * t (j + 1)) - exp (α * t j)) / α := by
        ring
      rw [this]
      nlinarith
  have hpos : ∀ i, 0 ≤ exp (α * t (i + 1)) - exp (α * t i) := fun i =>
    sub_nonneg.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmono i) hα.le))
  have hupper : ∑ i ∈ range j, μ (i + 1) * (exp (α * t (i + 1)) - exp (α * t i)) ≤
      c * ∑ i ∈ range j, t i * (exp (α * t (i + 1)) - exp (α * t i)) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (hhi i) (hpos i)
      linarith
  have h0 : (exp (α * t 0) - 1) / α ≤ t 0 * exp (α * t 0) := by
    rw [div_le_iff₀ hα]
    have := exp_sub_exp_le (a := 0) (b := α * t 0)
    simp only [exp_zero, sub_zero] at this
    nlinarith
  have htexp := t_exp_le (α := α) (t := t j) hα
  rw [hparts j]
  unfold Ecl
  have hlo' := hlo j
  have hexp := exp_pos (α * t j)
  have hcsum := mul_le_mul_of_nonneg_left (hsum j) hc
  have : (exp (α * t j) - 1) / α = (exp (α * t j) - exp (α * t 0)) / α +
      (exp (α * t 0) - 1) / α := by ring
  nlinarith [mul_le_mul_of_nonneg_left hlo' hexp.le, mul_le_mul_of_nonneg_left h0 hc,
    mul_le_mul_of_nonneg_left htexp (mul_nonneg hc hδ)]

/-- **Lemma 9.2, discrete form.** -/
theorem discrete_9_2 {M : ℕ} {t μ g : ℕ → ℝ} {α c δ ε : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (ht0 : 0 ≤ t 0) (hmono : ∀ i, t i ≤ t (i + 1))
    (hmesh : ∀ i, t (i + 1) - t i ≤ δ * t (i + 1)) (hμ0 : μ 0 = 0)
    (hlo : ∀ i, (1 - δ) * c * t i ≤ μ (i + 1)) (hhi : ∀ i, μ (i + 1) ≤ c * t i)
    (hg0 : ∀ i, 0 ≤ g i) (hg : ∀ i < M, g (i + 1) ≤ g i)
    (hε : 2 * δ * (1 + α * t M) ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) * c * ∑ i ∈ range M, (exp (α * t (i + 1)) - exp (α * t i)) / α * g i ≤
      ∑ i ∈ range (M + 1), exp (α * t i) * (μ (i + 1) - μ i) * g i := by
  set r : ℕ → ℝ := fun i => if i < M then (1 - ε) * c * ((exp (α * t (i + 1)) - exp (α * t i)) / α)
    else 0
  set ℓ : ℕ → ℝ := fun i => exp (α * t i) * (μ (i + 1) - μ i)
  have htmono : ∀ i j, i ≤ j → t i ≤ t j := fun i j h => by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact ih.trans (hmono j)
  have hEnn : ∀ j, 0 ≤ Ecl α (t j) := fun j => by
    unfold Ecl
    have : 0 ≤ α * t j := mul_nonneg hα.le (ht0.trans (htmono 0 j (Nat.zero_le _)))
    have := one_le_exp this
    exact div_nonneg (by linarith) hα.le
  have hsmall : ∀ j ≤ M, δ * (1 + α * t j) ≤ ε / 2 := by
    intro j hj
    have h1 : 1 + α * t j ≤ 1 + α * t M := by
      have := mul_le_mul_of_nonneg_left (htmono j M hj) hα.le; linarith
    have := mul_le_mul_of_nonneg_left h1 hδ
    linarith
  -- partial sums of `r`
  have hrsum : ∀ j ≤ M, ∑ i ∈ range (j + 1), r i ≤
      (1 - ε) * c * Ecl α (t (min (j + 1) M)) := by
    intro j hj
    have : ∀ N ≤ M, ∑ i ∈ range N, r i = (1 - ε) * c * (Ecl α (t N) - Ecl α (t 0)) := by
      intro N hN
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih (by omega)]
        simp only [r, ite_eq_left (show N < M by omega), Ecl]
        ring
    have hm : min (j + 1) M = if j < M then j + 1 else M := by
      split_ifs <;> omega
    rcases Nat.lt_or_ge j M with hjM | hjM
    · rw [this (j + 1) (by omega), hm, ite_eq_left hjM]
      have := hEnn 0
      have h1ε : 0 ≤ 1 - ε := by linarith
      nlinarith [mul_nonneg h1ε hc]
    · have hjeq : j = M := by omega
      subst hjeq
      rw [sum_range_succ, this j le_rfl, hm, ite_eq_right (lt_irrefl _)]
      simp only [r, lt_irrefl, ite_false, add_zero]
      have := hEnn 0
      have h1ε : 0 ≤ 1 - ε := by linarith
      nlinarith [mul_nonneg h1ε hc]
  -- partial sums of `ℓ − r` are nonnegative
  have hP : ∀ j ≤ M, 0 ≤ ∑ i ∈ range (j + 1), (ℓ i - r i) := by
    intro j hj
    rw [sum_sub_distrib]
    have hL := partial_credit hα hc hδ ht0 hmono hμ0 hlo hhi j
    have hR := hrsum j hj
    -- `E(t_j) ≥ (1 − δ(1 + α t_{j'})) E(t_{j'})` with `j' = min (j+1) M`
    set j' := min (j + 1) M
    have hj'M : j' ≤ M := min_le_right _ _
    have hEstep : (1 - δ * (1 + α * t j')) * Ecl α (t j') ≤ Ecl α (t j) := by
      rcases Nat.lt_or_ge j M with hjM | hjM
      · have hj' : j' = j + 1 := by simp only [j']; omega
        rw [hj']
        have hstep : Ecl α (t (j + 1)) - Ecl α (t j) ≤ δ * (t (j + 1) * exp (α * t (j + 1))) := by
          unfold Ecl
          rw [← sub_div, div_le_iff₀ hα]
          have := exp_sub_exp_le (a := α * t j) (b := α * t (j + 1))
          have hm := hmesh j
          have hexp := exp_pos (α * t (j + 1))
          nlinarith [mul_le_mul_of_nonneg_right hm hexp.le]
        have := t_exp_le (α := α) (t := t (j + 1)) hα
        unfold Ecl at this hstep ⊢
        nlinarith [mul_le_mul_of_nonneg_left this hδ]
      · have hj' : j' = M := by simp only [j']; omega
        have hjeq : j = M := by omega
        rw [hj', ← hjeq]
        have := hEnn j
        have : 0 ≤ δ * (1 + α * t j) := by
          have := hsmall j hj; nlinarith [mul_nonneg hα.le (ht0.trans (htmono 0 j (Nat.zero_le _)))]
        nlinarith
    have hx := hsmall j hj
    have hy := hsmall j' hj'M
    have hx0 : 0 ≤ δ * (1 + α * t j) := mul_nonneg hδ (by
      nlinarith [mul_nonneg hα.le (ht0.trans (htmono 0 j (Nat.zero_le _)))])
    have hy0 : 0 ≤ δ * (1 + α * t j') := mul_nonneg hδ (by
      nlinarith [mul_nonneg hα.le (ht0.trans (htmono 0 j' (Nat.zero_le _)))])
    have hEj := hEnn j
    have hEj' := hEnn j'
    -- combine: `c(1 − x)E_j ≥ c(1 − x)(1 − y)E_{j'} ≥ c(1 − ε)E_{j'}`
    have h1 : (1 - ε) * Ecl α (t j') ≤ (1 - δ * (1 + α * t j)) * Ecl α (t j) := by
      have h2 : (1 - ε) ≤ (1 - δ * (1 + α * t j)) * (1 - δ * (1 + α * t j')) := by nlinarith
      have h3 : 0 ≤ 1 - δ * (1 + α * t j) := by linarith
      calc (1 - ε) * Ecl α (t j') ≤ (1 - δ * (1 + α * t j)) * (1 - δ * (1 + α * t j')) *
            Ecl α (t j') := mul_le_mul_of_nonneg_right h2 hEj'
        _ = (1 - δ * (1 + α * t j)) * ((1 - δ * (1 + α * t j')) * Ecl α (t j')) := by ring
        _ ≤ (1 - δ * (1 + α * t j)) * Ecl α (t j) := mul_le_mul_of_nonneg_left hEstep h3
    have := mul_le_mul_of_nonneg_left h1 hc
    simp only [ℓ] at hL ⊢
    nlinarith
  have habel := abel_nonneg (fun i => ℓ i - r i) g M hP hg0 hg
  have hsplit : ∑ i ∈ range (M + 1), g i * (ℓ i - r i) =
      ∑ i ∈ range (M + 1), exp (α * t i) * (μ (i + 1) - μ i) * g i -
        (1 - ε) * c * ∑ i ∈ range M, (exp (α * t (i + 1)) - exp (α * t i)) / α * g i := by
    rw [sum_range_succ (fun i => g i * (ℓ i - r i)), mul_sum]
    simp only [ℓ, r, lt_irrefl, ite_false, sub_zero]
    rw [sum_range_succ (fun i => exp (α * t i) * (μ (i + 1) - μ i) * g i)]
    have : ∀ i ∈ range M, g i * (exp (α * t i) * (μ (i + 1) - μ i) -
        if i < M then (1 - ε) * c * ((exp (α * t (i + 1)) - exp (α * t i)) / α) else 0) =
        exp (α * t i) * (μ (i + 1) - μ i) * g i -
          (1 - ε) * c * ((exp (α * t (i + 1)) - exp (α * t i)) / α * g i) := by
      intro i hi; rw [ite_eq_left (mem_range.1 hi)]; ring
    rw [sum_congr rfl this, sum_sub_distrib]
    ring
  linarith

end ExactMinCut.Section09

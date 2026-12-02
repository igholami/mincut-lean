import Mathlib

/-!
# Multiplicative Chernoff lower tail for binomial distributions

Paper references: §6.2 and §6.3 ("a Chernoff lower-tail bound"; the relative deviation `1/200`
gives `P[Bin(t,p) < k] ≤ e^{-A/160000}`), and the one-cut Chernoff bound in §6.2.

We work with the explicit binomial mass `C(t,j) p^j (1-p)^{t-j}`.

* `exp_neg_le_quadratic`: `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`.
* `binom_lower_tail`: if `k ≤ (1 - ε) t p` with `0 ≤ ε ≤ 1` and `0 ≤ p ≤ 1`, then
  `P[Bin(t,p) ≤ k] ≤ exp(-ε² t p / 2)`.
-/

namespace ExactMinCut.Probability

open Real Finset

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  -- `g y = (1 - y + y²/2) e^y` is nondecreasing on `[0, ∞)` with `g 0 = 1`
  let g : ℝ → ℝ := fun y => (1 - y + y ^ 2 / 2) * exp y
  have hderiv : ∀ y, HasDerivAt g (y ^ 2 / 2 * exp y) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (-1 + y) y := by
      have h := ((hasDerivAt_id' y).const_sub 1).add ((hasDerivAt_pow 2 y).div_const 2)
      convert h using 1; norm_num
    have := h1.mul (hasDerivAt_exp y)
    convert this using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hderiv y).continuousAt.continuousWithinAt
    · exact fun y _ => (hderiv y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hderiv y).deriv]; positivity
  have h0 : g 0 = 1 := by simp [g]
  have hg : 1 ≤ g x := h0 ▸ hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  have hpos := exp_pos x
  have : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  simp only [g] at hg
  nlinarith [exp_pos (-x)]

/-- The binomial mass. -/
noncomputable def binomMass (t : ℕ) (p : ℝ) (j : ℕ) : ℝ := (t.choose j) * p ^ j * (1 - p) ^ (t - j)

lemma binomMass_nonneg {t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ binomMass t p j := by
  unfold binomMass; have : 0 ≤ 1 - p := by linarith
  positivity

/-- The exponential moment by the binomial theorem:
`∑_{j ≤ t} C(t,j) p^j (1-p)^{t-j} e^{-θ j} = (1 - p + p e^{-θ})^t`. -/
lemma binom_mgf_neg (t : ℕ) (p θ : ℝ) :
    ∑ j ∈ range (t + 1), binomMass t p j * exp (-θ * j) = (1 - p + p * exp (-θ)) ^ t := by
  rw [add_comm (1 - p), add_pow]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold binomMass
  rw [mul_pow, show exp (-θ * j) = exp (-θ) ^ j by rw [← exp_nat_mul]; ring_nf]
  ring

/-- **Chernoff lower tail.** If `k ≤ (1-ε) t p`, `0 ≤ ε ≤ 1`, `0 ≤ p ≤ 1`, then
`∑_{j ≤ k} C(t,j) p^j (1-p)^{t-j} ≤ exp (-ε² t p / 2)`. -/
theorem binom_lower_tail {t k : ℕ} {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε)
    (_hε1 : ε ≤ 1) (hk : (k : ℝ) ≤ (1 - ε) * (t * p)) :
    ∑ j ∈ range (k + 1), binomMass t p j ≤ exp (-(ε ^ 2 * (t * p) / 2)) := by
  -- Markov with `e^{ε (k - j)} ≥ 1` for `j ≤ k`
  have hterm : ∀ j ∈ range (k + 1),
      binomMass t p j ≤ binomMass t p j * exp (ε * k) * exp (-ε * j) := by
    intro j hj
    rw [mem_range] at hj
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 hj
    rw [mul_assoc, ← exp_add]
    have : 1 ≤ exp (ε * k + -ε * j) := one_le_exp (by nlinarith)
    have := binomMass_nonneg (t := t) hp0 hp1 j
    nlinarith
  have hsum1 : ∑ j ∈ range (k + 1), binomMass t p j ≤
      exp (ε * k) * ∑ j ∈ range (t + 1), binomMass t p j * exp (-ε * j) := by
    calc ∑ j ∈ range (k + 1), binomMass t p j
        ≤ ∑ j ∈ range (k + 1), exp (ε * k) * (binomMass t p j * exp (-ε * j)) :=
          Finset.sum_le_sum fun j hj => by have := hterm j hj; linarith
      _ ≤ ∑ j ∈ range (t + 1), exp (ε * k) * (binomMass t p j * exp (-ε * j)) := by
          by_cases hkt : k ≤ t
          · exact Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
              fun j _ _ => by have := binomMass_nonneg (t := t) hp0 hp1 j; positivity
          · -- terms with `j > t` vanish
            push Not at hkt
            rw [← Finset.sum_range_add_sum_Ico _ (show t + 1 ≤ k + 1 by omega)]
            have hzero : ∑ j ∈ Ico (t + 1) (k + 1), exp (ε * k) * (binomMass t p j *
                exp (-ε * j)) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [mem_Ico] at hj
              simp [binomMass, Nat.choose_eq_zero_of_lt (show t < j by omega)]
            rw [hzero, add_zero]
      _ = exp (ε * k) * ∑ j ∈ range (t + 1), binomMass t p j * exp (-ε * j) := by
          rw [Finset.mul_sum]
  rw [binom_mgf_neg] at hsum1
  -- `(1 - p(1 - e^{-ε}))^t ≤ exp(-t p (1 - e^{-ε}))`
  have hq : 0 ≤ 1 - p + p * exp (-ε) := by
    have := exp_pos (-ε); nlinarith
  have hmgf : (1 - p + p * exp (-ε)) ^ t ≤ exp (-(t * p * (1 - exp (-ε)))) := by
    have h1 : 1 - p + p * exp (-ε) ≤ exp (-(p * (1 - exp (-ε)))) := by
      have := add_one_le_exp (-(p * (1 - exp (-ε)))); linarith
    calc (1 - p + p * exp (-ε)) ^ t ≤ exp (-(p * (1 - exp (-ε)))) ^ t :=
          pow_le_pow_left₀ hq h1 t
      _ = exp (-(t * p * (1 - exp (-ε)))) := by rw [← exp_nat_mul]; ring_nf
  have hquad := exp_neg_le_quadratic hε0
  have htp : 0 ≤ (t : ℝ) * p := by positivity
  calc ∑ j ∈ range (k + 1), binomMass t p j
      ≤ exp (ε * k) * exp (-(t * p * (1 - exp (-ε)))) :=
        hsum1.trans (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le)
    _ = exp (ε * k - t * p * (1 - exp (-ε))) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-(ε ^ 2 * (t * p) / 2)) := by
        apply exp_le_exp.2
        have : ε * k ≤ ε * ((1 - ε) * (t * p)) := mul_le_mul_of_nonneg_left hk hε0
        nlinarith

end ExactMinCut.Probability

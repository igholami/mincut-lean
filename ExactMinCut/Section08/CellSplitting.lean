import Mathlib
import ExactMinCut.Probability.StoppedPoisson

/-!
# Lemma 8.3: Poisson colouring into cells

Paper reference: §8.2–8.3, Lemma 8.3: "Independently assigning Poisson occurrences to cells gives
independent Poisson cell counts, with each mean multiplied by its assignment probability. Indeed,
substituting the Poisson mass formula into the probabilities for independently assigning
occurrences factors the joint probability into the cellwise Poisson probabilities."

* `poisson_colouring`: if `N ∼ Po(m)` and, given `N = n`, the cell counts are multinomial
  `(n; q)` (independent labels with law `q`, `∑ q = 1`), then for every count vector `k`
  `P[N = ∑ k] · multinomial(k) ∏ q_c^{k_c} = ∏_c Po_{m q_c}(k_c)`:
  the cell counts are independent Poisson with means `m q_c`.
* `cellProb`: the §8.2 cell law, `P[r = j] = 2^{−j−1}`, `k` uniform on `{D+1, …, 2D}`, truncated
  at `r < R` with the rest lumped into one cell (`none`); `cellProb_sum` shows it sums to one and
  `cell_counts_poisson` gives independent Poisson counts with means `m 2^{−j−1}/D` (and
  `m 2^{−R}` for the lumped cell).
-/

namespace ExactMinCut.Section08

open Finset Real ExactMinCut.Probability

/-- **Poisson colouring.** -/
theorem poisson_colouring {C : Type*} [Fintype C] [DecidableEq C] (m : ℝ) (q : C → ℝ)
    (hq : ∑ c, q c = 1) (k : C → ℕ) :
    pp m (∑ c, k c) * ((Nat.multinomial univ k : ℝ) * ∏ c, q c ^ k c) =
      ∏ c, pp (m * q c) (k c) := by
  set n := ∑ c, k c
  have hspec : ((∏ c, (k c).factorial : ℕ) : ℝ) * (Nat.multinomial univ k : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.multinomial_spec univ k
  have hfac : (0 : ℝ) < ∏ c, ((k c).factorial : ℝ) :=
    prod_pos fun c _ => by exact_mod_cast Nat.factorial_pos _
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hexp : ∏ c, exp (-(m * q c)) = exp (-m) := by
    rw [← exp_sum]; congr 1; rw [sum_neg_distrib, ← mul_sum, hq, mul_one]
  have hpow : ∏ c, (m * q c) ^ k c = m ^ n * ∏ c, q c ^ k c := by
    simp_rw [mul_pow]; rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  unfold pp
  rw [prod_div_distrib, prod_mul_distrib, hexp, hpow]
  push_cast at hspec
  rw [eq_div_iff hfac.ne']
  have hM : (Nat.multinomial univ k : ℝ) = (n.factorial : ℝ) / ∏ c, ((k c).factorial : ℝ) := by
    rw [eq_div_iff hfac.ne', mul_comm]; exact hspec
  rw [hM]
  field_simp

/-! ### The cell law of §8.2 -/

/-- Cells: `some (j, k)` for `r = j < R` and `k = D + 1 + k'`; `none` lumps `r ≥ R`. -/
abbrev Cell (R D : ℕ) := Option (Fin R × Fin D)

/-- The cell probabilities: `2^{−j−1}/D` for `(j, k)`, `2^{−R}` for the lumped cell. -/
noncomputable def cellProb (R D : ℕ) : Cell R D → ℝ
  | none => (1 / 2 : ℝ) ^ R
  | some (j, _) => (1 / 2 : ℝ) ^ ((j : ℕ) + 1) / D

lemma geom_half (R : ℕ) : ∑ j ∈ range R, (1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ R = 1 := by
  induction R with
  | zero => simp
  | succ R ih => rw [sum_range_succ, pow_succ]; linarith

/-- The cell law sums to one. -/
theorem cellProb_sum (R D : ℕ) (hD : 0 < D) : ∑ c : Cell R D, cellProb R D c = 1 := by
  rw [Fintype.sum_option]
  simp only [cellProb]
  rw [Fintype.sum_prod_type]
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have : ∀ j : Fin R, ∑ _k : Fin D, (1 / 2 : ℝ) ^ ((j : ℕ) + 1) / D = (1 / 2 : ℝ) ^ ((j : ℕ) + 1) := by
    intro j; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [Fintype.sum_congr _ _ this, Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ (j + 1)) R]
  linarith [geom_half R]

/-- **Lemma 8.3 (cell distribution).** With `Po(m)` occurrences of an original edge, each assigned
independently a geometric dyadic level and a uniform subdivision, the cell counts are independent
Poisson with means `m 2^{−j−1}/D` (and `m 2^{−R}` for the lumped levels `r ≥ R`). -/
theorem cell_counts_poisson (R D : ℕ) (hD : 0 < D) (m : ℝ) (k : Cell R D → ℕ) :
    pp m (∑ c, k c) * ((Nat.multinomial univ k : ℝ) * ∏ c, cellProb R D c ^ k c) =
      ∏ c, pp (m * cellProb R D c) (k c) :=
  poisson_colouring m (cellProb R D) (cellProb_sum R D hD) k

end ExactMinCut.Section08

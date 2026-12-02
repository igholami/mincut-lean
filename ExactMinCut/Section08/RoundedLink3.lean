import Mathlib
import ExactMinCut.Section08.GenSampler
import ExactMinCut.Section08.CellSplitting

/-!
# Poisson colouring of the machine's occurrence lists (Lemma 8.3 for the generated lists)

Paper reference: §8.2–8.3, Lemma 8.3: "Independently assigning Poisson occurrences to cells gives
independent Poisson cell counts, with each mean multiplied by its assignment probability."

The machine (`GenSampler.edgeLaw`) generates for one edge an *ordered list* of cells: a count
`N ∼ Po(m)`, then `N` independent cells with law `cellPMF D`. `CellSplitting.poisson_colouring`
is the colouring identity for a *count vector*. This file connects the two.

* `cntV l c`: the number of entries of `l` equal to `c` (finite colour type `C`).
* **`iid_cnt`**: the count vector of `n` independent draws from `μ` has the multinomial law
  `[∑ k = n] · multinomial(k) · ∏ μ_c^{k_c}` (via the Pascal recursion `multinomial_pascal`).
* `iid_map`: mapping every entry of an i.i.d. list by `f` gives the i.i.d. list of `μ.map f`.
* **`edge_cnt_trunc`**: for the truncated cells `Cell R D` (`GenSampler.cellTrunc`), the count
  vector of the machine's list for one edge has law `∏_c Po(m · cellProb R D c)` — independent
  Poisson counts (`poisson_colouring`, `cellPMF_trunc`).
-/

namespace ExactMinCut.Section08.RoundedLaw

open Finset ExactMinCut.Section08 ExactMinCut.Section08.GenSampler ExactMinCut.Probability
open scoped ENNReal NNReal

noncomputable section

/-! ### Count vectors of lists -/

section Counts

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The count vector of a list. -/
def cntV (l : List C) : C → ℕ := fun c => l.count c

lemma cntV_nil : cntV ([] : List C) = 0 := by funext c; simp [cntV]

lemma cntV_cons (a : C) (l : List C) : cntV (a :: l) = cntV l + Pi.single a 1 := by
  funext c
  simp only [cntV, List.count_cons, Pi.add_apply, Pi.single_apply, beq_iff_eq]
  by_cases h : c = a
  · subst h; simp
  · simp [h, Ne.symm h]

lemma cntV_map_countP {β : Type} (f : β → C) (l : List β) (c : C) :
    cntV (l.map f) c = l.countP fun x => f x = c := by
  unfold cntV
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.count_cons, List.countP_cons, ih]
    simp [beq_iff_eq]

/-- `k` with one unit removed at `a`. -/
def dec1 (k : C → ℕ) (a : C) : C → ℕ := k - Pi.single a 1

lemma dec1_self (k : C → ℕ) (a : C) : dec1 k a a = k a - 1 := by simp [dec1]

lemma dec1_ne (k : C → ℕ) {a c : C} (h : c ≠ a) : dec1 k a c = k c := by
  simp [dec1, h]

lemma sum_single_sub (k : C → ℕ) (a : C) (ha : 1 ≤ k a) :
    ∑ c, (dec1 k a) c = ∑ c, k c - 1 := by
  unfold dec1
  have hle : ∀ c ∈ (univ : Finset C), (Pi.single a 1 : C → ℕ) c ≤ k c := fun c _ => by
    by_cases h : c = a
    · subst h; simpa using ha
    · simp [h]
  simp only [Pi.sub_apply]
  rw [Finset.sum_tsub_distrib _ hle]
  congr 1
  simp

lemma prod_fact_single (k : C → ℕ) (a : C) (ha : 1 ≤ k a) :
    ∏ c, (k c).factorial = k a * ∏ c, ((dec1 k a) c).factorial := by
  rw [Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a
    (fun c => ((dec1 k a) c).factorial)]
  have hrest : ∏ c ∈ {a}ᶜ, ((dec1 k a) c).factorial = ∏ c ∈ {a}ᶜ, (k c).factorial :=
    Finset.prod_congr rfl fun c hc => by
      have : c ≠ a := by simpa using hc
      rw [dec1_ne k this]
  rw [hrest, ← mul_assoc, dec1_self, Nat.mul_factorial_pred (by omega)]

/-- **Pascal's recursion for multinomial coefficients.** -/
lemma multinomial_pascal (k : C → ℕ) (n : ℕ) (hk : ∑ c, k c = n + 1) :
    ∑ a, (if 1 ≤ k a then Nat.multinomial univ (dec1 k a) else 0) =
      Nat.multinomial univ k := by
  have hP : 0 < ∏ c, (k c).factorial := prod_pos fun c _ => Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hP ?_
  rw [Nat.multinomial_spec, hk, Finset.mul_sum]
  have hterm : ∀ a, (∏ c, (k c).factorial) *
      (if 1 ≤ k a then Nat.multinomial univ (dec1 k a) else 0) = k a * n.factorial := by
    intro a
    split_ifs with ha
    · rw [prod_fact_single k a ha, mul_assoc, Nat.multinomial_spec, sum_single_sub k a ha, hk]
      rfl
    · have : k a = 0 := by omega
      simp [this]
  simp_rw [hterm]
  rw [← Finset.sum_mul, hk, Nat.factorial_succ]

/-- Mapping by adding a unit vector. -/
lemma map_add_single (q : PMF (C → ℕ)) (a : C) (k : C → ℕ) :
    (q.map (· + Pi.single a 1)) k = if 1 ≤ k a then q (dec1 k a) else 0 := by
  rw [PMF.map_apply]
  split_ifs with ha
  · rw [tsum_eq_single (dec1 k a)]
    · rw [ite_eq_left]
      funext c
      by_cases h : c = a
      · subst h; rw [Pi.add_apply, dec1_self, Pi.single_eq_same]; omega
      · rw [Pi.add_apply, dec1_ne k h, Pi.single_eq_of_ne h, add_zero]
    · intro v hv
      rw [ite_eq_right]
      intro h
      apply hv
      funext c
      rw [h]
      by_cases hc : c = a
      · subst hc; rw [dec1_self, Pi.add_apply, Pi.single_eq_same]; omega
      · rw [dec1_ne _ hc, Pi.add_apply, Pi.single_eq_of_ne hc, add_zero]
  · refine ENNReal.tsum_eq_zero.2 fun v => ?_
    rw [ite_eq_right]
    intro h
    apply ha
    rw [h, Pi.add_apply, Pi.single_eq_same]; omega

/-- **The count vector of `n` i.i.d. draws is multinomial.** -/
theorem iid_cnt (μ : PMF C) : ∀ (n : ℕ) (k : C → ℕ),
    ((iidPMF μ n).map cntV) k =
      if ∑ c, k c = n then (Nat.multinomial univ k : ℝ≥0∞) * ∏ c, μ c ^ k c else 0
  | 0, k => by
    simp only [iidPMF, PMF.pure_map, PMF.pure_apply, cntV_nil]
    by_cases hk : k = 0
    · subst hk; simp [Nat.multinomial]
    · rw [ite_eq_right hk, ite_eq_right]
      intro h
      apply hk
      funext c
      exact (Finset.sum_eq_zero_iff.1 h) c (mem_univ c)
  | n + 1, k => by
    have hstep : (iidPMF μ (n + 1)).map cntV =
        μ.bind fun a => ((iidPMF μ n).map cntV).map (· + Pi.single a 1) := by
      rw [iidPMF, PMF.map_bind]
      congr 1
      funext a
      rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext l
      exact cntV_cons a l
    rw [hstep, PMF.bind_apply, tsum_fintype]
    simp_rw [map_add_single, iid_cnt μ n]
    by_cases hk : ∑ c, k c = n + 1
    · rw [ite_eq_left hk]
      have hterm : ∀ a, μ a * (if 1 ≤ k a then (if ∑ c, (dec1 k a) c = n then
          (Nat.multinomial univ (dec1 k a) : ℝ≥0∞) *
            ∏ c, μ c ^ (dec1 k a) c else 0) else 0) =
          ((if 1 ≤ k a then Nat.multinomial univ (dec1 k a) else 0 : ℕ) : ℝ≥0∞) *
            ∏ c, μ c ^ k c := by
        intro a
        by_cases ha : 1 ≤ k a
        · rw [ite_eq_left ha, ite_eq_left (by rw [sum_single_sub k a ha, hk]; rfl),
            ite_eq_left ha]
          rw [Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a (fun c => μ c ^ k c)]
          have hrest : ∏ c ∈ {a}ᶜ, μ c ^ (dec1 k a) c = ∏ c ∈ {a}ᶜ, μ c ^ k c :=
            Finset.prod_congr rfl fun c hc => by
              have : c ≠ a := by simpa using hc
              rw [dec1_ne k this]
          rw [hrest]
          have hpow : μ a ^ k a = μ a * μ a ^ (dec1 k a) a := by
            rw [dec1_self, ← pow_succ']; congr 1; omega
          rw [hpow]; ring
        · rw [ite_eq_right ha, ite_eq_right ha]; simp
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Nat.cast_sum, multinomial_pascal k n hk]
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : 1 ≤ k a
      · have hs := sum_single_sub k a ha
        have hpos : 1 ≤ ∑ c, k c := le_trans ha (Finset.single_le_sum (f := k)
          (fun _ _ => Nat.zero_le _) (mem_univ a))
        rw [ite_eq_left ha, ite_eq_right (by rw [hs]; omega), mul_zero]
      · rw [ite_eq_right ha, mul_zero]

end Counts

/-! ### Mapping i.i.d. lists -/

lemma iid_map {α β : Type} (μ : PMF α) (f : α → β) :
    ∀ n, (iidPMF μ n).map (List.map f) = iidPMF (μ.map f) n
  | 0 => by simp [iidPMF, PMF.pure_map]
  | n + 1 => by
    rw [iidPMF, iidPMF, PMF.map_bind, PMF.bind_map]
    congr 1
    funext a
    rw [Function.comp_apply, PMF.map_comp, ← iid_map μ f n, PMF.map_comp]
    rfl

/-! ### One edge: truncated cell counts are independent Poisson -/

section Edge

variable (R D : ℕ) [NeZero D]

/-- The truncated cell law. -/
def cellT : PMF (Cell R D) := (cellPMF D).map (cellTrunc R D)

lemma cellT_apply (c : Cell R D) : cellT R D c = ENNReal.ofReal (cellProb R D c) := by
  rw [← cellPMF_trunc R D c, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rfl

lemma cellProb_nonneg (c : Cell R D) : 0 ≤ cellProb R D c := by
  cases c with
  | none => simp [cellProb]
  | some p => simp only [cellProb]; positivity

/-- **One edge, truncated cells: independent Poisson counts.** The count vector of the machine's
list of truncated cells has law `∏_c Po(m · cellProb R D c)`. -/
theorem edge_cnt_trunc (mm : ℝ≥0) (k : Cell R D → ℕ) :
    ((edgeLaw mm D).map fun l => cntV (l.map (cellTrunc R D))) k =
      ∏ c, ENNReal.ofReal (pp ((mm : ℝ) * cellProb R D c) (k c)) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hmap : (edgeLaw mm D).map (fun l => cntV (l.map (cellTrunc R D))) =
      (poisPMF mm).bind fun N => (iidPMF (cellT R D) N).map cntV := by
    rw [edgeLaw, PMF.map_bind]
    congr 1
    funext N
    rw [cellT, ← iid_map, PMF.map_comp]
    rfl
  rw [hmap, PMF.bind_apply]
  simp_rw [iid_cnt]
  rw [tsum_eq_single (∑ c, k c)]
  · rw [ite_eq_left rfl]
    simp_rw [cellT_apply]
    have hq := cellProb_sum R D hD
    have hcol := poisson_colouring (mm : ℝ) (cellProb R D) hq k
    rw [← ENNReal.ofReal_prod_of_nonneg (fun c _ => pp_nonneg (mul_nonneg mm.coe_nonneg
      (cellProb_nonneg R D c)) _), ← hcol]
    rw [ENNReal.ofReal_mul (pp_nonneg mm.coe_nonneg _),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_prod_of_nonneg (fun c _ => pow_nonneg (cellProb_nonneg R D c) _)]
    simp_rw [ENNReal.ofReal_pow (cellProb_nonneg R D _)]
    rfl
  · intro N hN
    rw [ite_eq_right (Ne.symm hN), mul_zero]

end Edge

end

end ExactMinCut.Section08.RoundedLaw

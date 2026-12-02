import Mathlib
import ExactMinCut.Section08.GenSampler

/-!
# First and second moments of the number of generated occurrences

Paper reference: §8.2. Under the §8.2 law `genLaw m D 0 M` the per-edge counts are independent
`Po(m_j)`, so the total number `N_occ = |evts 0 L|` of occurrences has

* `genLaw_mean`: `E[N_occ] = ∑_j m_j`;
* `genLaw_sq`: `E[N_occ²] = μ + μ²` with `μ = ∑_j m_j` (via `pois_sq`: `E[X²] = m + m²` for
  `X ∼ Po(m)`).

Tools: `tsum_bind_mul`, `tsum_map_mul` (expectations under `bind` and `map` of PMFs).
-/

namespace ExactMinCut.Section08.GenSampler

open ExactMinCut.Probability
open scoped ENNReal NNReal

noncomputable section

lemma tsum_bind_mul {α β : Type} (μ : PMF α) (g : α → PMF β) (f : β → ℝ≥0∞) :
    ∑' b, (μ.bind g) b * f b = ∑' a, μ a * ∑' b, g a b * f b := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1; funext a
  rw [← ENNReal.tsum_mul_left]
  congr 1; funext b; ring

lemma tsum_map_mul {α β : Type} (ν : PMF α) (h : α → β) (f : β → ℝ≥0∞) :
    ∑' b, (ν.map h) b * f b = ∑' a, ν a * f (h a) := by
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1; funext a
  rw [tsum_eq_single (h a)]
  · simp
  · intro b hb; simp [hb]

/-- The second moment of a Poisson count. -/
lemma pois_sq (m : ℝ≥0) : ∑' j, poisPMF m j * ((j : ℝ≥0∞) ^ 2) = m + m ^ 2 := by
  have hs1 : HasSum (fun j : ℕ => (j : ℝ) * pp m j) m := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    have := (hasSum_pp m.coe_nonneg).mul_left (m : ℝ)
    rw [mul_one] at this
    refine this.congr_fun fun x => ?_
    have := pp_succ m x
    push_cast at this ⊢
    linarith
  have hs2 : HasSum (fun j : ℕ => (j : ℝ) ^ 2 * pp m j) (m + m ^ 2) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    have h := (hs1.add (hasSum_pp m.coe_nonneg)).mul_left (m : ℝ)
    convert h using 1
    · funext x
      have := pp_succ m x
      push_cast at this ⊢
      linear_combination (-((x : ℝ) + 1)) * this
    · simp; ring
  have e : ∀ j, poisPMF m j * ((j : ℝ≥0∞) ^ 2) = ENNReal.ofReal ((j : ℝ) ^ 2 * pp m j) :=
    fun j => by
      rw [poisPMF_apply, ENNReal.ofReal_mul (by positivity), mul_comm, ENNReal.ofReal_pow
        (Nat.cast_nonneg j), ENNReal.ofReal_natCast]
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity)
    (pp_nonneg m.coe_nonneg j)) hs2.summable, hs2.tsum_eq,
    ENNReal.ofReal_add m.coe_nonneg (by positivity), ENNReal.ofReal_pow m.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

lemma tsum_pmf_add {α : Type} (ν : PMF α) (f g : α → ℝ≥0∞) :
    ∑' x, ν x * (f x + g x) = ∑' x, ν x * f x + ∑' x, ν x * g x := by
  simp_rw [mul_add]; exact ENNReal.tsum_add

lemma tsum_pmf_const {α : Type} (ν : PMF α) (c : ℝ≥0∞) : ∑' x, ν x * c = c := by
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

lemma tsum_pmf_smul {α : Type} (ν : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    ∑' x, ν x * (c * f x) = c * ∑' x, ν x * f x := by
  simp_rw [mul_left_comm _ c]; exact ENNReal.tsum_mul_left

lemma edgeLaw_mean (m : ℝ≥0) (D : ℕ) [NeZero D] :
    ∑' l, edgeLaw m D l * (l.length : ℝ≥0∞) = m := by
  rw [← tsum_map_mul (edgeLaw m D) List.length (fun n => (n : ℝ≥0∞)), edgeLaw_count, pois_mean]

lemma edgeLaw_sq (m : ℝ≥0) (D : ℕ) [NeZero D] :
    ∑' l, edgeLaw m D l * ((l.length : ℝ≥0∞) ^ 2) = m + m ^ 2 := by
  rw [← tsum_map_mul (edgeLaw m D) List.length (fun n => (n : ℝ≥0∞) ^ 2), edgeLaw_count, pois_sq]

/-- One step of the recursion: an expectation under `genLaw … (k + 1)` splits into the first
edge's cells and the rest. -/
lemma genLaw_succ_tsum (m : ℕ → ℝ≥0) (D : ℕ) [NeZero D] (i k : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' L, genLaw m D i (k + 1) L * f (evts i L).length =
      ∑' l, edgeLaw (m i) D l * ∑' L, genLaw m D (i + 1) k L *
        f (l.length + (evts (i + 1) L).length) := by
  rw [genLaw, tsum_bind_mul]
  congr 1; funext l; congr 1
  rw [tsum_map_mul]
  congr 1; funext L
  simp [evts]

/-- **Moments of the number of occurrences.** -/
theorem genLaw_moments (m : ℕ → ℝ≥0) (D : ℕ) [NeZero D] : ∀ k i,
    ∑' L, genLaw m D i k L * ((evts i L).length : ℝ≥0∞) =
        ∑ j ∈ Finset.range k, (m (i + j) : ℝ≥0∞) ∧
    ∑' L, genLaw m D i k L * (((evts i L).length : ℝ≥0∞) ^ 2) =
        ∑ j ∈ Finset.range k, (m (i + j) : ℝ≥0∞) + (∑ j ∈ Finset.range k, (m (i + j) : ℝ≥0∞)) ^ 2
  | 0, i => by
    refine ⟨?_, ?_⟩ <;>
    · rw [tsum_eq_single []]
      · simp [genLaw, evts]
      · intro L hL; simp [genLaw, hL]
  | k + 1, i => by
    obtain ⟨h1, h2⟩ := genLaw_moments m D k (i + 1)
    set S := ∑ j ∈ Finset.range k, (m (i + 1 + j) : ℝ≥0∞)
    have hS : ∑ j ∈ Finset.range (k + 1), (m (i + j) : ℝ≥0∞) = m i + S := by
      rw [Finset.sum_range_succ', add_comm]; simp only [add_zero, S]
      congr 1; exact Finset.sum_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by ring]
    rw [hS]
    refine ⟨?_, ?_⟩
    · rw [genLaw_succ_tsum m D i k (fun x => (x : ℝ≥0∞))]
      have : ∀ l : List (ℕ × ℕ), ∑' L, genLaw m D (i + 1) k L *
          (((l.length + (evts (i + 1) L).length : ℕ) : ℝ≥0∞)) = l.length + S := fun l => by
        simp_rw [Nat.cast_add]
        rw [tsum_pmf_add, tsum_pmf_const, h1]
      simp_rw [this]
      rw [tsum_pmf_add, tsum_pmf_const, edgeLaw_mean]
    · rw [genLaw_succ_tsum m D i k (fun x => (x : ℝ≥0∞) ^ 2)]
      have : ∀ l : List (ℕ × ℕ), ∑' L, genLaw m D (i + 1) k L *
          ((((l.length + (evts (i + 1) L).length : ℕ) : ℝ≥0∞)) ^ 2) =
            (l.length : ℝ≥0∞) ^ 2 + 2 * S * l.length + (S + S ^ 2) := fun l => by
        have e : ∀ L : List (List (ℕ × ℕ)),
            (((l.length + (evts (i + 1) L).length : ℕ) : ℝ≥0∞)) ^ 2 =
              ((l.length : ℝ≥0∞) ^ 2 + 2 * l.length * ((evts (i + 1) L).length : ℝ≥0∞)) +
                ((evts (i + 1) L).length : ℝ≥0∞) ^ 2 := fun L => by push_cast; ring
        simp_rw [e]
        rw [tsum_pmf_add, tsum_pmf_add, tsum_pmf_const, tsum_pmf_smul, h1, h2]
        ring
      simp_rw [this]
      rw [tsum_pmf_add, tsum_pmf_add, tsum_pmf_const, edgeLaw_sq]
      simp_rw [mul_comm (2 * S)]
      rw [show (∑' l, edgeLaw (m i) D l * ((l.length : ℝ≥0∞) * (2 * S))) =
          (∑' l, edgeLaw (m i) D l * (l.length : ℝ≥0∞)) * (2 * S) by
        rw [← ENNReal.tsum_mul_right]; congr 1; funext l; ring, edgeLaw_mean]
      ring

end

end ExactMinCut.Section08.GenSampler

import Mathlib
import ExactMinCut.Graph.Components

/-!
# The weighted deficit potential of Lemma 9.3 (the deterministic part)

Paper reference: §9.2, proof of Lemma 9.3: "Let `g_a(s)` be `a_{j_a(s)}`, or zero at the infinite
index. … Let `W_i` be the capacity between distinct components at index `i`. Summing their cut
lower bounds gives `W_i ≥ (λ/2)(c_i − 1)`. Hence
`∑_a c_a g_a = a_K W_K + ∑_{j<K} (a_j − a_{j+1}) W_j ≥ (λ(1 − ρ)/2) Ψ`. The equality groups edges
by first separated index and telescopes."

Indices are `0, …, K` here (the paper's `1, …, K`). For each original edge `a` the predicate
`s a j` says that index `j` separates its endpoints; nestedness makes it monotone in `j`.

* `telescope_one`: for one edge, `∑_{j<K} (a_j − a_{j+1}) [s_j] + a_K [s_K]` is the weight of its
  first separated index (zero if none).
* `telescope`: the identity summed with capacities.
* `potential_lower`: with geometric weights `a_j = ρ^j` and the bounds `W_j ≥ (λ/2)(c_j − 1)`,
  `c_j ≥ 1`, the sum is at least `(λ(1−ρ)/2) Ψ`.
* `crossCap_nested`: the instantiation for nested partitions given by edge sets, using
  `crossCap_ge` from `Graph/Components.lean`.
-/

namespace ExactMinCut.Section09

open Finset Classical

/-- Index `j` is the first separating index. -/
def FirstSep (s : ℕ → Prop) (j : ℕ) : Prop := s j ∧ ∀ i < j, ¬s i

/-- The weight of the first separated index among `0, …, K` (zero if none). -/
noncomputable def firstWeight (a : ℕ → ℝ) (s : ℕ → Prop) (K : ℕ) : ℝ :=
  ∑ j ∈ range (K + 1), if FirstSep s j then a j else 0

/-- **Telescoping for one edge.** -/
theorem telescope_one (a : ℕ → ℝ) (s : ℕ → Prop) (hs : ∀ j, s j → s (j + 1)) (K : ℕ) :
    ∑ j ∈ range K, (a j - a (j + 1)) * (if s j then 1 else 0) + a K * (if s K then 1 else 0) =
      firstWeight a s K := by
  induction K with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, firstWeight, zero_add, range_one, sum_singleton]
    unfold FirstSep
    by_cases h : s 0 <;> simp [h]
  | succ K ih =>
    rw [sum_range_succ, firstWeight, sum_range_succ, ← firstWeight, ← ih]
    by_cases hK : s K
    · have hK1 := hs K hK
      have hnf : ¬FirstSep s (K + 1) := fun h => h.2 K (Nat.lt_succ_self K) hK
      simp only [hK, hK1, ite_true, hnf, ite_false]
      ring
    · -- no earlier index separates
      have hnone : ∀ i ≤ K, ¬s i := by
        intro i hi hsi
        exact hK (Nat.le_induction hsi (fun n _ h => hs n h) K hi)
      by_cases hK1 : s (K + 1)
      · have hf : FirstSep s (K + 1) := ⟨hK1, fun i hi => hnone i (by omega)⟩
        simp only [hK, hK1, hf, ite_true, ite_false]
        ring
      · have hnf : ¬FirstSep s (K + 1) := fun h => hK1 h.1
        simp only [hK, hK1, hnf, ite_false]
        ring

/-- **The telescoping identity** (grouping edges by first separated index). -/
theorem telescope {α : Type*} [Fintype α] (c : α → ℝ) (a : ℕ → ℝ) (s : α → ℕ → Prop)
    (hs : ∀ x j, s x j → s x (j + 1)) (K : ℕ) :
    ∑ x, c x * firstWeight a (s x) K =
      ∑ j ∈ range K, (a j - a (j + 1)) * (∑ x, c x * if s x j then 1 else 0) +
        a K * ∑ x, c x * (if s x K then 1 else 0) := by
  simp_rw [← telescope_one a (s _) (hs _) K, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    ring

/-- **The potential lower bound.** With `a_j = ρ^j`, `0 ≤ ρ ≤ 1`, `W_j ≥ (λ/2)(c_j − 1)` and
`c_j ≥ 1`, the telescoped sum is at least `(λ(1−ρ)/2) ∑_{j ≤ K} ρ^j (c_j − 1)`. -/
theorem potential_lower (ρ lam : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hlam : 0 ≤ lam) (K : ℕ)
    (W cnt : ℕ → ℝ) (hW : ∀ j, lam / 2 * (cnt j - 1) ≤ W j) (hc : ∀ j, 1 ≤ cnt j) :
    lam * (1 - ρ) / 2 * ∑ j ∈ range (K + 1), ρ ^ j * (cnt j - 1) ≤
      ∑ j ∈ range K, (ρ ^ j - ρ ^ (j + 1)) * W j + ρ ^ K * W K := by
  rw [sum_range_succ, mul_add, Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun j _ => ?_
    have hpow : ρ ^ j - ρ ^ (j + 1) = (1 - ρ) * ρ ^ j := by ring
    rw [hpow]
    have h1 : 0 ≤ (1 - ρ) * ρ ^ j := mul_nonneg (by linarith) (pow_nonneg hρ0 j)
    have := mul_le_mul_of_nonneg_left (hW j) h1
    nlinarith
  · have h1 : 0 ≤ ρ ^ K := pow_nonneg hρ0 K
    have h2 : 0 ≤ cnt K - 1 := by linarith [hc K]
    have h3 : lam / 2 * (cnt K - 1) ≤ W K := hW K
    have h4 : 0 ≤ lam / 2 * (cnt K - 1) := by positivity
    have : lam * (1 - ρ) / 2 * (ρ ^ K * (cnt K - 1)) ≤ ρ ^ K * (lam / 2 * (cnt K - 1)) := by
      have : lam * (1 - ρ) / 2 * (ρ ^ K * (cnt K - 1)) =
          (1 - ρ) * (ρ ^ K * (lam / 2 * (cnt K - 1))) := by ring
      rw [this]
      have h5 : 0 ≤ ρ ^ K * (lam / 2 * (cnt K - 1)) := mul_nonneg h1 h4
      nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left h3 h1)

/-! ### Instantiation for nested partitions given by edge sets -/

open ExactMinCut.Graph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- For partitions given by edge sets `P j`, the crossing capacity at `j` is the capacity-weighted
count of separated edges, and it is at least `(λ/2)(c_j − 1)`. -/
theorem crossCap_nested (G : Multigraph V E) (P : ℕ → Finset E) (j : ℕ) :
    crossCap G (P j) =
        ∑ x, G.cap x * (if ¬G.Joined (P j) (G.ends x).1 (G.ends x).2 then 1 else 0) ∧
      G.minCut / 2 * ((compCount G (P j) : ℝ) - 1) ≤ crossCap G (P j) := by
  refine ⟨?_, ?_⟩
  · simp only [crossCap, Multigraph.capOf, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter]
  · have := crossCap_ge G (P j)
    linarith

end ExactMinCut.Section09

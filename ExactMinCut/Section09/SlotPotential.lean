import Mathlib
import ExactMinCut.Section09.DeficitPotential
import ExactMinCut.Section08.ForestProcess
import ExactMinCut.Section08.ForestCount

/-!
# The deficit potential along the nested-partition process (Lemma 9.3, deterministic steps)

Paper reference: §9.2, proof of Lemma 9.3: "An ordinary occurrence accepted at index `j`
decreases the potential by `a_j`; initial-tree insertions can only decrease it. Let `g_a(s)` be
`a_{j_a(s)}`, or zero at the infinite index. It is nonincreasing."

For the process of `Section08/ForestProcess.lean` with `K ≥ 1` indices (`0, …, K−1`), weights
`ρ^i`:

* `Psi st = ∑_{i<K} ρ^i (c_i − 1)`; `gw st a = ρ^{j}` for the first index `j` separating the
  endpoints of `a`, or `0`.
* `Psi_occ`: an ordinary occurrence of `a` lowers `Psi` by exactly `gw st a`.
* `Psi_tree_le`: an initial-tree insertion does not raise `Psi`.
* `gw_step_le`: `gw` is nonincreasing along the process (for nested states).
* `drift_lower`: `∑_a c_a gw_a ≥ (λ(1−ρ)/2) Psi` for nested states.
* `Psi_copies`: after `x` copies of `a`, `Psi` has dropped by `∑_{s<x} gw(after s copies) a`.
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E) (K : ℕ) (ρ : ℝ)

/-- Edges defining the partition at index `i`. -/
def partEdges (st : PState E) (i : ℕ) : Finset E := st.tree ∪ st.acc i

/-- Component count at index `i`. -/
def cnt (st : PState E) (i : ℕ) : ℕ := compCount G (partEdges st i)

/-- The potential `Ψ = ∑_{i<K} ρ^i (c_i − 1)`. -/
def Psi (st : PState E) : ℝ := ∑ i ∈ range K, ρ ^ i * ((cnt G st i : ℝ) - 1)

/-- Index `i < K` separates the endpoints of `a`. -/
abbrev SepAt (st : PState E) (a : E) (i : ℕ) : Prop := ¬joinedAt G st i (G.ends a).1 (G.ends a).2

/-- The weight `g_a` of the first separating index. -/
def gw (st : PState E) (a : E) : ℝ :=
  if h : ∃ i, i < K ∧ SepAt G st a i then ρ ^ Nat.find h else 0

variable {G K ρ}

lemma partEdges_occ_eq {st : PState E} {a : E} (h : ∃ i, i < K ∧ SepAt G st a i) (i : ℕ) :
    partEdges (step G K st (.occ a)) i =
      if i = Nat.find h then insert a (partEdges st i) else partEdges st i := by
  have hstep : step G K st (.occ a) =
      { st with acc := Function.update st.acc (Nat.find h) (insert a (st.acc (Nat.find h))) } := by
    simp only [step]
    split_ifs with h2
    · rfl
    · exact absurd h h2
  rw [hstep]
  unfold partEdges
  split_ifs with hi
  · subst hi; simp [Function.update_self, union_insert]
  · simp [Function.update_of_ne hi]

/-- **An ordinary occurrence lowers the potential by exactly `g_a`.** -/
theorem Psi_occ (st : PState E) (a : E) :
    Psi G K ρ (step G K st (.occ a)) = Psi G K ρ st - gw G K ρ st a := by
  unfold gw
  split_ifs with h
  · set j := Nat.find h
    have hj : j < K ∧ SepAt G st a j := Nat.find_spec h
    have hcnt : ∀ i, (cnt G (step G K st (.occ a)) i : ℝ) =
        (cnt G st i : ℝ) - if i = j then 1 else 0 := by
      intro i
      unfold cnt
      rw [partEdges_occ_eq h i]
      split_ifs with hi
      · have hsep : ¬G.Joined (partEdges st i) (G.ends a).1 (G.ends a).2 := by
          rw [hi]; exact hj.2
        have := compCount_insert_of_not_joined hsep
        have : (compCount G (insert a (partEdges st i)) : ℝ) + 1 = compCount G (partEdges st i) := by
          exact_mod_cast this
        linarith
      · simp
    unfold Psi
    simp_rw [hcnt]
    have : ∑ i ∈ range K, ρ ^ i * ((cnt G st i : ℝ) - (if i = j then 1 else 0) - 1) =
        ∑ i ∈ range K, ρ ^ i * ((cnt G st i : ℝ) - 1) -
          ∑ i ∈ range K, ρ ^ i * (if i = j then 1 else 0) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this]
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' (range K) j, ite_eq_left (mem_range.2 hj.1)]
  · have hstep : step G K st (.occ a) = st := by
      simp only [step]
      split_ifs with h2
      · exact absurd h2 h
      · rfl
    rw [hstep, sub_zero]

lemma compCount_insert_le (F : Finset E) (e : E) : compCount G (insert e F) ≤ compCount G F := by
  by_cases hj : G.Joined F (G.ends e).1 (G.ends e).2
  · rw [compCount_insert_of_joined hj]
  · have := compCount_insert_of_not_joined hj; omega

/-- **Initial-tree insertions do not raise the potential** (for `ρ ≥ 0`). -/
theorem Psi_tree_le (hρ : 0 ≤ ρ) (st : PState E) (e : E) :
    Psi G K ρ (step G K st (.tree e)) ≤ Psi G K ρ st := by
  unfold Psi
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ i)
  have : partEdges (step G K st (.tree e)) i = insert e (partEdges st i) := by
    simp [partEdges, step, insert_union]
  unfold cnt
  rw [this]
  have := compCount_insert_le (G := G) (partEdges st i) e
  have : (compCount G (insert e (partEdges st i)) : ℝ) ≤ compCount G (partEdges st i) := by
    exact_mod_cast this
  linarith

/-- Connectivity only grows along a step. -/
lemma joinedAt_step {st : PState E} (ev : Event E) {i : ℕ} {u v : V}
    (h : joinedAt G st i u v) : joinedAt G (step G K st ev) i u v := by
  unfold joinedAt at *
  refine joined_mono G ?_ h
  cases ev with
  | tree e => simp only [step]; exact union_subset_union (subset_insert _ _) le_rfl
  | occ e =>
    simp only [step]
    split_ifs with hex
    · by_cases hi : i = Nat.find hex
      · subst hi; simp only [Function.update_self]
        exact union_subset_union le_rfl (subset_insert _ _)
      · simp only [Function.update_of_ne hi]; exact le_rfl
    · exact le_rfl

/-- **`g_a` is nonincreasing** (for `0 ≤ ρ ≤ 1`). -/
theorem gw_step_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (st : PState E) (ev : Event E) (a : E) :
    gw G K ρ (step G K st ev) a ≤ gw G K ρ st a := by
  unfold gw
  split_ifs with h' h
  · -- the first separating index can only move later
    apply pow_le_pow_of_le_one hρ0 hρ1
    apply Nat.find_mono
    intro i ⟨hi, hs⟩
    exact ⟨hi, fun hj => hs (joinedAt_step ev hj)⟩
  · exfalso; obtain ⟨i, hi, hs⟩ := h'
    exact h ⟨i, hi, fun hj => hs (joinedAt_step ev hj)⟩
  · exact pow_nonneg hρ0 _
  · exact le_rfl

/-- `g_a` is nonnegative. -/
lemma gw_nonneg (hρ0 : 0 ≤ ρ) (st : PState E) (a : E) : 0 ≤ gw G K ρ st a := by
  unfold gw; split_ifs
  · exact pow_nonneg hρ0 _
  · exact le_rfl

/-- **Drift lower bound** `∑_a c_a g_a ≥ (λ(1−ρ)/2) Ψ` for nested states. -/
theorem drift_lower (hK : 1 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) [Nonempty V] {st : PState E}
    (hst : Nested G st) :
    G.minCut * (1 - ρ) / 2 * Psi G K ρ st ≤ ∑ a, G.cap a * gw G K ρ st a := by
  set s : E → ℕ → Prop := fun a j => SepAt G st a j
  have hs : ∀ a j, s a j → s a (j + 1) := fun a j h h' => h (hst j _ _ h')
  have hgw : ∀ a, gw G K ρ st a = firstWeight (fun j => ρ ^ j) (s a) (K - 1) := by
    intro a
    unfold gw firstWeight
    split_ifs with h
    · set j := Nat.find h
      have hj := Nat.find_spec h
      rw [sum_eq_single j]
      · rw [ite_eq_left ⟨hj.2, fun i hi => fun hsi => Nat.find_min h hi ⟨by omega, hsi⟩⟩]
      · intro i hi hne
        rw [ite_eq_right]
        rintro ⟨hsi, hmin⟩
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact Nat.find_min h hlt ⟨by have := mem_range.1 hi; omega, hsi⟩
        · exact hne heq
        · exact hmin j hgt hj.2
      · intro hj'; exfalso; exact hj' (mem_range.2 (by omega))
    · push Not at h
      refine (sum_eq_zero fun i hi => ?_).symm
      rw [ite_eq_right]
      rintro ⟨hsi, -⟩
      exact hsi (h i (by have := mem_range.1 hi; omega))
  simp_rw [hgw]
  rw [telescope (G.cap) (fun j => ρ ^ j) s hs (K - 1)]
  have hW : ∀ j, G.minCut / 2 * ((cnt G st j : ℝ) - 1) ≤
      ∑ x, G.cap x * if s x j then 1 else 0 := by
    intro j
    have h := crossCap_nested G (partEdges st) j
    have h2 := h.2
    rw [h.1] at h2
    refine le_of_le_of_eq h2 ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
  have hc : ∀ j, (1 : ℝ) ≤ cnt G st j := fun j => by
    have : 0 < compCount G (partEdges st j) := card_pos.2 (comps_nonempty G (partEdges st j))
    unfold cnt
    exact_mod_cast this
  have hlow := potential_lower ρ G.minCut hρ0 hρ1 G.minCut_nonneg (K - 1)
    (fun j => ∑ x, G.cap x * if s x j then 1 else 0) (fun j => (cnt G st j : ℝ)) hW hc
  have hK' : K - 1 + 1 = K := by omega
  unfold Psi
  rw [hK'] at hlow
  convert hlow using 6
  all_goals (split_ifs <;> rfl)

end

end ExactMinCut.Section09

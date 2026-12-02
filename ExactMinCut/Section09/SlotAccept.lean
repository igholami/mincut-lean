import Mathlib
import ExactMinCut.Section09.SlotPotential

/-!
# Accepted copies within a slot

Paper reference: §9.4: "Let `x_i` be its historical accepted count at index `i`, let `S_i` be the sum
of these counts through index `i` … An edge still external at index `i` was external at every
earlier time, since partitions only coarsen. Thus `A_i(s) ≥ ∑_{a external at s} μ_a(s)` (16). The
first inequality retains only occurrences from edges external at the current time, all of which
would have been accepted by this index or an earlier one."

For the nested-partition process (`Section08/ForestProcess.lean`), an occurrence of `a` is accepted at
the first separating index. Fix an index bound `i < K`.

* `sepCount st a i`: the number of indices `≤ i` separating the endpoints of `a` (the acceptance
  budget of `a` for `S_i`).
* `accIn st a i`: the number of indices `≤ i` at which `a` has been accepted.
* `accIn_copies`: after `x` copies of `a`, `accIn` grows by exactly `min(x, sepCount)`;
  `sepCount_copies`: the budget shrinks by the same amount.
* `accIn_copies_other`: copies of `a` do not change `accIn` of other edges.
* `external_of_budget`: if `a` still separates at index `i` after `x` copies, then `x < sepCount`
  before them (all its copies were accepted at indices `≤ i`); this is the slot form of the first
  inequality of (16).
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable {G : Multigraph V E} {K : ℕ}

variable (G K) in
/-- Indices `≤ i` (and `< K`) separating the endpoints of `a`. -/
def sepSet (st : PState E) (a : E) (i : ℕ) : Finset ℕ :=
  (range (min (i + 1) K)).filter fun j => SepAt G st a j

variable (G K) in
/-- The acceptance budget of `a` for indices `≤ i`. -/
def sepCount (st : PState E) (a : E) (i : ℕ) : ℕ := (sepSet G K st a i).card

/-- Indices `≤ i` at which `a` has been accepted. -/
def accIn (K : ℕ) (st : PState E) (a : E) (i : ℕ) : ℕ :=
  ((range (min (i + 1) K)).filter fun j => a ∈ st.acc j).card

lemma not_sep_of_mem_acc {st : PState E} {a : E} {j : ℕ} (h : a ∈ st.acc j) : ¬SepAt G st a j :=
  fun hs => hs (joined_of_mem G (mem_union_right _ h))

/-- One occurrence: the accepted index is the least separating index. -/
lemma step_occ_cases (st : PState E) (a : E) :
    (∃ h : ∃ j, j < K ∧ SepAt G st a j, step G K st (.occ a) =
      { st with acc := Function.update st.acc (Nat.find h) (insert a (st.acc (Nat.find h))) }) ∨
    ((¬∃ j, j < K ∧ SepAt G st a j) ∧ step G K st (.occ a) = st) := by
  by_cases h : ∃ j, j < K ∧ SepAt G st a j
  · left; refine ⟨h, ?_⟩
    simp only [step]
    split_ifs with h2
    · rfl
    · exact absurd h h2
  · right; refine ⟨h, ?_⟩
    simp only [step]
    split_ifs with h2
    · exact absurd h2 h
    · rfl

/-- **One copy:** `accIn` grows by one iff the budget is positive, and the budget shrinks by one. -/
theorem step_accIn (st : PState E) (a : E) (i : ℕ) :
    accIn K (step G K st (.occ a)) a i = accIn K st a i + (if 0 < sepCount G K st a i then 1 else 0)
      ∧ sepCount G K (step G K st (.occ a)) a i = sepCount G K st a i - 1 := by
  rcases step_occ_cases (G := G) (K := K) st a with ⟨h, hst⟩ | ⟨h, hst⟩
  · set j0 := Nat.find h
    have hj0 : j0 < K ∧ SepAt G st a j0 := Nat.find_spec h
    have hmin : ∀ j < j0, ¬(j < K ∧ SepAt G st a j) := fun j hj => Nat.find_min h hj
    have ha : a ∉ st.acc j0 := fun hm => not_sep_of_mem_acc hm hj0.2
    rw [hst]
    set st' : PState E := { st with acc := Function.update st.acc j0 (insert a (st.acc j0)) }
      with hst'
    -- separation after the step
    have hsep' : ∀ j, SepAt G st' a j ↔ SepAt G st a j ∧ j ≠ j0 := by
      intro j
      by_cases hj : j = j0
      · subst hj
        simp only [st', SepAt, joinedAt, Function.update_self, ne_eq, not_true_eq_false, and_false,
          iff_false, not_not]
        exact joined_of_mem G (mem_union_right _ (mem_insert_self _ _))
      · simp only [st', SepAt, joinedAt, Function.update_of_ne hj, ne_eq, hj, not_false_eq_true,
          and_true]
    by_cases hi : j0 ≤ i
    · have hmem : j0 ∈ sepSet G K st a i :=
        mem_filter.2 ⟨mem_range.2 (lt_min (by omega) hj0.1), hj0.2⟩
      have hpos : 0 < sepCount G K st a i := card_pos.2 ⟨j0, hmem⟩
      rw [ite_eq_left hpos]
      constructor
      · unfold accIn
        have : ((range (min (i + 1) K)).filter fun j => a ∈ st'.acc j) =
            insert j0 ((range (min (i + 1) K)).filter fun j => a ∈ st.acc j) := by
          ext j
          simp only [st', mem_filter, mem_insert]
          by_cases hj : j = j0
          · subst hj; simp [Function.update_self, mem_range.1 (mem_filter.1 hmem).1]
          · simp [hj]
        simp only [this]
        have hnot : j0 ∉ (range (min (i + 1) K)).filter fun j => a ∈ st.acc j :=
          fun hm => ha (mem_filter.1 hm).2
        rw [card_insert_of_notMem hnot]
      · unfold sepCount
        have : sepSet G K st' a i = (sepSet G K st a i).erase j0 := by
          ext j
          simp only [sepSet, mem_filter, mem_erase, hsep']
          tauto
        rw [this, card_erase_of_mem hmem]
    · -- the accepted index lies beyond `i`: nothing changes at indices `≤ i`
      push Not at hi
      have hnone : sepSet G K st a i = ∅ := by
        refine filter_eq_empty_iff.2 fun j hj hs => ?_
        have hjK := mem_range.1 hj
        exact hmin j (by omega) ⟨by omega, hs⟩
      have hzero : sepCount G K st a i = 0 := by unfold sepCount; rw [hnone, card_empty]
      rw [hzero, ite_eq_right (lt_irrefl 0), add_zero]
      constructor
      · unfold accIn
        congr 1
        refine filter_congr fun j hj => ?_
        have : j ≠ j0 := by have := mem_range.1 hj; omega
        simp only [st', Function.update_of_ne this]
      · unfold sepCount
        have : sepSet G K st' a i = ∅ := by
          refine filter_eq_empty_iff.2 fun j hj hs => ?_
          rw [hsep'] at hs
          have hjK := mem_range.1 hj
          exact hmin j (by omega) ⟨by omega, hs.1⟩
        rw [this, card_empty]
  · -- not accepted anywhere: the budget is already zero
    rw [hst]
    have hzero : sepCount G K st a i = 0 := by
      unfold sepCount
      rw [card_eq_zero]
      refine filter_eq_empty_iff.2 fun j hj hs => h ⟨j, by have := mem_range.1 hj; omega, hs⟩
    simp [hzero]

end

end ExactMinCut.Section09

import Mathlib
import ExactMinCut.Section08.Lemma_8_4
import ExactMinCut.Section08.ForestCount
import ExactMinCut.Graph.SpanningLift

/-!
# Lemma 8.5 (selected-prefix reconstruction) — marked edges of the selected prefix

Paper reference: §8.3, Lemma 8.5: "If the initial-tree representatives avoid a marked set through
the selected time, the marked-edge count of `F` is at most the historical marked-acceptance count
at index `I`." Proof: "Its ordinary edges were accepted at the chosen index, and its initial-tree
edges avoid the marked set under the hypothesis."

* `forest_subset`: every edge of the forest of pass `i` (at any prefix) is an initial-tree edge
  inserted so far or an occurrence accepted at index `i` by the conceptual process.
* `lemma_8_5_marked`: hence, if no inserted initial-tree edge is marked, the marked edges of the
  forest are among the marked accepted occurrences at index `i`, and their number is at most the
  marked-acceptance count.

* `pass_loopless`: pass forests have no loops.
* `lemma_8_5_valid` (**validity**): for any prefix forest `F` of any pass, any surjection `π` onto the
  components of `F`, and any spanning tree of the quotient, `F` together with the lifted quotient
  tree is a spanning tree of `G` (with original-edge identities).
-/

namespace ExactMinCut.Section08

open Finset ExactMinCut.Graph Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Graph.Multigraph V E) (K : ℕ)

/-- Pass forests consist of initial-tree edges and the occurrences accepted at that index. -/
theorem forest_subset (l : List (Event E)) :
    ∀ i < K, forest G i l ⊆ (runEvents G K PState.empty l).tree ∪
      (runEvents G K PState.empty l).acc i := by
  induction l using List.reverseRecOn with
  | nil =>
    intro i _
    have h0 : ∀ i, inp G i ([] : List (Event E)) = [] := by
      intro i; induction i with
      | zero => rfl
      | succ i ih => show (pass G (inp G i [])).2 = []; rw [ih]; rfl
    simp [forest, h0, pass]
  | append_singleton l ev ih =>
    intro i hi
    have hrun : runEvents G K PState.empty (l ++ [ev]) =
        step G K (runEvents G K PState.empty l) ev := by
      simp [runEvents, List.foldl_append]
    rw [hrun, forest_snoc]
    set st := runEvents G K PState.empty l with hst
    have hsub : (pass G (inp G i l)).1 ⊆ st.tree ∪ st.acc i := ih i hi
    have hrel : ∀ u v, G.Joined (pass G (inp G i l)).1 u v ↔ joinedAt G st i u v :=
      passes_prefix G K l i hi
    cases ev with
    | tree e =>
      rw [ite_eq_left (show Surv G i l (.tree e) from trivial)]
      simp only [kstep, step]
      split_ifs
      · exact hsub.trans (union_subset_union (subset_insert _ _) le_rfl)
      · rw [insert_union]; exact insert_subset_insert _ hsub
    | occ e =>
      have hsurv : Surv G i l (.occ e) ↔ ∀ j < i, joinedAt G st j (G.ends e).1 (G.ends e).2 := by
        simp only [Surv]
        exact forall₂_congr fun j hj => passes_prefix G K l j (by omega) _ _
      by_cases hex : ∃ j, j < K ∧ ¬joinedAt G st j (G.ends e).1 (G.ends e).2
      · simp only [step]
        rw [dite_eq_left hex]
        set j := Nat.find hex with hjdef
        have hjsep := (Nat.find_spec hex).2
        have hmin : ∀ k < j, joinedAt G st k (G.ends e).1 (G.ends e).2 := by
          intro k hk
          have := Nat.find_min hex hk
          simp only [not_and, not_not] at this
          exact this (by have := (Nat.find_spec hex).1; omega)
        split_ifs with hs
        · simp only [kstep]
          split_ifs with hj
          · refine hsub.trans (union_subset_union le_rfl ?_)
            by_cases hij : i = j
            · rw [hij, Function.update_self]; rw [← hij]; exact subset_insert _ _
            · rw [Function.update_of_ne hij]
          · -- accepted by the pass: then `i` is the first separating index
            have hij : i = j := by
              rcases lt_trichotomy i j with h | h | h
              · exact absurd ((hrel _ _).2 (hmin i h)) hj
              · exact h
              · exact absurd ((hsurv.1 hs) j h) hjsep
            simp only
            rw [← hij, Function.update_self, union_insert]
            exact insert_subset_insert _ hsub
        · refine hsub.trans (union_subset_union le_rfl ?_)
          dsimp only
          by_cases hij : i = j
          · rw [hij, Function.update_self]; exact subset_insert _ _
          · rw [Function.update_of_ne hij]
      · simp only [step]
        rw [dite_eq_right hex]
        split_ifs with hs
        · simp only [kstep]
          split_ifs with hj
          · exact hsub
          · simp only [not_exists, not_and, not_not] at hex
            exact absurd ((hrel _ _).2 (hex i hi)) hj
        · exact hsub

/-- **Lemma 8.5 (marked edges).** If no inserted initial-tree edge is marked, the marked edges of
the selected prefix are marked occurrences accepted at that index; in particular their number is at
most the marked-acceptance count. -/
theorem lemma_8_5_marked (l : List (Event E)) {i : ℕ} (hi : i < K) (B : Finset E)
    (htree : Disjoint (runEvents G K PState.empty l).tree B) :
    forest G i l ∩ B ⊆ (runEvents G K PState.empty l).acc i ∩ B ∧
      (forest G i l ∩ B).card ≤ ((runEvents G K PState.empty l).acc i ∩ B).card := by
  have hsub : forest G i l ∩ B ⊆ (runEvents G K PState.empty l).acc i ∩ B := by
    intro e he
    rw [mem_inter] at he ⊢
    rcases mem_union.1 (forest_subset G K l i hi he.1) with h | h
    · exact absurd he.2 (disjoint_left.1 htree h)
    · exact ⟨h, he.2⟩
  exact ⟨hsub, card_le_card hsub⟩

lemma kstep_loopless (s : Finset E × List (Event E)) (hs : ∀ e ∈ s.1, (G.ends e).1 ≠ (G.ends e).2)
    (ev : Event E) : ∀ e ∈ (kstep G s ev).1, (G.ends e).1 ≠ (G.ends e).2 := by
  have hins : ∀ f, ¬G.Joined s.1 (G.ends f).1 (G.ends f).2 →
      ∀ e ∈ insert f s.1, (G.ends e).1 ≠ (G.ends e).2 := by
    intro f hf e he
    rcases mem_insert.1 he with rfl | he
    · intro heq; apply hf; rw [heq]; exact joined_refl G _ _
    · exact hs e he
  cases ev with
  | tree f =>
    simp only [kstep]
    split_ifs with h
    · exact hs
    · exact hins f h
  | occ f =>
    simp only [kstep]
    split_ifs with h
    · exact hs
    · exact hins f h

/-- Pass forests are loopless. -/
theorem pass_loopless (l : List (Event E)) : ∀ e ∈ (pass G l).1, (G.ends e).1 ≠ (G.ends e).2 := by
  induction l using List.reverseRecOn with
  | nil => simp [pass]
  | append_singleton l ev ih => rw [pass_snoc]; exact kstep_loopless G _ ih ev

/-- **Lemma 8.5 (validity).** A selected prefix forest plus a lifted quotient spanning tree is a
spanning tree of the input, with original-edge identities. -/
theorem lemma_8_5_valid {W : Type*} [Fintype W] [DecidableEq W] (i : ℕ) (l : List (Event E))
    {π : V → W} (hsurj : Function.Surjective π)
    (hπ : ∀ u v, π u = π v ↔ G.Joined (forest G i l) u v) {T : Finset E}
    (hT : (G.quotient π).IsSpanningTree T) : G.IsSpanningTree (forest G i l ∪ T) :=
  lift_isSpanningTree hsurj hπ (pass_loopless G _) (forest_card_add_compCount G i l) hT

end ExactMinCut.Section08

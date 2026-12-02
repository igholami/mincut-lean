import Mathlib
import ExactMinCut.Section08.ForestProcess

/-!
# Lemma 9.5 (first target occurrences)

Paper reference: §9.5, Lemma 9.5 and its proof.

Fix an original cut with shore `C` (the target edges are those crossing `C`) and suppose no
initial-tree representative crosses it.

**Statement.**
1. Indices with a positive target-acceptance count form an initial segment (`prefix_property`).
2. For each index `i`, the first `min{i, Z}` target occurrences are all accepted among the first
   `i` indices (`forced_prefix`: the cumulative target count `S_i` is at least `min{i, Z}`).
3. Before index `i` has a target acceptance, every edge of `C` is external to that index
   (`external_of_pure`).

All three hold at every moment of the process (after every prefix of the event list), for every
event list in which no initial-tree event crosses `C`.
-/

namespace ExactMinCut.Section09

open Finset ExactMinCut.Graph ExactMinCut.Section08

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Graph.Multigraph V E) (K : ℕ) (C : Finset V)

/-- Target acceptances at index `i`. -/
def targetCount (st : PState E) (i : ℕ) : ℕ := ((st.acc i).filter (G.Crosses C)).card

/-- Cumulative target acceptances over the first `i` indices. -/
def cumTarget (st : PState E) (i : ℕ) : ℕ := ∑ j ∈ range i, targetCount G C st j

/-- A target occurrence. -/
def IsTargetOcc : Event E → Prop
  | .occ e => G.Crosses C e
  | .tree _ => False

open Classical in
/-- Number of target occurrences in an event list. -/
noncomputable def targetOccs (evs : List (Event E)) : ℕ := (evs.filter (fun ev =>
  decide (IsTargetOcc G C ev))).length

/-- No initial-tree event crosses the cut. -/
def TreeAvoids (evs : List (Event E)) : Prop := ∀ e, Event.tree e ∈ evs → ¬ G.Crosses C e

/-- The invariant of the proof. -/
structure Inv (st : PState E) (Z : ℕ) : Prop where
  nested : Nested G st
  tree_ok : ∀ e ∈ st.tree, ¬ G.Crosses C e
  acc_lt : ∀ i, K ≤ i → st.acc i = ∅
  forced : ∀ i, i ≤ K → min i Z ≤ cumTarget G C st i

/-- A partition with no target acceptance is pure: it joins only vertices on the same side. -/
lemma pure_of_zero {st : PState E} (htree : ∀ e ∈ st.tree, ¬ G.Crosses C e) {i : ℕ}
    (h0 : targetCount G C st i = 0) {u v : V} (h : joinedAt G st i u v) : (u ∈ C ↔ v ∈ C) := by
  apply side_of_joined G _ h
  intro e he
  rcases mem_union.1 he with he | he
  · exact htree e he
  · intro hc
    have : e ∈ (st.acc i).filter (G.Crosses C) := mem_filter.2 ⟨he, hc⟩
    rw [targetCount, card_eq_zero] at h0
    rw [h0] at this; exact absurd this (notMem_empty e)

/-- Part 3 for a given state. -/
lemma external_of_pure {st : PState E} (htree : ∀ e ∈ st.tree, ¬ G.Crosses C e) {i : ℕ}
    (h0 : targetCount G C st i = 0) {e : E} (hc : G.Crosses C e) :
    ¬ joinedAt G st i (G.ends e).1 (G.ends e).2 := by
  intro hj
  have := pure_of_zero G C htree h0 hj
  exact hc (propext this)

/-- Nestedness iterated: `j ≤ i` and joined at `i` imply joined at `j`. -/
lemma joinedAt_of_le {st : PState E} (hn : Nested G st) {i j : ℕ} (hji : j ≤ i) {u v : V}
    (h : joinedAt G st i u v) : joinedAt G st j u v := by
  induction i, hji using Nat.le_induction with
  | base => exact h
  | succ i _ ih => exact ih (hn i u v h)

/-- Part 1 for a given state: positive target counts form an initial segment. -/
lemma prefix_of_inv {st : PState E} (hn : Nested G st) (htree : ∀ e ∈ st.tree, ¬ G.Crosses C e)
    {i j : ℕ} (hji : j ≤ i) (hpos : 0 < targetCount G C st i) : 0 < targetCount G C st j := by
  by_contra h0
  push Not at h0
  have h0 : targetCount G C st j = 0 := by omega
  obtain ⟨f, hf⟩ := card_pos.1 hpos
  rw [mem_filter] at hf
  have hj : joinedAt G st i (G.ends f).1 (G.ends f).2 := joined_of_mem G (mem_union_right _ hf.1)
  exact external_of_pure G C htree h0 hf.2 (joinedAt_of_le G hn hji hj)

lemma targetCount_mono_step (st : PState E) (ev : Event E) (i : ℕ) :
    targetCount G C st i ≤ targetCount G C (step G K st ev) i := by
  classical
  cases ev with
  | tree e => exact le_rfl
  | occ e =>
    simp only [step]
    split_ifs with hex
    · unfold targetCount
      dsimp only
      by_cases hi : i = Nat.find hex
      · rw [hi, Function.update_self]
        exact card_le_card (filter_subset_filter _ (subset_insert _ _))
      · rw [Function.update_of_ne hi]
    · exact le_rfl

lemma cumTarget_mono_step (st : PState E) (ev : Event E) (i : ℕ) :
    cumTarget G C st i ≤ cumTarget G C (step G K st ev) i :=
  sum_le_sum fun j _ => targetCount_mono_step G K C st ev j

lemma inv_empty : Inv G K C (PState.empty : PState E) 0 where
  nested := nested_empty G
  tree_ok := by simp [PState.empty]
  acc_lt := by simp [PState.empty]
  forced := by simp

open Classical in
lemma inv_step {st : PState E} {Z : ℕ} (hinv : Inv G K C st Z) (ev : Event E)
    (hev : ∀ e, ev = .tree e → ¬ G.Crosses C e) :
    Inv G K C (step G K st ev) (Z + if IsTargetOcc G C ev then 1 else 0) := by
  refine ⟨nested_step G K hinv.nested ev, ?_, ?_, ?_⟩
  · cases ev with
    | tree e =>
      intro f hf
      rcases mem_insert.1 hf with rfl | hf
      · exact hev f rfl
      · exact hinv.tree_ok f hf
    | occ e =>
      simp only [step]; split_ifs
      · exact hinv.tree_ok
      · exact hinv.tree_ok
  · cases ev with
    | tree e => exact hinv.acc_lt
    | occ e =>
      simp only [step]; split_ifs with hex
      · intro i hi
        have hlt := (Nat.find_spec hex).1
        dsimp only
        rw [Function.update_of_ne (show i ≠ Nat.find hex by omega)]
        exact hinv.acc_lt i hi
      · exact hinv.acc_lt
  · intro i hi
    by_cases ht : IsTargetOcc G C ev
    · rw [ite_eq_left ht]
      cases ev with
      | tree e => exact absurd ht (by simp [IsTargetOcc])
      | occ e =>
        have hc : G.Crosses C e := ht
        by_cases hS : i ≤ cumTarget G C st i
        · exact le_trans (min_le_left _ _) (hS.trans (cumTarget_mono_step G K C st _ i))
        · push Not at hS
          have hZ : Z ≤ cumTarget G C st i := by
            have := hinv.forced i hi
            rcases le_total i Z with h | h
            · rw [min_eq_left h] at this; omega
            · rw [min_eq_right h] at this; exact this
          -- some index `j < i` has no target acceptance
          obtain ⟨j, hji, hj0⟩ : ∃ j < i, targetCount G C st j = 0 := by
            by_contra hall
            push Not at hall
            have : i ≤ cumTarget G C st i := by
              calc i = ∑ _j ∈ range i, 1 := by simp
                _ ≤ cumTarget G C st i := sum_le_sum fun j hj =>
                    Nat.one_le_iff_ne_zero.2 (hall j (mem_range.1 hj))
            omega
          have hsep := external_of_pure G C hinv.tree_ok hj0 hc
          have hex : ∃ k, k < K ∧ ¬ joinedAt G st k (G.ends e).1 (G.ends e).2 :=
            ⟨j, by omega, hsep⟩
          set a := Nat.find hex with ha
          have hai : a < i := lt_of_le_of_lt (Nat.find_min' hex ⟨by omega, hsep⟩) hji
          have hnot : ¬ joinedAt G st a (G.ends e).1 (G.ends e).2 := (Nat.find_spec hex).2
          have hnotmem : e ∉ st.acc a := fun hm =>
            hnot (joined_of_mem G (mem_union_right _ hm))
          -- the new count at `a` is one more
          have hnew : targetCount G C (step G K st (.occ e)) a = targetCount G C st a + 1 := by
            simp only [step, dite_eq_left hex, targetCount]
            rw [← ha, Function.update_self, filter_insert, ite_eq_left hc,
              card_insert_of_notMem (fun hm => hnotmem (mem_filter.1 hm).1)]
          have hsum : cumTarget G C st i + 1 ≤ cumTarget G C (step G K st (.occ e)) i := by
            unfold cumTarget
            rw [← Finset.sum_erase_add _ _ (mem_range.2 hai),
              ← Finset.sum_erase_add (range i) _ (mem_range.2 hai), hnew]
            have := sum_le_sum fun j (_ : j ∈ (range i).erase a) =>
              targetCount_mono_step G K C st (.occ e) j
            omega
          omega
    · rw [ite_eq_right ht, add_zero]
      exact (hinv.forced i hi).trans (cumTarget_mono_step G K C st ev i)

open Classical in
/-- The invariant holds after every event list whose initial-tree events avoid the cut. -/
theorem inv_run (evs : List (Event E)) (havoid : TreeAvoids G C evs) :
    ∀ (st : PState E) (Z : ℕ), Inv G K C st Z →
      Inv G K C (runEvents G K st evs) (Z + targetOccs G C evs) := by
  induction evs with
  | nil => intro st Z h; simpa [runEvents, targetOccs] using h
  | cons ev evs ih =>
    intro st Z h
    have hev : ∀ e, ev = .tree e → ¬ G.Crosses C e := fun e he =>
      havoid e (by rw [← he]; exact List.mem_cons_self)
    have h1 := inv_step G K C h ev hev
    have h2 := ih (fun e he => havoid e (List.mem_cons_of_mem _ he)) _ _ h1
    have hcount : targetOccs G C (ev :: evs) =
        (if IsTargetOcc G C ev then 1 else 0) + targetOccs G C evs := by
      unfold targetOccs
      by_cases ht : IsTargetOcc G C ev
      · rw [List.filter_cons_of_pos (by simpa using ht), List.length_cons, ite_eq_left ht]; ring
      · rw [List.filter_cons_of_neg (by simpa using ht), ite_eq_right ht, zero_add]
    rw [hcount, ← add_assoc]
    simpa [runEvents] using h2

/-- **Lemma 9.5.** After any event list in which no initial-tree representative crosses `C`:
(1) positive target-acceptance counts form an initial segment; (2) for every `i ≤ K`, at least
`min{i, Z}` target occurrences are accepted among the first `i` indices, `Z` being the number of
target occurrences so far; (3) an index without target acceptance separates every target edge. -/
theorem lemma_9_5 (evs : List (Event E)) (havoid : TreeAvoids G C evs) :
    let st := runEvents G K PState.empty evs
    (∀ i j, j ≤ i → 0 < targetCount G C st i → 0 < targetCount G C st j) ∧
    (∀ i, i ≤ K → min i (targetOccs G C evs) ≤ cumTarget G C st i) ∧
    (∀ i, targetCount G C st i = 0 → ∀ e, G.Crosses C e →
      ¬ joinedAt G st i (G.ends e).1 (G.ends e).2) := by
  intro st
  have hinv := inv_run G K C evs havoid PState.empty 0 (inv_empty G K C)
  rw [zero_add] at hinv
  exact ⟨fun i j hji hpos => prefix_of_inv G C hinv.nested hinv.tree_ok hji hpos,
    hinv.forced, fun i h0 e hc => external_of_pure G C hinv.tree_ok h0 hc⟩

end ExactMinCut.Section09

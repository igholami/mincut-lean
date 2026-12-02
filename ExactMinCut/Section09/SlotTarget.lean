import Mathlib
import ExactMinCut.Section09.SlotArbitrary
import ExactMinCut.Section09.Lemma_9_5

/-!
# Lemma 9.5 along the slot process

Paper reference: §9.5. The slot process (`SlotDrift.lean`) is a run of the conceptual process on an
explicit event list (`stOf_eq_run`), so Lemma 9.5 applies to every history:

* `evsOf h`: the event list of a history (tree insertions at batch starts, then the copies);
* `zN h`: the number of target occurrences so far (`targetOccs_evsOf`);
* `forced_slot`: `min{i, Z} ≤ S_i` for every history (Lemma 9.5 (2));
* `cumTarget_eq`: `S_i = ∑_{target b} accIn b (i − 1)` (accepted target copies at indices `< i`).
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

variable (G : Multigraph V E) (K : ℕ) (C : Finset V) (S : Schedule E)

/-- The events of slot `k` with outcome `x`. -/
def slotEvents (k x : ℕ) : List (Event E) :=
  (if k % Fintype.card E = 0 then (S.trees (slotBatch (E := E) k)).map Event.tree else []) ++
    List.replicate x (.occ (slotEdge k))

/-- The event list of a history. -/
def evsOf (h : List ℕ) : List (Event E) :=
  (h.foldl (fun (s : ℕ × List (Event E)) x => (s.1 + 1, s.2 ++ slotEvents S s.1 x)) (0, [])).2

lemma evsOf_fst (h : List ℕ) :
    (h.foldl (fun (s : ℕ × List (Event E)) x => (s.1 + 1, s.2 ++ slotEvents S s.1 x))
      (0, [])).1 = h.length := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih => rw [List.foldl_append]; simp [ih]

lemma evsOf_snoc (h : List ℕ) (x : ℕ) :
    evsOf S (h ++ [x]) = evsOf S h ++ slotEvents S h.length x := by
  unfold evsOf; rw [List.foldl_append]; simp [evsOf_fst]

lemma runEvents_append (st : PState E) (l l' : List (Event E)) :
    runEvents G K st (l ++ l') = runEvents G K (runEvents G K st l) l' := by
  simp [runEvents, List.foldl_append]

/-- **The slot process is a run of the conceptual process.** -/
theorem stOf_eq_run (h : List ℕ) : stOf G K S h = runEvents G K PState.empty (evsOf S h) := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih =>
    rw [stOf_snoc, evsOf_snoc, runEvents_append, ← ih]
    unfold slotStep copies pre slotEvents
    split_ifs
    · rw [runEvents_append]
    · simp [runEvents]

/-- The number of target occurrences of a history. -/
def zN (h : List ℕ) : ℕ :=
  (h.foldl (fun (s : ℕ × ℕ) x => (s.1 + 1, s.2 + if G.Crosses C (slotEdge (E := E) s.1) then x else 0))
    (0, 0)).2

lemma zN_fst (h : List ℕ) :
    (h.foldl (fun (s : ℕ × ℕ) x => (s.1 + 1, s.2 +
      if G.Crosses C (slotEdge (E := E) s.1) then x else 0)) (0, 0)).1 = h.length := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih => rw [List.foldl_append]; simp [ih]

lemma zN_snoc (h : List ℕ) (x : ℕ) :
    zN G C (h ++ [x]) = zN G C h + if G.Crosses C (slotEdge (E := E) h.length) then x else 0 := by
  unfold zN; rw [List.foldl_append]; simp [zN_fst]

lemma targetOccs_append (l l' : List (Event E)) :
    targetOccs G C (l ++ l') = targetOccs G C l + targetOccs G C l' := by
  simp [targetOccs, List.filter_append]

lemma targetOccs_trees (l : List E) : targetOccs G C (l.map Event.tree) = 0 := by
  unfold targetOccs
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro ev hev
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hev
  intro h
  exact (of_decide_eq_true h : IsTargetOcc G C (Event.tree e))

lemma targetOccs_copies (a : E) (x : ℕ) :
    targetOccs G C (List.replicate x (.occ a)) = if G.Crosses C a then x else 0 := by
  by_cases hc : G.Crosses C a
  · simp [targetOccs, IsTargetOcc, hc]
  · simp [targetOccs, IsTargetOcc, hc]

/-- The target occurrences of the event list are counted by `zN`. -/
theorem targetOccs_evsOf (h : List ℕ) : targetOccs G C (evsOf S h) = zN G C h := by
  induction h using List.reverseRecOn with
  | nil => simp [evsOf, zN, targetOccs]
  | append_singleton h x ih =>
    have ht : targetOccs G C (if h.length % Fintype.card E = 0 then
        (S.trees (slotBatch (E := E) h.length)).map Event.tree else []) = 0 := by
      split_ifs
      · exact targetOccs_trees G C _
      · simp [targetOccs]
    rw [evsOf_snoc, targetOccs_append, ih, zN_snoc, slotEvents, targetOccs_append, ht,
      targetOccs_copies, zero_add]

/-- The event list of a history avoids the cut if every tree insertion does. -/
lemma treeAvoids_evsOf (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e) (h : List ℕ) :
    TreeAvoids G C (evsOf S h) := by
  induction h using List.reverseRecOn with
  | nil => intro e he; simp [evsOf] at he
  | append_singleton h x ih =>
    intro e he
    rw [evsOf_snoc, List.mem_append] at he
    rcases he with he | he
    · exact ih e he
    · unfold slotEvents at he
      rw [List.mem_append] at he
      rcases he with he | he
      · split_ifs at he
        · obtain ⟨e', he', heq⟩ := List.mem_map.1 he
          injection heq with heq'
          subst heq'
          exact htrees _ _ he'
        · simp at he
      · simp [List.mem_replicate] at he

/-- **Lemma 9.5 (2) along the slot process:** `min{i, Z} ≤ S_i`. -/
theorem forced_slot (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e) (h : List ℕ) {i : ℕ}
    (hi : i ≤ K) : min i (zN G C h) ≤ cumTarget G C (stOf G K S h) i := by
  have := (lemma_9_5 G K C (evsOf S h) (treeAvoids_evsOf G C S htrees h)).2.1 i hi
  rwa [targetOccs_evsOf, ← stOf_eq_run] at this

/-- `S_i` as a sum of per-edge accepted counts. -/
theorem cumTarget_eq (st : PState E) {i : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    cumTarget G C st i = ∑ b ∈ univ.filter (G.Crosses C), accIn K st b (i - 1) := by
  unfold cumTarget targetCount accIn
  rw [show min (i - 1 + 1) K = i by omega]
  have h1 : ∀ j, ((st.acc j).filter (G.Crosses C)).card =
      ∑ b ∈ univ.filter (G.Crosses C), if b ∈ st.acc j then 1 else 0 := by
    intro j
    rw [← card_filter]
    congr 1
    ext b; simp [and_comm]
  simp_rw [h1, card_filter]
  exact sum_comm

end

end ExactMinCut.Section09

import Mathlib
import ExactMinCut.Section08.Lemma_8_4
import ExactMinCut.Graph.Components

/-!
# Component counts of Kruskal pass forests

Paper reference: §8.3, end of the proof of Lemma 8.4: "Each edge in a tree prefix reduces its
component count by one. Thus this is the first complete boundary meeting the threshold in the last
partition".

* `compCount_empty`: with no edges there are `n` components.
* `pass_card_add_compCount`: for every event list, the forest of a Kruskal pass has
  `|forest| + (number of components) = n`; each selected edge joins two components.
-/

namespace ExactMinCut.Section08

open Finset ExactMinCut.Graph Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Graph.Multigraph V E)

lemma joined_empty_iff {u v : V} : G.Joined (∅ : Finset E) u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hab ih => obtain ⟨e, he, -⟩ := hab; simp at he
  · rintro rfl; exact joined_refl G _ _

theorem compCount_empty : compCount G (∅ : Finset E) = Fintype.card V := by
  have hc : ∀ v, comp G (∅ : Finset E) v = {v} := by
    intro v; ext x; rw [mem_comp, joined_empty_iff, mem_singleton, eq_comm]
  unfold compCount comps
  rw [show comp G (∅ : Finset E) = fun v => {v} from funext hc]
  rw [card_image_of_injective _ (fun a b h => by simpa using h), card_univ]

lemma kstep_card_add (s : Finset E × List (Event E)) (ev : Event E) :
    (kstep G s ev).1.card + compCount G (kstep G s ev).1 = s.1.card + compCount G s.1 := by
  have hins : ∀ e, ¬G.Joined s.1 (G.ends e).1 (G.ends e).2 →
      (insert e s.1).card + compCount G (insert e s.1) = s.1.card + compCount G s.1 := by
    intro e hne
    have he : e ∉ s.1 := fun h => hne (joined_of_mem G h)
    rw [card_insert_of_notMem he]
    have := compCount_insert_of_not_joined (G := G) hne
    omega
  cases ev with
  | tree e =>
    simp only [kstep]
    split_ifs with h
    · rfl
    · exact hins e h
  | occ e =>
    simp only [kstep]
    split_ifs with h
    · rfl
    · exact hins e h

/-- **Forest count.** A Kruskal pass forest has `|F| + c(F) = n`. -/
theorem pass_card_add_compCount (l : List (Event E)) :
    (pass G l).1.card + compCount G (pass G l).1 = Fintype.card V := by
  induction l using List.reverseRecOn with
  | nil => simp [pass, compCount_empty]
  | append_singleton l ev ih => rw [pass_snoc, kstep_card_add, ih]

theorem forest_card_add_compCount (i : ℕ) (l : List (Event E)) :
    (forest G i l).card + compCount G (forest G i l) = Fintype.card V :=
  pass_card_add_compCount G _

end ExactMinCut.Section08

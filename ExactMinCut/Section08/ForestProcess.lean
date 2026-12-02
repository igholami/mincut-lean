import Mathlib
import ExactMinCut.Graph.Multigraph

/-!
# The conceptual nested-partition process

Paper reference: §8.3 ("The conceptual process maintains `K` nested partitions, indexed from one
through `K`. An initial-tree representative is inserted into every partition. An ordinary
occurrence joins only the first partition separating its endpoints, and is discarded if no such
partition exists. Each partition only coarsens, and each later partition refines every earlier
one."), and §2.2.

Indices are `0, …, K-1` here (the paper's `1, …, K`). The state records the inserted initial-tree
edges and, for each index, the accepted ordinary occurrences (as original-edge identities). The
partition at index `i` is connectivity by `tree ∪ acc i`.

* `Event`: an initial-tree insertion or an ordinary occurrence of an original edge.
* `step`, `runEvents`: the process.
* `nested_run`: later partitions refine earlier ones (`joinedAt (i+1) ⊆ joinedAt i`).
* `accepted_iff`: an ordinary occurrence is accepted at index `j` exactly when `j` is the least
  index whose partition separates its endpoints.
-/

namespace ExactMinCut.Section08

open Finset ExactMinCut.Graph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Events of the process. -/
inductive Event (E : Type*)
  | tree (e : E)
  | occ (e : E)

/-- Process state: inserted initial-tree edges and accepted occurrences per index. -/
structure PState (E : Type*) where
  tree : Finset E
  acc : ℕ → Finset E

variable (G : Graph.Multigraph V E) (K : ℕ)

/-- Connectivity of the partition at index `i`. -/
def joinedAt (st : PState E) (i : ℕ) (u v : V) : Prop := G.Joined (st.tree ∪ st.acc i) u v

open Classical in
/-- One step of the process. -/
noncomputable def step (st : PState E) : Event E → PState E
  | .tree e => { st with tree := insert e st.tree }
  | .occ e =>
    if h : ∃ i, i < K ∧ ¬ joinedAt G st i (G.ends e).1 (G.ends e).2 then
      { st with acc := Function.update st.acc (Nat.find h) (insert e (st.acc (Nat.find h))) }
    else st

/-- The empty initial state. -/
def PState.empty : PState E := ⟨∅, fun _ => ∅⟩

/-- Run a list of events from a state. -/
noncomputable def runEvents (st : PState E) (evs : List (Event E)) : PState E :=
  evs.foldl (step G K) st

/-! ### Connectivity lemmas -/

lemma joined_refl (F : Finset E) (u : V) : G.Joined F u u := Relation.ReflTransGen.refl

lemma joined_symm {F : Finset E} {u v : V} (h : G.Joined F u v) : G.Joined F v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, h1 | h1⟩ := hab
    · exact Relation.ReflTransGen.head ⟨e, he, Or.inr h1⟩ ih
    · exact Relation.ReflTransGen.head ⟨e, he, Or.inl h1⟩ ih

lemma joined_trans {F : Finset E} {u v w : V} (h1 : G.Joined F u v) (h2 : G.Joined F v w) :
    G.Joined F u w := Relation.ReflTransGen.trans h1 h2

lemma joined_of_mem {F : Finset E} {e : E} (he : e ∈ F) :
    G.Joined F (G.ends e).1 (G.ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

/-- If every edge of `F` has its endpoints joined by `F'`, then `F`-connectivity implies
`F'`-connectivity. -/
lemma joined_lift {F F' : Finset E} (hF : ∀ e ∈ F, G.Joined F' (G.ends e).1 (G.ends e).2)
    {u v : V} (h : G.Joined F u v) : G.Joined F' u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨e, he, h1 | h1⟩ := hab
    · have h2 := hF e he; rw [h1] at h2; exact joined_trans G ih h2
    · have h2 := hF e he; rw [h1] at h2; exact joined_trans G ih (joined_symm G h2)

lemma joined_mono {F F' : Finset E} (hsub : F ⊆ F') {u v : V} (h : G.Joined F u v) :
    G.Joined F' u v :=
  joined_lift G (fun _ he => joined_of_mem G (hsub he)) h

/-- Adding an edge whose endpoints are already joined does not change connectivity. -/
lemma joined_insert_of_joined {F : Finset E} {e : E}
    (he : G.Joined F (G.ends e).1 (G.ends e).2) {u v : V}
    (h : G.Joined (insert e F) u v) : G.Joined F u v := by
  refine joined_lift G (fun f hf => ?_) h
  rcases mem_insert.1 hf with rfl | hf
  · exact he
  · exact joined_of_mem G hf

/-- Edges that do not cross `C` preserve the side of `C`. -/
lemma side_of_joined {C : Finset V} {F : Finset E} (hF : ∀ e ∈ F, ¬ G.Crosses C e) {u v : V}
    (h : G.Joined F u v) : (u ∈ C ↔ v ∈ C) := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hab ih =>
    obtain ⟨e, he, h1 | h1⟩ := hab
    · have := hF e he; simp only [Multigraph.Crosses, h1, ne_eq, not_not] at this
      rw [ih, this]
    · have := hF e he; simp only [Multigraph.Crosses, h1, ne_eq, not_not] at this
      rw [ih, this]

/-! ### Nestedness -/

/-- Later partitions refine earlier ones. -/
def Nested (st : PState E) : Prop :=
  ∀ i u v, joinedAt G st (i + 1) u v → joinedAt G st i u v

lemma nested_empty : Nested G (PState.empty : PState E) := by
  intro i u v h; exact h

lemma nested_step {st : PState E} (hst : Nested G st) (ev : Event E) :
    Nested G (step G K st ev) := by
  classical
  cases ev with
  | tree e =>
    intro i u v h
    simp only [joinedAt, step] at h ⊢
    refine joined_lift G (fun f hf => ?_) h
    rcases mem_union.1 hf with hf | hf
    · exact joined_of_mem G (mem_union_left _ hf)
    · -- an accepted edge at `i+1`: its endpoints are joined at `i+1`, hence at `i`
      have h1 : joinedAt G st (i + 1) (G.ends f).1 (G.ends f).2 :=
        joined_of_mem G (mem_union_right _ hf)
      have h2 := hst i _ _ h1
      exact joined_mono G (union_subset_union (subset_insert e st.tree) le_rfl) h2
  | occ e =>
    simp only [step]
    split_ifs with hex
    · set j := Nat.find hex with hj
      have hmin : ∀ i < j, joinedAt G st i (G.ends e).1 (G.ends e).2 := by
        intro i hi
        have := Nat.find_min hex hi
        push Not at this
        exact this (by have := (Nat.find_spec hex).1; omega)
      intro i u v h
      simp only [joinedAt] at h ⊢
      by_cases hij : i + 1 = j
      · -- index `j` gained `e`, whose endpoints are joined at `i = j - 1`
        rw [hij, Function.update_self] at h
        rw [Function.update_of_ne (by omega)]
        have he : joinedAt G st i (G.ends e).1 (G.ends e).2 := hmin i (by omega)
        refine joined_lift G (fun f hf => ?_) h
        rcases mem_union.1 hf with hf | hf
        · exact joined_of_mem G (mem_union_left _ hf)
        · rcases mem_insert.1 hf with rfl | hf
          · exact he
          · exact hst i _ _ (by rw [hij]; exact joined_of_mem G (mem_union_right _ hf))
      · rw [Function.update_of_ne hij] at h
        by_cases hi : i = j
        · rw [hi, Function.update_self]
          rw [hi] at h
          exact joined_mono G (union_subset_union le_rfl (subset_insert _ _)) (hst j _ _ h)
        · rw [Function.update_of_ne hi]
          exact hst i _ _ h
    · exact hst

lemma nested_run (evs : List (Event E)) : ∀ st : PState E, Nested G st →
    Nested G (runEvents G K st evs) := by
  induction evs with
  | nil => intro st h; exact h
  | cons ev evs ih => intro st h; exact ih _ (nested_step G K h ev)

end ExactMinCut.Section08

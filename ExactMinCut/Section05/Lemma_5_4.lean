import Mathlib
import ExactMinCut.Graph.TreePathSystem

/-!
# Lemma 5.4 (bridges and two-edge cuts of the contracted tree)

Paper reference: §5.2, construction of `Q` and Lemma 5.4 with its proof.

**Setting.** `samp` is the sampled set of original edges. `π : V → W` maps each vertex to its
connected component in the sampled graph (`hπ : π u = π w ↔ u, w joined by sampled edges`). The
multigraph `Q` has the components as vertices and the tree edges as edges (with their identities);
the tree edge `v` joins `π v` and `π (parent v)`. Loops are kept: a loop never lies in any cut
boundary, so this changes no bridge or two-edge cut ("discarded loops understood as nonbridges").

For a tree edge `e`, `Σ(e) = samp ∩ F_e` is the set of sampled edges whose paths contain `e`.

* A *bridge* of `Q` is an edge forming a cut boundary by itself; a *two-edge cut* is a pair of
  edges forming a cut boundary.

**Statement.**
1. `Σ(e) = ∅` iff the image of `e` in `Q` is a bridge.
2. For `e ≠ f`: `Σ(e) = Σ(f) ≠ ∅` iff `{e, f}` is a two-edge cut of `Q` containing no bridge.
-/

namespace ExactMinCut.Section05

open Finset Classical ExactMinCut.Graph

noncomputable section

variable {V α W : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] [Fintype W]
  [DecidableEq W]

variable (G : Multigraph V α) (T : RootedTree V)

/-- `Σ(e) = S ∩ F_e`: sampled edges whose tree paths contain `e`. -/
def sigma (samp : Finset α) (e : T.TEdge) : Finset α := samp.filter fun a => e ∈ treePath G T a

/-- The contracted tree `Q` (unit capacities; edges are the tree edges). -/
def contractedTree (π : V → W) : Multigraph W T.TEdge where
  ends v := (π v.1, π (T.parent v.1))
  cap _ := 1
  cap_nonneg _ := zero_le_one

/-- `e` is a bridge of the multigraph `H`: it alone forms the boundary of a vertex set. -/
def IsBridge {U F : Type*} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
    (H : Multigraph U F) (e : F) : Prop := ∃ X : Finset U, H.boundary X = {e}

/-- `{e, f}` is a two-edge cut of `H`. -/
def IsTwoCut {U F : Type*} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
    (H : Multigraph U F) (e f : F) : Prop := ∃ X : Finset U, H.boundary X = {e, f}

/-- Preimage of a set of components. -/
def pre (π : V → W) (X : Finset W) : Finset V := univ.filter fun v => π v ∈ X

lemma boundary_contractedTree (π : V → W) (X : Finset W) :
    (contractedTree T π).boundary X = treeBoundary T (pre π X) := by
  ext v
  rw [mem_treeBoundary, Multigraph.boundary, mem_filter]
  simp only [mem_univ, true_and, Multigraph.Crosses, contractedTree, pre, mem_filter, ne_eq,
    eq_iff_iff]

variable {G T}

/-- Vertices joined by edges of `F` lie on the same side of any set not crossed by `F`. -/
lemma joined_same_side {F : Finset α} {S : Finset V} (hS : ∀ a ∈ F, ¬G.Crosses S a) {u w : V}
    (h : G.Joined F u w) : (u ∈ S ↔ w ∈ S) := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih =>
    obtain ⟨a, ha, hends⟩ := hstep
    have := hS a ha
    simp only [Multigraph.Crosses, ne_eq, not_not, eq_iff_iff] at this
    rcases hends with h | h <;> rw [h] at this <;> simp only at this
    · exact ih.trans this
    · exact ih.trans this.symm

lemma not_crossed_iff_shoreOf (samp : Finset α) (S : Finset V) :
    (∀ a ∈ samp, ¬G.Crosses S a) ↔
      ∀ a ∈ samp, ¬G.Crosses (shoreOf T (treeBoundary T S)) a := by
  constructor <;> intro h a ha
  · rw [← crosses_iff_shoreOf]; exact h a ha
  · rw [crosses_iff_shoreOf]; exact h a ha

/-- `Σ(e) = Σ(f)` iff no sampled edge crosses the cut with tree boundary `{e, f}`. -/
lemma sigma_eq_iff (samp : Finset α) (e f : T.TEdge) :
    sigma G T samp e = sigma G T samp f ↔ ∀ a ∈ samp, ¬G.Crosses (T.sub2 e f) a := by
  constructor
  · intro h a ha hc
    rw [crosses_sub2] at hc
    apply hc
    constructor
    · intro he
      have : a ∈ sigma G T samp f := h ▸ (mem_filter.2 ⟨ha, he⟩)
      exact (mem_filter.1 this).2
    · intro hf
      have : a ∈ sigma G T samp e := h.symm ▸ (mem_filter.2 ⟨ha, hf⟩)
      exact (mem_filter.1 this).2
  · intro h
    ext a
    simp only [sigma, mem_filter]
    constructor
    · rintro ⟨ha, he⟩
      have := h a ha
      rw [crosses_sub2, not_not] at this
      exact ⟨ha, this.1 he⟩
    · rintro ⟨ha, hf⟩
      have := h a ha
      rw [crosses_sub2, not_not] at this
      exact ⟨ha, this.2 hf⟩

variable (π : V → W) (samp : Finset α) (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w)
include hπ

/-- Preimages of component sets are not crossed by sampled edges. -/
lemma pre_not_crossed (X : Finset W) : ∀ a ∈ samp, ¬G.Crosses (pre π X) a := by
  intro a ha
  have hj : G.Joined samp (G.ends a).1 (G.ends a).2 :=
    Relation.ReflTransGen.single ⟨a, ha, Or.inl rfl⟩
  have heq := (hπ _ _).2 hj
  simp [Multigraph.Crosses, pre, heq]

/-- A vertex set not crossed by sampled edges is the preimage of its image. -/
lemma pre_image_of_not_crossed {S : Finset V} (hS : ∀ a ∈ samp, ¬G.Crosses S a) :
    pre π (S.image π) = S := by
  ext v
  simp only [pre, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨u, hu, huv⟩
    exact (joined_same_side hS ((hπ u v).1 huv)).1 hu
  · intro hv; exact ⟨v, hv, rfl⟩

/-- A set of tree edges `B` is a cut boundary of `Q` iff some vertex set with tree boundary `B` is
not crossed by sampled edges. -/
lemma boundary_iff (B : Finset T.TEdge) :
    (∃ X, (contractedTree T π).boundary X = B) ↔
      ∃ S : Finset V, treeBoundary T S = B ∧ ∀ a ∈ samp, ¬G.Crosses S a := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨pre π X, by rw [← hX, boundary_contractedTree], pre_not_crossed π samp hπ X⟩
  · rintro ⟨S, hSB, hS⟩
    refine ⟨S.image π, ?_⟩
    rw [boundary_contractedTree, pre_image_of_not_crossed π samp hπ hS, hSB]

/-- **Lemma 5.4, first assertion.** `Σ(e) = ∅` iff `e` is a bridge of `Q`. -/
theorem lemma_5_4_bridge (e : T.TEdge) :
    IsBridge (contractedTree T π) e ↔ sigma G T samp e = ∅ := by
  unfold IsBridge
  rw [boundary_iff π samp hπ {e}]
  have key : (∀ a ∈ samp, ¬G.Crosses (T.sub e) a) ↔ sigma G T samp e = ∅ := by
    rw [sigma, filter_eq_empty_iff]
    exact forall₂_congr fun a _ => by rw [crosses_sub]
  constructor
  · rintro ⟨S, hSB, hS⟩
    rw [not_crossed_iff_shoreOf, hSB, shoreOf_singleton] at hS
    exact key.1 hS
  · intro h
    exact ⟨T.sub e, treeBoundary_sub T e, key.2 h⟩

/-- **Lemma 5.4, second assertion.** Two distinct tree edges have the same nonempty set `Σ` iff
they form a two-edge cut of `Q` containing no bridge. -/
theorem lemma_5_4_twoCut {e f : T.TEdge} (hef : e ≠ f) :
    (sigma G T samp e = sigma G T samp f ∧ sigma G T samp e ≠ ∅) ↔
      (IsTwoCut (contractedTree T π) e f ∧ ¬IsBridge (contractedTree T π) e ∧
        ¬IsBridge (contractedTree T π) f) := by
  rw [lemma_5_4_bridge π samp hπ e, lemma_5_4_bridge π samp hπ f]
  have htwo : IsTwoCut (contractedTree T π) e f ↔ sigma G T samp e = sigma G T samp f := by
    unfold IsTwoCut
    rw [boundary_iff π samp hπ {e, f}, sigma_eq_iff]
    constructor
    · rintro ⟨S, hSB, hS⟩
      rw [not_crossed_iff_shoreOf, hSB, shoreOf_pair T hef] at hS
      exact hS
    · intro h
      exact ⟨T.sub2 e f, treeBoundary_sub2 T hef, h⟩
  rw [htwo]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, h1 ▸ h2⟩
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩

end

end ExactMinCut.Section05

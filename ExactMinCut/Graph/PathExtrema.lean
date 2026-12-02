import Mathlib
import ExactMinCut.Graph.KKT
import ExactMinCut.Graph.LCA

/-!
# Tree-path extrema (mathematics behind Lemma 7.2 and the KKT light-edge test)

Paper reference: §7, Lemma 7.2 ("apply the linear offline tree-path extremum algorithm … Ties are
broken consistently by tree-edge identifiers, so each answer includes an attaining edge"), and the
`F`-light test of the Karger–Klein–Tarjan algorithm.

**Rooted trees** (edges are non-root vertices `g`, standing for `g — parent g`; weights take values in
a linear order with top, so the minimum over no edges is `⊤`):

* `pathEdges u w` (the endpoint path) and `vert x a` (the vertical segment from `x` up to its
  ancestor `a`).
* `pathEdges_eq_union`, `pathMin_eq`: the path of `u, w` is the disjoint union of the vertical
  segments from `u` and from `w` up to `lca u w`, so the path minimum is the minimum of the two
  vertical minima.
* `vert_self`, `vertMin_step`: `minUp(a, a) = ⊤` and `minUp(x, a) = min(w x, minUp(parent x, a))`.
* `vert_trans`, `vertMin_trans`: vertical segments split at an intermediate ancestor.

**Light-edge test** (`Multigraph` forests, maximum-spanning conventions of `Graph/KKT.lean`):

* `mem_lightFor_iff`: for a forest `F`, an edge `e ∈ X` is `F`-light iff its endpoints are not
  joined by `F`, or some edge of the `F`-path of its endpoints has weight `≤ w e`.

**Attaining edge** (`exists_argmin_tiebreak`): every nonempty set of edges has a unique edge of
minimum weight with the least identifier among those of minimum weight.
-/

namespace ExactMinCut.Graph

open Finset Classical

noncomputable section

namespace RootedTree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V)

/-- The tree edges on the endpoint path of `u, w`. -/
def pathEdges (u w : V) : Finset T.TEdge := univ.filter fun g => ¬(T.Anc u g ↔ T.Anc w g)

/-- The vertical segment from `x` up to its ancestor `a`: edges `g` on the root path of `x`
strictly below `a`. -/
def vert (x a : V) : Finset T.TEdge := univ.filter fun g => T.Anc x g ∧ ¬T.Anc a g

lemma mem_pathEdges {u w : V} {g : T.TEdge} :
    g ∈ T.pathEdges u w ↔ ¬(T.Anc u g ↔ T.Anc w g) := by
  unfold pathEdges; rw [mem_filter]; simp

lemma mem_vert {x a : V} {g : T.TEdge} : g ∈ T.vert x a ↔ T.Anc x g ∧ ¬T.Anc a g := by
  unfold vert; rw [mem_filter]; simp

/-- **The path splits at the least common ancestor.** -/
theorem pathEdges_eq_union (u w : V) :
    T.pathEdges u w = T.vert u (T.lca u w) ∪ T.vert w (T.lca u w) := by
  ext g
  simp only [mem_union, mem_pathEdges, mem_vert, T.lca_anc_iff]
  tauto

/-- The two vertical segments are disjoint. -/
theorem vert_lca_disjoint (u w : V) :
    Disjoint (T.vert u (T.lca u w)) (T.vert w (T.lca u w)) := by
  rw [disjoint_left]
  intro g h1 h2
  rw [mem_vert, T.lca_anc_iff] at h1 h2
  exact h1.2 ⟨h1.1, h2.1⟩

variable {β : Type*} [LinearOrder β] [OrderTop β] (wt : T.TEdge → β)

/-- **Path minimum = minimum of the two vertical minima up to the LCA.** -/
theorem pathMin_eq (u w : V) :
    (T.pathEdges u w).inf wt =
      (T.vert u (T.lca u w)).inf wt ⊓ (T.vert w (T.lca u w)).inf wt := by
  rw [pathEdges_eq_union, inf_union]

/-- An empty segment. -/
theorem vert_self (a : V) : T.vert a a = ∅ := by
  ext g; rw [mem_vert]; simp

theorem vertMin_self (a : V) : (T.vert a a).inf wt = ⊤ := by
  rw [vert_self, inf_empty]

variable {T}

/-- A strict descendant of an ancestor is not the root. -/
lemma ne_root_of_anc {x a : V} (hxa : T.Anc x a) (hne : x ≠ a) : x ≠ T.root := by
  rintro rfl
  exact hne (T.eq_root_of_anc_root hxa).symm

/-- One step up a vertical segment. -/
theorem vert_step {x a : V} (hxa : T.Anc x a) (hne : x ≠ a) :
    T.vert x a = insert ⟨x, ne_root_of_anc hxa hne⟩ (T.vert (T.parent x) a) := by
  have hx := ne_root_of_anc hxa hne
  ext g
  rw [mem_insert, mem_vert, mem_vert, T.anc_iff_of_ne_root (x := x) (g : V)]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · left; exact Subtype.ext h1
    · right; exact ⟨h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · subst h
      exact ⟨Or.inl rfl, fun haz => hne (T.anc_antisymm hxa haz)⟩
    · exact ⟨Or.inr h1, h2⟩

/-- **The vertical-minimum recursion** `minUp(x, a) = min(w x, minUp(parent x, a))`. -/
theorem vertMin_step {x a : V} (hxa : T.Anc x a) (hne : x ≠ a) :
    (T.vert x a).inf wt =
      wt ⟨x, ne_root_of_anc hxa hne⟩ ⊓ (T.vert (T.parent x) a).inf wt := by
  rw [vert_step hxa hne, inf_insert]

/-- Vertical segments split at an intermediate ancestor. -/
theorem vert_trans {x b a : V} (hxb : T.Anc x b) (hba : T.Anc b a) :
    T.vert x a = T.vert x b ∪ T.vert b a := by
  ext g
  rw [mem_union, mem_vert, mem_vert, mem_vert]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hb : T.Anc b g
    · exact Or.inr ⟨hb, h2⟩
    · exact Or.inl ⟨h1, hb⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, fun h => h2 (T.anc_trans hba h)⟩
    · exact ⟨T.anc_trans hxb h1, h2⟩

theorem vertMin_trans {x b a : V} (hxb : T.Anc x b) (hba : T.Anc b a) :
    (T.vert x a).inf wt = (T.vert x b).inf wt ⊓ (T.vert b a).inf wt := by
  rw [vert_trans hxb hba, inf_union]

end RootedTree

/-! ### The light-edge test -/

section Light

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Multigraph V E}

/-- **The `F`-light test via the `F`-path.** For a forest `F`, an edge `e ∈ X` is `F`-light iff its
endpoints are not joined by `F`, or some edge on their `F`-path has weight at most `w e` (i.e. `w e`
is at least the path minimum). -/
theorem mem_lightFor_iff {F X : Finset E} (hF : G.IsForest F) {w : E → ℝ} {e : E} :
    e ∈ lightFor G F X w ↔ e ∈ X ∧
      (¬G.Joined F (G.ends e).1 (G.ends e).2 ∨
        ∃ f ∈ pathSet (G := G) F (G.ends e).1 (G.ends e).2, w f ≤ w e) := by
  unfold lightFor
  rw [mem_filter]
  refine and_congr_right fun _ => ?_
  by_cases hj : G.Joined F (G.ends e).1 (G.ends e).2
  · rw [joined_filter_iff_pathSet hF hj]
    simp only [hj, not_true_eq_false, false_or, not_forall, not_lt, exists_prop]
  · have : ¬G.Joined (F.filter fun f => w e < w f) (G.ends e).1 (G.ends e).2 :=
      fun h => hj (Section08.joined_mono G (filter_subset _ _) h)
    simp only [this, hj, not_false_eq_true, true_or]

end Light

/-! ### Attaining edges with identifier tie-breaking -/

/-- **An attaining edge, unique under identifier tie-breaking.** In a nonempty finite set `s`,
there is exactly one element of minimum weight whose identifier is least among the elements of
minimum weight. -/
theorem exists_argmin_tiebreak {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ)
    (id : ι → ℕ) (hid : Function.Injective id) :
    ∃ g ∈ s, w g = s.inf' hs w ∧ (∀ g' ∈ s, w g' = w g → id g ≤ id g') ∧
      ∀ g' ∈ s, w g' = w g → (∀ g'' ∈ s, w g'' = w g → id g' ≤ id g'') → g' = g := by
  set m := s.inf' hs w
  set s' := s.filter fun g => w g = m
  have hs' : s'.Nonempty := by
    obtain ⟨g, hg, hgm⟩ := exists_mem_eq_inf' hs w
    exact ⟨g, mem_filter.2 ⟨hg, hgm.symm⟩⟩
  obtain ⟨g, hg, hmin⟩ := exists_min_image s' id hs'
  obtain ⟨hgs, hgm⟩ := mem_filter.1 hg
  refine ⟨g, hgs, hgm, fun g' hg' hw => hmin g' (mem_filter.2 ⟨hg', hw.trans hgm⟩), ?_⟩
  intro g' hg' hw hle
  apply hid
  exact le_antisymm (hle g hgs rfl) (hmin g' (mem_filter.2 ⟨hg', hw.trans hgm⟩))

end

end ExactMinCut.Graph

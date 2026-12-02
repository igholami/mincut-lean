import Mathlib
import ExactMinCut.Graph.RootedTree
import ExactMinCut.Graph.Multigraph
import ExactMinCut.Section05.PairCapacity

/-!
# The path system of a rooted spanning tree, and two-respecting cuts

Paper reference: §5 (opening paragraph and §5.1): for a rooted spanning tree `T` of `G`, `P(a)` is
the tree path between the endpoints of `a`, `F_e = {a : e ∈ P(a)}` is the original boundary of the
one-respecting cut below `e`, and the cut whose tree boundary is `{e,f}` has original boundary
`F_e Δ F_f`.

Tree edges are the non-root vertices (`TEdge`). For an original edge `a = uw`, a tree edge `e`
lies on `P(a)` iff `e` is an ancestor-or-self of exactly one of `u, w`; the connecting path of two
tree edges `e, f` consists of `e`, `f` and the edges that are ancestors-or-self of exactly one of
them.

* `treePathSystem G T`: the `PathSystem` of §5.1; its axioms are proved from the chain property of
  ancestors.
* `F_eq_boundary`, `A_eq_cutCap`, `D_eq_cutCap`: `A(e)` and `D(e,f)` are actual cut capacities in
  `G` (of the subtree below `e`, and of the symmetric difference of two subtrees).
* `mem_iff_parity`: membership in any vertex set `S` is determined by the parity of crossed tree edges on the
  root path.
* `two_respecting`: every cut crossed by at most two tree edges has capacity `A(e)` or `D(e,f)`
  (`e ≠ f`); with `minCut_le` this is the correctness of reading off the minimum over one- and
  two-respecting values (§5, Theorem 5.1 statement).
-/

namespace ExactMinCut.Graph

open Finset Classical

noncomputable section

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

namespace RootedTree

variable (T : RootedTree V)

/-- Tree edges: non-root vertices `v`, standing for the edge `v — parent v`. -/
abbrev TEdge := {v : V // v ≠ T.root}

/-- The vertices below `e` (the subtree of `e`): the one-respecting shore of `e`. -/
def sub (e : V) : Finset V := univ.filter fun x => T.Anc x e

/-- The shore whose tree boundary is `{e, f}`: vertices below exactly one of `e`, `f`. -/
def sub2 (e f : V) : Finset V := univ.filter fun x => ¬(T.Anc x e ↔ T.Anc x f)

/-! ### Propositional core: the chain property suffices -/

section Core

variable {R : V → V → Prop}

lemma core_quarter (htrans : ∀ x y z, R x y → R y z → R x z)
    (hchain : ∀ x y z, R x y → R x z → R y z ∨ R z y) {u w e f g : V}
    (heg : R e g) (hfg : ¬R f g) (hue : R u e) (_hwe : ¬R w e) (hf : ¬(R u f ↔ R w f)) :
    R u g ∧ ¬R w g := by
  have hug : R u g := htrans u e g hue heg
  refine ⟨hug, fun hwg => ?_⟩
  by_cases huf : R u f
  · have hwf : ¬R w f := fun h => hf ⟨fun _ => h, fun _ => huf⟩
    rcases hchain u f g huf hug with h | h
    · exact hfg h
    · exact hwf (htrans w g f hwg h)
  · have hwf : R w f := by by_contra h; exact hf ⟨fun h' => absurd h' huf, fun h' => absurd h' h⟩
    rcases hchain w f g hwf hwg with h | h
    · exact hfg h
    · exact huf (htrans u g f hug h)

lemma core_half (htrans : ∀ x y z, R x y → R y z → R x z)
    (hchain : ∀ x y z, R x y → R x z → R y z ∨ R z y) {u w e f g : V}
    (heg : R e g) (hfg : ¬R f g) (he : ¬(R u e ↔ R w e)) (hf : ¬(R u f ↔ R w f)) :
    ¬(R u g ↔ R w g) := by
  by_cases hue : R u e
  · have hwe : ¬R w e := fun h => he ⟨fun _ => h, fun _ => hue⟩
    obtain ⟨h1, h2⟩ := core_quarter htrans hchain heg hfg hue hwe hf
    exact fun h => h2 (h.1 h1)
  · have hwe : R w e := by by_contra h; exact he ⟨fun h' => absurd h' hue, fun h' => absurd h' h⟩
    obtain ⟨h1, h2⟩ := core_quarter htrans hchain heg hfg hwe hue (fun h => hf h.symm)
    exact fun h => h2 (h.2 h1)

/-- Convexity of tree paths: an interior edge of the connecting path of `e, f` lies on every
endpoint path containing both `e` and `f`. -/
lemma core_between_sub (htrans : ∀ x y z, R x y → R y z → R x z)
    (hchain : ∀ x y z, R x y → R x z → R y z ∨ R z y) (u w e f g : V)
    (hg : ¬(R e g ↔ R f g)) (he : ¬(R u e ↔ R w e)) (hf : ¬(R u f ↔ R w f)) :
    ¬(R u g ↔ R w g) := by
  by_cases heg : R e g
  · have hfg : ¬R f g := fun h => hg ⟨fun _ => h, fun _ => heg⟩
    exact core_half htrans hchain heg hfg he hf
  · have hfg : R f g := by by_contra h; exact hg ⟨fun h' => absurd h' heg, fun h' => absurd h' h⟩
    exact core_half htrans hchain hfg heg hf he

/-- Elements of the connecting path of `e, g` (for interior `g` of `e, f`) lie on that of `e, f`. -/
lemma core_conn_sub (htrans : ∀ x y z, R x y → R y z → R x z)
    (hchain : ∀ x y z, R x y → R x z → R y z ∨ R z y) (e f g x : V)
    (hg : ¬(R e g ↔ R f g)) (hx : ¬(R e x ↔ R g x)) : ¬(R e x ↔ R f x) := by
  by_cases heg : R e g
  · have hfg : ¬R f g := fun h => hg ⟨fun _ => h, fun _ => heg⟩
    by_cases hex : R e x
    · have hgx : ¬R g x := fun h => hx ⟨fun _ => h, fun _ => hex⟩
      have hxg : R x g := (hchain e x g hex heg).resolve_right hgx
      exact fun h => hfg (htrans f x g (h.1 hex) hxg)
    · have hgx : R g x := by
        by_contra h; exact hx ⟨fun h' => absurd h' hex, fun h' => absurd h' h⟩
      exact absurd (htrans e g x heg hgx) hex
  · have hfg : R f g := by by_contra h; exact hg ⟨fun h' => absurd h' heg, fun h' => absurd h' h⟩
    by_cases hex : R e x
    · have hgx : ¬R g x := fun h => hx ⟨fun _ => h, fun _ => hex⟩
      intro h
      have hfx := h.1 hex
      rcases hchain f x g hfx hfg with h' | h'
      · exact heg (htrans e x g hex h')
      · exact hgx h'
    · have hgx : R g x := by
        by_contra h; exact hx ⟨fun h' => absurd h' hex, fun h' => absurd h' h⟩
      exact fun h => hex (h.2 (htrans f g x hfg hgx))

lemma core_not_conn (htrans : ∀ x y z, R x y → R y z → R x z)
    (hchain : ∀ x y z, R x y → R x z → R y z ∨ R z y)
    (hanti : ∀ x y, R x y → R y x → x = y) (e f g : V)
    (hg : ¬(R e g ↔ R f g)) (hgf : g ≠ f) : (R e f ↔ R g f) := by
  by_cases heg : R e g
  · have hfg : ¬R f g := fun h => hg ⟨fun _ => h, fun _ => heg⟩
    exact ⟨fun h => (hchain e g f heg h).resolve_right hfg, fun h => htrans e g f heg h⟩
  · have hfg : R f g := by by_contra h; exact hg ⟨fun h' => absurd h' heg, fun h' => absurd h' h⟩
    exact ⟨fun h => absurd (htrans e f g h hfg) heg, fun h => absurd (hanti g f h hfg) hgf⟩

end Core

lemma trans' : ∀ x y z, T.Anc x y → T.Anc y z → T.Anc x z := fun _ _ _ => T.anc_trans
lemma chain' : ∀ x y z, T.Anc x y → T.Anc x z → T.Anc y z ∨ T.Anc z y := fun _ _ _ => T.anc_chain
lemma anti' : ∀ x y, T.Anc x y → T.Anc y x → x = y := fun _ _ => T.anc_antisymm

/-- The tree edges on the connecting path of `e` and `f` (both included). -/
def conn (e f : T.TEdge) : Finset T.TEdge :=
  univ.filter fun g => ¬(T.Anc e g ↔ T.Anc f g) ∨ g = e ∨ g = f

/-- The interior of the connecting path. -/
def between (e f : T.TEdge) : Finset T.TEdge :=
  univ.filter fun g => ¬(T.Anc e g ↔ T.Anc f g) ∧ g ≠ e ∧ g ≠ f

lemma conn_comm (e f : T.TEdge) : T.conn e f = T.conn f e := by
  ext g; simp only [conn, mem_filter, mem_univ, true_and]; tauto

lemma between_comm (e f : T.TEdge) : T.between e f = T.between f e := by
  ext g; simp only [between, mem_filter, mem_univ, true_and]; tauto

lemma conn_ssubset {e f g : T.TEdge} (hg : g ∈ T.between e f) : T.conn e g ⊂ T.conn e f := by
  simp only [between, mem_filter, mem_univ, true_and] at hg
  obtain ⟨hg, hge, hgf⟩ := hg
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨f, ?_, ?_⟩
    · simp [conn]
    · simp only [conn, mem_filter, mem_univ, true_and, not_or]
      refine ⟨?_, ?_, ?_⟩
      · rw [not_not]; exact core_not_conn T.trans' T.chain' T.anti' e f g hg (by
          intro h; exact hgf (Subtype.ext h))
      · rintro rfl; exact hg Iff.rfl
      · exact fun h => hgf h.symm
  · intro x hx
    simp only [conn, mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with hx | rfl | rfl
    · exact Or.inl (core_conn_sub T.trans' T.chain' e f g x hg hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hg

end RootedTree

open ExactMinCut.Graph.RootedTree

variable (G : Multigraph V α) (T : RootedTree V)

/-- The endpoint path `P(a)` of an original edge: tree edges below exactly one endpoint. -/
def treePath (a : α) : Finset T.TEdge :=
  univ.filter fun e => ¬(T.Anc (G.ends a).1 e ↔ T.Anc (G.ends a).2 e)

/-- **The path system of a rooted spanning tree** (§5.1), with all original edges. -/
def treePathSystem : Section05.PathSystem α T.TEdge where
  orig := univ
  c := G.cap
  c_nonneg := G.cap_nonneg
  path := treePath G T
  between := T.between
  len e f := (T.conn e f).card
  between_sub e f g hg a he hf := by
    simp only [treePath, RootedTree.between, mem_filter, mem_univ, true_and] at *
    exact core_between_sub T.trans' T.chain' _ _ e f g hg.1 he hf
  between_ne_left e f g hg := by
    simp only [RootedTree.between, mem_filter, mem_univ, true_and] at hg; exact hg.2.1
  between_ne_right e f g hg := by
    simp only [RootedTree.between, mem_filter, mem_univ, true_and] at hg; exact hg.2.2
  len_lt_left e f g hg := card_lt_card (T.conn_ssubset hg)
  len_lt_right e f g hg := by
    rw [T.conn_comm g f, T.conn_comm e f]
    rw [T.between_comm] at hg
    exact card_lt_card (T.conn_ssubset hg)

lemma mem_treePath_iff (a : α) (e : T.TEdge) :
    e ∈ treePath G T a ↔ G.Crosses (T.sub e) a := by
  simp [treePath, Multigraph.Crosses, RootedTree.sub]

/-- `F_e` is the edge boundary of the subtree below `e`. -/
lemma F_eq_boundary (e : T.TEdge) :
    (treePathSystem G T).F e = G.boundary (T.sub e) := by
  ext a
  rw [Section05.PathSystem.F, Multigraph.boundary, mem_filter, mem_filter]
  exact ⟨fun h => ⟨mem_univ _, (mem_treePath_iff G T a e).1 h.2⟩,
    fun h => ⟨mem_univ _, (mem_treePath_iff G T a e).2 h.2⟩⟩

/-- `A(e)` is the capacity of the one-respecting cut below `e`. -/
lemma A_eq_cutCap (e : T.TEdge) : (treePathSystem G T).A e = G.cutCap (T.sub e) := by
  simp only [Section05.PathSystem.A, F_eq_boundary]
  rfl

/-- The original boundary of the shore `sub2 e f` is `F_e Δ F_f`. -/
lemma boundary_sub2 (e f : T.TEdge) :
    G.boundary (T.sub2 e f) =
      ((treePathSystem G T).F e \ (treePathSystem G T).F f) ∪
        ((treePathSystem G T).F f \ (treePathSystem G T).F e) := by
  rw [F_eq_boundary, F_eq_boundary]
  ext a
  simp only [Multigraph.boundary, Multigraph.Crosses, RootedTree.sub, RootedTree.sub2,
    mem_filter, mem_univ, true_and, mem_union, mem_sdiff, ne_eq, eq_iff_iff]
  tauto

/-- **Equation (1) for actual cuts:** `D(e,f)` is the capacity of the cut with tree boundary
`{e,f}`. -/
lemma D_eq_cutCap (e f : T.TEdge) :
    (treePathSystem G T).D e f = G.cutCap (T.sub2 e f) := by
  rw [Section05.PathSystem.D_eq_symmDiff, Multigraph.cutCap, boundary_sub2]
  rfl

/-! ### Two-respecting cuts -/

/-- The tree edges crossing `S` (the tree need not be a subgraph of `G`, §5). -/
def treeBoundary (S : Finset V) : Finset T.TEdge :=
  univ.filter fun v => ¬(v.1 ∈ S ↔ T.parent v.1 ∈ S)

lemma mem_treeBoundary (S : Finset V) (v : T.TEdge) :
    v ∈ treeBoundary T S ↔ ¬(v.1 ∈ S ↔ T.parent v.1 ∈ S) := by
  simp [treeBoundary]

/-- The tree edges of `B` lying on the root path of `x`. -/
def onRootPath (B : Finset T.TEdge) (x : V) : Finset T.TEdge := B.filter fun v => T.Anc x v

lemma onRootPath_root (B : Finset T.TEdge) : onRootPath T B T.root = ∅ := by
  ext v
  simp only [onRootPath, mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ h
  exact v.2 (T.eq_root_of_anc_root h)

lemma card_onRootPath_step (B : Finset T.TEdge) {x : V} (hx : x ≠ T.root) :
    (onRootPath T B x).card =
      (onRootPath T B (T.parent x)).card + if (⟨x, hx⟩ : T.TEdge) ∈ B then 1 else 0 := by
  have hnot : (⟨x, hx⟩ : T.TEdge) ∉ onRootPath T B (T.parent x) := by
    simp only [onRootPath, mem_filter, not_and]
    intro _; exact T.not_anc_parent_self hx
  split_ifs with hB
  · have : onRootPath T B x = insert ⟨x, hx⟩ (onRootPath T B (T.parent x)) := by
      ext v
      simp only [onRootPath, mem_filter, mem_insert]
      rw [T.anc_iff_of_ne_root]
      constructor
      · rintro ⟨hv, rfl | h⟩
        · left; rfl
        · right; exact ⟨hv, h⟩
      · rintro (rfl | ⟨hv, h⟩)
        · exact ⟨hB, Or.inl rfl⟩
        · exact ⟨hv, Or.inr h⟩
    rw [this, card_insert_of_notMem hnot]
  · have : onRootPath T B x = onRootPath T B (T.parent x) := by
      ext v
      simp only [onRootPath, mem_filter]
      rw [T.anc_iff_of_ne_root]
      constructor
      · rintro ⟨hv, h | h⟩
        · exact absurd (show v = ⟨x, hx⟩ from Subtype.ext h) (by rintro rfl; exact hB hv)
        · exact ⟨hv, h⟩
      · rintro ⟨hv, h⟩; exact ⟨hv, Or.inr h⟩
    rw [this]; simp

/-- **Parity of crossings.** For every vertex set `S` and vertex `x`, `x ∈ S` iff `root ∈ S` agrees with the parity of the crossed tree edges on the root path
of `x`. -/
theorem mem_iff_parity (S : Finset V) (x : V) :
    (x ∈ S ↔ (T.root ∈ S ↔ Even (onRootPath T (treeBoundary T S) x).card)) := by
  suffices ∀ n x, T.depth x = n →
      (x ∈ S ↔ (T.root ∈ S ↔ Even (onRootPath T (treeBoundary T S) x).card)) from
    this _ x rfl
  have hroot : (T.root ∈ S ↔ (T.root ∈ S ↔ Even (onRootPath T (treeBoundary T S)
      T.root).card)) := by rw [onRootPath_root]; simp
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [T.eq_root_of_depth_zero hx]; exact hroot
  | succ n ih =>
    intro x hx
    by_cases hxr : x = T.root
    · subst hxr; exact hroot
    have hp : T.depth (T.parent x) = n := by have := T.depth_parent x hxr; omega
    have ihp := ih (T.parent x) hp
    rw [card_onRootPath_step T _ hxr]
    have hcross : (⟨x, hxr⟩ : T.TEdge) ∈ treeBoundary T S ↔
        ¬(x ∈ S ↔ T.parent x ∈ S) := by
      exact mem_treeBoundary T S _
    generalize (onRootPath T (treeBoundary T S) (T.parent x)).card = c at ihp ⊢
    split_ifs with hB
    · rw [Nat.even_add_one]
      have hc := hcross.1 hB
      by_cases h1 : x ∈ S <;> by_cases h2 : T.parent x ∈ S <;> by_cases h3 : T.root ∈ S <;>
        by_cases h4 : Even c <;> simp_all
    · simp only [add_zero]
      have hc : (x ∈ S ↔ T.parent x ∈ S) := by by_contra h; exact hB (hcross.2 h)
      rw [hc]; exact ihp

lemma treeBoundary_compl (S : Finset V) : treeBoundary T Sᶜ = treeBoundary T S := by
  ext v; rw [mem_treeBoundary, mem_treeBoundary, mem_compl, mem_compl]; tauto

/-- A shore avoiding the root is the set of vertices with an odd number of crossed tree edges on
their root path. -/
lemma mem_iff_odd {S : Finset V} (hr : T.root ∉ S)
    (x : V) : x ∈ S ↔ ¬Even (onRootPath T (treeBoundary T S) x).card := by
  rw [mem_iff_parity T S x]; simp [hr]

lemma card_onRootPath_singleton (e : T.TEdge) (x : V) :
    (onRootPath T {e} x).card = if T.Anc x e then 1 else 0 := by
  simp only [onRootPath, filter_singleton]; split_ifs <;> simp

lemma card_onRootPath_pair {e f : T.TEdge} (hef : e ≠ f) (x : V) :
    (onRootPath T {e, f} x).card = (if T.Anc x e then 1 else 0) + (if T.Anc x f then 1 else 0) := by
  simp only [onRootPath, filter_insert, filter_singleton]
  by_cases he : T.Anc x e <;> by_cases hf : T.Anc x f <;> simp [he, hf, hef]

/-- **Cuts that two-respect the tree.** If at most two tree edges cross the cut `S`, then the capacity of `S` is a one-respecting value `A(e)` or a two-respecting
value `D(e,f)` with `e ≠ f`. -/
theorem two_respecting {S : Finset V}
    (hS : Multigraph.IsCut S) (hB : (treeBoundary T S).card ≤ 2) :
    (∃ e, G.cutCap S = (treePathSystem G T).A e) ∨
      (∃ e f, e ≠ f ∧ G.cutCap S = (treePathSystem G T).D e f) := by
  -- reduce to a shore avoiding the root
  wlog hr : T.root ∉ S generalizing S
  · have h := this hS.compl (by rwa [treeBoundary_compl]) (by simpa using hr)
    rwa [G.cutCap_compl] at h
  have hshore := mem_iff_odd T hr
  set B := treeBoundary T S with hBdef
  have hcases : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exfalso
    rw [card_eq_zero] at h0
    obtain ⟨⟨v, hv⟩, -⟩ := hS
    rw [hshore, h0] at hv
    simp [onRootPath] at hv
  · left
    obtain ⟨e, he⟩ := card_eq_one.1 h1
    refine ⟨e, ?_⟩
    rw [A_eq_cutCap]
    congr 1
    ext x
    rw [hshore, he, card_onRootPath_singleton]
    simp only [RootedTree.sub, mem_filter, mem_univ, true_and]
    split_ifs with h <;> simp [h]
  · right
    obtain ⟨e, f, hef, hB2⟩ := card_eq_two.1 h2
    refine ⟨e, f, hef, ?_⟩
    rw [D_eq_cutCap]
    congr 1
    ext x
    rw [hshore, hB2, card_onRootPath_pair T hef]
    simp only [RootedTree.sub2, mem_filter, mem_univ, true_and]
    by_cases he : T.Anc x e <;> by_cases hf : T.Anc x f <;> simp [he, hf]

lemma isCut_sub (e : T.TEdge) : Multigraph.IsCut (T.sub e) := by
  refine ⟨⟨e, by simp [RootedTree.sub, T.anc_refl]⟩, fun h => ?_⟩
  have : T.root ∈ T.sub e := h ▸ mem_univ _
  simp only [RootedTree.sub, mem_filter, mem_univ, true_and] at this
  exact e.2 (T.eq_root_of_anc_root this)

lemma isCut_sub2 {e f : T.TEdge} (hef : e ≠ f) : Multigraph.IsCut (T.sub2 e f) := by
  refine ⟨?_, fun h => ?_⟩
  · by_cases hfe : T.Anc e f
    · by_cases hef' : T.Anc f e
      · exact absurd (Subtype.ext (T.anc_antisymm hfe hef')) hef
      · exact ⟨f, by simp [RootedTree.sub2, T.anc_refl, hef']⟩
    · exact ⟨e, by simp [RootedTree.sub2, T.anc_refl, hfe]⟩
  · have : T.root ∈ T.sub2 e f := h ▸ mem_univ _
    simp only [RootedTree.sub2, mem_filter, mem_univ, true_and] at this
    apply this
    exact ⟨fun h => absurd (T.eq_root_of_anc_root h) e.2,
      fun h => absurd (T.eq_root_of_anc_root h) f.2⟩

/-- The shore determined by a set of tree edges: vertices with an odd number of them on their root
path. -/
def shoreOf (B : Finset T.TEdge) : Finset V :=
  univ.filter fun x => ¬Even (onRootPath T B x).card

lemma shoreOf_singleton (e : T.TEdge) : shoreOf T {e} = T.sub e := by
  ext x
  simp only [shoreOf, RootedTree.sub, mem_filter, mem_univ, true_and, card_onRootPath_singleton]
  split_ifs with h <;> simp [h]

lemma shoreOf_pair {e f : T.TEdge} (hef : e ≠ f) : shoreOf T {e, f} = T.sub2 e f := by
  ext x
  simp only [shoreOf, RootedTree.sub2, mem_filter, mem_univ, true_and, card_onRootPath_pair T hef]
  by_cases he : T.Anc x e <;> by_cases hf : T.Anc x f <;> simp [he, hf]

/-- Every vertex set is, up to complement, the shore of its tree boundary. -/
lemma eq_shoreOf_or_compl (S : Finset V) :
    S = shoreOf T (treeBoundary T S) ∨ Sᶜ = shoreOf T (treeBoundary T S) := by
  by_cases hr : T.root ∈ S
  · right
    have hr' : T.root ∉ Sᶜ := by simpa using hr
    ext x
    rw [mem_iff_odd T hr' x, treeBoundary_compl]
    simp [shoreOf]
  · left
    ext x
    rw [mem_iff_odd T hr x]
    simp [shoreOf]

/-- An original edge crosses `S` iff it crosses the shore of the tree boundary of `S`. -/
lemma crosses_iff_shoreOf (S : Finset V) (a : α) :
    G.Crosses S a ↔ G.Crosses (shoreOf T (treeBoundary T S)) a := by
  rcases eq_shoreOf_or_compl T S with h | h
  · rw [← h]
  · rw [← h]; simp only [Multigraph.Crosses, mem_compl, ne_eq, eq_iff_iff]; tauto

lemma crosses_sub (e : T.TEdge) (a : α) : G.Crosses (T.sub e) a ↔ e ∈ treePath G T a :=
  (mem_treePath_iff G T a e).symm

lemma crosses_sub2 (e f : T.TEdge) (a : α) :
    G.Crosses (T.sub2 e f) a ↔ ¬(e ∈ treePath G T a ↔ f ∈ treePath G T a) := by
  rw [mem_treePath_iff, mem_treePath_iff]
  simp only [Multigraph.Crosses, RootedTree.sub, RootedTree.sub2, mem_filter, mem_univ, true_and,
    ne_eq, eq_iff_iff]
  tauto

lemma treeBoundary_sub (e : T.TEdge) : treeBoundary T (T.sub e) = {e} := by
  ext v
  rw [mem_treeBoundary, mem_singleton]
  simp only [RootedTree.sub, mem_filter, mem_univ, true_and]
  rw [T.anc_iff_of_ne_root (x := v.1) e.1]
  constructor
  · intro h
    by_contra hve
    exact h ⟨fun h' => h'.resolve_left (fun h'' => hve (Subtype.ext h''.symm)), Or.inr⟩
  · rintro rfl
    intro h
    exact T.not_anc_parent_self v.2 (h.1 (Or.inl rfl))

lemma treeBoundary_sub2 {e f : T.TEdge} (hef : e ≠ f) : treeBoundary T (T.sub2 e f) = {e, f} := by
  ext v
  rw [mem_treeBoundary, mem_insert, mem_singleton]
  simp only [RootedTree.sub2, mem_filter, mem_univ, true_and]
  rw [T.anc_iff_of_ne_root (x := v.1) e.1, T.anc_iff_of_ne_root (x := v.1) f.1]
  have hv := T.not_anc_parent_self v.2
  by_cases hve : v = e
  · subst hve
    have hvf : f.1 ≠ v.1 := fun h => hef (Subtype.ext h.symm)
    simp only [true_or, true_iff, hvf, false_or]
    tauto
  · by_cases hvf : v = f
    · subst hvf
      have hve' : e.1 ≠ v.1 := fun h => hve (Subtype.ext h.symm)
      simp only [hve', false_or, true_or, iff_true, or_true]
      tauto
    · have h1 : e.1 ≠ v.1 := fun h => hve (Subtype.ext h.symm)
      have h2 : f.1 ≠ v.1 := fun h => hvf (Subtype.ext h.symm)
      simp only [h1, h2, false_or, hve, hvf, or_self, iff_false, not_not]

/-- One- and two-respecting values are capacities of genuine cuts, so they bound `λ` from above. -/
lemma minCut_le_A (e : T.TEdge) : G.minCut ≤ (treePathSystem G T).A e := by
  rw [A_eq_cutCap]; exact G.minCut_le (isCut_sub T e)

lemma minCut_le_D {e f : T.TEdge} (hef : e ≠ f) : G.minCut ≤ (treePathSystem G T).D e f := by
  rw [D_eq_cutCap]; exact G.minCut_le (isCut_sub2 T hef)

/-- **Correctness target of Theorem 5.1.** If some minimum cut is crossed by at most two edges of
the tree, then `λ` is attained by a one- or two-respecting value; together with
`minCut_le_A`/`minCut_le_D`, the least such value equals `λ`. -/
theorem minCut_attained_of_two_respecting
    {S : Finset V} (hmin : G.IsMinCut S) (hB : (treeBoundary T S).card ≤ 2) :
    (∃ e, (treePathSystem G T).A e = G.minCut) ∨
      (∃ e f, e ≠ f ∧ (treePathSystem G T).D e f = G.minCut) := by
  rcases two_respecting G T hmin.1 hB with ⟨e, he⟩ | ⟨e, f, hef, he⟩
  · exact Or.inl ⟨e, by rw [← he, hmin.2]⟩
  · exact Or.inr ⟨e, f, hef, by rw [← he, hmin.2]⟩

end

end ExactMinCut.Graph

import Mathlib
import ExactMinCut.Section05.Lemma_5_5_Path
import ExactMinCut.Graph.LCA

/-!
# Positions along a tree path (the order used in Lemma 5.5)

Paper reference: §5.3, proof of Lemma 5.5 ("The order of the class along the original path …").

For the endpoint path of `u, w` in a rooted tree, a tree edge `g` (its child vertex) on `u`'s side
gets position `−depth g`, one on `w`'s side gets `depth g`; positions increase from `u` to `w`.

* `pathPos_inj`: positions are injective on the path.
* `between_of_pos`: an edge of the path whose position lies strictly between those of two other path
  edges lies in the interior of their connecting path — the hypothesis `hbetween` of
  `lemma_5_5_path`.
-/

namespace ExactMinCut.Graph

open Finset Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace RootedTree

variable (T : RootedTree V)

/-- Membership in the endpoint path of `u, w`. -/
def OnPath (u w : V) (g : T.TEdge) : Prop := ¬(T.Anc u g ↔ T.Anc w g)

/-- Position along the path from `u` to `w`. -/
def pathPos (u _w : V) (g : T.TEdge) : ℤ :=
  if T.Anc u g then -(T.depth g : ℤ) else (T.depth g : ℤ)

variable {T}

lemma depth_pos_of_ne_root {g : V} (hg : g ≠ T.root) : 0 < T.depth g := by
  have := T.depth_parent g hg; omega

/-- Two distinct vertices on one root path have distinct depths, the lower one deeper. -/
lemma depth_lt_of_chain {x y z : V} (hy : T.Anc x y) (hz : T.Anc x z) (hne : y ≠ z) :
    T.depth y < T.depth z ∨ T.depth z < T.depth y := by
  rcases T.anc_chain hy hz with h | h
  · right; exact T.depth_lt_of_anc h hne
  · left; exact T.depth_lt_of_anc h (Ne.symm hne)

/-- On one root path, smaller depth means ancestor. -/
lemma anc_of_depth_lt {x y z : V} (hy : T.Anc x y) (hz : T.Anc x z)
    (hlt : T.depth z < T.depth y) : T.Anc y z := by
  rcases T.anc_chain hy hz with h | h
  · exact h
  · by_cases hzy : z = y
    · rw [hzy]; exact T.anc_refl y
    · have := T.depth_lt_of_anc h hzy; omega

/-- A deeper vertex is not an ancestor of a shallower one. -/
lemma not_anc_of_depth_lt {y z : V} (hlt : T.depth y < T.depth z) : ¬T.Anc y z := by
  intro h
  by_cases hyz : y = z
  · rw [hyz] at hlt; exact lt_irrefl _ hlt
  · have := T.depth_lt_of_anc h hyz; omega

/-- **Positions are injective on the path.** -/
theorem pathPos_inj {u w : V} {e f : T.TEdge} (he : T.OnPath u w e) (hf : T.OnPath u w f)
    (hpos : T.pathPos u w e = T.pathPos u w f) : e = f := by
  unfold OnPath at he hf
  unfold pathPos at hpos
  have hde := depth_pos_of_ne_root e.2
  have hdf := depth_pos_of_ne_root f.2
  by_contra hne
  have hne' : (e : V) ≠ f := fun h => hne (Subtype.ext h)
  split_ifs at hpos with h1 h2 h2
  · rcases depth_lt_of_chain h1 h2 hne' with h | h <;> omega
  · omega
  · omega
  · have hwe : T.Anc w e := by tauto
    have hwf : T.Anc w f := by tauto
    rcases depth_lt_of_chain hwe hwf hne' with h | h <;> omega

/-- **Positions strictly between give interior edges** of the connecting path. -/
theorem between_of_pos {u w : V} {e f g : T.TEdge} (he : T.OnPath u w e) (hf : T.OnPath u w f)
    (hg : T.OnPath u w g) (h1 : T.pathPos u w e < T.pathPos u w g)
    (h2 : T.pathPos u w g < T.pathPos u w f) : g ∈ T.between e f := by
  unfold OnPath at he hf hg
  unfold pathPos at h1 h2
  have hde := depth_pos_of_ne_root e.2
  have hdf := depth_pos_of_ne_root f.2
  have hdg := depth_pos_of_ne_root g.2
  simp only [between, mem_filter, mem_univ, true_and]
  refine ⟨?_, ?_, ?_⟩
  · -- exactly one of `e`, `f` lies below `g`
    by_cases hue : T.Anc u e <;> by_cases hug : T.Anc u g <;> by_cases huf : T.Anc u f <;>
      simp only [hue, hug, huf, ite_true, ite_false] at h1 h2
    · -- all on `u`'s side: `e` below `g`, `f` above `g`
      have heg : T.Anc e g := anc_of_depth_lt hue hug (by omega)
      have hfg : ¬T.Anc f g := not_anc_of_depth_lt (by omega)
      tauto
    · -- `e, g` on `u`'s side, `f` on `w`'s side
      have heg : T.Anc e g := anc_of_depth_lt hue hug (by omega)
      have hwf : T.Anc w f := by tauto
      have hwg : ¬T.Anc w g := by tauto
      have hfg : ¬T.Anc f g := fun h => hwg (T.anc_trans hwf h)
      tauto
    · omega
    · -- `e` on `u`'s side, `g, f` on `w`'s side
      have hwg : T.Anc w g := by tauto
      have hwf : T.Anc w f := by tauto
      have hfg : T.Anc f g := anc_of_depth_lt hwf hwg (by omega)
      have heg : ¬T.Anc e g := fun h => hug (T.anc_trans hue h)
      tauto
    · omega
    · omega
    · omega
    · -- all on `w`'s side
      have hwe : T.Anc w e := by tauto
      have hwg : T.Anc w g := by tauto
      have hwf : T.Anc w f := by tauto
      have hfg : T.Anc f g := anc_of_depth_lt hwf hwg (by omega)
      have heg : ¬T.Anc e g := not_anc_of_depth_lt (by omega)
      tauto
  · rintro rfl; exact lt_irrefl _ h1
  · rintro rfl; exact lt_irrefl _ h2

/-! ### Listing a class by position -/

/-- A finite set of path edges, listed by increasing position. -/
theorem exists_listing {u w : V} (C : Finset T.TEdge) (hC : ∀ g ∈ C, T.OnPath u w g)
    (d : T.TEdge) :
    ∃ seq : ℕ → T.TEdge, (∀ k < C.card, seq k ∈ C) ∧
      (∀ g ∈ C, ∃ k < C.card, seq k = g) ∧
      (∀ i j, i < j → j < C.card → T.pathPos u w (seq i) < T.pathPos u w (seq j)) := by
  set P := C.image (T.pathPos u w)
  have hinj : Set.InjOn (T.pathPos u w) C := fun a ha b hb h => pathPos_inj (hC a ha) (hC b hb) h
  have hcard : P.card = C.card := card_image_of_injOn hinj
  set emb := P.orderEmbOfFin hcard
  have hpre : ∀ k : Fin C.card, ∃ g ∈ C, T.pathPos u w g = emb k := fun k =>
    mem_image.1 (P.orderEmbOfFin_mem hcard k)
  refine ⟨fun k => if hk : k < C.card then (hpre ⟨k, hk⟩).choose else d, ?_, ?_, ?_⟩
  · intro k hk; simp only [dite_eq_left hk]; exact (hpre ⟨k, hk⟩).choose_spec.1
  · intro g hg
    have hmem : T.pathPos u w g ∈ P := mem_image_of_mem _ hg
    obtain ⟨k, hk⟩ := (P.range_orderEmbOfFin hcard ▸ hmem : T.pathPos u w g ∈ Set.range emb)
    refine ⟨k, k.isLt, ?_⟩
    simp only [dite_eq_left k.isLt]
    have hspec := (hpre ⟨k, k.isLt⟩).choose_spec
    apply pathPos_inj (hC _ hspec.1) (hC g hg)
    rw [hspec.2]; simpa using hk
  · intro i j hij hj
    simp only [dite_eq_left (lt_trans hij hj), dite_eq_left hj]
    rw [(hpre ⟨i, lt_trans hij hj⟩).choose_spec.2, (hpre ⟨j, hj⟩).choose_spec.2]
    exact emb.strictMono (Fin.mk_lt_mk.2 hij)

end RootedTree

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Shortest optimal pairs are symmetric in a tree path system. -/
lemma isShortestOptimalPair_symm (G : Multigraph V α) (T : RootedTree V) {e f : T.TEdge}
    (h : (treePathSystem G T).IsShortestOptimalPair e f) :
    (treePathSystem G T).IsShortestOptimalPair f e := by
  obtain ⟨hne, hmin, hlen⟩ := h
  refine ⟨Ne.symm hne, fun e' f' h' => ?_, fun e' f' h' hD => ?_⟩
  · rw [(treePathSystem G T).D_comm]; exact hmin e' f' h'
  · have hlen' : (treePathSystem G T).len f e = (treePathSystem G T).len e f := by
      show (T.conn f e).card = (T.conn e f).card
      rw [T.conn_comm]
    rw [hlen']
    rw [(treePathSystem G T).D_comm f e] at hD
    exact hlen e' f' h' hD

/-- **Lemma 5.5 (tree form).** Let `{e, f}` be a shortest optimal pair, strictly better than every
one-respecting cut, lying in a class `C` of tree edges all on the endpoint path of one original
(sampled) edge `a₀`. Listing `C` by position along that path, the nearest-no-larger selection on
the cyclic sequence picks `{e, f}` from its larger-capacity endpoint. -/
theorem lemma_5_5_tree (G : Multigraph V α) (T : RootedTree V) (a₀ : α) (C : Finset T.TEdge)
    (hC : ∀ g ∈ C, g ∈ treePath G T a₀) {e f : T.TEdge} (he : e ∈ C) (hf : f ∈ C)
    (hopt : (treePathSystem G T).IsShortestOptimalPair e f)
    (hbetter : ∀ g, (treePathSystem G T).D e f < (treePathSystem G T).A g) {μ : ℝ}
    (hμ : ∀ g, μ ≤ (treePathSystem G T).A g) :
    ∃ (seq : ℕ → T.TEdge) (i j : ℕ), (∀ k < C.card, seq k ∈ C) ∧ i < j ∧ j < C.card ∧
      ((seq i = e ∧ seq j = f) ∨ (seq i = f ∧ seq j = e)) ∧
      let cap : ℤ → ℝ := fun k => (treePathSystem G T).A (seq (k % C.card).toNat)
      (cap (j : ℤ) ≤ cap (i : ℤ) → Section05.NearestFwd cap C.card i (j - i)) ∧
        (cap (i : ℤ) ≤ cap (j : ℤ) → Section05.NearestBack cap C.card (j : ℤ) (j - i)) := by
  set u := (G.ends a₀).1
  set w := (G.ends a₀).2
  have hon : ∀ g ∈ C, T.OnPath u w g := fun g hg => by
    have := hC g hg
    simp only [treePath, mem_filter, mem_univ, true_and] at this
    exact this
  obtain ⟨seq, hseqC, hsurj, hmono⟩ := RootedTree.exists_listing (T := T) C hon e
  obtain ⟨ke, hke, hse⟩ := hsurj e he
  obtain ⟨kf, hkf, hsf⟩ := hsurj f hf
  have hne : ke ≠ kf := fun h => hopt.1 (by rw [← hse, ← hsf, h])
  have hbet : ∀ i j k, i < k → k < j → j < C.card →
      seq k ∈ (treePathSystem G T).between (seq i) (seq j) := by
    intro i j k hik hkj hj
    exact RootedTree.between_of_pos (hon _ (hseqC i (by omega))) (hon _ (hseqC j hj))
      (hon _ (hseqC k (by omega))) (hmono i k hik (by omega)) (hmono k j hkj hj)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨seq, ke, kf, hseqC, hlt, hkf, Or.inl ⟨hse, hsf⟩, ?_⟩
    have := Section05.lemma_5_5_path (treePathSystem G T) seq hbet hlt hkf
      (by rw [hse, hsf]; exact hopt) (by rw [hse, hsf]; exact hbetter) hμ
    exact this
  · refine ⟨seq, kf, ke, hseqC, hgt, hke, Or.inr ⟨hsf, hse⟩, ?_⟩
    have hopt' := isShortestOptimalPair_symm G T hopt
    have hbetter' : ∀ g, (treePathSystem G T).D f e < (treePathSystem G T).A g := by
      intro g; rw [(treePathSystem G T).D_comm]; exact hbetter g
    have := Section05.lemma_5_5_path (treePathSystem G T) seq hbet hgt hke
      (by rw [hse, hsf]; exact hopt') (by rw [hse, hsf]; exact hbetter') hμ
    exact this

end

end ExactMinCut.Graph

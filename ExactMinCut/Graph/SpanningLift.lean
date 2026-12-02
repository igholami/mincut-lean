import Mathlib
import ExactMinCut.Graph.Components

/-!
# Lifting a quotient spanning tree through a forest contraction

Paper reference: §8.3 ("Construct its quotient `Q` by one original-edge scan, invoke the recursive
procedure once with fresh randomness, and lift the resulting tree"), Lemma 8.5 ("A quotient tree
completes it to a spanning tree, and lifting preserves original-edge identities"), and §5.2/§10
where trees are lifted in the same way.

Let `F` be a loopless edge set with `|F| + c(F) = n` (a forest), and let `π : V → W` be a
surjection whose fibers are the components of `F`. A spanning tree `T` of the quotient
`G.quotient π` (whose edges are original edges) lifts to the spanning tree `F ∪ T` of `G`.

* `card_W_eq_compCount`: `|W| = c(F)`.
* `joined_lift_quotient`: quotient connectivity by `T` lifts to connectivity by `F ∪ T`.
* `lift_isSpanningTree`: `F ∪ T` is a spanning tree of `G`.
-/

namespace ExactMinCut.Graph

open Finset Classical ExactMinCut.Section08

noncomputable section

variable {V E W : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype W]
  [DecidableEq W]

variable (G : Multigraph V E)

/-- Two maps with the same fibers have images of the same size. -/
lemma card_image_eq_of_fibers {X Y Z : Type*} [Fintype X] [DecidableEq Y] [DecidableEq Z]
    (f : X → Y) (g : X → Z) (h : ∀ u v, f u = f v ↔ g u = g v) :
    (univ.image f).card = (univ.image g).card := by
  apply card_bij (fun y hy => g (Classical.choose (mem_image.1 hy)))
  · intro y hy; exact mem_image_of_mem g (mem_univ _)
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 := (Classical.choose_spec (mem_image.1 hy₁)).2
    have h2 := (Classical.choose_spec (mem_image.1 hy₂)).2
    rw [← h1, ← h2]
    exact (h _ _).2 heq
  · intro z hz
    obtain ⟨x, -, rfl⟩ := mem_image.1 hz
    refine ⟨f x, mem_image_of_mem f (mem_univ _), ?_⟩
    have hx := (Classical.choose_spec (mem_image.1 (mem_image_of_mem f (mem_univ x)))).2
    exact (h _ _).1 hx

variable {G}

lemma card_W_eq_compCount {F : Finset E} {π : V → W} (hsurj : Function.Surjective π)
    (hπ : ∀ u v, π u = π v ↔ G.Joined F u v) : Fintype.card W = compCount G F := by
  have himg : univ.image π = univ := by
    ext w; simp only [mem_image, mem_univ, true_and, iff_true]; exact hsurj w
  rw [← card_univ, ← himg, compCount, comps]
  exact card_image_eq_of_fibers π (comp G F) fun u v => by rw [hπ, comp_eq_iff]

/-- Quotient connectivity lifts. -/
theorem joined_lift_quotient {F T : Finset E} {π : V → W}
    (hπ : ∀ u v, π u = π v ↔ G.Joined F u v) {a b : V}
    (h : (G.quotient π).Joined T (π a) (π b)) : G.Joined (F ∪ T) a b := by
  have hF : ∀ {x y}, G.Joined F x y → G.Joined (F ∪ T) x y :=
    fun h => joined_mono G subset_union_left h
  suffices ∀ y, (G.quotient π).Joined T (π a) y → ∀ b, π b = y → G.Joined (F ∪ T) a b from
    this _ h b rfl
  intro y hy
  induction hy with
  | refl => intro b hb; exact hF ((hπ a b).1 hb.symm)
  | tail _ hstep ih =>
    rename_i y z _
    intro b hb
    obtain ⟨e, he, hends⟩ := hstep
    have heT : G.Joined (F ∪ T) (G.ends e).1 (G.ends e).2 :=
      joined_of_mem G (mem_union_right _ he)
    simp only [Multigraph.quotient, Prod.mk.injEq] at hends
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hax := ih (G.ends e).1 h1
      have hxb : G.Joined F (G.ends e).2 b := (hπ _ _).1 (h2.trans hb.symm)
      exact joined_trans G (joined_trans G hax heT) (hF hxb)
    · have hax := ih (G.ends e).2 h2
      have hxb : G.Joined F (G.ends e).1 b := (hπ _ _).1 (h1.trans hb.symm)
      exact joined_trans G (joined_trans G hax (joined_symm G heT)) (hF hxb)

/-- **Lifting a quotient spanning tree.** -/
theorem lift_isSpanningTree {F T : Finset E} {π : V → W} (hsurj : Function.Surjective π)
    (hπ : ∀ u v, π u = π v ↔ G.Joined F u v)
    (hloop : ∀ e ∈ F, (G.ends e).1 ≠ (G.ends e).2)
    (hforest : F.card + compCount G F = Fintype.card V)
    (hT : (G.quotient π).IsSpanningTree T) : G.IsSpanningTree (F ∪ T) := by
  obtain ⟨hspan, hTloop, hTcard⟩ := hT
  refine ⟨fun u v => joined_lift_quotient hπ (hspan (π u) (π v)), ?_, ?_⟩
  · intro e he
    rcases mem_union.1 he with he | he
    · exact hloop e he
    · intro heq
      apply hTloop e he
      simp [Multigraph.quotient, heq]
  · have hdisj : Disjoint F T := by
      rw [disjoint_left]
      intro e heF heT
      apply hTloop e heT
      simp only [Multigraph.quotient]
      exact (hπ _ _).2 (joined_of_mem G heF)
    rw [card_union_of_disjoint hdisj]
    have hW := card_W_eq_compCount hsurj hπ
    omega

end

end ExactMinCut.Graph

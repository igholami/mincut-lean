import Mathlib
import ExactMinCut.Graph.KKTSampling
import ExactMinCut.Graph.SpanningLift

/-!
# Borůvka steps and the Karger–Klein–Tarjan recursion (mathematical core)

External result used by Lemma 7.2 and Lemma 8.4 (the expected-linear minimum spanning tree
algorithm of Karger, Klein and Tarjan). Conventions: maximum spanning trees inside an edge set `X`
(`IsMaxSTOn`) with weights distinct on `X`.

* `boruvka_mem` (**cut property**): the heaviest edge of `X` leaving a single vertex belongs to the
  maximum spanning tree.
* `two_mul_compCount_le` (**halving**): if every vertex has an incident non-loop edge in `B`, then
  `B` has at most `n/2` components.
* `mem_maxST_iff_contract` (**contraction**): for `B ⊆ T`, an edge `f ∈ X \ B` lies in `T` iff its
  endpoints are not joined by `B` together with the edges of `X` heavier than `f`.
* `joined_quotient_iff`: that connectivity is connectivity in the quotient by the components of
  `B`; hence (`mem_maxST_iff_quotient`) `T \ B` is characterized by the Kruskal rule in the
  contracted graph.
* `maxST_light` (**recursion filter**): every edge of the maximum spanning tree is light for any
  sample whose prefix is heavier — so the recursion may discard heavy edges.
-/

namespace ExactMinCut.Graph

open Finset Classical ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable {G : Multigraph V E}

/-- **Cut property (Borůvka).** If `e ∈ X` is a non-loop edge at `v` and every edge of `X` leaving
`{v}` is no heavier than `e`, then `e` is in the maximum spanning tree of `X` (distinct weights). -/
theorem boruvka_mem {X : Finset E} {w : E → ℝ} {T : Finset E} (hT : G.IsMaxSTOn X w T)
    (hw : Set.InjOn w X) {v : V} {e : E} (heX : e ∈ X) (hcross : G.Crosses {v} e)
    (hmax : ∀ f ∈ X, G.Crosses {v} f → w f ≤ w e) : e ∈ T := by
  rw [mem_maxST_iff hT hw heX]
  intro hj
  -- no edge heavier than `e` leaves `{v}`
  have hno : ∀ f ∈ X.filter (fun f => w e < w f), ¬G.Crosses {v} f := by
    intro f hf hc
    obtain ⟨hfX, hlt⟩ := mem_filter.1 hf
    exact absurd (hmax f hfX hc) (not_le.2 hlt)
  have hside := side_of_joined G hno hj
  exact hcross (propext hside)

/-- The components partition the vertices. -/
lemma sum_card_comps (F : Finset E) : ∑ C ∈ comps G F, C.card = Fintype.card V := by
  rw [← card_univ, ← card_biUnion]
  · congr 1
    ext x
    simp only [mem_biUnion, mem_univ, iff_true]
    exact ⟨comp G F x, mem_comps.2 ⟨x, rfl⟩, self_mem_comp F x⟩
  · intro C hC D hD hne
    obtain ⟨u, rfl⟩ := mem_comps.1 hC
    obtain ⟨v, rfl⟩ := mem_comps.1 hD
    exact comps_disjoint hne

/-- **Halving.** If every vertex has an incident non-loop edge in `B`, every component of `B` has at
least two vertices, so `B` has at most `n/2` components. -/
theorem two_mul_compCount_le {B : Finset E} (hB : ∀ v, ∃ e ∈ B, G.Crosses {v} e) :
    2 * compCount G B ≤ Fintype.card V := by
  have hsize : ∀ C ∈ comps G B, 2 ≤ C.card := by
    intro C hC
    obtain ⟨v, rfl⟩ := mem_comps.1 hC
    obtain ⟨e, he, hc⟩ := hB v
    have hj := joined_of_mem G he
    -- the other endpoint of `e` is in the component of `v` and differs from `v`
    unfold Multigraph.Crosses at hc
    simp only [mem_singleton] at hc
    by_cases h1 : (G.ends e).1 = v
    · have h2 : (G.ends e).2 ≠ v := fun h2 => hc (by rw [h1, h2])
      have hmem : (G.ends e).2 ∈ comp G B v := mem_comp.2 (by rw [← h1]; exact hj)
      refine (card_le_card (s := {v, (G.ends e).2}) ?_).trans' ?_
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact self_mem_comp B x
        · rw [mem_singleton.1 hx]; exact hmem
      · rw [card_pair (Ne.symm h2)]
    · have h2 : (G.ends e).2 = v := by by_contra h2; exact hc (by simp [h1, h2])
      have hmem : (G.ends e).1 ∈ comp G B v :=
        mem_comp.2 (by rw [← h2]; exact joined_symm G hj)
      refine (card_le_card (s := {v, (G.ends e).1}) ?_).trans' ?_
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact self_mem_comp B x
        · rw [mem_singleton.1 hx]; exact hmem
      · rw [card_pair (Ne.symm h1)]
  have := sum_le_sum hsize
  rw [sum_const, smul_eq_mul, sum_card_comps] at this
  unfold compCount
  linarith

/-- **Contraction.** If `B ⊆ T` then, for `f ∈ X \ B`, `f ∈ T` iff the endpoints of `f` are not
joined by `B` together with the edges of `X` heavier than `f`. -/
theorem mem_maxST_iff_contract {X : Finset E} {w : E → ℝ} {T B : Finset E}
    (hT : G.IsMaxSTOn X w T) (hw : Set.InjOn w X) (hBT : B ⊆ T) {f : E} (hfX : f ∈ X)
    (hfB : f ∉ B) :
    f ∈ T ↔ ¬G.Joined ((X.filter fun g => w f < w g) ∪ B) (G.ends f).1 (G.ends f).2 := by
  constructor
  · intro hfT hj
    -- the heavier part is joined by tree edges already
    have hP : ∀ a b, w a ≤ w b → w f < w a → w f < w b := fun a b hab ha => ha.trans_le hab
    have hlift : G.Joined ((T.filter fun g => w f < w g) ∪ B) (G.ends f).1 (G.ends f).2 := by
      refine joined_lift G (fun g hg => ?_) hj
      rcases mem_union.1 hg with hg | hg
      · have := (threshold_connectivity_on hT (fun g => w f < w g) hP).1
          (joined_of_mem G hg)
        exact joined_mono G subset_union_left this
      · exact joined_of_mem G (mem_union_right _ hg)
    have hsub : (T.filter fun g => w f < w g) ∪ B ⊆ T.erase f := by
      intro g hg
      rcases mem_union.1 hg with hg | hg
      · obtain ⟨hgT, hlt⟩ := mem_filter.1 hg
        exact mem_erase.2 ⟨fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, hgT⟩
      · exact mem_erase.2 ⟨fun h => hfB (h ▸ hg), hBT hg⟩
    exact forest_erase_not_joined (IsSpanningTree.isForest hT.2.1) hfT (joined_mono G hsub hlift)
  · intro hn
    rw [mem_maxST_iff hT hw hfX]
    exact fun hj => hn (joined_mono G subset_union_left hj)

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Connectivity by `B ∪ F` is quotient connectivity by `F`, for `π` with the fibers of `B`. -/
theorem joined_quotient_iff {B F : Finset E} {π : V → W}
    (hπ : ∀ u v, π u = π v ↔ G.Joined B u v) (a b : V) :
    G.Joined (F ∪ B) a b ↔ (G.quotient π).Joined F (π a) (π b) := by
  constructor
  · intro h
    induction h with
    | refl => exact joined_refl _ _ _
    | tail _ hstep ih =>
      rename_i y z _
      obtain ⟨e, he, hends⟩ := hstep
      rcases mem_union.1 he with he | he
      · refine joined_trans _ ih (Relation.ReflTransGen.single ⟨e, he, ?_⟩)
        rcases hends with h | h
        · left; simp only [Multigraph.quotient, h]
        · right; simp only [Multigraph.quotient, h]
      · have hyz : G.Joined B y z := by
          have := joined_of_mem G he
          rcases hends with h | h
          · rw [h] at this; exact this
          · rw [h] at this; exact joined_symm G this
        rw [← (hπ y z).2 hyz]; exact ih
  · intro h
    have := joined_lift_quotient (G := G) hπ h
    exact joined_mono G (by rw [union_comm]) this

/-- **The contracted Kruskal rule.** For `B ⊆ T` and `π` with the fibers of `B`, an edge
`f ∈ X \ B` lies in `T` iff its images are not joined in the quotient by the heavier edges of `X`. -/
theorem mem_maxST_iff_quotient {X : Finset E} {w : E → ℝ} {T B : Finset E}
    (hT : G.IsMaxSTOn X w T) (hw : Set.InjOn w X) (hBT : B ⊆ T) {π : V → W}
    (hπ : ∀ u v, π u = π v ↔ G.Joined B u v) {f : E} (hfX : f ∈ X) (hfB : f ∉ B) :
    f ∈ T ↔ ¬(G.quotient π).Joined (X.filter fun g => w f < w g)
      (π (G.ends f).1) (π (G.ends f).2) := by
  rw [mem_maxST_iff_contract hT hw hBT hfX hfB, joined_quotient_iff hπ]

/-- **Recursion filter.** Every maximum-spanning-tree edge is light for any sample whose prefix
consists of heavier edges of `X`. -/
theorem maxST_light {X : Finset E} {w : E → ℝ} {T : Finset E} (hT : G.IsMaxSTOn X w T)
    (hw : Set.InjOn w X) {ω : E → Bool} {l₁ : List E} {e : E} (heT : e ∈ T)
    (hsub : sampledSet ω l₁ ⊆ X.filter fun f => w e < w f) : Light G ω l₁ e := by
  by_contra h
  exact heavy_not_mem_maxST G hT hw (hT.1 heT) hsub h heT

end

end ExactMinCut.Graph

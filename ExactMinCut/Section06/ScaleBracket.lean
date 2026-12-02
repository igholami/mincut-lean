import Mathlib
import ExactMinCut.Graph.MaxSpanningTree

/-!
# The initial scale bracket `w ≤ λ ≤ s w` (§6.2)

Paper reference: §6.2: "Compute any maximum spanning tree for the aggregate capacities, and let `w`
be its least edge capacity. Then `w ≤ λ ≤ s w`. The first inequality holds because every cut crosses
a tree edge. For the second, the fundamental cut of a least tree edge contains no heavier pair, by
the exchange property, and has at most `s` pairs."

`scale_bracket`: for any maximum spanning tree `T` of the capacities and a least tree edge `f`,
`c_f ≤ λ ≤ |E| c_f` (`|E| = s` after aggregation).
-/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable {G : Multigraph V E}

/-- Every cut crosses an edge of a spanning edge set. -/
lemma exists_crossing {F : Finset E} (hF : G.Spans F) {S : Finset V} (hS : Multigraph.IsCut S) :
    ∃ e ∈ F, G.Crosses S e := by
  obtain ⟨u, hu⟩ := hS.1
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra h; push Not at h; exact hS.2 (eq_univ_of_forall h)
  by_contra hno
  push Not at hno
  have := side_of_joined G hno (hF u v)
  exact hv (this.1 hu)

/-- **Scale bracket** `w ≤ λ ≤ s w`. -/
theorem scale_bracket (hn : 1 < Fintype.card V) {T : Finset E} (hT : G.IsMaxST G.cap T) {f : E}
    (hf : f ∈ T) (hmin : ∀ g ∈ T, G.cap f ≤ G.cap g) :
    G.cap f ≤ G.minCut ∧ G.minCut ≤ Fintype.card E * G.cap f := by
  constructor
  · refine G.le_minCut hn fun S hS => ?_
    obtain ⟨g, hg, hcross⟩ := exists_crossing hT.1.1 hS
    calc G.cap f ≤ G.cap g := hmin g hg
      _ ≤ G.cutCap S := by
        unfold Multigraph.cutCap Multigraph.capOf
        exact single_le_sum (fun e _ => G.cap_nonneg e)
          (mem_filter.2 ⟨mem_univ g, hcross⟩)
  · -- the fundamental cut of `f`
    set S := comp G (T.erase f) (G.ends f).1
    have hsep := forest_erase_not_joined (IsSpanningTree.isForest hT.1) hf
    have hS : Multigraph.IsCut S := by
      refine ⟨⟨_, self_mem_comp _ _⟩, fun h => ?_⟩
      have : (G.ends f).2 ∈ S := h ▸ mem_univ _
      exact hsep (mem_comp.1 this)
    have hle : ∀ e ∈ G.boundary S, G.cap e ≤ G.cap f := by
      intro e he
      have hcross := (mem_filter.1 he).2
      refine exchange hT hf fun hj => hcross ?_
      simp only [S, mem_comp]
      exact propext ⟨fun h => joined_trans G h hj, fun h => joined_trans G h (joined_symm G hj)⟩
    calc G.minCut ≤ G.cutCap S := G.minCut_le hS
      _ ≤ ∑ _e ∈ G.boundary S, G.cap f := sum_le_sum hle
      _ = (G.boundary S).card * G.cap f := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card E * G.cap f := by
        have h0 : 0 ≤ G.cap f := G.cap_nonneg f
        have : ((G.boundary S).card : ℝ) ≤ Fintype.card E := by
          exact_mod_cast card_le_univ _
        exact mul_le_mul_of_nonneg_right this h0

end

end ExactMinCut.Section06

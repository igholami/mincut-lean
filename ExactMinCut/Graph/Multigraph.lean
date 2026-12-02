import Mathlib

/-!
# Finite undirected multigraphs with capacities and original-edge identities

Paper reference: §4 ("We work with an undirected multigraph whose edges have nonnegative real
capacities … Parallel edges are allowed"), and the cut notation `δ_G(S)`, `c(A)`, `λ`.

Edges are elements of a finite type `E` (their *identities*); `ends e` gives the two endpoints.
Parallel edges are distinct elements with the same ends; self-loops have equal ends. Contraction
(`quotient`) keeps the edge type `E` unchanged, so original-edge identities are preserved through
any number of contractions: a quotient edge *is* an original edge.

* `boundary S` is `δ_G(S)`, `cutCap S = c(δ_G(S))`.
* `IsCut S`: `S` is a nonempty proper vertex set.
* `minCut`: the minimum cut value `λ` (for at least two vertices).
* `quotient π`: the multigraph on `W` with ends mapped by `π`.
-/

namespace ExactMinCut.Graph

open Finset

/-- A finite undirected multigraph with real capacities. -/
structure Multigraph (V E : Type*) where
  ends : E → V × V
  cap : E → ℝ
  cap_nonneg : ∀ e, 0 ≤ cap e

namespace Multigraph

variable {V E W : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W]

variable (G : Multigraph V E)

/-- An edge crosses `S` if exactly one endpoint is in `S`. -/
def Crosses (S : Finset V) (e : E) : Prop := ((G.ends e).1 ∈ S) ≠ ((G.ends e).2 ∈ S)

instance (S : Finset V) : DecidablePred (G.Crosses S) := fun e => by
  unfold Crosses; infer_instance

/-- `δ_G(S)`. -/
def boundary (S : Finset V) : Finset E := univ.filter (G.Crosses S)

/-- Capacity of an edge set, `c(A)`. -/
noncomputable def capOf (A : Finset E) : ℝ := ∑ e ∈ A, G.cap e

/-- `c(δ_G(S))`. -/
noncomputable def cutCap (S : Finset V) : ℝ := G.capOf (G.boundary S)

lemma boundary_compl (S : Finset V) : G.boundary Sᶜ = G.boundary S := by
  ext e; simp only [boundary, Crosses, mem_filter, mem_univ, true_and, mem_compl]; tauto

lemma cutCap_compl (S : Finset V) : G.cutCap Sᶜ = G.cutCap S := by
  simp only [cutCap, boundary_compl]

/-- A cut is a nonempty proper vertex set. -/
def IsCut (S : Finset V) : Prop := S.Nonempty ∧ S ≠ univ

instance (S : Finset V) : Decidable (IsCut S) := by unfold IsCut; infer_instance

lemma IsCut.compl {S : Finset V} (h : IsCut S) : IsCut Sᶜ := by
  obtain ⟨⟨v, hv⟩, hne⟩ := h
  refine ⟨?_, ?_⟩
  · by_contra h'
    rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h'
    exact hne h'
  · intro h'
    rw [compl_eq_univ_iff] at h'
    subst h'; simp at hv

/-- The finite set of all cuts. -/
def cuts : Finset (Finset V) := univ.filter IsCut

lemma capOf_nonneg (A : Finset E) : 0 ≤ G.capOf A := sum_nonneg fun e _ => G.cap_nonneg e

lemma cutCap_nonneg (S : Finset V) : 0 ≤ G.cutCap S := G.capOf_nonneg _

/-- There is a cut when there are at least two vertices. -/
lemma cuts_nonempty (h : 1 < Fintype.card V) : (cuts (V := V)).Nonempty := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card h
  refine ⟨{a}, ?_⟩
  simp only [cuts, mem_filter, mem_univ, true_and, IsCut]
  refine ⟨singleton_nonempty a, fun h' => ?_⟩
  have : b ∈ ({a} : Finset V) := h' ▸ mem_univ b
  exact hab (mem_singleton.1 this).symm

/-- The minimum cut value `λ` (defined as `0` on fewer than two vertices). -/
noncomputable def minCut : ℝ :=
  if h : (cuts (V := V)).Nonempty then (cuts (V := V)).inf' h G.cutCap else 0

lemma minCut_le {S : Finset V} (hS : IsCut S) : G.minCut ≤ G.cutCap S := by
  have hmem : S ∈ cuts (V := V) := by simp [cuts, hS]
  unfold minCut
  rw [dite_eq_left ⟨S, hmem⟩]
  exact inf'_le _ hmem

lemma le_minCut (h : 1 < Fintype.card V) {x : ℝ} (hx : ∀ S, IsCut S → x ≤ G.cutCap S) :
    x ≤ G.minCut := by
  unfold minCut
  rw [dite_eq_left (cuts_nonempty h)]
  exact le_inf' _ _ fun S hS => hx S (by simpa [cuts] using hS)

lemma exists_minCut (h : 1 < Fintype.card V) : ∃ S, IsCut S ∧ G.cutCap S = G.minCut := by
  unfold minCut
  rw [dite_eq_left (cuts_nonempty h)]
  obtain ⟨S, hS, heq⟩ := exists_mem_eq_inf' (cuts_nonempty h) G.cutCap
  exact ⟨S, by simpa [cuts] using hS, heq.symm⟩

lemma minCut_nonneg : 0 ≤ G.minCut := by
  unfold minCut
  split_ifs with h
  · exact le_inf' _ _ fun S _ => G.cutCap_nonneg S
  · exact le_rfl

/-- `S` is a global minimum cut. -/
def IsMinCut (S : Finset V) : Prop := IsCut S ∧ G.cutCap S = G.minCut

/-! ### Contraction -/

/-- The quotient multigraph along `π : V → W`. The edge type is unchanged, so every quotient edge
keeps its original identity and capacity. Edges inside a fiber become loops. -/
def quotient (π : V → W) : Multigraph W E where
  ends e := (π (G.ends e).1, π (G.ends e).2)
  cap := G.cap
  cap_nonneg := G.cap_nonneg

/-- A quotient cut pulls back to an original cut with the same edge boundary. -/
lemma boundary_quotient (π : V → W) (T : Finset W) :
    (G.quotient π).boundary T = G.boundary (univ.filter fun v => π v ∈ T) := by
  ext e
  rw [boundary, boundary, mem_filter, mem_filter]
  simp only [mem_univ, true_and, Crosses, quotient, mem_filter]

lemma cutCap_quotient (π : V → W) (T : Finset W) :
    (G.quotient π).cutCap T = G.cutCap (univ.filter fun v => π v ∈ T) := by
  simp only [cutCap, capOf, boundary_quotient]; rfl

lemma isCut_preimage {π : V → W} (hπ : Function.Surjective π) {T : Finset W} (hT : IsCut T) :
    IsCut (univ.filter fun v => π v ∈ T) := by
  obtain ⟨⟨w, hw⟩, hne⟩ := hT
  refine ⟨?_, ?_⟩
  · obtain ⟨v, rfl⟩ := hπ w; exact ⟨v, by simpa using hw⟩
  · intro h
    apply hne
    ext w; simp only [mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := hπ w
    have : v ∈ univ.filter fun v => π v ∈ T := by rw [h]; exact mem_univ v
    simpa using this

/-- **Equation (10).** Contraction never decreases the minimum cut: `λ_Q ≥ λ`, because every
quotient cut pulls back to an original cut with the same crossing edges. -/
theorem minCut_le_minCut_quotient {π : V → W} (hπ : Function.Surjective π)
    (hW : 1 < Fintype.card W) : G.minCut ≤ (G.quotient π).minCut := by
  refine (G.quotient π).le_minCut hW fun T hT => ?_
  rw [cutCap_quotient]
  exact G.minCut_le (isCut_preimage hπ hT)

/-- A cut all of whose fibers lie on one side descends to the quotient: if `π u = π v` implies
`u ∈ S ↔ v ∈ S`, then `S` is the preimage of `T = π(S)` and has the same boundary. -/
lemma descends {π : V → W} (S : Finset V) (hS : ∀ u v, π u = π v → (u ∈ S ↔ v ∈ S)) :
    (univ.filter fun v => π v ∈ S.image π) = S := by
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨u, hu, huv⟩; exact (hS u v huv).1 hu
  · intro hv; exact ⟨v, hv, rfl⟩

/-- A descended minimum cut is a quotient minimum cut with unchanged value (used at a zero-target
index in §9.5). -/
theorem isMinCut_quotient_of_descends {π : V → W} (hπ : Function.Surjective π)
    (hW : 1 < Fintype.card W) {S : Finset V} (hmin : G.IsMinCut S)
    (hS : ∀ u v, π u = π v → (u ∈ S ↔ v ∈ S)) :
    (G.quotient π).IsMinCut (S.image π) ∧
      (G.quotient π).boundary (S.image π) = G.boundary S := by
  have hpre := descends S hS
  have hbd : (G.quotient π).boundary (S.image π) = G.boundary S := by
    rw [boundary_quotient, hpre]
  obtain ⟨⟨v, hv⟩, hne⟩ := hmin.1
  have hcut : IsCut (S.image π) := by
    refine ⟨⟨π v, mem_image_of_mem π hv⟩, fun h => hne ?_⟩
    rw [← hpre, h]; ext; simp
  have hval : (G.quotient π).cutCap (S.image π) = G.cutCap S := by
    simp only [cutCap, capOf, hbd]; rfl
  refine ⟨⟨hcut, le_antisymm ?_ ((G.quotient π).minCut_le hcut)⟩, hbd⟩
  rw [hval, hmin.2]
  exact G.minCut_le_minCut_quotient hπ hW

/-! ### Connectivity and spanning trees over an edge subset -/

/-- `u` and `v` are joined by a path using edges of `F` (in either direction). -/
def Joined (F : Finset E) : V → V → Prop :=
  Relation.ReflTransGen fun a b => ∃ e ∈ F, G.ends e = (a, b) ∨ G.ends e = (b, a)

/-- `F` spans: every two vertices are joined by `F`. -/
def Spans (F : Finset E) : Prop := ∀ u v, G.Joined F u v

/-- `F` is a spanning tree: it spans, has no loops, and has `|V| - 1` edges. -/
def IsSpanningTree (F : Finset E) : Prop :=
  G.Spans F ∧ (∀ e ∈ F, (G.ends e).1 ≠ (G.ends e).2) ∧ F.card + 1 = Fintype.card V

end Multigraph

end ExactMinCut.Graph

import Mathlib
import ExactMinCut.Section06.Certificate

/-!
# Matula's three-approximation of the minimum cut (mathematical correctness)

Paper reference: §6.2, "apply Matula's linear-time unweighted three-approximation to `H(k)`
[9, Section 3.5] … `λ(H(k)) ≤ a_k ≤ 3λ(H(k))`."

Matula's recursion: let `δ` be the minimum weighted degree; compute a maximum adjacency (MA)
ordering and contract every pair whose endpoints are joined `k`-strongly in the certificate
(here: the pairs `e` with `h_e > k`, `k = δ/3`); recurse on the quotient and return
`min(δ, answer on the quotient)` (or `δ` if the quotient has one vertex).

* `k_le_cutCap_of_crossing`: a cut crossed by a pair with `h_e > k` has capacity at least `k`
  (layer-forest argument of the MA certificate).
* `contracted_light`: the pairs that are *not* contracted have total capacity at most `(n − 1)k`
  (so contraction removes all but a bounded amount of capacity).
* `minCut_le_degree`: `λ ≤ deg v` for every vertex (two or more vertices).
* `minCut_quotient_eq`: if `λ < k`, the quotient by any `π` that only identifies vertices joined
  by such pairs has at least two vertices and the same minimum cut value.
* `matula_step` (**the approximation invariant**): if the recursive answer `a_Q` on the quotient
  satisfies `λ_Q ≤ a_Q ≤ 3λ_Q` and `δ ≤ 3k`, then `a = min(δ, a_Q)` (or `δ` for a one-vertex
  quotient) satisfies `λ ≤ a ≤ 3λ`. By induction on the number of vertices this gives the
  three-approximation for the whole recursion.
* `matula_step_MA`: the same, instantiated with the MA certificate and `k = δ/3`.

Not formalized here: the linear-time implementation and the strict decrease of the vertex count
(needed for termination and the running time), and the ordering by a Fibonacci heap / buckets.
-/

namespace ExactMinCut.Graph

open Finset Classical MeasureTheory ExactMinCut.Section06 ExactMinCut.Section08

noncomputable section

variable {V E W : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W]

variable {G : Multigraph V E}

/-- A cut crossed by a pair with `h_e > k` has capacity at least `k`. -/
theorem k_le_cutCap_of_crossing {ord : V → ℕ} (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hMA : MAOrder G ord)
    {S : Finset V} {k : ℝ} (_hk : 0 < k) {e : E} (heS : e ∈ G.boundary S)
    (hek : k < hi G ord e) : k ≤ G.cutCap S := by
  have hcover : Set.Ioo 0 k ⊆ (⋃ f ∈ G.boundary S, Set.Ioo (lo G ord f) (min k (hi G ord f))) ∪
      Set.range (lo G ord) := by
    intro t ht
    by_cases hgen : ∀ f, lo G ord f ≠ t
    · left
      have hj := pair_joined hinj hloop hsimple hMA e ht.1 hgen (ht.2.trans hek)
      by_contra hno
      simp only [Set.mem_iUnion, not_exists] at hno
      have hside := side_of_joined G (C := S) (F := layerAll G ord t) (fun f hf hcr => by
        simp only [layerAll, mem_filter, mem_univ, true_and] at hf
        exact hno f (by simp [Multigraph.boundary, hcr]) ⟨hf.1, lt_min ht.2 hf.2⟩) hj
      have hcr : G.Crosses S e := by simpa [Multigraph.boundary] using heS
      exact hcr (propext hside)
    · right
      push Not at hgen
      obtain ⟨f, hf⟩ := hgen
      exact ⟨f, hf⟩
  have hvol : ENNReal.ofReal k ≤ ∑ f ∈ G.boundary S, ENNReal.ofReal (clipped G ord k f) := by
    calc ENNReal.ofReal k = volume (Set.Ioo 0 k) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume ((⋃ f ∈ G.boundary S, Set.Ioo (lo G ord f) (min k (hi G ord f))) ∪
            Set.range (lo G ord)) := measure_mono hcover
      _ ≤ volume (⋃ f ∈ G.boundary S, Set.Ioo (lo G ord f) (min k (hi G ord f))) +
            volume (Set.range (lo G ord)) := measure_union_le _ _
      _ = volume (⋃ f ∈ G.boundary S, Set.Ioo (lo G ord f) (min k (hi G ord f))) := by
            rw [(Set.finite_range _).measure_zero, add_zero]
      _ ≤ ∑ f ∈ G.boundary S, volume (Set.Ioo (lo G ord f) (min k (hi G ord f))) :=
            measure_biUnion_finset_le _ _
      _ = ∑ f ∈ G.boundary S, ENNReal.ofReal (clipped G ord k f) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Real.volume_Ioo, clipped, ofReal_max_zero]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ => clipped_nonneg (G := G) (ord := ord) k f),
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun f _ => clipped_nonneg (G := G) (ord := ord) k f)] at hvol
  exact hvol.trans (cut_upper (G := G) (ord := ord) S k)

/-- The pairs that are not contracted carry total capacity at most `(n − 1)k`. -/
theorem contracted_light [Nonempty V] {ord : V → ℕ} (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) {k : ℝ} (hk : 0 ≤ k) :
    ∑ e ∈ univ.filter (fun e => ¬k < hi G ord e), G.cap e ≤ ((Fintype.card V : ℝ) - 1) * k := by
  refine le_trans ?_ (total_le (G := G) (ord := ord) hinj hloop hsimple hk)
  have heq : ∀ e ∈ univ.filter (fun e => ¬k < hi G ord e), G.cap e = clipped G ord k e := by
    intro e he
    have hle : hi G ord e ≤ k := not_lt.1 (mem_filter.1 he).2
    unfold clipped
    rw [min_eq_right hle]
    unfold hi; rw [add_sub_cancel_left, max_eq_right (G.cap_nonneg e)]
  rw [sum_congr rfl heq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun e _ _ => clipped_nonneg (G := G) (ord := ord) k e

/-- `λ ≤ deg v`. -/
theorem minCut_le_degree (hn : 1 < Fintype.card V) (v : V) : G.minCut ≤ G.cutCap {v} := by
  refine G.minCut_le ⟨singleton_nonempty v, fun h => ?_⟩
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hn
  have ha : a ∈ ({v} : Finset V) := h ▸ mem_univ a
  have hb : b ∈ ({v} : Finset V) := h ▸ mem_univ b
  rw [mem_singleton] at ha hb
  exact hab (ha.trans hb.symm)

/-- **Small cuts survive the contraction.** If every pair in `X` has endpoints that no cut of
capacity `< k` separates, and `π` identifies only vertices joined by `X`, then for `λ < k` the
quotient has at least two vertices and the same minimum cut value. -/
theorem minCut_quotient_eq {X : Finset E} {k : ℝ}
    (hX : ∀ e ∈ X, ∀ S, Multigraph.IsCut S → G.Crosses S e → k ≤ G.cutCap S)
    {π : V → W} (hπ : Function.Surjective π) (hπX : ∀ u v, π u = π v → G.Joined X u v)
    (hn : 1 < Fintype.card V) (hlt : G.minCut < k) :
    1 < Fintype.card W ∧ (G.quotient π).minCut = G.minCut := by
  obtain ⟨S, hS, hval⟩ := G.exists_minCut hn
  -- no pair of `X` crosses the minimum cut
  have hnc : ∀ e ∈ X, ¬G.Crosses S e := fun e he hc => by
    have := hX e he S hS hc; linarith
  have hdesc : ∀ u v, π u = π v → (u ∈ S ↔ v ∈ S) :=
    fun u v h => side_of_joined G hnc (hπX u v h)
  have hW : 1 < Fintype.card W := by
    obtain ⟨⟨a, ha⟩, hne⟩ := hS
    obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
      by_contra h; push Not at h; exact hne (eq_univ_of_forall h)
    have hab : π a ≠ π b := fun h => hb ((hdesc a b h).1 ha)
    exact Fintype.one_lt_card_iff.2 ⟨π a, π b, hab⟩
  refine ⟨hW, le_antisymm ?_ (G.minCut_le_minCut_quotient hπ hW)⟩
  have hmin := G.isMinCut_quotient_of_descends hπ hW ⟨hS, hval⟩ hdesc
  rw [← hmin.1.2, ← hval, Multigraph.cutCap, Multigraph.cutCap, hmin.2]
  rfl

/-- **The approximation invariant of Matula's recursion.** -/
theorem matula_step {X : Finset E} {k δ : ℝ}
    (hX : ∀ e ∈ X, ∀ S, Multigraph.IsCut S → G.Crosses S e → k ≤ G.cutCap S)
    {π : V → W} (hπ : Function.Surjective π) (hπX : ∀ u v, π u = π v → G.Joined X u v)
    (hn : 1 < Fintype.card V) (hδ : ∃ v, G.cutCap {v} = δ) (hδk : δ ≤ 3 * k)
    {aQ : ℝ} (haQ : 1 < Fintype.card W →
      (G.quotient π).minCut ≤ aQ ∧ aQ ≤ 3 * (G.quotient π).minCut) :
    let a := if 1 < Fintype.card W then min δ aQ else δ
    G.minCut ≤ a ∧ a ≤ 3 * G.minCut := by
  intro a
  obtain ⟨v, hv⟩ := hδ
  have hlamd : G.minCut ≤ δ := hv ▸ minCut_le_degree hn v
  have hlam0 := G.minCut_nonneg
  constructor
  · simp only [a]
    split_ifs with hW
    · exact le_min hlamd ((G.minCut_le_minCut_quotient hπ hW).trans (haQ hW).1)
    · exact hlamd
  · rcases lt_or_ge G.minCut k with hlt | hge
    · obtain ⟨hW, heq⟩ := minCut_quotient_eq hX hπ hπX hn hlt
      simp only [a, ite_eq_left hW]
      calc min δ aQ ≤ aQ := min_le_right _ _
        _ ≤ 3 * (G.quotient π).minCut := (haQ hW).2
        _ = 3 * G.minCut := by rw [heq]
    · have : a ≤ δ := by
        simp only [a]; split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      linarith

/-- **Matula's step with the MA certificate.** Contract the pairs with `h_e > k`, `k = δ/3 > 0`:
the approximation invariant holds, and the uncontracted pairs carry at most `(n − 1)k`. -/
theorem matula_step_MA {ord : V → ℕ} (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hMA : MAOrder G ord)
    {δ : ℝ} (hδpos : 0 < δ) (hδ : ∃ v, G.cutCap {v} = δ)
    {π : V → W} (hπ : Function.Surjective π)
    (hπX : ∀ u v, π u = π v → G.Joined (univ.filter fun e => δ / 3 < hi G ord e) u v)
    (hn : 1 < Fintype.card V) {aQ : ℝ} (haQ : 1 < Fintype.card W →
      (G.quotient π).minCut ≤ aQ ∧ aQ ≤ 3 * (G.quotient π).minCut) :
    (G.minCut ≤ (if 1 < Fintype.card W then min δ aQ else δ) ∧
      (if 1 < Fintype.card W then min δ aQ else δ) ≤ 3 * G.minCut) ∧
    ∑ e ∈ univ.filter (fun e => ¬δ / 3 < hi G ord e), G.cap e ≤
      ((Fintype.card V : ℝ) - 1) * (δ / 3) := by
  have hk : 0 < δ / 3 := by positivity
  have : Nonempty V := ⟨(Fintype.exists_pair_of_one_lt_card hn).choose⟩
  refine ⟨matula_step (X := univ.filter fun e => δ / 3 < hi G ord e) (k := δ / 3)
    (fun e he S _ hc => k_le_cutCap_of_crossing hinj hloop hsimple hMA hk
      (by simp [Multigraph.boundary, hc]) (mem_filter.1 he).2) hπ hπX hn hδ (by linarith) haQ,
    contracted_light hinj hloop hsimple hk.le⟩

end

end ExactMinCut.Graph

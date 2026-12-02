import Mathlib
import ExactMinCut.Section08.ForestCount

/-!
# Forests, tree paths, and maximum spanning trees

Paper reference: §7 ("Let `T` be a maximum spanning tree for these priorities … The equality uses
the threshold connectivity property of `T`") and §8.3 (Kruskal characterization).

* `card_add_compCount_ge`: `n ≤ |F| + c(F)` for every edge set.
* `IsForest F`: `|F| + c(F) = n`; a spanning tree is a forest (`IsSpanningTree.isForest`).
* `forest_erase_not_joined`: removing an edge of a forest separates its endpoints.
* `pathSet T u v`: the edges `f ∈ T` whose removal separates `u` and `v` (the tree path).
  For a forest joining `u, v`: `pathSet` joins `u, v` and is contained in every joining subset
  (`joined_pathSet`, `pathSet_subset`), hence `joined_filter_iff_pathSet`.
* `IsMaxST w T`: `T` is a spanning tree of maximum total weight.
* `exchange`: the cut/cycle exchange property `w e ≤ w f` whenever `f ∈ T` lies on the tree path
  between the endpoints of `e`.
* `threshold_connectivity`: for every upward-closed predicate `P` (e.g. `q ≤ w`), the edges
  satisfying `P` connect `u, v` iff the tree edges satisfying `P` do iff every tree-path edge
  satisfies `P`.
-/

namespace ExactMinCut.Graph

open Finset Classical ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E)

/-- `n ≤ |F| + c(F)`: each edge lowers the component count by at most one. -/
theorem card_add_compCount_ge (F : Finset E) : Fintype.card V ≤ F.card + compCount G F := by
  induction F using Finset.induction_on with
  | empty => simp [compCount_empty]
  | insert e F he ih =>
    rw [card_insert_of_notMem he]
    by_cases hj : G.Joined F (G.ends e).1 (G.ends e).2
    · rw [compCount_insert_of_joined hj]; omega
    · have := compCount_insert_of_not_joined hj; omega

/-- A forest: `|F| + c(F) = n`. -/
def Multigraph.IsForest (G : Multigraph V E) (F : Finset E) : Prop := F.card + compCount G F = Fintype.card V

variable {G}

/-- Removing an edge of a forest separates its endpoints. -/
theorem forest_erase_not_joined {F : Finset E} (hF : G.IsForest F) {f : E} (hf : f ∈ F) :
    ¬G.Joined (F.erase f) (G.ends f).1 (G.ends f).2 := by
  intro hj
  have h1 := compCount_insert_of_joined hj
  rw [insert_erase hf] at h1
  have h2 := card_erase_add_one hf
  have h3 := card_add_compCount_ge G (F.erase f)
  unfold Multigraph.IsForest at hF
  omega

/-- If `S ⊆ T` joins `a, b` but `S ∖ {f}` does not, then `T ∖ {f}` does not either (`T` a forest). -/
theorem forest_cut {T S : Finset E} (hT : G.IsForest T) (hS : S ⊆ T) {f : E} (hf : f ∈ S)
    {a b : V} (hj : G.Joined S a b) (hn : ¬G.Joined (S.erase f) a b) :
    ¬G.Joined (T.erase f) a b := by
  intro hT'
  have hfT := forest_erase_not_joined hT (hS hf)
  have hsub : S.erase f ⊆ T.erase f := erase_subset_erase f hS
  rw [← insert_erase hf, joined_insert_iff] at hj
  rcases hj with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hn h
  · apply hfT
    exact joined_trans G (joined_symm G (joined_mono G hsub h1))
      (joined_trans G hT' (joined_symm G (joined_mono G hsub h2)))
  · apply hfT
    exact joined_trans G (joined_mono G hsub h2)
      (joined_trans G (joined_symm G hT') (joined_mono G hsub h1))

/-- The tree path: edges of `T` whose removal separates `u` and `v`. -/
def pathSet (T : Finset E) (u v : V) : Finset E := T.filter fun f => ¬G.Joined (T.erase f) u v

variable (G) in
/-- Every subset of `T` joining `u, v` contains the tree path. -/
theorem pathSet_subset {T F : Finset E} (hFT : F ⊆ T) {u v : V} (hF : G.Joined F u v) :
    pathSet (G := G) T u v ⊆ F := by
  intro f hf
  rw [pathSet, mem_filter] at hf
  by_contra hfF
  exact hf.2 (joined_mono G (fun x hx => mem_erase.2 ⟨fun h => by subst h; exact hfF hx, hFT hx⟩) hF)

/-- A minimum-cardinality subset of `T` joining `u, v`. -/
lemma exists_min_joining {T : Finset E} {u v : V} (h : G.Joined T u v) :
    ∃ F ⊆ T, G.Joined F u v ∧ ∀ F' ⊆ T, G.Joined F' u v → F.card ≤ F'.card := by
  have hne : (T.powerset.filter fun F => G.Joined F u v).Nonempty :=
    ⟨T, mem_filter.2 ⟨mem_powerset_self T, h⟩⟩
  obtain ⟨F, hF, hmin⟩ := exists_min_image _ card hne
  rw [mem_filter, mem_powerset] at hF
  exact ⟨F, hF.1, hF.2, fun F' hF' hj => hmin F' (mem_filter.2 ⟨mem_powerset.2 hF', hj⟩)⟩

/-- In a forest joining `u, v`, the tree path joins `u, v`. -/
theorem joined_pathSet {T : Finset E} (hT : G.IsForest T) {u v : V} (h : G.Joined T u v) :
    G.Joined (pathSet (G := G) T u v) u v := by
  obtain ⟨F, hFT, hF, hmin⟩ := exists_min_joining h
  refine joined_mono G (fun f hf => ?_) hF
  rw [pathSet, mem_filter]
  refine ⟨hFT hf, forest_cut hT hFT hf hF fun hj => ?_⟩
  have := hmin (F.erase f) ((erase_subset f F).trans hFT) hj
  have := card_erase_of_mem hf
  have := card_pos.2 ⟨f, hf⟩
  omega

/-- **Tree-path characterization of connectivity in a forest.** -/
theorem joined_filter_iff_pathSet {T : Finset E} (hT : G.IsForest T) {u v : V}
    (h : G.Joined T u v) (P : E → Prop) :
    G.Joined (T.filter P) u v ↔ ∀ f ∈ pathSet (G := G) T u v, P f := by
  constructor
  · intro hj f hf
    exact (mem_filter.1 (pathSet_subset G (filter_subset P T) hj hf)).2
  · intro hP
    refine joined_mono G (fun f hf => ?_) (joined_pathSet hT h)
    exact mem_filter.2 ⟨(mem_filter.1 hf).1, hP f hf⟩

/-! ### Spanning trees -/

lemma spans_of_compCount_le_one {F : Finset E} (h : compCount G F ≤ 1) : G.Spans F := by
  intro u v
  have hu : comp G F u ∈ comps G F := mem_comps.2 ⟨u, rfl⟩
  have hv : comp G F v ∈ comps G F := mem_comps.2 ⟨v, rfl⟩
  exact comp_eq_iff.1 (card_le_one.1 h _ hu _ hv)

lemma compCount_le_one_of_spans {F : Finset E} (h : G.Spans F) : compCount G F ≤ 1 := by
  refine card_le_one.2 fun C hC D hD => ?_
  obtain ⟨u, rfl⟩ := mem_comps.1 hC
  obtain ⟨v, rfl⟩ := mem_comps.1 hD
  exact comp_eq_iff.2 (h u v)

lemma compCount_pos [Nonempty V] (F : Finset E) : 0 < compCount G F :=
  card_pos.2 (comps_nonempty G F)

/-- A spanning tree is a forest. -/
theorem IsSpanningTree.isForest {T : Finset E} (hT : G.IsSpanningTree T) : G.IsForest T := by
  obtain ⟨hs, -, hc⟩ := hT
  have : Nonempty V := by
    rw [← Fintype.card_pos_iff]; omega
  have h1 := compCount_le_one_of_spans hs
  have h2 := compCount_pos (G := G) T
  unfold Multigraph.IsForest
  omega

/-! ### Maximum spanning trees (within an edge set `X`) -/

/-- `T ⊆ X` is a spanning tree of maximum total weight among spanning trees inside `X`. -/
def Multigraph.IsMaxSTOn (G : Multigraph V E) (X : Finset E) (w : E → ℝ) (T : Finset E) : Prop :=
  T ⊆ X ∧ G.IsSpanningTree T ∧ ∀ T' ⊆ X, G.IsSpanningTree T' → ∑ e ∈ T', w e ≤ ∑ e ∈ T, w e

/-- `T` is a spanning tree of maximum total weight. -/
def Multigraph.IsMaxST (G : Multigraph V E) (w : E → ℝ) (T : Finset E) : Prop :=
  G.IsSpanningTree T ∧ ∀ T', G.IsSpanningTree T' → ∑ e ∈ T', w e ≤ ∑ e ∈ T, w e

lemma IsMaxST.on {w : E → ℝ} {T : Finset E} (hT : G.IsMaxST w T) : G.IsMaxSTOn univ w T :=
  ⟨subset_univ _, hT.1, fun T' _ h => hT.2 T' h⟩

/-- **Exchange property.** If `f ∈ T`, `e ∈ X`, and removing `f` separates the endpoints of `e`,
then `w e ≤ w f`. -/
theorem exchange_on {X : Finset E} {w : E → ℝ} {T : Finset E} (hT : G.IsMaxSTOn X w T) {e f : E}
    (heX : e ∈ X) (hf : f ∈ T) (he : ¬G.Joined (T.erase f) (G.ends e).1 (G.ends e).2) :
    w e ≤ w f := by
  by_cases heT : e ∈ T
  · by_cases hef : e = f
    · rw [hef]
    · exact absurd (joined_of_mem G (mem_erase.2 ⟨hef, heT⟩)) he
  have heT' : e ∉ T.erase f := fun h => heT (mem_of_mem_erase h)
  obtain ⟨hTX, ⟨hs, hloop, hc⟩, hmax⟩ := hT
  have hfor : G.IsForest T := IsSpanningTree.isForest ⟨hs, hloop, hc⟩
  -- `T ∖ {f}` has two components
  have hsep := forest_erase_not_joined hfor hf
  have h1 := compCount_insert_of_not_joined hsep
  rw [insert_erase hf] at h1
  have h2 := compCount_insert_of_not_joined he
  have hT1 := compCount_le_one_of_spans hs
  have hspan : G.Spans (insert e (T.erase f)) :=
    spans_of_compCount_le_one (by omega)
  have hST : G.IsSpanningTree (insert e (T.erase f)) := by
    refine ⟨hspan, fun g hg => ?_, ?_⟩
    · rcases mem_insert.1 hg with rfl | hg
      · intro hEq; exact he (hEq ▸ joined_refl G _ _)
      · exact hloop g (mem_of_mem_erase hg)
    · rw [card_insert_of_notMem heT', card_erase_of_mem hf]
      have := card_pos.2 ⟨f, hf⟩
      omega
  have hle := hmax _ (insert_subset heX ((erase_subset f T).trans hTX)) hST
  rw [sum_insert heT'] at hle
  have := add_sum_erase T w hf
  linarith

theorem exchange {w : E → ℝ} {T : Finset E} (hT : G.IsMaxST w T) {e f : E} (hf : f ∈ T)
    (he : ¬G.Joined (T.erase f) (G.ends e).1 (G.ends e).2) : w e ≤ w f :=
  exchange_on (IsMaxST.on hT) (mem_univ e) hf he

/-- **Threshold connectivity of a maximum spanning tree.** For every upward-closed predicate `P`
(`w e ≤ w f` and `P e` imply `P f`), two vertices are joined by the edges of `X` satisfying `P` iff
they are joined by the tree edges satisfying `P`. -/
theorem threshold_connectivity_on {X : Finset E} {w : E → ℝ} {T : Finset E}
    (hT : G.IsMaxSTOn X w T) (P : E → Prop) (hP : ∀ e f, w e ≤ w f → P e → P f) {u v : V} :
    G.Joined (X.filter P) u v ↔ G.Joined (T.filter P) u v := by
  refine ⟨fun h => ?_, joined_mono G (fun f hf =>
    mem_filter.2 ⟨hT.1 (mem_filter.1 hf).1, (mem_filter.1 hf).2⟩)⟩
  refine joined_lift G (fun e he => ?_) h
  have heX := (mem_filter.1 he).1
  have hPe := (mem_filter.1 he).2
  by_contra hn
  set H := T.filter P
  set Lo := T.filter fun f => ¬P f
  have hfor : G.IsForest T := IsSpanningTree.isForest hT.2.1
  -- a minimum set of light tree edges completing the connection
  have hne : (Lo.powerset.filter fun X => G.Joined (H ∪ X) (G.ends e).1 (G.ends e).2).Nonempty := by
    refine ⟨Lo, mem_filter.2 ⟨mem_powerset_self _, ?_⟩⟩
    have : H ∪ Lo = T := filter_union_filter_not_eq P T
    rw [this]; exact hT.2.1.1 _ _
  obtain ⟨Y, hY, hmin⟩ := exists_min_image _ card hne
  rw [mem_filter, mem_powerset] at hY
  obtain ⟨f, hfY⟩ : Y.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hn (by simpa using hY.2)
  have hfLo := hY.1 hfY
  have hfP : ¬P f := (mem_filter.1 hfLo).2
  have hfT : f ∈ T := (mem_filter.1 hfLo).1
  have hfH : f ∉ H := fun h => hfP (mem_filter.1 h).2
  have hsub : H ∪ Y ⊆ T := union_subset (filter_subset _ _)
    (hY.1.trans (filter_subset _ _))
  have herase : (H ∪ Y).erase f = H ∪ Y.erase f := by
    rw [erase_union_distrib, erase_eq_of_notMem hfH]
  have hn' : ¬G.Joined ((H ∪ Y).erase f) (G.ends e).1 (G.ends e).2 := by
    rw [herase]
    intro hj
    have := hmin (Y.erase f) (mem_filter.2 ⟨mem_powerset.2 ((erase_subset f Y).trans hY.1), hj⟩)
    have := card_erase_of_mem hfY
    have := card_pos.2 ⟨f, hfY⟩
    omega
  have hcut := forest_cut hfor hsub (mem_union_right _ hfY) hY.2 hn'
  exact hfP (hP e f (exchange_on hT heX hfT hcut) hPe)

theorem threshold_connectivity {w : E → ℝ} {T : Finset E} (hT : G.IsMaxST w T) (P : E → Prop)
    (hP : ∀ e f, w e ≤ w f → P e → P f) {u v : V} :
    G.Joined (univ.filter P) u v ↔ G.Joined (T.filter P) u v :=
  threshold_connectivity_on (IsMaxST.on hT) P hP

/-- **Threshold connectivity, tree-path form.** -/
theorem threshold_connectivity_path {w : E → ℝ} {T : Finset E} (hT : G.IsMaxST w T)
    (P : E → Prop) (hP : ∀ e f, w e ≤ w f → P e → P f) (u v : V) :
    G.Joined (univ.filter P) u v ↔ ∀ f ∈ pathSet (G := G) T u v, P f := by
  rw [threshold_connectivity hT P hP]
  exact joined_filter_iff_pathSet (IsSpanningTree.isForest hT.1) (hT.1.1 u v) P

/-! ### Distinct weights: the Kruskal characterization and uniqueness -/

/-- **Kruskal's characterization.** With weights distinct on `X`, an edge `e ∈ X` belongs to a
maximum spanning tree inside `X` iff its endpoints are not joined by heavier edges of `X`. -/
theorem mem_maxST_iff {X : Finset E} {w : E → ℝ} {T : Finset E} (hT : G.IsMaxSTOn X w T)
    (hw : Set.InjOn w X) {e : E} (heX : e ∈ X) :
    e ∈ T ↔ ¬G.Joined (X.filter fun f => w e < w f) (G.ends e).1 (G.ends e).2 := by
  have hP : ∀ a b, w a ≤ w b → w e < w a → w e < w b := fun a b hab ha => ha.trans_le hab
  rw [threshold_connectivity_on hT _ hP,
    joined_filter_iff_pathSet (IsSpanningTree.isForest hT.2.1) (hT.2.1.1 _ _)]
  constructor
  · intro heT hall
    have hmem : e ∈ pathSet (G := G) T (G.ends e).1 (G.ends e).2 :=
      mem_filter.2 ⟨heT, forest_erase_not_joined (IsSpanningTree.isForest hT.2.1) heT⟩
    exact lt_irrefl _ (hall e hmem)
  · intro hn
    by_contra heT
    apply hn
    intro f hf
    obtain ⟨hfT, hsep⟩ := mem_filter.1 hf
    have hle := exchange_on hT heX hfT hsep
    have hne : w e ≠ w f := fun h => heT ((hw heX (hT.1 hfT) h) ▸ hfT)
    exact lt_of_le_of_ne hle hne

/-- **Uniqueness** of the maximum spanning tree under distinct weights. -/
theorem maxST_unique {X : Finset E} {w : E → ℝ} {T T' : Finset E} (hT : G.IsMaxSTOn X w T)
    (hT' : G.IsMaxSTOn X w T') (hw : Set.InjOn w X) : T = T' := by
  ext e
  by_cases heX : e ∈ X
  · rw [mem_maxST_iff hT hw heX, mem_maxST_iff hT' hw heX]
  · exact ⟨fun h => absurd (hT.1 h) heX, fun h => absurd (hT'.1 h) heX⟩

end

end ExactMinCut.Graph

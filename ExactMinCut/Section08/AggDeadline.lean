import Mathlib
import ExactMinCut.Section08.AggStep
import ExactMinCut.MSTPriority

/-!
# The aggregated step: pair identifiers, deadlines `L/τ_e`, Lemmas 7.1–7.2 on pairs, (9)

Paper reference: Lemma 7.1 (maximum spanning tree of the pair priorities), Lemma 7.2 (grouping by
a path-minimum tree edge, "ties are broken consistently by tree-edge identifiers"), §8.2 (the
group `E_f` of original edges whose pair is assigned to `f`; count `Pois(L c_a/κ_f)`), Lemma 8.3
(inequality (9)).

* **Pair identifiers** (`pairId ι f`: the least identifier of an original of `f`; injective for
  injective `ι`), the induced linear order `pairLinOrder`, and the tie-break listing `pairIdsBy`
  (all pairs, increasing identifier).
* **Transfer** between the pair tree and its representatives (`reps_to_pair`), and
  **`aggA_eq`**: for representatives in their fibers, the deadline of a non-loop original `a` is the
  connection time of its pair in the pair tree; **`aggA_eq_pathMin`**: it is `L/κ_{f(pr a)}` with
  `f(pr a)` the path-minimum tree pair of Lemma 7.2, and `κ_{f(pr a)} = τ_{pr a}`;
  `aggA_parallel`: parallel originals share one deadline.
* **Grouping** `origGroup`: originals grouped by their pair's chosen tree pair; disjoint, covering
  the non-loop edges, with deadline `L/κ_f` (`origGroup_deadline`).
* **Lemma 7.1 on pairs**: `aggTree_isSpanningTree` and `lemma_7_1_pairs` (`aggTree` is a maximum
  spanning tree of `pairG` for the pair priorities, by `MSTPriority.mstSel_isMaxST`).
* **Inequality (9)**: `agg_count_bound`: `E_R ∑_a c_a A_a ≤ 2L(n−1)` (loops dropped).
-/

namespace ExactMinCut.AggDeadline

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section10.AlgStepFinal ExactMinCut.MSTMain ExactMinCut.Bridge82 ExactMinCut.AggStep
open scoped ENNReal

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Multigraph V E}

/-! ### Pair identifiers -/

section Ids

variable (ι : E → ℕ)

lemma fiber_nonempty (f : Pairs G) :
    ((univ.filter fun a : NL G => prA G a = f).image fun a => ι a.1).Nonempty := by
  obtain ⟨a, ha⟩ := prA_surj G f
  exact ⟨ι a.1, mem_image.2 ⟨a, by simp [ha], rfl⟩⟩

/-- **The identifier of a pair**: the least identifier of its originals. -/
def pairId (f : Pairs G) : ℕ :=
  ((univ.filter fun a : NL G => prA G a = f).image fun a => ι a.1).min' (fiber_nonempty ι f)

lemma pairId_spec (f : Pairs G) : ∃ a : NL G, prA G a = f ∧ ι a.1 = pairId ι f := by
  have := min'_mem _ (fiber_nonempty ι f)
  obtain ⟨a, ha, he⟩ := mem_image.1 this
  exact ⟨a, (mem_filter.1 ha).2, he⟩

lemma pairId_le (a : NL G) : pairId ι (prA G a) ≤ ι a.1 :=
  min'_le _ _ (mem_image.2 ⟨a, by simp, rfl⟩)

variable {ι}

lemma pairId_injective (hι : Function.Injective ι) : Function.Injective (pairId (G := G) ι) := by
  intro f g h
  obtain ⟨a, ha, hia⟩ := pairId_spec ι f
  obtain ⟨b, hb, hib⟩ := pairId_spec ι g
  have hab : a = b := Subtype.ext (hι (by rw [hia, hib, h]))
  rw [← ha, ← hb, hab]

/-- **The linear order of pairs by identifier.** -/
@[instance_reducible] def pairLinOrder (hι : Function.Injective ι) : LinearOrder (Pairs G) :=
  LinearOrder.lift' (pairId ι) (pairId_injective hι)

variable (ι) (G) in
/-- **The pair tie-break listing**: all pairs by increasing identifier. -/
def pairIdsBy : List (Pairs G) :=
  (univ : Finset (Pairs G)).toList.mergeSort fun f g => decide (pairId ι f ≤ pairId ι g)

lemma mem_pairIdsBy (f : Pairs G) : f ∈ pairIdsBy G ι := by
  simp [pairIdsBy]

lemma pairIdsBy_nodup : (pairIdsBy G ι).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

lemma pairIdsBy_sorted (hι : Function.Injective ι) :
    (pairIdsBy G ι).Pairwise fun f g => pairId ι f < pairId ι g := by
  have h := List.pairwise_mergeSort
    (le := fun f g => decide (pairId (G := G) ι f ≤ pairId ι g))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
    (fun a b => by
      rcases le_total (pairId (G := G) ι a) (pairId ι b) with h | h <;> simp [h])
    (univ : Finset (Pairs G)).toList
  refine (h.and pairIdsBy_nodup).imp ?_
  rintro f g ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1
  exact lt_of_le_of_ne h1 fun he => h2 (pairId_injective hι he)

end Ids

/-! ### Transfer between the pair tree and its representatives -/

section Transfer

lemma joined_sym2 {X : Type*} [Fintype X] [DecidableEq X] (H : Multigraph V X) {F : Finset X}
    {u v u' v' : V} (h : s(u, v) = s(u', v')) (hj : H.Joined F u v) : H.Joined F u' v' := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hj
  · exact joined_symm H hj

lemma pairG_sym2 (f : Pairs G) :
    s(((pairG G).ends f).1, ((pairG G).ends f).2) = f.1 := pairOf_rep0 G f

lemma pairG_ends_ne (f : Pairs G) : ((pairG G).ends f).1 ≠ ((pairG G).ends f).2 :=
  (rep0 G f).2

lemma rep_sym2 (ω : (Pairs G → ℕ) × (Pairs G → NL G)) (hf : ∀ f, prA G (ω.2 f) = f)
    (g : Pairs G) : pairOf G (ω.2 g).1 = g.1 :=
  congrArg Subtype.val (hf g)

/-- Connectivity through representatives transfers to the pair tree. -/
lemma reps_to_pair (ω : (Pairs G → ℕ) × (Pairs G → NL G)) (hf : ∀ f, prA G (ω.2 f) = f)
    {T : Finset (Pairs G)} {u v : V} (h : G.Joined (T.image fun f => (ω.2 f).1) u v) :
    (pairG G).Joined T u v := by
  induction h with
  | refl => exact joined_refl _ _ _
  | tail _ hab ih =>
    obtain ⟨e, he, h1⟩ := hab
    obtain ⟨g, hgT, rfl⟩ := mem_image.1 he
    have hs : s(((pairG G).ends g).1, ((pairG G).ends g).2) =
        s((G.ends (ω.2 g).1).1, (G.ends (ω.2 g).1).2) := by
      rw [pairG_sym2]; exact (rep_sym2 ω hf g).symm
    have hg := joined_of_mem (pairG G) hgT
    rcases h1 with h1 | h1
    · rw [h1] at hs; exact joined_trans _ ih (joined_sym2 _ hs hg)
    · rw [h1] at hs
      exact joined_trans _ ih (joined_symm _ (joined_sym2 _ hs hg))

variable [Nonempty E]

lemma aggTr_filter (K : ℕ) (ids : List (Pairs G)) (ω : (Pairs G → ℕ) × (Pairs G → NL G))
    (hf : ∀ f, prA G (ω.2 f) = f) (y : ℝ) :
    (aggTr G K ids ω).filter (fun a => aggTimes G K ω a ≤ y) =
      ((aggTree G K ids ω).filter fun g => timesU (pairG G).cap K (ω.1, id) g ≤ y).image
        fun f => (ω.2 f).1 := by
  ext e
  simp only [aggTr, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, hy⟩
    exact ⟨g, ⟨hg, by rwa [aggTimes_rep K ω g (hf g)] at hy⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hy⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, by rwa [aggTimes_rep K ω g (hf g)]⟩

lemma connT_congr_set {S S' : Finset ℝ} (h : S = S') :
    (if h : S.Nonempty then S.min' h else 1) = (if h : S'.Nonempty then S'.min' h else 1) := by
  subst h; rfl

/-- **The deadline of a non-loop original is its pair's connection time in the pair tree.** -/
theorem aggA_eq (K : ℕ) (ids : List (Pairs G)) (ω : (Pairs G → ℕ) × (Pairs G → NL G))
    (hf : ∀ f, prA G (ω.2 f) = f) (a : E) (ha : (G.ends a).1 ≠ (G.ends a).2) :
    aggA G K ids ω a =
      connT (pairG G) (aggTree G K ids ω) (timesU (pairG G).cap K (ω.1, id)) (prA G ⟨a, ha⟩) := by
  have himg : (aggTr G K ids ω).image (aggTimes G K ω) =
      (aggTree G K ids ω).image (timesU (pairG G).cap K (ω.1, id)) := by
    unfold aggTr
    rw [image_image]
    refine image_congr fun g _ => ?_
    exact aggTimes_rep K ω g (hf g)
  have hs : s((G.ends a).1, (G.ends a).2) =
      s(((pairG G).ends (prA G ⟨a, ha⟩)).1, ((pairG G).ends (prA G ⟨a, ha⟩)).2) := by
    rw [pairG_sym2]; rfl
  have hP : ∀ y, G.Joined ((aggTr G K ids ω).filter fun f => aggTimes G K ω f ≤ y)
      (G.ends a).1 (G.ends a).2 ↔ (pairG G).Joined ((aggTree G K ids ω).filter
        fun f => timesU (pairG G).cap K (ω.1, id) f ≤ y)
        ((pairG G).ends (prA G ⟨a, ha⟩)).1 ((pairG G).ends (prA G ⟨a, ha⟩)).2 := by
    intro y
    rw [aggTr_filter K ids ω hf y]
    constructor
    · intro h
      exact joined_sym2 _ hs (reps_to_pair ω hf h)
    · intro h
      exact joined_sym2 _ hs.symm (joined_pair_to_reps ω hf h)
  unfold aggA connT
  apply connT_congr_set
  rw [himg]
  exact filter_congr fun y _ => hP y

/-- **Parallel originals share one deadline.** -/
theorem aggA_parallel (K : ℕ) (ids : List (Pairs G)) (ω : (Pairs G → ℕ) × (Pairs G → NL G))
    (hf : ∀ f, prA G (ω.2 f) = f) {a b : E} (ha : (G.ends a).1 ≠ (G.ends a).2)
    (hb : (G.ends b).1 ≠ (G.ends b).2) (h : pairOf G a = pairOf G b) :
    aggA G K ids ω a = aggA G K ids ω b := by
  rw [aggA_eq K ids ω hf a ha, aggA_eq K ids ω hf b hb]
  congr 1
  exact Subtype.ext h

/-- Every non-loop original's pair has a chosen path-minimum tree pair. -/
lemma pathMinSel_isSome_pair (K : ℕ) {ids : List (Pairs G)} (hids : ∀ f, f ∈ ids)
    (ω : (Pairs G → ℕ) × (Pairs G → NL G)) (w : Pairs G → ℝ) (ι : Pairs G → ℕ) (e : Pairs G) :
    (pathMinSel (pairG G) w ι (aggTree G K ids ω) e).isSome := by
  have : Nonempty (Pairs G) := ⟨e⟩
  exact (pathMinSel_isSome_iff (mstSel_isForest (pairG G) K ids (ω.1, id))
    (mstSel_joined (pairG G) K hids (ω.1, id) e)).2 (pairG_ends_ne e)

/-- **The deadline is `L/τ_e`.** For representatives in their fibers, the deadline of a non-loop
original `a` is `1024K/κ_f` with `f` the path-minimum tree pair chosen for `pr a` (Lemma 7.2),
and `κ_f` is the path minimum `τ_{pr a}` (`Section07.tau` on the pair graph). -/
theorem aggA_eq_pathMin (hpos : ∀ a, 0 < G.cap a) (K : ℕ) {ids : List (Pairs G)}
    (hids : ∀ f, f ∈ ids) (ω : (Pairs G → ℕ) × (Pairs G → NL G)) (hf : ∀ f, prA G (ω.2 f) = f)
    (ι : Pairs G → ℕ) (a : E) (ha : (G.ends a).1 ≠ (G.ends a).2) {f : Pairs G}
    (hsel : pathMinSel (pairG G) (Section07.priorityWeight (pairG G).cap ω.1) ι
      (aggTree G K ids ω) (prA G ⟨a, ha⟩) = some f) :
    aggA G K ids ω a = 1024 * K / Section07.priorityWeight (pairG G).cap ω.1 f ∧
      Section07.tau (pairG G) (pairG G).cap (aggTree G K ids ω) ω.1 (prA G ⟨a, ha⟩) =
        ENNReal.ofReal (Section07.priorityWeight (pairG G).cap ω.1 f) := by
  have : Nonempty (Pairs G) := ⟨f⟩
  rw [aggA_eq K ids ω hf a ha]
  exact connT_timesU (G := pairG G) (pairCap_pos hpos) K (ω.1, id)
    (mstSel_isForest (pairG G) K ids (ω.1, id))
    (mstSel_joined (pairG G) K hids (ω.1, id) _) hsel

end Transfer

/-! ### Lemma 7.2 grouping of the originals -/

section Group

variable [Nonempty E] (K : ℕ) (ids : List (Pairs G)) (ω : (Pairs G → ℕ) × (Pairs G → NL G))
  (ι : Pairs G → ℕ)

/-- **The group `E_f`**: the non-loop originals whose pair is assigned to the tree pair `f`. -/
def origGroup (f : Pairs G) : Finset E :=
  univ.filter fun a => ∃ ha : (G.ends a).1 ≠ (G.ends a).2,
    pathMinSel (pairG G) (Section07.priorityWeight (pairG G).cap ω.1) ι (aggTree G K ids ω)
      (prA G ⟨a, ha⟩) = some f

lemma origGroup_disjoint {f f' : Pairs G} (h : f ≠ f') :
    Disjoint (origGroup K ids ω ι f) (origGroup K ids ω ι f') := by
  rw [Finset.disjoint_left]
  intro a h1 h2
  obtain ⟨ha, e1⟩ := (mem_filter.1 h1).2
  obtain ⟨ha', e2⟩ := (mem_filter.1 h2).2
  rw [e1] at e2
  exact h (Option.some.inj e2)

lemma mem_tree_of_mem_origGroup {f : Pairs G} {a : E} (h : a ∈ origGroup K ids ω ι f) :
    f ∈ aggTree G K ids ω := by
  obtain ⟨ha, e⟩ := (mem_filter.1 h).2
  exact (mem_filter.1 (pathMinSel_spec e).1).1

/-- **The groups cover exactly the non-loop originals.** -/
theorem biUnion_origGroup {ids : List (Pairs G)} (hids : ∀ f, f ∈ ids) :
    (aggTree G K ids ω).biUnion (origGroup K ids ω ι) =
      univ.filter fun a => (G.ends a).1 ≠ (G.ends a).2 := by
  ext a
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨f, -, h⟩
    exact (mem_filter.1 h).2.1
  · intro ha
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1
      (pathMinSel_isSome_pair K hids ω (Section07.priorityWeight (pairG G).cap ω.1) ι
        (prA G ⟨a, ha⟩))
    have hmem : a ∈ origGroup K ids ω ι f := mem_filter.2 ⟨mem_univ _, ha, hf⟩
    exact ⟨f, mem_tree_of_mem_origGroup K ids ω ι hmem, hmem⟩

/-- **The originals of group `E_f` have deadline `L/κ_f`** (their count is `Pois(L c_a/κ_f)`,
`Bridge82.paper_total_law`). -/
theorem origGroup_deadline (hpos : ∀ a, 0 < G.cap a) {ids : List (Pairs G)} (hids : ∀ f, f ∈ ids)
    (hf : ∀ f, prA G (ω.2 f) = f) {f : Pairs G} {a : E} (h : a ∈ origGroup K ids ω ι f) :
    aggA G K ids ω a = 1024 * K / Section07.priorityWeight (pairG G).cap ω.1 f := by
  obtain ⟨ha, e⟩ := (mem_filter.1 h).2
  exact (aggA_eq_pathMin hpos K hids ω hf ι a ha e).1

end Group

/-! ### Lemma 7.1 on pairs -/

section L71

variable [Nonempty E]

/-- The pair graph spans when `G` does. -/
lemma pairG_spans (hsp : G.Spans univ) : (pairG G).Spans univ := by
  intro u v
  have key : ∀ e : E, (pairG G).Joined univ (G.ends e).1 (G.ends e).2 := by
    intro e
    by_cases he : (G.ends e).1 = (G.ends e).2
    · rw [he]; exact joined_refl _ _ _
    · have hs : s(((pairG G).ends (prA G ⟨e, he⟩)).1, ((pairG G).ends (prA G ⟨e, he⟩)).2) =
          s((G.ends e).1, (G.ends e).2) := by rw [pairG_sym2]; rfl
      exact joined_sym2 _ hs (joined_of_mem _ (mem_univ _))
  have h := hsp u v
  induction h with
  | refl => exact joined_refl _ _ _
  | tail _ hab ih =>
    obtain ⟨e, -, h1 | h1⟩ := hab
    · have := key e; rw [h1] at this; exact joined_trans _ ih this
    · have := key e; rw [h1] at this; exact joined_trans _ ih (joined_symm _ this)

omit [Nonempty E] in
/-- The Kruskal pass is a forest (no nonemptiness assumption). -/
lemma kruskal_isForest' {X : Type} [Fintype X] [DecidableEq X] (H : Multigraph V X)
    (l : List X) : H.IsForest (kruskal H l) := by
  induction l using List.reverseRecOn with
  | nil => simp [kruskal, Multigraph.IsForest, compCount_empty]
  | append_singleton l e ih =>
    rw [kruskal_snoc]
    unfold kstepE
    split_ifs with hj
    · exact ih
    · have hnot : e ∉ kruskal H l := fun he => hj (joined_of_mem H he)
      have h1 := compCount_insert_of_not_joined (G := H) hj
      unfold Multigraph.IsForest at ih ⊢
      rw [card_insert_of_notMem hnot]
      omega

/-- **The pair tree is a spanning tree of the pair graph** (when `G` spans). -/
theorem aggTree_isSpanningTree [Nonempty V] (hsp : G.Spans univ) (K : ℕ) {ids : List (Pairs G)}
    (hids : ∀ f, f ∈ ids) (ω : (Pairs G → ℕ) × (Pairs G → NL G)) :
    (pairG G).IsSpanningTree (aggTree G K ids ω) := by
  have hspan : (pairG G).Spans (aggTree G K ids ω) := by
    intro u v
    unfold aggTree mstSel
    rw [joined_kruskal]
    have : (ids.mergeSort fun a b => decide (timesU (pairG G).cap K (ω.1, id) a ≤
        timesU (pairG G).cap K (ω.1, id) b)).toFinset = univ := by
      ext f; simp [hids f]
    rw [this]; exact pairG_spans hsp u v
  refine ⟨hspan, fun e _ => pairG_ends_ne e, ?_⟩
  have h1 : (pairG G).IsForest (aggTree G K ids ω) := kruskal_isForest' _ _
  have h2 := compCount_le_one_of_spans hspan
  have h3 := compCount_pos (G := pairG G) (aggTree G K ids ω)
  unfold Multigraph.IsForest at h1
  omega

/-- **Lemma 7.1 for the aggregated step**: the pair tree is a maximum spanning tree of the pair
priorities `κ_e = 2^{R_e} c_e`, hence `E ∑_e c_e/τ_e ≤ 2(n−1)` over the pairs, and the threshold
identities. -/
theorem lemma_7_1_pairs [Nonempty V] (hsp : G.Spans univ) {K : ℕ} (hK : 1 ≤ K)
    (hpos : ∀ a, 0 < G.cap a) {ids : List (Pairs G)} (hnd : ids.Nodup) (hids : ∀ f, f ∈ ids) :
    (∀ ω, (pairG G).IsMaxST (Section07.priorityWeight (pairG G).cap ω.1)
      (aggTree G K ids ω)) ∧
    (∫⁻ R, ∑ e, ENNReal.ofReal ((pairG G).cap e) /
        Section07.tau (pairG G) (pairG G).cap (mstSel (pairG G) K ids (R, id)) R e
        ∂(Section07.priorityLaw (E := Pairs G)) ≤ 2 * ((Fintype.card V : ℝ≥0∞) - 1)) := by
  have hst : ∃ T, (pairG G).IsSpanningTree T :=
    ⟨_, aggTree_isSpanningTree hsp K hids ((fun _ => 0), fun f => rep0 G f)⟩
  refine ⟨fun ω => ?_, (MSTPriority.lemma_7_1_mst (pairG G) hK (pairCap_pos hpos) hnd hids hst).1⟩
  exact MSTPriority.mstSel_isMaxST (pairG G) hK (pairCap_pos hpos) hnd hids (ω.1, id) hst

end L71

/-! ### Inequality (9) -/

section Count

variable [Nonempty E]

/-- **Inequality (9) of Lemma 8.3 for the aggregated step.** For representatives in their fibers
and `G` spanning: the expected total mean of the §8.2 counts, `E_R ∑_a c_a A_a` with the loops'
deadlines dropped (`A_a = L/κ_{f(pr a)}` on non-loops, `0` on loops), is at most `2L(n−1)`. -/
theorem agg_count_bound [Nonempty V] (hsp : G.Spans univ) {K : ℕ} (hK : 1 ≤ K)
    (hpos : ∀ a, 0 < G.cap a) {ids : List (Pairs G)} (hnd : ids.Nodup) (hids : ∀ f, f ∈ ids)
    (ρ : Pairs G → NL G) (hρ : ∀ f, prA G (ρ f) = f) :
    ∫⁻ R, ∑ a, ENNReal.ofReal (G.cap a * dropA (loops G) (aggA G K ids (R, ρ)) a)
        ∂(Section07.priorityLaw (E := Pairs G)) ≤
      ENNReal.ofReal (1024 * K) * (2 * ((Fintype.card V : ℝ≥0∞) - 1)) := by
  have hK0 : (0 : ℝ) < 1024 * K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hpt : ∀ R, ∑ a, ENNReal.ofReal (G.cap a * dropA (loops G) (aggA G K ids (R, ρ)) a) =
      ENNReal.ofReal (1024 * K) * ∑ e, ENNReal.ofReal ((pairG G).cap e) /
        Section07.tau (pairG G) (pairG G).cap (mstSel (pairG G) K ids (R, id)) R e := by
    intro R
    -- each non-loop original contributes `L · c_a / τ_{pr a}`; loops contribute `0`
    have hterm : ∀ a, ENNReal.ofReal (G.cap a * dropA (loops G) (aggA G K ids (R, ρ)) a) =
        if ha : (G.ends a).1 ≠ (G.ends a).2 then ENNReal.ofReal (1024 * K) *
          (ENNReal.ofReal (G.cap a) / Section07.tau (pairG G) (pairG G).cap
            (mstSel (pairG G) K ids (R, id)) R (prA G ⟨a, ha⟩)) else 0 := by
      intro a
      by_cases ha : (G.ends a).1 ≠ (G.ends a).2
      · rw [dite_eq_left ha]
        have hnl : a ∉ loops G := by simp [loops, ha]
        simp only [dropA, hnl, ite_false]
        obtain ⟨f, hfs⟩ := Option.isSome_iff_exists.1
          (pathMinSel_isSome_pair K hids (R, ρ) (Section07.priorityWeight (pairG G).cap R)
            (fun _ => 0) (prA G ⟨a, ha⟩))
        obtain ⟨h1, h2⟩ := aggA_eq_pathMin hpos K hids (R, ρ) hρ (fun _ => 0) a ha hfs
        have h2' : Section07.tau (pairG G) (pairG G).cap (mstSel (pairG G) K ids (R, id)) R
            (prA G ⟨a, ha⟩) = ENNReal.ofReal (Section07.priorityWeight (pairG G).cap R f) := h2
        have hw : 0 < Section07.priorityWeight (pairG G).cap R f := by
          show 0 < 2 ^ R f * (pairG G).cap f; have := pairCap_pos hpos f; positivity
        rw [h1, h2', ← ENNReal.ofReal_div_of_pos hw, ← ENNReal.ofReal_mul hK0.le]
        congr 1
        ring
      · rw [dite_eq_right ha]
        have hl : a ∈ loops G := by simp only [loops, mem_filter, mem_univ, true_and]; push Not at ha; exact ha
        simp [dropA, hl]
    simp_rw [hterm]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun a => (G.ends a).1 ≠ (G.ends a).2)]
    have h0 : ∑ x : {a : E // ¬((G.ends a).1 ≠ (G.ends a).2)},
        (if ha : (G.ends x.1).1 ≠ (G.ends x.1).2 then ENNReal.ofReal (1024 * K) *
          (ENNReal.ofReal (G.cap x.1) / Section07.tau (pairG G) (pairG G).cap
            (mstSel (pairG G) K ids (R, id)) R (prA G ⟨x.1, ha⟩)) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => dite_eq_right x.2
    rw [h0, add_zero]
    have h1 : ∀ x : NL G, (if ha : (G.ends x.1).1 ≠ (G.ends x.1).2 then ENNReal.ofReal (1024 * K) *
          (ENNReal.ofReal (G.cap x.1) / Section07.tau (pairG G) (pairG G).cap
            (mstSel (pairG G) K ids (R, id)) R (prA G ⟨x.1, ha⟩)) else 0) =
        ENNReal.ofReal (1024 * K) * (ENNReal.ofReal (G.cap x.1) *
          (Section07.tau (pairG G) (pairG G).cap (mstSel (pairG G) K ids (R, id)) R (prA G x))⁻¹) :=
      fun x => by rw [dite_eq_left x.2, div_eq_mul_inv]
    rw [Fintype.sum_congr _ _ h1, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise (univ : Finset (NL G)) (prA G)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [div_eq_mul_inv]
    have hfib : ∀ x ∈ univ.filter (fun x : NL G => prA G x = e),
        ENNReal.ofReal (G.cap x.1) * (Section07.tau (pairG G) (pairG G).cap
          (mstSel (pairG G) K ids (R, id)) R (prA G x))⁻¹ =
        ENNReal.ofReal (G.cap x.1) * (Section07.tau (pairG G) (pairG G).cap
          (mstSel (pairG G) K ids (R, id)) R e)⁻¹ := fun x hx => by
      rw [(mem_filter.1 hx).2]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ => G.cap_nonneg x.1)]
    rfl
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact (lemma_7_1_pairs hsp hK hpos hnd hids).2

end Count

end

end ExactMinCut.AggDeadline

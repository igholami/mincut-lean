import Mathlib
import ExactMinCut.Graph.KKT

/-!
# The Karger–Klein–Tarjan recursion: correctness for every coin outcome

Maximum-spanning-forest convention, weights `w` injective. Contraction is represented by an
accumulated edge set `B` (the contracted forest), so the whole recursion lives in one graph.

* `msfOf B Y`: edges `e ∈ Y` whose ends are not joined by `B` together with the heavier edges of
  `Y` — the maximum spanning forest of `Y` after contracting `B`. With `B = ∅` and `Y = X` spanning,
  it is the maximum spanning tree on `X` (`msfOf_eq_maxST`).
* `msfOf_light` (sampling filter): for any sample `S ⊆ Y`, the maximum spanning forest of `Y` equals
  that of the edges of `Y` that are light for `msfOf B S`.
* `msf_acyclic` / `msfOf_contract` (contraction): for `B' ⊆ msfOf B Y`,
  `msfOf B Y = B' ∪ msfOf (B ∪ B') (Y \ B')`.
* `boruvka_mem_msfOf`: the heaviest edge of `Y` leaving a `B`-component lies in `msfOf B Y`;
  `boruvkaSel` collects them.
* `kkt`: the recursion (Borůvka selection, contraction, sample with coins at this node, recursive
  call on the sample, light filter, recursive call on the light edges), indexed by a depth budget
  and a coin tree `ω : List Bool → E → Bool` (node address ↦ sample bits). At budget `0` it returns
  `msfOf` directly.
* `kkt_correct`: for every budget, every node address and **every coin assignment**, the output is
  exactly `msfOf B Y`; `kkt_maxST`: from `B = ∅` on a spanning edge set, the output is the maximum
  spanning tree.

Not covered here: a machine-model program for the recursion and its expected-cost bound.
-/

namespace ExactMinCut.Graph.KKTRec

open Finset Classical ExactMinCut.Section08 ExactMinCut.Graph

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E) (w : E → ℝ)

/-- The edges of `Y` heavier than `e`. -/
def heavier (Y : Finset E) (e : E) : Finset E := Y.filter fun f => w e < w f

/-- The maximum spanning forest of `Y` after contracting `B`. -/
def msfOf (B Y : Finset E) : Finset E :=
  Y.filter fun e => ¬G.Joined (B ∪ heavier w Y e) (G.ends e).1 (G.ends e).2

/-- The edges of `Y` light for `F` (after contracting `B`). -/
def lightB (B F Y : Finset E) : Finset E :=
  Y.filter fun e => ¬G.Joined (B ∪ heavier w F e) (G.ends e).1 (G.ends e).2

variable {G w}

lemma msfOf_subset (B Y : Finset E) : msfOf G w B Y ⊆ Y := filter_subset _ _

lemma heavier_mono {Y Y' : Finset E} (h : Y ⊆ Y') (e : E) : heavier w Y e ⊆ heavier w Y' e :=
  filter_subset_filter _ h

/-- **Threshold connectivity.** Every edge of `Y` has its ends joined by `B` and the edges of the
forest that are at least as heavy. -/
lemma ends_joined_msf (B Y : Finset E) : ∀ n, ∀ f ∈ Y, (heavier w Y f).card = n →
    G.Joined (B ∪ (msfOf G w B Y).filter fun g => w f ≤ w g) (G.ends f).1 (G.ends f).2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hn
  by_cases hA : f ∈ msfOf G w B Y
  · exact joined_of_mem G (mem_union_right _ (mem_filter.2 ⟨hA, le_refl _⟩))
  · have hj : G.Joined (B ∪ heavier w Y f) (G.ends f).1 (G.ends f).2 := by
      by_contra h; exact hA (mem_filter.2 ⟨hf, h⟩)
    refine joined_lift G (fun g hg => ?_) hj
    rcases mem_union.1 hg with hgB | hgH
    · exact joined_of_mem G (mem_union_left _ hgB)
    · obtain ⟨hgY, hlt⟩ := mem_filter.1 hgH
      have hsub : heavier w Y g ⊂ heavier w Y f := by
        refine ⟨fun x hx => ?_, fun h => ?_⟩
        · obtain ⟨hxY, hx⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨hxY, hlt.trans hx⟩
        · exact lt_irrefl _ (mem_filter.1 (h hgH)).2
      have := ih _ (hn ▸ card_lt_card hsub) g hgY rfl
      refine joined_mono G (union_subset_union (subset_refl _) ?_) this
      intro x hx
      obtain ⟨hxA, hx⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hxA, hlt.le.trans hx⟩

lemma ends_joined_msf' (B Y : Finset E) {f : E} (hf : f ∈ Y) :
    G.Joined (B ∪ (msfOf G w B Y).filter fun g => w f ≤ w g) (G.ends f).1 (G.ends f).2 :=
  ends_joined_msf B Y _ f hf rfl

/-! ### The sampling filter -/

/-- **Light filter.** For any sample `S ⊆ Y`, discarding the edges that are heavy for the forest of
`S` does not change the maximum spanning forest. -/
theorem msfOf_light {B S Y : Finset E} (hS : S ⊆ Y) :
    msfOf G w B Y = msfOf G w B (lightB G w B (msfOf G w B S) Y) := by
  set F := msfOf G w B S
  set L := lightB G w B F Y
  have hFS : F ⊆ S := msfOf_subset B S
  have hLY : L ⊆ Y := filter_subset _ _
  have hFL : F ⊆ L := by
    intro f hf
    have hfS := hFS hf
    refine mem_filter.2 ⟨hS hfS, fun hj => ?_⟩
    exact (mem_filter.1 hf).2
      (joined_mono G (union_subset_union (subset_refl _) (heavier_mono hFS f)) hj)
  ext e
  constructor
  · intro he
    obtain ⟨heY, hn⟩ := mem_filter.1 he
    have heL : e ∈ L := mem_filter.2 ⟨heY, fun hj => hn (joined_mono G
      (union_subset_union (subset_refl _) (heavier_mono (hFS.trans hS) e)) hj)⟩
    exact mem_filter.2 ⟨heL, fun hj => hn (joined_mono G
      (union_subset_union (subset_refl _) (heavier_mono hLY e)) hj)⟩
  · intro he
    obtain ⟨heL, hn⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨hLY heL, fun hj => hn ?_⟩
    refine joined_lift G (fun g hg => ?_) hj
    rcases mem_union.1 hg with hgB | hgH
    · exact joined_of_mem G (mem_union_left _ hgB)
    · obtain ⟨hgY, hlt⟩ := mem_filter.1 hgH
      by_cases hgL : g ∈ L
      · exact joined_of_mem G (mem_union_right _ (mem_filter.2 ⟨hgL, hlt⟩))
      · have hgj : G.Joined (B ∪ heavier w F g) (G.ends g).1 (G.ends g).2 := by
          by_contra h; exact hgL (mem_filter.2 ⟨hgY, h⟩)
        refine joined_mono G (union_subset_union (subset_refl _) ?_) hgj
        intro x hx
        obtain ⟨hxF, hx⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨hFL hxF, hlt.trans hx⟩

/-! ### Acyclicity and contraction -/

variable (G) in
lemma kruskal_mono_append (l l' : List E) : kruskal G l ⊆ kruskal G (l ++ l') := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' e ih =>
    rw [← List.append_assoc, kruskal_snoc]
    unfold kstepE
    split_ifs
    · exact ih
    · exact ih.trans (subset_insert _ _)

/-- An edge of the forest lies in the Kruskal pass over `B` followed by `Y` sorted by decreasing
weight. -/
lemma mem_kruskal_of_msf {B Y : Finset E} {lB lY : List E}
    (hlB : lB.toFinset = B) (hlY : lY.toFinset = Y) (hsort : lY.Pairwise fun a b => w b < w a)
    {e : E} (he : e ∈ msfOf G w B Y) : e ∈ kruskal G (lB ++ lY) := by
  obtain ⟨heY, hn⟩ := mem_filter.1 he
  have helY : e ∈ lY := List.mem_toFinset.1 (hlY ▸ heY)
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem helY
  rw [hsplit, List.pairwise_append] at hsort
  obtain ⟨hs1, hs2, hcross⟩ := hsort
  have hpre : (lB ++ l1).toFinset = B ∪ heavier w Y e := by
    ext x
    simp only [List.toFinset_append, mem_union, List.mem_toFinset, hlB]
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · refine Or.inr (mem_filter.2 ⟨?_, hcross x hx e (List.mem_cons_self)⟩)
        rw [← hlY, hsplit]; simp [hx]
    · rintro (hx | hx)
      · exact Or.inl hx
      · obtain ⟨hxY, hlt⟩ := mem_filter.1 hx
        rw [← hlY, hsplit] at hxY
        simp only [List.toFinset_append, mem_union, List.mem_toFinset, List.toFinset_cons,
          mem_insert] at hxY
        rcases hxY with hx1 | rfl | hx2
        · exact Or.inr hx1
        · exact absurd hlt (lt_irrefl _)
        · rw [List.pairwise_cons] at hs2
          exact absurd (hs2.1 x hx2) (not_lt.2 hlt.le)
  have hstep : e ∈ kruskal G (lB ++ l1 ++ [e]) := by
    rw [kruskal_snoc]
    unfold kstepE
    split_ifs with hk
    · rw [joined_kruskal, hpre] at hk; exact absurd hk hn
    · exact mem_insert_self _ _
  have := kruskal_mono_append G (lB ++ l1 ++ [e]) l2
  rw [hsplit]
  have heq : lB ++ l1 ++ [e] ++ l2 = lB ++ (l1 ++ e :: l2) := by simp
  rw [heq] at this
  exact this hstep

/-- **Acyclicity.** Removing a forest edge separates its ends, even with `B` contracted. -/
theorem msf_acyclic (hw : Function.Injective w) {B Y : Finset E} (hd : Disjoint B Y) {e : E}
    (he : e ∈ msfOf G w B Y) :
    ¬G.Joined (B ∪ (msfOf G w B Y).erase e) (G.ends e).1 (G.ends e).2 := by
  obtain ⟨lY, hlY, hsort⟩ := exists_sorted_list Y (hw.injOn)
  set lB := B.toList
  have hlB : lB.toFinset = B := toList_toFinset B
  set K := kruskal G (lB ++ lY)
  have hK : G.IsForest K := kruskal_card_add_compCount G (lB ++ lY)
  have heK : e ∈ K := mem_kruskal_of_msf hlB hlY hsort he
  have heB : e ∉ B := fun h => disjoint_left.1 hd h (msfOf_subset B Y he)
  have hKB : kruskal G lB ⊆ K := kruskal_mono_append G lB lY
  intro hj
  apply forest_erase_not_joined hK heK
  refine joined_lift G (fun g hg => ?_) hj
  rcases mem_union.1 hg with hgB | hgA
  · have hjB : G.Joined (kruskal G lB) (G.ends g).1 (G.ends g).2 := by
      rw [joined_kruskal, hlB]; exact joined_of_mem G hgB
    refine joined_mono G (fun x hx => mem_erase.2 ⟨fun hxe => ?_, hKB hx⟩) hjB
    subst hxe
    exact heB (hlB ▸ List.mem_toFinset.2 (List.mem_toFinset.1 (kruskal_subset G lB hx)))
  · obtain ⟨hge, hgA⟩ := mem_erase.1 hgA
    exact joined_of_mem G (mem_erase.2 ⟨hge, mem_kruskal_of_msf hlB hlY hsort hgA⟩)

/-- **Contraction.** If `B' ⊆ msfOf B Y`, the forest is `B'` together with the forest of the
remaining edges after contracting `B'` as well. -/
theorem msfOf_contract (hw : Function.Injective w) {B Y B' : Finset E} (hd : Disjoint B Y)
    (hB' : B' ⊆ msfOf G w B Y) :
    msfOf G w B Y = B' ∪ msfOf G w (B ∪ B') (Y \ B') := by
  set A := msfOf G w B Y
  ext e
  by_cases heB' : e ∈ B'
  · exact ⟨fun _ => mem_union_left _ heB', fun _ => hB' heB'⟩
  rw [mem_union, or_iff_right heB']
  constructor
  · intro he
    have heY := msfOf_subset B Y he
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨heY, heB'⟩, fun hj => msf_acyclic hw hd he ?_⟩
    refine joined_lift G (fun g hg => ?_) hj
    rcases mem_union.1 hg with hg1 | hgH
    · rcases mem_union.1 hg1 with hgB | hgB'
      · exact joined_of_mem G (mem_union_left _ hgB)
      · refine joined_of_mem G (mem_union_right _ (mem_erase.2 ⟨fun h => ?_, hB' hgB'⟩))
        subst h; exact heB' hgB'
    · obtain ⟨hgY, hlt⟩ := mem_filter.1 hgH
      refine joined_mono G (union_subset_union (subset_refl _) ?_)
        (ends_joined_msf' (G := G) (w := w) B Y (mem_sdiff.1 hgY).1)
      intro x hx
      obtain ⟨hxA, hx⟩ := mem_filter.1 hx
      refine mem_erase.2 ⟨fun h => ?_, hxA⟩
      subst h; exact absurd (hlt.trans_le hx) (lt_irrefl _)
  · intro he
    obtain ⟨heY, hn⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨(mem_sdiff.1 heY).1, fun hj => hn ?_⟩
    refine joined_mono G (fun g hg => ?_) hj
    rcases mem_union.1 hg with hgB | hgH
    · exact mem_union_left _ (mem_union_left _ hgB)
    · obtain ⟨hgY, hlt⟩ := mem_filter.1 hgH
      by_cases hgB' : g ∈ B'
      · exact mem_union_left _ (mem_union_right _ hgB')
      · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hgY, hgB'⟩, hlt⟩)

/-! ### Borůvka selection -/

lemma exists_crosses_of_joined' {F : Finset E} {S : Finset V} {a b : V}
    (h : G.Joined F a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ e ∈ F, G.Crosses S e := by
  induction h with
  | refl => exact absurd ha hb
  | @tail y z _ hst ih =>
    by_cases hy : y ∈ S
    · obtain ⟨e, he, hends⟩ := hst
      refine ⟨e, he, ?_⟩
      rcases hends with h | h <;> simp [Multigraph.Crosses, h, hy, hb]
    · exact ih hy

lemma not_crosses_comp {B : Finset E} {v : V} {g : E} (hg : g ∈ B) :
    ¬G.Crosses (comp G B v) g := by
  intro hc
  unfold Multigraph.Crosses at hc
  have hj := joined_of_mem G hg
  apply hc
  apply propext
  constructor
  · intro h1; exact mem_comp.2 (joined_trans G (mem_comp.1 h1) hj)
  · intro h2; exact mem_comp.2 (joined_trans G (mem_comp.1 h2) (joined_symm G hj))

/-- **Borůvka.** The heaviest edge of `Y` leaving a `B`-component belongs to the forest. -/
theorem boruvka_mem_msfOf {B Y : Finset E} {v : V} {e : E} (heY : e ∈ Y)
    (hc : G.Crosses (comp G B v) e)
    (hmax : ∀ f ∈ Y, G.Crosses (comp G B v) f → w f ≤ w e) : e ∈ msfOf G w B Y := by
  refine mem_filter.2 ⟨heY, fun hj => ?_⟩
  have key : ∀ {a b : V}, G.Joined (B ∪ heavier w Y e) a b → a ∈ comp G B v →
      b ∉ comp G B v → False := by
    intro a b hab ha hb
    obtain ⟨g, hg, hgc⟩ := exists_crosses_of_joined' hab ha hb
    rcases mem_union.1 hg with hgB | hgH
    · exact not_crosses_comp hgB hgc
    · obtain ⟨hgY, hlt⟩ := mem_filter.1 hgH
      exact absurd (hmax g hgY hgc) (not_le.2 hlt)
  unfold Multigraph.Crosses at hc
  by_cases h1 : (G.ends e).1 ∈ comp G B v
  · have h2 : (G.ends e).2 ∉ comp G B v := fun h2 => hc (by simp [h1, h2])
    exact key hj h1 h2
  · have h2 : (G.ends e).2 ∈ comp G B v := by
      by_contra h2; exact hc (by simp [h1, h2])
    exact key (joined_symm G hj) h2 h1

variable (G w) in
/-- One Borůvka round: for every vertex, the heaviest edge of `Y` leaving its `B`-component. -/
def boruvkaSel (B Y : Finset E) : Finset E :=
  Y.filter fun e => ∃ v, G.Crosses (comp G B v) e ∧
    ∀ f ∈ Y, G.Crosses (comp G B v) f → w f ≤ w e

theorem boruvkaSel_subset (B Y : Finset E) : boruvkaSel G w B Y ⊆ msfOf G w B Y := by
  intro e he
  obtain ⟨heY, v, hc, hmax⟩ := mem_filter.1 he
  exact boruvka_mem_msfOf heY hc hmax

variable (G w) in
/-- Two Borůvka rounds: a round on `Y`, then a round on the rest with the first round contracted. -/
def boruvka2Sel (B Y : Finset E) : Finset E :=
  boruvkaSel G w B Y ∪ boruvkaSel G w (B ∪ boruvkaSel G w B Y) (Y \ boruvkaSel G w B Y)

theorem boruvka2Sel_subset (hw : Function.Injective w) {B Y : Finset E} (hd : Disjoint B Y) :
    boruvka2Sel G w B Y ⊆ msfOf G w B Y := by
  have h1 := boruvkaSel_subset (G := G) (w := w) B Y
  rw [msfOf_contract hw hd h1]
  exact union_subset_union (subset_refl _) (boruvkaSel_subset _ _)

/-! ### The recursion -/

variable (G w) in
/-- **The KKT recursion** with a Borůvka selection rule `bsel`, a depth budget and a coin tree
`ω : List Bool → E → Bool` (the node at address `p` samples edge `e` iff `ω p e`). Each level:
select `B' = bsel B Y`, contract it, sample the remaining edges with this node's coins, recurse on
the sample (left child), keep the edges light for the returned forest, recurse on them (right
child), and return `B'` with the right result. At budget `0` the forest is returned directly. -/
def kkt (bsel : Finset E → Finset E → Finset E) :
    ℕ → List Bool → (List Bool → E → Bool) → Finset E → Finset E → Finset E
  | 0, _, _, B, Y => msfOf G w B Y
  | d + 1, p, ω, B, Y =>
    let B' := bsel B Y
    let B₁ := B ∪ B'
    let Y₁ := Y \ B'
    let S := Y₁.filter fun e => ω p e
    let F := kkt bsel d (false :: p) ω B₁ S
    B' ∪ kkt bsel d (true :: p) ω B₁ (lightB G w B₁ F Y₁)

/-- **Correctness for every coin outcome.** If the selection rule always picks forest edges, the
recursion returns exactly the maximum spanning forest, for every budget, node and coin tree. -/
theorem kkt_correct (hw : Function.Injective w) (bsel : Finset E → Finset E → Finset E)
    (hsel : ∀ B Y, bsel B Y ⊆ msfOf G w B Y) :
    ∀ d p ω B Y, Disjoint B Y → kkt G w bsel d p ω B Y = msfOf G w B Y := by
  intro d
  induction d with
  | zero => intro p ω B Y _; rfl
  | succ d ih =>
    intro p ω B Y hd
    have hB'Y : bsel B Y ⊆ Y := (hsel B Y).trans (msfOf_subset B Y)
    have hd₁ : Disjoint (B ∪ bsel B Y) (Y \ bsel B Y) := by
      refine disjoint_union_left.2 ⟨disjoint_of_subset_right sdiff_subset hd, ?_⟩
      exact disjoint_sdiff
    simp only [kkt]
    set B₁ := B ∪ bsel B Y
    set Y₁ := Y \ bsel B Y
    set S := Y₁.filter fun e => ω p e
    have hSY : S ⊆ Y₁ := filter_subset _ _
    rw [ih (false :: p) ω B₁ S (disjoint_of_subset_right hSY hd₁)]
    rw [ih (true :: p) ω B₁ (lightB G w B₁ (msfOf G w B₁ S) Y₁)
      (disjoint_of_subset_right (filter_subset _ _) hd₁)]
    rw [← msfOf_light hSY]
    exact (msfOf_contract hw hd (hsel B Y)).symm

/-- With Borůvka selection. -/
theorem kkt_boruvka_correct (hw : Function.Injective w) (d : ℕ) (p : List Bool)
    (ω : List Bool → E → Bool) {B Y : Finset E} (hd : Disjoint B Y) :
    kkt G w (boruvkaSel G w) d p ω B Y = msfOf G w B Y :=
  kkt_correct hw _ boruvkaSel_subset d p ω B Y hd

/-- **Correctness with two Borůvka rounds per level** (the selection of the KKT algorithm). The
selection only has to be correct on disjoint inputs, which the recursion maintains. -/
theorem kkt_correct' (hw : Function.Injective w) (bsel : Finset E → Finset E → Finset E)
    (hsel : ∀ B Y, Disjoint B Y → bsel B Y ⊆ msfOf G w B Y) :
    ∀ d p ω B Y, Disjoint B Y → kkt G w bsel d p ω B Y = msfOf G w B Y := by
  intro d
  induction d with
  | zero => intro p ω B Y _; rfl
  | succ d ih =>
    intro p ω B Y hd
    have hd₁ : Disjoint (B ∪ bsel B Y) (Y \ bsel B Y) := by
      refine disjoint_union_left.2 ⟨disjoint_of_subset_right sdiff_subset hd, ?_⟩
      exact disjoint_sdiff
    simp only [kkt]
    set B₁ := B ∪ bsel B Y
    set Y₁ := Y \ bsel B Y
    set S := Y₁.filter fun e => ω p e
    have hSY : S ⊆ Y₁ := filter_subset _ _
    rw [ih (false :: p) ω B₁ S (disjoint_of_subset_right hSY hd₁)]
    rw [ih (true :: p) ω B₁ (lightB G w B₁ (msfOf G w B₁ S) Y₁)
      (disjoint_of_subset_right (filter_subset _ _) hd₁)]
    rw [← msfOf_light hSY]
    exact (msfOf_contract hw hd (hsel B Y hd)).symm

/-- KKT with two Borůvka rounds per level returns the forest for every coin tree. -/
theorem kkt_boruvka2_correct (hw : Function.Injective w) (d : ℕ) (p : List Bool)
    (ω : List Bool → E → Bool) {B Y : Finset E} (hd : Disjoint B Y) :
    kkt G w (boruvka2Sel G w) d p ω B Y = msfOf G w B Y :=
  kkt_correct' hw _ (fun _ _ h => boruvka2Sel_subset hw h) d p ω B Y hd

/-- The forest with nothing contracted is the maximum spanning tree. -/
theorem msfOf_eq_maxST {X T : Finset E} (hT : G.IsMaxSTOn X w T) (hw : Set.InjOn w X) :
    msfOf G w ∅ X = T := by
  ext e
  by_cases heX : e ∈ X
  · rw [mem_maxST_iff hT hw heX]
    simp only [msfOf, mem_filter, heX, true_and, heavier, empty_union]
  · constructor
    · intro he; exact absurd (msfOf_subset ∅ X he) heX
    · intro he; exact absurd (hT.1 he) heX

/-- **KKT (two Borůvka rounds per level) computes the maximum spanning tree for every coin
outcome.** -/
theorem kkt2_maxST (hw : Function.Injective w) {X T : Finset E} (hT : G.IsMaxSTOn X w T)
    (d : ℕ) (p : List Bool) (ω : List Bool → E → Bool) :
    kkt G w (boruvka2Sel G w) d p ω ∅ X = T := by
  rw [kkt_boruvka2_correct hw d p ω (disjoint_empty_left X), msfOf_eq_maxST hT hw.injOn]

/-- **KKT computes the maximum spanning tree for every coin outcome.** -/
theorem kkt_maxST (hw : Function.Injective w) {X T : Finset E} (hT : G.IsMaxSTOn X w T)
    (d : ℕ) (p : List Bool) (ω : List Bool → E → Bool) :
    kkt G w (boruvkaSel G w) d p ω ∅ X = T := by
  rw [kkt_boruvka_correct hw d p ω (disjoint_empty_left X), msfOf_eq_maxST hT hw.injOn]

end

end ExactMinCut.Graph.KKTRec

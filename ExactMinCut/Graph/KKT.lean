import Mathlib
import ExactMinCut.Graph.Boruvka

/-!
# The Karger–Klein–Tarjan recursion: correctness and size ingredients

External result used by Lemma 7.2 and Lemma 8.4 (expected-linear minimum spanning trees). This file
collects the mathematical facts behind the recursion of Karger, Klein and Tarjan, in the
maximum-spanning-tree convention of this repository with weights distinct on the edge set `X`.

**Existence and uniqueness.**
* `exists_sorted_list`: every edge set with distinct weights can be listed in strictly decreasing
  weight order.
* `kruskal_isSpanningTree`: the Kruskal pass over a list whose edges span is a spanning tree.
* `maxST_eq_kruskal`: if `X` spans, the maximum spanning tree on `X` exists, is unique, and is the
  Kruskal pass over the sorted list of `X`.

**Recursion steps.**
* `maxST_contract_eq` (Borůvka/contraction): if `B ⊆ T` and `π` has the fibres of `B`, then
  `T = B ∪ T'` for the maximum spanning tree `T'` of the quotient graph on `X \ B`.
* `maxST_lightFor` (sampling filter): for any `F ⊆ X` (e.g. the forest of a sample), discarding the
  `F`-heavy edges keeps the maximum spanning tree: `T` is the maximum spanning tree of the `F`-light
  edges `lightFor F X`, and is the only one.

**Sizes.**
* `two_mul_compCount_union_le`: one Borůvka step on top of a partition at least halves the number
  of components; `two_boruvka_steps`: two steps leave at most `n/4` components.
* `Ex_sample_card`: the sample has expected size `p·|X|`; `kkt_light_half`: with `p = 1/2` the
  expected number of light edges is at most `2(n − 1)`.
* `kkt_work_bound`: the work recurrence `W(m,n) ≤ c(m+n) + W(m₁,n₁) + W(m₂,n₂)` with
  `m₁ ≤ m/2`, `n₁ ≤ n/4`, `m₂ ≤ n/2`, `n₂ ≤ n/4` solves to `W(m,n) ≤ 2cm + 4cn`
  (`kkt_potential_step` is the linear step, which also holds for expected sizes by linearity).

The implementation of the recursion on the machine model and its running time are not covered.
-/

namespace ExactMinCut.Graph

open Finset Classical ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable {G : Multigraph V E}

/-! ### Sorted lists and Kruskal spanning trees -/

/-- Every edge set with distinct weights can be listed in strictly decreasing weight order. -/
theorem exists_sorted_list {w : E → ℝ} : ∀ X : Finset E, Set.InjOn w X →
    ∃ l : List E, l.toFinset = X ∧ l.Pairwise (fun a b => w b < w a) := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hw
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], by simp, List.Pairwise.nil⟩
    · obtain ⟨a, ha, hmax⟩ := X.exists_max_image w hne
      obtain ⟨l, hl, hsort⟩ := ih (X.erase a) (erase_ssubset ha)
        (hw.mono (Finset.coe_subset.2 (erase_subset a X)))
      refine ⟨a :: l, ?_, ?_⟩
      · rw [List.toFinset_cons, hl, insert_erase ha]
      · rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, hsort⟩
        have hbX : b ∈ X.erase a := hl ▸ List.mem_toFinset.2 hb
        have hle := hmax b (mem_of_mem_erase hbX)
        have hne : w b ≠ w a := fun h => (ne_of_mem_erase hbX) (hw (mem_of_mem_erase hbX) ha h)
        exact lt_of_le_of_ne hle hne

variable (G) in
/-- The Kruskal pass is a forest: `|F| + c(F) = n`. -/
lemma kruskal_card_add_compCount (l : List E) :
    (kruskal G l).card + compCount G (kruskal G l) = Fintype.card V := by
  induction l using List.reverseRecOn with
  | nil => simp [kruskal, compCount_empty]
  | append_singleton l e ih =>
    rw [kruskal_snoc]
    unfold kstepE
    split_ifs with hj
    · exact ih
    · have he : e ∉ kruskal G l := fun h => hj (joined_of_mem G h)
      have := compCount_insert_of_not_joined hj
      rw [card_insert_of_notMem he]
      omega

variable (G) in
/-- The Kruskal pass has no loops. -/
lemma kruskal_loopless (l : List E) : ∀ e ∈ kruskal G l, (G.ends e).1 ≠ (G.ends e).2 := by
  induction l using List.reverseRecOn with
  | nil => simp [kruskal]
  | append_singleton l e ih =>
    rw [kruskal_snoc]
    unfold kstepE
    split_ifs with hj
    · exact ih
    · intro f hf
      rcases mem_insert.1 hf with rfl | hf
      · intro heq; exact hj (heq ▸ joined_refl G _ _)
      · exact ih f hf

variable (G) in
/-- **The Kruskal pass over a spanning list is a spanning tree.** -/
theorem kruskal_isSpanningTree [Nonempty V] (l : List E) (hspan : G.Spans l.toFinset) :
    G.IsSpanningTree (kruskal G l) := by
  have hsp : G.Spans (kruskal G l) := fun u v => (joined_kruskal G l u v).2 (hspan u v)
  refine ⟨hsp, kruskal_loopless G l, ?_⟩
  have h1 := compCount_le_one_of_spans hsp
  have h2 := compCount_pos (G := G) (kruskal G l)
  have := kruskal_card_add_compCount G l
  omega

/-- A maximum spanning tree exists inside `X` as soon as some spanning tree does. -/
theorem exists_maxSTOn {X : Finset E} (w : E → ℝ) (hex : ∃ T ⊆ X, G.IsSpanningTree T) :
    ∃ T, G.IsMaxSTOn X w T := by
  set S := X.powerset.filter fun T => G.IsSpanningTree T
  have hne : S.Nonempty := by
    obtain ⟨T, hTX, hT⟩ := hex
    exact ⟨T, mem_filter.2 ⟨mem_powerset.2 hTX, hT⟩⟩
  obtain ⟨T, hT, hmax⟩ := S.exists_max_image (fun T => ∑ e ∈ T, w e) hne
  rw [mem_filter, mem_powerset] at hT
  exact ⟨T, hT.1, hT.2, fun T' hT' hsp => hmax T' (mem_filter.2 ⟨mem_powerset.2 hT', hsp⟩)⟩

variable (G) in
/-- **Existence, uniqueness, and the Kruskal description of the maximum spanning tree.** -/
theorem maxST_eq_kruskal [Nonempty V] {X : Finset E} {w : E → ℝ} (hw : Set.InjOn w X)
    (hspan : G.Spans X) :
    ∃ l : List E, l.toFinset = X ∧ l.Pairwise (fun a b => w b < w a) ∧
      G.IsMaxSTOn X w (kruskal G l) ∧ ∀ T, G.IsMaxSTOn X w T → T = kruskal G l := by
  obtain ⟨l, hl, hsort⟩ := exists_sorted_list X hw
  have hspan' : G.Spans l.toFinset := hl ▸ hspan
  have hK := kruskal_isSpanningTree G l hspan'
  obtain ⟨T, hT⟩ := exists_maxSTOn w ⟨kruskal G l, hl ▸ kruskal_subset G l, hK⟩
  have hTl : G.IsMaxSTOn l.toFinset w T := hl ▸ hT
  have heq := kruskal_eq_maxST hsort hTl
  refine ⟨l, hl, hsort, heq ▸ hT, fun T' hT' => ?_⟩
  exact kruskal_eq_maxST hsort (hl ▸ hT')

/-! ### The recursion steps -/

/-- A maximum spanning tree stays maximum inside any intermediate edge set. -/
lemma maxST_of_subset {X L : Finset E} {w : E → ℝ} {T : Finset E} (hT : G.IsMaxSTOn X w T)
    (hTL : T ⊆ L) (hLX : L ⊆ X) : G.IsMaxSTOn L w T :=
  ⟨hTL, hT.2.1, fun T' hT' hsp => hT.2.2 T' (hT'.trans hLX) hsp⟩

variable (G) in
/-- The `F`-light edges of `X`: endpoints not joined by heavier edges of `F`. -/
def lightFor (F X : Finset E) (w : E → ℝ) : Finset E :=
  X.filter fun e => ¬G.Joined (F.filter fun f => w e < w f) (G.ends e).1 (G.ends e).2

/-- **Discarding heavy edges keeps the maximum spanning tree.** For any `F ⊆ X` (e.g. the forest of
a random sample), `T` is the maximum spanning tree of the `F`-light edges, and the only one. -/
theorem maxST_lightFor {X F : Finset E} {w : E → ℝ} {T : Finset E} (hT : G.IsMaxSTOn X w T)
    (hw : Set.InjOn w X) (hFX : F ⊆ X) :
    G.IsMaxSTOn (lightFor G F X w) w T ∧
      ∀ T', G.IsMaxSTOn (lightFor G F X w) w T' → T' = T := by
  have hTL : T ⊆ lightFor G F X w := by
    intro e heT
    have heX := hT.1 heT
    refine mem_filter.2 ⟨heX, fun hj => ?_⟩
    have := (mem_maxST_iff hT hw heX).1 heT
    exact this (joined_mono G (filter_subset_filter _ hFX) hj)
  have hLX : lightFor G F X w ⊆ X := filter_subset _ _
  have hTL' := maxST_of_subset hT hTL hLX
  refine ⟨hTL', fun T' hT' => maxST_unique hT' hTL' (hw.mono (Finset.coe_subset.2 hLX))⟩

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Contraction step.** If `B ⊆ T` and `π` has the fibres of `B`, then `T = B ∪ T'` where `T'` is
the maximum spanning tree of the quotient graph on `X \ B`. -/
theorem maxST_contract_eq {X : Finset E} {w : E → ℝ} {T B : Finset E} (hT : G.IsMaxSTOn X w T)
    (hw : Set.InjOn w X) (hBT : B ⊆ T) {π : V → W}
    (hπ : ∀ u v, π u = π v ↔ G.Joined B u v) {T' : Finset E}
    (hT' : (G.quotient π).IsMaxSTOn (X \ B) w T') : T = B ∪ T' := by
  have hw' : Set.InjOn w (X \ B : Finset E) := hw.mono (Finset.coe_subset.2 sdiff_subset)
  ext f
  by_cases hfB : f ∈ B
  · exact ⟨fun _ => mem_union_left _ hfB, fun _ => hBT hfB⟩
  rw [mem_union, or_iff_right hfB]
  by_cases hfX : f ∈ X
  · have hfXB : f ∈ X \ B := mem_sdiff.2 ⟨hfX, hfB⟩
    rw [mem_maxST_iff_quotient hT hw hBT hπ hfX hfB,
      mem_maxST_iff (G := G.quotient π) hT' hw' hfXB]
    -- `B`-edges are loops of the quotient, so they do not change quotient connectivity
    have hloop : ∀ g ∈ B, ((G.quotient π).ends g).1 = ((G.quotient π).ends g).2 := by
      intro g hg
      exact (hπ _ _).2 (joined_of_mem G hg)
    apply not_congr
    constructor
    · intro hj
      refine joined_lift (G.quotient π) (fun g hg => ?_) hj
      obtain ⟨hgX, hlt⟩ := mem_filter.1 hg
      by_cases hgB : g ∈ B
      · rw [hloop g hgB]; exact joined_refl _ _ _
      · exact joined_of_mem _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hgX, hgB⟩, hlt⟩)
    · exact joined_mono _ (filter_subset_filter _ sdiff_subset)
  · constructor
    · intro hf; exact absurd (hT.1 hf) hfX
    · intro hf; exact absurd (sdiff_subset (hT'.1 hf)) hfX

/-! ### Sizes -/

/-- One Borůvka step on top of the partition of `F`: if every component of `F` has an edge of `B`
leaving it, the components of `F ∪ B` are at most half as many. -/
theorem two_mul_compCount_union_le {F B : Finset E}
    (hB : ∀ v, ∃ e ∈ B, G.Crosses (comp G F v) e) :
    2 * compCount G (F ∪ B) ≤ compCount G F := by
  -- the `F ∪ B`-component containing an `F`-component
  set f : Finset V → Finset V := fun C => univ.filter fun x => ∃ y ∈ C, G.Joined (F ∪ B) y x
  have hf : ∀ v, f (comp G F v) = comp G (F ∪ B) v := by
    intro v; ext x
    simp only [f, mem_filter, mem_univ, true_and, mem_comp]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact joined_trans G (joined_mono G subset_union_left hy) hyx
    · intro h; exact ⟨v, joined_refl G F v, h⟩
  have hmaps : ∀ C ∈ comps G F, f C ∈ comps G (F ∪ B) := by
    intro C hC
    obtain ⟨v, rfl⟩ := mem_comps.1 hC
    rw [hf]; exact mem_comps.2 ⟨v, rfl⟩
  have hfib := card_eq_sum_card_fiberwise hmaps
  have hge : ∀ D ∈ comps G (F ∪ B), 2 ≤ ((comps G F).filter fun C => f C = D).card := by
    intro D hD
    obtain ⟨v, rfl⟩ := mem_comps.1 hD
    obtain ⟨e, heB, hcross⟩ := hB v
    -- an endpoint inside `comp F v` and one outside
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, a ∈ comp G F v ∧ b ∉ comp G F v ∧
        G.Joined (F ∪ B) a b := by
      have hj := joined_of_mem G (mem_union_right F heB)
      unfold Multigraph.Crosses at hcross
      by_cases h1 : (G.ends e).1 ∈ comp G F v
      · have h2 : (G.ends e).2 ∉ comp G F v := fun h2 => hcross (propext ⟨fun _ => h2, fun _ => h1⟩)
        exact ⟨_, _, h1, h2, hj⟩
      · have h2 : (G.ends e).2 ∈ comp G F v := by
          by_contra h2; exact hcross (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
        exact ⟨_, _, h2, h1, joined_symm G hj⟩
    have hvb : G.Joined (F ∪ B) v b :=
      joined_trans G (joined_mono G subset_union_left (mem_comp.1 ha)) hab
    have hC0 : comp G F v ∈ (comps G F).filter fun C => f C = comp G (F ∪ B) v :=
      mem_filter.2 ⟨mem_comps.2 ⟨v, rfl⟩, hf v⟩
    have hC1 : comp G F b ∈ (comps G F).filter fun C => f C = comp G (F ∪ B) v := by
      refine mem_filter.2 ⟨mem_comps.2 ⟨b, rfl⟩, ?_⟩
      rw [hf]; exact (comp_eq_iff.2 hvb).symm
    have hne : comp G F b ≠ comp G F v := fun h => hb (h ▸ self_mem_comp F b)
    have := card_le_card (show ({comp G F v, comp G F b} : Finset (Finset V)) ⊆ _ by
      intro C hC
      rcases mem_insert.1 hC with rfl | hC
      · exact hC0
      · rw [mem_singleton.1 hC]; exact hC1)
    rwa [card_pair (Ne.symm hne)] at this
  unfold compCount
  rw [hfib]
  calc 2 * (comps G (F ∪ B)).card = ∑ _D ∈ comps G (F ∪ B), 2 := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum hge

lemma comp_empty (v : V) : comp G (∅ : Finset E) v = {v} := by
  ext x; rw [mem_comp, joined_empty_iff, mem_singleton, eq_comm]

/-- **Two Borůvka steps leave at most `n/4` components.** -/
theorem two_boruvka_steps {B₁ B₂ : Finset E} (hB₁ : ∀ v, ∃ e ∈ B₁, G.Crosses {v} e)
    (hB₂ : ∀ v, ∃ e ∈ B₂, G.Crosses (comp G B₁ v) e) :
    4 * compCount G (B₁ ∪ B₂) ≤ Fintype.card V := by
  have h1 := two_mul_compCount_union_le (G := G) (F := (∅ : Finset E)) (B := B₁) (fun v => by
    rw [comp_empty]; exact hB₁ v)
  rw [empty_union, compCount_empty] at h1
  have h2 := two_mul_compCount_union_le (F := B₁) (B := B₂) hB₂
  omega

/-- Linearity of `Ex` over finite sums. -/
lemma Ex_sum (p : ℝ) (X : Finset E) (f : E → (E → Bool) → ℝ) :
    Ex p (fun ω => ∑ e ∈ X, f e ω) = ∑ e ∈ X, Ex p (f e) := by
  unfold Ex; simp_rw [mul_sum]; exact sum_comm

/-- **The sample has expected size `p·|X|`.** -/
theorem Ex_sample_card (p : ℝ) (X : Finset E) :
    Ex p (fun ω => ((X.filter fun e => ω e = true).card : ℝ)) = p * X.card := by
  have h : ∀ ω : E → Bool, ((X.filter fun e => ω e = true).card : ℝ) =
      ∑ e ∈ X, if ω e = true then (1 : ℝ) else 0 := by
    intro ω; rw [card_filter]; push_cast; rfl
  simp_rw [h]
  rw [Ex_sum]
  have hone : ∀ e, Ex p (fun ω : E → Bool => if ω e = true then (1 : ℝ) else 0) = p := by
    intro e
    have := indep_flip p e (fun _ => (1 : ℝ)) (fun _ => rfl)
    rw [this]
    unfold Ex; simp [sum_prob]
  simp_rw [hone]
  rw [sum_const, nsmul_eq_mul, mul_comm]

variable (G) in
/-- **Light edges at `p = 1/2`:** the expected number of light edges is at most `2(n − 1)`. -/
theorem kkt_light_half [Nonempty V] (l : List E) (hl : l.Nodup) :
    Ex (1 / 2) (fun ω => (lightCount G ω l : ℝ)) ≤ 2 * ((Fintype.card V : ℝ) - 1) := by
  have := kkt_sampling G (p := 1 / 2) (by norm_num) (by norm_num) l hl
  linarith

/-! ### The work recurrence -/

/-- The linear potential step `c(m+n) + Φ(m₁,n₁) + Φ(m₂,n₂) ≤ Φ(m,n)` for `Φ = 2cm + 4cn`. It holds
equally for expected sizes, `Φ` being linear. -/
theorem kkt_potential_step {c m n m₁ n₁ m₂ n₂ : ℝ} (hc : 0 ≤ c) (hm₁ : m₁ ≤ m / 2)
    (hn₁ : n₁ ≤ n / 4) (hm₂ : m₂ ≤ n / 2) (hn₂ : n₂ ≤ n / 4) :
    c * (m + n) + (2 * c * m₁ + 4 * c * n₁) + (2 * c * m₂ + 4 * c * n₂) ≤ 2 * c * m + 4 * c * n := by
  nlinarith [mul_le_mul_of_nonneg_left hm₁ hc, mul_le_mul_of_nonneg_left hn₁ hc,
    mul_le_mul_of_nonneg_left hm₂ hc, mul_le_mul_of_nonneg_left hn₂ hc]

/-- **The KKT work recurrence solves to `2cm + 4cn`.** -/
theorem kkt_work_bound {c : ℝ} (hc : 0 ≤ c) (Wk : ℕ → ℕ → ℝ)
    (hbase : ∀ m, Wk m 0 ≤ 2 * c * m)
    (hstep : ∀ m n : ℕ, 1 ≤ n → ∃ m₁ n₁ m₂ n₂ : ℕ, (m₁ : ℝ) ≤ m / 2 ∧ (n₁ : ℝ) ≤ n / 4 ∧
      (m₂ : ℝ) ≤ n / 2 ∧ (n₂ : ℝ) ≤ n / 4 ∧
      Wk m n ≤ c * (m + n) + Wk m₁ n₁ + Wk m₂ n₂) :
    ∀ n m, Wk m n ≤ 2 * c * m + 4 * c * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hbase m
    · obtain ⟨m₁, n₁, m₂, n₂, h1, h2, h3, h4, hW⟩ := hstep m n hn
      have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn₁ : n₁ < n := by
        have : (n₁ : ℝ) < n := by linarith
        exact_mod_cast this
      have hn₂ : n₂ < n := by
        have : (n₂ : ℝ) < n := by linarith
        exact_mod_cast this
      have e1 := ih n₁ hn₁ m₁
      have e2 := ih n₂ hn₂ m₂
      have := kkt_potential_step (m := m) (n := n) hc h1 h2 h3 h4
      linarith

end

end ExactMinCut.Graph

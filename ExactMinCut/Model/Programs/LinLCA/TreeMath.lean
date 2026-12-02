import Mathlib
import ExactMinCut.Model.Programs.LCAProgram

/-!
# A preorder numbering without recursion, and least common ancestors as range minima

Paper reference: §5.1 (least common ancestors with linear preprocessing, [10, §5]). This file is
pure mathematics about a rooted tree `T` on `Fin n`; the machine program
(planned, not yet written) is to compute exactly the objects defined here.

* `rank`: the position of a vertex in the order "by relative depth, then by number" (what a
  counting sort by depth produces); `rank_lt_rank`, `rank_inj`, `rank_lt`.
* `ch v`, `sz v = |sub v|`; `sz_eq`: `sz v = 1 + ∑_{children c} sz c`.
* `pre`: the preorder number defined top-down: `pre root = 0`, and the children of `p` take
  consecutive blocks after `pre p` in the order of `rank`:
  `pre x = pre (parent x) + 1 + ∑_{siblings c of x with rank c < rank x} sz c`.
* **Interval property** (`pre_anc`, `anc_of_pre`, `pre_inj`, `pre_lt`, `pre_surj`): `pre` is a
  bijection onto `[0, n)` and `x` lies below `v` iff `pre v ≤ pre x < pre v + sz v`.
* **Reduction** (`lca_of_min`): with `key x = rd x · n + parent x`, if `pre u < pre v` and `m` is
  the minimum of `key` over the vertices with preorder number in `(pre u, pre v]`, then
  `m % n = lca u v`.
-/

namespace ExactMinCut.Model.Programs.LinLCA

open ExactMinCut.Graph Finset Classical

noncomputable section

variable {n : ℕ} (T : RootedTree (Fin n))

/-! ### Relative depth and the counting-sort rank -/

/-- Relative depth: the distance to the root. -/
def rd (v : Fin n) : ℕ := T.depth v - T.depth T.root

/-- The position of `v` in the order by relative depth, then by number. -/
def rank (v : Fin n) : ℕ :=
  (univ.filter fun x => rd T x < rd T v).card + (univ.filter fun x => rd T x = rd T v ∧ x < v).card

lemma rd_lt (v : Fin n) : rd T v < n := by
  have := LCA.rd_lt_card T v
  simpa [rd] using this

lemma rd_parent {x : Fin n} (hx : x ≠ T.root) : rd T (T.parent x) + 1 = rd T x := by
  have h1 := T.depth_parent x hx
  have h2 := LCA.depth_root_le T (T.parent x)
  unfold rd; omega

lemma rd_eq_zero_iff (x : Fin n) : rd T x = 0 ↔ x = T.root := by
  constructor
  · intro h
    by_contra hx
    have := LCA.depth_root_lt T hx
    unfold rd at h; omega
  · rintro rfl; simp [rd]

lemma rank_lt_rank {x y : Fin n} (h : rd T x < rd T y ∨ (rd T x = rd T y ∧ x < y)) :
    rank T x < rank T y := by
  unfold rank
  rcases h with h | ⟨h1, h2⟩
  · have hsub : insert x ((univ.filter fun z => rd T z < rd T x) ∪
        (univ.filter fun z => rd T z = rd T x ∧ z < x)) ⊆ univ.filter fun z => rd T z < rd T y := by
      intro z hz
      simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and] at hz ⊢
      rcases hz with rfl | hz | hz
      · exact h
      · omega
      · omega
    have hx : x ∉ ((univ.filter fun z => rd T z < rd T x) ∪
        (univ.filter fun z => rd T z = rd T x ∧ z < x)) := by simp
    have hdisj : Disjoint (univ.filter fun z => rd T z < rd T x)
        (univ.filter fun z => rd T z = rd T x ∧ z < x) := by
      rw [Finset.disjoint_filter]; intro z _ h1 h2; omega
    have := card_le_card hsub
    rw [card_insert_of_notMem hx, card_union_of_disjoint hdisj] at this
    omega
  · have e : (univ.filter fun z => rd T z < rd T x) = univ.filter fun z => rd T z < rd T y := by
      rw [h1]
    have hsub : insert x (univ.filter fun z => rd T z = rd T x ∧ z < x) ⊆
        univ.filter fun z => rd T z = rd T y ∧ z < y := by
      intro z hz
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hz ⊢
      rcases hz with rfl | ⟨hz1, hz2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨by omega, lt_trans hz2 h2⟩
    have hx : x ∉ univ.filter fun z => rd T z = rd T x ∧ z < x := by simp
    have := card_le_card hsub
    rw [card_insert_of_notMem hx] at this
    rw [e]; omega

lemma rank_inj : Function.Injective (rank T) := by
  intro x y h
  by_contra hne
  rcases lt_trichotomy (rd T x) (rd T y) with h1 | h1 | h1
  · have := rank_lt_rank T (Or.inl h1); omega
  · rcases lt_or_gt_of_ne hne with h2 | h2
    · have := rank_lt_rank T (Or.inr ⟨h1, h2⟩); omega
    · have := rank_lt_rank T (x := y) (y := x) (Or.inr ⟨h1.symm, h2⟩); omega
  · have := rank_lt_rank T (Or.inl h1); omega

lemma rank_lt (v : Fin n) : rank T v < n := by
  unfold rank
  have hsub : ((univ.filter fun z => rd T z < rd T v) ∪
      (univ.filter fun z => rd T z = rd T v ∧ z < v)) ⊆ univ.erase v := by
    intro z hz
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true] at hz ⊢
    rintro rfl; rcases hz with hz | hz
    · omega
    · exact lt_irrefl _ hz.2
  have hdisj : Disjoint (univ.filter fun z => rd T z < rd T v)
      (univ.filter fun z => rd T z = rd T v ∧ z < v) := by
    rw [Finset.disjoint_filter]; intro z _ h1 h2; omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at this
  have : 0 < n := Fin.pos v
  omega

lemma rank_parent {x : Fin n} (hx : x ≠ T.root) : rank T (T.parent x) < rank T x :=
  rank_lt_rank T (Or.inl (by have := rd_parent T hx; omega))

lemma rank_root (x : Fin n) : rank T T.root ≤ rank T x := by
  by_cases h : x = T.root
  · rw [h]
  · have h1 : rd T T.root = 0 := (rd_eq_zero_iff T _).2 rfl
    have h2 : rd T x ≠ 0 := fun h' => h ((rd_eq_zero_iff T x).1 h')
    exact (rank_lt_rank T (Or.inl (by omega))).le

/-- The rank is a bijection onto `[0, n)`. -/
lemma rank_surj {i : ℕ} (hi : i < n) : ∃ x, rank T x = i := by
  have hinj : Function.Injective fun x : Fin n => (⟨rank T x, rank_lt T x⟩ : Fin n) :=
    fun x y h => rank_inj T (by simpa using h)
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨i, hi⟩
  exact ⟨x, by simpa using congrArg Fin.val hx⟩

lemma rank_eq_zero : rank T T.root = 0 := by
  by_contra h
  obtain ⟨x, hx⟩ := rank_surj T (i := 0) (by have := rank_lt T T.root; omega)
  have := rank_root T x; omega

/-! ### Children and subtree sizes -/

/-- The children of `v`. -/
def ch (v : Fin n) : Finset (Fin n) := univ.filter fun c => c ≠ T.root ∧ T.parent c = v

/-- The subtree size. -/
def sz (v : Fin n) : ℕ := (T.sub v).card

lemma mem_sub {x v : Fin n} : x ∈ T.sub v ↔ T.Anc x v := by simp [RootedTree.sub]

lemma sz_pos (v : Fin n) : 1 ≤ sz T v :=
  card_pos.2 ⟨v, (mem_sub T).2 (T.anc_refl v)⟩

lemma sz_root : sz T T.root = n := by
  unfold sz
  have : T.sub T.root = univ := by
    ext x; simp [mem_sub, T.anc_root]
  rw [this, card_univ, Fintype.card_fin]

/-- The child of `l` on the path from a proper descendant `y`. -/
lemma exists_child {y l : Fin n} (h : T.Anc y l) (hne : y ≠ l) :
    ∃ c, c ≠ T.root ∧ T.parent c = l ∧ T.Anc y c := by
  have hk := LCA.eq_iterate_of_anc T h
  have hlt := T.depth_lt_of_anc h hne
  have hroot := LCA.depth_root_le T l
  set k := T.depth y - T.depth l with hkdef
  refine ⟨T.parent^[k - 1] y, ?_, ?_, ⟨k - 1, rfl⟩⟩
  · intro hc
    have := LCA.depth_iterate T (x := y) (j := k - 1) (by omega)
    rw [hc] at this; omega
  · rw [← Function.iterate_succ_apply' T.parent, show (k - 1).succ = k by omega, ← hk]

lemma depth_child {c : Fin n} (hc : c ≠ T.root) : T.depth c = T.depth (T.parent c) + 1 := by
  have := T.depth_parent c hc; omega

lemma eq_of_anc_depth {x y : Fin n} (h : T.Anc x y) (hd : T.depth x = T.depth y) : x = y := by
  by_contra hne
  have := T.depth_lt_of_anc h hne; omega

/-- **Subtree sizes.** `sz v = 1 + ∑_{children c} sz c`. -/
lemma sz_eq (v : Fin n) : sz T v = 1 + ∑ c ∈ ch T v, sz T c := by
  unfold sz
  have hset : T.sub v = insert v ((ch T v).biUnion fun c => T.sub c) := by
    ext x
    simp only [mem_insert, mem_biUnion, mem_sub, ch, mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · obtain ⟨c, hc, hpc, hxc⟩ := exists_child T hx hxv
        exact Or.inr ⟨c, ⟨hc, hpc⟩, hxc⟩
    · rintro (rfl | ⟨c, ⟨_, hpc⟩, hxc⟩)
      · exact T.anc_refl x
      · exact T.anc_trans hxc (hpc ▸ T.anc_parent c)
  have hv : v ∉ (ch T v).biUnion fun c => T.sub c := by
    simp only [mem_biUnion, mem_sub, ch, mem_filter, mem_univ, true_and, not_exists, not_and]
    intro c hc hvc
    rw [← hc.2] at hvc
    exact T.not_anc_parent_self hc.1 hvc
  rw [hset, card_insert_of_notMem hv, card_biUnion, add_comm]
  intro c hc c' hc' hne
  simp only [ch, coe_filter, mem_univ, true_and] at hc hc'
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx hx'
  rw [mem_sub] at hx hx'
  have hd : T.depth c = T.depth c' := by
    rw [depth_child T hc.1, depth_child T hc'.1, hc.2, hc'.2]
  rcases T.anc_chain hx hx' with h | h
  · exact hne (eq_of_anc_depth T h hd)
  · exact hne (eq_of_anc_depth T h hd.symm).symm

lemma mem_ch {c v : Fin n} : c ∈ ch T v ↔ c ≠ T.root ∧ T.parent c = v := by simp [ch]

/-! ### The preorder numbering -/

/-- The siblings of `x` before it in rank order (those children of `parent x`). -/
def before (x : Fin n) : Finset (Fin n) :=
  (ch T (T.parent x)).filter fun c => rank T c < rank T x

/-- The preorder number, defined top-down. -/
def pre (v : Fin n) : ℕ :=
  if h : v = T.root then 0 else pre (T.parent v) + 1 + ∑ c ∈ before T v, sz T c
termination_by T.depth v
decreasing_by have := T.depth_parent v h; omega

lemma pre_root : pre T T.root = 0 := by
  rw [pre]; simp

lemma pre_eq {x : Fin n} (hx : x ≠ T.root) :
    pre T x = pre T (T.parent x) + 1 + ∑ c ∈ before T x, sz T c := by
  rw [pre]; simp [hx]

/-- A child's block lies inside its parent's block, after the parent. -/
lemma pre_child {x : Fin n} (hx : x ≠ T.root) :
    pre T (T.parent x) + 1 ≤ pre T x ∧
      pre T x + sz T x ≤ pre T (T.parent x) + sz T (T.parent x) := by
  rw [pre_eq T hx]
  refine ⟨by omega, ?_⟩
  have hsub : insert x (before T x) ⊆ ch T (T.parent x) := by
    intro c hc
    rw [mem_insert] at hc
    rcases hc with rfl | hc
    · exact (mem_ch T).2 ⟨hx, rfl⟩
    · exact (mem_filter.1 hc).1
  have hxn : x ∉ before T x := by simp [before]
  have h1 := Finset.sum_le_sum_of_subset (f := sz T) hsub
  rw [sum_insert hxn] at h1
  have h2 := sz_eq T (T.parent x)
  omega

/-- Siblings' blocks are disjoint and ordered by rank. -/
lemma pre_sib {c c' : Fin n} (hc : c ≠ T.root) (hc' : c' ≠ T.root)
    (hp : T.parent c = T.parent c') (hr : rank T c < rank T c') :
    pre T c + sz T c ≤ pre T c' := by
  rw [pre_eq T hc, pre_eq T hc', hp]
  have hsub : insert c (before T c) ⊆ before T c' := by
    intro z hz
    simp only [mem_insert, before, mem_filter] at hz ⊢
    rcases hz with rfl | ⟨hz1, hz2⟩
    · exact ⟨(mem_ch T).2 ⟨hc, hp⟩, hr⟩
    · exact ⟨hp ▸ hz1, lt_trans hz2 hr⟩
  have hcn : c ∉ before T c := by simp [before]
  have h1 := Finset.sum_le_sum_of_subset (f := sz T) hsub
  rw [sum_insert hcn] at h1
  omega

/-- **The block of a descendant lies inside the block of its ancestor.** -/
lemma pre_anc {x v : Fin n} (h : T.Anc x v) :
    pre T v ≤ pre T x ∧ pre T x + sz T x ≤ pre T v + sz T v := by
  obtain ⟨k, rfl⟩ := h
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih (x := T.parent x)
    by_cases hx : x = T.root
    · rw [hx, T.parent_root] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    · have := pre_child T hx
      omega

lemma pre_lt (x : Fin n) : pre T x < n := by
  have := pre_anc T (T.anc_root x)
  rw [pre_root, sz_root] at this
  have := sz_pos T x
  omega

lemma pre_inj : Function.Injective (pre T) := by
  intro x y hxy
  by_contra hne
  -- a proper descendant has a larger preorder number
  have key : ∀ a b : Fin n, T.Anc b a → b ≠ a → pre T a < pre T b := by
    intro a b hab hne'
    obtain ⟨c, hc, hpc, hbc⟩ := exists_child T hab hne'
    have h1 := pre_child T hc
    have h2 := pre_anc T hbc
    rw [hpc] at h1; omega
  set l := T.lca x y with hl
  obtain ⟨hxl, hyl, -⟩ := T.lca_spec x y
  by_cases hx : x = l
  · have := key x y (hx ▸ hyl) (Ne.symm hne); omega
  by_cases hy : y = l
  · have := key y x (hy ▸ hxl) hne; omega
  obtain ⟨cx, hcx, hpx, hxcx⟩ := exists_child T hxl hx
  obtain ⟨cy, hcy, hpy, hycy⟩ := exists_child T hyl hy
  have hne' : cx ≠ cy := by
    rintro rfl
    have h1 := depth_child T hcx
    rw [hpx] at h1
    have h2 : T.depth cx ≤ T.depth l := by
      have := (T.lca_spec x y).2.2 cx hxcx hycy
      obtain ⟨k, hk⟩ := this
      rw [← hk]; exact T.depth_iterate_le k l
    rw [hl] at h2; omega
  have hx1 := pre_anc T hxcx
  have hy1 := pre_anc T hycy
  have hsx := sz_pos T x
  have hsy := sz_pos T y
  rcases lt_or_gt_of_ne (fun h : rank T cx = rank T cy => hne' (rank_inj T h)) with h | h
  · have := pre_sib T hcx hcy (hpx.trans hpy.symm) h; omega
  · have := pre_sib T hcy hcx (hpy.trans hpx.symm) h; omega

lemma pre_surj {i : ℕ} (hi : i < n) : ∃ x, pre T x = i := by
  have hinj : Function.Injective fun x : Fin n => (⟨pre T x, pre_lt T x⟩ : Fin n) :=
    fun x y h => pre_inj T (by simpa using h)
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨i, hi⟩
  exact ⟨x, by simpa using congrArg Fin.val hx⟩

/-- **Converse of the interval property.** -/
lemma anc_of_pre {x v : Fin n} (h1 : pre T v ≤ pre T x) (h2 : pre T x < pre T v + sz T v) :
    T.Anc x v := by
  have himg : (T.sub v).image (pre T) = Finset.Ico (pre T v) (pre T v + sz T v) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
      have := pre_anc T ((mem_sub T).1 hy)
      have := sz_pos T y
      rw [mem_Ico]; omega
    · rw [card_image_of_injective _ (pre_inj T), Nat.card_Ico]
      unfold sz; omega
  have : pre T x ∈ (T.sub v).image (pre T) := by rw [himg, mem_Ico]; exact ⟨h1, h2⟩
  obtain ⟨y, hy, hxy⟩ := mem_image.1 this
  rw [← pre_inj T hxy]
  exact (mem_sub T).1 hy

/-! ### Least common ancestors as range minima -/

/-- The key stored at preorder position `pre x`: relative depth, then the parent. -/
def key (x : Fin n) : ℕ := rd T x * n + (T.parent x : ℕ)

lemma key_lt (x : Fin n) : key T x < n * n := by
  unfold key
  have h1 := rd_lt T x
  have h2 := (T.parent x).2
  calc rd T x * n + (T.parent x : ℕ) < rd T x * n + n := by omega
    _ = (rd T x + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right _ h1

/-- Every vertex in the range `(pre u, pre v]` lies strictly below `lca u v`. -/
lemma range_below {u v x : Fin n} (h1 : pre T u < pre T x)
    (h2 : pre T x ≤ pre T v) :
    T.Anc x (T.lca u v) ∧ x ≠ T.lca u v := by
  obtain ⟨hul, hvl, -⟩ := T.lca_spec u v
  have a1 := pre_anc T hul
  have a2 := pre_anc T hvl
  have := sz_pos T v
  refine ⟨anc_of_pre T (by omega) (by omega), ?_⟩
  rintro rfl; omega

/-- The child of `lca u v` towards `v` lies in the range `(pre u, pre v]`. -/
lemma child_in_range {u v : Fin n} (huv : pre T u < pre T v) :
    ∃ c, c ≠ T.root ∧ T.parent c = T.lca u v ∧ pre T u < pre T c ∧ pre T c ≤ pre T v := by
  obtain ⟨hul, hvl, hle⟩ := T.lca_spec u v
  have hv : v ≠ T.lca u v := by
    intro h
    have := pre_anc T (h ▸ hul : T.Anc u v)
    omega
  obtain ⟨c, hc, hpc, hvc⟩ := exists_child T hvl hv
  have hcv := pre_anc T hvc
  refine ⟨c, hc, hpc, ?_, hcv.1⟩
  by_cases hu : u = T.lca u v
  · have := pre_child T hc
    rw [hpc, ← hu] at this; omega
  obtain ⟨cu, hcu, hpcu, hucu⟩ := exists_child T hul hu
  have hne : cu ≠ c := by
    rintro rfl
    have h2 : T.depth cu ≤ T.depth (T.lca u v) := by
      obtain ⟨k, hk⟩ := hle cu hucu hvc
      rw [← hk]; exact T.depth_iterate_le k _
    have := depth_child T hcu
    rw [hpcu] at this; omega
  have hcuu := pre_anc T hucu
  have hsu := sz_pos T u
  have hsv := sz_pos T v
  rcases lt_or_gt_of_ne (fun h : rank T cu = rank T c => hne (rank_inj T h)) with h | h
  · have := pre_sib T hcu hc (hpcu.trans hpc.symm) h; omega
  · have := pre_sib T hc hcu (hpc.trans hpcu.symm) h; omega

/-- **Least common ancestor from the range minimum.** If `pre u < pre v` and `m` is the minimum
of `key` over the vertices with preorder numbers in `(pre u, pre v]`, then `m % n = lca u v`. -/
theorem lca_of_min {u v : Fin n} (huv : pre T u < pre T v) {m : ℕ}
    (hle : ∀ y, pre T u < pre T y → pre T y ≤ pre T v → m ≤ key T y)
    (hex : ∃ x, pre T u < pre T x ∧ pre T x ≤ pre T v ∧ key T x = m) :
    m % n = (T.lca u v : ℕ) := by
  obtain ⟨x, hx1, hx2, rfl⟩ := hex
  obtain ⟨c, hc, hpc, hc1, hc2⟩ := child_in_range T huv
  have hm := hle c hc1 hc2
  obtain ⟨hxl, hxne⟩ := range_below T hx1 hx2
  -- the relative depth of `x` is at least that of the child `c`
  have hdx : rd T (T.lca u v) + 1 ≤ rd T x := by
    have := T.depth_lt_of_anc hxl hxne
    have := LCA.depth_root_le T (T.lca u v)
    unfold rd; omega
  have hdc : rd T c = rd T (T.lca u v) + 1 := by
    rw [← hpc]; exact (rd_parent T hc).symm
  have hpx := (T.parent x).2
  have hpcn := (T.parent c).2
  unfold key at hm ⊢
  have hdeq : rd T x = rd T (T.lca u v) + 1 := by
    by_contra hne
    have h3 : (rd T (T.lca u v) + 2) * n ≤ rd T x * n := Nat.mul_le_mul_right _ (by omega)
    rw [hdc] at hm
    have : (rd T (T.lca u v) + 2) * n = (rd T (T.lca u v) + 1) * n + n := by ring
    omega
  -- `x` is then a child of the least common ancestor
  have hpar : T.parent x = T.lca u v := by
    have hk := LCA.eq_iterate_of_anc T hxl
    have : T.depth x - T.depth (T.lca u v) = 1 := by
      have := LCA.depth_root_le T (T.lca u v)
      have := LCA.depth_root_le T x
      unfold rd at hdeq; omega
    rw [this] at hk; exact hk.symm
  rw [hpar, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (T.lca u v).2]

end

end ExactMinCut.Model.Programs.LinLCA

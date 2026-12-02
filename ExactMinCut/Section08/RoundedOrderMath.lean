import Mathlib
import ExactMinCut.Section08.RecoverMath

/-!
# §8.3 ordering of the events in `O(N log N)`: the merge invariants

Paper reference: §8.3 ("Two physical times are compared by comparing the stored registers
`k₁A₂` and `k₂A₁` … the identifiers resolve the remaining ties. Thus all total keys are
distinct.") and Lemma 8.4.

This file contains the order-theoretic part of a bottom-up merge sort under an injective key
`key : ℕ → α` into a linear order. Arrays are functions `ℕ → ℕ` (an array position holds a record
index).

* `rkI key lo hi x`: the number of records `y ∈ [lo, hi)` with a smaller key.
* `BSorted key M lo hi`: positions `[lo, hi)` of `M` hold the records of `[lo, hi)` in key order
  (position `s` holds the record of rank `s − lo` within the block).
* `MInv`: the invariant of merging two sorted adjacent blocks `[lo, mid)`, `[mid, hi)` of `src`
  into `dst`; `minv_left`/`minv_right` are the two merge steps, `minv_final` the end.
* `SortedW key W N M`: every aligned block of width `W` is sorted (`sortedW_one` for `W = 1`,
  `sortedW_split` for the two halves of a `2W`-block, `partW_step` for the block loop,
  `sortedW_pos` for `N ≤ W`: then `M t = pos key N t`, the sorted layout of the ranking sort).
-/

namespace ExactMinCut.Section08.RoundedOrder

open Finset ExactMinCut.Section08.Recover

section

variable {α : Type*} [LinearOrder α] (key : ℕ → α)

/-- The number of records of `[lo, hi)` with a smaller key than `x`. -/
def rkI (lo hi x : ℕ) : ℕ := ((Ico lo hi).filter (fun y => key y < key x)).card

/-- Positions `[lo, hi)` of `M` list the records of `[lo, hi)` in key order. -/
def BSorted (M : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ s, lo ≤ s → s < hi → lo ≤ M s ∧ M s < hi ∧ rkI key lo hi (M s) = s - lo

variable {key}

lemma rkI_split {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (x : ℕ) :
    rkI key lo hi x = rkI key lo mid x + rkI key mid hi x := by
  unfold rkI
  rw [← Ico_union_Ico_eq_Ico h1 h2, filter_union, card_union_of_disjoint
    (disjoint_filter_filter (Ico_disjoint_Ico_consecutive lo mid hi))]

lemma rkI_lt_of_lt {lo hi x y : ℕ} (hx : lo ≤ x) (hx' : x < hi) (h : key x < key y) :
    rkI key lo hi x < rkI key lo hi y := by
  unfold rkI
  apply card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · obtain ⟨hzk, hzx⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨hzk, hzx.trans h⟩
  · have := hsub (mem_filter.2 ⟨mem_Ico.2 ⟨hx, hx'⟩, h⟩)
    exact lt_irrefl _ (mem_filter.1 this).2

lemma rkI_zero (N x : ℕ) : rkI key 0 N x = rank key N x := by
  unfold rkI rank; rw [range_eq_Ico]

variable (hkey : Function.Injective key)
include hkey

/-- A sorted block is strictly increasing in the key. -/
lemma bs_mono {M : ℕ → ℕ} {lo hi s s' : ℕ} (h : BSorted key M lo hi) (hs : lo ≤ s) (hss : s < s')
    (hs' : s' < hi) : key (M s) < key (M s') := by
  obtain ⟨a1, a2, a3⟩ := h s hs (by omega)
  obtain ⟨b1, b2, b3⟩ := h s' (by omega) hs'
  rcases lt_trichotomy (key (M s)) (key (M s')) with c | c | c
  · exact c
  · rw [hkey c] at a3; omega
  · have := rkI_lt_of_lt (lo := lo) (hi := hi) b1 b2 c; omega

lemma bs_le {M : ℕ → ℕ} {lo hi s s' : ℕ} (h : BSorted key M lo hi) (hs : lo ≤ s) (hss : s ≤ s')
    (hs' : s' < hi) : key (M s) ≤ key (M s') := by
  rcases Nat.eq_or_lt_of_le hss with e | e
  · rw [e]
  · exact (bs_mono hkey h hs e hs').le

/-- The rank of a key that falls between positions `q − 1` and `q` of a sorted block. -/
lemma bs_count {M : ℕ → ℕ} {lo hi q x : ℕ} (h : BSorted key M lo hi) (hq' : q ≤ hi)
    (hlt : ∀ s, lo ≤ s → s < q → key (M s) < key x)
    (hgt : ∀ s, q ≤ s → s < hi → key x < key (M s)) : rkI key lo hi x = q - lo := by
  have hinj : Set.InjOn M (Ico lo hi : Set ℕ) := fun a ha b hb hab => by
    simp only [coe_Ico, Set.mem_Ico] at ha hb
    have h1 := (h a ha.1 ha.2).2.2
    have h2 := (h b hb.1 hb.2).2.2
    rw [hab] at h1; omega
  have himg : (Ico lo hi).image M = Ico lo hi := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
      have := h s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2
      exact mem_Ico.2 ⟨this.1, this.2.1⟩
    · rw [card_image_of_injOn hinj]
  have hset : (Ico lo hi).filter (fun y => key y < key x) = (Ico lo q).image M := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy1, hk⟩ := mem_filter.1 hy
      have : y ∈ (Ico lo hi).image M := by rw [himg]; exact hy1
      obtain ⟨s, hs, rfl⟩ := mem_image.1 this
      rw [mem_Ico] at hs
      refine mem_image.2 ⟨s, mem_Ico.2 ⟨hs.1, ?_⟩, rfl⟩
      by_contra hc
      exact lt_asymm hk (hgt s (by omega) hs.2)
    · intro hy
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
      rw [mem_Ico] at hs
      have := h s hs.1 (by omega)
      exact mem_filter.2 ⟨mem_Ico.2 ⟨this.1, this.2.1⟩, hlt s hs.1 hs.2⟩
  unfold rkI
  rw [hset, card_image_of_injOn (hinj.mono (coe_subset.2 (Ico_subset_Ico_right hq'))),
    Nat.card_Ico]

/-! ### Merging two sorted blocks -/

omit hkey in
variable (key) in
/-- The merge invariant: `i ∈ [lo, mid]` and `j ∈ [mid, hi]` are the heads of the two blocks of
`src`; `dst` holds the first `(i − lo) + (j − mid)` records of `[lo, hi)` in key order; every
emitted right record precedes the left head and every emitted left record precedes the right
head. -/
structure MInv (src dst : ℕ → ℕ) (lo mid hi i j : ℕ) : Prop where
  li : lo ≤ i
  im : i ≤ mid
  mj : mid ≤ j
  jh : j ≤ hi
  done : ∀ s, lo ≤ s → s < i + j - mid →
    lo ≤ dst s ∧ dst s < hi ∧ rkI key lo hi (dst s) = s - lo
  rl : ∀ c, mid ≤ c → c < j → i < mid → key (src c) < key (src i)
  lr : ∀ c, lo ≤ c → c < i → j < hi → key (src c) < key (src j)

omit hkey in
lemma minv_init (src dst : ℕ → ℕ) {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    MInv key src dst lo mid hi lo mid :=
  ⟨le_rfl, h1, le_rfl, h2, fun s h h' => by omega, fun c h h' => by omega,
    fun c h h' => by omega⟩

/-- Emitting the left head. -/
lemma minv_left {src dst : ℕ → ℕ} {lo mid hi i j : ℕ} (hL : BSorted key src lo mid)
    (hR : BSorted key src mid hi) (hm : MInv key src dst lo mid hi i j) (hi' : i < mid)
    (hc : hi ≤ j ∨ key (src i) < key (src j)) :
    MInv key src (Function.update dst (i + j - mid) (src i)) lo mid hi (i + 1) j := by
  have hli := hm.li; have hmj := hm.mj; have hjh := hm.jh
  obtain ⟨a1, a2, a3⟩ := hL i hli hi'
  refine ⟨by omega, by omega, hmj, hjh, fun s hs hs' => ?_, fun c hc1 hc2 hc3 => ?_,
    fun c hc1 hc2 hc3 => ?_⟩
  · rcases Nat.lt_or_ge s (i + j - mid) with hlt | hge
    · rw [Function.update_of_ne (by omega)]; exact hm.done s hs hlt
    · have hs : s = i + j - mid := by omega
      subst hs
      rw [Function.update_self]
      refine ⟨a1, by omega, ?_⟩
      rw [rkI_split (show lo ≤ mid by omega) (show mid ≤ hi by omega), a3,
        bs_count hkey hR hjh (fun c h1 h2 => hm.rl c h1 h2 hi') (fun c h1 h2 => ?_)]
      · omega
      · rcases hc with hc | hc
        · omega
        · exact lt_of_lt_of_le hc (bs_le hkey hR hmj h1 h2)
  · exact (hm.rl c hc1 hc2 (by omega)).trans (bs_mono hkey hL hli (Nat.lt_succ_self i) hc3)
  · rcases Nat.lt_or_ge c i with h | h
    · exact hm.lr c hc1 h hc3
    · have : c = i := by omega
      subst this
      rcases hc with hc | hc
      · omega
      · exact hc

/-- Emitting the right head. -/
lemma minv_right {src dst : ℕ → ℕ} {lo mid hi i j : ℕ} (hL : BSorted key src lo mid)
    (hR : BSorted key src mid hi) (hm : MInv key src dst lo mid hi i j) (hj : j < hi)
    (hc : ¬ (i < mid ∧ (hi ≤ j ∨ key (src i) < key (src j)))) :
    MInv key src (Function.update dst (i + j - mid) (src j)) lo mid hi i (j + 1) := by
  have hli := hm.li; have him := hm.im; have hmj := hm.mj
  obtain ⟨b1, b2, b3⟩ := hR j hmj hj
  have hc' : i < mid → key (src j) < key (src i) := fun h => by
    obtain ⟨a1, a2, -⟩ := hL i hli h
    rcases lt_trichotomy (key (src j)) (key (src i)) with e | e | e
    · exact e
    · have := hkey e; omega
    · exact absurd ⟨h, Or.inr e⟩ hc
  refine ⟨hli, him, by omega, by omega, fun s hs hs' => ?_, fun c hc1 hc2 hc3 => ?_,
    fun c hc1 hc2 hc3 => ?_⟩
  · rcases Nat.lt_or_ge s (i + j - mid) with hlt | hge
    · rw [Function.update_of_ne (by omega)]; exact hm.done s hs hlt
    · have hs : s = i + j - mid := by omega
      subst hs
      rw [Function.update_self]
      refine ⟨by omega, b2, ?_⟩
      rw [rkI_split (show lo ≤ mid by omega) (show mid ≤ hi by omega), b3,
        bs_count hkey hL him (fun c h1 h2 => hm.lr c h1 h2 hj) (fun c h1 h2 => ?_)]
      · omega
      · exact lt_of_lt_of_le (hc' (by omega)) (bs_le hkey hL hli h1 h2)
  · rcases Nat.lt_or_ge c j with h | h
    · exact hm.rl c hc1 h hc3
    · have : c = j := by omega
      subst this; exact hc' hc3
  · exact (hm.lr c hc1 hc2 (by omega)).trans (bs_mono hkey hR hmj (Nat.lt_succ_self j) hc3)

omit hkey in
lemma minv_final {src dst : ℕ → ℕ} {lo mid hi i j : ℕ} (hm : MInv key src dst lo mid hi i j)
    (ht : hi ≤ i + j - mid) : BSorted key dst lo hi := fun s hs hs' =>
  hm.done s hs (by omega)

/-! ### Aligned blocks -/

omit hkey in
variable (key) in
/-- Position `t` is correct for aligned blocks of width `W`. -/
def SW (W N : ℕ) (M : ℕ → ℕ) (t : ℕ) : Prop :=
  t / W * W ≤ M t ∧ M t < min (t / W * W + W) N ∧
    rkI key (t / W * W) (min (t / W * W + W) N) (M t) = t - t / W * W

omit hkey in
variable (key) in
/-- Every aligned block of width `W` is sorted. -/
def SortedW (W N : ℕ) (M : ℕ → ℕ) : Prop := ∀ t < N, SW key W N M t

omit hkey in
lemma sortedW_congr {W N : ℕ} {M M' : ℕ → ℕ} (h : SortedW key W N M)
    (hM : ∀ t < N, M' t = M t) : SortedW key W N M' := fun t ht => by
  have := h t ht; unfold SW at this ⊢; rw [hM t ht]; exact this

omit hkey in
lemma sortedW_one (N : ℕ) : SortedW key 1 N id := fun t ht => by
  have e : rkI key t (t + 1) t = 0 := by
    unfold rkI
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy; rw [mem_Ico] at hy
    rw [show y = t by omega]; exact lt_irrefl _
  simp only [SW, Nat.div_one, Nat.mul_one, id]
  rw [min_eq_left (by omega)]
  exact ⟨le_rfl, by omega, by rw [e]; simp⟩

omit hkey in
lemma div_block {W c s : ℕ} (h1 : c * W ≤ s) (h2 : s < c * W + W) :
    s / W * W = c * W := by
  rw [Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)]

omit hkey in
/-- The two halves of an aligned `2W`-block are sorted `W`-blocks. -/
lemma sortedW_split {W N c : ℕ} {M : ℕ → ℕ} (h : SortedW key W N M) :
    BSorted key M (c * (2 * W)) (min (c * (2 * W) + W) N) ∧
      BSorted key M (min (c * (2 * W) + W) N) (min (c * (2 * W) + (W + W)) N) := by
  set lo := c * (2 * W)
  have hlo2 : lo = (2 * c) * W := by simp only [lo]; ring
  constructor
  · intro s hs hs'
    have hsN : s < N := lt_of_lt_of_le hs' (min_le_right _ _)
    have hb : s / W * W = lo := by
      rw [hlo2]; exact div_block (by omega) (by have := min_le_left (lo + W) N; omega)
    have := h s hsN; unfold SW at this; rw [hb] at this; exact this
  · intro s hs hs'
    have hsN : s < N := lt_of_lt_of_le hs' (min_le_right _ _)
    have hm : min (lo + W) N = lo + W := by
      rcases le_total (lo + W) N with e | e
      · exact min_eq_left e
      · rw [min_eq_right e] at hs; omega
    rw [hm] at hs ⊢
    have hb : s / W * W = lo + W := by
      have e2 : lo + W = (2 * c + 1) * W := by rw [hlo2]; ring
      rw [e2]; exact div_block (by omega) (by
        have := min_le_left (lo + (W + W)) N; rw [← e2]; omega)
    have := h s hsN; unfold SW at this; rw [hb, show lo + W + W = lo + (W + W) by ring] at this
    exact this

omit hkey in
/-- The block loop: the aligned `V`-block at `lo = cV` is now sorted in `M'`, which agrees with
`M` below `lo`, so every position below the block end is correct. -/
lemma partW_step {V N c : ℕ} {M M' : ℕ → ℕ}
    (hold : ∀ t < c * V, SW key V N M t) (hagree : ∀ t < c * V, M' t = M t)
    (hb : BSorted key M' (c * V) (min (c * V + V) N)) :
    ∀ t < min (c * V + V) N, SW key V N M' t := by
  intro t ht
  rcases Nat.lt_or_ge t (c * V) with h | h
  · have := hold t h; unfold SW at this ⊢; rw [hagree t h]; exact this
  · have hdb : t / V * V = c * V := div_block h (by have := min_le_left (c * V + V) N; omega)
    unfold SW; rw [hdb]; exact hb t h ht

/-- With a single block, the array is the sorted layout `pos`. -/
lemma sortedW_pos {W N : ℕ} {M : ℕ → ℕ} (h : SortedW key W N M) (hW : N ≤ W) :
    ∀ t < N, M t = pos key N t := by
  intro t ht
  have h0 : t / W = 0 := Nat.div_eq_of_lt (by omega)
  have := h t ht
  unfold SW at this
  rw [h0, Nat.zero_mul, Nat.zero_add, min_eq_right hW, rkI_zero] at this
  obtain ⟨-, hlt, hr⟩ := this
  rw [← pos_rank hkey hlt, hr, Nat.sub_zero]

end

end ExactMinCut.Section08.RoundedOrder

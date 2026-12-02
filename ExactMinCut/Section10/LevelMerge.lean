import Mathlib
import ExactMinCut.Section10.LevelTables
import ExactMinCut.Section10.LevelTables3
import ExactMinCut.Section09.GridProgram

/-!
# The two-pointer merge of grid points and tree-time groups

`LevelTables.mergeT` is the explicit merge of the shared grid (`gIdx A D z`) with a strictly
increasing list `L` of the initial-tree times; `mergeT_eq_batchT` identifies it with `batchT`.
`LevelTables3` computes, on the machine, the tie groups of the sorted tree list. This file connects
the two and reduces the merge to the comparisons the machine can make.

## (1) The list of distinct group times

`starts ds k`: the group-starting positions; `Lgrp ds k T`: the times `T / ds i` at the starts.

* `Lgrp_pairwise`: strictly increasing (from `starts_time_strict`).
* `mem_Lgrp`: its members are exactly the times `T / ds r` of all positions `r < k`
  (via `gc_surj`, `gc_eq_iff`).
* `mem_Lgrp_tree`: with the positions enumerating the initial trees `Tr` and `τ f = T / d f`, its
  members are exactly `{τ f | f ∈ Tr}`.
* `mergeT_groups`: hence the merge over `Lgrp` **is** `batchT` (`mergeT_eq_batchT` with `A = 1`).

## (2) The grid index as word data

`gW D E0 z = (D + 1 + z mod D) · 2^{E0 + ⌊z/D⌋}`.

* `gIdx_word`: `gIdx 1 D z = gW D E0 z / (2^{E0} · 2D)` whenever `E0 + ⌊z/D⌋ ≥ 0`
  (via `GridProgram.gridPt_shift`); so grid points compare as words (`gridPt_le_iff`) and a tree time
  is compared with a grid point by `GridProgram.treeCmp`.
* `gW_succ_in`, `gW_succ_out`: the word of the next grid point is the current word plus `2^s` inside
  a dyadic block and plus `2^{s+1}` across a block boundary (`s = E0 + ⌊z/D⌋`) — the update a machine
  loop performs with word additions.

## (3) Pointer form of the merge

The merge state `(z, x)` keeps the current time `x`; a machine keeps instead a group pointer `g`
with the invariant "the groups `< g` are `≤ x`, the groups `≥ g` are `> x`" (`PInv`). Then
`L.filter (x < ·) = L.drop g` (`filter_eq_drop`), and one merge step is decided by comparing the
grid point `gIdx z` with the group time `L[g]` only (`pStep`, emitted value `pVal`).

* `pStep_spec`: one pointer step agrees with `mStep` and re-establishes the invariant.
* `pointer_merge`: by induction, the pointer iteration `pSt` tracks `mSt`, and the emitted values are
  the merged batch times: `mergeT (j + 1) = pVal (pSt j)`.

## (4) The grid-word advance on the machine

`gAdv` (registers `150` word, `151` step `2^s`, `152` position in the block, `153` = `D`) moves from
grid point `z` to `z + 1` with word additions only: `gAdv_run` (cost `≤ 20`, only registers
`150–152` change, memory, real memory and stream position unchanged).

## Not done

* The full merge loop on the machine: per step, load the current group's denominator, compare it
  with the grid word by `GridProgram.treeCmp` (a three-way decision needs both `tree ≤ grid` and
  `grid ≤ tree`; `treeCmp_run` exposes only the first, so a variant reporting both is needed), branch
  as `pStep`, write a batch record, and run `gAdv`/advance `g`. Its specification is fixed by
  `pointer_merge` (decisions = comparisons of `gIdx z` with `L[g]`), `gIdx_word` (grid points are
  the words `gW`) and `gAdv_run` (the word update).
-/

namespace ExactMinCut.Section10.LevelMerge

open Classical ExactMinCut.Section09 ExactMinCut.Section09.CompSched
open ExactMinCut.Section10.LevelTables3 ExactMinCut.Section10.LevelTables

noncomputable section

/-! ## (1) The list of distinct group times -/

section Groups

variable (ds : ℕ → ℝ) (k : ℕ) (T : ℝ)

/-- The group-starting positions below `k`. -/
def starts : List ℕ := (List.range k).filter (fun i => decide (bnd ds i))

/-- The distinct group times, in position order. -/
def Lgrp : List ℝ := (starts ds k).map (fun i => T / ds i)

variable {ds k T}

lemma mem_starts {i : ℕ} : i ∈ starts ds k ↔ i < k ∧ bnd ds i := by
  simp [starts, List.mem_filter, List.mem_range]

/-- **The distinct group times are strictly increasing.** -/
theorem Lgrp_pairwise (hA : ∀ i j, i ≤ j → j < k → ds j ≤ ds i) (hT : 0 < T)
    (hpos : ∀ r, r < k → 0 < ds r) : (Lgrp ds k T).Pairwise (· < ·) := by
  unfold Lgrp
  rw [List.pairwise_map]
  have h0 : (starts ds k).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine h0.imp_of_mem ?_
  intro a b ha hb hab
  rw [mem_starts] at ha hb
  exact starts_time_strict hA hT hpos hab hb.1 hb.2

/-- **The group times are exactly the times of all positions.** -/
theorem mem_Lgrp (hA : ∀ i j, i ≤ j → j < k → ds j ≤ ds i) {y : ℝ} :
    y ∈ Lgrp ds k T ↔ ∃ r, r < k ∧ T / ds r = y := by
  unfold Lgrp
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (mem_starts.1 hi).1, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    have h1 : 1 ≤ gc ds (r + 1) := gc_pos r
    have h2 : gc ds (r + 1) ≤ gc ds k := gc_mono (by omega)
    obtain ⟨i, hi, hb, hg⟩ := gc_surj k _ h1 h2
    refine ⟨i, mem_starts.2 ⟨hi, hb⟩, ?_⟩
    rw [(gc_eq_iff hA hi hr).1 hg]

/-- **The group times are exactly the initial-tree times.** -/
theorem mem_Lgrp_tree {E : Type*} {Tr : Finset E} {τ d : E → ℝ} {pos : ℕ → E}
    (hA : ∀ i j, i ≤ j → j < k → d (pos j) ≤ d (pos i))
    (hTr : ∀ f, f ∈ Tr ↔ ∃ r, r < k ∧ pos r = f) (hτ : ∀ f ∈ Tr, τ f = T / d f) {y : ℝ} :
    y ∈ Lgrp (fun r => d (pos r)) k T ↔ ∃ f ∈ Tr, τ f = y := by
  rw [mem_Lgrp hA]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨pos r, (hTr _).2 ⟨r, hr, rfl⟩, hτ _ ((hTr _).2 ⟨r, hr, rfl⟩)⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (hTr f).1 hf
    exact ⟨r, hr, (hτ _ hf).symm⟩

/-- **The merge over the group times is `batchT`.** -/
theorem mergeT_groups {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {Tr : Finset E} {τ d : E → ℝ} {pos : ℕ → E} {D : ℕ} {t₀ : ℝ} {z₀ : ℤ}
    (hD : 1 ≤ D) (ht₀ : 0 < t₀) (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀)
    (hT : 0 < T) (hpos : ∀ r, r < k → 0 < d (pos r))
    (hA : ∀ i j, i ≤ j → j < k → d (pos j) ≤ d (pos i))
    (hTr : ∀ f, f ∈ Tr ↔ ∃ r, r < k ∧ pos r = f) (hτ : ∀ f ∈ Tr, τ f = T / d f) :
    mergeT 1 D (Lgrp (fun r => d (pos r)) k T) t₀ z₀ =
      batchT (fun _ : E => gridSet 1 D) Tr τ t₀ :=
  mergeT_eq_batchT one_pos hD ht₀ hz₀ hz₀' (Lgrp_pairwise hA hT hpos)
    (fun _ => mem_Lgrp_tree hA hTr hτ)

end Groups

/-! ## (2) The grid index as word data -/

section Word

/-- The word of grid point `z` over the common denominator `2^{E0} · 2D`. -/
def gW (D E0 : ℕ) (z : ℤ) : ℕ :=
  (D + 1 + (z % (D : ℤ)).toNat) * 2 ^ ((E0 : ℤ) + z / (D : ℤ)).toNat

variable {D E0 : ℕ}

lemma divmod (hD : 1 ≤ D) (z : ℤ) :
    z % (D : ℤ) + D * (z / D) = z ∧ 0 ≤ z % (D : ℤ) ∧ z % (D : ℤ) < D :=
  (Int.ediv_emod_unique (show (0 : ℤ) < D by omega)).1 ⟨rfl, rfl⟩

/-- **Grid points are words.** -/
theorem gIdx_word (hD : 1 ≤ D) (z : ℤ) (hz : 0 ≤ (E0 : ℤ) + z / D) :
    gIdx 1 D z = (gW D E0 z : ℝ) / (2 ^ E0 * (2 * D)) := by
  unfold gIdx gW
  exact GridProgram.gridPt_shift (by omega) _ _ _ _ (by rw [Int.toNat_of_nonneg hz]; ring)

/-- Comparing grid points is comparing their words. -/
theorem gIdx_le_iff (hD : 1 ≤ D) {z z' : ℤ} (hz : 0 ≤ (E0 : ℤ) + z / D)
    (hz' : 0 ≤ (E0 : ℤ) + z' / D) : gIdx 1 D z ≤ gIdx 1 D z' ↔ gW D E0 z ≤ gW D E0 z' := by
  rw [gIdx_word (E0 := E0) hD z hz, gIdx_word (E0 := E0) hD z' hz']
  exact GridProgram.gridPt_le_iff (by omega) _ _

/-- **The next grid word inside a dyadic block.** -/
theorem gW_succ_in (hD : 1 ≤ D) (z : ℤ)
    (hj : (z % (D : ℤ)).toNat + 1 < D) :
    gW D E0 (z + 1) = gW D E0 z + 2 ^ ((E0 : ℤ) + z / (D : ℤ)).toNat := by
  obtain ⟨h1, h2, h3⟩ := divmod hD z
  set q := z / (D : ℤ) with hq
  set r := z % (D : ℤ) with hr
  have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg h2
  have e : (z + 1) / (D : ℤ) = q ∧ (z + 1) % (D : ℤ) = r + 1 :=
    (Int.ediv_emod_unique (show (0 : ℤ) < D by omega)).2 ⟨by linarith, by omega, by omega⟩
  unfold gW
  rw [e.1, e.2]
  have hr1 : (r + 1).toNat = r.toNat + 1 := by omega
  rw [hr1]
  ring

/-- **The next grid word across a dyadic block boundary.** -/
theorem gW_succ_out (hD : 1 ≤ D) (z : ℤ) (hz : 0 ≤ (E0 : ℤ) + z / D)
    (hj : (z % (D : ℤ)).toNat + 1 = D) :
    gW D E0 (z + 1) = gW D E0 z + 2 ^ (((E0 : ℤ) + z / (D : ℤ)).toNat + 1) := by
  obtain ⟨h1, h2, h3⟩ := divmod hD z
  set q := z / (D : ℤ) with hq
  set r := z % (D : ℤ) with hr
  have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg h2
  have e : (z + 1) / (D : ℤ) = q + 1 ∧ (z + 1) % (D : ℤ) = 0 :=
    (Int.ediv_emod_unique (show (0 : ℤ) < D by omega)).2
      ⟨by have : r = (D : ℤ) - 1 := by omega
          rw [this] at h1; linarith, le_rfl, by omega⟩
  unfold gW
  rw [e.1, e.2]
  have hs : ((E0 : ℤ) + (q + 1)).toNat = ((E0 : ℤ) + q).toNat + 1 := by omega
  rw [hs]
  have hD' : D + 1 + r.toNat = 2 * D := by omega
  simp only [Int.toNat_zero, add_zero]
  rw [hD', pow_succ]
  ring

end Word

/-! ## (3) Pointer form of the merge -/

section Pointer

variable {A : ℝ} {D : ℕ} {L : List ℝ}

/-- The pointer invariant: the group times before `g` are `≤ x`, those from `g` on are `> x`. -/
def PInv (L : List ℝ) (g : ℕ) (x : ℝ) : Prop :=
  g ≤ L.length ∧ (∀ i (h : i < L.length), i < g → L[i] ≤ x) ∧
    (∀ i (h : i < L.length), g ≤ i → x < L[i])

lemma filter_eq_drop {g : ℕ} {x : ℝ} (h : PInv L g x) :
    L.filter (fun y => decide (x < y)) = L.drop g := by
  obtain ⟨hg, hlo, hhi⟩ := h
  conv_lhs => rw [← List.take_append_drop g L]
  rw [List.filter_append]
  have e1 : (L.take g).filter (fun y => decide (x < y)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_take]
    have hi' : i < g := by simp at hi; omega
    have := hlo i (by simp at hi; omega) hi'
    simpa using this
  have e2 : (L.drop g).filter (fun y => decide (x < y)) = L.drop g := by
    rw [List.filter_eq_self]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_drop]
    have := hhi (g + i) (by simp at hi; omega) (by omega)
    simpa using this
  rw [e1, e2, List.nil_append]

variable (A D L)

/-- One pointer step: compare the grid point `gIdx z` with the group time `L[g]` only. -/
def pStep (s : ℤ × ℕ) : ℤ × ℕ :=
  if h : s.2 < L.length then
    if gIdx A D s.1 < L[s.2] then (s.1 + 1, s.2)
    else if L[s.2] < gIdx A D s.1 then (s.1, s.2 + 1) else (s.1 + 1, s.2 + 1)
  else (s.1 + 1, s.2)

/-- The value emitted by a pointer step. -/
def pVal (s : ℤ × ℕ) : ℝ :=
  if h : s.2 < L.length then
    if gIdx A D s.1 < L[s.2] then gIdx A D s.1 else L[s.2]
  else gIdx A D s.1

/-- The pointer states from `(z₀, g₀)`. -/
def pSt (z₀ : ℤ) (g₀ : ℕ) : ℕ → ℤ × ℕ
  | 0 => (z₀, g₀)
  | j + 1 => pStep A D L (pSt z₀ g₀ j)

variable {A D L}

/-- **One pointer step agrees with the merge step.** Under the merge invariant `x < gIdx z` and the
pointer invariant, the merge step and the pointer step move the grid index alike, the emitted value
is `pVal`, and the pointer invariant holds again. -/
theorem pStep_spec (hL : L.Pairwise (· < ·)) {z : ℤ} {g : ℕ} {x : ℝ} (hx : x < gIdx A D z)
    (h : PInv L g x) :
    (mStep A D L (z, x)).1 = (pStep A D L (z, g)).1 ∧
      (mStep A D L (z, x)).2 = pVal A D L (z, g) ∧
      PInv L (pStep A D L (z, g)).2 (mStep A D L (z, x)).2 := by
  have hf := filter_eq_drop h
  obtain ⟨hg, hlo, hhi⟩ := h
  have hsort : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.1 hL i j hi hj hij
  by_cases hgl : g < L.length
  · have hhead : (L.filter (fun y => decide (x < y))).head? = some L[g] := by
      rw [hf, List.head?_drop, List.getElem?_eq_getElem hgl]
    by_cases h1 : gIdx A D z < L[g]
    · have em : mStep A D L (z, x) = (z + 1, gIdx A D z) := by
        simp only [mStep]; rw [hhead]; simp [h1]
      have ep : pStep A D L (z, g) = (z + 1, g) := by simp [pStep, hgl, h1]
      have ev : pVal A D L (z, g) = gIdx A D z := by simp [pVal, hgl, h1]
      rw [em, ep, ev]
      refine ⟨rfl, rfl, hg, fun i hi hig => (hlo i hi hig).trans hx.le, fun i hi hgi => ?_⟩
      rcases Nat.eq_or_lt_of_le hgi with rfl | hlt
      · exact h1
      · exact h1.trans (hsort _ _ hgl hi hlt)
    · by_cases h2 : L[g] < gIdx A D z
      · have em : mStep A D L (z, x) = (z, L[g]) := by
          simp only [mStep]; rw [hhead]; simp [h1, h2]
        have ep : pStep A D L (z, g) = (z, g + 1) := by simp [pStep, hgl, h1, h2]
        have ev : pVal A D L (z, g) = L[g] := by simp [pVal, hgl, h1]
        rw [em, ep, ev]
        refine ⟨rfl, rfl, by simp; omega, fun i hi hig => ?_,
          fun i hi hgi => hsort _ _ hgl hi (by simp at hgi; omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hig) with hlt | rfl
        · exact (hsort _ _ hi hgl hlt).le
        · exact le_rfl
      · have em : mStep A D L (z, x) = (z + 1, L[g]) := by
          simp only [mStep]; rw [hhead]; simp [h1, h2]
        have ep : pStep A D L (z, g) = (z + 1, g + 1) := by simp [pStep, hgl, h1, h2]
        have ev : pVal A D L (z, g) = L[g] := by simp [pVal, hgl, h1]
        rw [em, ep, ev]
        refine ⟨rfl, rfl, by simp; omega, fun i hi hig => ?_,
          fun i hi hgi => hsort _ _ hgl hi (by simp at hgi; omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hig) with hlt | rfl
        · exact (hsort _ _ hi hgl hlt).le
        · exact le_rfl
  · have hnil : (L.filter (fun y => decide (x < y))).head? = none := by
      rw [hf, List.head?_drop, List.getElem?_eq_none (by omega)]
    have em : mStep A D L (z, x) = (z + 1, gIdx A D z) := by
      simp only [mStep]; rw [hnil]
    have ep : pStep A D L (z, g) = (z + 1, g) := by simp [pStep, hgl]
    have ev : pVal A D L (z, g) = gIdx A D z := by simp [pVal, hgl]
    rw [em, ep, ev]
    exact ⟨rfl, rfl, hg, fun i hi hig => (hlo i hi hig).trans hx.le,
      fun i hi hgi => absurd hi (by omega)⟩

/-- **The pointer iteration computes the merge.** From `(z₀, g₀)` with `g₀` the number of group
times `≤ t₀` (`PInv L g₀ t₀`) and the grid invariant at `t₀`, the pointer states track the merge
states and the emitted values are the merged batch times: `mergeT (j+1) = pVal (pSt j)`. -/
theorem pointer_merge (hmono : StrictMono (gIdx A D)) (hL : L.Pairwise (· < ·))
    {t₀ : ℝ} {z₀ : ℤ} {g₀ : ℕ} (hz₀ : t₀ < gIdx A D z₀) (hz₀' : gIdx A D (z₀ - 1) ≤ t₀)
    (hg₀ : PInv L g₀ t₀) (j : ℕ) :
    (mSt A D L t₀ z₀ j).1 = (pSt A D L z₀ g₀ j).1 ∧
      PInv L (pSt A D L z₀ g₀ j).2 (mSt A D L t₀ z₀ j).2 ∧
      mergeT A D L t₀ z₀ (j + 1) = pVal A D L (pSt A D L z₀ g₀ j) := by
  have key : ∀ j, (mSt A D L t₀ z₀ j).1 = (pSt A D L z₀ g₀ j).1 ∧
      PInv L (pSt A D L z₀ g₀ j).2 (mSt A D L t₀ z₀ j).2 ∧
      gIdx A D ((mSt A D L t₀ z₀ j).1 - 1) ≤ (mSt A D L t₀ z₀ j).2 ∧
      (mSt A D L t₀ z₀ j).2 < gIdx A D (mSt A D L t₀ z₀ j).1 := by
    intro j
    induction j with
    | zero => exact ⟨rfl, hg₀, hz₀', hz₀⟩
    | succ j ih =>
      obtain ⟨he, hp, h1, h2⟩ := ih
      have hm : mSt A D L t₀ z₀ (j + 1) =
          mStep A D L ((mSt A D L t₀ z₀ j).1, (mSt A D L t₀ z₀ j).2) := rfl
      have hq : pSt A D L z₀ g₀ (j + 1) =
          pStep A D L ((pSt A D L z₀ g₀ j).1, (pSt A D L z₀ g₀ j).2) := rfl
      obtain ⟨-, -, -, -, h1', h2'⟩ := mStep_spec hmono hL h1 h2
      rw [he] at h2
      obtain ⟨s1, -, s3⟩ := pStep_spec (A := A) (D := D) hL h2 hp
      rw [← he] at s1 s3
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hm, hq, s1, he]
      · rw [hm, hq, he]; rw [he] at s3; exact s3
      · rw [hm]; exact h1'
      · rw [hm]; exact h2'
  refine ⟨(key j).1, (key j).2.1, ?_⟩
  obtain ⟨he, hp, -, h2⟩ := key j
  rw [he] at h2
  have hm : mergeT A D L t₀ z₀ (j + 1) =
      (mStep A D L ((mSt A D L t₀ z₀ j).1, (mSt A D L t₀ z₀ j).2)).2 := rfl
  rw [hm, he]
  exact (pStep_spec (A := A) (D := D) hL h2 hp).2.1

end Pointer


/-! ## (4) The grid-word advance on the machine -/

section Adv

open ExactMinCut.Model ExactMinCut.Section09.CountSamplerProgram

variable {w : ℕ} {p : Program} {D E0 : ℕ}

lemma succ_in (hD : 1 ≤ D) (z : ℤ) (hj : (z % (D : ℤ)).toNat + 1 < D) :
    (z + 1) / (D : ℤ) = z / D ∧ ((z + 1) % (D : ℤ)).toNat = (z % (D : ℤ)).toNat + 1 := by
  obtain ⟨h1, h2, h3⟩ := divmod hD z
  have e : (z + 1) / (D : ℤ) = z / D ∧ (z + 1) % (D : ℤ) = z % D + 1 :=
    (Int.ediv_emod_unique (show (0 : ℤ) < D by omega)).2 ⟨by linarith, by omega, by omega⟩
  exact ⟨e.1, by rw [e.2]; omega⟩

lemma succ_out (hD : 1 ≤ D) (z : ℤ) (hj : (z % (D : ℤ)).toNat + 1 = D) :
    (z + 1) / (D : ℤ) = z / D + 1 ∧ (z + 1) % (D : ℤ) = 0 := by
  obtain ⟨h1, h2, h3⟩ := divmod hD z
  have hr : z % (D : ℤ) = (D : ℤ) - 1 := by omega
  exact (Int.ediv_emod_unique (show (0 : ℤ) < D by omega)).2
    ⟨by rw [hr] at h1; linarith, le_rfl, by omega⟩

/-- Inside a block: `N := N + step`, `j := j + 1`. -/
def gAdvIn : Stmt :=
  .seq (.assign 150 (.bin .add (.reg 150) (.reg 151))) (.assign 152 (.bin .add (.reg 152) (.const 1)))

/-- Across a block boundary: `step := 2·step`, `N := N + step`, `j := 0`. -/
def gAdvOut : Stmt :=
  .seq (.assign 151 (.bin .add (.reg 151) (.reg 151)))
    (.seq (.assign 150 (.bin .add (.reg 150) (.reg 151))) (.assign 152 (.const 0)))

/-- **The grid-word advance.** Registers: `150` the word `gW z`, `151` the step `2^s`, `152` the
position `z mod D` in the block, `153` the block length `D`. -/
def gAdv : Stmt :=
  .cond (.bin .lt (.bin .add (.reg 152) (.const 1)) (.reg 153)) gAdvIn gAdvOut

/-- **The advance program moves to the next grid point.** -/
theorem gAdv_run (hw : 1 ≤ w) (hD : 1 ≤ D) {ω : ℕ → Bool} (z : ℤ) (hz : 0 ≤ (E0 : ℤ) + z / D)
    (st : State) (h150 : st.regs 150 = gW D E0 z)
    (h151 : st.regs 151 = 2 ^ ((E0 : ℤ) + z / (D : ℤ)).toNat)
    (h152 : st.regs 152 = (z % (D : ℤ)).toNat) (h153 : st.regs 153 = D)
    (hN : gW D E0 (z + 1) < 2 ^ w) (hS : 2 ^ ((E0 : ℤ) + (z + 1) / (D : ℤ)).toNat < 2 ^ w)
    (hDw : D < 2 ^ w) :
    ∃ st' c, Run w p gAdv st ω st' c ∧ st'.regs 150 = gW D E0 (z + 1) ∧
      st'.regs 151 = 2 ^ ((E0 : ℤ) + (z + 1) / (D : ℤ)).toNat ∧
      st'.regs 152 = ((z + 1) % (D : ℤ)).toNat ∧
      (∀ r, r ≠ 150 → r ≠ 151 → r ≠ 152 → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 20 := by
  obtain ⟨-, h2, h3⟩ := divmod hD z
  have hjlt : (z % (D : ℤ)).toNat < D := by omega
  have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hj1 : (z % (D : ℤ)).toNat + 1 < 2 ^ w := by omega
  by_cases hj : (z % (D : ℤ)).toNat + 1 < D
  · obtain ⟨e1, e2⟩ := succ_in hD z hj
    have hgw := gW_succ_in (E0 := E0) hD z hj
    have he : (Expr.bin .lt (.bin .add (.reg 152) (.const 1)) (.reg 153)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h152, h153, hj, hj1, hp1]
    set s1 : State := { st with regs := Function.update st.regs 150 (gW D E0 (z + 1)) } with hs1
    have r1 : Run w p (.assign 150 (.bin .add (.reg 150) (.reg 151))) st ω s1 4 := by
      have := Run.assign (w := w) (p := p) (r := 150) (ω := ω) (st := st)
        (e := .bin .add (.reg 150) (.reg 151)) (v := gW D E0 (z + 1))
        (by rw [hgw] at hN ⊢; simp [Expr.eval, BinOp.eval, h150, h151, hN])
      simpa [Expr.size] using this
    set s2 : State := { s1 with regs := Function.update s1.regs 152 ((z % (D : ℤ)).toNat + 1) }
      with hs2
    have r2 : Run w p (.assign 152 (.bin .add (.reg 152) (.const 1))) s1 ω s2 4 := by
      have := Run.assign (w := w) (p := p) (r := 152) (ω := ω) (st := s1)
        (e := .bin .add (.reg 152) (.const 1)) (v := (z % (D : ℤ)).toNat + 1)
        (by simp [Expr.eval, BinOp.eval, hs1, Function.update, h152, hj1, hp1])
      simpa [Expr.size] using this
    have rc := Run.cond (w := w) (p := p) (s := gAdvIn) (t := gAdvOut) (ω := ω) he
      (by simpa [gAdvIn] using r1.seq r2)
    refine ⟨s2, _, rc, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
    · simp [hs2, hs1, Function.update]
    · simp [hs2, hs1, Function.update, h151, e1]
    · simp [hs2, Function.update, e2]
    · intro r a b c; simp [hs2, hs1, Function.update, a, c]
    · simp [Expr.size]
  · have hj' : (z % (D : ℤ)).toNat + 1 = D := by omega
    obtain ⟨e1, e2⟩ := succ_out hD z hj'
    have hgw := gW_succ_out (E0 := E0) hD z hz hj'
    have hs : ((E0 : ℤ) + (z + 1) / (D : ℤ)).toNat = ((E0 : ℤ) + z / (D : ℤ)).toNat + 1 := by
      rw [e1]; omega
    have he : (Expr.bin .lt (.bin .add (.reg 152) (.const 1)) (.reg 153)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, h152, h153, hj, hj1, hp1]
    set S := ((E0 : ℤ) + z / (D : ℤ)).toNat with hSdef
    set s1 : State := { st with regs := Function.update st.regs 151 (2 ^ (S + 1)) } with hs1
    have r1 : Run w p (.assign 151 (.bin .add (.reg 151) (.reg 151))) st ω s1 4 := by
      have := Run.assign (w := w) (p := p) (r := 151) (ω := ω) (st := st)
        (e := .bin .add (.reg 151) (.reg 151)) (v := 2 ^ (S + 1))
        (by have h2 : 2 ^ S + 2 ^ S = 2 ^ (S + 1) := by rw [pow_succ]; ring
            have hlt : 2 ^ (S + 1) < 2 ^ w := by rw [← hs]; exact hS
            simp [Expr.eval, BinOp.eval, h151, hlt, h2])
      simpa [Expr.size] using this
    set s2 : State := { s1 with regs := Function.update s1.regs 150 (gW D E0 (z + 1)) } with hs2
    have r2 : Run w p (.assign 150 (.bin .add (.reg 150) (.reg 151))) s1 ω s2 4 := by
      have := Run.assign (w := w) (p := p) (r := 150) (ω := ω) (st := s1)
        (e := .bin .add (.reg 150) (.reg 151)) (v := gW D E0 (z + 1))
        (by rw [hgw] at hN ⊢; simp [Expr.eval, BinOp.eval, hs1, Function.update, h150, hN])
      simpa [Expr.size] using this
    set s3 : State := { s2 with regs := Function.update s2.regs 152 0 } with hs3
    have r3 : Run w p (.assign 152 (.const 0)) s2 ω s3 2 := by
      have := Run.assign (w := w) (p := p) (r := 152) (ω := ω) (st := s2) (e := .const 0) (v := 0)
        (by simp [Expr.eval])
      simpa [Expr.size] using this
    have rc := Run.cond (w := w) (p := p) (s := gAdvIn) (t := gAdvOut) (ω := ω) he
      (by simpa [gAdvOut] using r1.seq (r2.seq r3))
    refine ⟨s3, _, rc, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
    · simp [hs3, hs2, Function.update]
    · simp [hs3, hs2, hs1, Function.update, hs]
    · simp [hs3, Function.update, e2]
    · intro r a b c; simp [hs3, hs2, hs1, Function.update, a, b, c]
    · simp [Expr.size]

end Adv

end

end ExactMinCut.Section10.LevelMerge

import Mathlib
import ExactMinCut.Section10.LevelTables4
import ExactMinCut.Section10.DepthProgram

/-!
# Level tables, part 5: the per-batch tree tables `TO`/`TL` on the machine

The level program reads, for every batch `b`, the list of initial-tree edges inserted in batch `b`
of the lumped schedule `lumpSL idL Γ Tr τ cap t₀` (paper's identifier tie-break), as the slice
`TL + TO[b] … TL + TO[b+1]` (`EventGenProgram.GenIn` / `LevelStopE.GenInE`, fields `trLen`,
`trDat`).

## Mathematics

Let the machine's sorted array hold, at position `r < k`, the edge `idf (pos r)` of rank `r`
(`LevelTables2.sortProg_sorted`), with time `time r = T / d (pos r)`. Times are nondecreasing in the
position (`time_mono`). Write `cumB b` for the number of positions with time `≤ batchT b`.

* `filter_down`: a downward-closed filter of `range k` is a prefix `range _`.
* `trees_slice`: batch `b` of `lumpSL idL` is exactly the slice of the sorted array between
  positions `sB b` and `cumB b`, where `sB 0 = 0` and `sB (j+1) = cumB j`. (Batch `0` via
  `LevelTables4.zero_eq_prefix`; batch `j+1` via `lumpSL_trees_succ`, `cls_eq_idL` and the absence
  of tree times between consecutive batch times, `trees_succ_eq`.)
* So `TL` is simply a copy of the sorted array (every batch is a consecutive slice, in batch
  order), and `TO` holds the cumulative counts `sB b`.

## The machine programs, verified

* `TL`: the existing verified word copy `DepthProgram.copyProg` (from `OA` to `TL`).
* `toProg` (`to_run`): one pass over the merge records (`mem (BR + 2j)` = kind, `mem (BR+2j+1)` =
  payload). It writes `TO[0] := 0`, `TO[1] := P0` (read from `PA`), and for record `j`:
  `c := GE[payload]` if the record is a tree group, else `c` unchanged; `TO[j+2] := c`.
* `tablesProg` (`tables_run`): copy then `TO` pass, cost `k * 22 + NR * 64 + 100`.

## The input condition

* `tree_fields`: from `TO[b] = sB b` (`b ≤ NB + 1`) and `TL[r] = idf (pos r)` (`r < k`), the fields
  `trLen`/`trDat` hold for every batch `b ≤ NB` of `lumpSL idL`.
* `cf_eq`, `cumB_succ_grid`, `hrec_of`: the pass's values are the counts `cumB`, given the record
  bridge: a grid record's batch time carries no tree, and a tree record's group end is the number
  of trees with time `≤` its batch time.
* `tabInE_tables`: `LevelStopE3.TabInE eId G (lumpSL idL Γ Tr τ cap t₀) …` (identity edge table).

## Not done (hypotheses here)

* The record bridge (`hP0`, `hrec` / `hrec_of`'s premises) is not derived from
  `LevelMerge2.merge_records` (records decode to `mergeT`), the tie-group tables of `LevelTables3`
  and `mergeT = batchT`.
* The slot means (`SlotIn`) are not treated here (`gridSchedule_mean_cell`, `LevelInputs.meanW`).
-/

namespace ExactMinCut.Section10.LevelTables5

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Section09
  ExactMinCut.Section09.TieBreak ExactMinCut.Section10.LevelTables2 ExactMinCut.Section10.LevelTables4
open Finset

noncomputable section

/-- `if` with a false condition. -/
lemma ifN {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

/-- `if` with a true condition. -/
lemma ifP {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

/-! ## Prefix filters -/

section Prefix

/-- A downward-closed filter of `range k` is a prefix. -/
theorem filter_down (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ r r', r' < r → r < k → P r → P r') :
    (List.range k).filter (fun r => decide (P r)) =
      List.range ((List.range k).filter (fun r => decide (P r))).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun r r' h1 h2 h3 => hP r r' h1 (by omega) h3)
    rw [List.range_succ, List.filter_append]
    by_cases hk : P k
    · have hall : ∀ r < k, P r := fun r hr => hP k r hr (by omega) hk
      have hf : (List.range k).filter (fun r => decide (P r)) = List.range k := by
        rw [List.filter_eq_self]; intro r hr; simpa using hall r (List.mem_range.1 hr)
      simp [hf, hk, List.range_succ]
    · simp only [List.filter_cons, hk, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.append_nil]
      exact ih'

/-- Membership in a downward-closed prefix. -/
theorem mem_prefix (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ r r', r' < r → r < k → P r → P r') (r : ℕ) :
    (r < k ∧ P r) ↔ r < ((List.range k).filter (fun r => decide (P r))).length := by
  have h := filter_down k P hP
  constructor
  · rintro ⟨hr, hp⟩
    have : r ∈ (List.range k).filter (fun r => decide (P r)) := by simp [hr, hp]
    rw [h] at this; exact List.mem_range.1 this
  · intro hr
    have : r ∈ List.range ((List.range k).filter (fun r => decide (P r))).length :=
      List.mem_range.2 hr
    rw [← h] at this
    simpa using this

/-- The difference of two nested downward-closed prefixes is a slice. -/
theorem filter_slice (k : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ r r', r' < r → r < k → P r → P r') (hQ : ∀ r r', r' < r → r < k → Q r → Q r')
    (hQP : ∀ r, r < k → Q r → P r) :
    (List.range k).filter (fun r => decide (P r ∧ ¬Q r)) =
      List.range' ((List.range k).filter (fun r => decide (Q r))).length
        (((List.range k).filter (fun r => decide (P r))).length -
          ((List.range k).filter (fun r => decide (Q r))).length) := by
  set a := ((List.range k).filter (fun r => decide (Q r))).length with ha
  set b := ((List.range k).filter (fun r => decide (P r))).length with hb
  have hA := mem_prefix k Q hQ
  have hB := mem_prefix k P hP
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    obtain ⟨hbk, hqb⟩ := (hA b).2 hlt
    have := (hB b).1 ⟨hbk, hQP b hbk hqb⟩
    omega
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact List.pairwise_lt_range.filter _
  · exact List.pairwise_lt_range' 1
  · intro r
    rw [List.mem_range'_1]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hr, hp, hq⟩
      have h1 := (hB r).1 ⟨hr, hp⟩
      have h2 : ¬ r < a := fun h => hq ((hA r).2 h).2
      omega
    · rintro ⟨h1, h2⟩
      obtain ⟨hr, hp⟩ := (hB r).2 (by omega)
      refine ⟨hr, hp, fun hq => ?_⟩
      have := (hA r).1 ⟨hr, hq⟩
      omega

end Prefix

/-! ## The batches of `lumpSL idL` are consecutive slices of the sorted array -/

section Slices

variable {m : ℕ} [Nonempty (Fin m)] {k : ℕ} {d : ℕ → ℝ} {T : ℝ} {idf : ℕ → Fin m}
  {pos : ℕ → ℕ} {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {t₀ δ : ℝ}

/-- The time of sorted position `r`. -/
def time (d : ℕ → ℝ) (T : ℝ) (pos : ℕ → ℕ) (r : ℕ) : ℝ := T / d (pos r)

/-- The number of sorted positions with time `≤ t`. -/
def cnt (k : ℕ) (d : ℕ → ℝ) (T : ℝ) (pos : ℕ → ℕ) (t : ℝ) : ℕ :=
  ((List.range k).filter (fun r => decide (time d T pos r ≤ t))).length

/-- The cumulative count through batch `b`. -/
def cumB (k : ℕ) (d : ℕ → ℝ) (T : ℝ) (pos : ℕ → ℕ) (Γ : Fin m → Set ℝ) (Tr : Finset (Fin m))
    (τ : Fin m → ℝ) (t₀ : ℝ) (b : ℕ) : ℕ :=
  cnt k d T pos (batchT Γ Tr τ t₀ b)

/-- The start of batch `b`'s slice. -/
def sB (k : ℕ) (d : ℕ → ℝ) (T : ℝ) (pos : ℕ → ℕ) (Γ : Fin m → Set ℝ) (Tr : Finset (Fin m))
    (τ : Fin m → ℝ) (t₀ : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => cumB k d T pos Γ Tr τ t₀ j

/-- Times are nondecreasing along the sorted positions. -/
theorem time_mono (hT : 0 < T) (hd : ∀ x, x < k → 0 < d x)
    (hpos : ∀ r, r < k → pos r < k ∧ rank d k (pos r) = r) {r r' : ℕ} (hr : r < k) (hr' : r' < k)
    (hrr : r' < r) : time d T pos r' ≤ time d T pos r := by
  obtain ⟨hpr, hrk⟩ := hpos r hr
  obtain ⟨hpr', hrk'⟩ := hpos r' hr'
  have hbef : bef d (pos r') (pos r) := by
    rw [← rank_lt_rank_iff hpr' hpr, hrk, hrk']; exact hrr
  have hle : d (pos r) ≤ d (pos r') := by
    rcases hbef with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge
  exact div_le_div_of_nonneg_left hT.le (hd _ hpr) hle

variable (hT : 0 < T) (hd : ∀ x, x < k → 0 < d x)
    (hmono : ∀ x y, x < k → y < k → x < y → idf x < idf y)
    (hpos : ∀ r, r < k → pos r < k ∧ rank d k (pos r) = r)
    (hTr : Tr = (Finset.range k).image idf) (hτ : ∀ x, x < k → τ (idf x) = T / d x)
    (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
include hT hd hpos

lemma down_le (t : ℝ) : ∀ r r', r' < r → r < k → time d T pos r ≤ t → time d T pos r' ≤ t :=
  fun r r' h1 h2 h3 => (time_mono hT hd hpos h2 (by omega) h1).trans h3

lemma cnt_le (t : ℝ) : cnt k d T pos t ≤ k := by
  unfold cnt
  calc _ ≤ (List.range k).length := List.length_filter_le _ _
    _ = k := List.length_range

lemma cnt_mono {t t' : ℝ} (h : t ≤ t') : cnt k d T pos t ≤ cnt k d T pos t' := by
  by_contra hlt
  push Not at hlt
  have hA := mem_prefix k _ (down_le hT hd hpos t)
  have hB := mem_prefix k _ (down_le hT hd hpos t')
  obtain ⟨hr, hp⟩ := (hA (cnt k d T pos t')).2 hlt
  have := (hB _).1 ⟨hr, hp.trans h⟩
  exact lt_irrefl _ this

include hmono hTr hτ hΓ hδ ht₀

/-- **Batch `b` of `lumpSL idL` is a slice of the sorted array.** -/
theorem trees_slice (cap : Fin m → ℝ) (b : ℕ) :
    (lumpSL idL Γ Tr τ cap t₀).trees b =
      (List.range' (sB k d T pos Γ Tr τ t₀ b)
        (cumB k d T pos Γ Tr τ t₀ b - sB k d T pos Γ Tr τ t₀ b)).map (fun r => idf (pos r)) := by
  cases b with
  | zero =>
    have h0 : (lumpSL idL Γ Tr τ cap t₀).trees 0 = zeroTreesL idL Γ Tr τ t₀ := by
      simp [lumpSL]
    rw [h0, zero_eq_prefix hT hd hmono hpos hTr hτ t₀]
    simp only [sB, cumB, batchT, Nat.sub_zero, LevelTables4.pre]
    rw [← List.range_eq_range']
    congr 1
    exact filter_down k (fun r => time d T pos r ≤ t₀) (down_le hT hd hpos t₀)
  | succ j =>
    rw [lumpSL_trees_succ hΓ hδ ht₀ idL cap j, ← cls_eq_idL hT hd hmono hpos hTr hτ]
    simp only [cls, sB, cumB, cnt]
    congr 1
    have hlt := batchT_lt (Tr := Tr) (τ := τ) hΓ hδ ht₀ j
    rw [← filter_slice k _ _ (down_le hT hd hpos _) (down_le hT hd hpos _)
      (fun r _ h => h.trans hlt.le)]
    apply List.filter_congr
    intro r hr
    have hrk := List.mem_range.1 hr
    obtain ⟨hpr, _⟩ := hpos r hrk
    simp only [time]
    have hmem := congrArg (fun s : Finset (Fin m) => idf (pos r) ∈ s) (trees_succ_eq (Tr := Tr)
      (τ := τ) hΓ hδ ht₀ j)
    simp only [mem_filter, eq_iff_iff] at hmem
    have hin : idf (pos r) ∈ Tr := by rw [hTr]; exact Finset.mem_image_of_mem _ (by simpa using hpr)
    rw [hτ _ hpr] at hmem
    by_cases h : T / d (pos r) = batchT Γ Tr τ t₀ (j + 1)
    · have h2 : T / d (pos r) ≤ batchT Γ Tr τ t₀ (j + 1) ∧ ¬T / d (pos r) ≤ batchT Γ Tr τ t₀ j :=
        ⟨h.le, by rw [h]; exact not_le.2 hlt⟩
      rw [decide_eq_true h]; exact (@decide_eq_true _ _ h2).symm
    · have h2 : ¬(T / d (pos r) ≤ batchT Γ Tr τ t₀ (j + 1) ∧ ¬T / d (pos r) ≤ batchT Γ Tr τ t₀ j) :=
        fun ⟨h1, h3⟩ => h (hmem.1 ⟨hin, not_le.1 h3, h1⟩).2
      rw [decide_eq_false h]; exact (@decide_eq_false _ _ h2).symm

end Slices


/-! ## The tree fields of the level's input condition -/

section Fields

variable {m : ℕ} [Nonempty (Fin m)] {k : ℕ} {d : ℕ → ℝ} {T : ℝ} {idf : ℕ → Fin m}
  {pos : ℕ → ℕ} {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {t₀ δ : ℝ}
variable (hT : 0 < T) (hd : ∀ x, x < k → 0 < d x)
    (hmono : ∀ x y, x < k → y < k → x < y → idf x < idf y)
    (hpos : ∀ r, r < k → pos r < k ∧ rank d k (pos r) = r)
    (hTr : Tr = (Finset.range k).image idf) (hτ : ∀ x, x < k → τ (idf x) = T / d x)
    (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
include hT hd hpos hΓ hδ ht₀

lemma sB_le_cumB (b : ℕ) : sB k d T pos Γ Tr τ t₀ b ≤ cumB k d T pos Γ Tr τ t₀ b := by
  cases b with
  | zero => exact Nat.zero_le _
  | succ j =>
    exact cnt_mono hT hd hpos (batchT_lt (Tr := Tr) (τ := τ) hΓ hδ ht₀ j).le

include hmono hTr hτ

/-- **The tree fields.** If `TO + b` holds the slice start `sB b` (`b ≤ NB + 1`) and `TL + r` holds
the sorted array's edge `idf (pos r)` (`r < k`), then for every batch `b ≤ NB` the offsets and the
data are exactly those of `lumpSL idL`. -/
theorem tree_fields (cap : Fin m → ℝ) {M : ℕ → ℕ} {TO TL NB : ℕ}
    (hTO : ∀ b, b ≤ NB + 1 → M (TO + b) = sB k d T pos Γ Tr τ t₀ b)
    (hTL : ∀ r, r < k → M (TL + r) = (idf (pos r) : ℕ)) (b : ℕ) (hb : b ≤ NB) :
    M (TO + b + 1) = M (TO + b) + ((lumpSL idL Γ Tr τ cap t₀).trees b).length ∧
      ∀ t (ht : t < ((lumpSL idL Γ Tr τ cap t₀).trees b).length),
        M (TL + (M (TO + b) + t)) = (((lumpSL idL Γ Tr τ cap t₀).trees b)[t] : ℕ) := by
  have hsl := trees_slice hT hd hmono hpos hTr hτ hΓ hδ ht₀ cap b
  have hle := sB_le_cumB hT hd hpos hΓ hδ ht₀ (Tr := Tr) (τ := τ) b
  have hck : cumB k d T pos Γ Tr τ t₀ b ≤ k := cnt_le hT hd hpos _
  have hb1 : M (TO + b + 1) = cumB k d T pos Γ Tr τ t₀ b := by
    rw [add_assoc, hTO (b + 1) (by omega)]; rfl
  have hb0 : M (TO + b) = sB k d T pos Γ Tr τ t₀ b := hTO b (by omega)
  refine ⟨?_, fun t ht => ?_⟩
  · rw [hb1, hb0, hsl, List.length_map, List.length_range']; omega
  · have ht' : t < cumB k d T pos Γ Tr τ t₀ b - sB k d T pos Γ Tr τ t₀ b := by
      rw [hsl, List.length_map, List.length_range'] at ht; exact ht
    simp only [hsl, List.getElem_map, List.getElem_range']
    rw [hb0, hTL _ (by omega)]
    simp

end Fields

/-! ## The `TO` pass over the merge records -/

section ToPass

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `BR + 2 j` (kind) and `BR + 2 j + 1` (payload). Registers: `100 = j`, `101 = NR`, `102 = BR`,
`103 = GE`, `104 = TO`, `105 = c`. -/
def kAddr : Expr := .bin .add (.reg 102) (.bin .mul (.const 2) (.reg 100))
def pAddr : Expr := .bin .add kAddr (.const 1)
def gAddr : Expr := .bin .add (.reg 103) (.load pAddr)
def tAddr : Expr := .bin .add (.bin .add (.reg 104) (.reg 100)) (.const 2)

/-- One record: `if kind then c := GE[payload]`; `TO[j+2] := c`; `j := j + 1`. -/
def toBody : Stmt :=
  .seq (.cond (.load kAddr) (.assign 105 (.load gAddr)) .nop)
    (.seq (.store tAddr (.reg 105)) (.assign 100 (.bin .add (.reg 100) (.const 1))))

/-- The running value after `j` records. -/
def cf (P0 : ℕ) (kind pay ge : ℕ → ℕ) : ℕ → ℕ
  | 0 => P0
  | j + 1 => if kind j = 0 then cf P0 kind pay ge j else ge (pay j)

/-- The loop invariant after `j` records, over the memory `M1`. -/
def TJ (NR BR GE TO P0 : ℕ) (kind pay ge : ℕ → ℕ) (M1 : ℕ → ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 100 = j ∧ st.regs 101 = NR ∧ st.regs 102 = BR ∧ st.regs 103 = GE ∧ st.regs 104 = TO ∧
    st.regs 105 = cf P0 kind pay ge j ∧
    ∀ a, st.mem a = if TO + 2 ≤ a ∧ a < TO + 2 + j then cf P0 kind pay ge (a - (TO + 2) + 1)
      else M1 a

variable {NR BR GE TO P0 : ℕ} {kind pay ge : ℕ → ℕ} {M1 : ℕ → ℕ}

theorem toBody_T (hw1 : 1 < 2 ^ w) (hT : TO + NR + 2 < 2 ^ w) (hBR : BR + 2 * NR ≤ TO)
    (hk : ∀ j, j < NR → M1 (BR + 2 * j) = kind j)
    (hp : ∀ j, j < NR → M1 (BR + 2 * j + 1) = pay j)
    (hg : ∀ j, j < NR → kind j ≠ 0 → GE + pay j < TO ∧ M1 (GE + pay j) = ge (pay j))
    (j : ℕ) (hj : j < NR) :
    Triple w p ω (TJ NR BR GE TO P0 kind pay ge M1 j) toBody
      (fun o st => o = .normal ∧ TJ NR BR GE TO P0 kind pay ge M1 (j + 1) st) 60 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h100, h101, h102, h103, h104, h105, hmem⟩ := hst
  have hlow : ∀ a, a < TO → st.mem a = M1 a := by
    intro a ha; rw [hmem]; split_ifs with h
    · omega
    · rfl
  have h2w : 2 < 2 ^ w := by omega
  have h2j : 2 * j < 2 ^ w := by omega
  have hBj : BR + 2 * j < 2 ^ w := by omega
  have hBj1 : BR + 2 * j + 1 < 2 ^ w := by omega
  have hTj : TO + j < 2 ^ w := by omega
  have hTj2 : TO + j + 2 < 2 ^ w := by omega
  have hka : kAddr.eval w st = some (BR + 2 * j) := by
    simp [kAddr, Expr.eval, BinOp.eval, h100, h102, h2w, h2j, hBj]
  have hkv : (Expr.load kAddr).eval w st = some (kind j) := by
    have hm : st.mem (BR + 2 * j) = kind j := by rw [hlow (BR + 2 * j) (by omega), hk j hj]
    simp [Expr.eval, hka, hm]
  have hpa : pAddr.eval w st = some (BR + 2 * j + 1) := by
    simp [pAddr, Expr.eval, hka, BinOp.eval, hw1, hBj1]
  -- the tail after the conditional
  have tail : ∀ st1 : State, st1.regs 100 = j → st1.regs 101 = NR → st1.regs 102 = BR →
      st1.regs 103 = GE → st1.regs 104 = TO → st1.regs 105 = cf P0 kind pay ge (j + 1) →
      st1.mem = st.mem →
      Triple w p ω (· = st1)
        (.seq (.store tAddr (.reg 105)) (.assign 100 (.bin .add (.reg 100) (.const 1))))
        (fun o x => o = .normal ∧ TJ NR BR GE TO P0 kind pay ge M1 (j + 1) x) 30 := by
    intro st1 e100 e101 e102 e103 e104 e105 emem
    have hj1w : j + 1 < 2 ^ w := by omega
    have hta1 : tAddr.eval w st1 = some (TO + j + 2) := by
      simp [tAddr, Expr.eval, BinOp.eval, e100, e104, h2w, hTj, hTj2]
    have hj11 : (Expr.bin .add (.reg 100) (.const 1)).eval w st1 = some (j + 1) := by
      simp [Expr.eval, BinOp.eval, e100, hw1, hj1w]
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (v := cf P0 kind pay ge (j + 1)) hta1 (by simp [Expr.eval, e105]))
      (CCLin.T_fin (CCLin.T_assign (r := 100) hj11) ?_)) ?_
    · refine ⟨rfl, by simp, by simp [e101], by simp [e102], by simp [e103], by simp [e104],
        by simp [e105], fun a => ?_⟩
      simp only [Function.update_apply]
      by_cases ha : a = TO + j + 2
      · subst ha
        simp only [ite_true]
        rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
        congr 1; omega
      · rw [ite_eq_right_iff.2 (fun h => absurd h ha), emem, hmem]
        split_ifs with h1 h2 h2
        · rfl
        · omega
        · omega
        · rfl
    · simp [tAddr, Expr.size]
  by_cases hk0 : kind j = 0
  · have hc : cf P0 kind pay ge (j + 1) = cf P0 kind pay ge j := by simp [cf, hk0]
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_condF (by rw [hkv, hk0]) CCLin.T_nop)
      (tail st h100 h101 h102 h103 h104 (by rw [hc, h105]) rfl)) ?_
    simp [kAddr, Expr.size]
  · obtain ⟨hgl, hgv⟩ := hg j hj hk0
    have hgv' : (Expr.load gAddr).eval w st = some (ge (pay j)) := by
      have hpv : st.mem (BR + 2 * j + 1) = pay j := by rw [hlow _ (by omega), hp j hj]
      have hgw : GE + pay j < 2 ^ w := by omega
      simp [gAddr, Expr.eval, BinOp.eval, hpa, hpv, h103, hlow _ hgl, hgv, hgw]
    have hc : cf P0 kind pay ge (j + 1) = ge (pay j) := by simp [cf, hk0]
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_condT hkv hk0 (CCLin.T_assign hgv'))
      (tail _ (by simp [h100]) (by simp [h101]) (by simp [h102]) (by simp [h103])
        (by simp [h104]) (by simp [hc]) rfl)) ?_
    simp [kAddr, gAddr, pAddr, Expr.size]


/-- **The `TO` pass.** Load the parameters, `TO[0] := 0`, `TO[1] := c := mem[PA]`, then one
`toBody` per record. -/
def toProg (NR BR GE TO PA : ℕ) : Stmt :=
  .seq (.assign 101 (.const NR)) (.seq (.assign 102 (.const BR)) (.seq (.assign 103 (.const GE))
    (.seq (.assign 104 (.const TO)) (.seq (.assign 105 (.load (.const PA)))
      (.seq (.store (.const TO) (.const 0)) (.seq (.store (.const (TO + 1)) (.reg 105))
        (.seq (.assign 100 (.const 0)) (.loop (.bin .lt (.reg 100) (.reg 101)) toBody))))))))

/-- **The `TO` pass is correct.** From memory `M0` holding the records (`kind`, `pay` below `TO`),
the group-end table (`ge`, below `TO`) and `P0 = M0 PA`, the pass halts with `TO[0] = 0` and
`TO[b+1] = cf b` for `b ≤ NR`, every address outside `[TO, TO + NR + 2)` unchanged, at cost linear
in `NR`. -/
theorem to_run (hw1 : 1 < 2 ^ w) {M0 : ℕ → ℕ} {PA : ℕ} (hT : TO + NR + 2 < 2 ^ w)
    (hBR : BR + 2 * NR ≤ TO) (hPA : PA < TO) (hGE : GE < 2 ^ w)
    (hk : ∀ j, j < NR → M0 (BR + 2 * j) = kind j)
    (hp : ∀ j, j < NR → M0 (BR + 2 * j + 1) = pay j)
    (hg : ∀ j, j < NR → kind j ≠ 0 → GE + pay j < TO ∧ M0 (GE + pay j) = ge (pay j)) :
    Triple w p ω (fun st => st.mem = M0) (toProg NR BR GE TO PA)
      (fun o st => o = .normal ∧ st.mem TO = 0 ∧
        (∀ b, b ≤ NR → st.mem (TO + (b + 1)) = cf (M0 PA) kind pay ge b) ∧
        ∀ a, (a < TO ∨ TO + NR + 2 ≤ a) → st.mem a = M0 a)
      (NR * 64 + 60) := by
  refine Boruvka.lift fun st hM => ?_
  set P0 := M0 PA
  set M1 : ℕ → ℕ := Function.update (Function.update M0 TO 0) (TO + 1) P0
  have hM1 : ∀ a, a < TO → M1 a = M0 a := by
    intro a ha
    simp only [M1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := TJ NR BR GE TO P0 kind pay ge M1) (r := 100) (rb := 101) (N := NR) (b := 60) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => toBody_T hw1 hT hBR (fun j hj => by rw [hM1 _ (by omega)]; exact hk j hj)
      (fun j hj => by rw [hM1 _ (by omega)]; exact hp j hj)
      (fun j hj hk0 => by
        obtain ⟨h1, h2⟩ := hg j hj hk0
        exact ⟨h1, by rw [hM1 _ h1]; exact h2⟩) j hj)
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  have cN : NR < 2 ^ w := by omega
  have cB : BR < 2 ^ w := by omega
  have cT : TO < 2 ^ w := by omega
  have cT1 : TO + 1 < 2 ^ w := by omega
  have cP : PA < 2 ^ w := by omega
  -- the straight-line prologue
  let s1 : State := { st with regs := Function.update st.regs 101 NR }
  let s2 : State := { s1 with regs := Function.update s1.regs 102 BR }
  let s3 : State := { s2 with regs := Function.update s2.regs 103 GE }
  let s4 : State := { s3 with regs := Function.update s3.regs 104 TO }
  let s5 : State := { s4 with regs := Function.update s4.regs 105 P0 }
  let s6 : State := { s5 with mem := Function.update s5.mem TO 0, touched := s5.touch TO }
  let s7 : State := { s6 with mem := Function.update s6.mem (TO + 1) P0, touched := s6.touch (TO + 1) }
  let s8 : State := { s7 with regs := Function.update s7.regs 100 0 }
  have e5 : (Expr.load (.const PA)).eval w s4 = some P0 := by
    simp [Expr.eval, cP, s4, s3, s2, s1, hM, P0]
  have e7 : (Expr.reg 105).eval w s6 = some P0 := by simp [Expr.eval, s6, s5]
  have hJ0 : TJ NR BR GE TO P0 kind pay ge M1 0 s8 := by
    refine ⟨by simp [s8], by simp [s8, s7, s6, s5, s4, s3, s2, s1],
      by simp [s8, s7, s6, s5, s4, s3, s2], by simp [s8, s7, s6, s5, s4, s3],
      by simp [s8, s7, s6, s5, s4], by simp [s8, s7, s6, s5, cf], fun a => ?_⟩
    have : ¬(TO + 2 ≤ a ∧ a < TO + 2 + 0) := by omega
    rw [ifN this]
    simp [s8, s7, s6, s5, s4, s3, s2, s1, M1, hM]
  have e1 : (Expr.const NR).eval w st = some NR := by simp [Expr.eval, cN]
  have e2 : (Expr.const BR).eval w s1 = some BR := by simp [Expr.eval, cB]
  have e3 : (Expr.const GE).eval w s2 = some GE := by simp [Expr.eval, hGE]
  have e4 : (Expr.const TO).eval w s3 = some TO := by simp [Expr.eval, cT]
  have e6a : (Expr.const TO).eval w s5 = some TO := by simp [Expr.eval, cT]
  have e6v : (Expr.const 0).eval w s5 = some 0 := by simp [Expr.eval, c0]
  have e7a : (Expr.const (TO + 1)).eval w s6 = some (TO + 1) := by simp [Expr.eval, cT1]
  have e8 : (Expr.const 0).eval w s7 = some 0 := by simp [Expr.eval, c0]
  have hpost : ∀ (o : Outcome) x, (o = Outcome.normal ∧ TJ NR BR GE TO P0 kind pay ge M1 NR x) →
      o = Outcome.normal ∧ x.mem TO = 0 ∧
        (∀ b, b ≤ NR → x.mem (TO + (b + 1)) = cf (M0 PA) kind pay ge b) ∧
        ∀ a, (a < TO ∨ TO + NR + 2 ≤ a) → x.mem a = M0 a := by
    rintro o x ⟨ho, -, -, -, -, -, -, hmem⟩
    refine ⟨ho, ?_, fun b hb => ?_, fun a ha => ?_⟩
    · rw [hmem, ifN (by omega)]
      simp [M1]
    · rcases b with _ | b
      · rw [hmem, ifN (by omega)]
        simp [M1, cf, P0]
      · rw [hmem, ifP (by omega)]
        congr 1; omega
    · rw [hmem, ifN (by omega)]
      simp only [M1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine triple_cost_mono
    (CCLin.T_seq (CCLin.T_assign (r := 101) e1)
    (CCLin.T_seq (CCLin.T_assign (r := 102) e2)
    (CCLin.T_seq (CCLin.T_assign (r := 103) e3)
    (CCLin.T_seq (CCLin.T_assign (r := 104) e4)
    (CCLin.T_seq (CCLin.T_assign (r := 105) e5)
    (CCLin.T_seq (CCLin.T_store e6a e6v)
    (CCLin.T_seq (CCLin.T_store e7a e7)
    (CCLin.T_seq (CCLin.T_assign (r := 100) e8)
      (triple_conseq hloop (fun x hx => by subst hx; exact hJ0) hpost le_rfl)))))))))
    (by simp [Expr.size]; omega)

end ToPass

/-! ## The whole table pass: copy the sorted array to `TL`, then the `TO` pass -/

section Tables

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **The table pass.** `TL[0..k) := OA[0..k)` (word copy), then `toProg`. -/
def tablesProg (k OA TL NR BR GE TO PA : ℕ) : Stmt :=
  .seq (.assign 96 (.const k)) (.seq (.assign 97 (.const OA)) (.seq (.assign 98 (.const TL))
    (.seq DepthProgram.copyProg (toProg NR BR GE TO PA))))

/-- **The table pass is correct.** Layout: sorted array `OA`, records `BR`, group-end table `GE`,
prefix count at `PA` all lie below `TL`; `TL + k ≤ TO`. The pass halts with `TL[r] = OA[r]`
(`r < k`), `TO[0] = 0`, `TO[b+1] = cf b` (`b ≤ NR`), and every address below `TL` unchanged, at
cost `k * 22 + NR * 64 + 100`. -/
theorem tables_run (hw1 : 1 < 2 ^ w) {M0 : ℕ → ℕ} {k OA TL NR BR GE TO PA : ℕ}
    {kind pay ge : ℕ → ℕ} (hT : TO + NR + 2 < 2 ^ w) (hOA : OA + k ≤ TL) (hTL : TL + k ≤ TO)
    (hBR : BR + 2 * NR ≤ TL) (hPA : PA < TL) (hGE : GE < TL)
    (hk : ∀ j, j < NR → M0 (BR + 2 * j) = kind j)
    (hp : ∀ j, j < NR → M0 (BR + 2 * j + 1) = pay j)
    (hg : ∀ j, j < NR → kind j ≠ 0 → GE + pay j < TL ∧ M0 (GE + pay j) = ge (pay j)) :
    Triple w p ω (fun st => st.mem = M0) (tablesProg k OA TL NR BR GE TO PA)
      (fun o st => o = .normal ∧ (∀ r, r < k → st.mem (TL + r) = M0 (OA + r)) ∧
        st.mem TO = 0 ∧ (∀ b, b ≤ NR → st.mem (TO + (b + 1)) = cf (M0 PA) kind pay ge b) ∧
        ∀ a, a < TL → st.mem a = M0 a)
      (k * 22 + NR * 64 + 100) := by
  refine Boruvka.lift fun st hM => ?_
  have cK : k < 2 ^ w := by omega
  have cO : OA < 2 ^ w := by omega
  have cL : TL < 2 ^ w := by omega
  let s1 : State := { st with regs := Function.update st.regs 96 k }
  let s2 : State := { s1 with regs := Function.update s1.regs 97 OA }
  let s3 : State := { s2 with regs := Function.update s2.regs 98 TL }
  have e1 : (Expr.const k).eval w st = some k := by simp [Expr.eval, cK]
  have e2 : (Expr.const OA).eval w s1 = some OA := by simp [Expr.eval, cO]
  have e3 : (Expr.const TL).eval w s2 = some TL := by simp [Expr.eval, cL]
  let Mid : State → Prop := fun x => (∀ j < k, x.mem (TL + j) = M0 (OA + j)) ∧
    ∀ a, (a < TL ∨ TL + k ≤ a) → x.mem a = M0 a
  have hcopy : Triple w p ω (· = s3) DepthProgram.copyProg (fun o x => o = .normal ∧ Mid x)
      (k * 22 + 7) :=
    triple_conseq (DepthProgram.copyProg_triple (M0 := M0) (Q := OA) (D := TL) (N := k) hw1 (Or.inl hOA) (by omega) (by omega))
      (fun x hx => by subst hx; exact ⟨by simp [s3, s2, s1], by simp [s3, s2, s1],
        by simp [s3], by simp [s3, s2, s1, hM]⟩)
      (fun o x hx => hx) le_rfl
  have hto : Triple w p ω Mid (toProg NR BR GE TO PA)
      (fun o st => o = .normal ∧ (∀ r, r < k → st.mem (TL + r) = M0 (OA + r)) ∧
        st.mem TO = 0 ∧ (∀ b, b ≤ NR → st.mem (TO + (b + 1)) = cf (M0 PA) kind pay ge b) ∧
        ∀ a, a < TL → st.mem a = M0 a) (NR * 64 + 60) := by
    refine Boruvka.lift fun x hx => ?_
    have hbel : ∀ a, a < TL → x.mem a = M0 a := fun a ha => hx.2 a (Or.inl ha)
    refine triple_conseq (to_run (M0 := x.mem) (PA := PA) (kind := kind) (pay := pay) (ge := ge)
      hw1 hT (by omega) (by omega) (by omega)
      (fun j hj => by rw [hbel _ (by omega)]; exact hk j hj)
      (fun j hj => by rw [hbel _ (by omega)]; exact hp j hj)
      (fun j hj hk0 => by
        obtain ⟨h1, h2⟩ := hg j hj hk0
        exact ⟨by omega, by rw [hbel _ h1]; exact h2⟩))
      (fun y hy => by subst hy; rfl) (fun o y hy => ?_) le_rfl
    obtain ⟨ho, h0, hb, hout⟩ := hy
    refine ⟨ho, fun r hr => ?_, h0, fun b hb' => ?_, fun a ha => ?_⟩
    · rw [hout _ (Or.inl (by omega))]; exact hx.1 r hr
    · rw [hb b hb', hbel PA hPA]
    · rw [hout _ (Or.inl (by omega))]; exact hbel a ha
  refine triple_cost_mono
    (CCLin.T_seq (CCLin.T_assign (r := 96) e1)
    (CCLin.T_seq (CCLin.T_assign (r := 97) e2)
    (CCLin.T_seq (CCLin.T_assign (r := 98) e3)
      (triple_seq hcopy hto)))) (by simp [Expr.size]; omega)

end Tables


/-! ## Assembly: the level's input condition for `lumpSL idL` -/

section Assemble

/-- **The pass's running value is the cumulative count** under the record bridge. -/
theorem cf_eq {P0 NR : ℕ} {kind pay ge cum : ℕ → ℕ} (h0 : P0 = cum 0)
    (hstep : ∀ j, j < NR → cum (j + 1) = if kind j = 0 then cum j else ge (pay j)) :
    ∀ b, b ≤ NR → cf P0 kind pay ge b = cum b := by
  intro b hb
  induction b with
  | zero => simpa [cf] using h0
  | succ j ih =>
    rw [hstep j (by omega), cf, ih (by omega)]

variable {m : ℕ} [Nonempty (Fin m)] {k : ℕ} {d : ℕ → ℝ} {T : ℝ} {idf : ℕ → Fin m}
  {pos : ℕ → ℕ} {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {t₀ δ : ℝ}
variable (hT : 0 < T) (hd : ∀ x, x < k → 0 < d x)
    (hmono : ∀ x y, x < k → y < k → x < y → idf x < idf y)
    (hpos : ∀ r, r < k → pos r < k ∧ rank d k (pos r) = r)
    (hTr : Tr = (Finset.range k).image idf) (hτ : ∀ x, x < k → τ (idf x) = T / d x)
    (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
include hT hd hmono hpos hTr hτ hΓ hδ ht₀

/-- **A grid batch adds no tree.** If no sorted tree has time `batchT (j+1)`, the cumulative count
does not change. -/
theorem cumB_succ_grid (j : ℕ) (hno : ∀ r, r < k → time d T pos r ≠ batchT Γ Tr τ t₀ (j + 1)) :
    cumB k d T pos Γ Tr τ t₀ (j + 1) = cumB k d T pos Γ Tr τ t₀ j := by
  simp only [cumB, cnt]
  congr 1
  apply List.filter_congr
  intro r hr
  have hrk := List.mem_range.1 hr
  obtain ⟨hpr, _⟩ := hpos r hrk
  have hlt := batchT_lt (Tr := Tr) (τ := τ) hΓ hδ ht₀ j
  have hmem := congrArg (fun s : Finset (Fin m) => idf (pos r) ∈ s) (trees_succ_eq (Tr := Tr)
    (τ := τ) hΓ hδ ht₀ j)
  simp only [mem_filter, eq_iff_iff] at hmem
  have hin : idf (pos r) ∈ Tr := by rw [hTr]; exact Finset.mem_image_of_mem _ (by simpa using hpr)
  rw [hτ _ hpr] at hmem
  have hne := hno r hrk
  simp only [time] at hne ⊢
  by_cases h : T / d (pos r) ≤ batchT Γ Tr τ t₀ j
  · exact (decide_eq_true (h.trans hlt.le)).trans (decide_eq_true h).symm
  · exact (decide_eq_false fun h1 => hne (hmem.1 ⟨hin, not_le.1 h, h1⟩).2).trans
      (decide_eq_false h).symm

/-- **The record bridge from times.** If a grid record (`kind j = 0`) stands for a batch time with
no tree, and a tree record's group end `ge (pay j)` is the count of trees with time
`≤ batchT (j+1)`, then the pass's step relation holds. -/
theorem hrec_of {NR : ℕ} {kind pay ge : ℕ → ℕ}
    (hgrid : ∀ j, j < NR → kind j = 0 →
      ∀ r, r < k → time d T pos r ≠ batchT Γ Tr τ t₀ (j + 1))
    (htree : ∀ j, j < NR → kind j ≠ 0 → ge (pay j) = cnt k d T pos (batchT Γ Tr τ t₀ (j + 1))) :
    ∀ j, j < NR → cumB k d T pos Γ Tr τ t₀ (j + 1) =
      if kind j = 0 then cumB k d T pos Γ Tr τ t₀ j else ge (pay j) := by
  intro j hj
  by_cases hk : kind j = 0
  · rw [ifP hk]; exact cumB_succ_grid hT hd hmono hpos hTr hτ hΓ hδ ht₀ j (hgrid j hj hk)
  · rw [ifN hk, htree j hj hk]; rfl

/-- **The level's input condition for `lumpSL idL`, identity edge table.** If the memory holds the
copied sorted array at `TL` (`TL[r] = idf (pos r)`) and the `TO` pass's output (`TO[0] = 0`,
`TO[b+1] = cf b`), with the record bridge (`P0` = number of batch-0 trees, record `j` gives the
count through batch `j+1`), and the remaining fields (edges, counts layout, identity order
table) hold, then `TabInE eId G (lumpSL idL Γ Tr τ cap t₀) L Ev H TO TL OR M`. -/
theorem tabInE_tables {n : ℕ} (G : ExactMinCut.Graph.Multigraph (Fin n) (Fin m)) (cap : Fin m → ℝ)
    {L Ev H TO TL OR NR P0 : ℕ} {kind pay ge : ℕ → ℕ} {M : ℕ → ℕ}
    (hTL : ∀ r, r < k → M (TL + r) = (idf (pos r) : ℕ)) (hTO0 : M TO = 0)
    (hTOs : ∀ b, b ≤ NR → M (TO + (b + 1)) = cf P0 kind pay ge b)
    (hP0 : P0 = cumB k d T pos Γ Tr τ t₀ 0)
    (hrec : ∀ j, j < NR → cumB k d T pos Γ Tr τ t₀ (j + 1) =
      if kind j = 0 then cumB k d T pos Γ Tr τ t₀ j else ge (pay j))
    (hL : ∀ i, i < L → i / m ≤ NR) (hTOl : TO + NR + 2 ≤ H) (hTLl : TL + k ≤ H)
    (edges : EdgesIn G M) (edgeLay : 2 * m ≤ H) (cntLay : H + L ≤ Ev)
    (ord : ∀ j < m, M (OR + j) = j) (ordLay : OR + m ≤ H) :
    LevelStopE3.TabInE LevelStopE.eId G (lumpSL idL Γ Tr τ cap t₀) L Ev H TO TL OR M := by
  have hcf := cf_eq hP0 hrec
  have hTO : ∀ b, b ≤ NR + 1 → M (TO + b) = sB k d T pos Γ Tr τ t₀ b := by
    intro b hb
    rcases b with _ | b
    · simpa [sB] using hTO0
    · rw [hTOs b (by omega), hcf b (by omega)]; rfl
  have hf := tree_fields hT hd hmono hpos hTr hτ hΓ hδ ht₀ cap hTO hTL
  refine ⟨edges, edgeLay, cntLay, fun j hj => ?_, ordLay, fun i hi _ => ?_,
    fun i hi _ => (hf (i / m) (hL i hi)).1, fun i hi _ => ?_,
    fun i hi _ => (hf (i / m) (hL i hi)).2⟩
  · rw [ord j hj, LevelStopE.slotEdgeE_eId, Nat.mod_eq_of_lt hj]
  · have := hL i hi; omega
  · have hb := hL i hi
    rw [add_assoc, hTOs _ hb, hcf _ hb]
    have : cumB k d T pos Γ Tr τ t₀ (i / m) ≤ k := cnt_le hT hd hpos _
    omega

end Assemble

end

end ExactMinCut.Section10.LevelTables5

import Mathlib
import ExactMinCut.Section10.LevelTables5
import ExactMinCut.Section10.LevelSchedule
import ExactMinCut.Section10.LevelMerge2

/-!
# Level tables, part 6: the record bridge of the `TO` pass

`LevelTables5.tabInE_tables` proves the level's input condition `TabInE` for `lumpSL idL` from the
`TO` pass, under three record-to-count hypotheses:

* `hP0`: the value `P0` read at `PA` is the number of batch-`0` trees;
* a grid record's batch time is not a tree time;
* a tree record's group-end value `ge (pay j)` is the number of trees with time `≤ batchT (j+1)`.

This file discharges all three from the merge (`LevelMerge.pointer_merge`, whose records are
`LevelMerge2.recK`/`recP` of the pointer states `pSt`), the tie groups (`LevelTables3.gc`) and
`mergeT = batchT` (`LevelTables.mergeT_eq_batchT`), and verifies the machine pass that writes the
group-end table.

## Mathematics

With the sorted array's denominators `ds r = d (pos r)` and the group times `L = Lgrp ds k T`:

* `memL`: the group times are exactly the initial-tree times (`mergeT_eq` then gives
  `mergeT = batchT`).
* `timeL`: `T / ds r ≤ L[g] ↔ gc (r+1) ≤ g+1` (group order is time order).
* `cnt_L`: the number of trees with time `≤ L[g]` is `cntG (g+1)`, the number of sorted positions
  whose group number is `≤ g+1`.
* `notMem_of_grid`: a grid point emitted by the pointer merge (strictly between the previous batch
  time and the next group time) is not a group time.
* `bridge_grid`, `bridge_tree`, `bridge_P0`: the three hypotheses, with
  `kind j = recK (pSt j)`, `pay j = recP (pSt j)`, `ge g = cntG (g+1)`, `P0 = cntG g₀`.
* `tabInE_merge`: `TabInE` for `lumpSL idL` from the `TO` pass's output with these record values,
  with no record hypotheses left.

## Group-end table

* `cntG_eq`, `ge_table`: `cntG h` is the start of group `h` (`posf h`) for `h < G` and `k` for
  `h = G`, so the tie pass's start table (`mem (SA + g + 1) = posf g`) plus one store
  `SA + G + 1 := k` (`geStore_run`, cost 3) holds `cntG h` at `SA + h + 1` for every `h ≤ G`.
* `to_inputs`: the `TO` pass reads `cntG (pay j + 1)` at `GE + pay j` with `GE = SA + 2` for every
  tree record and `cntG g₀` at `PA = SA + g₀ + 1`: the `hg`/`M0 PA` inputs of
  `LevelTables5.tables_run` in the form `tabInE_merge` takes.

## Not done

* The slot means (`SlotIn`'s `ys`/`ds` fields) are not treated here.
* The full chain (priorities → tau → sort → tie → merge → tables) is not composed into one program;
  `tabInE_merge` states the condition from the memory facts the passes produce.
-/

namespace ExactMinCut.Section10.LevelTables6

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Section09
  ExactMinCut.Section09.TieBreak ExactMinCut.Section10.LevelTables2 ExactMinCut.Section10.LevelTables3
  ExactMinCut.Section10.LevelMerge ExactMinCut.Section10.LevelTables5 ExactMinCut.Section09.CompSched
open Finset

noncomputable section

/-! ## Group counts -/

/-- The number of sorted positions whose group number is `≤ h`. -/
def cntG (ds : ℕ → ℝ) (k h : ℕ) : ℕ :=
  ((List.range k).filter (fun r => decide (gc ds (r + 1) ≤ h))).length

section Math

variable {ds : ℕ → ℝ} {k : ℕ} {T : ℝ}

/-- **Group order is time order.** -/
theorem timeL (hA : ∀ i j, i ≤ j → j < k → ds j ≤ ds i) (hT : 0 < T)
    (hposd : ∀ r, r < k → 0 < ds r) {g r : ℕ} (hg : g < (Lgrp ds k T).length) (hr : r < k) :
    T / ds r ≤ (Lgrp ds k T)[g] ↔ gc ds (r + 1) ≤ g + 1 := by
  have hgS : g < (starts ds k).length := by simpa [Lgrp] using hg
  rw [LevelSchedule.Lgrp_get hg]
  have hs : (starts ds k)[g] < k := LevelSchedule.starts_get_lt hgS
  obtain ⟨hgc, -⟩ := LevelSchedule.gc_starts_get hgS
  rw [div_le_div_iff_of_pos_left hT (hposd r hr) (hposd _ hs), ← hgc]
  have key := gc_lt_iff hA hs hr
  constructor
  · intro h; by_contra h'; exact (not_lt.2 h) (key.1 (lt_of_not_ge h'))
  · intro h; by_contra h'; exact (not_lt.2 h) (key.2 (lt_of_not_ge h'))

/-- **Every sorted time is the time of its group.** -/
theorem time_eq_L (hA : ∀ i j, i ≤ j → j < k → ds j ≤ ds i) {r : ℕ} (hr : r < k) :
    ∃ (g : ℕ) (hg : g < (Lgrp ds k T).length), (Lgrp ds k T)[g] = T / ds r ∧
      gc ds (r + 1) = g + 1 := by
  have h1 : 1 ≤ gc ds (r + 1) := gc_pos r
  have h2 : gc ds (r + 1) ≤ gc ds k := gc_mono (by omega)
  have hlen : (Lgrp ds k T).length = gc ds k := LevelSchedule.length_Lgrp
  have hg : gc ds (r + 1) - 1 < (Lgrp ds k T).length := by omega
  refine ⟨gc ds (r + 1) - 1, hg, ?_, by omega⟩
  have hgS : gc ds (r + 1) - 1 < (starts ds k).length := by simpa [Lgrp] using hg
  rw [LevelSchedule.Lgrp_get hg]
  have hs := LevelSchedule.starts_get_lt hgS
  obtain ⟨hgc, -⟩ := LevelSchedule.gc_starts_get hgS
  have : gc ds ((starts ds k)[gc ds (r + 1) - 1] + 1) = gc ds (r + 1) := by rw [hgc]; omega
  rw [(gc_eq_iff hA hs hr).1 this]

/-- **A grid point of the pointer merge is not a group time.** If `x < v`, the pointer invariant
`PInv L g x` holds, and `v` lies below the next group time `L[g]` (when it exists), then
`v ∉ L`. -/
theorem notMem_of_grid {L : List ℝ} (hL : L.Pairwise (· < ·)) {g : ℕ} {x v : ℝ}
    (hP : PInv L g x) (hxv : x < v) (hne : ∀ h : g < L.length, v < L[g]) : v ∉ L := by
  intro hv
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
  obtain ⟨_, hlo, hhi⟩ := hP
  by_cases hig : i < g
  · have := hlo i hi hig; rw [hiv] at this; linarith
  · have hgl : g < L.length := by omega
    have h1 := hne hgl
    have h2 : L[g] ≤ L[i] := by
      rcases Nat.eq_or_lt_of_le (not_lt.1 hig) with h | h
      · subst h; exact le_rfl
      · exact (List.pairwise_iff_getElem.1 hL g i hgl hi h).le
    rw [hiv] at h2; linarith

end Math

lemma gridOK {m D : ℕ} (hD : 1 ≤ D) : ∀ _ : Fin m, IsGrid (1 / ((D : ℝ) + 1)) (gridSet 1 D) :=
  fun _ => isGrid_gridSet one_pos hD

lemma deltaOK {D : ℕ} (hD : 1 ≤ D) : 1 / ((D : ℝ) + 1) < 1 := by
  rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
  linarith

/-! ## The bridge for the sorted array of `LevelTables5` -/

section Bridge

variable {m : ℕ} [Nonempty (Fin m)] {k : ℕ} {d : ℕ → ℝ} {T : ℝ} {idf : ℕ → Fin m}
  {pos : ℕ → ℕ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ}

/-- The group times of the sorted array. -/
abbrev Lg (k : ℕ) (d : ℕ → ℝ) (T : ℝ) (pos : ℕ → ℕ) : List ℝ := Lgrp (fun r => d (pos r)) k T

variable (hT : 0 < T) (hd : ∀ x, x < k → 0 < d x)
    (hpos : ∀ r, r < k → pos r < k ∧ rank d k (pos r) = r)
    (hTr : Tr = (Finset.range k).image idf) (hτ : ∀ x, x < k → τ (idf x) = T / d x)
include hT hd hpos

lemma hA' : ∀ i j, i ≤ j → j < k → d (pos j) ≤ d (pos i) :=
  sorted_antitone (fun r hr => (hpos r hr).1) (fun r hr => (hpos r hr).2)

lemma hposd' : ∀ r, r < k → 0 < d (pos r) := fun r hr => hd _ (hpos r hr).1

lemma pairwise' : (Lg k d T pos).Pairwise (· < ·) :=
  Lgrp_pairwise (hA' hT hd hpos) hT (hposd' hT hd hpos)

include hTr hτ in
/-- **The group times are exactly the initial-tree times.** -/
theorem memL (y : ℝ) : y ∈ Lg k d T pos ↔ ∃ f ∈ Tr, τ f = y := by
  rw [mem_Lgrp (hA' hT hd hpos)]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hpr := (hpos r hr).1
    refine ⟨idf (pos r), ?_, hτ _ hpr⟩
    rw [hTr]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hpr)
  · rintro ⟨f, hf, rfl⟩
    rw [hTr, Finset.mem_image] at hf
    obtain ⟨x, hx, rfl⟩ := hf
    have hxk := Finset.mem_range.1 hx
    have hrk := rank_lt (d := d) hxk
    obtain ⟨hpr, hrr⟩ := hpos _ hrk
    have : pos (rank d k x) = x := rank_inj hpr hxk hrr
    exact ⟨rank d k x, hrk, by rw [this, hτ x hxk]⟩

/-- The number of trees with time `≤ L[g]` is `cntG (g+1)`. -/
theorem cnt_L {g : ℕ} (hg : g < (Lg k d T pos).length) :
    LevelTables5.cnt k d T pos (Lg k d T pos)[g] = cntG (fun r => d (pos r)) k (g + 1) := by
  unfold LevelTables5.cnt cntG time
  congr 1
  apply List.filter_congr
  intro r hr
  have h := timeL (hA' hT hd hpos) hT (hposd' hT hd hpos) hg (List.mem_range.1 hr)
  simp only [decide_eq_decide]
  exact h

variable {D E0 : ℕ} {t₀ : ℝ} {z₀ : ℤ} {g₀ : ℕ}
variable (hD : 1 ≤ D) (ht₀ : 0 < t₀) (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀)
    (hg₀ : PInv (Lg k d T pos) g₀ t₀)
include hTr hτ hD ht₀ hz₀ hz₀'

/-- `mergeT = batchT` for the group times. -/
theorem mergeT_eq :
    LevelTables.mergeT 1 D (Lg k d T pos) t₀ z₀ =
      batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ :=
  LevelTables.mergeT_eq_batchT one_pos hD ht₀ hz₀ hz₀' (pairwise' hT hd hpos)
    (memL hT hd hpos hTr hτ)

include hg₀

/-- **Grid records.** A grid record's batch time is not a tree time. -/
theorem bridge_grid (j : ℕ) (hk : LevelMerge2.recK D (Lg k d T pos)
      (pSt 1 D (Lg k d T pos) z₀ g₀ j) = 0) :
    ∀ r, r < k → time d T pos r ≠ batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (j + 1) := by
  intro r hr
  set L := Lg k d T pos
  set s := pSt 1 D L z₀ g₀ j
  obtain ⟨-, hP, hv⟩ := pointer_merge (gIdx_strictMono one_pos hD) (pairwise' hT hd hpos)
    hz₀ hz₀' hg₀ j
  have hme := mergeT_eq hT hd hpos hTr hτ hD ht₀ hz₀ hz₀'
  have hlt := batchT_lt (Tr := Tr) (τ := τ) (gridOK hD) (deltaOK hD) ht₀ j
  have hnt : ¬ LevelMerge2.isTree D L s := by
    intro h; simp [LevelMerge2.recK, h] at hk
  have hval : pVal 1 D L s = gIdx 1 D s.1 := by
    unfold pVal
    split_ifs with h1 h2
    · rfl
    · exact absurd ⟨h1, h2⟩ hnt
    · rfl
  have hne : ∀ h : s.2 < L.length, gIdx 1 D s.1 < L[s.2] := by
    intro h; by_contra h'; exact hnt ⟨h, h'⟩
  have hx : (LevelTables.mSt 1 D L t₀ z₀ j).2 = batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ j :=
    congrFun hme j
  have hv' : batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (j + 1) = gIdx 1 D s.1 := by
    rw [← congrFun hme (j + 1), hv, hval]
  have hnot : gIdx 1 D s.1 ∉ L :=
    notMem_of_grid (pairwise' hT hd hpos) hP (by rw [hx, ← hv']; exact hlt) hne
  rw [hv']
  intro heq
  apply hnot
  rw [mem_Lgrp (hA' hT hd hpos)]
  exact ⟨r, hr, heq⟩

/-- **Tree records.** A tree record's group-end value is the number of trees with time
`≤ batchT (j+1)`. -/
theorem bridge_tree (j : ℕ) (hk : LevelMerge2.recK D (Lg k d T pos)
      (pSt 1 D (Lg k d T pos) z₀ g₀ j) ≠ 0) :
    cntG (fun r => d (pos r)) k
        (LevelMerge2.recP D E0 (Lg k d T pos) (pSt 1 D (Lg k d T pos) z₀ g₀ j) + 1) =
      LevelTables5.cnt k d T pos (batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (j + 1)) := by
  set L := Lg k d T pos
  set s := pSt 1 D L z₀ g₀ j
  obtain ⟨-, -, hv⟩ := pointer_merge (gIdx_strictMono one_pos hD) (pairwise' hT hd hpos)
    hz₀ hz₀' hg₀ j
  have hme := mergeT_eq hT hd hpos hTr hτ hD ht₀ hz₀ hz₀'
  have ht : LevelMerge2.isTree D L s := by
    by_contra h; simp [LevelMerge2.recK, h] at hk
  obtain ⟨hgl, hng⟩ := ht
  have hval : pVal 1 D L s = L[s.2] := by
    simp [pVal, hgl, hng]
  have hp : LevelMerge2.recP D E0 L s = s.2 := by
    simp [LevelMerge2.recP, show LevelMerge2.isTree D L s from ⟨hgl, hng⟩]
  rw [hp, ← congrFun hme (j + 1), hv, hval, cnt_L hT hd hpos hgl]

/-- **The batch-0 count.** The number of trees with time `≤ t₀` is `cntG g₀`. -/
theorem bridge_P0 :
    cntG (fun r => d (pos r)) k g₀ =
      LevelTables5.cumB k d T pos (fun _ : Fin m => gridSet 1 D) Tr τ t₀ 0 := by
  unfold LevelTables5.cumB LevelTables5.cnt cntG
  show _ = ((List.range k).filter (fun r => decide (time d T pos r ≤ t₀))).length
  congr 1
  apply List.filter_congr
  intro r hr
  have hrk := List.mem_range.1 hr
  obtain ⟨g, hg, hLg, hgc⟩ := time_eq_L (T := T) (hA' hT hd hpos) hrk
  obtain ⟨_, hlo, hhi⟩ := hg₀
  have e : time d T pos r = (Lg k d T pos)[g] := by rw [hLg]; rfl
  rw [decide_eq_decide, e, hgc]
  constructor
  · intro h; exact hlo g hg (by omega)
  · intro h; by_contra h'; have := hhi g hg (by omega); linarith

/-- **The level's input condition from the merge records, no record hypotheses.** The `TO` pass
run on the merge's records (`kind j = recK (pSt j)`, `pay j = recP (pSt j)`), the group-end table
`ge g = cntG (g+1)` and `P0 = cntG g₀` produces a memory satisfying
`TabInE eId G (lumpSL idL (gridSet 1 D) Tr τ cap t₀)`. -/
theorem tabInE_merge (hmono : ∀ x y, x < k → y < k → x < y → idf x < idf y) {n : ℕ}
    (G : ExactMinCut.Graph.Multigraph (Fin n) (Fin m)) (cap : Fin m → ℝ)
    {L Ev H TO TL OR NR : ℕ} {kind pay : ℕ → ℕ} {M : ℕ → ℕ}
    (hkind : ∀ j, j < NR → kind j = LevelMerge2.recK D (Lg k d T pos)
      (pSt 1 D (Lg k d T pos) z₀ g₀ j))
    (hpay : ∀ j, j < NR → pay j = LevelMerge2.recP D E0 (Lg k d T pos)
      (pSt 1 D (Lg k d T pos) z₀ g₀ j))
    (hTL : ∀ r, r < k → M (TL + r) = (idf (pos r) : ℕ)) (hTO0 : M TO = 0)
    (hTOs : ∀ b, b ≤ NR → M (TO + (b + 1)) =
      cf (cntG (fun r => d (pos r)) k g₀) kind pay
        (fun g => cntG (fun r => d (pos r)) k (g + 1)) b)
    (hL : ∀ i, i < L → i / m ≤ NR) (hTOl : TO + NR + 2 ≤ H) (hTLl : TL + k ≤ H)
    (edges : EdgesIn G M) (edgeLay : 2 * m ≤ H) (cntLay : H + L ≤ Ev)
    (ord : ∀ j < m, M (OR + j) = j) (ordLay : OR + m ≤ H) :
    LevelStopE3.TabInE LevelStopE.eId G
      (lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀) L Ev H TO TL OR M := by
  refine tabInE_tables hT hd hmono hpos hTr hτ (gridOK hD) (deltaOK hD) ht₀ G cap hTL hTO0 hTOs
    (bridge_P0 hT hd hpos hTr hτ hD ht₀ hz₀ hz₀' hg₀) ?_ hL hTOl hTLl edges edgeLay cntLay
    ord ordLay
  refine hrec_of hT hd hmono hpos hTr hτ (gridOK hD) (deltaOK hD) ht₀ (fun j hj hk => ?_)
    (fun j hj hk => ?_)
  · rw [hkind j hj] at hk
    exact bridge_grid hT hd hpos hTr hτ hD ht₀ hz₀ hz₀' hg₀ j hk
  · rw [hkind j hj] at hk
    rw [hpay j hj]
    exact bridge_tree hT hd hpos hTr hτ hD ht₀ hz₀ hz₀' hg₀ j hk

end Bridge

/-! ## The group-end table is the tie pass's start table plus one store

`cntG ds k h` is the start of group `h` (`posf ds k h`) for `h < G`, and `k` for `h = G`. The tie
pass leaves `mem (SA + g + 1) = posf g` (`LevelSchedule.tie_tables`); one store `SA + G + 1 := k`
makes `mem (SA + h + 1) = cntG h` for every `h ≤ G`. So the `TO` pass reads its group-end table at
`GE = SA + 2` and its batch-0 count at `PA = SA + g₀ + 1`. -/

section GE

variable {ds : ℕ → ℝ} {k : ℕ}

lemma len_filter_lt (s : ℕ) : ∀ k, s ≤ k →
    ((List.range k).filter (fun r => decide (r < s))).length = s
  | 0, h => by simp; omega
  | k + 1, h => by
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · have e : (List.range k).filter (fun r => decide (r < k + 1)) = List.range k :=
        List.filter_eq_self.2 (fun r hr => by
          have := List.mem_range.1 hr
          simp only [decide_eq_true_eq]; omega)
      rw [e]; simp
    · rw [len_filter_lt s k (by omega)]; simp; omega

/-- **Group counts are group starts.** -/
theorem cntG_eq (h : ℕ) (hh : h ≤ gc ds k) :
    cntG ds k h = if h < gc ds k then LevelSchedule.posf ds k h else k := by
  have hlenS : (starts ds k).length = gc ds k := LevelSchedule.length_starts
  split_ifs with hlt
  · have hgS : h < (starts ds k).length := by omega
    have hp : LevelSchedule.posf ds k h = (starts ds k)[h] := by
      simp [LevelSchedule.posf, hgS]
    have hs : (starts ds k)[h] < k := LevelSchedule.starts_get_lt hgS
    obtain ⟨hgc, hb⟩ := LevelSchedule.gc_starts_get hgS
    rw [hp]
    generalize (starts ds k)[h] = s at hs hgc hb
    have hgs : gc ds s = h := by have := gc_succ_of_bnd hb; omega
    unfold cntG
    rw [← len_filter_lt s k hs.le]
    congr 1
    apply List.filter_congr
    intro r _
    simp only [decide_eq_decide]
    constructor
    · intro hr; by_contra hr'
      have := gc_mono (ds := ds) (show s + 1 ≤ r + 1 by omega); omega
    · intro hr
      have := gc_mono (ds := ds) (show r + 1 ≤ s by omega); omega
  · have hG : h = gc ds k := by omega
    unfold cntG
    rw [List.filter_eq_self.2, List.length_range]
    intro r hr
    have := gc_mono (ds := ds) (show r + 1 ≤ k from List.mem_range.1 hr)
    simpa using (show gc ds (r + 1) ≤ h by omega)

/-- **The group-end table.** If `mem (SA + g + 1) = posf g` for every group `g < G` and
`mem (SA + G + 1) = k`, then `mem (SA + h + 1) = cntG h` for every `h ≤ G`. -/
theorem ge_table {M : ℕ → ℕ} {SA : ℕ}
    (hSA : ∀ g, g < gc ds k → M (SA + g + 1) = LevelSchedule.posf ds k g)
    (hk : M (SA + gc ds k + 1) = k) :
    ∀ h, h ≤ gc ds k → M (SA + h + 1) = cntG ds k h := by
  intro h hh
  rw [cntG_eq h hh]
  split_ifs with hlt
  · exact hSA h hlt
  · rw [show h = gc ds k by omega, hk]

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **The group-end store.** `mem (SA + G + 1) := k`, cost `3`; every other address unchanged. -/
theorem geStore_run {M0 : ℕ → ℕ} {SA G : ℕ} (hS : SA + G + 1 < 2 ^ w) (hk : k < 2 ^ w) :
    Triple w p ω (fun st => st.mem = M0) (.store (.const (SA + G + 1)) (.const k))
      (fun o st => o = .normal ∧ st.mem (SA + G + 1) = k ∧
        ∀ a, a ≠ SA + G + 1 → st.mem a = M0 a) 3 := by
  refine Boruvka.lift fun st hM => ?_
  refine triple_conseq (CCLin.T_store (p := p) (ω := ω) (st := st)
      (a := .const (SA + G + 1)) (e := .const k) (x := SA + G + 1) (v := k)
      (by simp [Expr.eval, hS]) (by simp [Expr.eval, hk]))
    (fun x hx => hx) (fun o x hx => ?_) (by simp [Expr.size])
  obtain ⟨ho, rfl⟩ := hx
  refine ⟨ho, by simp, fun a ha => ?_⟩
  simp [Function.update_of_ne ha, hM]

end GE

/-! ## The `TO` pass's table inputs from the tie pass's start table -/

/-- **The `TO` pass's inputs.** With the tie pass's start table and the group-end store, the
`TO` pass's group-end reads (at `GE = SA + 2`) are `cntG (pay j + 1)` for every tree record, and its
batch-0 read (at `PA = SA + g₀ + 1`) is `cntG g₀`. These are exactly the `hg` and `M0 PA` inputs of
`LevelTables5.tables_run` that `tabInE_merge` takes. -/
theorem to_inputs {k D E0 : ℕ} {d : ℕ → ℝ} {T : ℝ} {pos : ℕ → ℕ} {z₀ : ℤ} {g₀ : ℕ} {t₀ : ℝ}
    {M : ℕ → ℕ} {SA NR : ℕ} {kind pay : ℕ → ℕ}
    (hSA : ∀ g, g < gc (fun r => d (pos r)) k →
      M (SA + g + 1) = LevelSchedule.posf (fun r => d (pos r)) k g)
    (hk : M (SA + gc (fun r => d (pos r)) k + 1) = k)
    (hkind : ∀ j, j < NR → kind j = LevelMerge2.recK D (Lg k d T pos)
      (pSt 1 D (Lg k d T pos) z₀ g₀ j))
    (hpay : ∀ j, j < NR → pay j = LevelMerge2.recP D E0 (Lg k d T pos)
      (pSt 1 D (Lg k d T pos) z₀ g₀ j))
    (hg₀ : PInv (Lg k d T pos) g₀ t₀) :
    (∀ j, j < NR → kind j ≠ 0 →
      pay j + 1 ≤ gc (fun r => d (pos r)) k ∧
        M (SA + 2 + pay j) = cntG (fun r => d (pos r)) k (pay j + 1)) ∧
      M (SA + g₀ + 1) = cntG (fun r => d (pos r)) k g₀ := by
  have hlen : (Lg k d T pos).length = gc (fun r => d (pos r)) k := LevelSchedule.length_Lgrp
  have tab := ge_table hSA hk
  refine ⟨fun j hj hk0 => ?_, tab g₀ (by rw [← hlen]; exact hg₀.1)⟩
  rw [hkind j hj] at hk0
  have ht : LevelMerge2.isTree D (Lg k d T pos) (pSt 1 D (Lg k d T pos) z₀ g₀ j) := by
    by_contra h; simp [LevelMerge2.recK, h] at hk0
  have hp : pay j = (pSt 1 D (Lg k d T pos) z₀ g₀ j).2 := by
    rw [hpay j hj]; simp [LevelMerge2.recP, ht]
  have hlt : pay j + 1 ≤ gc (fun r => d (pos r)) k := by rw [hp, ← hlen]; exact ht.1
  refine ⟨hlt, ?_⟩
  rw [show SA + 2 + pay j = SA + (pay j + 1) + 1 by omega]
  exact tab _ hlt

end

end ExactMinCut.Section10.LevelTables6

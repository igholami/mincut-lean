import Mathlib
import ExactMinCut.Section10.LevelTables6
import ExactMinCut.Section10.LevelInputs

/-!
# Level tables, part 7: the slot means of the level schedule

The level's sampler (`CountSamplerProgram.SlotIn`, read through the hypothesis
`hm : ∀ k, (S.mean (slotBatch k) (slotEdgeE eId k) : ℝ) = y k / d k` of `LevelStopE3`) needs, for
every slot `k = b·m + a`, the mean of batch `b` and edge `a` as a ratio `y k / d k` of reals the
machine can produce. This file computes those means for the lumped schedule
`lumpSL idL (fun _ => gridSet 1 D) Tr τ cap t₀` in terms of the pointer merge
(`LevelMerge.pSt`) and puts them in the word-ratio form that `LevelInputs.meanW` writes.

## Mathematics

* `cell_len`: on the shared grid, a cell ending at `gIdx z` has length
  `2^{E0 + ⌊z/D⌋} / (2^{E0}·2D)` (in a block and across a block boundary alike).
* `mSt_inv`: the merge state satisfies `gIdx (z-1) ≤ x < gIdx z` at every step.
* `batch_eq`: batch `j+1` is the value `pVal (pSt j)` of the pointer merge.
* `isG s` (the step advances the grid pointer): then batch `j+1` is the grid point `gIdx z`
  (`batch_grid`); otherwise it is a tree time strictly between two consecutive grid points, so not a
  grid point (`batch_tree_notMem`).
* `mean_grid`, `mean_tree`, `mean_zero`: the batch means — `cap a ·` cell length for a grid batch,
  `0` for a tree-only batch, `cap a · gIdx (z₀-1)` for batch `0`.
* `mean_slots`: for every slot `k`,
  `(S.mean (slotBatch k) (slotEdgeE eId k) : ℝ) = (2^{sx k} · cv k) / (2^{E0}·2D·1)` with explicit
  word exponent `sx k` and real cell value `cv k` (`cap a`, `0`, or `(D+1+j₀)·cap a` for batch
  `0`). This is exactly the form `meanW` writes (`2^{s i}·cap i` at `Y + 2i`, a constant `d` at
  `Y + 2i + 1`).
* `slotIn_means`: if `meanW` has run with tables `s i = sx i` and cells `cv i` (`LevelInputs.mean_run`),
  the resulting real memory satisfies `SlotIn`'s `ys`/`ds` fields for `y = 2^{sx}·cv` and the
  constant `d`, and `hm` holds for these `y`, `d`.

## Not done

* The word pass that writes `meanW`'s tables (exponents `sx i` and cell offsets) from the merge's
  per-batch pointer data, and the precomputation of the batch-`0` cells `(D+1+j₀)·cap a` and a zero
  cell, are not verified here; `slotIn_means` takes the tables as given. The merge records
  (`LevelMerge2.recK`/`recP`) do not carry the grid index `(pSt j).1` of a tree record, which `sx`
  needs, so that pass must either extend the records or replay the pointer iteration.
* The composition of all table passes (priorities → tau → sort → tie → group-end store → merge →
  tables → means) into one program with frames is not done.
-/

namespace ExactMinCut.Section10.LevelTables7

open ExactMinCut.Model ExactMinCut.Section09 ExactMinCut.Section09.TieBreak
  ExactMinCut.Section09.CompSched ExactMinCut.Section10.LevelMerge ExactMinCut.Section10.LevelTables6
open Classical

noncomputable section

/-! ## Cell lengths on the shared grid -/

section Cell

variable {D E0 : ℕ}

lemma gIdx_pos (hD : 1 ≤ D) (z : ℤ) : 0 < gIdx 1 D z := by
  unfold gIdx gridPt
  have : (1 : ℝ) ≤ D := by exact_mod_cast hD
  positivity

/-- **Cell length.** The grid cell ending at `gIdx z` has length `2^{E0 + ⌊z/D⌋}/(2^{E0}·2D)`. -/
theorem cell_len (hD : 1 ≤ D) (z : ℤ) (hz : 0 ≤ (E0 : ℤ) + (z - 1) / D) :
    gIdx 1 D z - gIdx 1 D (z - 1) =
      (2 : ℝ) ^ ((E0 : ℤ) + z / (D : ℤ)).toNat / (2 ^ E0 * (2 * D)) := by
  obtain ⟨h1, h2, h3⟩ := divmod hD (z - 1)
  set q := (z - 1) / (D : ℤ) with hq
  set r := (z - 1) % (D : ℤ) with hr
  have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg h2
  have hz1 : z - 1 + 1 = z := by ring
  have hlt := emod_toNat_lt hD (z - 1)
  rcases (show r.toNat + 1 < D ∨ r.toNat + 1 = D by omega) with h | h
  · have e : z / (D : ℤ) = q ∧ z % (D : ℤ) = r + 1 :=
      (Int.ediv_emod_unique (show (0 : ℤ) < D by omega)).2 ⟨by linarith, by omega, by omega⟩
    have hz' : 0 ≤ (E0 : ℤ) + z / D := by rw [e.1]; exact hz
    have g := gW_succ_in (E0 := E0) hD (z - 1) h
    rw [hz1] at g
    rw [gIdx_word (E0 := E0) hD z hz', gIdx_word (E0 := E0) hD (z - 1) hz, ← sub_div, g, e.1]
    push_cast; ring
  · have e : z / (D : ℤ) = q + 1 ∧ z % (D : ℤ) = 0 :=
      (Int.ediv_emod_unique (show (0 : ℤ) < D by omega)).2 ⟨by linarith, by omega, by omega⟩
    have hz' : 0 ≤ (E0 : ℤ) + z / D := by rw [e.1]; omega
    have g := gW_succ_out (E0 := E0) hD (z - 1) hz h
    rw [hz1] at g
    have ht : ((E0 : ℤ) + z / (D : ℤ)).toNat = ((E0 : ℤ) + q).toNat + 1 := by
      rw [e.1]; omega
    rw [gIdx_word (E0 := E0) hD z hz', gIdx_word (E0 := E0) hD (z - 1) hz, ← sub_div, g, ht]
    push_cast; ring

end Cell

/-! ## The merge state and the batch times -/

section Merge

variable {m : ℕ} [Nonempty (Fin m)] {D : ℕ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ}
  {t₀ : ℝ} {L : List ℝ} {z₀ : ℤ} {g₀ : ℕ}

/-- The merge state invariant. -/
theorem mSt_inv (hD : 1 ≤ D) (hL : L.Pairwise (· < ·)) (hz₀ : t₀ < gIdx 1 D z₀)
    (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (j : ℕ) :
    gIdx 1 D ((LevelTables.mSt 1 D L t₀ z₀ j).1 - 1) ≤ (LevelTables.mSt 1 D L t₀ z₀ j).2 ∧
      (LevelTables.mSt 1 D L t₀ z₀ j).2 < gIdx 1 D (LevelTables.mSt 1 D L t₀ z₀ j).1 := by
  induction j with
  | zero => exact ⟨hz₀', hz₀⟩
  | succ j ih =>
    obtain ⟨-, -, -, -, h5, h6⟩ :=
      LevelTables.mStep_spec (gIdx_strictMono one_pos hD) hL ih.1 ih.2
    exact ⟨h5, h6⟩

/-- The step advances the grid pointer. -/
def isG (D : ℕ) (L : List ℝ) (s : ℤ × ℕ) : Prop := ¬ ∃ h : s.2 < L.length, L[s.2] < gIdx 1 D s.1

variable (hD : 1 ≤ D) (ht₀ : 0 < t₀) (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀)
  (hL : L.Pairwise (· < ·)) (hLm : ∀ y, y ∈ L ↔ ∃ f ∈ Tr, τ f = y) (hg₀ : PInv L g₀ t₀)
include hD ht₀ hz₀ hz₀' hL hLm hg₀

/-- **Batch `j+1` is the pointer merge's value.** -/
theorem batch_eq (j : ℕ) :
    batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (j + 1) = pVal 1 D L (pSt 1 D L z₀ g₀ j) := by
  rw [← LevelTables.mergeT_eq_batchT one_pos hD ht₀ hz₀ hz₀' hL hLm]
  exact (pointer_merge (gIdx_strictMono one_pos hD) hL hz₀ hz₀' hg₀ j).2.2

/-- Batch `j` is the merge state's second component, and its grid index is `pSt j`'s. -/
theorem batch_state (j : ℕ) :
    batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ j = (LevelTables.mSt 1 D L t₀ z₀ j).2 ∧
      (LevelTables.mSt 1 D L t₀ z₀ j).1 = (pSt 1 D L z₀ g₀ j).1 := by
  refine ⟨?_, (pointer_merge (gIdx_strictMono one_pos hD) hL hz₀ hz₀' hg₀ j).1⟩
  rw [← LevelTables.mergeT_eq_batchT one_pos hD ht₀ hz₀ hz₀' hL hLm]
  rfl

/-- **A grid step's batch is its grid point.** -/
theorem batch_grid (j : ℕ) (hg : isG D L (pSt 1 D L z₀ g₀ j)) :
    batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (j + 1) = gIdx 1 D (pSt 1 D L z₀ g₀ j).1 := by
  rw [batch_eq hD ht₀ hz₀ hz₀' hL hLm hg₀]
  set s := pSt 1 D L z₀ g₀ j
  unfold pVal
  split_ifs with h1 h2
  · rfl
  · have hn : ¬ L[s.2] < gIdx 1 D s.1 := fun h => hg ⟨h1, h⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 hn)
  · rfl

/-- **A tree-only step's batch is a tree time between two grid points, so not a grid point.** -/
theorem batch_tree_notMem (j : ℕ) (hg : ¬ isG D L (pSt 1 D L z₀ g₀ j)) :
    batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (j + 1) ∉ gridSet 1 D := by
  set s := pSt 1 D L z₀ g₀ j
  have hg' : ∃ h : s.2 < L.length, L[s.2] < gIdx 1 D s.1 := not_not.1 hg
  obtain ⟨h1, hlt⟩ := hg'
  have hval : pVal 1 D L s = L[s.2] := by
    unfold pVal; simp [h1, not_lt.2 hlt.le]
  rw [batch_eq hD ht₀ hz₀ hz₀' hL hLm hg₀, hval]
  obtain ⟨hb, hz⟩ := batch_state hD ht₀ hz₀ hz₀' hL hLm hg₀ j
  obtain ⟨hlo, -⟩ := mSt_inv hD hL hz₀ hz₀' j
  have hbl : batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ j <
      batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (j + 1) :=
    batchT_lt (Tr := Tr) (τ := τ) (gridOK hD) (deltaOK hD) ht₀ j
  rw [batch_eq hD ht₀ hz₀ hz₀' hL hLm hg₀, hval] at hbl
  rw [hb] at hbl
  rw [hz] at hlo
  intro hmem
  rw [← gIdx_range hD] at hmem
  obtain ⟨z', hz'⟩ := hmem
  have hmono := gIdx_strictMono one_pos hD
  have c1 : z' < s.1 := hmono.lt_iff_lt.1 (by rw [hz']; exact hlt)
  have c2 : s.1 - 1 < z' := hmono.lt_iff_lt.1 (by rw [hz']; linarith)
  omega

end Merge

/-! ## The batch means -/

section Means

variable {m : ℕ} [Nonempty (Fin m)] {D : ℕ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ}
  {cap : Fin m → ℝ} {t₀ : ℝ} {L : List ℝ} {z₀ : ℤ} {g₀ : ℕ}

/-- The last grid point strictly below `gIdx z` is `gIdx (z-1)`. -/
lemma prev_grid (hD : 1 ≤ D) {z : ℤ} {p : ℝ} (hp : p ∈ gridSet 1 D) (hlt : p < gIdx 1 D z)
    (hmax : ∀ q ∈ gridSet 1 D, q < gIdx 1 D z → q ≤ p) : p = gIdx 1 D (z - 1) := by
  have hmono := gIdx_strictMono one_pos hD
  rw [← gIdx_range hD] at hp
  obtain ⟨z', rfl⟩ := hp
  have c1 : z' < z := hmono.lt_iff_lt.1 hlt
  have c2 : gIdx 1 D (z - 1) ≤ gIdx 1 D z' :=
    hmax _ (by rw [← gIdx_range hD]; exact ⟨_, rfl⟩) (hmono (by omega))
  have c3 : z - 1 ≤ z' := hmono.le_iff_le.1 c2
  rw [show z' = z - 1 by omega]

variable (hD : 1 ≤ D) (ht₀ : 0 < t₀) (hcap : ∀ a, 0 ≤ cap a) (hz₀ : t₀ < gIdx 1 D z₀)
  (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hL : L.Pairwise (· < ·))
  (hLm : ∀ y, y ∈ L ↔ ∃ f ∈ Tr, τ f = y) (hg₀ : PInv L g₀ t₀)
include hD ht₀ hcap hz₀ hz₀' hL hLm hg₀

/-- **Mean of a grid batch**: `cap a ·` cell length. -/
theorem mean_grid (a : Fin m) (j : ℕ) (hg : isG D L (pSt 1 D L z₀ g₀ j)) :
    ((lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀).mean (j + 1) a : ℝ) =
      cap a * (gIdx 1 D (pSt 1 D L z₀ g₀ j).1 - gIdx 1 D ((pSt 1 D L z₀ g₀ j).1 - 1)) := by
  have hb := batch_grid hD ht₀ hz₀ hz₀' hL hLm hg₀ j hg
  have hmem : batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (j + 1) ∈ gridSet 1 D := by
    rw [hb, ← gIdx_range hD]; exact ⟨_, rfl⟩
  obtain ⟨hmean, hlp, hlpl, hmax⟩ :=
    (gridSchedule_mean_cell (Tr := Tr) (τ := τ) (gridOK hD) (deltaOK hD) ht₀ hcap a j).2 hmem
  change ((gridSchedule (fun _ : Fin m => gridSet 1 D) Tr τ t₀ cap).mean (j + 1) a : ℝ) = _
  rw [hmean, hb]
  rw [hb] at hlpl hmax
  rw [prev_grid hD hlp hlpl hmax]

/-- **Mean of a tree-only batch**: `0`. -/
theorem mean_tree (a : Fin m) (j : ℕ) (hg : ¬ isG D L (pSt 1 D L z₀ g₀ j)) :
    ((lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀).mean (j + 1) a : ℝ) = 0 := by
  have hn := batch_tree_notMem hD ht₀ hz₀ hz₀' hL hLm hg₀ j hg
  change ((gridSchedule (fun _ : Fin m => gridSet 1 D) Tr τ t₀ cap).mean (j + 1) a : ℝ) = 0
  rw [(gridSchedule_mean_cell (Tr := Tr) (τ := τ) (gridOK hD) (deltaOK hD) ht₀ hcap a j).1 hn]
  rfl

omit hL hLm hg₀ in
/-- **Mean of batch `0`**: `cap a · gIdx (z₀-1)`. -/
theorem mean_zero (a : Fin m) :
    ((lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀).mean 0 a : ℝ) =
      cap a * gIdx 1 D (z₀ - 1) := by
  have hsp := lastPt_spec (gridOK (m := m) hD) (deltaOK hD) ht₀ a ht₀
  have hlp : lastPt (fun _ : Fin m => gridSet 1 D) a t₀ = gIdx 1 D (z₀ - 1) := by
    obtain ⟨hmem, hle, hmax⟩ := hsp
    apply prev_grid hD hmem (lt_of_le_of_lt hle hz₀)
    intro q hq hqz
    have hmono := gIdx_strictMono one_pos hD
    have hq' := hq
    rw [← gIdx_range hD] at hq'
    obtain ⟨z', rfl⟩ := hq'
    have : z' < z₀ := hmono.lt_iff_lt.1 hqz
    exact hmax _ hq ((hmono.monotone (show z' ≤ z₀ - 1 by omega)).trans hz₀')
  change ((gridSchedule (fun _ : Fin m => gridSet 1 D) Tr τ t₀ cap).mean 0 a : ℝ) = _
  have hlp0 : Section09.lp (fun _ : Fin m => gridSet 1 D) Tr τ t₀ a 0 = gIdx 1 D (z₀ - 1) := hlp
  simp only [gridSchedule, gridMean]
  rw [hlp0]
  exact Real.coe_toNNReal _ (mul_nonneg (hcap a) (gIdx_pos hD _).le)

end Means

/-! ## The means in `meanW`'s word-ratio form -/

section Slots

variable {m : ℕ} [Nonempty (Fin m)] {D E0 : ℕ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ}
  {cap : Fin m → ℝ} {t₀ : ℝ} {L : List ℝ} {z₀ : ℤ} {g₀ : ℕ}

/-- The grid index never decreases along the pointer merge. -/
lemma pSt_ge (j : ℕ) : z₀ ≤ (pSt 1 D L z₀ g₀ j).1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    show z₀ ≤ (pStep 1 D L (pSt 1 D L z₀ g₀ j)).1
    unfold pStep
    split_ifs <;> simp <;> omega

variable (m D E0 L z₀ g₀) in
/-- The word exponent of slot `k`. -/
def sx (k : ℕ) : ℕ :=
  if k / m = 0 then ((E0 : ℤ) + (z₀ - 1) / (D : ℤ)).toNat
  else ((E0 : ℤ) + (pSt 1 D L z₀ g₀ (k / m - 1)).1 / (D : ℤ)).toNat

variable (m D L z₀ g₀ cap) in
/-- The real cell value of slot `k` (multiplied by `2^{sx k}` by `meanW`). -/
def cv (k : ℕ) : ℝ :=
  if k / m = 0 then ((D + 1 + ((z₀ - 1) % (D : ℤ)).toNat : ℕ) : ℝ) * cap (slotEdgeE (LevelStopE.eId (m := m)) k)
  else if isG D L (pSt 1 D L z₀ g₀ (k / m - 1)) then cap (slotEdgeE (LevelStopE.eId (m := m)) k) else 0

variable (D E0) in
/-- The constant denominator `2^{E0}·2D·1`. -/
def dv : ℝ := ((2 ^ E0 * (2 * D) : ℕ) : ℝ) * 1

variable (hD : 1 ≤ D) (ht₀ : 0 < t₀) (hcap : ∀ a, 0 ≤ cap a) (hz₀ : t₀ < gIdx 1 D z₀)
  (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hL : L.Pairwise (· < ·))
  (hLm : ∀ y, y ∈ L ↔ ∃ f ∈ Tr, τ f = y) (hg₀ : PInv L g₀ t₀)
  (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
include hD ht₀ hcap hz₀ hz₀' hL hLm hg₀ hE

/-- **The slot means in `meanW`'s form.** For every slot `k`,
`mean (slotBatch k) (slotEdgeE eId k) = 2^{sx k}·cv k / (2^{E0}·2D·1)`. -/
theorem mean_slots (k : ℕ) :
    ((lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) =
      2 ^ sx m D E0 L z₀ g₀ k * cv m D cap L z₀ g₀ k / dv D E0 := by
  have hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hsb : slotBatch (E := Fin m) k = k / m := by simp [slotBatch, hcard]
  rw [hsb]
  have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hdv : dv D E0 = 2 ^ E0 * (2 * D) := by unfold dv; push_cast; ring
  rcases Nat.eq_zero_or_pos (k / m) with h0 | hpos
  · rw [h0, mean_zero hD ht₀ hcap hz₀ hz₀']
    unfold sx cv
    simp only [h0, ↓reduceIte]
    rw [hdv, gIdx_word (E0 := E0) hD (z₀ - 1) hE]
    unfold gW
    push_cast; ring
  · obtain ⟨j, hj⟩ : ∃ j, k / m = j + 1 := ⟨k / m - 1, by omega⟩
    have hne : k / m ≠ 0 := by omega
    have hjm : k / m - 1 = j := by omega
    rw [hj]
    unfold sx cv
    simp only [hne, ↓reduceIte, hjm]
    have hge := pSt_ge (D := D) (L := L) (z₀ := z₀) (g₀ := g₀) j
    set s := pSt 1 D L z₀ g₀ j
    have hzz : 0 ≤ (E0 : ℤ) + (s.1 - 1) / D := by
      have h1 : z₀ - 1 ≤ s.1 - 1 := by omega
      have h2 : (z₀ - 1) / (D : ℤ) ≤ (s.1 - 1) / (D : ℤ) := Int.ediv_le_ediv (by omega) h1
      omega
    by_cases hg : isG D L s
    · simp only [hg, ↓reduceIte]
      rw [mean_grid hD ht₀ hcap hz₀ hz₀' hL hLm hg₀ _ j hg, cell_len hD s.1 hzz, hdv]
      ring
    · simp only [hg, ↓reduceIte]
      rw [mean_tree hD ht₀ hcap hz₀ hz₀' hL hLm hg₀ _ j hg]
      simp

omit hD ht₀ hcap hz₀ hz₀' hL hLm hg₀ hE in
lemma dv_pos (hD : 1 ≤ D) : 0 < dv D E0 := by
  unfold dv; have : 0 < 2 ^ E0 * (2 * D) := by positivity
  simpa using this

/-- **`SlotIn`'s mean fields from `meanW`'s output.** If after `meanW` the real memory holds
`2^{sx i}·cv i` at `Y + 2i` and `dv` at `Y + 2i + 1` for every `i < Ln` (the output of
`LevelInputs.mean_run` with exponents `sx` and cells `cv`), then the sampler's `ys`/`ds` fields hold
for `y = 2^{sx}·cv`, `d = dv`, and the level's mean hypothesis `hm` holds for these `y`, `d`. -/
theorem slotIn_means {rmem : ℕ → ℝ} {Y Ln : ℕ}
    (hout : ∀ i, i < Ln → rmem (Y + (i + i)) = 2 ^ sx m D E0 L z₀ g₀ i * cv m D cap L z₀ g₀ i ∧
      rmem (Y + (i + i) + 1) = dv D E0) :
    (∀ k, k < Ln → rmem (Y + (k + k)) = (fun i => 2 ^ sx m D E0 L z₀ g₀ i * cv m D cap L z₀ g₀ i) k) ∧
      (∀ k, k < Ln → rmem (Y + (k + k) + 1) = (fun _ : ℕ => dv D E0) k) ∧
      (∀ k, ((lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀).mean
          (slotBatch (E := Fin m) k) (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) =
        (fun i => 2 ^ sx m D E0 L z₀ g₀ i * cv m D cap L z₀ g₀ i) k / (fun _ : ℕ => dv D E0) k) ∧
      (∀ k, 0 < (fun _ : ℕ => dv D E0) k) := by
  refine ⟨fun k hk => (hout k hk).1, fun k hk => (hout k hk).2, fun k => ?_, fun _ => dv_pos hD⟩
  exact mean_slots hD ht₀ hcap hz₀ hz₀' hL hLm hg₀ hE k

omit ht₀ hz₀ hz₀' hL hLm hg₀ hE in
/-- The written numerators are nonnegative (the sampler's `hy`). -/
theorem y_nonneg (k : ℕ) : 0 ≤ 2 ^ sx m D E0 L z₀ g₀ k * cv m D cap L z₀ g₀ k := by
  unfold cv
  split_ifs
  · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hcap _))
  · exact mul_nonneg (by positivity) (hcap _)
  · simp

end Slots

end

end ExactMinCut.Section10.LevelTables7

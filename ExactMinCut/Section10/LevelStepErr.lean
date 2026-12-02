import Mathlib
import ExactMinCut.Section10.LevelStepLaw

/-!
# A numeric bound for the level's error term

`LevelStepLaw.levelStep_close` pays `errSup`: the stopping level's `P[Bad] + P[¬Fits]`, twice,
uniformly over the sampled priorities, slot values and stream position. This file bounds it
numerically.

## Results

* `batchT_lt_gIdx`: on the shared grid `gridSet 1 D`, `batchT j < gIdx (z₀ + j)` whenever
  `t₀ < gIdx z₀`, for any trees and times: every grid point is a batch time, so batch `j + 1` is
  at most the next grid point.
* `cumMean_le`: the cumulative mean of an edge over batches `0 … M` is at most
  `cap a · gIdx (z₀ + M)` (`SlotCoupling.cumMean_grid`, `lastPt ≤ batchT`).
* `sum_range_mul`, `sum_batch`, `sum_slots`: the `(M + 1) m` slots enumerate (batch, edge) pairs.
  `SLl_mean_sum`: the slot means of the level's lumped schedule sum to at most
  `C = (Σ_a cap a) · gIdx (z₀ + M)`, for all priorities.
* `lstr_length`, `times_zero_card`, `flatMap_length_le`, `SLl_trees_length`: every batch's tree
  list has length `≤ m²`.
* `levelErr_le`: for one schedule, `P[Bad] ≤ EBits(levelR)/(2^w − 2)` (`bad_le`,
  `LevelCost.EBits_levelR`, with `Σ y/d = Σ means ≤ C`). `P[¬Fits] ≤ 2 E|evs| / (OB − Ev)`
  (Markov, `Ex_len_evsOf`, with `E|evs| ≤ L·m² + C`).
* **`errSup_le`**: `errSup ≤ 2·errB`, where
  `errB = (Bk·(K·2^{-Bk})⁻¹ + 9C + 11L)/(2^w − 2) + 2(L·m² + C)/(OB − Ev)`, `L = (M + 1) m`.
-/

namespace ExactMinCut.Section10.LevelStepErr

open MeasureTheory Finset ExactMinCut.Section09 ExactMinCut.Section09.CompSched
open scoped ENNReal NNReal

noncomputable section

/-! ## Batch times and cumulative means on the shared grid -/

section Means

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {D : ℕ} {Tr : Finset E} {τ : E → ℝ} {t₀ : ℝ} {z₀ : ℤ}

/-- The batch times stay below the grid points: `batchT j < gIdx (z₀ + j)`. -/
lemma batchT_lt_gIdx (hD : 1 ≤ D) (ht₀ : 0 < t₀) (hz₀ : t₀ < gIdx 1 D z₀) :
    ∀ j : ℕ, batchT (fun _ : E => gridSet 1 D) Tr τ t₀ j < gIdx 1 D (z₀ + j)
  | 0 => by simpa [batchT] using hz₀
  | j + 1 => by
    have hmono := gIdx_strictMono one_pos hD
    have hΓ : ∀ a : E, IsGrid (1 / ((D : ℝ) + 1)) ((fun _ : E => gridSet 1 D) a) :=
      fun _ => isGrid_gridSet one_pos hD
    have hδ : 1 / ((D : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
      linarith
    have ih := batchT_lt_gIdx hD ht₀ hz₀ j
    have hq : gIdx 1 D (z₀ + j) ∈ Tset (fun _ : E => gridSet 1 D) Tr τ t₀ := by
      refine Or.inr ⟨?_, Or.inl ⟨Classical.arbitrary E, ?_⟩⟩
      · exact lt_of_lt_of_le hz₀ (hmono.monotone (by omega))
      · rw [← gIdx_range hD]; exact ⟨_, rfl⟩
    have h1 := batchT_nogap hΓ hδ ht₀ j hq ih
    have h2 : gIdx 1 D (z₀ + j) < gIdx 1 D (z₀ + ((j + 1 : ℕ) : ℤ)) := hmono (by push_cast; omega)
    exact lt_of_le_of_lt h1 h2

/-- The cumulative mean of an edge over batches `0, …, M` is at most `cap a · gIdx (z₀ + M)`. -/
lemma cumMean_le (hD : 1 ≤ D) (ht₀ : 0 < t₀) (hz₀ : t₀ < gIdx 1 D z₀) {cap : E → ℝ}
    (hcap : ∀ a, 0 ≤ cap a) (a : E) (M : ℕ) :
    ∑ b ∈ range (M + 1), (gridMean (fun _ : E => gridSet 1 D) Tr τ t₀ cap b a : ℝ) ≤
      cap a * gIdx 1 D (z₀ + M) := by
  have hΓ : ∀ a : E, IsGrid (1 / ((D : ℝ) + 1)) ((fun _ : E => gridSet 1 D) a) :=
    fun _ => isGrid_gridSet one_pos hD
  have hδ : 1 / ((D : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have h := cumMean_grid hΓ hδ ht₀ (Tr := Tr) (τ := τ) (cap := cap) hcap a M
  unfold cumMean at h
  simp only [gridSchedule] at h
  rw [h]
  refine mul_le_mul_of_nonneg_left ?_ (hcap a)
  have hpos := batchT_pos hΓ hδ ht₀ (Tr := Tr) (τ := τ) M
  have hl := (lastPt_spec hΓ hδ ht₀ a hpos).2.1
  unfold Section09.lp
  exact le_trans hl (batchT_lt_gIdx hD ht₀ hz₀ M).le

end Means

/-! ## Slots and batches -/

section Slots

variable {m : ℕ} [Nonempty (Fin m)]

lemma sum_range_mul (g : ℕ → ℝ) (m : ℕ) : ∀ n : ℕ,
    ∑ k ∈ range (n * m), g k = ∑ b ∈ range n, ∑ r ∈ range m, g (b * m + r)
  | 0 => by simp
  | n + 1 => by
    rw [show (n + 1) * m = n * m + m by ring, sum_range_add, sum_range_mul g m n, sum_range_succ]

lemma sum_batch (f : ℕ → Fin m → ℝ) (b : ℕ) :
    ∑ r ∈ range m, f (slotBatch (E := Fin m) (b * m + r)) (slotEdge (b * m + r)) =
      ∑ a, f b a := by
  have hm : 0 < m := Fin.pos_iff_nonempty.2 inferInstance
  have hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hB : ∀ r, r < m → slotBatch (E := Fin m) (b * m + r) = b := fun r hr => by
    simp only [slotBatch, hcard]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, zero_add]
  have hval : ∀ r, r < m → ((Fintype.equivFin (Fin m)) (slotEdge (b * m + r)) : ℕ) = r := by
    intro r hr
    simp only [slotEdge, Equiv.apply_symm_apply]
    rw [hcard, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  symm
  refine Finset.sum_nbij' (fun a => ((Fintype.equivFin (Fin m)) a : ℕ))
    (fun r => slotEdge (b * m + r)) (fun a _ => ?_) (fun r _ => Finset.mem_univ _)
    (fun a _ => ?_) (fun r hr => hval r (Finset.mem_range.1 hr)) (fun a _ => ?_)
  · have := ((Fintype.equivFin (Fin m)) a).2
    exact Finset.mem_range.2 (lt_of_lt_of_eq this hcard)
  · apply (Fintype.equivFin (Fin m)).injective
    apply Fin.ext
    exact hval _ (lt_of_lt_of_eq ((Fintype.equivFin (Fin m)) a).2 hcard)
  · have h1 := lt_of_lt_of_eq ((Fintype.equivFin (Fin m)) a).2 hcard
    have e : slotEdge (b * m + ((Fintype.equivFin (Fin m)) a : ℕ)) = a := by
      apply (Fintype.equivFin (Fin m)).injective
      apply Fin.ext
      exact hval _ h1
    rw [hB _ h1, e]

lemma sum_slots (f : ℕ → Fin m → ℝ) (M : ℕ) :
    ∑ k ∈ range ((M + 1) * m), f (slotBatch (E := Fin m) k) (slotEdge k) =
      ∑ b ∈ range (M + 1), ∑ a, f b a := by
  rw [sum_range_mul (fun k => f (slotBatch (E := Fin m) k) (slotEdge k)) m (M + 1)]
  exact Finset.sum_congr rfl fun b _ => sum_batch f b

end Slots


/-! ## The lumped schedule of the level: tree lists and slot means -/

section SLl

open ExactMinCut.Section09.TieBreak ExactMinCut.Section09.AllCells
open ExactMinCut.Section10.LevelStep (SLl SGl)
open ExactMinCut.Section10.LevelStopE4 (lstr)

variable {m : ℕ} [Nonempty (Fin m)]

lemma lstr_length (σ : Fin m ≃ Fin m) (s : Finset (Fin m)) : (lstr σ idL s).length ≤ m := by
  unfold lstr idL
  rw [List.length_map, Finset.length_sort, Finset.card_map]
  exact (Finset.card_le_univ s).trans (by simp)

lemma times_zero_card (Γ : Fin m → Set ℝ) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) (t : ℝ) :
    (times Γ Tr τ (fun _ => 0) t).card ≤ m := by
  classical
  unfold times
  have hE : occSet Γ (fun _ : Fin m × ℝ => 0) t = ∅ := by
    ext p; simp [occSet]
  have hB : (if h : (occSet Γ (fun _ : Fin m × ℝ => 0) t).Finite then h.toFinset else ∅) = ∅ := by
    split_ifs with h
    · ext p; simp [hE]
    · rfl
  rw [hB, Finset.union_empty]
  exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp))

lemma flatMap_length_le {α : Type} (L : List α) (g : α → List (Fin m))
    (hg : ∀ p, (g p).length ≤ m) : (L.flatMap g).length ≤ L.length * m := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := hg a
    omega

/-- Every batch's tree list of the lumped schedule has length at most `m²`. -/
lemma SLl_trees_length (D : ℕ) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) (cap : Fin m → ℝ) (t₀ : ℝ)
    (b : ℕ) : ((SLl D Tr τ cap t₀).trees b).length ≤ m * m := by
  unfold SLl lumpSL
  simp only
  split_ifs with hb
  · unfold zeroTreesL
    refine (flatMap_length_le _ _ (fun p => lstr_length _ _)).trans ?_
    rw [Finset.length_sort]
    exact Nat.mul_le_mul_right _ (times_zero_card _ _ _ _)
  · rcases b with _ | b
    · exact absurd rfl hb
    · exact (lstr_length _ _).trans (Nat.le_mul_of_pos_left _ (Fin.pos_iff_nonempty.2 inferInstance))

/-- The slot means of the lumped schedule over `(M + 1) m` slots sum to at most
`(Σ_a cap a) · gIdx (z₀ + M)`. -/
lemma SLl_mean_sum {D : ℕ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {cap : Fin m → ℝ} {t₀ : ℝ}
    {z₀ : ℤ} (hD : 1 ≤ D) (ht₀ : 0 < t₀) (hz₀ : t₀ < gIdx 1 D z₀) (hcap : ∀ a, 0 ≤ cap a)
    (M : ℕ) :
    ∑ k ∈ range ((M + 1) * m), ((SLl D Tr τ cap t₀).mean (slotBatch (E := Fin m) k)
      (slotEdge k) : ℝ) ≤ (∑ a, cap a) * gIdx 1 D (z₀ + M) := by
  set σ := sigmaOf (LevelStopE.eId (m := m))
  rw [sum_slots (fun b a => ((SLl D Tr τ cap t₀).mean b a : ℝ)) M, Finset.sum_comm]
  have h : ∀ a, ∑ b ∈ range (M + 1), ((SLl D Tr τ cap t₀).mean b a : ℝ) ≤
      cap (σ a) * gIdx 1 D (z₀ + M) := fun a =>
    cumMean_le (E := Fin m) (Tr := Tr.map σ.symm.toEmbedding) (τ := fun b => τ (σ b))
      (cap := fun b => cap (σ b)) hD ht₀ hz₀ (fun b => hcap _) a M
  refine (Finset.sum_le_sum fun a _ => h a).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  congr 1
  exact Equiv.sum_comp σ cap

end SLl


/-! ## The level's error, numerically -/

section Err

open ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CountSampler
open ExactMinCut.Section09.CountSampler.Reader ExactMinCut.Section09.CountSamplerProgram
open ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
open ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.LevelCost
open ExactMinCut.Section10.LevelStep (SLl SGl levelErr)
open ExactMinCut.Section10.LevelStepLaw (errSup τL)
open ExactMinCut.Probability (Ex Ex_bind Ex_map Ex_mono)

variable {m : ℕ} [Nonempty (Fin m)]

/-- The numeric bound of the level's error: the reader's expected bits over `2^w − 2` (index bits
plus `9·Σ means + 11` per slot), plus Markov on the expected number of events (at most
`L·m²` tree events plus `Σ means`) for the event region `OB − Ev`. Here
`C = (Σ_a cap a) · gIdx (z₀ + M)` bounds the sum of all slot means. -/
def errB (w m M K Bk Ev OB : ℕ) (C : ℝ) : ℝ≥0∞ :=
  (Bk * ((K : ℝ≥0∞) * q2 Bk)⁻¹ + (9 * ENNReal.ofReal C + 11 * ((M + 1) * m : ℕ))) /
      ((2 ^ w - 2 : ℕ) : ℝ≥0∞) +
    2 * ((OB - Ev : ℕ) : ℝ≥0∞)⁻¹ * ((((M + 1) * m * (m * m) : ℕ) : ℝ≥0∞) + ENNReal.ofReal C)

/-- **The level's error for one schedule.** -/
theorem levelErr_le {w D K M Bk Ev OB pos : ℕ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ}
    {cap : Fin m → ℝ} {t₀ : ℝ} {z₀ : ℤ} (hw : 2 < 2 ^ w) (hD : 1 ≤ D) (ht₀ : 0 < t₀)
    (hz₀ : t₀ < gIdx 1 D z₀) (hcap : ∀ a, 0 ≤ cap a) (hK : 0 < K) (hKB : K ≤ 2 ^ Bk)
    (hEv : Ev < OB) {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, ((SGl D Tr τ cap t₀).mean (slotBatch (E := Fin m) k)
      (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) :
    levelErr (w := w) K Bk y d ((M + 1) * m) Ev OB pos hK
        (relabelS (sigmaOf (LevelStopE.eId (m := m))) (SGl D Tr τ cap t₀)) ≤
      errB w m M K Bk Ev OB ((∑ a, cap a) * gIdx 1 D (z₀ + M)) := by
  set σ := sigmaOf (LevelStopE.eId (m := m))
  set S'' := relabelS σ (SGl D Tr τ cap t₀) with hS''
  have hSS : S'' = SLl D Tr τ cap t₀ := LevelStopE4.relabelS_symm σ _
  set C := (∑ a, cap a) * gIdx 1 D (z₀ + M) with hC
  set L := (M + 1) * m with hL
  have hm'' : ∀ k, (S''.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k := by
    intro k
    simp only [hS'', relabelS]
    rw [sigma_slotEdge]
    exact hm k
  have hmeans : ∑ k ∈ range L, ENNReal.ofReal (S''.mean (slotBatch (E := Fin m) k)
      (slotEdge k)) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hSS]; exact SLl_mean_sum hD ht₀ hz₀ hcap M
  unfold levelErr errB
  refine add_le_add ?_ ?_
  · -- the reader overflows
    have hlaw := hasLaw_levelR (L := L) S'' hK hKB hy hd hm''
    refine (bad_le hlaw.1 pos (N := 2 ^ w - 2) (by omega)).trans ?_
    refine ENNReal.div_le_div_right ((EBits_levelR S'' hK hKB hy hd hm'').trans ?_) _
    refine add_le_add le_rfl ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    refine add_le_add ?_ (le_of_eq (by simp [hL, mul_comm]))
    gcongr
    simp_rw [← hm'']
    exact hmeans
  · -- the events do not fit
    set c : ℝ≥0∞ := ((OB - Ev : ℕ) : ℝ≥0∞) with hc
    have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast (show OB - Ev ≠ 0 by omega)
    have hct : c ≠ ⊤ := by simp [hc]
    have hpt : ∀ hs : List ℕ, ({hs | ¬ Fits S'' Ev OB hs} : Set (List ℕ)).indicator 1 hs ≤
        2 * c⁻¹ * ((evsOf S'' hs).length : ℝ≥0∞) := by
      intro hs
      by_cases hf : Fits S'' Ev OB hs
      · rw [Set.indicator_of_notMem (by simpa using hf)]; exact zero_le
      · rw [Set.indicator_of_mem (by simpa using hf), Pi.one_apply]
        unfold Fits at hf
        have h2 : c ≤ 2 * ((evsOf S'' hs).length : ℝ≥0∞) := by
          rw [hc]; exact_mod_cast (show OB - Ev ≤ 2 * (evsOf S'' hs).length by omega)
        calc (1 : ℝ≥0∞) = c * c⁻¹ := (ENNReal.mul_inv_cancel hc0 hct).symm
          _ ≤ 2 * ((evsOf S'' hs).length : ℝ≥0∞) * c⁻¹ := by gcongr
          _ = _ := by ring
    have hEx : Ex (levelLaw S'' K hK L)
        (fun z => ({z | ¬ Fits S'' Ev OB z.2} : Set (ℕ × List ℕ)).indicator 1 z) =
        Ex (ExactMinCut.Probability.hist (slotLawS S'') L)
          (fun hs => ({hs | ¬ Fits S'' Ev OB hs} : Set (List ℕ)).indicator 1 hs) := by
      unfold levelLaw
      rw [Ex_bind]
      simp_rw [Ex_map]
      have : ∀ i : ℕ, Ex (ExactMinCut.Probability.hist (slotLawS S'') L)
          ((fun z => ({z | ¬ Fits S'' Ev OB z.2} : Set (ℕ × List ℕ)).indicator 1 z) ∘
            fun hs => (i, hs)) =
          Ex (ExactMinCut.Probability.hist (slotLawS S'') L)
            (fun hs => ({hs | ¬ Fits S'' Ev OB hs} : Set (List ℕ)).indicator 1 hs) := by
        intro i
        rfl
      simp_rw [this]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hEx]
    refine (Ex_mono _ hpt).trans ?_
    have hlin : Ex (ExactMinCut.Probability.hist (slotLawS S'') L)
        (fun hs => 2 * c⁻¹ * ((evsOf S'' hs).length : ℝ≥0∞)) =
        2 * c⁻¹ * Ex (ExactMinCut.Probability.hist (slotLawS S'') L)
          (fun hs => ((evsOf S'' hs).length : ℝ≥0∞)) := by
      unfold Ex
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun hs => by ring
    rw [hlin, Ex_len_evsOf S'' L]
    gcongr
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ hmeans
    have htr : ∀ k ∈ range L, ((trLen S'' k : ℕ) : ℝ≥0∞) ≤ ((m * m : ℕ) : ℝ≥0∞) := by
      intro k _
      unfold trLen
      split_ifs
      · rw [hSS]; exact_mod_cast SLl_trees_length D Tr τ cap t₀ _
      · simp
    refine (Finset.sum_le_sum htr).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hL]
    push_cast; ring

/-- **A numeric bound for `errSup`**, uniform over the priorities, the slot values and the
position: `errSup ≤ 2·errB` with `C = (Σ_a cap a)·gIdx (z₀ + M)`, for any grid index `z₀` above
the start time `t₀`. -/
theorem errSup_le {w D K M Bk Ev OB : ℕ} {Tr : Finset (Fin m)} {cap : Fin m → ℝ} {t₀ : ℝ}
    {z₀ : ℤ} (hw : 2 < 2 ^ w) (hD : 1 ≤ D) (ht₀ : 0 < t₀) (hz₀ : t₀ < gIdx 1 D z₀)
    (hcap : ∀ a, 0 ≤ cap a) (hK : 0 < K) (hKB : K ≤ 2 ^ Bk) (hEv : Ev < OB) :
    errSup w D K M Bk Ev OB hK cap Tr t₀ ≤
      2 * errB w m M K Bk Ev OB ((∑ a, cap a) * gIdx 1 D (z₀ + M)) := by
  unfold errSup
  refine iSup_le fun l => iSup_le fun y => iSup_le fun d => iSup_le fun h => iSup_le fun pos => ?_
  obtain ⟨hy, hd, hm⟩ := h
  rw [← two_mul]
  gcongr
  exact levelErr_le hw hD ht₀ hz₀ hcap hK hKB hEv hy hd hm

end Err

end

end ExactMinCut.Section10.LevelStepErr

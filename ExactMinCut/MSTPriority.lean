import Mathlib
import ExactMinCut.KruskalTie
import ExactMinCut.Section08.Bridge82

/-!
# The step's initial tree is a maximum spanning tree for the priorities `κ`

Paper reference: Lemma 7.1 ("`T` is a maximum spanning tree for these priorities"), §8.2,
Lemma 8.3 (inequality (9): `E N ≤ 2L(n−1)`).

`KruskalTie.mstSel_eq_maxST` shows that `mstSel` is the unique maximum spanning tree for the rank
weight `mstRank` (priority, ties by identifier). Here:

* **`mstSel_isMaxST`**: `mstSel` is a maximum spanning tree for the real priorities
  `κ = priorityWeight = 2^R c` (when a spanning tree exists). Proof: for every `ε > 0` the scan
  order `mstList` is strictly decreasing for `κ + ε · mstRank`, so (`kruskal_eq_maxST`) `mstSel` is
  a maximum spanning tree for it; letting `ε → 0` gives maximality for `κ`.
* **`lemma_7_1_mst`**: Lemma 7.1 (`E ∑_e c_e/τ_e ≤ 2(n−1)`, the threshold identities) for the
  step's own initial tree `mstSel`.
* **`paper_count_bound`**: for loop-free graphs, `E ∑_a c_a A_a ≤ 2L(n−1)` with `A_a = paperA`
  (`= L/τ_e`), i.e. the expected total of the §8.2 counts (each `Pois(c_a A_a)`,
  `Bridge82.paper_total_law`) is at most `2L(n−1)` — inequality (9) of Lemma 8.3.
-/

namespace ExactMinCut.MSTPriority

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.MSTMain ExactMinCut.KruskalTie ExactMinCut.Bridge82
open scoped ENNReal

noncomputable section

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

lemma timesU_eq (cap : E → ℝ) (K : ℕ) (ω : (E → ℕ) × (E → E)) (f : E) :
    timesU cap K ω f = 1024 * K / Section07.priorityWeight cap ω.1 f := rfl

/-- **`mstSel` is a maximum spanning tree for the priorities `κ = 2^R c`.** -/
theorem mstSel_isMaxST (H : Multigraph W E) {K : ℕ} (hK : 1 ≤ K) (hpos : ∀ e, 0 < H.cap e)
    {ids : List E} (hnd : ids.Nodup) (hall : ∀ e, e ∈ ids) (ω : (E → ℕ) × (E → E))
    (hsp : ∃ T, H.IsSpanningTree T) :
    H.IsMaxST (Section07.priorityWeight H.cap ω.1) (mstSel H K ids ω) := by
  set l := mstList H K ids ω with hldef
  set w := Section07.priorityWeight H.cap ω.1
  have hw : ∀ e, 0 < w e := fun e => by
    show 0 < 2 ^ ω.1 e * H.cap e; have := hpos e; positivity
  have hperm : l.Perm ids := List.mergeSort_perm ids _
  have hnd' : l.Nodup := hperm.nodup_iff.2 hnd
  have huniv : l.toFinset = univ := by
    ext e; simp [hperm.mem_iff, hall e]
  have hK0 : (0 : ℝ) < 1024 * K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  -- the scan order is strictly decreasing for `κ + ε · rank`
  have hdec : ∀ ε : ℝ, 0 < ε → l.Pairwise fun a b =>
      w b + ε * mstRank H K ids ω b < w a + ε * mstRank H K ids ω a := by
    intro ε hε
    refine ((mstList_sorted H K ids ω).and (pairwise_idxOf l hnd')).imp ?_
    rintro a b ⟨h1, h2⟩
    rw [timesU_eq, timesU_eq, div_le_div_iff_of_pos_left hK0 (hw a) (hw b)] at h1
    have h3 : mstRank H K ids ω b < mstRank H K ids ω a := by
      unfold mstRank
      rw [← hldef]
      have : (l.idxOf a : ℝ) < l.idxOf b := by exact_mod_cast h2
      linarith
    nlinarith
  -- for every `ε > 0`, `mstSel` is a maximum spanning tree for `κ + ε · rank`
  have hmax : ∀ ε : ℝ, 0 < ε → ∀ T', H.IsSpanningTree T' →
      ∑ e ∈ T', (w e + ε * mstRank H K ids ω e) ≤
        ∑ e ∈ mstSel H K ids ω, (w e + ε * mstRank H K ids ω e) := by
    intro ε hε
    obtain ⟨T1, hT1⟩ := hsp
    have hne : ((univ : Finset (Finset E)).filter fun T => H.IsSpanningTree T).Nonempty :=
      ⟨T1, by simp [hT1]⟩
    obtain ⟨T0, hT0, hT0max⟩ := exists_max_image _
      (fun T => ∑ e ∈ T, (w e + ε * mstRank H K ids ω e)) hne
    have hT0s : H.IsSpanningTree T0 := (mem_filter.1 hT0).2
    have hon : H.IsMaxSTOn l.toFinset (fun e => w e + ε * mstRank H K ids ω e) T0 := by
      rw [huniv]
      exact ⟨subset_univ _, hT0s, fun T' _ hT' => hT0max T' (by simp [hT'])⟩
    have heq : T0 = mstSel H K ids ω := by
      rw [mstSel_eq_kruskal]; exact kruskal_eq_maxST (hdec ε hε) hon
    intro T' hT'
    rw [← heq]
    exact hT0max T' (by simp [hT'])
  refine ⟨?_, fun T' hT' => ?_⟩
  · obtain ⟨T1, hT1⟩ := hsp
    have hne : ((univ : Finset (Finset E)).filter fun T => H.IsSpanningTree T).Nonempty :=
      ⟨T1, by simp [hT1]⟩
    obtain ⟨T0, hT0, hT0max⟩ := exists_max_image _
      (fun T => ∑ e ∈ T, (w e + 1 * mstRank H K ids ω e)) hne
    have hon : H.IsMaxSTOn l.toFinset (fun e => w e + 1 * mstRank H K ids ω e) T0 := by
      rw [huniv]
      exact ⟨subset_univ _, (mem_filter.1 hT0).2, fun T' _ hT' => hT0max T' (by simp [hT'])⟩
    have heq : T0 = mstSel H K ids ω := by
      rw [mstSel_eq_kruskal]; exact kruskal_eq_maxST (hdec 1 one_pos) hon
    rw [← heq]; exact (mem_filter.1 hT0).2
  · -- let `ε → 0`
    set d := ∑ e ∈ T', w e - ∑ e ∈ mstSel H K ids ω, w e
    set X := ∑ e ∈ mstSel H K ids ω, mstRank H K ids ω e - ∑ e ∈ T', mstRank H K ids ω e
    have hdX : ∀ ε : ℝ, 0 < ε → d ≤ ε * X := by
      intro ε hε
      have := hmax ε hε T' hT'
      simp only [sum_add_distrib, ← mul_sum] at this
      simp only [d, X]
      linarith
    by_contra hlt
    push Not at hlt
    have hd : 0 < d := by simp only [d]; linarith
    rcases le_or_gt X 0 with hX | hX
    · have := hdX 1 one_pos; nlinarith
    · have h := hdX (d / (2 * X)) (by positivity)
      have h2 : d / (2 * X) * X = d / 2 := by field_simp
      linarith

/-- **Lemma 7.1 for the step's own initial tree.** With `T(R) = mstSel` (the Kruskal pass of the
priorities `R`, identifier tie-break): `E ∑_e c_e/τ_e ≤ 2(n−1)` and the threshold identities. -/
theorem lemma_7_1_mst [Nonempty W] (H : Multigraph W E) {K : ℕ} (hK : 1 ≤ K)
    (hpos : ∀ e, 0 < H.cap e) {ids : List E} (hnd : ids.Nodup) (hall : ∀ e, e ∈ ids)
    (hsp : ∃ T, H.IsSpanningTree T) :
    (∫⁻ R, ∑ e, ENNReal.ofReal (H.cap e) / Section07.tau H H.cap (mstSel H K ids (R, id)) R e
        ∂(Section07.priorityLaw (E := E)) ≤ 2 * ((Fintype.card W : ℝ≥0∞) - 1)) ∧
      ∀ R (q : ℝ≥0∞), q ≠ 0 →
        Section07.Wq H (c := H.cap) R q = (∑ e, if Section07.tau H H.cap (mstSel H K ids (R, id))
          R e < q then ENNReal.ofReal (H.cap e) else 0) ∧
        Section07.Wq H (c := H.cap) R q * q⁻¹ ≤
          ∑ e, ENNReal.ofReal (H.cap e) / Section07.tau H H.cap (mstSel H K ids (R, id)) R e :=
  Section07.lemma_7_1_tau hpos (fun R => mstSel H K ids (R, id))
    (fun R => mstSel_isMaxST H hK hpos hnd hall (R, id) hsp)

/-- **Inequality (9) of Lemma 8.3 for the paper-cell step.** On a loop-free graph, the expected
total mean of the §8.2 counts, `E ∑_a c_a A_a` with `A_a = paperA = L/τ_e` (`L = 1024K`), is at
most `2L(n−1)`. -/
theorem paper_count_bound [Nonempty W] [Nonempty E] (H : Multigraph W E) {K : ℕ} (hK : 1 ≤ K)
    (hpos : ∀ e, 0 < H.cap e) {ids : List E} (hnd : ids.Nodup) (hall : ∀ e, e ∈ ids)
    (hsp : ∃ T, H.IsSpanningTree T) (hloop : ∀ e, (H.ends e).1 ≠ (H.ends e).2) :
    ∫⁻ R, ∑ a, ENNReal.ofReal (H.cap a * paperA H K ids (R, id) a)
        ∂(Section07.priorityLaw (E := E)) ≤
      ENNReal.ofReal (1024 * K) * (2 * ((Fintype.card W : ℝ≥0∞) - 1)) := by
  have hK0 : (0 : ℝ) < 1024 * K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hpt : ∀ R a, ENNReal.ofReal (H.cap a * paperA H K ids (R, id) a) =
      ENNReal.ofReal (1024 * K) *
        (ENNReal.ofReal (H.cap a) / Section07.tau H H.cap (mstSel H K ids (R, id)) R a) := by
    intro R a
    have hT := mstSel_isForest H K ids (R, id)
    have hj := mstSel_joined H K hall (R, id) a
    have hsome := (pathMinSel_isSome_iff (w := Section07.priorityWeight H.cap R)
      (ι := fun _ => 0) hT hj).2 (hloop a)
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨h1, h2⟩ := connT_timesU hpos K (R, id) hT hj hf
    have hw : 0 < Section07.priorityWeight H.cap R f := by
      show 0 < 2 ^ R f * H.cap f; have := hpos f; positivity
    show ENNReal.ofReal (H.cap a * connT H (mstSel H K ids (R, id)) (timesU H.cap K (R, id)) a) = _
    rw [h1, h2, ← ENNReal.ofReal_div_of_pos hw, ← ENNReal.ofReal_mul hK0.le]
    congr 1
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr; exact (lemma_7_1_mst H hK hpos hnd hall hsp).1

end

end ExactMinCut.MSTPriority

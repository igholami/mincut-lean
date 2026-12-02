import Mathlib
import ExactMinCut.Section09.CountSampler
import ExactMinCut.Section09.SlotCoupling

/-!
# The low cells: countable Poisson superposition

Paper reference: §9.1, "the potential grid points accumulating at zero cause no problem", and §8.2
(each cell of an edge carries an independent Poisson count with mean `c_a ×` the cell length).

The grid of an edge accumulates at `0`, so infinitely many cells end at or before the cut-off `t₀`.
`Section09/Caveats.lean` models all of them by one lumped Poisson count per edge whose mean is batch
`0`'s mean `c_a · lastPt a t₀` of `gridSchedule`. This file shows that the lumped count has exactly
the law of the superposition of the infinitely many low cells.

**(1) The low cells.** `cellPt Γ a t₀ i` enumerates the grid points of `a` at or below `t₀` in
decreasing order: `cellPt 0 = lastPt a t₀`, and `cellPt (i+1)` is the largest grid point strictly
below `cellPt i` (`prevPt`).
* `cellPt_strictAnti`, `cellPt_mem`, `cellPt_pos`; `cellPt_tendsto_zero`: the points decrease to `0`;
* `cellPt_cover`: every grid point of `a` in `(0, t₀]` is some `cellPt i`, so the low cells
  `(cellPt (i+1), cellPt i]` are exactly the cells between consecutive grid points below `t₀`;
* `hasSum_cellLen`: their lengths sum (countably) to `lastPt a t₀` (telescoping).

**(2) Countable superposition.** For means `μ i` with `HasSum μ m`, let `poisProd μ` be the product
of independent `Po(μ i)` laws on `ℕ → ℕ` (`Measure.infinitePi`) and `total ω = ∑' i, ω i ∈ ℝ≥0∞`.
* `psum_apply`: the partial sums have law `Po(∑_{i<n} μ i)` (finite superposition, via independence
  of the coordinates and `pp_conv`);
* `total_le_apply`: `P[total ≤ k] = P[Po(m) ≤ k]` (decreasing intersection + continuity of the
  Poisson probabilities in the mean);
* **`total_apply`**: `P[total = k] = Po(m){k}` for every `k : ℕ`;
* **`total_finite`**: `P[total = ⊤] = 0`.

**(3) The lumped law.** `lowCellMean` gives cell `i` of edge `a` the mean `c_a · (cellPt i −
cellPt (i+1))`; **`low_total_law`**: the total count over all low cells of `a` has law
`Po((gridSchedule …).mean 0 a)`, exactly the lumped count of `Caveats.lean` (`lowMeanL` at slot `a`
of batch `0`), and it is finite almost surely (`low_total_finite`).

**What this does not show.** The *order* of the low occurrences: the algorithm processes them by
time, the lumped slot model by original-edge order inside batch `0`. Occurrences of different edges
need not commute, so the two can differ when some low cell is nonempty. That event has probability
`≤ ∑_a c_a t₀` (`low_cells_nonzero_le`), which is how `coupling_grid` accounts for it. What is shown
here is that the per-edge low *counts* have exactly the lumped law.
-/

namespace ExactMinCut.Section09.LowCell

open MeasureTheory ProbabilityTheory Filter Topology Finset
open ExactMinCut.Probability
open scoped ENNReal NNReal

noncomputable section

/-! ### (2) Countable Poisson superposition -/

section Superposition

variable (μ : ℕ → ℝ≥0)

/-- Independent Poisson counts `Po(μ i)`, one per cell. -/
def poisProd : Measure (ℕ → ℕ) := Measure.infinitePi fun i => (poisPMF (μ i)).toMeasure

instance : IsProbabilityMeasure (poisProd μ) := by unfold poisProd; infer_instance

/-- The partial sums. -/
def psum (n : ℕ) (ω : ℕ → ℕ) : ℕ := ∑ i ∈ range n, ω i

/-- The total count (possibly infinite). -/
def total (ω : ℕ → ℕ) : ℝ≥0∞ := ∑' i, (ω i : ℝ≥0∞)

variable {μ}

lemma measurable_psum (n : ℕ) : Measurable (psum n) := by
  unfold psum
  exact Finset.measurable_sum (range n) fun i _ => measurable_pi_apply i

lemma coord_apply (i k : ℕ) : poisProd μ {ω | ω i = k} = poisPMF (μ i) k := by
  have h := Measure.infinitePi_map_eval (fun i => (poisPMF (μ i)).toMeasure) i
  have hm : Measurable (fun ω : ℕ → ℕ => ω i) := measurable_pi_apply i
  have hs : {ω : ℕ → ℕ | ω i = k} = (fun ω : ℕ → ℕ => ω i) ⁻¹' {k} := rfl
  rw [hs, ← Measure.map_apply hm (measurableSet_singleton k)]
  unfold poisProd
  rw [h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]

lemma indep_psum (n : ℕ) :
    IndepFun (psum n) (fun ω : ℕ → ℕ => ω n) (poisProd μ) := by
  have hi := iIndepFun_infinitePi (P := fun i => (poisPMF (μ i)).toMeasure)
    (X := fun (_ : ℕ) (x : ℕ) => x) (fun _ => measurable_id)
  have h := hi.indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i)
    (s := range n) (i := n) (by simp)
  have he : (∑ j ∈ range n, fun ω : ℕ → ℕ => ω j) = psum n := by
    funext ω; simp [psum, Finset.sum_apply]
  rw [he] at h
  exact h

lemma psum_zero_apply (k : ℕ) :
    poisProd μ {ω | psum 0 ω = k} = poisPMF (∑ i ∈ range 0, μ i) k := by
  simp only [psum, range_zero, sum_empty]
  rw [CountSampler.poisPMF_zero, PMF.pure_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : {ω : ℕ → ℕ | (0 : ℕ) = k} = ∅ := by ext; simp; omega
    rw [this, measure_empty]
    split_ifs <;> first | omega | rfl

/-- **Finite superposition.** The partial sum of the first `n` counts is `Po(∑_{i<n} μ i)`. -/
theorem psum_apply (n k : ℕ) :
    poisProd μ {ω | psum n ω = k} = poisPMF (∑ i ∈ range n, μ i) k := by
  induction n generalizing k with
  | zero => exact psum_zero_apply k
  | succ n ih =>
    have hset : {ω : ℕ → ℕ | psum (n + 1) ω = k} =
        ⋃ j ∈ range (k + 1), ((psum n) ⁻¹' {j} ∩ (fun ω : ℕ → ℕ => ω n) ⁻¹' {k - j}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, mem_range, exists_prop]
      have hs : psum (n + 1) ω = psum n ω + ω n := by simp [psum, sum_range_succ]
      rw [hs]
      constructor
      · intro h; exact ⟨psum n ω, by omega, rfl, by omega⟩
      · rintro ⟨j, _, h1, h2⟩; omega
    rw [hset, measure_biUnion_finset]
    · have hind := indep_psum (μ := μ) n
      rw [Finset.sum_congr rfl fun j _ => hind.measure_inter_preimage_eq_mul _ _
        (measurableSet_singleton j) (measurableSet_singleton (k - j))]
      have h1 : ∀ j, poisProd μ (psum n ⁻¹' {j}) = poisPMF (∑ i ∈ range n, μ i) j :=
        fun j => ih j
      have h2 : ∀ j, poisProd μ ((fun ω : ℕ → ℕ => ω n) ⁻¹' {k - j}) = poisPMF (μ n) (k - j) :=
        fun j => coord_apply n (k - j)
      simp_rw [h1, h2, poisPMF_apply]
      rw [Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (pp_nonneg (by positivity) _)).symm,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (pp_nonneg (by positivity) _)
          (pp_nonneg (by positivity) _)), CountSampler.pp_conv, sum_range_succ, NNReal.coe_add]
    · intro i _ j _ hij
      refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
      exact h1.1.symm.trans h2.1
    · intro j _
      exact (measurable_psum n (measurableSet_singleton j)).inter
        ((measurable_pi_apply n) (measurableSet_singleton _))

/-- `P[psum n ≤ k] = ∑_{j ≤ k} Po(A_n){j}`. -/
lemma psum_le_apply (n k : ℕ) :
    poisProd μ {ω | psum n ω ≤ k} =
      ENNReal.ofReal (∑ j ∈ range (k + 1), pp (∑ i ∈ range n, μ i : ℝ≥0) j) := by
  have hset : {ω : ℕ → ℕ | psum n ω ≤ k} = ⋃ j ∈ range (k + 1), {ω | psum n ω = j} := by
    ext ω; simp
  rw [hset, measure_biUnion_finset]
  · simp_rw [psum_apply, poisPMF_apply]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => pp_nonneg (by positivity) _]
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun ω h1 h2 => hij (h1.symm.trans h2)
  · intro j _; exact measurable_psum n (measurableSet_singleton j)

lemma total_eq_iSup (ω : ℕ → ℕ) : total ω = ⨆ n, ((psum n ω : ℕ) : ℝ≥0∞) := by
  unfold total psum
  rw [ENNReal.tsum_eq_iSup_nat]
  simp

lemma measurable_total : Measurable total := by
  have h : total = fun ω => ⨆ n, ((psum n ω : ℕ) : ℝ≥0∞) := funext total_eq_iSup
  rw [h]
  exact Measurable.iSup fun n => measurable_from_nat.comp (measurable_psum n)

lemma psum_mono (ω : ℕ → ℕ) : Monotone fun n => psum n ω := by
  intro a b hab
  unfold psum
  exact Finset.sum_le_sum_of_subset (range_subset_range.2 hab)

lemma total_le_iff (ω : ℕ → ℕ) (k : ℕ) : total ω ≤ k ↔ ∀ n, psum n ω ≤ k := by
  rw [total_eq_iSup, iSup_le_iff]
  simp

lemma continuous_cdf (k : ℕ) : Continuous fun x : ℝ => ∑ j ∈ range (k + 1), pp x j := by
  unfold pp
  fun_prop

/-- `P[total ≤ k] = P[Po(m) ≤ k]`. -/
theorem total_le_apply {m : ℝ≥0} (hμ : HasSum μ m) (k : ℕ) :
    poisProd μ {ω | total ω ≤ k} = ENNReal.ofReal (∑ j ∈ range (k + 1), pp m j) := by
  have hset : {ω : ℕ → ℕ | total ω ≤ k} = ⋂ n, {ω | psum n ω ≤ k} := by
    ext ω; simp [total_le_iff]
  rw [hset]
  have hanti : Antitone fun n => {ω : ℕ → ℕ | psum n ω ≤ k} := by
    intro a b hab ω hω
    exact le_trans (psum_mono ω hab) hω
  have h1 := tendsto_measure_iInter_atTop (μ := poisProd μ)
    (fun n => (measurable_psum n measurableSet_Iic).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h2 : Tendsto (fun n => poisProd μ {ω | psum n ω ≤ k}) atTop
      (𝓝 (ENNReal.ofReal (∑ j ∈ range (k + 1), pp m j))) := by
    simp_rw [psum_le_apply]
    have ht : Tendsto (fun n => ((∑ i ∈ range n, μ i : ℝ≥0) : ℝ)) atTop (𝓝 (m : ℝ)) :=
      (NNReal.continuous_coe.tendsto m).comp hμ.tendsto_sum_nat
    exact (ENNReal.continuous_ofReal.tendsto _).comp (((continuous_cdf k).tendsto _).comp ht)
  exact tendsto_nhds_unique h1 h2

/-- **Countable superposition.** The total of independent `Po(μ i)` counts with `∑ μ i = m` is
`Po(m)`. -/
theorem total_apply {m : ℝ≥0} (hμ : HasSum μ m) (k : ℕ) :
    poisProd μ {ω | total ω = k} = poisPMF m k := by
  rcases k with _ | j
  · have hs : {ω : ℕ → ℕ | total ω = ((0 : ℕ) : ℝ≥0∞)} = {ω | total ω ≤ ((0 : ℕ) : ℝ≥0∞)} := by
      ext ω; simp
    rw [hs, total_le_apply hμ 0, poisPMF_apply]
    simp
  · have hs : {ω : ℕ → ℕ | total ω = ((j + 1 : ℕ) : ℝ≥0∞)} =
        {ω | total ω ≤ ((j + 1 : ℕ) : ℝ≥0∞)} \ {ω | total ω ≤ ((j : ℕ) : ℝ≥0∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · intro h
        rw [h]
        exact ⟨le_rfl, by exact_mod_cast (show ¬ (j + 1 ≤ j) by omega)⟩
      · rintro ⟨h1, h2⟩
        refine le_antisymm h1 ?_
        rw [not_le, total_eq_iSup, lt_iSup_iff] at h2
        obtain ⟨n, hn⟩ := h2
        have hn' : j + 1 ≤ psum n ω := by exact_mod_cast hn
        rw [total_eq_iSup]
        exact le_trans (by exact_mod_cast hn') (le_iSup (fun n => ((psum n ω : ℕ) : ℝ≥0∞)) n)
    have hsub : {ω : ℕ → ℕ | total ω ≤ ((j : ℕ) : ℝ≥0∞)} ⊆ {ω | total ω ≤ ((j + 1 : ℕ) : ℝ≥0∞)} :=
      fun ω (h : total ω ≤ ((j : ℕ) : ℝ≥0∞)) =>
        show total ω ≤ ((j + 1 : ℕ) : ℝ≥0∞) from le_trans h (Nat.cast_le.2 (Nat.le_succ j))
    rw [hs, measure_sdiff hsub ((measurable_total measurableSet_Iic).nullMeasurableSet)
      (measure_ne_top _ _), total_le_apply hμ, total_le_apply hμ, poisPMF_apply,
      ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun i _ => pp_nonneg m.coe_nonneg i),
      sum_range_succ _ (j + 1)]
    congr 1
    ring

/-- The total is finite almost surely. -/
theorem total_finite {m : ℝ≥0} (hμ : HasSum μ m) : poisProd μ {ω | total ω = ⊤} = 0 := by
  have hU : poisProd μ (⋃ k : ℕ, {ω | total ω = k}) = 1 := by
    rw [measure_iUnion]
    · simp_rw [total_apply hμ]
      exact (poisPMF m).tsum_coe
    · intro i j hij
      refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
      have : ((i : ℕ) : ℝ≥0∞) = j := h1.symm.trans h2
      exact_mod_cast this
    · intro k; exact measurable_total (measurableSet_singleton _)
  have hsub : {ω : ℕ → ℕ | total ω = ⊤} ⊆ (⋃ k : ℕ, {ω | total ω = k})ᶜ := by
    intro ω hω hU'
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hU'
    simp only [Set.mem_ofPred_eq] at hω hk
    rw [hω] at hk
    exact ENNReal.top_ne_natCast k hk
  have hmeas : MeasurableSet (⋃ k : ℕ, {ω : ℕ → ℕ | total ω = (k : ℝ≥0∞)}) :=
    MeasurableSet.iUnion fun k => measurable_total (measurableSet_singleton _)
  apply nonpos_iff_eq_zero.1
  refine le_trans (measure_mono hsub) ?_
  rw [prob_compl_eq_one_sub hmeas, hU, tsub_self]

end Superposition

/-! ### (1) The low cells of an edge -/

section Cells

open Classical in
/-- The largest grid point strictly below `x` (`0` if none). -/
def prevPt (Γa : Set ℝ) (x : ℝ) : ℝ :=
  if h : ∃ p ∈ Γa, p < x ∧ ∀ q ∈ Γa, q < x → q ≤ p then Classical.choose h else 0

variable {δ : ℝ} {Γa : Set ℝ}

lemma exists_prevPt (hΓ : IsGrid δ Γa) {x : ℝ} (hx : 0 < x) :
    ∃ p ∈ Γa, p < x ∧ ∀ q ∈ Γa, q < x → q ≤ p := by
  obtain ⟨p, hp, -, hpx⟩ := hΓ.dense (x / 2) (by positivity)
  have hp0 := hΓ.pos p hp
  have hfin : {q | q ∈ Γa ∩ Set.Icc p x ∧ q < x}.Finite :=
    (hΓ.lfin p hp0 x).subset fun q hq => hq.1
  have hne : {q | q ∈ Γa ∩ Set.Icc p x ∧ q < x}.Nonempty :=
    ⟨p, ⟨hp, le_rfl, by linarith⟩, by linarith⟩
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id hfin hne
  refine ⟨m, hm.1.1, hm.2, fun q hq hqx => ?_⟩
  by_cases hpq : p ≤ q
  · exact hmax q ⟨⟨hq, hpq, hqx.le⟩, hqx⟩
  · exact le_trans (not_le.1 hpq).le (hm.1.2.1)

lemma prevPt_spec (hΓ : IsGrid δ Γa) {x : ℝ} (hx : 0 < x) :
    prevPt Γa x ∈ Γa ∧ prevPt Γa x < x ∧ ∀ q ∈ Γa, q < x → q ≤ prevPt Γa x := by
  have h := exists_prevPt hΓ hx
  unfold prevPt
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
variable (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (t₀ : ℝ) (cap : E → ℝ)

/-- The grid points of `a` at or below `t₀`, in decreasing order. -/
def cellPt (a : E) : ℕ → ℝ
  | 0 => lastPt Γ a t₀
  | i + 1 => prevPt (Γ a) (cellPt a i)

/-- The length of the `i`-th low cell `(cellPt (i+1), cellPt i]`. -/
def cellLen (a : E) (i : ℕ) : ℝ := cellPt Γ t₀ a i - cellPt Γ t₀ a (i + 1)

/-- The mean of the `i`-th low cell of `a`: `c_a ×` its length. -/
def lowCellMean (a : E) (i : ℕ) : ℝ≥0 := Real.toNNReal (cap a * cellLen Γ t₀ a i)

variable {Γ Tr τ t₀ cap}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
include hΓ hδ ht₀

lemma cellPt_mem (a : E) : ∀ i, cellPt Γ t₀ a i ∈ Γ a
  | 0 => (lastPt_spec hΓ hδ ht₀ a ht₀).1
  | i + 1 => (prevPt_spec (hΓ a) ((hΓ a).pos _ (cellPt_mem a i))).1

lemma cellPt_pos (a : E) (i : ℕ) : 0 < cellPt Γ t₀ a i := (hΓ a).pos _ (cellPt_mem hΓ hδ ht₀ a i)

lemma cellPt_succ_lt (a : E) (i : ℕ) : cellPt Γ t₀ a (i + 1) < cellPt Γ t₀ a i :=
  (prevPt_spec (hΓ a) (cellPt_pos hΓ hδ ht₀ a i)).2.1

lemma cellPt_strictAnti (a : E) : StrictAnti (cellPt Γ t₀ a) :=
  strictAnti_nat_of_succ_lt (cellPt_succ_lt hΓ hδ ht₀ a)

/-- The low grid points decrease to `0`. -/
theorem cellPt_tendsto_zero (a : E) : Tendsto (cellPt Γ t₀ a) atTop (𝓝 0) := by
  have hanti := (cellPt_strictAnti hΓ hδ ht₀ a).antitone
  have hbdd : BddBelow (Set.range (cellPt Γ t₀ a)) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact (cellPt_pos hΓ hδ ht₀ a i).le⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hL0 : 0 ≤ ⨅ i, cellPt Γ t₀ a i := le_ciInf fun i => (cellPt_pos hΓ hδ ht₀ a i).le
  suffices h : ⨅ i, cellPt Γ t₀ a i = 0 by rwa [h] at hlim
  by_contra hne
  have hL : 0 < ⨅ i, cellPt Γ t₀ a i := lt_of_le_of_ne hL0 (Ne.symm hne)
  have hfin := (hΓ a).lfin _ hL (cellPt Γ t₀ a 0)
  have hsub : Set.range (cellPt Γ t₀ a) ⊆ Γ a ∩ Set.Icc (⨅ i, cellPt Γ t₀ a i) (cellPt Γ t₀ a 0) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨cellPt_mem hΓ hδ ht₀ a i, ciInf_le hbdd i, hanti (Nat.zero_le i)⟩
  exact Set.infinite_range_of_injective (cellPt_strictAnti hΓ hδ ht₀ a).injective
    (hfin.subset hsub)

/-- Every grid point of `a` in `(0, t₀]` is one of the `cellPt`: the low cells are exactly the cells
between consecutive grid points below `t₀`. -/
theorem cellPt_cover (a : E) {q : ℝ} (hq : q ∈ Γ a) (hqt : q ≤ t₀) :
    ∃ i, cellPt Γ t₀ a i = q := by
  have hq0 := (hΓ a).pos q hq
  have hle0 : q ≤ cellPt Γ t₀ a 0 := (lastPt_spec hΓ hδ ht₀ a ht₀).2.2 q hq hqt
  have hex : ∃ n, cellPt Γ t₀ a n < q :=
    ((cellPt_tendsto_zero hΓ hδ ht₀ a).eventually (gt_mem_nhds hq0)).exists
  classical
  set n := Nat.find hex with hndef
  have hn : cellPt Γ t₀ a n < q := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h
    have : cellPt Γ t₀ a 0 < q := by rw [← h]; exact hn
    linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_one_of_ne_zero hn0
  have hge : q ≤ cellPt Γ t₀ a i := by
    have := Nat.find_min hex (show i < n by omega)
    exact not_lt.1 this
  refine ⟨i, ?_⟩
  rcases lt_or_eq_of_le hge with hlt | heq
  · have h1 := (prevPt_spec (hΓ a) (cellPt_pos hΓ hδ ht₀ a i)).2.2 q hq hlt
    have h2 : cellPt Γ t₀ a (i + 1) < q := by rw [← hi]; exact hn
    exact absurd (show q ≤ cellPt Γ t₀ a (i + 1) from h1) (not_le.2 h2)
  · exact heq.symm

lemma cellLen_nonneg (a : E) (i : ℕ) : 0 ≤ cellLen Γ t₀ a i :=
  sub_nonneg.2 (cellPt_succ_lt hΓ hδ ht₀ a i).le

/-- **Telescoping.** The low cells' lengths sum to the last grid point at or below `t₀`. -/
theorem hasSum_cellLen (a : E) : HasSum (cellLen Γ t₀ a) (lastPt Γ a t₀) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (cellLen_nonneg hΓ hδ ht₀ a)]
  have hsum : ∀ n, ∑ i ∈ range n, cellLen Γ t₀ a i = cellPt Γ t₀ a 0 - cellPt Γ t₀ a n := by
    intro n
    unfold cellLen
    exact Finset.sum_range_sub' _ n
  simp_rw [hsum]
  have := (tendsto_const_nhds (x := cellPt Γ t₀ a 0)).sub (cellPt_tendsto_zero hΓ hδ ht₀ a)
  rw [sub_zero] at this
  exact this

/-! ### (3) The lumped law -/

theorem hasSum_lowCellMean (a : E) (hcap : 0 ≤ cap a) :
    HasSum (lowCellMean Γ t₀ cap a) (Real.toNNReal (cap a * lastPt Γ a t₀)) := by
  rw [← NNReal.hasSum_coe]
  have hl0 : 0 ≤ lastPt Γ a t₀ := ((hΓ a).pos _ (lastPt_spec hΓ hδ ht₀ a ht₀).1).le
  rw [Real.coe_toNNReal _ (mul_nonneg hcap hl0)]
  have h := (hasSum_cellLen hΓ hδ ht₀ a).mul_left (cap a)
  refine h.congr_fun fun i => ?_
  unfold lowCellMean
  rw [Real.coe_toNNReal _ (mul_nonneg hcap (cellLen_nonneg hΓ hδ ht₀ a i))]

omit hΓ hδ ht₀ in
/-- Batch `0`'s mean of `gridSchedule` is `c_a · lastPt a t₀`. -/
lemma gridSchedule_mean_zero_eq (a : E) :
    (gridSchedule Γ Tr τ t₀ cap).mean 0 a = Real.toNNReal (cap a * lastPt Γ a t₀) := rfl

/-- **The lumped low count is exact in law.** Independent Poisson counts on the infinitely many low
cells of `a` (means `c_a ×` cell length) have total `Po((gridSchedule …).mean 0 a)`: the batch-`0`
law that `Caveats.lean` uses for slot `a` of batch `0`. -/
theorem low_total_law (a : E) (hcap : 0 ≤ cap a) (k : ℕ) :
    poisProd (lowCellMean Γ t₀ cap a) {ω | total ω = k} =
      poisPMF ((gridSchedule Γ Tr τ t₀ cap).mean 0 a) k := by
  rw [gridSchedule_mean_zero_eq]
  exact total_apply (hasSum_lowCellMean hΓ hδ ht₀ a hcap) k

/-- The total low count of `a` is finite almost surely. -/
theorem low_total_finite (a : E) (hcap : 0 ≤ cap a) :
    poisProd (lowCellMean Γ t₀ cap a) {ω | total ω = ⊤} = 0 :=
  total_finite (hasSum_lowCellMean hΓ hδ ht₀ a hcap)

end Cells

end

end ExactMinCut.Section09.LowCell

import Mathlib
import ExactMinCut.Section09.SlotCoupling2
import ExactMinCut.Section09.LowCellSuperposition

/-!
# The coupling with infinitely many low cells, and the limit `t₀ → 0`

Paper reference: §8.2 (each occurrence receives an unbounded geometric dyadic level `r`, so every
edge has infinitely many cells, accumulating at `0`), §9.1 ("the potential grid points accumulating
at zero cause no problem"; the analysis parameter `t₀` only splits the time axis).

`SlotCoupling2.coupling_grid` couples the algorithm with the slot model under two hypotheses on the
cells ending at or before `t₀`: that they form a *finite* list (`NL` cells) whose total mean is at
most batch `0`'s (`hlow`). The grid accumulates at `0`, so the low cells are infinitely many and the
first hypothesis cannot hold literally. This file removes both hypotheses.

**The algorithm's low randomness.** For every edge `a`, independent Poisson counts on its countably
many low cells, cell `i` with mean `μ a i` (`lowLaw μ`, a product over edges of
`LowCell.poisProd`, i.e. `Measure.infinitePi` over the cells). The events at times `≤ t₀` are
`lowEvs ω`, an **arbitrary** function of the low counts; the only requirement (`hzero`) concerns the
configuration in which every low count is `0`, where there are no low occurrences and the events are
exactly the tree insertions at times `≤ t₀` (in any order). The concrete trees-first listing
`lowEvsStd` satisfies it as soon as the occurrence listing is empty on that configuration
(`hzero_std`). Since the bound below holds for every `lowEvs`, it holds in particular for the
algorithm's time-sorted listing.

**The algorithm's expectation at split `t₀`** (`algExp`): the low counts, then (independently) the
slot counts of batches `1, 2, …`, and the batch-boundary states `algSt` of `SlotCoupling2`.

* `poisProd_allzero`: if `HasSum μ m` then `P[all cells empty] = Po(m){0} = e^{−m}` (countable
  superposition, `LowCell.total_apply`);
* **`coupling_countable`**: if the low means of each edge sum to batch `0`'s mean, then for every
  `[0,1]`-valued functional `F` of the batch-boundary states,
  `E_alg[F] ≤ E_slot[F] + ∑_a mean₀(a)` — no finiteness or mean hypothesis on the low cells;
* **`coupling_grid_countable`**: for the grid schedule with its genuine low cells
  (`LowCell.lowCellMean`, whose sum is batch `0`'s mean by `LowCell.hasSum_lowCellMean`),
  `E_alg[F] ≤ E_slot[F] + ∑_a c_a t₀`.

**The limit `t₀ → 0`.**
* `tzero_limit`: a fixed `X ∈ [0, ∞]` with `X ≤ β + C t₀` for every small `t₀ > 0` satisfies
  `X ≤ β`.
* **`alg_le_of_slot`**: let `X` be the algorithm's expectation of a `[0,1]`-valued quantity, and
  suppose that for every small `t₀ > 0` it is represented at split `t₀` (`hrep`) and the slot model
  at `t₀` bounds the corresponding quantity by `β` (`hslot`). Then `X ≤ β`. Applied to the
  indicator of a failure event this transfers every slot-model failure bound to the algorithm with
  **no** `t₀` error term.

**What remains (stated, not proved).** `hrep` is the statement that the algorithm's law, which does
not depend on the analysis parameter `t₀`, factorises at every `t₀` into the independent low cells
and the slot counts above `t₀` (Poisson colouring over the countably many cells of each edge, with
the cells above `t₀` identified with the grid schedule's slots). The construction of one law over
all cells of all edges and its splitting at every `t₀` is not formalized.
-/

namespace ExactMinCut.Section09.TZero

open MeasureTheory Finset ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-! ### The low randomness -/

/-- The algorithm's low randomness: independent Poisson counts on the countably many low cells of
every edge. -/
def lowLaw (μ : E → ℕ → ℝ≥0) : Measure (E → ℕ → ℕ) :=
  Measure.pi fun a => LowCell.poisProd (μ a)

instance (μ : E → ℕ → ℝ≥0) : IsProbabilityMeasure (lowLaw μ) := by
  unfold lowLaw; infer_instance

/-- Every low count vanishes. -/
def LowZero : Set (E → ℕ → ℕ) := {ω | ∀ a i, ω a i = 0}

lemma lowZero_eq : (LowZero : Set (E → ℕ → ℕ)) =
    Set.pi Set.univ fun _ => {ω' : ℕ → ℕ | ∀ i, ω' i = 0} := by
  ext ω; simp [LowZero]

lemma measurableSet_lowZero : MeasurableSet (LowZero : Set (E → ℕ → ℕ)) := by
  have : (LowZero : Set (E → ℕ → ℕ)) = ⋂ a, ⋂ i, {ω | ω a i = 0} := by
    ext ω; simp [LowZero]
  rw [this]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun i =>
    (measurableSet_singleton 0).preimage ((measurable_pi_apply i).comp (measurable_pi_apply a))

/-- **All low cells of one edge are empty** with probability `Po(m){0}`, where `m` is the sum of
their means (countable superposition). -/
lemma poisProd_allzero {μ : ℕ → ℝ≥0} {m : ℝ≥0} (hμ : HasSum μ m) :
    LowCell.poisProd μ {ω | ∀ i, ω i = 0} = poisPMF m 0 := by
  have h := LowCell.total_apply hμ 0
  have hs : {ω : ℕ → ℕ | LowCell.total ω = ((0 : ℕ) : ℝ≥0∞)} = {ω | ∀ i, ω i = 0} := by
    ext ω; simp [LowCell.total, ENNReal.tsum_eq_zero]
  rw [hs] at h
  exact h

lemma lowLaw_zero (μ : E → ℕ → ℝ≥0) (m : E → ℝ≥0) (hμ : ∀ a, HasSum (μ a) (m a)) :
    lowLaw μ LowZero = ∏ a, poisPMF (m a) 0 := by
  rw [lowZero_eq, lowLaw, Measure.pi_pi]
  exact prod_congr rfl fun a _ => poisProd_allzero (hμ a)

lemma prod_ofReal_exp_univ (f : E → ℝ) :
    ∏ a, ENNReal.ofReal (Real.exp (-f a)) = ENNReal.ofReal (Real.exp (-∑ a, f a)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

/-! ### The algorithm at split `t₀` -/

variable (G : Multigraph V E) (K : ℕ) (S : Schedule E)

/-- **The algorithm's expectation at split `t₀`.** The low counts `ω` (law `lowLaw μ`), then,
independently, the slot counts `t` of batches `1, 2, …`; the batch-boundary states are those of the
events `lowEvs ω` followed by the slots of batches `1, …, j` (`algSt` with no finite low list). -/
def algExp (μ : E → ℕ → ℝ≥0) (lowEvs : (E → ℕ → ℕ) → List (Event E)) (nT : ℕ)
    (F : (ℕ → PState E) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, Ex (histQ (fun i => slotQ S (Fintype.card E + i)) nT)
    (fun t => F (algSt G K S 0 (fun _ => lowEvs ω) t)) ∂(lowLaw μ)

/-- The trees-first listing of the events at times `≤ t₀`: the batch-`0` tree insertions, then the
low occurrences in the order `occ`. -/
def lowEvsStd (occ : (E → ℕ → ℕ) → List (Event E)) (ω : E → ℕ → ℕ) : List (Event E) :=
  (S.trees 0).map Event.tree ++ occ ω

/-- The trees-first listing meets the zero-configuration requirement as soon as an empty set of
occurrences is listed as `[]`. -/
lemma hzero_std (occ : (E → ℕ → ℕ) → List (Event E)) (hocc : ∀ ω ∈ LowZero, occ ω = []) :
    ∀ ω ∈ LowZero, ∃ tl : List E, lowEvsStd S occ ω = tl.map Event.tree ∧
      tl.toFinset = (S.trees 0).toFinset :=
  fun ω hω => ⟨S.trees 0, by simp [lowEvsStd, hocc ω hω], rfl⟩

/-- **The coupling with countably many low cells.** If the low means of each edge sum to batch `0`'s
mean, then for every `[0,1]`-valued functional `F` of the batch-boundary states
`E_alg[F] ≤ E_slot[F] + ∑_a mean₀(a)`, for every listing `lowEvs` of the low events that lists only
the batch-`0` tree insertions when every low count vanishes. -/
theorem coupling_countable (μ : E → ℕ → ℝ≥0) (hμ : ∀ a, HasSum (μ a) (S.mean 0 a))
    (lowEvs : (E → ℕ → ℕ) → List (Event E))
    (hzero : ∀ ω ∈ LowZero, ∃ tl : List E, lowEvs ω = tl.map Event.tree ∧
      tl.toFinset = (S.trees 0).toFinset)
    (nT : ℕ) (F : (ℕ → PState E) → ℝ≥0∞) (hF : ∀ s, F s ≤ 1) :
    algExp G K S μ lowEvs nT F ≤
      Ex (hist (slotLawS S) (Fintype.card E + nT)) (fun h => F (slotSt G K S h)) +
        ENNReal.ofReal (∑ a, (S.mean 0 a : ℝ)) := by
  have hF1 : ∀ μ' : PMF (List ℕ), ∀ φ : List ℕ → (ℕ → PState E), Ex μ' (fun t => F (φ t)) ≤ 1 :=
    fun μ' φ => (Ex_mono _ fun _ => hF _).trans (le_of_eq (Ex_const _ 1))
  set T := Ex (histQ (fun i => slotQ S (Fintype.card E + i)) nT)
      (fun t => F (slotSt G K S (List.replicate (Fintype.card E) 0 ++ t))) with hTdef
  refine coupling_alg (T := T) (z := lowLaw μ LowZero) (nz := lowLaw μ LowZeroᶜ)
    (z0 := zOf (histQ (slotQ S) (Fintype.card E)))
    (nz0 := nzOf (histQ (slotQ S) (Fintype.card E))) ?_ ?_ ?_ (zOf_add _) ?_ (hF1 _ _) ?_
  · -- the algorithm: split on the zero configuration
    unfold algExp
    have hpt : ∀ ω, Ex (histQ (fun i => slotQ S (Fintype.card E + i)) nT)
        (fun t => F (algSt G K S 0 (fun _ => lowEvs ω) t)) ≤
          LowZero.indicator (fun _ => T) ω + LowZeroᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      by_cases hω : ω ∈ LowZero
      · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (show ω ∉ LowZeroᶜ from fun h => h hω), add_zero]
        have key : ∀ t, algSt G K S 0 (fun _ => lowEvs ω) t =
            slotSt G K S (List.replicate (Fintype.card E) 0 ++ t) := by
          intro t; funext j
          have := algSt_eq_slotSt G K S 0 (fun _ => lowEvs ω) (fun _ _ _ => hzero ω hω) [] t rfl
            (by simp [AllZero]) j
          simpa using this
        simp only [key]
        exact le_rfl
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem (show ω ∈ LowZeroᶜ from hω),
          zero_add]
        exact hF1 _ _
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_add_left (measurable_const.indicator measurableSet_lowZero),
      lintegral_indicator_const measurableSet_lowZero,
      lintegral_indicator_const measurableSet_lowZero.compl, one_mul]
  · -- the slot model
    change _ ≤ Ex (histQ (slotQ S) (Fintype.card E + nT)) _
    rw [Ex_histQ_append]
    unfold zOf
    rw [← Ex_const_mul]
    refine Ex_mono_support _ fun h0 hh0 => ?_
    have hlen : h0.length = Fintype.card E := hist_length _ _ h0 hh0
    by_cases hZ : AllZero h0
    · have hrep : h0 = List.replicate (Fintype.card E) 0 := List.eq_replicate_iff.2 ⟨hlen, hZ⟩
      simp only [hZ, ite_true, mul_one]
      rw [hrep]
    · simp [hZ]
  · -- the low law is a probability measure
    rw [measure_add_measure_compl measurableSet_lowZero, measure_univ]
  · -- `P[batch 0 empty] = P[all low cells empty]`
    refine le_of_eq ?_
    rw [lowLaw_zero μ (fun a => S.mean 0 a) hμ]
    unfold zOf
    rw [Ex_histQ_allzero]
    unfold slotQ
    simp only [pois_zero]
    rw [prod_ofReal_exp, prod_ofReal_exp_univ, sum_slot0]
  · -- `P[batch 0 nonempty] ≤ ∑_a mean₀(a)`
    refine le_trans ?_ (first_batch_nonzero_le S (n := Fintype.card E) le_rfl)
    unfold nzOf
    change Ex (hist (slotLawS S) (Fintype.card E)) _ ≤ _
    refine Ex_mono_support _ fun h hh => ?_
    have hlen := hist_length _ _ h hh
    by_cases hZ : AllZero h
    · simp [hZ]
    · have hex : ∃ k ∈ range (Fintype.card E), h.getD k 0 ≠ 0 := by
        unfold AllZero at hZ
        push Not at hZ
        obtain ⟨x, hx, hx0⟩ := hZ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact ⟨k, mem_range.2 (hlen ▸ hk), by rwa [List.getD_eq_getElem _ _ hk]⟩
      rw [ite_eq_right hZ, ite_eq_left hex]

/-! ### The grid schedule -/

section Grid

variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {t₀ : ℝ} {cap : E → ℝ} {δ : ℝ}

/-- **The coupling for the grid schedule, with its genuine (infinitely many) low cells.**
`E_alg[F] ≤ E_slot[F] + ∑_a c_a t₀`, with no hypothesis on the low cells. -/
theorem coupling_grid_countable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
    (hcap : ∀ a, 0 ≤ cap a) (lowEvs : (E → ℕ → ℕ) → List (Event E))
    (hzero : ∀ ω ∈ LowZero, ∃ tl : List E, lowEvs ω = tl.map Event.tree ∧
      tl.toFinset = ((gridSchedule Γ Tr τ t₀ cap).trees 0).toFinset)
    (nT : ℕ) (F : (ℕ → PState E) → ℝ≥0∞) (hF : ∀ s, F s ≤ 1) :
    algExp G K (gridSchedule Γ Tr τ t₀ cap) (LowCell.lowCellMean Γ t₀ cap) lowEvs nT F ≤
      Ex (hist (slotLawS (gridSchedule Γ Tr τ t₀ cap)) (Fintype.card E + nT))
          (fun h => F (slotSt G K (gridSchedule Γ Tr τ t₀ cap) h)) +
        ENNReal.ofReal (∑ a, cap a * t₀) := by
  have hμ : ∀ a, HasSum (LowCell.lowCellMean Γ t₀ cap a)
      ((gridSchedule Γ Tr τ t₀ cap).mean 0 a) := fun a => by
    rw [LowCell.gridSchedule_mean_zero_eq]
    exact LowCell.hasSum_lowCellMean hΓ hδ ht₀ a (hcap a)
  refine (coupling_countable G K _ _ hμ lowEvs hzero nT F hF).trans ?_
  gcongr with a
  exact gridSchedule_mean_zero hΓ hδ ht₀ hcap a

/-! ### The limit `t₀ → 0` -/

/-- **The limit.** A fixed `X` with `X ≤ β + C t₀` for every `t₀ ∈ (0, ε]` satisfies `X ≤ β`. -/
theorem tzero_limit {X β : ℝ≥0∞} {C ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, 0 < t → t ≤ ε → X ≤ β + ENNReal.ofReal (C * t)) : X ≤ β := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη' : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  have hC1 : 0 < |C| + 1 := by positivity
  set t := min ε ((η : ℝ) / (|C| + 1)) with ht
  have ht0 : 0 < t := lt_min hε (div_pos hη' hC1)
  refine (h t ht0 (min_le_left _ _)).trans (add_le_add le_rfl ?_)
  have hCt : C * t ≤ η := by
    have h1 : C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht0.le
    have h2 : |C| * t ≤ |C| * ((η : ℝ) / (|C| + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)
    have h3 : |C| * ((η : ℝ) / (|C| + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ hC1]
      nlinarith [abs_nonneg C]
    linarith
  calc ENNReal.ofReal (C * t) ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hCt
    _ = η := ENNReal.ofReal_coe_nnreal

/-- **Slot-model bounds transfer to the algorithm, with no `t₀` error.** Let `X` be the algorithm's
expectation of a `[0,1]`-valued quantity. Suppose that for every `t₀ ∈ (0, ε]` it is represented at
split `t₀` (`hrep`: genuine low cells `LowCell.lowCellMean Γ t₀ cap`, a low-event listing `lowEvs t₀`
meeting the zero-configuration requirement, the batch-boundary functional `F t₀`) and the slot model
of the grid schedule at `t₀` bounds the corresponding quantity by `β` (`hslot`). Then `X ≤ β`. -/
theorem alg_le_of_slot (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (hcap : ∀ a, 0 ≤ cap a)
    {ε : ℝ} (hε : 0 < ε) (X β : ℝ≥0∞)
    (lowEvs : ℝ → (E → ℕ → ℕ) → List (Event E)) (nT : ℝ → ℕ)
    (F : ℝ → (ℕ → PState E) → ℝ≥0∞) (hF : ∀ t s, F t s ≤ 1)
    (hzero : ∀ t, 0 < t → ∀ ω ∈ LowZero, ∃ tl : List E, lowEvs t ω = tl.map Event.tree ∧
      tl.toFinset = ((gridSchedule Γ Tr τ t cap).trees 0).toFinset)
    (hrep : ∀ t, 0 < t → t ≤ ε →
      X = algExp G K (gridSchedule Γ Tr τ t cap) (LowCell.lowCellMean Γ t cap) (lowEvs t) (nT t)
        (F t))
    (hslot : ∀ t, 0 < t → t ≤ ε →
      Ex (hist (slotLawS (gridSchedule Γ Tr τ t cap)) (Fintype.card E + nT t))
        (fun h => F t (slotSt G K (gridSchedule Γ Tr τ t cap) h)) ≤ β) :
    X ≤ β := by
  refine tzero_limit (C := ∑ a, cap a) hε fun t ht htε => ?_
  rw [hrep t ht htε]
  refine (coupling_grid_countable G K hΓ hδ ht hcap (lowEvs t) (hzero t ht) (nT t) (F t)
    (hF t)).trans ?_
  rw [Finset.sum_mul]
  gcongr
  exact hslot t ht htε

end Grid

end

end ExactMinCut.Section09.TZero

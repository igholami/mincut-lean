import Mathlib
import ExactMinCut.Section09.AllCellsLaw
import ExactMinCut.Section10.DepthProgram

/-!
# The machine level against the faithful all-cells step

Paper reference: §8.2 (the algorithm's independent Poisson counts on every cell, processed in time
order), §9.1 (the analysis parameter `t₀` only splits the time axis).

The machine level (`Section10/LevelFull.lean`, `levelAll_close` in `DepthProgram.lean`) samples a
**finite** slot process: one lumped Poisson count per edge for batch `0` (all cells at times `≤ t₀`)
and one count per slot of the grid schedule's batches `1, 2, …` up to the horizon. The faithful step
(`AlgStepFinal`) uses the algorithm's own law `cellLaw` over **all** (infinitely many) cells and the
time-sorted event list `evAlg ω x`.

**Why the comparison is not exact.** The lumped count fixes the *number* of low occurrences of each
edge exactly (`LowCell.low_total_law`), but not their *order* relative to the low tree insertions:
the machine lists batch `0` as all its tree insertions first, then the occurrences, while the
algorithm interleaves them by time. A low occurrence that arrives before a low tree insertion can be
accepted by the algorithm and rejected by the machine. So the two event lists agree exactly only on
the event that every low cell is empty, which has probability `∏_a e^{−mean₀(a)}` on both sides.
The resulting error is at most `∑_a mean₀(a) ≤ ∑_a c_a t₀`; `t₀` is a free parameter of the machine
(any `t₀ > 0` gives a valid grid schedule), so this error can be made as small as desired, but it is
not zero for a fixed machine.

**The machine's batch-`0` tree order.** The comparison is made for the schedule `lumpS`: the grid
schedule with batch `0`'s tree insertions listed in time order (`zeroTrees`, exactly the algorithm's
order when no low cell is occupied); its slot law is the grid schedule's (`slotLawS_lumpS`, `rfl`).

Main results (namespace `ExactMinCut.Section10.MachineFaithful`):
* `evAlg_eq_split`: on configurations with finitely many nonempty cells up to `x`, the algorithm's
  event list is the low events followed by the grid schedule's batches `1, …, jx t x` (a list
  identity);
* `lowEvs_of_zero`, `evsOf_lumpS_zero`: with every low cell / every batch-`0` slot empty, both
  event lists are `zeroTrees` followed by the same batches;
* **`list_coupling`**: for every `[0,1]`-valued functional `Ψ` of the **event list** (not only of
  the state — e.g. the selected Kruskal-pass forest),
  `|E_alg[Ψ(evAlg ω x)] − E_slot[Ψ(evsOf lumpS h)]| ≤ ∑_a mean₀(a)` in both directions, the slot
  history running through batch `jx t x`;
* **`level_coupling`**: the same for one level, index uniform on `[0, K)`: the slot level's law
  (`levelLaw`) against the faithful step's (index, event list), for every `[0,1]`-valued functional
  of (index, event list); `forest_coupling` specialises it to the pass forest `forest G i ·`, i.e.
  `selF` on the machine side and `forest G i (evAlg ω x)` on the faithful side;
* `mean0_le`: `∑_a mean₀(a) ≤ ∑_a c_a t₀`;
* **`machine_faithful`**: the machine level's output law against the faithful step, in both
  directions, within `P[Bad] + P[¬Fits] + ∑_a c_a t₀`.
-/

namespace ExactMinCut.Section10.MachineFaithful

open MeasureTheory Finset ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability
open ExactMinCut.Section09 ExactMinCut.Section09.AllCells ExactMinCut.Section09.TZero
open scoped NNReal ENNReal

noncomputable section

section Lists

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {δ : ℝ}

variable (Γ Tr τ) in
/-- The initial-tree insertions at times `≤ t`, in time order: the algorithm's batch-`0` list when
no low cell is occupied. -/
def zeroTrees (t : ℝ) : List E :=
  (times Γ Tr τ (fun _ => 0) t).sort.flatMap (fun p => (Tr.filter fun f => τ f = p).toList)

variable (Γ Tr τ cap) in
/-- **The lumped schedule**: the grid schedule with batch `0`'s tree insertions in time order. -/
def lumpS (t : ℝ) : Schedule E :=
  { gridSchedule Γ Tr τ t cap with
    trees := fun j => if j = 0 then zeroTrees Γ Tr τ t else (gridSchedule Γ Tr τ t cap).trees j }

lemma slotLawS_lumpS (t : ℝ) :
    slotLawS (lumpS Γ Tr τ cap t) = slotLawS (gridSchedule Γ Tr τ t cap) := rfl

lemma slotEvents_lumpS (t : ℝ) {k : ℕ} (hk : Fintype.card E ≤ k) (x : ℕ) :
    slotEvents (lumpS Γ Tr τ cap t) k x = slotEvents (gridSchedule Γ Tr τ t cap) k x := by
  have hb : slotBatch (E := E) k ≠ 0 := by
    unfold slotBatch
    exact (Nat.div_pos hk Fintype.card_pos).ne'
  simp [slotEvents, lumpS, hb]

lemma foldl_lumpS (t : ℝ) (l : List ℕ) :
    ∀ (k : ℕ) (acc : List (Event E)), Fintype.card E ≤ k →
      l.foldl (fun (s : ℕ × List (Event E)) x =>
          (s.1 + 1, s.2 ++ slotEvents (lumpS Γ Tr τ cap t) s.1 x)) (k, acc) =
        l.foldl (fun (s : ℕ × List (Event E)) x =>
          (s.1 + 1, s.2 ++ slotEvents (gridSchedule Γ Tr τ t cap) s.1 x)) (k, acc) := by
  induction l with
  | nil => intros; rfl
  | cons x l ih =>
    intro k acc hk
    simp only [List.foldl_cons]
    rw [slotEvents_lumpS t hk]
    exact ih (k + 1) _ (by omega)

lemma evsFrom_lumpS (t : ℝ) (l : List ℕ) {k : ℕ} (hk : Fintype.card E ≤ k) :
    evsFrom (lumpS Γ Tr τ cap t) k l = evsFrom (gridSchedule Γ Tr τ t cap) k l := by
  unfold evsFrom
  rw [foldl_lumpS t l k [] hk]

/-- With every batch-`0` slot empty, the machine's event list is `zeroTrees`, then the grid
schedule's later batches. -/
lemma evsOf_lumpS_zero (t : ℝ) (l : List ℕ) :
    evsOf (lumpS Γ Tr τ cap t) (List.replicate (Fintype.card E) 0 ++ l) =
      (zeroTrees Γ Tr τ t).map Event.tree ++
        evsFrom (gridSchedule Γ Tr τ t cap) (Fintype.card E) l := by
  rw [evsOf_append, List.length_replicate, evsFrom_lumpS t l le_rfl]
  congr 1
  have hn : 0 < Fintype.card E := Fintype.card_pos
  have hr := evsOf_replicate_zero (lumpS Γ Tr τ cap t) (Fintype.card E - 1) (by omega)
  rw [Nat.sub_add_cancel hn] at hr
  rw [hr]
  simp [lumpS]

/-- With every low cell empty, the algorithm's events at times `≤ t` are `zeroTrees`. -/
lemma lowEvs_of_zero (t : ℝ) (ωL : E → ℕ → ℕ) (hω : ωL ∈ LowZero) :
    lowEvs Γ Tr τ t ωL = (zeroTrees Γ Tr τ t).map Event.tree := by
  classical
  have hlift : liftL Γ t ωL = fun _ => 0 := by
    funext q
    simp only [liftL]
    split_ifs with h
    · exact hω _ _
    · rfl
  unfold lowEvs evAlg zeroTrees
  rw [hlift, List.map_flatMap]
  refine List.flatMap_congr fun p _ => ?_
  simp [evAt, cv]

variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

include hΓ hδ in
/-- **The algorithm's event list, split at `t`** (a list identity). -/
lemma evAlg_eq_split {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) (ω : E × ℝ → ℕ)
    (hfin : (occSet Γ ω x).Finite) :
    evAlg Γ Tr τ ω x =
      lowEvs Γ Tr τ t (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1 ++
        evsFrom (gridSchedule Γ Tr τ t cap) (Fintype.card E)
          (List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2) := by
  rw [lowEvs_split hΓ hδ ht]
  have hslots : List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2 =
      (List.range (jx Γ Tr τ t x * Fintype.card E)).map (slotVal Γ Tr τ t ω) := by
    rw [← ofFn_eq_map_range]
    rfl
  rw [hslots, batches_eq (cap := cap) hΓ hδ ht, ← evAlg_split hΓ hδ ht htx ω hfin]

include hΓ hδ in
/-- **The algorithm's expectation of an event-list functional, at split `t`.** -/
lemma alg_eq_low (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (Ψ : List (Event E) → ℝ≥0∞) :
    ∫⁻ ω, Ψ (evAlg Γ Tr τ ω x) ∂(cellLaw Γ cap) =
      ∫⁻ ωL, Ex (histQ (fun i => slotQ (gridSchedule Γ Tr τ t cap) (Fintype.card E + i))
          (jx Γ Tr τ t x * Fintype.card E))
        (fun l => Ψ (lowEvs Γ Tr τ t ωL ++
          evsFrom (gridSchedule Γ Tr τ t cap) (Fintype.card E) l))
        ∂(lowLaw (LowCell.lowCellMean Γ t cap)) := by
  set nT := jx Γ Tr τ t x * Fintype.card E with hnT
  set S := gridSchedule Γ Tr τ t cap with hS
  set gfun : (E → ℕ → ℕ) × (Fin nT → ℕ) → ℝ≥0∞ := fun z =>
    Ψ (lowEvs Γ Tr τ t z.1 ++ evsFrom S (Fintype.card E) (List.ofFn z.2)) with hg
  have hae : (fun ω => Ψ (evAlg Γ Tr τ ω x)) =ᵐ[cellLaw Γ cap]
      fun ω => gfun (split Γ Tr τ t nT ω) := by
    filter_upwards [ae_occSet_finite hΓ hδ hcap (lt_of_lt_of_le ht htx)] with ω hω
    simp only [hg]
    rw [evAlg_eq_split (cap := cap) hΓ hδ ht htx ω hω]
  have hmeas : AEMeasurable gfun ((TZero.lowLaw (LowCell.lowCellMean Γ t cap)).prod
      (Measure.pi fun k : Fin nT => (slotQ S (Fintype.card E + k)).toMeasure)) := by
    refine aemeasurable_of_countable (finSupp_countable.prod Set.countable_univ) ?_ gfun
    refine measure_mono_null (t := FinSuppᶜ ×ˢ Set.univ) (fun z hz => ?_) ?_
    · simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true] at hz ⊢
      exact hz
    · rw [Measure.prod_prod, lowLaw_finSupp_compl hΓ hδ hcap ht, zero_mul]
  rw [lintegral_congr_ae hae]
  rw [← lintegral_map' (by rw [split_map hΓ hδ hcap ht]; exact hmeas)
    (measurable_split t nT).aemeasurable, split_map hΓ hδ hcap ht, lintegral_prod _ hmeas]
  refine lintegral_congr fun ωL => ?_
  rw [Ex_histQ_pi]

/-- `∑_a mean₀(a)`. -/
def c0 (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (cap : E → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ a, ((gridSchedule Γ Tr τ t cap).mean 0 a : ℝ))

lemma Ex_le_one' {α : Type*} (μ : PMF α) (f : α → ℝ≥0∞) (hf : ∀ a, f a ≤ 1) : Ex μ f ≤ 1 :=
  (Ex_mono _ hf).trans (le_of_eq (Ex_const _ 1))

include hΓ hδ in
/-- **The list coupling.** For every `[0,1]`-valued functional `Ψ` of the event list, the
algorithm's expectation of `Ψ(evAlg ω x)` and the lumped slot model's expectation of
`Ψ(evsOf lumpS h)` (history through batch `jx t x`) differ by at most `∑_a mean₀(a)`, in both
directions. -/
theorem list_coupling (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (Ψ : List (Event E) → ℝ≥0∞) (hΨ : ∀ l, Ψ l ≤ 1) :
    let algL := ∫⁻ ω, Ψ (evAlg Γ Tr τ ω x) ∂(cellLaw Γ cap)
    let slotL := Ex (hist (slotLawS (lumpS Γ Tr τ cap t))
        (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
      (fun h => Ψ (evsOf (lumpS Γ Tr τ cap t) h))
    algL ≤ slotL + c0 Γ Tr τ cap t ∧ slotL ≤ algL + c0 Γ Tr τ cap t := by
  intro algL slotL
  set nT := jx Γ Tr τ t x * Fintype.card E with hnT
  set S := gridSchedule Γ Tr τ t cap with hS
  set μ := LowCell.lowCellMean Γ t cap with hμdef
  set Q := fun i => slotQ S (Fintype.card E + i) with hQ
  set A : (E → ℕ → ℕ) → ℝ≥0∞ := fun ωL =>
    Ex (histQ Q nT) (fun l => Ψ (lowEvs Γ Tr τ t ωL ++ evsFrom S (Fintype.card E) l)) with hA
  set T := Ex (histQ Q nT)
    (fun l => Ψ ((zeroTrees Γ Tr τ t).map Event.tree ++ evsFrom S (Fintype.card E) l)) with hT
  set z := lowLaw μ LowZero with hz
  set nz := lowLaw μ LowZeroᶜ with hnz
  set z0 := zOf (histQ (slotQ S) (Fintype.card E)) with hz0
  set nz0 := nzOf (histQ (slotQ S) (Fintype.card E)) with hnz0
  have hT1 : T ≤ 1 := Ex_le_one' _ _ fun _ => hΨ _
  have hA1 : ∀ ωL, A ωL ≤ 1 := fun _ => Ex_le_one' _ _ fun _ => hΨ _
  have hAz : ∀ ωL ∈ LowZero, A ωL = T := fun ωL hω => by
    simp only [hA, hT, lowEvs_of_zero t ωL hω]
  -- the algorithm
  have hAlg : algL = ∫⁻ ωL, A ωL ∂(lowLaw μ) := alg_eq_low hΓ hδ hcap ht htx Ψ
  have hAup : algL ≤ T * z + nz := by
    rw [hAlg]
    have hpt : ∀ ωL, A ωL ≤
        LowZero.indicator (fun _ => T) ωL + LowZeroᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ωL := by
      intro ωL
      by_cases hω : ωL ∈ LowZero
      · rw [Set.indicator_of_mem hω,
          Set.indicator_of_notMem (show ωL ∉ LowZeroᶜ from fun h => h hω), add_zero, hAz ωL hω]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem (show ωL ∈ LowZeroᶜ from hω),
          zero_add]
        exact hA1 ωL
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_add_left (measurable_const.indicator measurableSet_lowZero),
      lintegral_indicator_const measurableSet_lowZero,
      lintegral_indicator_const measurableSet_lowZero.compl, one_mul]
  have hAlo : T * z ≤ algL := by
    rw [hAlg, ← lintegral_indicator_const measurableSet_lowZero]
    refine lintegral_mono fun ωL => ?_
    by_cases hω : ωL ∈ LowZero
    · rw [Set.indicator_of_mem hω, hAz ωL hω]
    · rw [Set.indicator_of_notMem hω]; exact bot_le
  -- the slot model
  have hslot : slotL = Ex (histQ (slotQ S) (Fintype.card E))
      (fun h0 => Ex (histQ Q nT) (fun l => Ψ (evsOf (lumpS Γ Tr τ cap t) (h0 ++ l)))) := by
    change Ex (histQ (slotQ S) (Fintype.card E + nT)) _ = _
    rw [Ex_histQ_append]
  have hinner : ∀ h0, (histQ (slotQ S) (Fintype.card E)) h0 ≠ 0 → AllZero h0 →
      Ex (histQ Q nT) (fun l => Ψ (evsOf (lumpS Γ Tr τ cap t) (h0 ++ l))) = T := by
    intro h0 hh0 hZ
    have hlen : h0.length = Fintype.card E := hist_length _ _ h0 hh0
    have hrep : h0 = List.replicate (Fintype.card E) 0 := List.eq_replicate_iff.2 ⟨hlen, hZ⟩
    rw [hrep]
    simp only [hT, evsOf_lumpS_zero, hS]
  have hSup : slotL ≤ T * z0 + nz0 := by
    rw [hslot, hz0, hnz0]
    unfold zOf nzOf
    rw [← Ex_const_mul, ← Ex_add']
    refine Ex_mono_support _ fun h0 hh0 => ?_
    by_cases hZ : AllZero h0
    · simp only [hZ, ite_true, mul_one, add_zero]
      rw [hinner h0 hh0 hZ]
    · simp only [hZ, ite_false, mul_zero, zero_add]
      exact Ex_le_one' _ _ fun _ => hΨ _
  have hSlo : T * z0 ≤ slotL := by
    rw [hslot, hz0]
    unfold zOf
    rw [← Ex_const_mul]
    refine Ex_mono_support _ fun h0 hh0 => ?_
    by_cases hZ : AllZero h0
    · simp only [hZ, ite_true, mul_one]
      rw [hinner h0 hh0 hZ]
    · simp [hZ]
  -- the two zero probabilities agree
  have hμ : ∀ a, HasSum (μ a) (S.mean 0 a) := fun a => by
    rw [hS, LowCell.gridSchedule_mean_zero_eq]
    exact LowCell.hasSum_lowCellMean hΓ hδ ht a (hcap a)
  have hzz : z = z0 := by
    rw [hz, hz0, lowLaw_zero μ (fun a => S.mean 0 a) hμ]
    unfold zOf
    rw [Ex_histQ_allzero]
    unfold slotQ
    simp only [pois_zero]
    rw [prod_ofReal_exp, prod_ofReal_exp_univ, sum_slot0]
  have h1 : z + nz = 1 := by
    rw [hz, hnz, measure_add_measure_compl measurableSet_lowZero, measure_univ]
  have h0 : z0 + nz0 = 1 := zOf_add _
  have hc : nz0 ≤ c0 Γ Tr τ cap t := by
    refine le_trans ?_ (first_batch_nonzero_le S (n := Fintype.card E) le_rfl)
    rw [hnz0]
    unfold nzOf
    change Ex (hist (slotLawS S) (Fintype.card E)) _ ≤ _
    refine Ex_mono_support _ fun h hh => ?_
    have hlen := hist_length _ _ h hh
    by_cases hZ : AllZero h
    · simp [hZ]
    · have hex : ∃ k ∈ range (Fintype.card E), h.getD k 0 ≠ 0 := by
        unfold AllZero at hZ
        push Not at hZ
        obtain ⟨y, hy, hy0⟩ := hZ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        exact ⟨k, mem_range.2 (hlen ▸ hk), by rwa [List.getD_eq_getElem _ _ hk]⟩
      rw [ite_eq_right hZ, ite_eq_left hex]
  have hnn : nz = nz0 := by
    have hzt : z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_self_add)
    have := h1.trans h0.symm
    rw [← hzz] at this
    exact (ENNReal.add_right_inj hzt).1 this
  refine ⟨coupling_alg hAup hSlo h1 h0 hzz.ge hT1 hc, ?_⟩
  exact coupling_alg hSup hAlo h0 h1 hzz.le hT1 (hnn ▸ hc)

include hΓ hδ in
/-- `∑_a mean₀(a) ≤ ∑_a c_a t`. -/
lemma mean0_le (hcap : ∀ a, 0 ≤ cap a) {t : ℝ} (ht : 0 < t) :
    c0 Γ Tr τ cap t ≤ ENNReal.ofReal (∑ a, cap a * t) := by
  unfold c0
  gcongr with a
  exact gridSchedule_mean_zero hΓ hδ ht hcap a

/-- The average over `K` indices of a `[0,1]`-valued function is `[0,1]`-valued. -/
lemma avg_le_one {K : ℕ} (hK0 : 0 < K) (g : ℕ → ℝ≥0∞) (hg : ∀ i, g i ≤ 1) :
    (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, g i ≤ 1 := by
  have hs : ∑ i ∈ range K, g i ≤ K := by
    calc ∑ i ∈ range K, g i ≤ ∑ _i ∈ range K, (1 : ℝ≥0∞) := sum_le_sum fun i _ => hg i
      _ = K := by simp
  calc (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, g i ≤ (K : ℝ≥0∞)⁻¹ * K := by gcongr
    _ = 1 := ENNReal.inv_mul_cancel (by exact_mod_cast hK0.ne') (ENNReal.natCast_ne_top K)

include hΓ hδ in
/-- **One level: the slot model's level law against the faithful step.** For every `[0,1]`-valued
functional `f` of (index, event list), the slot level (`levelLaw`: uniform index × the lumped slot
law through batch `jx t x`) and the faithful step (uniform index × the algorithm's all-cells law,
event list `evAlg ω x`) give expectations within `∑_a mean₀(a)` of each other. -/
theorem level_coupling (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    {K : ℕ} (hK0 : 0 < K) (f : ℕ × List (Event E) → ℝ≥0∞) (hf : ∀ p, f p ≤ 1) :
    let slotX := Ex (LevelProgram.levelLaw (lumpS Γ Tr τ cap t) K hK0
        (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
      (fun p => f (p.1, evsOf (lumpS Γ Tr τ cap t) p.2))
    let algY := ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, f (i, evAlg Γ Tr τ ω x) ∂(cellLaw Γ cap)
    algY ≤ slotX + c0 Γ Tr τ cap t ∧ slotX ≤ algY + c0 Γ Tr τ cap t := by
  intro slotX algY
  have hX : slotX = Ex (hist (slotLawS (lumpS Γ Tr τ cap t))
      (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
      (fun h => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, f (i, evsOf (lumpS Γ Tr τ cap t) h)) :=
    LevelProgram.Ex_levelLaw _ hK0 _ _
  rw [hX]
  exact list_coupling hΓ hδ hcap ht htx
    (fun l => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, f (i, l)) (fun l => avg_le_one hK0 _ fun i => hf _)

include hΓ hδ in
/-- **The selected forest.** The special case of the pass forest of the chosen index: the machine
side is `selF` (`forest G i` of the slot events, `GuaranteeTransfer.selF`), the faithful side is
`forest G i (evAlg ω x)` (`AlgStepFinal`). -/
theorem forest_coupling {V : Type} [Fintype V] [DecidableEq V] (G : Multigraph V E)
    (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) {K : ℕ} (hK0 : 0 < K)
    (g : ℕ × Finset E → ℝ≥0∞) (hg : ∀ p, g p ≤ 1) :
    let slotX := Ex (LevelProgram.levelLaw (lumpS Γ Tr τ cap t) K hK0
        (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
      (fun p => g (p.1, forest G p.1 (evsOf (lumpS Γ Tr τ cap t) p.2)))
    let algY := ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, g (i, forest G i (evAlg Γ Tr τ ω x))
      ∂(cellLaw Γ cap)
    algY ≤ slotX + c0 Γ Tr τ cap t ∧ slotX ≤ algY + c0 Γ Tr τ cap t :=
  level_coupling hΓ hδ hcap ht htx hK0 (fun p => g (p.1, forest G p.1 p.2)) (fun _ => hg _)

end Lists

/-! ### The machine level against the faithful step -/

section Machine

open ExactMinCut.Model ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section10.LevelProgram
  ExactMinCut.Section10.RecursionProgram ExactMinCut.Section10.DepthProgram

variable {w m : ℕ} [Nonempty (Fin m)]
variable {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {cap : Fin m → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

include hΓ hδ in
/-- **The machine level against the faithful step.** Run the machine level (`levelAll`) on the
lumped schedule `lumpS` at `t ∈ (0, x]`, with the history through batch `jx t x`. For every
`[0,1]`-valued functional `f` of (index, event list), the machine output's expectation (`0` when
the machine output is `none`, i.e. on `Bad ∪ ¬Fits`) and the faithful step's expectation (uniform
index × the algorithm's all-cells law, event list `evAlg ω x`) differ by at most
`P[Bad] + P[¬Fits] + ∑_a c_a t`, in both directions. -/
theorem machine_faithful (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    {K B Ev REC : ℕ} {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, ((lumpS Γ Tr τ cap t).mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) =
      y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) (pos : ℕ) (hw2 : 2 < 2 ^ w)
    (f : ℕ × List (Event (Fin m)) → ℝ≥0∞) (hf : ∀ p, f p ≤ 1) :
    let L := Fintype.card (Fin m) + jx Γ Tr τ t x * Fintype.card (Fin m)
    let r := levelR K B y d L
    let P : ℕ × List ℕ → Prop := fun q => Fits (lumpS Γ Tr τ cap t) Ev REC q.2
    let g : Option (ℕ × List ℕ) → ℝ≥0∞ := fun o =>
      o.elim 0 fun q => f (q.1, evsOf (lumpS Γ Tr τ cap t) q.2)
    let ε := coins (Bad r pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw (lumpS Γ Tr τ cap t) K hK0 L)
        (fun q => ({q | ¬ Fits (lumpS Γ Tr τ cap t) Ev REC q.2} : Set _).indicator 1 q) +
      ENNReal.ofReal (∑ a, cap a * t)
    let algY := ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K, f (i, evAlg Γ Tr τ ω x)
      ∂(cellLaw Γ cap)
    ∫⁻ o, g o ∂(coins.map (gOut r pos (2 ^ w - 2) P)) ≤ algY + ε ∧
      algY ≤ ∫⁻ o, g o ∂(coins.map (gOut r pos (2 ^ w - 2) P)) + ε := by
  intro L r P g ε algY
  obtain ⟨hcl, hr, -⟩ := levelAll_close (w := w) (lumpS Γ Tr τ cap t) (L := L) (Ev := Ev)
    (REC := REC) hy hd hm hK0 hK pos hw2
  have hg1 : ∀ o, g o ≤ 1 := fun o => by cases o <;> simp [g, hf]
  have hgm : Measurable g := measurable_from_top
  obtain ⟨hM1, hM2⟩ := hcl g hgm hg1
  have hR : ∫⁻ o, g o ∂(coins.map (rOut r pos)) =
      Probability.Ex (levelLaw (lumpS Γ Tr τ cap t) K hK0 L)
        (fun q => f (q.1, evsOf (lumpS Γ Tr τ cap t) q.2)) := by
    rw [hr g]
    rfl
  obtain ⟨hL1, hL2⟩ := level_coupling hΓ hδ hcap ht htx hK0 f hf
  have hc := mean0_le (Tr := Tr) (τ := τ) hΓ hδ hcap ht
  set ε1 := coins (Bad r pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw (lumpS Γ Tr τ cap t) K hK0 L)
        (fun q => ({q | ¬ Fits (lumpS Γ Tr τ cap t) Ev REC q.2} : Set _).indicator 1 q)
  rw [hR] at hM1 hM2
  constructor
  · calc ∫⁻ o, g o ∂(coins.map (gOut r pos (2 ^ w - 2) P))
        ≤ Probability.Ex (levelLaw (lumpS Γ Tr τ cap t) K hK0 L)
            (fun q => f (q.1, evsOf (lumpS Γ Tr τ cap t) q.2)) + ε1 := hM1
      _ ≤ algY + c0 Γ Tr τ cap t + ε1 := by gcongr
      _ ≤ algY + ε := by
        simp only [ε]
        rw [add_assoc, add_comm (c0 Γ Tr τ cap t) ε1]
        gcongr
  · calc algY ≤ Probability.Ex (levelLaw (lumpS Γ Tr τ cap t) K hK0 L)
            (fun q => f (q.1, evsOf (lumpS Γ Tr τ cap t) q.2)) + c0 Γ Tr τ cap t := hL1
      _ ≤ ∫⁻ o, g o ∂(coins.map (gOut r pos (2 ^ w - 2) P)) + ε1 + c0 Γ Tr τ cap t := by
        gcongr
      _ ≤ ∫⁻ o, g o ∂(coins.map (gOut r pos (2 ^ w - 2) P)) + ε := by
        simp only [ε]
        rw [add_assoc]
        gcongr

end Machine

end

end ExactMinCut.Section10.MachineFaithful

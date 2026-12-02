import Mathlib
import ExactMinCut.Section09.TZeroLimit

/-!
# The algorithm's law over all cells, and its splitting at every `t₀`

Paper reference: §8.2 (independent Poisson counts on the cells of every edge, the grid accumulating
at `0`; events processed in time order, trees first, edges in a fixed order), §9.1 (the analysis
parameter `t₀` only splits the time axis). This file discharges the hypothesis `hrep` of
`TZero.alg_le_of_slot`.

**The algorithm's law** (`cellLaw Γ cap`): `Measure.infinitePi` over all pairs `(a, p) : E × ℝ` of
independent Poisson counts, the cell of `a` ending at `p` having mean `c_a (p − p')` (`p'` the
previous grid point of `a`) when `p` is a grid point of `a`, and mean `0` otherwise
(`cellMean`). It involves no analysis parameter.

**The algorithm's event list** (`evAlg Γ Tr τ c x`): the times `≤ x` of tree insertions and of
nonempty grid cells, sorted increasingly, each time contributing its tree insertions and then, edge
by edge in slot order, the occurrences of the cell ending there (`evAt`). It is defined from the
counts alone, independently of `t₀`. (When infinitely many cells below `x` are nonempty — a null
event — the occurrence times are dropped.)

**The split at `t`** (`split`): the low counts `(a, i) ↦ c(a, cellPt t a i)` and the slot counts of
the grid schedule's batches above `t` (the count of the cell of the slot's edge ending at the
slot's batch time, `0` if that is not a grid point of the edge).

* `infinitePi_map_sum`: two disjoint blocks of an infinite product are independent;
* `Ex_histQ_pi`: the position-dependent history law is the finite product of its draws;
* **`split_map`**: the all-cells law read through the split at `t` is
  `lowLaw (lowCellMean t) ⊗ ∏ₖ slotQ (gridSchedule t) (|E| + k)`;
* `evAlg_split`, `batches_eq`, **`state_eq`**: on configurations with finitely many nonempty cells
  up to `x`, the algorithm's state at time `x` is `algSt` at batch `jx t x` (the last batch time
  `≤ x`) of the split at `t`, with the low events `lowEvs t` (the time-sorted events of the low
  cells) — identical event lists, not only identical states;
* `ae_occSet_finite`: almost surely only finitely many cells up to `x` are nonempty;
* **`hrep_allCells`**: for every functional `Φ` of the algorithm's state at time `x` and every
  `t ∈ (0, x]`, the algorithm's expectation `∫ Φ(state at x) d(cellLaw)` equals
  `TZero.algExp` at split `t` — this is `hrep`;
* **`alg_le_of_slot_allCells`**: slot-model bounds at every small `t` transfer to the algorithm's
  expectation with no `t₀` error term and no remaining representation hypothesis.

Scope: the quantity transferred is a `[0,1]`-valued functional of the algorithm's state at one
fixed time `x > 0` (the batch-boundary state at `jx t x` on the slot side).
-/

namespace ExactMinCut.Section09.AllCells

open MeasureTheory ProbabilityTheory Finset ExactMinCut.Graph ExactMinCut.Section08
  ExactMinCut.Probability
open scoped NNReal ENNReal

noncomputable section

/-! ### General measure-theoretic lemmas -/

/-- A measure concentrated on a countable set makes every function a.e.-measurable. -/
lemma aemeasurable_of_countable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} {D : Set α} (hD : D.Countable) (hμ : μ Dᶜ = 0) (f : α → ℝ≥0∞) :
    AEMeasurable f μ := by
  refine ⟨D.indicator f, ?_, ?_⟩
  · intro U hU
    rw [Set.indicator_preimage]
    refine MeasurableSet.union ?_ ?_
    · exact (hD.mono Set.inter_subset_right).measurableSet
    · exact ((measurable_zero : Measurable (0 : α → ℝ≥0∞)) hU).diff hD.measurableSet
  · have hae : ∀ᵐ x ∂μ, x ∈ D := by
      rw [ae_iff]; exact hμ
    filter_upwards [hae] with x hx
    rw [Set.indicator_of_mem hx]

/-- **Two disjoint blocks of an infinite product are independent**: the product over `α ⊕ β` maps
to the product of the two block products. -/
lemma infinitePi_map_sum {α β X : Type*} [MeasurableSpace X] (μ : α ⊕ β → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi μ).map (fun x => ((fun a => x (Sum.inl a)), (fun b => x (Sum.inr b)))) =
      (Measure.infinitePi fun a => μ (Sum.inl a)).prod
        (Measure.infinitePi fun b => μ (Sum.inr b)) := by
  have hX : Measurable fun (x : α ⊕ β → X) (a : α) => x (Sum.inl a) := by fun_prop
  have hY : Measurable fun (x : α ⊕ β → X) (b : β) => x (Sum.inr b) := by fun_prop
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply (hX.prodMk hY) (hs.prod ht)]
  have hpre : (fun x : α ⊕ β → X => ((fun a => x (Sum.inl a)), (fun b => x (Sum.inr b)))) ⁻¹'
      (s ×ˢ t) = ((fun (x : α ⊕ β → X) (a : α) => x (Sum.inl a)) ⁻¹' s) ∩
        ((fun (x : α ⊕ β → X) (b : β) => x (Sum.inr b)) ⁻¹' t) := by
    ext x; simp
  rw [hpre]
  -- independence of the two blocks
  have hind : iIndepFun (fun (i : α ⊕ β) (x : α ⊕ β → X) => x i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun _ y => y) (fun _ => measurable_id)
  rw [iIndepFun_iff_iIndep (fun _ => inferInstance)] at hind
  have hle : ∀ i, MeasurableSpace.comap (fun (x : α ⊕ β → X) => x i) inferInstance ≤
      MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have hdisj : Disjoint (Set.range (Sum.inl : α → α ⊕ β)) (Set.range Sum.inr) :=
    Set.disjoint_left.2 fun i hi hj => by
      obtain ⟨a, rfl⟩ := hi; obtain ⟨b, hb⟩ := hj; exact Sum.inr_ne_inl hb
  have hI := indep_iSup_of_disjoint hle hind hdisj
  rw [Indep_iff] at hI
  have hXm : MeasurableSpace.comap (fun (x : α ⊕ β → X) (a : α) => x (Sum.inl a))
      MeasurableSpace.pi ≤ ⨆ i ∈ Set.range (Sum.inl : α → α ⊕ β),
        MeasurableSpace.comap (fun (x : α ⊕ β → X) => x i) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun a => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂ (f := fun i (_ : i ∈ Set.range (Sum.inl : α → α ⊕ β)) =>
      MeasurableSpace.comap (fun (x : α ⊕ β → X) => x i) inferInstance) (Sum.inl a) ⟨a, rfl⟩
  have hYm : MeasurableSpace.comap (fun (x : α ⊕ β → X) (b : β) => x (Sum.inr b))
      MeasurableSpace.pi ≤ ⨆ i ∈ Set.range (Sum.inr : β → α ⊕ β),
        MeasurableSpace.comap (fun (x : α ⊕ β → X) => x i) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun b => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂ (f := fun i (_ : i ∈ Set.range (Sum.inr : β → α ⊕ β)) =>
      MeasurableSpace.comap (fun (x : α ⊕ β → X) => x i) inferInstance) (Sum.inr b) ⟨b, rfl⟩
  rw [hI _ _ (hXm _ ⟨s, hs, rfl⟩) (hYm _ ⟨t, ht, rfl⟩)]
  rw [← Measure.map_apply hX hs, ← Measure.map_apply hY ht,
    Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective,
    Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective]

/-- The Poisson law of mean `0` is the point mass at `0`. -/
lemma poisPMF_zero : poisPMF 0 = PMF.pure 0 := by
  ext n
  cases n with
  | zero => simp [poisPMF_apply, pp]
  | succ n => simp [poisPMF_apply, pp]

/-! ### Position-dependent histories as finite products -/

/-- The history law of independent position-dependent draws, as a sum over tuples. -/
lemma Ex_histQ_tsum (Q : ℕ → PMF ℕ) (n : ℕ) (φ : List ℕ → ℝ≥0∞) :
    Ex (histQ Q n) φ = ∑' s : Fin n → ℕ, (∏ k : Fin n, Q k (s k)) * φ (List.ofFn s) := by
  induction n generalizing φ with
  | zero =>
    rw [tsum_eq_single (fun k : Fin 0 => k.elim0) (fun s hs => (hs (funext fun k => k.elim0)).elim)]
    simp [histQ, hist, Ex_pure]
  | succ n ih =>
    rw [Ex_histQ_succ, ih]
    let e : (Fin n → ℕ) × ℕ ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun s => (Fin.init s, s (Fin.last n))
        left_inv := fun p => by simp
        right_inv := fun s => by simp }
    rw [← e.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun s => ?_
    unfold Ex
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp only [e, Equiv.coe_fn_mk, List.length_ofFn]
    rw [Fin.prod_univ_castSucc, List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
      List.concat_eq_append]
    ring

/-- The same as an integral over the finite product measure. -/
lemma Ex_histQ_pi (Q : ℕ → PMF ℕ) (n : ℕ) (φ : List ℕ → ℝ≥0∞) :
    Ex (histQ Q n) φ =
      ∫⁻ s, φ (List.ofFn s) ∂(Measure.pi fun k : Fin n => (Q k).toMeasure) := by
  rw [Ex_histQ_tsum, lintegral_countable']
  refine tsum_congr fun s => ?_
  have hs : ({s} : Set (Fin n → ℕ)) = Set.univ.pi fun k => {s k} := by
    ext y; simp [funext_iff]
  rw [hs, Measure.pi_pi]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  ring

/-! ### The algorithm's law over all cells -/

section Cells

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

open Classical in
/-- The mean of the cell of edge `a` ending at `p`: `c_a (p − p')` with `p'` the previous grid
point of `a` when `p` is a grid point of `a`, and `0` otherwise. -/
def cellMean (Γ : E → Set ℝ) (cap : E → ℝ) (q : E × ℝ) : ℝ≥0 :=
  if q.2 ∈ Γ q.1 then Real.toNNReal (cap q.1 * (q.2 - LowCell.prevPt (Γ q.1) q.2)) else 0

/-- **The algorithm's randomness**: independent Poisson counts on all cells of all edges, the cell
of `a` ending at `p` with mean `cellMean Γ cap (a, p)`. It does not depend on any analysis
parameter. -/
def cellLaw (Γ : E → Set ℝ) (cap : E → ℝ) : Measure (E × ℝ → ℕ) :=
  Measure.infinitePi fun q => (poisPMF (cellMean Γ cap q)).toMeasure

instance (Γ : E → Set ℝ) (cap : E → ℝ) : IsProbabilityMeasure (cellLaw Γ cap) := by
  unfold cellLaw; infer_instance

variable (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (cap : E → ℝ)

/-- The cells read at split `t` with `nT` slots: the low cells `(a, cellPt t a i)`, then the cell
of slot `|E| + k` (its edge at its batch time). -/
def idx (t : ℝ) (nT : ℕ) : (E × ℕ) ⊕ Fin nT → E × ℝ
  | Sum.inl p => (p.1, LowCell.cellPt Γ t p.1 p.2)
  | Sum.inr k => (slotEdge (Fintype.card E + k),
      batchT Γ Tr τ t (slotBatch (E := E) (Fintype.card E + k)))

open Classical in
/-- Slot counts are read only at grid points of their edge (otherwise `0`). -/
def gate (t : ℝ) (nT : ℕ) : (E × ℕ) ⊕ Fin nT → ℕ → ℕ
  | Sum.inl _ => id
  | Sum.inr k => fun n => if (idx Γ Tr τ t nT (Sum.inr k)).2 ∈ Γ (idx Γ Tr τ t nT (Sum.inr k)).1
      then n else 0

/-- **The split at `t`**: the low counts (as `E → ℕ → ℕ`) and the `nT` slot counts. -/
def split (t : ℝ) (nT : ℕ) (ω : E × ℝ → ℕ) : (E → ℕ → ℕ) × (Fin nT → ℕ) :=
  (Function.curry fun p => gate Γ Tr τ t nT (Sum.inl p) (ω (idx Γ Tr τ t nT (Sum.inl p))),
    fun k => gate Γ Tr τ t nT (Sum.inr k) (ω (idx Γ Tr τ t nT (Sum.inr k))))

variable {Γ Tr τ cap}
variable {δ : ℝ} (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

lemma slotBatch_pos (k : ℕ) : 1 ≤ slotBatch (E := E) (Fintype.card E + k) := by
  unfold slotBatch
  exact (Nat.le_div_iff_mul_le Fintype.card_pos).2 (by omega)

include hΓ hδ in
lemma cellPt_le {t : ℝ} (ht : 0 < t) (a : E) (i : ℕ) : LowCell.cellPt Γ t a i ≤ t :=
  ((LowCell.cellPt_strictAnti hΓ hδ ht a).antitone (Nat.zero_le i)).trans
    (lastPt_spec hΓ hδ ht a ht).2.1

include hΓ hδ in
lemma idx_injective {t : ℝ} (ht : 0 < t) (nT : ℕ) : Function.Injective (idx Γ Tr τ t nT) := by
  have hmono := batchT_strictMono (Tr := Tr) (τ := τ) hΓ hδ ht
  rintro (⟨a, i⟩ | k) (⟨a', i'⟩ | k') h
  · simp only [idx, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [(LowCell.cellPt_strictAnti hΓ hδ ht a).injective h2]
  · simp only [idx, Prod.mk.injEq] at h
    have h1 := cellPt_le hΓ hδ ht a i
    have h2 : t < batchT Γ Tr τ t (slotBatch (E := E) (Fintype.card E + k')) :=
      lt_of_le_of_lt (le_of_eq rfl) (hmono (lt_of_lt_of_le zero_lt_one (slotBatch_pos k')))
    linarith [h.2]
  · simp only [idx, Prod.mk.injEq] at h
    have h1 := cellPt_le hΓ hδ ht a' i'
    have h2 : t < batchT Γ Tr τ t (slotBatch (E := E) (Fintype.card E + k)) :=
      lt_of_le_of_lt (le_of_eq rfl) (hmono (lt_of_lt_of_le zero_lt_one (slotBatch_pos k)))
    linarith [h.2]
  · simp only [idx, Prod.mk.injEq] at h
    obtain ⟨he, hb⟩ := h
    have hb' := hmono.injective hb
    unfold slotEdge at he
    have hm := congrArg Fin.val ((Fintype.equivFin E).symm.injective he)
    simp only at hm
    unfold slotBatch at hb'
    congr 1
    apply Fin.ext
    have := Nat.div_add_mod (Fintype.card E + k) (Fintype.card E)
    have := Nat.div_add_mod (Fintype.card E + k') (Fintype.card E)
    have : Fintype.card E + (k : ℕ) = Fintype.card E + k' := by
      rw [← Nat.div_add_mod (Fintype.card E + k) (Fintype.card E),
        ← Nat.div_add_mod (Fintype.card E + k') (Fintype.card E), hb', hm]
    omega

/-- The target marginals: low cells with the low means, slots with the slot law of the grid
schedule at `t`. -/
def tgt (t : ℝ) (nT : ℕ) : (E × ℕ) ⊕ Fin nT → Measure ℕ :=
  Sum.elim (fun p => (poisPMF (LowCell.lowCellMean Γ t cap p.1 p.2)).toMeasure)
    (fun k => (slotQ (gridSchedule Γ Tr τ t cap) (Fintype.card E + k)).toMeasure)

include hΓ hδ in
/-- **Each read cell has the target law** (after gating). -/
lemma marginal_eq (hcap : ∀ a, 0 ≤ cap a) {t : ℝ} (ht : 0 < t) (nT : ℕ)
    (j : (E × ℕ) ⊕ Fin nT) :
    ((poisPMF (cellMean Γ cap (idx Γ Tr τ t nT j))).toMeasure).map (gate Γ Tr τ t nT j) =
      tgt (Γ := Γ) (Tr := Tr) (τ := τ) (cap := cap) t nT j := by
  rcases j with ⟨a, i⟩ | k
  · simp only [gate, Measure.map_id, tgt]
    congr 2
    simp only [idx, cellMean, LowCell.cellPt_mem hΓ hδ ht a i, ite_true]
    rfl
  · obtain ⟨j, hj⟩ : ∃ j, slotBatch (E := E) (Fintype.card E + k) = j + 1 :=
      ⟨slotBatch (E := E) (Fintype.card E + k) - 1, by have := slotBatch_pos (E := E) k; omega⟩
    set a := slotEdge (E := E) (Fintype.card E + k) with ha
    have hspec := gridSchedule_mean_cell (Tr := Tr) (τ := τ) hΓ hδ ht hcap a j
    have hidx : idx Γ Tr τ t nT (Sum.inr k) = (a, batchT Γ Tr τ t (j + 1)) := by
      simp only [idx, hj, ha]
    simp only [tgt, Sum.elim_inr, slotQ]
    rw [hj]
    by_cases hp : batchT Γ Tr τ t (j + 1) ∈ Γ a
    · have hg : gate Γ Tr τ t nT (Sum.inr k) = id := by
        funext n; simp only [gate, hidx, hp, ite_true, id]
      rw [hg, Measure.map_id]
      congr 2
      obtain ⟨hm, hlpm, hlplt, hlpmax⟩ := hspec.2 hp
      have hpos := batchT_pos (Tr := Tr) (τ := τ) hΓ hδ ht (j + 1)
      have hpv := LowCell.prevPt_spec (hΓ a) hpos
      have hlp : LowCell.prevPt (Γ a) (batchT Γ Tr τ t (j + 1)) = lp Γ Tr τ t a j :=
        le_antisymm (hlpmax _ hpv.1 hpv.2.1) (hpv.2.2 _ hlpm hlplt)
      apply NNReal.eq
      rw [hidx, hm]
      simp only [cellMean, hp, ite_true]
      rw [Real.coe_toNNReal _ (mul_nonneg (hcap a) (by linarith [hpv.2.1])), hlp]
    · have hg : gate Γ Tr τ t nT (Sum.inr k) = fun _ => 0 := by
        funext n; simp only [gate, hidx, hp, ite_false]
      rw [hg, hspec.1 hp]
      have h0 : cellMean Γ cap (idx Γ Tr τ t nT (Sum.inr k)) = 0 := by
        rw [hidx]; simp only [cellMean, hp, ite_false]
      rw [h0, poisPMF_zero, PMF.toMeasure_pure, Measure.map_const]
      simp

include hΓ hδ in
/-- **The splitting at `t`.** The algorithm's law over all cells, read through the split at `t`,
is the product of the low law at `t` and the slot law of the grid schedule at `t`. -/
theorem split_map (hcap : ∀ a, 0 ≤ cap a) {t : ℝ} (ht : 0 < t) (nT : ℕ) :
    (cellLaw Γ cap).map (split Γ Tr τ t nT) =
      (TZero.lowLaw (LowCell.lowCellMean Γ t cap)).prod
        (Measure.pi fun k : Fin nT =>
          (slotQ (gridSchedule Γ Tr τ t cap) (Fintype.card E + k)).toMeasure) := by
  have hcomp : split Γ Tr τ t nT =
      (Prod.map Function.curry id) ∘
        (fun x : (E × ℕ) ⊕ Fin nT → ℕ => ((fun p => x (Sum.inl p)), (fun k => x (Sum.inr k)))) ∘
          (fun (x : (E × ℕ) ⊕ Fin nT → ℕ) j => gate Γ Tr τ t nT j (x j)) ∘
            (fun (ω : E × ℝ → ℕ) j => ω (idx Γ Tr τ t nT j)) := rfl
  have m1 : Measurable fun (ω : E × ℝ → ℕ) (j : (E × ℕ) ⊕ Fin nT) => ω (idx Γ Tr τ t nT j) := by
    fun_prop
  have m2 : Measurable fun (x : (E × ℕ) ⊕ Fin nT → ℕ) j => gate Γ Tr τ t nT j (x j) :=
    measurable_pi_iff.mpr fun j => (measurable_of_countable _).comp (measurable_pi_apply j)
  have m3 : Measurable fun x : (E × ℕ) ⊕ Fin nT → ℕ =>
      ((fun p => x (Sum.inl p)), (fun k => x (Sum.inr k))) := by fun_prop
  have m4 : Measurable (Prod.map (Function.curry : (E × ℕ → ℕ) → E → ℕ → ℕ)
      (id : (Fin nT → ℕ) → Fin nT → ℕ)) :=
    (MeasurableEquiv.curry E ℕ ℕ).measurable.prodMap measurable_id
  rw [hcomp, ← Measure.map_map m4 (m3.comp (m2.comp m1)), ← Measure.map_map m3 (m2.comp m1),
    ← Measure.map_map m2 m1]
  unfold cellLaw
  rw [Measure.map_infinitePi_infinitePi_of_inj (idx_injective hΓ hδ ht nT),
    Measure.infinitePi_map_pi _ (fun j => measurable_of_countable (gate Γ Tr τ t nT j))]
  have hm : (fun j => ((poisPMF (cellMean Γ cap (idx Γ Tr τ t nT j))).toMeasure).map
      (gate Γ Tr τ t nT j)) = tgt (Γ := Γ) (Tr := Tr) (τ := τ) (cap := cap) t nT :=
    funext (marginal_eq hΓ hδ hcap ht nT)
  have : ∀ i, IsProbabilityMeasure (tgt (Γ := Γ) (Tr := Tr) (τ := τ) (cap := cap) t nT i) :=
    fun i => by
      rcases i with _ | _ <;> (simp only [tgt, Sum.elim_inl, Sum.elim_inr]; infer_instance)
  have mc : Measurable (Function.curry : (E × ℕ → ℕ) → E → ℕ → ℕ) :=
    (MeasurableEquiv.curry E ℕ ℕ).measurable
  rw [hm, infinitePi_map_sum, ← Measure.map_prod_map _ _ mc measurable_id, Measure.map_id]
  have hc := Measure.infinitePi_map_curry
    (fun (a : E) (i : ℕ) => (poisPMF (LowCell.lowCellMean Γ t cap a i)).toMeasure)
  rw [MeasurableEquiv.coe_curry] at hc
  simp only [tgt, Sum.elim_inl, Sum.elim_inr]
  rw [hc, Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
  rfl

end Cells

/-! ### Sorting lemmas -/

lemma sort_split (s : Finset ℝ) (t : ℝ) :
    s.sort = (s.filter (· ≤ t)).sort ++ (s.filter (t < ·)).sort := by
  classical
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
  · refine List.pairwise_append.2 ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, ?_⟩
    intro a ha b hb
    rw [Finset.mem_sort, Finset.mem_filter] at ha hb
    exact ha.2.trans hb.2.le
  · refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) ?_ ?_
    · refine List.Nodup.append (Finset.sort_nodup _ _) (Finset.sort_nodup _ _) ?_
      intro a ha hb
      rw [Finset.mem_sort, Finset.mem_filter] at ha hb
      linarith [ha.2, hb.2]
    · rw [List.toFinset_append, Finset.sort_toFinset, Finset.sort_toFinset, Finset.sort_toFinset]
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases le_or_gt p t with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp

lemma flatMap_sort_sub {β : Type*} (B : Finset ℝ) (L : List ℝ) (hL : L.Pairwise (· < ·))
    (hB : ∀ p ∈ B, p ∈ L) (f : ℝ → List β) (hf : ∀ p ∈ L, p ∉ B → f p = []) :
    B.sort.flatMap f = L.flatMap f := by
  classical
  have hsort : B.sort = L.filter (· ∈ B) := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
      ((hL.filter _).imp le_of_lt) ?_
    refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
      ((hL.imp ne_of_lt).filter _) ?_
    rw [Finset.sort_toFinset]
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hp => ⟨hB p hp, hp⟩, fun h => h.2⟩
  rw [hsort]
  have key : ∀ L' : List ℝ, (∀ p ∈ L', p ∉ B → f p = []) →
      (L'.filter (· ∈ B)).flatMap f = L'.flatMap f := by
    intro L' hL'
    induction L' with
    | nil => rfl
    | cons p L ih =>
      have ih' := ih (fun q hq hqB => hL' q (List.mem_cons_of_mem _ hq) hqB)
      by_cases hp : p ∈ B
      · simp [hp, ih']
      · simp [hp, ih', hL' p List.mem_cons_self hp]
  exact key L hf

/-! ### The algorithm's event list (independent of any analysis parameter) -/

section Events

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
variable (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ)

open Classical in
/-- The count of cell `(a, p)` if `p` is a grid point of `a`, else `0`. -/
def cv (c : E × ℝ → ℕ) (a : E) (p : ℝ) : ℕ := if p ∈ Γ a then c (a, p) else 0

/-- The events at time `p`: the initial-tree insertions at `p`, then, edge by edge in slot order,
the occurrences of the cell ending at `p`. -/
def evAt (c : E × ℝ → ℕ) (p : ℝ) : List (Event E) :=
  (Tr.filter fun f => τ f = p).toList.map Event.tree ++
    (List.range (Fintype.card E)).flatMap fun r =>
      List.replicate (cv Γ c (slotEdge r) p) (Event.occ (slotEdge r))

/-- The times `≤ x` of nonempty cells. -/
def occSet (c : E × ℝ → ℕ) (x : ℝ) : Set ℝ := {p | p ≤ x ∧ ∃ a, p ∈ Γ a ∧ c (a, p) ≠ 0}

open Classical in
/-- The event times `≤ x`: tree times and the times of nonempty cells (when finitely many). -/
def times (c : E × ℝ → ℕ) (x : ℝ) : Finset ℝ :=
  (Tr.filter fun f => τ f ≤ x).image τ ∪
    (if h : (occSet Γ c x).Finite then h.toFinset else ∅)

/-- **The algorithm's event list up to time `x`**: the events sorted by time. -/
def evAlg (c : E × ℝ → ℕ) (x : ℝ) : List (Event E) :=
  (times Γ Tr τ c x).sort.flatMap (evAt Γ Tr τ c)

variable {Γ Tr τ}

lemma times_le {c : E × ℝ → ℕ} {x p : ℝ} (hp : p ∈ times Γ Tr τ c x) : p ≤ x := by
  classical
  unfold times at hp
  rcases Finset.mem_union.1 hp with h | h
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
    exact (Finset.mem_filter.1 hf).2
  · split_ifs at h with hfin
    · exact ((Set.Finite.mem_toFinset hfin).1 h).1
    · simp at h

lemma mem_times {c : E × ℝ → ℕ} {x p : ℝ} (hfin : (occSet Γ c x).Finite) :
    p ∈ times Γ Tr τ c x ↔ (∃ f ∈ Tr, τ f ≤ x ∧ τ f = p) ∨ p ∈ occSet Γ c x := by
  classical
  unfold times
  rw [dif_pos' hfin, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
  simp only [Finset.mem_filter]
  constructor
  · rintro (⟨f, ⟨hf, hfx⟩, rfl⟩ | h)
    · exact Or.inl ⟨f, hf, hfx, rfl⟩
    · exact Or.inr h
  · rintro (⟨f, hf, hfx, rfl⟩ | h)
    · exact Or.inl ⟨f, ⟨hf, hfx⟩, rfl⟩
    · exact Or.inr h

lemma evAt_nil {c : E × ℝ → ℕ} {x p : ℝ} (hfin : (occSet Γ c x).Finite) (hpx : p ≤ x)
    (hp : p ∉ times Γ Tr τ c x) : evAt Γ Tr τ c p = [] := by
  classical
  rw [mem_times hfin] at hp
  push Not at hp
  unfold evAt
  rw [List.append_eq_nil_iff]
  constructor
  · rw [List.map_eq_nil_iff, Finset.toList_eq_nil, Finset.filter_eq_empty_iff]
    intro f hf hfp
    exact hp.1 f hf (hfp ▸ hpx) hfp
  · rw [List.flatMap_eq_nil_iff]
    intro r _
    rw [List.replicate_eq_nil_iff]
    unfold cv
    split_ifs with hg
    · by_contra hne
      exact hp.2 ⟨hpx, _, hg, hne⟩
    · rfl

/-- The event list depends only on the counts of grid cells at times `≤ x`. -/
lemma evAlg_congr {c c' : E × ℝ → ℕ} {x : ℝ}
    (h : ∀ a p, p ∈ Γ a → p ≤ x → c (a, p) = c' (a, p)) :
    evAlg Γ Tr τ c x = evAlg Γ Tr τ c' x := by
  have hocc : occSet Γ c x = occSet Γ c' x := by
    ext p
    simp only [occSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hpx, a, ha, hc⟩; exact ⟨hpx, a, ha, (h a p ha hpx) ▸ hc⟩
    · rintro ⟨hpx, a, ha, hc⟩; exact ⟨hpx, a, ha, (h a p ha hpx).symm ▸ hc⟩
  have htimes : times Γ Tr τ c x = times Γ Tr τ c' x := by
    by_cases hfin : (occSet Γ c x).Finite
    · have hfin' : (occSet Γ c' x).Finite := hocc ▸ hfin
      ext p; rw [mem_times hfin, mem_times hfin', hocc]
    · have hfin' : ¬ (occSet Γ c' x).Finite := hocc ▸ hfin
      unfold times; simp only [hfin, hfin', ↓reduceDIte]
  unfold evAlg
  rw [htimes]
  refine List.flatMap_congr fun p hp => ?_
  have hpx := times_le ((Finset.mem_sort _).1 hp)
  unfold evAt cv
  congr 1
  refine List.flatMap_congr fun r _ => ?_
  split_ifs with hg
  · rw [h _ p hg hpx]
  · rfl

end Events

/-! ### Slot events of a list -/

section SlotLists

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

lemma evsFrom_append (S : Schedule E) (k₀ : ℕ) (t1 t2 : List ℕ) :
    evsFrom S k₀ (t1 ++ t2) = evsFrom S k₀ t1 ++ evsFrom S (k₀ + t1.length) t2 := by
  conv_lhs => unfold evsFrom
  rw [List.foldl_append, foldl_slotEvents, foldl_slotEvents]
  simp

lemma evsFrom_range (S : Schedule E) (k₀ n : ℕ) (h : ℕ → ℕ) :
    evsFrom S k₀ ((List.range n).map h) =
      (List.range n).flatMap fun r => slotEvents S (k₀ + r) (h r) := by
  induction n with
  | zero => simp [evsFrom]
  | succ n ih =>
    rw [List.range_succ, List.map_append, evsFrom_append, ih, List.flatMap_append,
      List.length_map, List.length_range]
    congr 1
    simp [evsFrom]

lemma flatMap_first {α : Type*} {n : ℕ} (hn : 0 < n) (T : List α) (R : ℕ → List α) :
    (List.range n).flatMap (fun r => (if r = 0 then T else []) ++ R r) =
      T ++ (List.range n).flatMap R := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.range_succ_eq_map]
  simp [List.flatMap_cons, List.flatMap_map]

lemma ofFn_eq_map_range (n : ℕ) (g : ℕ → ℕ) :
    List.ofFn (fun k : Fin n => g k) = (List.range n).map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

end SlotLists

/-! ### The batches of the grid schedule are the algorithm's event times above `t` -/

section Batches

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

/-- The slot value read by the split: the count of the cell of slot `|E| + k`, if it is a grid
cell. -/
def slotVal (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (t : ℝ) (c : E × ℝ → ℕ) (k : ℕ) : ℕ :=
  cv Γ c (slotEdge (Fintype.card E + k)) (batchT Γ Tr τ t (slotBatch (E := E) (Fintype.card E + k)))

include hΓ hδ in
lemma gridTrees_succ {t : ℝ} (ht : 0 < t) (j : ℕ) :
    gridTrees Γ Tr τ t (j + 1) = (Tr.filter fun f => τ f = batchT Γ Tr τ t (j + 1)).toList := by
  simp only [gridTrees]
  congr 1
  refine Finset.filter_congr fun f hf => ?_
  constructor
  · rintro ⟨h1, h2⟩
    have hq : τ f ∈ Tset Γ Tr τ t :=
      Or.inr ⟨lt_of_le_of_lt (batchT_ge hΓ hδ ht j) h1, Or.inr ⟨f, hf, rfl⟩⟩
    exact le_antisymm h2 (batchT_nogap hΓ hδ ht j hq h1)
  · intro h
    rw [h]
    exact ⟨batchT_lt hΓ hδ ht j, le_rfl⟩

include hΓ hδ in
/-- One batch of slots is the algorithm's events at that batch time. -/
lemma block_eq {t : ℝ} (ht : 0 < t) (c : E × ℝ → ℕ) (j : ℕ) :
    evsFrom (gridSchedule Γ Tr τ t cap) (Fintype.card E + j * Fintype.card E)
        ((List.range (Fintype.card E)).map fun r => slotVal Γ Tr τ t c (j * Fintype.card E + r)) =
      evAt Γ Tr τ c (batchT Γ Tr τ t (j + 1)) := by
  rw [evsFrom_range]
  have hn := Fintype.card_pos (α := E)
  have hslot : ∀ r ∈ List.range (Fintype.card E),
      slotEvents (gridSchedule Γ Tr τ t cap) (Fintype.card E + j * Fintype.card E + r)
          (slotVal Γ Tr τ t c (j * Fintype.card E + r)) =
        (if r = 0 then (gridTrees Γ Tr τ t (j + 1)).map Event.tree else []) ++
          List.replicate (cv Γ c (slotEdge r) (batchT Γ Tr τ t (j + 1))) (Event.occ (slotEdge r)) := by
    intro r hr
    have hr' : r < Fintype.card E := List.mem_range.1 hr
    have hk : Fintype.card E + j * Fintype.card E + r = (j + 1) * Fintype.card E + r := by ring
    have hk' : Fintype.card E + (j * Fintype.card E + r) = (j + 1) * Fintype.card E + r := by ring
    have hmod : ((j + 1) * Fintype.card E + r) % Fintype.card E = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    have hedge : slotEdge (E := E) ((j + 1) * Fintype.card E + r) = slotEdge r := by
      rw [slotEdge_eq (j + 1) r hr', ← slotEdge_eq 0 r hr', zero_mul, zero_add]
    have hbatch := slotBatch_eq (E := E) (j + 1) r hr'
    unfold slotEvents slotVal
    rw [hk, hk', hmod, hedge, hbatch]
    rfl
  rw [List.flatMap_congr hslot, flatMap_first hn]
  unfold evAt
  rw [gridTrees_succ hΓ hδ ht]

include hΓ hδ in
/-- **All batches up to `j`.** -/
lemma batches_eq {t : ℝ} (ht : 0 < t) (c : E × ℝ → ℕ) (j : ℕ) :
    evsFrom (gridSchedule Γ Tr τ t cap) (Fintype.card E)
        ((List.range (j * Fintype.card E)).map (slotVal Γ Tr τ t c)) =
      ((List.range j).map fun i => batchT Γ Tr τ t (i + 1)).flatMap (evAt Γ Tr τ c) := by
  induction j with
  | zero => simp [evsFrom]
  | succ j ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, evsFrom_append, ih, List.length_map,
      List.length_range, List.map_map, List.range_succ, List.map_append, List.flatMap_append]
    congr 1
    rw [show (slotVal Γ Tr τ t c ∘ fun x => j * Fintype.card E + x) =
      fun r => slotVal Γ Tr τ t c (j * Fintype.card E + r) from rfl, block_eq hΓ hδ ht]
    simp

open Classical in
/-- The last batch index whose time is `≤ x`. -/
def jx (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (t x : ℝ) : ℕ :=
  if h : ∃ j, x < batchT Γ Tr τ t (j + 1) then Nat.find h else 0

include hΓ hδ in
lemma jx_spec {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) :
    batchT Γ Tr τ t (jx Γ Tr τ t x) ≤ x ∧ x < batchT Γ Tr τ t (jx Γ Tr τ t x + 1) := by
  classical
  have hex : ∃ j, x < batchT Γ Tr τ t (j + 1) := by
    obtain ⟨j, hj⟩ := batchT_unbounded (Tr := Tr) (τ := τ) hΓ hδ ht x
    exact ⟨j, hj.trans (batchT_lt hΓ hδ ht j)⟩
  have hjx : jx Γ Tr τ t x = Nat.find hex := by unfold jx; rw [dif_pos' hex]
  rw [hjx]
  refine ⟨?_, Nat.find_spec hex⟩
  rcases hm : Nat.find hex with _ | m
  · exact htx
  · have := Nat.find_min hex (show m < Nat.find hex by omega)
    exact not_lt.1 this

include hΓ hδ in
/-- **The algorithm's event list splits at `t`**: the events at times `≤ t`, then the batches of
the grid schedule up to `x`. -/
lemma evAlg_split {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) (c : E × ℝ → ℕ)
    (hfin : (occSet Γ c x).Finite) :
    evAlg Γ Tr τ c x = evAlg Γ Tr τ c t ++
      ((List.range (jx Γ Tr τ t x)).map fun i => batchT Γ Tr τ t (i + 1)).flatMap
        (evAt Γ Tr τ c) := by
  classical
  obtain ⟨hj0, hj1⟩ := jx_spec (Tr := Tr) (τ := τ) hΓ hδ ht htx
  have hmono := batchT_strictMono (Tr := Tr) (τ := τ) hΓ hδ ht
  have hfin_t : (occSet Γ c t).Finite :=
    hfin.subset fun p ⟨hpt, h⟩ => ⟨hpt.trans htx, h⟩
  unfold evAlg
  rw [sort_split _ t, List.flatMap_append]
  congr 1
  · -- the events at times `≤ t`
    congr 2
    ext p
    rw [Finset.mem_filter, mem_times hfin, mem_times hfin_t]
    constructor
    · rintro ⟨h | h, hpt⟩
      · obtain ⟨f, hf, _, rfl⟩ := h; exact Or.inl ⟨f, hf, hpt, rfl⟩
      · exact Or.inr ⟨hpt, h.2⟩
    · rintro (⟨f, hf, hft, rfl⟩ | ⟨hpt, h⟩)
      · exact ⟨Or.inl ⟨f, hf, hft.trans htx, rfl⟩, hft⟩
      · exact ⟨Or.inr ⟨hpt.trans htx, h⟩, hpt⟩
  · -- the events above `t` are the batches `1, …, jx`
    refine flatMap_sort_sub _ _ ?_ ?_ _ ?_
    · exact (List.pairwise_lt_range).map _ fun a b hab => hmono (by omega)
    · intro p hp
      rw [Finset.mem_filter, mem_times hfin] at hp
      obtain ⟨hp, htp⟩ := hp
      have hpx : p ≤ x := by
        rcases hp with ⟨f, _, hfx, rfl⟩ | h
        · exact hfx
        · exact h.1
      have hT : p ∈ Tset Γ Tr τ t := by
        rcases hp with ⟨f, hf, _, rfl⟩ | ⟨_, a, ha, _⟩
        · exact Or.inr ⟨htp, Or.inr ⟨f, hf, rfl⟩⟩
        · exact Or.inr ⟨htp, Or.inl ⟨a, ha⟩⟩
      obtain ⟨j', rfl⟩ := batchT_surj hΓ hδ ht hT
      rcases j' with _ | i
      · exact absurd htp (lt_irrefl _)
      · have hi : i < jx Γ Tr τ t x := by
          by_contra hcon
          have := hmono.monotone (show jx Γ Tr τ t x + 1 ≤ i + 1 by omega)
          linarith
        exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    · intro p hp hpB
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      have hi' := List.mem_range.1 hi
      have hpx : batchT Γ Tr τ t (i + 1) ≤ x :=
        (hmono.monotone (show i + 1 ≤ jx Γ Tr τ t x by omega)).trans hj0
      have htp : t < batchT Γ Tr τ t (i + 1) := hmono (Nat.succ_pos i)
      refine evAt_nil hfin hpx fun hmem => hpB ?_
      exact Finset.mem_filter.2 ⟨hmem, htp⟩

end Batches

/-! ### The low events and the batch-boundary state -/

section State

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

open Classical in
/-- The cell counts reconstructed from the low counts at split `t`. -/
def liftL (Γ : E → Set ℝ) (t : ℝ) (ωL : E → ℕ → ℕ) (q : E × ℝ) : ℕ :=
  if h : ∃ i, LowCell.cellPt Γ t q.1 i = q.2 then ωL q.1 h.choose else 0

/-- **The algorithm's events at times `≤ t`, from the low counts**: the time-sorted event list of
the low cells. -/
def lowEvs (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (t : ℝ) (ωL : E → ℕ → ℕ) :
    List (Event E) :=
  evAlg Γ Tr τ (liftL Γ t ωL) t

include hΓ hδ in
lemma lowEvs_split {t : ℝ} (ht : 0 < t) (nT : ℕ) (ω : E × ℝ → ℕ) :
    lowEvs Γ Tr τ t (split Γ Tr τ t nT ω).1 = evAlg Γ Tr τ ω t := by
  unfold lowEvs
  refine evAlg_congr fun a p hp hpt => ?_
  have hex : ∃ i, LowCell.cellPt Γ t a i = p := LowCell.cellPt_cover hΓ hδ ht a hp hpt
  classical
  simp only [liftL]
  rw [dif_pos' hex]
  have := hex.choose_spec
  simp only [split, Function.curry_apply, gate, idx, id]
  rw [this]

include hΓ hδ in
/-- **The batch-boundary state is the algorithm's state.** On configurations with finitely many
nonempty cells up to `x`, the algorithm's state at time `x` is the state at the end of batch
`jx t x` of the split at `t`. -/
theorem state_eq (G : Multigraph V E) (K : ℕ) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (ω : E × ℝ → ℕ) (hfin : (occSet Γ ω x).Finite) :
    runEvents G K PState.empty (evAlg Γ Tr τ ω x) =
      algSt G K (gridSchedule Γ Tr τ t cap) 0
        (fun _ => lowEvs Γ Tr τ t (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1)
        (List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2) (jx Γ Tr τ t x) := by
  unfold algSt
  rw [lowEvs_split hΓ hδ ht, List.drop_zero]
  have hslots : List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2 =
      (List.range (jx Γ Tr τ t x * Fintype.card E)).map (slotVal Γ Tr τ t ω) := by
    rw [← ofFn_eq_map_range]
    rfl
  have hl : ((List.range (jx Γ Tr τ t x * Fintype.card E)).map
      (slotVal Γ Tr τ t ω)).length ≤ jx Γ Tr τ t x * Fintype.card E := by simp
  rw [hslots, List.take_of_length_le hl, batches_eq (cap := cap) hΓ hδ ht,
    ← evAlg_split hΓ hδ ht htx ω hfin]

end State

/-! ### Finitely many nonempty cells -/

section Finite

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

/-- Low configurations with finitely many nonzero counts. -/
def FinSupp : Set (E → ℕ → ℕ) := {ωL | ∃ N, ∀ a i, N ≤ i → ωL a i = 0}

lemma finSupp_countable : (FinSupp : Set (E → ℕ → ℕ)).Countable := by
  have hsub : (FinSupp : Set (E → ℕ → ℕ)) ⊆ ⋃ N : ℕ, Set.range
      (fun (v : E → Fin N → ℕ) (a : E) (i : ℕ) => if h : i < N then v a ⟨i, h⟩ else 0) := by
    rintro ωL ⟨N, hN⟩
    refine Set.mem_iUnion.2 ⟨N, fun a i => ωL a i, ?_⟩
    funext a i
    show (if h : i < N then ωL a i else 0) = ωL a i
    split_ifs with h
    · rfl
    · exact (hN a i (not_lt.1 h)).symm
  exact (Set.countable_iUnion fun N => Set.countable_range _).mono hsub

lemma eventually_zero_of_total_ne_top {x : ℕ → ℕ} (h : LowCell.total x ≠ ⊤) :
    ∃ N, ∀ i, N ≤ i → x i = 0 := by
  have h' : (∑' i, ((x i : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := by
    simp only [ENNReal.coe_natCast]
    exact h
  have hs : Summable (fun i => (x i : ℝ≥0)) := ENNReal.tsum_coe_ne_top_iff_summable.1 h'
  have ht : Filter.Tendsto (fun i => (x i : ℝ≥0)) Filter.atTop (nhds 0) :=
    NNReal.tendsto_atTop_zero_of_summable hs
  have hev : ∀ᶠ i in Filter.atTop, (x i : ℝ≥0) < 1 := (tendsto_order.1 ht).2 1 one_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, fun i hi => ?_⟩
  have h1 : (x i : ℝ≥0) < 1 := hN i hi
  have h2 : x i < 1 := by exact_mod_cast h1
  omega

variable {Γ : E → Set ℝ} {cap : E → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

include hΓ hδ in
/-- **The low law is concentrated on finitely supported configurations.** -/
lemma lowLaw_finSupp_compl (hcap : ∀ a, 0 ≤ cap a) {t : ℝ} (ht : 0 < t) :
    TZero.lowLaw (LowCell.lowCellMean Γ t cap) (FinSuppᶜ) = 0 := by
  have hsub : (FinSuppᶜ : Set (E → ℕ → ℕ)) ⊆
      ⋃ a, (fun ωL : E → ℕ → ℕ => ωL a) ⁻¹' {x | LowCell.total x = ⊤} := by
    intro ωL hωL
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists] at hcon
    apply hωL
    choose N hN using fun a => eventually_zero_of_total_ne_top (hcon a)
    refine ⟨Finset.univ.sup N, fun a i hi => hN a i ?_⟩
    exact le_trans (Finset.le_sup (Finset.mem_univ a)) hi
  refine measure_mono_null hsub (measure_iUnion_null fun a => ?_)
  unfold TZero.lowLaw
  exact Measure.pi_eval_preimage_null _
    (LowCell.low_total_finite hΓ hδ ht a (hcap a))

end Finite

/-! ### The representation at every split, and the limit -/

section Main

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

lemma measurable_split (t : ℝ) (nT : ℕ) : Measurable (split Γ Tr τ t nT) := by
  have hcomp : split Γ Tr τ t nT =
      (Prod.map Function.curry id) ∘
        (fun x : (E × ℕ) ⊕ Fin nT → ℕ => ((fun p => x (Sum.inl p)), (fun k => x (Sum.inr k)))) ∘
          (fun (x : (E × ℕ) ⊕ Fin nT → ℕ) j => gate Γ Tr τ t nT j (x j)) ∘
            (fun (ω : E × ℝ → ℕ) j => ω (idx Γ Tr τ t nT j)) := rfl
  have m1 : Measurable fun (ω : E × ℝ → ℕ) (j : (E × ℕ) ⊕ Fin nT) => ω (idx Γ Tr τ t nT j) := by
    fun_prop
  have m2 : Measurable fun (x : (E × ℕ) ⊕ Fin nT → ℕ) j => gate Γ Tr τ t nT j (x j) :=
    measurable_pi_iff.mpr fun j => (measurable_of_countable _).comp (measurable_pi_apply j)
  have m3 : Measurable fun x : (E × ℕ) ⊕ Fin nT → ℕ =>
      ((fun p => x (Sum.inl p)), (fun k => x (Sum.inr k))) := by fun_prop
  have m4 : Measurable (Prod.map (Function.curry : (E × ℕ → ℕ) → E → ℕ → ℕ)
      (id : (Fin nT → ℕ) → Fin nT → ℕ)) :=
    (MeasurableEquiv.curry E ℕ ℕ).measurable.prodMap measurable_id
  rw [hcomp]
  exact m4.comp (m3.comp (m2.comp m1))

include hΓ hδ in
/-- **Almost surely finitely many nonempty cells up to `x`.** -/
lemma ae_occSet_finite (hcap : ∀ a, 0 ≤ cap a) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ω ∂(cellLaw Γ cap), (occSet Γ ω x).Finite := by
  have hnull : cellLaw Γ cap (split Γ (∅ : Finset E) (fun _ => (0 : ℝ)) x 0 ⁻¹'
      (FinSuppᶜ ×ˢ Set.univ)) = 0 := by
    rw [← Measure.map_apply (measurable_split x 0)
      ((finSupp_countable.measurableSet).compl.prod MeasurableSet.univ),
      split_map hΓ hδ hcap hx 0, Measure.prod_prod, lowLaw_finSupp_compl hΓ hδ hcap hx, zero_mul]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hnull
  simp only [Set.mem_ofPred_eq] at hω
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true]
  rintro ⟨N, hN⟩
  apply hω
  refine (Set.finite_iUnion fun a => (Set.finite_lt_nat N).image
    (fun i => LowCell.cellPt Γ x a i)).subset ?_
  rintro p ⟨hpx, a, hpa, hne⟩
  obtain ⟨i, rfl⟩ := LowCell.cellPt_cover hΓ hδ hx a hpa hpx
  refine Set.mem_iUnion.2 ⟨a, i, ?_, rfl⟩
  by_contra hi
  apply hne
  have := hN a i (not_lt.1 hi)
  simpa [split, gate, idx] using this

include hΓ hδ in
/-- **The algorithm's law is represented at every split `t ∈ (0, x]`** (`hrep` of
`TZero.alg_le_of_slot`): the expectation, under the all-cells law, of any functional of the
algorithm's state at time `x` equals `TZero.algExp` at split `t`, with the genuine low cells, the
time-sorted low events, the slots of the batches up to `x`, and the state at batch `jx t x`. -/
theorem hrep_allCells (G : Multigraph V E) (K : ℕ) (hcap : ∀ a, 0 ≤ cap a) {x : ℝ}
    (Φ : PState E → ℝ≥0∞) {t : ℝ} (ht : 0 < t) (htx : t ≤ x) :
    ∫⁻ ω, Φ (runEvents G K PState.empty (evAlg Γ Tr τ ω x)) ∂(cellLaw Γ cap) =
      TZero.algExp G K (gridSchedule Γ Tr τ t cap) (LowCell.lowCellMean Γ t cap)
        (lowEvs Γ Tr τ t) (jx Γ Tr τ t x * Fintype.card E)
        (fun s => Φ (s (jx Γ Tr τ t x))) := by
  set nT := jx Γ Tr τ t x * Fintype.card E with hnT
  set S := gridSchedule Γ Tr τ t cap with hS
  set gfun : (E → ℕ → ℕ) × (Fin nT → ℕ) → ℝ≥0∞ := fun z =>
    Φ (algSt G K S 0 (fun _ => lowEvs Γ Tr τ t z.1) (List.ofFn z.2) (jx Γ Tr τ t x)) with hg
  have hae : (fun ω => Φ (runEvents G K PState.empty (evAlg Γ Tr τ ω x))) =ᵐ[cellLaw Γ cap]
      fun ω => gfun (split Γ Tr τ t nT ω) := by
    filter_upwards [ae_occSet_finite hΓ hδ hcap (lt_of_lt_of_le ht htx)]
      with ω hω
    simp only [hg]
    rw [state_eq hΓ hδ G K ht htx ω hω]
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
  unfold TZero.algExp
  refine lintegral_congr fun ωL => ?_
  rw [Ex_histQ_pi]

/-- The algorithm's expectation of a functional of its state at time `x`. -/
def algX (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (cap : E → ℝ) (G : Multigraph V E) (K : ℕ)
    (x : ℝ) (Φ : PState E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, Φ (runEvents G K PState.empty (evAlg Γ Tr τ ω x)) ∂(cellLaw Γ cap)

include hΓ hδ in
/-- The low events of the all-zero low configuration are the tree insertions at times `≤ t`. -/
lemma lowEvs_zero {t : ℝ} (ωL : E → ℕ → ℕ) (hω : ωL ∈ TZero.LowZero) :
    ∃ tl : List E, lowEvs Γ Tr τ t ωL = tl.map Event.tree ∧
      tl.toFinset = ((gridSchedule Γ Tr τ t cap).trees 0).toFinset := by
  classical
  have hlift : liftL Γ t ωL = fun _ => 0 := by
    funext q
    simp only [liftL]
    split_ifs with h
    · exact hω _ _
    · rfl
  have hocc : occSet Γ (fun _ : E × ℝ => (0 : ℕ)) t = ∅ := by
    ext p; simp [occSet]
  have hfin : (occSet Γ (fun _ : E × ℝ => (0 : ℕ)) t).Finite := by rw [hocc]; exact Set.finite_empty
  refine ⟨(times Γ Tr τ (fun _ => 0) t).sort.flatMap
    (fun p => (Tr.filter fun f => τ f = p).toList), ?_, ?_⟩
  · unfold lowEvs evAlg
    rw [hlift, List.map_flatMap]
    refine List.flatMap_congr fun p _ => ?_
    simp [evAt, cv]
  · ext f
    simp only [List.mem_toFinset, List.mem_flatMap, Finset.mem_sort, Finset.mem_toList,
      Finset.mem_filter, gridSchedule, gridTrees]
    constructor
    · rintro ⟨p, hp, hf, hfp⟩
      rw [mem_times hfin, hocc] at hp
      rcases hp with ⟨g, _, hgt, rfl⟩ | hp
      · exact ⟨hf, by rw [hfp]; exact hgt⟩
      · exact absurd hp (Set.notMem_empty _)
    · rintro ⟨hf, hft⟩
      exact ⟨τ f, (mem_times hfin).2 (Or.inl ⟨f, hf, hft, rfl⟩), hf, rfl⟩

include hΓ hδ in
/-- **Slot-model bounds transfer to the algorithm, with no `t₀` error and no representation
hypothesis.** Let `Φ` be a `[0,1]`-valued functional of the algorithm's state at time `x > 0`.
If for every `t ∈ (0, ε]` (`ε ≤ x`) the slot model of the grid schedule at `t` bounds the
expectation of `Φ` of its state at batch `jx t x` (the last batch time `≤ x`) by `β`, then the
algorithm's expectation of `Φ` is at most `β`. -/
theorem alg_le_of_slot_allCells (G : Multigraph V E) (K : ℕ) (hcap : ∀ a, 0 ≤ cap a)
    {x : ℝ} (Φ : PState E → ℝ≥0∞) (hΦ : ∀ s, Φ s ≤ 1) {ε : ℝ} (hε : 0 < ε) (hεx : ε ≤ x)
    (β : ℝ≥0∞)
    (hslot : ∀ t, 0 < t → t ≤ ε →
      Ex (hist (slotLawS (gridSchedule Γ Tr τ t cap))
          (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
        (fun h => Φ (slotSt G K (gridSchedule Γ Tr τ t cap) h (jx Γ Tr τ t x))) ≤ β) :
    algX Γ Tr τ cap G K x Φ ≤ β :=
  TZero.alg_le_of_slot G K hΓ hδ hcap hε (algX Γ Tr τ cap G K x Φ) β
    (fun t => lowEvs Γ Tr τ t) (fun t => jx Γ Tr τ t x * Fintype.card E)
    (fun t s => Φ (s (jx Γ Tr τ t x))) (fun _ _ => hΦ _)
    (fun _ _ ωL hω => lowEvs_zero (cap := cap) hΓ hδ ωL hω)
    (fun _ ht htε => hrep_allCells hΓ hδ G K hcap Φ ht (htε.trans hεx)) hslot

end Main

end

end ExactMinCut.Section09.AllCells

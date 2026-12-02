import Mathlib
import ExactMinCut.MainTheoremStopExact

/-!
# The selected prefix: slot model against the algorithm, as lists

`MainTheoremStop.selStA_eq_seq` identifies the algorithm's *selected state* with the slot model's
state at its first meeting batch. The selected forest depends on the event list itself, so this file
lifts the identity to the **selected event lists**.

* `selPre`: the slot-side selection read from a first-batch event list `a` and the later slots `l`:
  `a` followed by the events of batches `1, …, b*`, where `b*` is the first batch `≤ M` whose
  boundary state meets the component bound.
* `slot_sel_eq`: for a history `h0 ++ l` (`|h0| = |E|`), the slot model's selected prefix
  `evsOf S (h.take ((bselS … h + 1)|E|))` is `selPre (evsOf S h0) l` — for every first batch `h0`.
* `alg_sel_eq` (**goal 1, list form**): on configurations with finitely many occupied cells up to
  `x`, no occupied low cell at the split `t`, and no initial tree at a time `≤ t`, the algorithm's
  selected list `selListL lst … ω x` (any tie-break `lst`) equals `selPre [] l` for the split slots
  `l`; `alg_sel_eq_slot` writes this as the slot model's selected prefix of the lumped history
  `replicate |E| 0 ++ l`, and `forest_sel_eq` gives the pass forests. `selListAll_sel_eq` transfers
  it to the uncapped selection `StopExact.selListAll` when the bound is met by `x`.
* `sel_couplingL` (**goal 2**): for every `[0,1]`-valued functional `Ψ` of the selected list,
  the algorithm's and the lumped slot model's expectations differ by at most
  `c0 ≤ ∑_a c_a t` (in both directions). `sel_level_couplingL`: the same with a uniform index
  (`levelLaw`), i.e. for functionals of `(i, selected list)`, in particular `(i, forest G i ·)`.
* `machine_stop_close` (**goal 3, interface form**): any machine output law that is within `ε` of the
  slot level law with stopping (for these functionals) is within `ε + ∑_a c_a t` of the faithful
  stop-exact step.

**Not done.** The concrete machine program combining `LevelStopLoop.stopLoop` with the recording
pass and contraction is not composed, so goal (3) is stated with the machine bound `hmach` as a
hypothesis (it is the analogue of `DepthProgram.levelAll_close` for the stopping level).
-/

namespace ExactMinCut.Section10.StopIdentity

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Section09.TZero
  ExactMinCut.Section10.MachineFaithful ExactMinCut.Probability ExactMinCut.StopMain
open scoped ENNReal NNReal

noncomputable section

/-! ### The slot-side selection -/

section Pre

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- The selection read from the first batch's events `a` and the later slots `l`. -/
def selPre (S : Schedule E) (G : Multigraph V E) (K : ℕ) (qc : ℝ) (M : ℕ) (a : List (Event E))
    (l : List ℕ) : List (Event E) :=
  a ++ evsFrom S (Fintype.card E) (l.take (firstB (fun b => Meet G K qc
    (runEvents G K PState.empty (a ++ evsFrom S (Fintype.card E) (l.take (b * Fintype.card E)))))
      M * Fintype.card E))

lemma take_app (h0 l : List ℕ) (h : h0.length = Fintype.card E) (b : ℕ) :
    (h0 ++ l).take ((b + 1) * Fintype.card E) = h0 ++ l.take (b * Fintype.card E) := by
  rw [List.take_append, h, List.take_of_length_le (by rw [h]; nlinarith)]
  congr 2
  rw [Nat.succ_mul, Nat.add_sub_cancel]

/-- **The slot model's selected prefix**, for any first batch. -/
lemma slot_sel_eq (S S' : Schedule E)
    (hS : ∀ l, evsFrom S (Fintype.card E) l = evsFrom S' (Fintype.card E) l)
    (G : Multigraph V E) (K : ℕ) (qc : ℝ) (M : ℕ) (h0 l : List ℕ)
    (h : h0.length = Fintype.card E) :
    evsOf S ((h0 ++ l).take ((bselS G K qc S M (h0 ++ l) + 1) * Fintype.card E)) =
      selPre S' G K qc M (evsOf S h0) l := by
  have hpre : ∀ b, evsOf S ((h0 ++ l).take ((b + 1) * Fintype.card E)) =
      evsOf S h0 ++ evsFrom S' (Fintype.card E) (l.take (b * Fintype.card E)) := by
    intro b
    rw [take_app h0 l h b, evsOf_append, h, hS]
  have hb : bselS G K qc S M (h0 ++ l) = firstB (fun b => Meet G K qc
      (runEvents G K PState.empty (evsOf S h0 ++
        evsFrom S' (Fintype.card E) (l.take (b * Fintype.card E))))) M := by
    unfold bselS
    simp only [stOf_eq_run, hpre]
  rw [hpre]
  unfold selPre
  rw [hb]

end Pre

/-! ### The algorithm's selected list -/

section Alg

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

lemma times_zero_empty {t : ℝ} (hτ : ∀ f ∈ Tr, t < τ f) :
    times Γ Tr τ (fun _ => 0) t = ∅ := by
  have hfin : (occSet Γ (fun _ : E × ℝ => (0 : ℕ)) t).Finite := by
    have : occSet Γ (fun _ : E × ℝ => (0 : ℕ)) t = ∅ := by
      ext p; simp [occSet]
    rw [this]; exact Set.finite_empty
  ext p
  rw [mem_times hfin]
  simp only [Finset.notMem_empty, iff_false, not_or, not_exists, not_and]
  refine ⟨fun f hf hfp _ => absurd (hτ f hf) (not_lt.2 hfp), ?_⟩
  simp [occSet]

lemma zeroTreesL_nil {t : ℝ} (hτ : ∀ f ∈ Tr, t < τ f) : zeroTreesL lst Γ Tr τ t = [] := by
  unfold zeroTreesL
  rw [times_zero_empty hτ]
  simp

include hΓ hδ in
/-- With empty low cells and no initial tree before `t`, the event list through `t` is empty. -/
lemma evAlgL_t_nil {t : ℝ} (ht : 0 < t) (hτ : ∀ f ∈ Tr, t < τ f) (nT : ℕ) (ω : E × ℝ → ℕ)
    (hZ : (split Γ Tr τ t nT ω).1 ∈ LowZero) : evAlgL lst Γ Tr τ ω t = [] := by
  rw [← lowEvsL_split hΓ hδ ht nT ω, lowEvsL_of_zero t _ hZ, zeroTreesL_nil hτ]
  rfl

include hlst hΓ hδ in
/-- **The selection identity, list form (any tie-break).** -/
theorem alg_sel_eq (G : Multigraph V E) (K : ℕ) (qc : ℝ) {t x : ℝ} (ht : 0 < t)
    (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f) (ω : E × ℝ → ℕ) (hfin : (occSet Γ ω x).Finite)
    (hZ : (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1 ∈ LowZero) :
    selListL lst G K qc Γ Tr τ ω x =
      selPre (gridScheduleL lst Γ Tr τ t cap) G K qc (jx Γ Tr τ t x) []
        (List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2) := by
  set M := jx Γ Tr τ t x with hM
  set nT := M * Fintype.card E with hnT
  set S' := gridScheduleL lst Γ Tr τ t cap with hS'
  set L := List.ofFn (split Γ Tr τ t nT ω).2 with hL
  set P : List (Event E) → Prop := fun l => Meet G K qc (runEvents G K PState.empty l) with hP
  set st : ℝ → List (Event E) := fun p => evAlgL lst Γ Tr τ ω p with hst
  set s : ℕ → List (Event E) := fun j => evsFrom S' (Fintype.card E) (L.take (j * Fintype.card E))
    with hs
  set bl : ℕ → List (Event E) := fun j =>
    ((List.range j).map fun i => batchT Γ Tr τ t (i + 1)).flatMap (evAtL lst Γ Tr τ ω) with hbl
  have hsj : ∀ j, j ≤ M → s j = bl j := by
    intro j hj
    simp only [hs, hbl, hL]
    rw [ofFn_split, ← List.map_take, List.take_range, min_eq_left (Nat.mul_le_mul_right _ hj)]
    exact batches_eqL (cap := cap) hΓ hδ ht ω j
  have hnil : evAlgL lst Γ Tr τ ω t = [] := evAlgL_t_nil hΓ hδ ht hτ nT ω hZ
  have hfin_p : ∀ p, p ≤ x → (occSet Γ ω p).Finite := fun p hp =>
    hfin.subset fun q hq => ⟨hq.1.trans hp, hq.2⟩
  have hstp : ∀ p, t ≤ p → p ≤ x → st p = s (jx Γ Tr τ t p) := by
    intro p htp hpx
    simp only [hst]
    rw [evAlgL_split hlst hΓ hδ ht htp ω (hfin_p p hpx), hnil, List.nil_append,
      hsj _ (jx_mono hΓ hδ ht htp hpx)]
  have hnil0 := evAlg_t_nil hΓ hδ ht hτ _ ω hZ
  have hgt : ∀ p ∈ times Γ Tr τ ω x, t < p := by
    intro p hp
    rcases (mem_times hfin).1 hp with ⟨f, hf, -, rfl⟩ | hocc
    · exact hτ f hf
    · by_contra hle
      push Not at hle
      obtain ⟨-, a, ha, hc⟩ := hocc
      have hpt : p ∈ times Γ Tr τ ω t := (mem_times (hfin_p t htx)).2 (Or.inr ⟨hle, a, ha, hc⟩)
      exact evAlg_ne_nil hpt (evAt_ne_nil_of_occ ha hc) hnil0
  have hfilt : meetT G K qc Γ Tr τ ω x = (times Γ Tr τ ω x).filter fun p => P (st p) := by
    unfold meetT
    refine Finset.filter_congr fun p _ => ?_
    simp only [hP, hst, stAt]
    rw [TieMain.run_evAlgL hlst G K Γ Tr τ ω p PState.empty]
  have key := sel_abstract P [] (times Γ Tr τ ω x) st s (jx Γ Tr τ t) (batchT Γ Tr τ t) x M
    (by simp [hs, evsFrom]) (by rw [hstp x htx le_rfl]) ?_ ?_ ?_
  · unfold selListL selPre
    rw [hfilt, List.nil_append]
    exact key
  · intro p hp
    exact ⟨hstp p (hgt p hp).le (times_le hp), jx_mono hΓ hδ ht (hgt p hp).le (times_le hp)⟩
  · intro b hb1 hbM hne
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hev : evAtL lst Γ Tr τ ω (batchT Γ Tr τ t (b' + 1)) ≠ [] := by
      intro hnil'
      apply hne
      rw [hsj _ hbM, hsj _ (by omega), Nat.add_sub_cancel]
      simp only [hbl]
      rw [List.range_succ, List.map_append, List.flatMap_append]
      simp [hnil']
    have hbx : batchT Γ Tr τ t (b' + 1) ≤ x :=
      ((batchT_strictMono (Tr := Tr) (τ := τ) hΓ hδ ht).monotone hbM).trans
        (jx_spec (Tr := Tr) (τ := τ) hΓ hδ ht htx).1
    refine ⟨?_, jx_batchT hΓ hδ ht _⟩
    by_contra hn
    exact hev (evAtL_nil hlst hfin hbx hn)
  · intro p hp q _ hpq
    exact jx_mono hΓ hδ ht (hgt p hp).le hpq

include hlst hΓ hδ in
/-- **Goal 1, slot form.** On the good configurations the algorithm's selected list is the lumped
slot model's selected prefix of the history `replicate |E| 0 ++ l`. -/
theorem alg_sel_eq_slot (G : Multigraph V E) (K : ℕ) (qc : ℝ) {t x : ℝ} (ht : 0 < t)
    (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f) (ω : E × ℝ → ℕ) (hfin : (occSet Γ ω x).Finite)
    (hZ : (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1 ∈ LowZero) :
    let h := List.replicate (Fintype.card E) 0 ++
      List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2
    selListL lst G K qc Γ Tr τ ω x =
      evsOf (lumpSL lst Γ Tr τ cap t)
        (h.take ((bselS G K qc (lumpSL lst Γ Tr τ cap t) (jx Γ Tr τ t x) h + 1) *
          Fintype.card E)) := by
  intro h
  rw [slot_sel_eq (lumpSL lst Γ Tr τ cap t) (gridScheduleL lst Γ Tr τ t cap)
    (fun l => evsFrom_lumpSL t l le_rfl) G K qc _ _ _ (List.length_replicate),
    alg_sel_eq hlst hΓ hδ G K qc ht htx hτ ω hfin hZ]
  have h0 : evsOf (lumpSL lst Γ Tr τ cap t) (List.replicate (Fintype.card E) 0) = [] := by
    have := evsOf_lumpSL_zero (lst := lst) (Γ := Γ) (Tr := Tr) (τ := τ) (cap := cap) t []
    rw [List.append_nil, zeroTreesL_nil hτ] at this
    rw [this]
    simp [evsFrom]
  rw [h0]

include hlst hΓ hδ in
/-- **Goal 1, forest form.** -/
theorem forest_sel_eq (G : Multigraph V E) (K : ℕ) (qc : ℝ) {t x : ℝ} (ht : 0 < t)
    (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f) (ω : E × ℝ → ℕ) (hfin : (occSet Γ ω x).Finite)
    (hZ : (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1 ∈ LowZero) (i : ℕ) :
    let h := List.replicate (Fintype.card E) 0 ++
      List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2
    forest G i (selListL lst G K qc Γ Tr τ ω x) =
      forest G i (evsOf (lumpSL lst Γ Tr τ cap t)
        (h.take ((bselS G K qc (lumpSL lst Γ Tr τ cap t) (jx Γ Tr τ t x) h + 1) *
          Fintype.card E))) := by
  intro h
  rw [alg_sel_eq_slot hlst hΓ hδ G K qc ht htx hτ ω hfin hZ]

include hlst hΓ hδ in
/-- **Goal 1 for the uncapped selection** `StopExact.selListAll`, when the bound is met by `x`. -/
theorem selListAll_sel_eq (G : Multigraph V E) (K : ℕ) (qc : ℝ) {t x : ℝ} (ht : 0 < t)
    (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f) (ω : E × ℝ → ℕ)
    (hf : ∀ n : ℕ, (occSet Γ ω ((n : ℝ) + 1)).Finite) (hfin : (occSet Γ ω x).Finite)
    (hZ : (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1 ∈ LowZero)
    (hor : Meet G K qc PState.empty ∨ (meetT G K qc Γ Tr τ ω x).Nonempty) :
    StopExact.selListAll lst G K qc Γ Tr τ ω =
      selPre (gridScheduleL lst Γ Tr τ t cap) G K qc (jx Γ Tr τ t x) []
        (List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2) := by
  rw [StopExact.selListAll_eq_selListL G K qc hf hor,
    alg_sel_eq hlst hΓ hδ G K qc ht htx hτ ω hfin hZ]

/-! ### The coupling for functionals of the selected list -/

include hΓ hδ in
/-- Integrals of functionals of the split, as an outer integral over the low cells. -/
lemma int_split (hcap : ∀ a, 0 ≤ cap a) {t : ℝ} (ht : 0 < t) (nT : ℕ)
    (φ : (E → ℕ → ℕ) → List ℕ → ℝ≥0∞) :
    ∫⁻ ω, φ (split Γ Tr τ t nT ω).1 (List.ofFn (split Γ Tr τ t nT ω).2) ∂(cellLaw Γ cap) =
      ∫⁻ ωL, Ex (histQ (fun i => slotQ (gridSchedule Γ Tr τ t cap) (Fintype.card E + i)) nT)
          (φ ωL) ∂(lowLaw (LowCell.lowCellMean Γ t cap)) := by
  set gfun : (E → ℕ → ℕ) × (Fin nT → ℕ) → ℝ≥0∞ := fun z => φ z.1 (List.ofFn z.2) with hg
  have hmeas : AEMeasurable gfun ((TZero.lowLaw (LowCell.lowCellMean Γ t cap)).prod
      (Measure.pi fun k : Fin nT =>
        (slotQ (gridSchedule Γ Tr τ t cap) (Fintype.card E + k)).toMeasure)) := by
    refine aemeasurable_of_countable (finSupp_countable.prod Set.countable_univ) ?_ gfun
    refine measure_mono_null (t := FinSuppᶜ ×ˢ Set.univ) (fun z hz => ?_) ?_
    · simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true] at hz ⊢
      exact hz
    · rw [Measure.prod_prod, lowLaw_finSupp_compl hΓ hδ hcap ht, zero_mul]
  change ∫⁻ ω, gfun (split Γ Tr τ t nT ω) ∂(cellLaw Γ cap) = _
  rw [← lintegral_map' (by rw [split_map hΓ hδ hcap ht]; exact hmeas)
    (measurable_split t nT).aemeasurable, split_map hΓ hδ hcap ht, lintegral_prod _ hmeas]
  refine lintegral_congr fun ωL => ?_
  rw [Ex_histQ_pi]

include hlst hΓ hδ in
/-- **Goal 2: the coupling for functionals of the selected list.** -/
theorem sel_couplingL (G : Multigraph V E) (K : ℕ) (qc : ℝ) (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ}
    (ht : 0 < t) (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f)
    (Ψ : List (Event E) → ℝ≥0∞) (hΨ : ∀ l, Ψ l ≤ 1) :
    let algS := ∫⁻ ω, Ψ (selListL lst G K qc Γ Tr τ ω x) ∂(cellLaw Γ cap)
    let slotS := Ex (hist (slotLawS (lumpSL lst Γ Tr τ cap t))
        (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
      (fun h => Ψ (evsOf (lumpSL lst Γ Tr τ cap t)
        (h.take ((bselS G K qc (lumpSL lst Γ Tr τ cap t) (jx Γ Tr τ t x) h + 1) *
          Fintype.card E))))
    algS ≤ slotS + c0 Γ Tr τ cap t ∧ slotS ≤ algS + c0 Γ Tr τ cap t := by
  intro algS slotS
  set M := jx Γ Tr τ t x with hM
  set nT := M * Fintype.card E with hnT
  set S := gridSchedule Γ Tr τ t cap with hS
  set S' := gridScheduleL lst Γ Tr τ t cap with hS'
  set SL := lumpSL lst Γ Tr τ cap t with hSL
  set μ := LowCell.lowCellMean Γ t cap with hμdef
  set Q := fun i => slotQ S (Fintype.card E + i) with hQ
  set T := Ex (histQ Q nT) (fun l => Ψ (selPre S' G K qc M [] l)) with hT
  set z := lowLaw μ LowZero with hz
  set nz := lowLaw μ LowZeroᶜ with hnz
  set z0 := zOf (histQ (slotQ S) (Fintype.card E)) with hz0
  set nz0 := nzOf (histQ (slotQ S) (Fintype.card E)) with hnz0
  have hx : 0 < x := lt_of_lt_of_le ht htx
  have hT1 : T ≤ 1 := Ex_le_one' _ _ fun _ => hΨ _
  -- the algorithm's side
  have hId : ∀ ω, (occSet Γ ω x).Finite → (split Γ Tr τ t nT ω).1 ∈ LowZero →
      selListL lst G K qc Γ Tr τ ω x = selPre S' G K qc M [] (List.ofFn (split Γ Tr τ t nT ω).2) :=
    fun ω hω hZ => alg_sel_eq hlst hΓ hδ G K qc ht htx hτ ω hω hZ
  set φU : (E → ℕ → ℕ) → List ℕ → ℝ≥0∞ := fun ωL l =>
    LowZero.indicator (fun _ => Ψ (selPre S' G K qc M [] l)) ωL +
      LowZeroᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ωL with hφU
  set φL : (E → ℕ → ℕ) → List ℕ → ℝ≥0∞ := fun ωL l =>
    LowZero.indicator (fun _ => Ψ (selPre S' G K qc M [] l)) ωL with hφL
  have hup : (fun ω => Ψ (selListL lst G K qc Γ Tr τ ω x)) ≤ᵐ[cellLaw Γ cap]
      fun ω => φU (split Γ Tr τ t nT ω).1 (List.ofFn (split Γ Tr τ t nT ω).2) := by
    filter_upwards [ae_occSet_finite hΓ hδ hcap hx] with ω hω
    simp only [hφU]
    by_cases hZ : (split Γ Tr τ t nT ω).1 ∈ LowZero
    · rw [Set.indicator_of_mem hZ, Set.indicator_of_notMem (by simpa using hZ), add_zero,
        hId ω hω hZ]
    · rw [Set.indicator_of_notMem hZ, Set.indicator_of_mem (show _ ∈ LowZeroᶜ from hZ),
        zero_add]
      exact hΨ _
  have hlo : (fun ω => φL (split Γ Tr τ t nT ω).1 (List.ofFn (split Γ Tr τ t nT ω).2)) ≤ᵐ[cellLaw Γ cap]
      fun ω => Ψ (selListL lst G K qc Γ Tr τ ω x) := by
    filter_upwards [ae_occSet_finite hΓ hδ hcap hx] with ω hω
    simp only [hφL]
    by_cases hZ : (split Γ Tr τ t nT ω).1 ∈ LowZero
    · rw [Set.indicator_of_mem hZ, hId ω hω hZ]
    · rw [Set.indicator_of_notMem hZ]
      exact bot_le
  have hEU : ∀ ωL, Ex (histQ Q nT) (φU ωL) =
      LowZero.indicator (fun _ => T) ωL + LowZeroᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ωL := by
    intro ωL
    by_cases hω : ωL ∈ LowZero
    · simp only [hφU, Set.indicator_of_mem hω,
        Set.indicator_of_notMem (show ωL ∉ LowZeroᶜ from fun h => h hω), add_zero, hT]
    · simp only [hφU, Set.indicator_of_notMem hω, Set.indicator_of_mem (show ωL ∈ LowZeroᶜ from hω),
        zero_add]
      exact Ex_const _ 1
  have hEL : ∀ ωL, Ex (histQ Q nT) (φL ωL) = LowZero.indicator (fun _ => T) ωL := by
    intro ωL
    by_cases hω : ωL ∈ LowZero
    · simp only [hφL, Set.indicator_of_mem hω, hT]
    · simp only [hφL, Set.indicator_of_notMem hω]
      unfold Probability.Ex
      simp
  have hAup : algS ≤ T * z + nz := by
    refine (lintegral_mono_ae hup).trans (le_of_eq ?_)
    rw [int_split hΓ hδ hcap ht nT φU]
    refine Eq.trans (lintegral_congr fun ωL => hEU ωL) ?_
    rw [lintegral_add_left (measurable_const.indicator measurableSet_lowZero),
      lintegral_indicator_const measurableSet_lowZero,
      lintegral_indicator_const measurableSet_lowZero.compl, one_mul]
  have hAlo : T * z ≤ algS := by
    refine le_trans (le_of_eq ?_) (lintegral_mono_ae hlo)
    rw [int_split hΓ hδ hcap ht nT φL]
    refine Eq.symm (Eq.trans (lintegral_congr fun ωL => hEL ωL) ?_)
    rw [lintegral_indicator_const measurableSet_lowZero]
  -- the slot side
  have hslot : slotS = Ex (histQ (slotQ S) (Fintype.card E))
      (fun h0 => Ex (histQ Q nT) (fun l => Ψ (evsOf SL ((h0 ++ l).take
        ((bselS G K qc SL M (h0 ++ l) + 1) * Fintype.card E))))) := by
    change Ex (histQ (slotQ S) (Fintype.card E + nT)) _ = _
    rw [Ex_histQ_append]
  have hinner : ∀ h0, (histQ (slotQ S) (Fintype.card E)) h0 ≠ 0 → AllZero h0 →
      Ex (histQ Q nT) (fun l => Ψ (evsOf SL ((h0 ++ l).take
        ((bselS G K qc SL M (h0 ++ l) + 1) * Fintype.card E)))) = T := by
    intro h0 hh0 hZ
    have hlen : h0.length = Fintype.card E := hist_length _ _ h0 hh0
    have hrep : h0 = List.replicate (Fintype.card E) 0 := List.eq_replicate_iff.2 ⟨hlen, hZ⟩
    have h00 : evsOf SL h0 = [] := by
      have := evsOf_lumpSL_zero (lst := lst) (Γ := Γ) (Tr := Tr) (τ := τ) (cap := cap) t []
      rw [List.append_nil, zeroTreesL_nil hτ] at this
      rw [hrep, hSL, this]
      simp [evsFrom]
    simp only [hT]
    congr 1
    funext l
    rw [slot_sel_eq SL S' (fun l => evsFrom_lumpSL t l le_rfl) G K qc M h0 l hlen, h00]
  have hSup : slotS ≤ T * z0 + nz0 := by
    rw [hslot, hz0, hnz0]
    unfold zOf nzOf
    rw [← Ex_const_mul, ← Ex_add']
    refine Ex_mono_support _ fun h0 hh0 => ?_
    by_cases hZ : AllZero h0
    · simp only [hZ, ite_true, mul_one, add_zero]
      rw [hinner h0 hh0 hZ]
    · simp only [hZ, ite_false, mul_zero, zero_add]
      exact Ex_le_one' _ _ fun _ => hΨ _
  have hSlo : T * z0 ≤ slotS := by
    rw [hslot, hz0]
    unfold zOf
    rw [← Ex_const_mul]
    refine Ex_mono_support _ fun h0 hh0 => ?_
    by_cases hZ : AllZero h0
    · simp only [hZ, ite_true, mul_one]
      rw [hinner h0 hh0 hZ]
    · simp [hZ]
  -- the common bookkeeping (as in `TieBreak.list_couplingL`)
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

include hlst hΓ hδ in
/-- **Goal 2 with a uniform index**: functionals of `(i, selected list)` — in particular of
`(i, forest G i ·)` — under the slot level law with stopping and under the faithful step. -/
theorem sel_level_couplingL (G : Multigraph V E) (qc : ℝ) (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ}
    (ht : 0 < t) (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f) {K : ℕ} (hK0 : 0 < K)
    (f : ℕ × List (Event E) → ℝ≥0∞) (hf : ∀ p, f p ≤ 1) :
    let selS : List ℕ → List (Event E) := fun h => evsOf (lumpSL lst Γ Tr τ cap t)
      (h.take ((bselS G K qc (lumpSL lst Γ Tr τ cap t) (jx Γ Tr τ t x) h + 1) * Fintype.card E))
    let slotX := Ex (Section10.LevelProgram.levelLaw (lumpSL lst Γ Tr τ cap t) K hK0
        (Fintype.card E + jx Γ Tr τ t x * Fintype.card E)) (fun p => f (p.1, selS p.2))
    let algY := ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, f (i, selListL lst G K qc Γ Tr τ ω x)
      ∂(cellLaw Γ cap)
    algY ≤ slotX + c0 Γ Tr τ cap t ∧ slotX ≤ algY + c0 Γ Tr τ cap t := by
  intro selS slotX algY
  have hX : slotX = Ex (hist (slotLawS (lumpSL lst Γ Tr τ cap t))
      (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
      (fun h => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, f (i, selS h)) :=
    Section10.LevelProgram.Ex_levelLaw _ hK0 _ _
  rw [hX]
  exact sel_couplingL hlst hΓ hδ G K qc hcap ht htx hτ
    (fun l => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, f (i, l)) (fun l => avg_le_one hK0 _ fun i => hf _)

/-! ### Goal 3: the machine level with stopping, interface form -/

include hlst hΓ hδ in
/-- **Machine level with stopping against the faithful stop step.** If a machine output law `ν`
(on `Option (ℕ × List ℕ)`, reading `none` as `0`) is within `ε` of the slot level law with
stopping for every functional `f ∈ [0,1]` of `(i, selected list)`, then it is within
`ε + ∑_a c_a t` of the faithful step's expectation. -/
theorem machine_stop_close (G : Multigraph V E) (qc : ℝ) (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ}
    (ht : 0 < t) (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f) {K : ℕ} (hK0 : 0 < K)
    (ν : Measure (Option (ℕ × List ℕ))) (ε : ℝ≥0∞)
    (hmach : ∀ f : ℕ × List (Event E) → ℝ≥0∞, (∀ p, f p ≤ 1) →
      let selS : List ℕ → List (Event E) := fun h => evsOf (lumpSL lst Γ Tr τ cap t)
        (h.take ((bselS G K qc (lumpSL lst Γ Tr τ cap t) (jx Γ Tr τ t x) h + 1) *
          Fintype.card E))
      let slotX := Ex (Section10.LevelProgram.levelLaw (lumpSL lst Γ Tr τ cap t) K hK0
        (Fintype.card E + jx Γ Tr τ t x * Fintype.card E)) (fun p => f (p.1, selS p.2))
      let g : Option (ℕ × List ℕ) → ℝ≥0∞ := fun o => o.elim 0 fun q => f (q.1, selS q.2)
      ∫⁻ o, g o ∂ν ≤ slotX + ε ∧ slotX ≤ ∫⁻ o, g o ∂ν + ε)
    (f : ℕ × List (Event E) → ℝ≥0∞) (hf : ∀ p, f p ≤ 1) :
    let selS : List ℕ → List (Event E) := fun h => evsOf (lumpSL lst Γ Tr τ cap t)
      (h.take ((bselS G K qc (lumpSL lst Γ Tr τ cap t) (jx Γ Tr τ t x) h + 1) * Fintype.card E))
    let g : Option (ℕ × List ℕ) → ℝ≥0∞ := fun o => o.elim 0 fun q => f (q.1, selS q.2)
    let algY := ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, f (i, selListL lst G K qc Γ Tr τ ω x)
      ∂(cellLaw Γ cap)
    ∫⁻ o, g o ∂ν ≤ algY + (ε + ENNReal.ofReal (∑ a, cap a * t)) ∧
      algY ≤ ∫⁻ o, g o ∂ν + (ε + ENNReal.ofReal (∑ a, cap a * t)) := by
  intro selS g algY
  obtain ⟨hM1, hM2⟩ := hmach f hf
  obtain ⟨hL1, hL2⟩ := sel_level_couplingL hlst hΓ hδ G qc hcap ht htx hτ hK0 f hf
  have hc := mean0_le (Tr := Tr) (τ := τ) hΓ hδ hcap ht
  constructor
  · calc ∫⁻ o, g o ∂ν ≤ _ + ε := hM1
      _ ≤ algY + c0 Γ Tr τ cap t + ε := by gcongr
      _ ≤ algY + (ε + ENNReal.ofReal (∑ a, cap a * t)) := by
          rw [add_assoc, add_comm (c0 Γ Tr τ cap t) ε]
          gcongr
  · calc algY ≤ _ + c0 Γ Tr τ cap t := hL1
      _ ≤ ∫⁻ o, g o ∂ν + ε + c0 Γ Tr τ cap t := by gcongr
      _ ≤ ∫⁻ o, g o ∂ν + (ε + ENNReal.ofReal (∑ a, cap a * t)) := by
          rw [add_assoc]
          gcongr

end Alg

end

end ExactMinCut.Section10.StopIdentity

import Mathlib
import ExactMinCut.Section08.Bridge82
import ExactMinCut.Section10.DepthStep

/-!
# The faithful step is the all-time level law followed by the inner call

Paper reference: §10.1 (one recursive step: priorities, initial tree, selection; then the inner
call on the quotient by the selected forest, lifted).

The faithful step (`OrderMain.algLawSO` for fixed initial trees and times, mixed over the priorities
in `MSTMain.algOuterSel` and in the paper-grid step `Bridge82.algOuterPaper`) is, exactly, a
**level law** on `Option (index, forest)` bound with the **inner kernel** `innerK P` (the
predecessor's law on the quotient by the forest, lifted by `F ∪ ·`). This discharges the field
`decomp` of `DepthStep.LevelInst` and gives the same interface for the paper-grid tower.

* `levW`, `levOne`, **`lintegral_levOne`**: the level law of one cell law and one selection map
  (any graph type, any edge type), as a countable sum of point masses; its integrals.
* `aem_selListAllO`: every function of the all-time selection with occurrence order `σ ∘ slotEdge`
  is a.e.-measurable (relabelling to `StopExact.aem_selListAll`).
* `innerK`, **`algLawSO_eq_levOne`**: `algLawSO = levOne.bind innerK` (every `σ`, grid, tree set,
  times).
* `sum_smul_bind`, `levSel`, **`algOuterSel_eq_bind`**, `levPaper`, **`algOuterPaper_eq_bind`**: the
  priority mixtures.
* `levMST`, **`rawStepMST_eq_bind`** (any family, any guarantee parameter), `rawStepPaper`
  (`= algStepPaper`, `algStepPaper_eq_raw`), `levPaperAt`, **`rawStepPaper_eq_bind`**.
* `LevelRun` (the per-instance machine data of `LevelInst` without `decomp`, with the faithful
  level law as a parameter), **`levelInst_of_run`** (with `levF = levMST`, `decomp` holds),
  **`close_ref_of_run`** (generic: any reference tree law of the form `levF.bind innerK`), `stepRefPaper`,
  **`hstep_machine_paper`** (the per-level hypothesis for the paper-grid tower), and
  **`hstep_machine_run`** (the `hstep` of `TowerMST.tower_close_mst` from `LevelRun` data only).
-/

namespace ExactMinCut.Section10.StepDecomp

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Probability ExactMinCut.Section10
  ExactMinCut.Section10.AlgStep ExactMinCut.StopMain ExactMinCut.StopExact
  ExactMinCut.Section10.LevelStopE4 ExactMinCut.OrderMain ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.MSTMain ExactMinCut.TowerMST ExactMinCut.Bridge82 ExactMinCut.Section10.DepthStep
  ExactMinCut.Model ExactMinCut.Section10.DepthRun ExactMinCut.Section10.DepthConcrete
  ExactMinCut.Section09.CompSched
open ExactMinCut.Section10.RecursionProgram (Close close_refl)
open scoped ENNReal NNReal

noncomputable section

/-! ### The level law of one cell law -/

section Level

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {C : Type*} [MeasurableSpace C]

/-- The weight of an outcome: uniform index, forest of the selected list. -/
def levW (G : Multigraph V E) (K : ℕ) (μc : Measure C) (L : C → List (Event E))
    (o : Option (ℕ × Finset E)) : ℝ≥0∞ :=
  ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
    (if some (i, forest G i (L c)) = o then (1 : ℝ≥0∞) else 0) ∂μc

/-- **The level law** of the cell law `μc` and the selection `L`: index uniform in `[0, K)`, the
pass forest of the selected list, as a measure on `Option (index, forest)`. -/
def levOne (G : Multigraph V E) (K : ℕ) (μc : Measure C) (L : C → List (Event E)) :
    Measure (Option (ℕ × Finset E)) :=
  Measure.sum fun o => levW G K μc L o • Measure.dirac o

/-- **Integrals against the level law.** -/
theorem lintegral_levOne {G : Multigraph V E} {K : ℕ} {μc : Measure C} {L : C → List (Event E)}
    (haem : ∀ g : List (Event E) → ℝ≥0∞, AEMeasurable (fun c => g (L c)) μc)
    (F : Option (ℕ × Finset E) → ℝ≥0∞) :
    ∫⁻ o, F o ∂(levOne G K μc L) =
      ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K, F (some (i, forest G i (L c))) ∂μc := by
  have haem' : ∀ o, AEMeasurable (fun c => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      (if some (i, forest G i (L c)) = o then (1 : ℝ≥0∞) else 0)) μc := fun o =>
    haem (fun l => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      (if some (i, forest G i l) = o then (1 : ℝ≥0∞) else 0))
  unfold levOne
  rw [lintegral_sum_measure]
  have h1 : ∀ o, ∫⁻ a, F a ∂(levW G K μc L o • Measure.dirac o) =
      ∫⁻ c, F o * ((K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
        (if some (i, forest G i (L c)) = o then (1 : ℝ≥0∞) else 0)) ∂μc := by
    intro o
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm, levW,
      ← lintegral_const_mul'' _ (haem' o)]
  simp_rw [h1]
  rw [← lintegral_tsum (fun o => (haem' o).const_mul _)]
  refine lintegral_congr fun c => ?_
  have hpt : ∀ o, F o * ((K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      (if some (i, forest G i (L c)) = o then (1 : ℝ≥0∞) else 0)) =
      (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
        (if some (i, forest G i (L c)) = o then F o else 0) := by
    intro o
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hpt]
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_eq_single (some (i, forest G i (L c))) (fun o ho => by simp [Ne.symm ho])]
  simp

/-- A mixture bound with a kernel is the mixture of the binds. -/
lemma sum_smul_bind {Ω : Type*} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Ω → ℝ≥0∞) (μ : Ω → Measure α) {κ : α → Measure β} (hκ : Measurable κ) :
    (Measure.sum fun ω => ν ω • μ ω).bind κ = Measure.sum fun ω => ν ω • (μ ω).bind κ := by
  ext A hA
  rw [Measure.bind_apply hA hκ.aemeasurable, lintegral_sum_measure, Measure.sum_apply _ hA]
  refine tsum_congr fun ω => ?_
  rw [lintegral_smul_measure, Measure.smul_apply, Measure.bind_apply hA hκ.aemeasurable]

end Level

/-! ### The step law for fixed initial trees -/

section Fixed

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ}
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

include hlst in
/-- **Every function of the all-time selection (order `σ ∘ slotEdge`) is a.e.-measurable.** -/
lemma aem_selListAllO {δ : ℝ} (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (G : Multigraph V E)
    (K : ℕ) (qc : ℝ) (Tr : Finset E) (τ : E → ℝ) {cap : E → ℝ} (hcap : ∀ a, 0 ≤ cap a)
    (g : List (Event E) → ℝ≥0∞) :
    AEMeasurable (fun c => g (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc Γ Tr τ c))
      (cellLaw Γ cap) := by
  have h1 := aem_selListAll (lst := lstr σ lst) (fun a => hΓ (σ a)) hδ (relabelG G σ) K qc
    (Tr := Tr.map σ.symm.toEmbedding) (τ := fun b => τ (σ b)) (cap := fun b => cap (σ b))
    (fun a => hcap _) (fun l => g (l.map (evMap σ)))
  have e : cellLaw (fun b => Γ (σ b)) (fun b => cap (σ b)) = (cellLaw Γ cap).map (permCEquiv σ) :=
    (cellLaw_relabel (Γ := Γ) (cap := cap) σ).symm
  rw [e, aemeasurable_map_equiv_iff] at h1
  have hfun : (fun c => g (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc Γ Tr τ c)) =
      (fun c' => g ((selListAll (lstr σ lst) (relabelG G σ) K qc (fun b => Γ (σ b))
        (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b)) c').map (evMap σ))) ∘ permCEquiv σ := by
    funext c
    rw [Function.comp_apply, permCEquiv_apply, selListAll_eq_O,
      selListAllO_lst (lstr σ lst) (fun s a => Finset.mem_toList) (mem_lstr σ hlst),
      selListAllO_relabel σ G K slotEdge lst lst qc c]
  rw [hfun]
  exact h1

/-- **The inner call as a kernel on level outcomes**: the predecessor's law on the quotient by the
forest, lifted by `F ∪ ·`; the index is not read; `none` gives the point mass at `∅`. -/
def innerK (P : ForestKernel G p) : Option (ℕ × Finset E) → Measure (Finset E) :=
  fun o => o.elim (Measure.dirac ∅) (fun x => (P.law x.2).μ.map (x.2 ∪ ·))

include hlst in
/-- **The step law for fixed initial trees is the level law followed by the inner call.** -/
theorem algLawSO_eq_levOne (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (qc : ℝ) (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) :
    (algLawSO σ lst hK hΓ qc Tr τ P).μ =
      (levOne G K (cellLaw Γ G.cap)
        (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc Γ Tr τ)).bind (innerK P) := by
  ext A hA
  rw [Measure.bind_apply hA (Measurable.of_discrete).aemeasurable, algLawSO_apply σ hlst,
    lintegral_levOne (aem_selListAllO σ hlst hΓ (mesh_lt_one hK) G K qc Tr τ G.cap_nonneg)]
  refine lintegral_congr fun c => ?_
  unfold kerL
  exact congrArg _ (Fin.sum_univ_eq_sum_range
    (fun i => (liftF P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc Γ Tr τ c) i).μ A) K)

end Fixed

/-! ### The priority mixtures -/

section Outer

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) {G : Multigraph V E} {p : ℝ} {K : ℕ}
variable (lst : Finset E → List E)

/-- The level law of the step `algOuterSel` (priorities from `nuU`, initial trees `sel`). -/
def levSel (G : Multigraph V E) (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ) (hpos : ∀ a, 0 < G.cap a)
    (sel : (E → ℕ) × (E → E) → Finset E) : Measure (Option (ℕ × Finset E)) :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  Measure.sum fun ω => nuU G.cap hpos ω • levOne G K (cellLaw Γ G.cap)
    (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc Γ (sel ω) (timesU G.cap K ω))

/-- The level law of the paper-grid step `algOuterPaper` (per-edge grids
`gridSet (L/τ_e) (1024K)`, depending on the priorities). -/
def levPaper (G : Multigraph V E) (K : ℕ) (qc : ℝ) (hpos : ∀ a, 0 < G.cap a) (ids : List E) :
    Measure (Option (ℕ × Finset E)) :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  Measure.sum fun ω => nuU G.cap hpos ω •
    levOne G K (cellLaw (fun b => gridSet (paperA G K ids ω b) (1024 * K)) G.cap)
      (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc
        (fun b => gridSet (paperA G K ids ω b) (1024 * K)) (mstSel G K ids ω) (timesU G.cap K ω))

variable {lst}

/-- **`algOuterSel` is its level law followed by the inner call.** -/
theorem algOuterSel_eq_bind (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hK : 1 ≤ K) {Γ : E → Set ℝ}
    (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hpos : ∀ a, 0 < G.cap a) (qc : ℝ)
    (sel : (E → ℕ) × (E → E) → Finset E) (P : ForestKernel G p) :
    (algOuterSel σ lst hK hΓ hpos qc sel P).μ = (levSel σ lst G K qc Γ hpos sel).bind (innerK P) := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  ext A hA
  rw [Measure.bind_apply hA (Measurable.of_discrete).aemeasurable, levSel,
    lintegral_sum_measure]
  unfold algOuterSel
  rw [pmfMix_apply]
  unfold Probability.Ex
  refine tsum_congr fun ω => ?_
  beta_reduce
  rw [lintegral_smul_measure, algLawSO_eq_levOne σ hlst,
    Measure.bind_apply hA (Measurable.of_discrete).aemeasurable, smul_eq_mul]

/-- **The paper-grid step is its level law followed by the inner call.** -/
theorem algOuterPaper_eq_bind (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hK : 1 ≤ K)
    (hpos : ∀ a, 0 < G.cap a) (qc : ℝ) (ids : List E) (P : ForestKernel G p) :
    (algOuterPaper σ lst hK hpos qc ids P).μ = (levPaper σ lst G K qc hpos ids).bind (innerK P) := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  ext A hA
  rw [Measure.bind_apply hA (Measurable.of_discrete).aemeasurable, levPaper,
    lintegral_sum_measure]
  unfold algOuterPaper
  rw [pmfMix_apply]
  unfold Probability.Ex
  refine tsum_congr fun ω => ?_
  beta_reduce
  rw [lintegral_smul_measure, algLawSO_eq_levOne σ hlst,
    Measure.bind_apply hA (Measurable.of_discrete).aemeasurable, smul_eq_mul]

end Outer

/-! ### The tower steps on any family -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) (lst : Finset E → List E) (ids : List E)

/-- The level law of the formal tower's step at depth `r` on `H`. -/
def levMST (s r : ℕ) (v : ℕ → ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E)
    (hH : Good H) : Measure (Option (ℕ × Finset E)) :=
  levSel σ lst H (Kof towerC s r v) (qcOf W s r v) (fun _ => gridSet 1 (1024 * Kof towerC s r v))
    hH.2.1 (mstSel H (Kof towerC s r v) ids)

/-- **The `decomp` field of `DepthStep.LevelInst`**: the faithful step on any family is `levMST`
followed by the family's inner call on the quotient by the selected forest, lifted. -/
theorem rawStepMST_eq_bind {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
    (s r : ℕ) (v : ℕ → ℕ) {q : ℝ} (F : Family E q) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hH : Good H) :
    (rawStepMST σ lst ids s r v F H hH).μ =
      (levMST σ lst ids s r v H hH).bind fun o => o.elim (Measure.dirac ∅)
        (fun x => ((kernelOf F hH).law x.2).μ.map (x.2 ∪ ·)) :=
  algOuterSel_eq_bind σ hlst _ _ hH.2.1 _ _ _

/-- The paper-grid step applied to **any** family. -/
def rawStepPaper (s r : ℕ) (v : ℕ → ℕ) {q : ℝ} (F : Family E q) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hH : Good H) : TreeLaw H :=
  algOuterPaper σ lst (one_le_Kof s r v) hH.2.1 (qcOf W s r v) ids (kernelOf F hH)

lemma algStepPaper_eq_raw (s r : ℕ) (v : ℕ → ℕ) (prev : Family E (targetProb r)) {W : Type}
    [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H) :
    algStepPaper σ (ids := ids) lst s r v prev H hH = rawStepPaper σ lst ids s r v prev H hH := rfl

/-- The level law of the paper-grid step at depth `r` on `H`. -/
def levPaperAt (s r : ℕ) (v : ℕ → ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E)
    (hH : Good H) : Measure (Option (ℕ × Finset E)) :=
  levPaper σ lst H (Kof towerC s r v) (qcOf W s r v) hH.2.1 ids

/-- **The paper-grid step on any family is `levPaperAt` followed by the inner call.** -/
theorem rawStepPaper_eq_bind {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
    (s r : ℕ) (v : ℕ → ℕ) {q : ℝ} (F : Family E q) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hH : Good H) :
    (rawStepPaper σ lst ids s r v F H hH).μ =
      (levPaperAt σ lst ids s r v H hH).bind fun o => o.elim (Measure.dirac ∅)
        (fun x => ((kernelOf F hH).law x.2).μ.map (x.2 ∪ ·)) :=
  algOuterPaper_eq_bind σ hlst _ hH.2.1 _ _ _

/-- The reference law for a machine level in the paper-grid tower (as `TowerMST.stepRef`). -/
def stepRefPaper (s r : ℕ) (v : ℕ → ℕ) {q : ℝ} (F : Family E q) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hH : Good H) : Measure (Finset E) :=
  if hlam : 0 < H.minCut then (rawStepPaper σ lst ids s r v F H hH).μ
  else (diracLaw H (card_one_of_good hH hlam)).μ

end Tower

/-! ### The machine level against any reference of the bind form -/

section Run

variable {w : ℕ} {p : Program} {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- **The run data of one machine level on one instance** (`DepthStep.LevelInst` without the
field `decomp`; the faithful level law `levF` is a parameter). -/
structure LevelRun (mach : ℕ → MachFam E) (r : ℕ) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hH : Good H) (εL : ℝ≥0∞) (levF : Measure (Option (ℕ × Finset E))) where
  level : Stmt
  copy : Stmt
  inner : Stmt
  lift : Stmt
  st : State
  dec : State → Finset E
  absL : State → ℕ × Finset E
  decI : ℕ × Finset E → State → Finset E
  law_eq : mach (r + 1) W H hH =
    coins.map (outMap w p (.seq level (.seq copy (.seq inner lift))) st dec)
  level_close : Close (coins.map (outMap w p level st absL)) levF εL
  run : ∀ ω st1 c, runS w p level st ω = some (.normal, st1, c) →
    ∃ st2 c2, (∀ ω', runS w p copy st1 ω' = some (.normal, st2, c2)) ∧
      coins.map (outMap w p inner st2 (decI (absL st1))) =
        mach r _ (H.quotient (Quotient.mk (jSetoid H (absL st1).2)))
          (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩)) ∧
      ∀ ω' st3 c3, runS w p inner st2 ω' = some (.normal, st3, c3) →
        ∃ st4 c4, (∀ ω'', runS w p lift st3 ω'' = some (.normal, st4, c4)) ∧
          dec st4 = (absL st1).2 ∪ decI (absL st1) st3

variable (σ : E ≃ E) (lst : Finset E → List E) (ids : List E)

/-- **`decomp` discharged**: run data against `levMST` give a `DepthStep.LevelInst`. -/
def levelInst_of_run {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
    (mach : ℕ → MachFam E) (hp : MachProb mach) (s r : ℕ) (v : ℕ → ℕ) {W : Type} [Fintype W]
    [DecidableEq W] {H : Multigraph W E} {hH : Good H} {εL : ℝ≥0∞}
    (R : LevelRun (w := w) (p := p) mach r H hH εL (levMST σ lst ids s r v H hH)) :
    LevelInst (w := w) (p := p) σ lst ids mach hp s r v H hH εL where
  level := R.level
  copy := R.copy
  inner := R.inner
  lift := R.lift
  st := R.st
  dec := R.dec
  absL := R.absL
  decI := R.decI
  levF := levMST σ lst ids s r v H hH
  law_eq := R.law_eq
  level_close := R.level_close
  run := R.run
  decomp := rawStepMST_eq_bind σ ids hlst s r v (famM mach hp r) H hH

/-- **One machine level against any reference of the bind form.** If the reference tree law `Rf`
is `levF` followed by the inner call of the machine's own depth-`r` family, the machine's depth
`r + 1` law is `(εL + η)`-close to it. -/
theorem close_ref_of_run (mach : ℕ → MachFam E) (hp : MachProb mach) (r : ℕ) {W : Type}
    [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H) {εL η : ℝ≥0∞}
    {levF : Measure (Option (ℕ × Finset E))}
    (I : LevelRun (w := w) (p := p) mach r H hH εL levF)
    (hbad : ∀ (W' : Type) [Fintype W'] [DecidableEq W'] (H' : Multigraph W' E) (hH' : Good H'),
      mach r W' H' hH' (badSet H') ≤ η)
    (Rf : TreeLaw H) (hRf : Rf.μ = levF.bind fun o => o.elim (Measure.dirac ∅)
      (fun x => ((kernelOf (famM mach hp r) hH).law x.2).μ.map (x.2 ∪ ·))) :
    Close (famM mach hp (r + 1) W H hH).1.μ Rf.μ (εL + η) := by
  set K := kernelOf (famM mach hp r) hH with hKdef
  have hcl := step_close_inst (w := w) (p := p) H K I.level I.copy I.inner I.lift I.st I.dec
    I.absL I.decI levF
    (fun x => mach r _ (H.quotient (Quotient.mk (jSetoid H x.2)))
      (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩)))
    (fun x => repO (H.quotient (Quotient.mk (jSetoid H x.2)))
      (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩)))
    (fun x => badSet (H.quotient (Quotient.mk (jSetoid H x.2))))
    I.level_close I.run (fun x => rfl)
    (fun x o ho => by
      simp only [badSet, Set.mem_ofPred_eq, not_not] at ho
      obtain ⟨T, rfl, hT⟩ := ho
      simp only [Option.map_some, repO_some, repT_of_spanning _ hT])
    (fun x => hbad _ _ _)
  have hmap := hcl.map (measurable_repO H hH)
  rw [← I.law_eq] at hmap
  show Close ((mach (r + 1) W H hH).map (repO H hH)) _ _
  convert hmap using 1
  rw [← treeLaw_map_repT H hH Rf, hRf,
    map_bind _ Measurable.of_discrete measurable_from_top Measurable.of_discrete,
    map_bind _ Measurable.of_discrete (measurable_repO H hH) Measurable.of_discrete]
  congr 1
  funext o
  cases o with
  | none =>
    simp only [Option.elim_none]
    rw [Measure.map_dirac' measurable_from_top, Measure.map_dirac' (measurable_repO H hH)]
    rfl
  | some x =>
    simp only [Option.elim_some]
    rw [Measure.map_map measurable_from_top measurable_from_top,
      Measure.map_map (measurable_repO H hH) measurable_from_top]
    rfl

/-- **The per-level hypothesis for the paper-grid tower**: as `DepthStep.hstep_machine`, against
`stepRefPaper`, with the level law `levPaperAt`. -/
theorem hstep_machine_paper {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
    (mach : ℕ → MachFam E) (hp : MachProb mach) (s : ℕ) (v : ℕ → ℕ) {εL η : ℕ → ℝ≥0∞}
    (hinst : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), 0 < H.minCut →
        Nonempty (LevelRun (w := w) (p := p) mach r H hH (εL r) (levPaperAt σ lst ids s r v H hH)))
    (hbad : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), mach r W H hH (badSet H) ≤ η r) :
    ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H),
      Close (famM mach hp (r + 1) W H hH).1.μ
        (stepRefPaper σ lst ids s r v (famM mach hp r) H hH) (εL r + η r) := by
  intro r hr W _ _ H hH
  by_cases hlam : 0 < H.minCut
  · obtain ⟨I⟩ := hinst r hr W H hH hlam
    unfold stepRefPaper
    rw [dite_eq_left hlam]
    exact close_ref_of_run mach hp r H hH I (hbad r hr) _
      (rawStepPaper_eq_bind σ ids hlst s r v (famM mach hp r) H hH)
  · have h1 := card_one_of_good hH hlam
    unfold stepRefPaper
    rw [dite_eq_right hlam, treeLaw_card_one H _ h1]
    exact (close_refl _).mono (by simp)

/-- **`hstep` of `TowerMST.tower_close_mst` from run data only** (`decomp` is
`rawStepMST_eq_bind`). -/
theorem hstep_machine_run {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
    (mach : ℕ → MachFam E) (hp : MachProb mach) (s : ℕ) (v : ℕ → ℕ) {εL η : ℕ → ℝ≥0∞}
    (hinst : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), 0 < H.minCut →
        Nonempty (LevelRun (w := w) (p := p) mach r H hH (εL r) (levMST σ lst ids s r v H hH)))
    (hbad : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), mach r W H hH (badSet H) ≤ η r) :
    ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H),
      Close (famM mach hp (r + 1) W H hH).1.μ (stepRef σ lst ids s r v (famM mach hp r) H hH)
        (εL r + η r) :=
  hstep_machine (w := w) (p := p) σ lst ids mach hp s v
    (fun r hr W _ _ H hH hlam => (hinst r hr W H hH hlam).map
      (levelInst_of_run σ ids hlst mach hp s r v)) hbad

end Run

end

end ExactMinCut.Section10.StepDecomp

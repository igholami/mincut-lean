import Mathlib
import ExactMinCut.Section08.Bridge82
import ExactMinCut.TowerMST

/-!
# The faithful main theorem over the paper-cell tower

Paper reference: §8.2 (each edge's occurrences on its own cells `L k/(τ_e 2D 2^r)`), §9, §10.

`Bridge82.lawAtPaper` is the faithful tower whose steps read, for each edge, the grid
`gridSet (L/τ_e) (1024K)` of §8.2 (instead of the common grid `gridSet 1 (1024K)` of
`MSTMain.lawAtMST`); `Bridge82.algOuterPaper_apply` identifies each step's law with the §8.2
generation pushed through the selection. This file states the main theorems over that tower,
mirroring `MainTheoremMST` / `MainTheoremMSTBase`, and the one-call tower closeness, mirroring
`TowerMST`.

* `close_algOuterPaper`, `rawStepPaper`, `algStepPaper_eq_raw`, `close_rawStepPaper`,
  `stepRefPaper`: the paper step is `1`-Lipschitz in its family (the grid is chosen per priority
  configuration; the proof of `TowerMST.close_algOuterSel` is per configuration).
* `lawAtPaperB B0` (base family as a parameter), `lawAtPaperB_baseFamLitAlg`.
* `mainLawPaperB`, `main_correctness_paperB`, `main_correctness_paperB_cap`, `finalLawPaperB`,
  **`main_faithful_paperB_all`**; `tower_close_paperB`, `close_mainLawPaperB`,
  `hclose_of_family_paper`.
* The base `baseFamLitAlg` specializations: `mainLawPaper` (`mainLawPaper_eq`: it is
  `lawAtPaper` at depth `s`), `main_correctness_paper`, `main_correctness_paper_cap`,
  `finalLawPaper`, **`main_faithful_paper_all`**, **`main_faithful_paper`** (edges `Fin m`, identifier
  orders), `tower_close_paper`, `close_mainLawPaper`.

As for `main_faithful_mst`, the sole remaining hypothesis is the expected-work bound.
-/

namespace ExactMinCut.PaperMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Probability
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStep ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.TieMain ExactMinCut.StopMain ExactMinCut.StopExact
  ExactMinCut.Section09.CompSched ExactMinCut.Section10.LevelStopE4 ExactMinCut.OrderMain
  ExactMinCut.MSTMain ExactMinCut.TowerMST ExactMinCut.Section10.RecursionProgram
  ExactMinCut.Section10.DepthConcrete ExactMinCut.Bridge82 Real
open scoped ENNReal NNReal

noncomputable section

/-! ### The paper step is Lipschitz in its family -/

section Step

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {p p' : ℝ} (lst : Finset E → List E)

/-- **The paper step is Lipschitz in its kernel.** -/
theorem close_algOuterPaper (σ : E ≃ E) {K : ℕ} (hK : 1 ≤ K) (hpos : ∀ a, 0 < G.cap a) (qc : ℝ)
    (ids : List E) {P : ForestKernel G p} {P' : ForestKernel G p'} {ε : ℝ≥0∞}
    (h : KClose P P' ε) :
    Close (algOuterPaper σ lst hK hpos qc ids P).μ (algOuterPaper σ lst hK hpos qc ids P').μ ε := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  exact close_sum_pmf (nuU G.cap hpos) fun ω =>
    close_algLawSO lst σ hK (paper_grid_ok hK (paperA_pos hK hpos ids ω)) qc _ _ h

end Step

section RawStep

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) (lst : Finset E → List E) (ids : List E)

/-- The paper step applied to **any** family (e.g. the machine's inner laws). -/
def rawStepPaper (s r : ℕ) (v : ℕ → ℕ) {q : ℝ} (prev : Family E q) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hH : Good H) : TreeLaw H :=
  algOuterPaper σ lst (one_le_Kof s r v) hH.2.1 (qcOf W s r v) ids (kernelOf prev hH)

lemma algStepPaper_eq_raw (s r : ℕ) (v : ℕ → ℕ) (prev : Family E (targetProb r)) {W : Type}
    [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H) :
    algStepPaper σ (ids := ids) lst s r v prev H hH = rawStepPaper σ lst ids s r v prev H hH := rfl

/-- **The paper step is `1`-Lipschitz in its family.** -/
theorem close_rawStepPaper (s r : ℕ) (v : ℕ → ℕ) {q q' : ℝ} {F : Family E q} {F' : Family E q'}
    {ε : ℝ≥0∞} (h : FamClose F F' ε) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hH : Good H) :
    Close (rawStepPaper σ lst ids s r v F H hH).μ (rawStepPaper σ lst ids s r v F' H hH).μ ε :=
  close_algOuterPaper lst σ (one_le_Kof s r v) hH.2.1 _ ids (kclose_kernelOf h hH)

/-- The reference law for a machine level whose inner laws are `F`: the paper step on `F` (graphs
with `λ > 0`), the point mass otherwise (as in `stepFamPaper`). -/
def stepRefPaper (s r : ℕ) (v : ℕ → ℕ) {q : ℝ} (F : Family E q) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hH : Good H) : Measure (Finset E) :=
  if hlam : 0 < H.minCut then (rawStepPaper σ lst ids s r v F H hH).μ
  else (diracLaw H (card_one_of_good hH hlam)).μ

end RawStep

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (σ : E ≃ E)
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (ids : List E)

/-- **The faithful tower over the base family `B0`**: `B0` at depth `0`, then the faithful step
(MST initial trees, one predecessor call, the paper's §8.2 cells) at every level. -/
def lawAtPaperB (B0 : Family E (targetProb 0)) (s : ℕ) (v : ℕ → ℕ) :
    (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => B0
  | r + 1, _ => stepFamPaper σ hlst (ids := ids) s r v (by omega) (lawAtPaperB B0 s v r (by omega))

/-- With the base family `baseFamLitAlg` it is `lawAtPaper`. -/
theorem lawAtPaperB_baseFamLitAlg (s : ℕ) (v : ℕ → ℕ) :
    ∀ r (h : r ≤ s), lawAtPaperB σ hlst ids baseFamLitAlg s v r h = lawAtPaper σ hlst (ids := ids) s v r h
  | 0, _ => rfl
  | r + 1, h => by
    show stepFamPaper σ hlst (ids := ids) s r v _ (lawAtPaperB σ hlst ids baseFamLitAlg s v r _) =
      stepFamPaper σ hlst (ids := ids) s r v _ (lawAtPaper σ hlst (ids := ids) s v r _)
    rw [lawAtPaperB_baseFamLitAlg s v r]

end Tower

section Main

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (ids : List E)
  (B0 : Family E (targetProb 0))

/-- The faithful tree law at depth `s`. -/
def mainLawPaperB (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtPaperB σ hlst ids B0 s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawPaperB_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawPaperB σ hlst ids B0 s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact (lawAtPaperB σ hlst ids B0 s v s le_rfl V G _).2

theorem main_correctness_paperB (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawPaperB σ hlst ids B0 s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawPaperB σ hlst ids B0 s v G hpos hlam) (mainLawPaperB_guarantee σ hlst ids B0 s v G hpos hlam)
    hmin hlam (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  exact ⟨h1, h2, h5⟩

theorem main_correctness_paperB_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawPaperB σ hlst ids B0 s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawPaperB σ hlst ids B0 s v G hpos hlam) (trialsCount s)) ≤ W) :
    2 / 3 < (trials G (mainLawPaperB σ hlst ids B0 s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨-, -, h5⟩ := main_correctness_paperB σ hlst ids B0 s v G hpos hlam r
  set μ := trials G (mainLawPaperB σ hlst ids B0 s v G hpos hlam) (trialsCount s)
  set A := {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
    (trialsCount_pos s) ω = G.minCut}
  set C := {ω | 6 * W ≤ work ω}
  set P := {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
    (trialsCount_pos s) work W ω = G.minCut}
  have hsub : A ⊆ P ∪ C := by
    intro ω hω
    by_cases hc : 6 * W ≤ work ω
    · exact Or.inr hc
    · left
      show cappedOut _ _ _ _ _ _ _ ω = _
      unfold cappedOut
      simp only [hc, ite_false]
      exact hω
  have hA : μ.real A ≤ μ.real P + μ.real C :=
    (measureReal_mono hsub).trans (measureReal_union_le P C)
  have hC := cap_prob_le μ work hwm hW0 hWt hW
  linarith

/-- The complete procedure's law with the faithful tower. -/
noncomputable def finalLawPaperB (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLawPaperB σ hlst ids B0 s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (finalLawPaperB σ hlst ids B0 s v G hpos hV) := by
  unfold finalLawPaperB; split_ifs <;> infer_instance

/-- **Main correctness theorem with the faithful tower.** -/
theorem main_faithful_paperB_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawPaperB σ hlst ids B0 s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawPaperB σ hlst ids B0 s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawPaperB σ hlst ids B0 s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} := by
  refine ⟨finalOut_isCut G hV r s work W, minCut_le_finalOut G hV r s work W, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hL : finalLawPaperB σ hlst ids B0 s v G hpos hV =
        trials G (mainLawPaperB σ hlst ids B0 s v G hpos hlam) (trialsCount s) := by
      rw [finalLawPaperB, dite_eq_left h]
    rw [hL] at hwm hW
    have hm := main_correctness_paperB_cap σ hlst ids B0 s v G hpos hlam r work W hwm hW0 hWt hW
    have hset : {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} =
        {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) work W ω = G.minCut} := by
      ext ω; simp [finalOut, dite_eq_left h]
    rw [hset, hL]
    exact hm
  · have : {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} = Set.univ := by
      ext ω
      simp [finalOut, dite_eq_right h, minCut_eq_zero_of_not_spans G h]
    rw [this, probReal_univ]
    norm_num

end Main


section TowerClose

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) {lst : Finset E → List E} (ids : List E)
variable (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)


/-- **The one-call tower.** Let the machine's laws `M r` (families of tree laws, any guarantee
parameter) satisfy: depth `0` is `ε₀`-close to the base family, and each machine level is
`δ_r`-close to the faithful step applied to the machine's own depth-`r` laws (`stepRefPaper`). Then
depth `r ≤ s` is within `ε₀ + ∑_{l<r} δ_l` of the paper-cell tower `lawAtPaperB B0` on every
instance. -/
theorem tower_close_paperB (B0 : Family E (targetProb 0)) (s : ℕ) (v : ℕ → ℕ) {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r))
    {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (h0 : FamClose (M 0) B0 ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRefPaper σ lst ids s r v (M r) H hH) (δ r)) :
    ∀ r (hr : r ≤ s), FamClose (M r) (lawAtPaperB σ hlst ids B0 s v r hr)
      (ε₀ + ∑ l ∈ Finset.range r, δ l) := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    exact h0
  | succ r ih =>
    intro hr W _ _ H hH
    have hprev := ih (by omega)
    have hm := hstep r (by omega) W H hH
    show Close (M (r + 1) W H hH).1.μ
      (stepFamPaper σ hlst (ids := ids) s r v (by omega) (lawAtPaperB σ hlst ids B0 s v r (by omega)) W H hH).1.μ _
    unfold stepFamPaper stepRefPaper at *
    by_cases hlam : 0 < H.minCut
    · simp only [hlam, ↓reduceDIte] at hm ⊢
      have hc := close_rawStepPaper σ lst ids s r v hprev H hH
      refine (Close.trans hm hc).mono (le_of_eq ?_)
      rw [Finset.sum_range_succ]; ring
    · simp only [hlam, ↓reduceDIte] at hm ⊢
      exact hm.mono (by rw [Finset.sum_range_succ]; exact le_add_self.trans le_add_self)

/-- **Closeness to the faithful main law.** Under the hypotheses of `tower_close_mst`, the machine's
depth-`s` law on `G` is within `ε₀ + ∑_{l<s} δ_l` of `mainLawPaperB`. -/
theorem close_mainLawPaperB (B0 : Family E (targetProb 0)) {V : Type} [Fintype V] [DecidableEq V] (s : ℕ) (v : ℕ → ℕ)
    {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r)) {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞}
    (h0 : FamClose (M 0) B0 ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRefPaper σ lst ids s r v (M r) H hH) (δ r))
    (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (hG : Good G) :
    Close (M s V G hG).1.μ (mainLawPaperB σ hlst ids B0 s v G hpos hlam).μ
      (ε₀ + ∑ l ∈ Finset.range s, δ l) :=
  tower_close_paperB σ ids hlst B0 s v M h0 hstep s le_rfl V G hG

/-- **`hclose` from the machine family.** If the law of the machine's tree map `tr` on `G` is the
machine's depth-`s` law `M s` (on every `Good` proof), the tower hypotheses give the closeness
hypothesis `hclose` of `MainTheoremMachineMST.machine_prog_two_thirds_logG` against `mainLawPaperB`,
with `ε = ε₀ + ∑_{l<s} δ_l`. -/
theorem hclose_of_family_paper (B0 : Family E (targetProb 0)) {V : Type} [Fintype V] [DecidableEq V]
    (s : ℕ) (v : ℕ → ℕ) {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r)) {ε₀ : ℝ≥0∞}
    {δ : ℕ → ℝ≥0∞} (h0 : FamClose (M 0) B0 ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRefPaper σ lst ids s r v (M r) H hH) (δ r))
    (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V)
    {tr : (ℕ → Bool) → Finset E}
    (htrM : ∀ hG : Good G, ExactMinCut.Model.coins.map tr = (M s V G hG).1.μ) :
    ∀ h : G.Spans univ, Close (ExactMinCut.Model.coins.map tr)
      (mainLawPaperB σ hlst ids B0 s v G hpos (minCut_pos_of_spans G hpos hV h)).μ
      (ε₀ + ∑ l ∈ Finset.range s, δ l) := by
  intro h
  have hlam := minCut_pos_of_spans G hpos hV h
  have hG : Good G := ⟨Fintype.card_pos_iff.1 (by omega), hpos, Or.inr hlam⟩
  rw [htrM hG]
  exact close_mainLawPaperB σ ids hlst B0 s v M h0 hstep G hpos hlam hG

end TowerClose


/-! ### The base `baseFamLitAlg`: the tower `lawAtPaper` -/

section MainBase

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (ids : List E)

/-- The paper-cell tree law at depth `s` (base `baseFamLitAlg`). -/
abbrev mainLawPaper (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  mainLawPaperB σ hlst ids baseFamLitAlg s v G hpos hlam

/-- `mainLawPaper` is the tower `lawAtPaper` at depth `s`. -/
theorem mainLawPaper_eq (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) :
    haveI := nonempty_edges_of_minCut_pos hlam
    mainLawPaper σ hlst ids s v G hpos hlam =
      (lawAtPaper σ hlst (ids := ids) s v s le_rfl V G
        ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
          Or.inr hlam⟩).1 := by
  have := nonempty_edges_of_minCut_pos hlam
  show (lawAtPaperB σ hlst ids baseFamLitAlg s v s le_rfl V G _).1 = _
  rw [lawAtPaperB_baseFamLitAlg]

lemma mainLawPaper_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawPaper σ hlst ids s v G hpos hlam) (targetProb s) :=
  mainLawPaperB_guarantee σ hlst ids baseFamLitAlg s v G hpos hlam

theorem main_correctness_paper (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawPaper σ hlst ids s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} :=
  main_correctness_paperB σ hlst ids baseFamLitAlg s v G hpos hlam r

theorem main_correctness_paper_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawPaper σ hlst ids s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawPaper σ hlst ids s v G hpos hlam) (trialsCount s)) ≤ W) :
    2 / 3 < (trials G (mainLawPaper σ hlst ids s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} :=
  main_correctness_paperB_cap σ hlst ids baseFamLitAlg s v G hpos hlam r work W hwm hW0 hWt hW

/-- The complete procedure's law with the paper-cell tower. -/
abbrev finalLawPaper (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  finalLawPaperB σ hlst ids baseFamLitAlg s v G hpos hV

/-- **Main correctness theorem with the paper-cell tower.** -/
theorem main_faithful_paper_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawPaper σ hlst ids s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawPaper σ hlst ids s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawPaper σ hlst ids s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_faithful_paperB_all σ hlst ids baseFamLitAlg s v G hpos hV r work W hwm hW0 hWt hW

end MainBase

section TowerBase

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) {lst : Finset E → List E} (ids : List E)
variable (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **The one-call tower against `lawAtPaper`.** -/
theorem tower_close_paper (s : ℕ) (v : ℕ → ℕ) {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r))
    {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (h0 : FamClose (M 0) (baseFamLitAlg (E := E)) ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRefPaper σ lst ids s r v (M r) H hH) (δ r)) :
    ∀ r (hr : r ≤ s), FamClose (M r) (lawAtPaper σ hlst (ids := ids) s v r hr)
      (ε₀ + ∑ l ∈ Finset.range r, δ l) := by
  intro r hr
  rw [← lawAtPaperB_baseFamLitAlg σ hlst ids s v r hr]
  exact tower_close_paperB σ ids hlst baseFamLitAlg s v M h0 hstep r hr

/-- **Closeness to the paper-cell main law.** -/
theorem close_mainLawPaper {V : Type} [Fintype V] [DecidableEq V] (s : ℕ) (v : ℕ → ℕ)
    {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r)) {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞}
    (h0 : FamClose (M 0) (baseFamLitAlg (E := E)) ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRefPaper σ lst ids s r v (M r) H hH) (δ r))
    (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (hG : Good G) :
    Close (M s V G hG).1.μ (mainLawPaper σ hlst ids s v G hpos hlam).μ
      (ε₀ + ∑ l ∈ Finset.range s, δ l) :=
  close_mainLawPaperB σ ids hlst baseFamLitAlg s v M h0 hstep G hpos hlam hG

end TowerBase

section EdgeId

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **The faithful main theorem over the paper's §8.2 cells**, edges `Fin m`: occurrences and tree
ties ordered by edge identifier, initial trees the maximum spanning tree of the step's own
priorities with the identifier tie-break (`ids = List.finRange m`), and every edge's occurrences
generated on its own cells `L k/(τ_e 2D 2^r)`. For every multigraph with positive capacities and at
least two vertices, the complete capped procedure always returns a cut capacity (`≥ λ`) and returns
`λ` with probability `> 2/3`, given the expected-work bound. -/
theorem main_faithful_paper (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ (Fin m) s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work
      (finalLawPaper (sigmaOf LevelStopE.eId) (mem_idL (m := m)) (List.finRange m) s v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawPaper (sigmaOf LevelStopE.eId) (mem_idL (m := m))
      (List.finRange m) s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawPaper (sigmaOf LevelStopE.eId) (mem_idL (m := m)) (List.finRange m) s v G
        hpos hV).real {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_faithful_paper_all (sigmaOf LevelStopE.eId) mem_idL (List.finRange m) s v G hpos hV r work W
    hwm hW0 hWt hW

end EdgeId

end

end ExactMinCut.PaperMain

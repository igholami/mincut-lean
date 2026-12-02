import Mathlib
import ExactMinCut.MainTheoremMST
import ExactMinCut.DepthMix

/-!
# The one-call tower: the faithful step is Lipschitz in its family

Paper reference: §10 (the recursion: one predecessor call per level), Theorem 9.9.

With the faithful tower `MSTMain.lawAtMST` (one predecessor call per level), the error of a machine
realization adds up over the levels: `ε_{r+1} = ε_r + δ_r`. That is the one-call case of
`DepthMix.tower_close`, without the factor 2. This file proves the Lipschitz property of the faithful
step in its family and the resulting tower bound.

* `close_avg`, `close_sum_pmf`: closeness survives averages and PMF mixtures.
* `KClose`, `kerM` (the step's kernel as a measure), `close_kerM`, `lintegral_kerM`,
  `lintegral_algMeasureSA` (the step's law integrates as the cell average of kernel integrals; the
  swap uses `aem_selListAll`).
* **`close_algMeasureSA`, `close_algLawSO`, `close_algOuterSel`**: the step (fixed configuration,
  relabelled, then mixed over the priorities with any initial-tree selection) is `1`-Lipschitz in
  its forest kernel. The lift `F ∪ ·`, the uniform index and the cell and priority mixtures are
  all averages or deterministic maps (`kclose_relK` for the relabelling).
* `FamClose`, `kclose_kernelOf`, `rawStepMST` (the faithful step on any family, e.g. the machine's
  inner laws), `algStepMST_eq_raw`, **`close_rawStepMST`**: the faithful step is `1`-Lipschitz in
  its family.
* `stepRef` (the reference law for a machine level: the faithful step on the machine's own inner
  laws, or the point mass when `λ = 0`).
* **`tower_close_mst`**: if the machine's depth-`0` laws are `ε₀`-close to the base family and every
  machine level is `δ_r`-close to `stepRef` of the machine's depth-`r` laws, then depth `r` is
  within `ε₀ + ∑_{l<r} δ_l` of `lawAtMST` on every instance.
* **`close_mainLawMST`**: the hypothesis `hclose` of
  `MainTheoremMachineMST.machine_prog_two_thirds_log_mst` reduces to these per-level hypotheses.

**Not covered.** The per-level machine closeness `hstep` (the level step itself, `LevelStep*`).
The identification of the machine's depth-`s` law with the law of the tree map `tr`. The base
closeness `h0`.
-/

namespace ExactMinCut.TowerMST

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Probability
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStep ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.StopMain ExactMinCut.StopExact ExactMinCut.OrderMain ExactMinCut.MSTMain
  ExactMinCut.Section10.RecursionProgram ExactMinCut.Section10.DepthConcrete
  ExactMinCut.Section10.LevelStopE4 ExactMinCut.Section09.CompSched
open scoped ENNReal NNReal

noncomputable section

/-! ### Closeness of averages and mixtures -/

section Basic

variable {α : Type*} [MeasurableSpace α]

/-- **Averages of close laws are close.** -/
theorem close_avg {K : ℕ} (hK : 0 < K) {μ ν : Fin K → Measure α} {ε : ℝ≥0∞}
    (h : ∀ i, Close (μ i) (ν i) ε) :
    Close ((K : ℝ≥0∞)⁻¹ • ∑ i, μ i) ((K : ℝ≥0∞)⁻¹ • ∑ i, ν i) ε := by
  have hK' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK.ne'
  have hKt : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have hc : (K : ℝ≥0∞)⁻¹ * K = 1 := ENNReal.inv_mul_cancel hK' hKt
  have key : ∀ (a b : Fin K → Measure α), (∀ i, ∀ f : α → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
      ∫⁻ x, f x ∂(a i) ≤ ∫⁻ x, f x ∂(b i) + ε) → ∀ f : α → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
      ∫⁻ x, f x ∂((K : ℝ≥0∞)⁻¹ • ∑ i, a i) ≤ ∫⁻ x, f x ∂((K : ℝ≥0∞)⁻¹ • ∑ i, b i) + ε := by
    intro a b hab f hf h1
    rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_finsetSum_measure,
      lintegral_finsetSum_measure]
    calc (K : ℝ≥0∞)⁻¹ • ∑ i, ∫⁻ x, f x ∂(a i) ≤ (K : ℝ≥0∞)⁻¹ • ∑ i, (∫⁻ x, f x ∂(b i) + ε) := by
          gcongr with i; exact hab i f hf h1
      _ = (K : ℝ≥0∞)⁻¹ • ∑ i, ∫⁻ x, f x ∂(b i) + (K : ℝ≥0∞)⁻¹ * K * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add]; ring
      _ = _ := by rw [hc, one_mul]
  exact fun f hf h1 => ⟨key μ ν (fun i => fun f hf h1 => (h i f hf h1).1) f hf h1,
    key ν μ (fun i => fun f hf h1 => (h i f hf h1).2) f hf h1⟩

/-- **Mixtures (by one PMF) of close laws are close.** -/
theorem close_sum_pmf {Ω : Type*} (ν : PMF Ω) {μ μ' : Ω → Measure α} {ε : ℝ≥0∞}
    (h : ∀ ω, Close (μ ω) (μ' ω) ε) :
    Close (Measure.sum fun ω => ν ω • μ ω) (Measure.sum fun ω => ν ω • μ' ω) ε := by
  have key : ∀ (a b : Ω → Measure α), (∀ ω, ∀ f : α → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
      ∫⁻ x, f x ∂(a ω) ≤ ∫⁻ x, f x ∂(b ω) + ε) → ∀ f : α → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
      ∫⁻ x, f x ∂(Measure.sum fun ω => ν ω • a ω) ≤
        ∫⁻ x, f x ∂(Measure.sum fun ω => ν ω • b ω) + ε := by
    intro a b hab f hf h1
    rw [lintegral_sum_measure, lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, smul_eq_mul]
    calc ∑' ω, ν ω * ∫⁻ x, f x ∂(a ω) ≤ ∑' ω, ν ω * (∫⁻ x, f x ∂(b ω) + ε) :=
          ENNReal.tsum_le_tsum fun ω => by gcongr; exact hab ω f hf h1
      _ = ∑' ω, ν ω * ∫⁻ x, f x ∂(b ω) + ∑' ω, ν ω * ε := by
          simp_rw [mul_add]; exact ENNReal.tsum_add
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact fun f hf h1 => ⟨key μ μ' (fun ω => fun f hf h1 => (h ω f hf h1).1) f hf h1,
    key μ' μ (fun ω => fun f hf h1 => (h ω f hf h1).2) f hf h1⟩

end Basic

/-! ### The step is Lipschitz in its kernel -/

section Step

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {p p' : ℝ}

/-- Kernels are `ε`-close if all their quotient laws are. -/
def KClose (P : ForestKernel G p) (P' : ForestKernel G p') (ε : ℝ≥0∞) : Prop :=
  ∀ F, Close (P.law F).μ (P'.law F).μ ε

/-- The kernel of the step as a measure. -/
def kerM (K : ℕ) (P : ForestKernel G p) (l : List (Event E)) : Measure (Finset E) :=
  (K : ℝ≥0∞)⁻¹ • ∑ i : Fin K, (liftF P l i).μ

omit [Nonempty E] in
lemma kerM_apply (K : ℕ) (P : ForestKernel G p) (l : List (Event E)) (A : Set (Finset E)) :
    kerM K P l A = kerL K P l A := by
  simp [kerM, kerL, Finset.sum_apply]

omit [Nonempty E] in
lemma close_kerM {K : ℕ} (hK : 0 < K) {P : ForestKernel G p} {P' : ForestKernel G p'}
    {ε : ℝ≥0∞} (h : KClose P P' ε) (l : List (Event E)) :
    Close (kerM K P l) (kerM K P' l) ε :=
  close_avg hK fun i => (h _).map (measurable_from_top (f := (forest G i l ∪ ·)))

omit [Nonempty E] in
/-- The lintegral of a function on `Finset E` against the step's kernel. -/
lemma lintegral_kerM (K : ℕ) (P : ForestKernel G p) (l : List (Event E))
    (f : Finset E → ℝ≥0∞) : ∫⁻ x, f x ∂(kerM K P l) = ∑ T, f T * kerL K P l {T} := by
  rw [lintegral_fintype]
  simp_rw [kerM_apply]

variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {δ : ℝ} (lst : Finset E → List E)

/-- The step's law, integrated against `f`, is the cell average of the kernel integrals. -/
lemma lintegral_algMeasureSA (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (K : ℕ) (qc : ℝ)
    (P : ForestKernel G p) (f : Finset E → ℝ≥0∞) :
    ∫⁻ x, f x ∂(algMeasureSA lst K qc Γ Tr τ P) =
      ∫⁻ ω, ∫⁻ x, f x ∂(kerM K P (selListAll lst G K qc Γ Tr τ ω)) ∂(cellLaw Γ G.cap) := by
  rw [lintegral_fintype]
  simp_rw [algMeasureSA_apply lst hΓ hδ K qc P, lintegral_kerM]
  rw [lintegral_finsetSum' _ fun T _ => (aem_selListAll (lst := lst) hΓ hδ G K qc G.cap_nonneg
    (fun l => f T * kerL K P l {T}))]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact (lintegral_const_mul'' _ (aem_selListAll (lst := lst) hΓ hδ G K qc G.cap_nonneg
    (fun l => kerL K P l {T}))).symm

/-- **The step's law is Lipschitz in its kernel** (fixed initial trees and times). -/
theorem close_algMeasureSA (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) {K : ℕ} (hK : 0 < K)
    (qc : ℝ) {P : ForestKernel G p} {P' : ForestKernel G p'} {ε : ℝ≥0∞} (h : KClose P P' ε) :
    Close (algMeasureSA lst K qc Γ Tr τ P) (algMeasureSA lst K qc Γ Tr τ P') ε := by
  have := (inferInstance : IsProbabilityMeasure (cellLaw Γ G.cap))
  have key : ∀ {q q' : ℝ} (a : ForestKernel G q) (b : ForestKernel G q'),
      (∀ l, ∀ f : Finset E → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
        ∫⁻ x, f x ∂(kerM K a l) ≤ ∫⁻ x, f x ∂(kerM K b l) + ε) →
      ∀ f : Finset E → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
        ∫⁻ x, f x ∂(algMeasureSA lst K qc Γ Tr τ a) ≤
          ∫⁻ x, f x ∂(algMeasureSA lst K qc Γ Tr τ b) + ε := by
    intro q q' a b hab f hf h1
    rw [lintegral_algMeasureSA lst hΓ hδ K qc a, lintegral_algMeasureSA lst hΓ hδ K qc b]
    calc ∫⁻ ω, ∫⁻ x, f x ∂(kerM K a (selListAll lst G K qc Γ Tr τ ω)) ∂(cellLaw Γ G.cap)
        ≤ ∫⁻ ω, (∫⁻ x, f x ∂(kerM K b (selListAll lst G K qc Γ Tr τ ω)) + ε)
            ∂(cellLaw Γ G.cap) := lintegral_mono fun ω => hab _ f hf h1
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
  exact fun f hf h1 =>
    ⟨key P P' (fun l f hf h1 => (close_kerM hK h l f hf h1).1) f hf h1,
      key P' P (fun l f hf h1 => (close_kerM hK h l f hf h1).2) f hf h1⟩

/-- Relabelled kernels stay close. -/
lemma kclose_relK (σ : E ≃ E) {P : ForestKernel G p} {P' : ForestKernel G p'} {ε : ℝ≥0∞}
    (h : KClose P P' ε) : KClose (relK σ P) (relK σ P') ε := fun F => by
  rw [relK_mu, relK_mu]
  exact (h _).map (measurable_from_top (f := Finset.map σ.symm.toEmbedding))

/-- **The step with occurrence order `σ ∘ slotEdge` is Lipschitz in its kernel.** -/
theorem close_algLawSO (σ : E ≃ E) {K : ℕ} (hK : 1 ≤ K)
    (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (qc : ℝ) (Tr : Finset E) (τ : E → ℝ)
    {P : ForestKernel G p} {P' : ForestKernel G p'} {ε : ℝ≥0∞} (h : KClose P P' ε) :
    Close (algLawSO σ lst hK hΓ qc Tr τ P).μ (algLawSO σ lst hK hΓ qc Tr τ P').μ ε := by
  show Close ((algMeasureSA (lstr σ lst) K qc (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
      (fun b => τ (σ b)) (relK σ P)).map (Finset.map σ.toEmbedding))
    ((algMeasureSA (lstr σ lst) K qc (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
      (fun b => τ (σ b)) (relK σ P')).map (Finset.map σ.toEmbedding)) ε
  exact (close_algMeasureSA (G := relabelG G σ) (lstr σ lst) (fun a => hΓ (σ a)) (mesh_lt_one hK)
    (by omega) qc (kclose_relK σ h)).map (measurable_from_top (f := Finset.map σ.toEmbedding))

/-- **The faithful outer step (any initial-tree selection) is Lipschitz in its kernel.** -/
theorem close_algOuterSel (σ : E ≃ E) {K : ℕ} (hK : 1 ≤ K)
    (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hpos : ∀ a, 0 < G.cap a) (qc : ℝ)
    (sel : (E → ℕ) × (E → E) → Finset E) {P : ForestKernel G p} {P' : ForestKernel G p'}
    {ε : ℝ≥0∞} (h : KClose P P' ε) :
    Close (algOuterSel σ lst hK hΓ hpos qc sel P).μ (algOuterSel σ lst hK hΓ hpos qc sel P').μ ε := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  exact close_sum_pmf (nuU G.cap hpos) fun ω =>
    close_algLawSO lst σ hK hΓ qc (sel ω) (timesU G.cap K ω) h

end Step

/-! ### The one-call tower -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- Two families are `ε`-close if their laws are on every instance. -/
def FamClose {q q' : ℝ} (F : Family E q) (F' : Family E q') (ε : ℝ≥0∞) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H),
    Close (F W H hH).1.μ (F' W H hH).1.μ ε

omit [Nonempty E] in
lemma kclose_kernelOf {q q' : ℝ} {F : Family E q} {F' : Family E q'} {ε : ℝ≥0∞}
    (h : FamClose F F' ε) {W : Type} [Fintype W] [DecidableEq W] {H : Multigraph W E}
    (hH : Good H) : KClose (kernelOf F hH) (kernelOf F' hH) ε := fun _ => h _ _ _

variable (σ : E ≃ E) (lst : Finset E → List E) (ids : List E)

/-- The faithful step applied to **any** family (e.g. the machine's inner laws). -/
def rawStepMST (s r : ℕ) (v : ℕ → ℕ) {q : ℝ} (prev : Family E q) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hH : Good H) : TreeLaw H :=
  algOuterSel σ lst (one_le_Kof s r v) (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v))
    (fun _ => grid_ok _ (one_le_Kof s r v)) hH.2.1 (qcOf W s r v)
    (mstSel H (Kof towerC s r v) ids) (kernelOf prev hH)

lemma algStepMST_eq_raw (s r : ℕ) (v : ℕ → ℕ) (prev : Family E (targetProb r)) {W : Type}
    [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H) :
    algStepMST σ ids lst s r v prev H hH = rawStepMST σ lst ids s r v prev H hH := rfl

/-- **The faithful step is `1`-Lipschitz in its family.** -/
theorem close_rawStepMST (s r : ℕ) (v : ℕ → ℕ) {q q' : ℝ} {F : Family E q} {F' : Family E q'}
    {ε : ℝ≥0∞} (h : FamClose F F' ε) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hH : Good H) :
    Close (rawStepMST σ lst ids s r v F H hH).μ (rawStepMST σ lst ids s r v F' H hH).μ ε :=
  close_algOuterSel lst σ (one_le_Kof s r v) _ hH.2.1 _ _ (kclose_kernelOf h hH)

/-- The reference law for a machine level whose inner laws are the family `F`: the faithful step on
`F` (on graphs with `λ > 0`), the point mass otherwise (as in `stepFamMST`). -/
def stepRef (s r : ℕ) (v : ℕ → ℕ) {q : ℝ} (F : Family E q) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hH : Good H) : Measure (Finset E) :=
  if hlam : 0 < H.minCut then (rawStepMST σ lst ids s r v F H hH).μ
  else (diracLaw H (card_one_of_good hH hlam)).μ

variable {lst} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **The one-call tower.** Let the machine's laws `M r` (families of tree laws, any guarantee
parameter) satisfy: depth `0` is `ε₀`-close to the base family, and each machine level is
`δ_r`-close to the faithful step applied to the machine's own depth-`r` laws (`stepRef`). Then
depth `r ≤ s` is within `ε₀ + ∑_{l<r} δ_l` of the faithful tower `lawAtMST` on every instance. -/
theorem tower_close_mst (s : ℕ) (v : ℕ → ℕ) {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r))
    {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (h0 : FamClose (M 0) (baseFamLitAlg (E := E)) ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRef σ lst ids s r v (M r) H hH) (δ r)) :
    ∀ r (hr : r ≤ s), FamClose (M r) (lawAtMST σ hlst ids s v r hr)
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
      (stepFamMST σ hlst ids s r v (by omega) (lawAtMST σ hlst ids s v r (by omega)) W H hH).1.μ _
    unfold stepFamMST stepRef at *
    by_cases hlam : 0 < H.minCut
    · simp only [hlam, ↓reduceDIte] at hm ⊢
      have hc := close_rawStepMST σ lst ids s r v hprev H hH
      refine (Close.trans hm hc).mono (le_of_eq ?_)
      rw [Finset.sum_range_succ]; ring
    · simp only [hlam, ↓reduceDIte] at hm ⊢
      exact hm.mono (by rw [Finset.sum_range_succ]; exact le_add_self.trans le_add_self)

/-- **Closeness to the faithful main law.** Under the hypotheses of `tower_close_mst`, the machine's
depth-`s` law on `G` is within `ε₀ + ∑_{l<s} δ_l` of `mainLawMST` — the hypothesis `hclose` of
`MainTheoremMachineMST.machine_prog_two_thirds_log_mst`. -/
theorem close_mainLawMST {V : Type} [Fintype V] [DecidableEq V] (s : ℕ) (v : ℕ → ℕ)
    {qf : ℕ → ℝ} (M : (r : ℕ) → Family E (qf r)) {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞}
    (h0 : FamClose (M 0) (baseFamLitAlg (E := E)) ε₀)
    (hstep : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), Close (M (r + 1) W H hH).1.μ (stepRef σ lst ids s r v (M r) H hH) (δ r))
    (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (hG : Good G) :
    Close (M s V G hG).1.μ (mainLawMST σ hlst ids s v G hpos hlam).μ
      (ε₀ + ∑ l ∈ Finset.range s, δ l) :=
  tower_close_mst σ ids hlst s v M h0 hstep s le_rfl V G hG

end Tower

end

end ExactMinCut.TowerMST

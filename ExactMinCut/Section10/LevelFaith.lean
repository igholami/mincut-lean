import Mathlib
import ExactMinCut.Section10.LevelStepM

/-!
# The faithful level as a measure, and the machine level against it

## Results

* `close_of_some`: let `μ` be a probability law on `Option α` and `A` a functional with
  `A 1 = 1`. If `μ` is `e`-close to `A` on all `[0,1]`-valued functionals vanishing at `none`, and
  `ν`'s integrals are `A` of the restriction to `some`, then `μ` and `ν` are `2e`-close. The
  machine's `none`-mass is at most `e`.
* `selR`, `outR`, `cellR`, `faithW`, **`faithLaw`**: the faithful level law of one draw (tree set
  `Tr`, times `τ`, horizon `x`) as a measure on `Option (index, forest)`. It is a countable sum of
  point masses with weights given by integrals over the relabelled cell law. Measurability comes
  from `StopMain.aem_selListL` (`aem_outR`).
  * `lintegral_faithLaw`: its integrals are `∫ K⁻¹ Σ_i F(some (i, forest …))`.
  * `faithLaw_prob`: it is a probability measure.
  * **`lintegral_faithLaw_alg`**: its integrals are the faithful stop-exact step's expectations on
    `G` (occurrence order `slotEdgeE eId`), via `LevelStopE4.faithful_transport`.
* `κF`, **`stepFaith`**: draw priorities from `priR m` (law `priLaw m`), then the faithful level
  law of that draw (tree set `TrL l`, tree times of `l`, horizon `x = gIdx zx`).
* **`levelStepH2_close_faithful`**: for any tree-flag stage of the `hmst` shape,
  `Close (law of levelStepH) (stepFaith …) (P[badPriH] + errSupF + P[badPriH])`. The per-draw step
  combines `levelStopE_outMap_faithful` (horizon matched by `jx_relabel`) with `close_of_some`;
  the integration over priorities is `seq_close_off`.
* **`levelStepM_close_faithful`**: the same with the machine MST stage, so the initial tree is
  `trM l = mstSel Gr K (finRange m)` of the sampled priorities, `algStepMST`'s.
* `errSupF_le`: `errSupF ≤ 2·(2·errB + Σ_a cap a · t₀)`. With `coins_badPriH_le`, the total
  error is explicit.

## Not done

* (a) The horizon-`x` selection (`selListL … x`) versus the all-time selection `selListAllO` of
  `stepRef`. They agree when the bound is met by `x` (`StopExact.selListAll_eq_selListL`). The
  meeting probability is bounded by `StopExact.alg_meet` at `x = xT K λ`, which needs `D = 1024K`,
  the trees filtered at `xT`, the standard occurrence order, and a transfer of the meeting event to
  the horizon `gIdx zx ≥ xT`.
* (d) The copy, inner-call and lift composition.
-/

namespace ExactMinCut.Section10.LevelFaith

open MeasureTheory ExactMinCut.Graph ExactMinCut.Section09 ExactMinCut.Section09.AllCells
open ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched ExactMinCut.Section08
open ExactMinCut.Section10.RecursionProgram (Close)
open scoped ENNReal

noncomputable section

/-! ## Closeness from functionals vanishing at `none` -/

section Some

variable {α : Type}

/-- If a probability law `μ` on `Option α` is `e`-close to a functional `A` (with `A 1 = 1`) on
all `[0,1]`-valued functionals vanishing at `none`, and `ν`'s integrals are `A` of the restriction
to `some`, then `μ` and `ν` are `2e`-close. -/
theorem close_of_some (μ ν : Measure (Option α)) [IsProbabilityMeasure μ]
    (A : (α → ℝ≥0∞) → ℝ≥0∞) {e : ℝ≥0∞}
    (hν : ∀ F : Option α → ℝ≥0∞, ∫⁻ o, F o ∂ν = A (fun a => F (some a)))
    (hA1 : A (fun _ => 1) = 1)
    (hb : ∀ φ : α → ℝ≥0∞, (∀ q, φ q ≤ 1) →
      ∫⁻ o, o.elim 0 φ ∂μ ≤ A φ + e ∧ A φ ≤ ∫⁻ o, o.elim 0 φ ∂μ + e) :
    Close μ ν (e + e) := by
  have hmeas : ∀ g : Option α → ℝ≥0∞, Measurable g := fun g => Measurable.of_discrete
  -- the mass of `none`
  have hsplit : ∫⁻ o, (o.elim 0 (fun _ => 1) : ℝ≥0∞) ∂μ + μ {none} = 1 := by
    have h1 : ∀ o : Option α, (1 : ℝ≥0∞) = o.elim 0 (fun _ => 1) + ({none} : Set (Option α)).indicator 1 o := by
      intro o; cases o <;> simp
    have e1 : ∫⁻ o, (o.elim 0 (fun _ => 1) + ({none} : Set (Option α)).indicator 1 o : ℝ≥0∞) ∂μ
        = 1 := by
      rw [show (fun o : Option α => (o.elim 0 (fun _ => 1) +
          ({none} : Set (Option α)).indicator 1 o : ℝ≥0∞)) = fun _ => 1 from
        funext fun o => (h1 o).symm]
      simp
    rw [lintegral_add_left (hmeas _), lintegral_indicator_one (measurableSet_singleton _)] at e1
    exact e1
  have hnone : μ {none} ≤ e := by
    have h := (hb (fun _ => 1) (fun _ => le_rfl)).2
    rw [hA1] at h
    have hfin : ∫⁻ o, (o.elim 0 (fun _ => 1) : ℝ≥0∞) ∂μ ≠ ⊤ := by
      intro ht; rw [ht, top_add] at hsplit; exact ENNReal.top_ne_one hsplit
    exact (ENNReal.add_le_add_iff_left hfin).1 (le_trans (le_of_eq hsplit) h)
  intro F hF hF1
  set φ : α → ℝ≥0∞ := fun a => F (some a) with hφ
  have hφ1 : ∀ q, φ q ≤ 1 := fun q => hF1 _
  obtain ⟨b1, b2⟩ := hb φ hφ1
  rw [hν F]
  constructor
  · have hpt : ∀ o, F o ≤ o.elim 0 φ + ({none} : Set (Option α)).indicator 1 o := by
      intro o; cases o with
      | none => simpa using hF1 none
      | some a => simp [hφ]
    calc ∫⁻ o, F o ∂μ ≤ ∫⁻ o, (o.elim 0 φ + ({none} : Set (Option α)).indicator 1 o) ∂μ :=
          lintegral_mono hpt
      _ = ∫⁻ o, o.elim 0 φ ∂μ + μ {none} := by
          rw [lintegral_add_left (hmeas _), lintegral_indicator_one (measurableSet_singleton _)]
      _ ≤ (A φ + e) + e := add_le_add b1 hnone
      _ = A φ + (e + e) := by ring
  · have hpt : ∀ o, o.elim 0 φ ≤ F o := by
      intro o; cases o with
      | none => simp
      | some a => simp [hφ]
    calc A φ ≤ ∫⁻ o, o.elim 0 φ ∂μ + e := b2
      _ ≤ ∫⁻ o, F o ∂μ + e := by gcongr; exact hpt _
      _ ≤ ∫⁻ o, F o ∂μ + (e + e) := by gcongr; exact le_self_add

end Some


/-! ## The faithful level law of one draw, as a measure -/

section Faith

variable {n m : ℕ} [Nonempty (Fin m)]

/-- The selected list of the relabelled faithful step (horizon `x`). -/
def selR (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ) (qc : ℝ) (Tr : Finset (Fin m))
    (τ : Fin m → ℝ) (x : ℝ) (ω : Fin m × ℝ → ℕ) : List (Event (Fin m)) :=
  StopMain.selListL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
    (relabelG Gr (sigmaOf (LevelStopE.eId (m := m)))) K qc (fun _ : Fin m => gridSet 1 D)
    (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
    (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b)) ω x

/-- The (index, forest) output of copy `i` of the faithful step. -/
def outR (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ) (qc : ℝ) (Tr : Finset (Fin m))
    (τ : Fin m → ℝ) (x : ℝ) (i : ℕ) (ω : Fin m × ℝ → ℕ) : Option (ℕ × Finset (Fin m)) :=
  some (i, (forest (relabelG Gr (sigmaOf (LevelStopE.eId (m := m)))) i
    (selR Gr D K qc Tr τ x ω)).image (sigmaOf (LevelStopE.eId (m := m))))

/-- The relabelled cell law. -/
def cellR (D : ℕ) (cap : Fin m → ℝ) : Measure (Fin m × ℝ → ℕ) :=
  cellLaw (fun _ : Fin m => gridSet 1 D) (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b))

/-- The weight of an outcome. -/
def faithW (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ) (qc : ℝ) (Tr : Finset (Fin m))
    (τ : Fin m → ℝ) (cap : Fin m → ℝ) (x : ℝ) (o : Option (ℕ × Finset (Fin m))) : ℝ≥0∞ :=
  ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
    (if outR Gr D K qc Tr τ x i ω = o then (1 : ℝ≥0∞) else 0) ∂(cellR D cap)

/-- **The faithful level law** (index uniform in `K`, forest of the faithful stop-exact step with
horizon `x`), as a measure on `Option (index, forest)`. -/
def faithLaw (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ) (qc : ℝ) (Tr : Finset (Fin m))
    (τ : Fin m → ℝ) (cap : Fin m → ℝ) (x : ℝ) : Measure (Option (ℕ × Finset (Fin m))) :=
  Measure.sum fun o => faithW Gr D K qc Tr τ cap x o • Measure.dirac o

variable {Gr : Multigraph (Fin n) (Fin m)} {D K : ℕ} {qc : ℝ} {Tr : Finset (Fin m)}
  {τ : Fin m → ℝ} {cap : Fin m → ℝ} {x : ℝ}

lemma aem_outR (hD : 1 ≤ D) (hcap : ∀ a, 0 ≤ cap a) (hx : 0 < x)
    (g : List (Event (Fin m)) → ℝ≥0∞) :
    AEMeasurable (fun ω => g (selR Gr D K qc Tr τ x ω)) (cellR D cap) := by
  have hΓ : ∀ a : Fin m, IsGrid (1 / ((D : ℝ) + 1)) ((fun _ : Fin m => gridSet 1 D) a) :=
    fun _ => isGrid_gridSet one_pos hD
  have hδ : 1 / ((D : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  exact StopMain.aem_selListL (lst := LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
    hΓ hδ (relabelG Gr (sigmaOf (LevelStopE.eId (m := m)))) K qc (fun a => hcap _) hx g

/-- **Integrals against the faithful level law.** -/
theorem lintegral_faithLaw (hD : 1 ≤ D) (hcap : ∀ a, 0 ≤ cap a) (hx : 0 < x)
    (F : Option (ℕ × Finset (Fin m)) → ℝ≥0∞) :
    ∫⁻ o, F o ∂(faithLaw Gr D K qc Tr τ cap x) =
      ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K, F (outR Gr D K qc Tr τ x i ω) ∂(cellR D cap) := by
  have haem : ∀ o, AEMeasurable (fun ω => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      (if outR Gr D K qc Tr τ x i ω = o then (1 : ℝ≥0∞) else 0)) (cellR D cap) := fun o =>
    aem_outR hD hcap hx (fun L => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      (if some (i, (forest (relabelG Gr (sigmaOf (LevelStopE.eId (m := m)))) i L).image
        (sigmaOf (LevelStopE.eId (m := m)))) = o then (1 : ℝ≥0∞) else 0))
  unfold faithLaw
  rw [lintegral_sum_measure]
  have h1 : ∀ o, ∫⁻ a, F a ∂(faithW Gr D K qc Tr τ cap x o • Measure.dirac o) =
      ∫⁻ ω, F o * ((K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
        (if outR Gr D K qc Tr τ x i ω = o then (1 : ℝ≥0∞) else 0)) ∂(cellR D cap) := by
    intro o
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm, faithW,
      ← lintegral_const_mul'' _ (haem o)]
  simp_rw [h1]
  rw [← lintegral_tsum (fun o => (haem o).const_mul _)]
  refine lintegral_congr fun ω => ?_
  have hpt : ∀ o, F o * ((K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      (if outR Gr D K qc Tr τ x i ω = o then (1 : ℝ≥0∞) else 0)) =
      (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
        (if outR Gr D K qc Tr τ x i ω = o then F o else 0) := by
    intro o
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hpt]
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_eq_single (outR Gr D K qc Tr τ x i ω) (fun o ho => by simp [Ne.symm ho])]
  simp

lemma faithLaw_prob (hD : 1 ≤ D) (hcap : ∀ a, 0 ≤ cap a) (hx : 0 < x) (hK : 0 < K) :
    IsProbabilityMeasure (faithLaw Gr D K qc Tr τ cap x) := by
  constructor
  have h := lintegral_faithLaw (Gr := Gr) (qc := qc) (Tr := Tr) (τ := τ) (K := K) hD hcap hx
    (fun _ => 1)
  rw [lintegral_one] at h
  rw [h]
  have : IsProbabilityMeasure (cellR D cap) := by unfold cellR; infer_instance
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)]
  simp

/-- **The faithful level law is the faithful step on `G`.** Its integrals are the faithful
stop-exact step's expectations with occurrence order `slotEdgeE eId` (edge identifiers). -/
theorem lintegral_faithLaw_alg (hD : 1 ≤ D) (hcap : ∀ a, 0 ≤ cap a) (hx : 0 < x)
    (F : Option (ℕ × Finset (Fin m)) → ℝ≥0∞) :
    ∫⁻ o, F o ∂(faithLaw Gr D K qc Tr τ cap x) =
      ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
        F (some (i, forest Gr i (LevelStopE4.selListO (slotEdgeE LevelStopE.eId) idL
          (fun _ : Fin m => gridSet 1 D) Tr τ
          (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))).symm (fun s => s.toList))
          Gr K qc c x))) ∂(cellLaw (fun _ : Fin m => gridSet 1 D) cap) := by
  rw [lintegral_faithLaw hD hcap hx]
  have h := LevelStopE4.faithful_transport (sigmaOf (LevelStopE.eId (m := m))) idL
    (fun _ : Fin m => gridSet 1 D) Tr τ cap Gr K qc x (fun q => F (some q))
  have hs : (fun r => sigmaOf (LevelStopE.eId (m := m)) (slotEdge r)) =
      slotEdgeE (LevelStopE.eId (m := m)) := funext fun r => sigma_slotEdge _ r
  rw [hs] at h
  exact h

end Faith


/-! ## The level step against the faithful level law, integrated over the priorities -/

section Integrated



open ExactMinCut.Section10.LevelStep ExactMinCut.Section10.LevelStepLaw
open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.DepthProgram ExactMinCut.Section05
  ExactMinCut.Section10.RecursionProgram ExactMinCut.StopMain
  ExactMinCut.Section10.LevelStopProg ExactMinCut.Section09.CompSched
  ExactMinCut.Section10.LevelStopE3 ExactMinCut.Section10.LevelCost
  ExactMinCut.Section09.TieBreak ExactMinCut.Section10.LevelContract
  ExactMinCut.Section08.RunProgram ExactMinCut.Section09.EventGen
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section10.LevelForest
  ExactMinCut.Section10.LevelFull ExactMinCut.Section10.LevelStopLoop
  ExactMinCut.Section10.LevelStopE2 ExactMinCut.Section10.DepthConcrete
  ExactMinCut.Section10.DepthRun
open ExactMinCut.Section10.LevelInputs (priR)
open scoped ENNReal





open ExactMinCut.Section10.LevelStepH ExactMinCut.Section10.LevelStepM

variable {w : ℕ} {p : Program}

open Classical in
/-- The faithful level law of the draw `l` (tree set `TrL l`, tree times of `l`, horizon
`x = gIdx zx`); a point mass on `none` for draws violating the level's hypothesis. -/
def κF {n m : ℕ} [Nonempty (Fin m)] (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ) (qc : ℝ)
    (cap : Fin m → ℝ) (TrL : List ℕ → Finset (Fin m)) (t₀ : ℝ) (zx : ℤ) (l : List ℕ) :
    Measure (Option (ℕ × Finset (Fin m))) :=
  if GoodH K cap TrL t₀ l then faithLaw Gr D K qc (TrL l) (τL K cap l) cap (gIdx 1 D zx)
  else Measure.dirac none

lemma κF_prob {n m : ℕ} [Nonempty (Fin m)] {Gr : Multigraph (Fin n) (Fin m)} {D K : ℕ} {qc : ℝ}
    {cap : Fin m → ℝ} {TrL : List ℕ → Finset (Fin m)} {t₀ : ℝ} {zx : ℤ} (hD : 1 ≤ D)
    (hcap : ∀ a, 0 ≤ cap a) (hK : 0 < K) (hx : 0 < gIdx 1 D zx) (l : List ℕ) :
    IsProbabilityMeasure (κF Gr D K qc cap TrL t₀ zx l) := by
  unfold κF
  split_ifs
  · exact faithLaw_prob hD hcap hx hK
  · exact Measure.dirac.isProbabilityMeasure

/-- **The faithful level law integrated over the priorities**: priorities `l` from `priR m`
(law `priLaw m`, the faithful `priorityLaw`), then the faithful level law of `l`. -/
def stepFaith {n m : ℕ} [Nonempty (Fin m)] (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ) (qc : ℝ)
    (cap : Fin m → ℝ) (TrL : List ℕ → Finset (Fin m)) (t₀ : ℝ) (zx : ℤ) (pos : ℕ) :
    Measure (Option (ℕ × Finset (Fin m))) :=
  (coins.map (rOut (priR m) pos)).bind fun o =>
    o.elim (Measure.dirac none) (κF Gr D K qc cap TrL t₀ zx)

/-- The per-draw error against the faithful level, uniformly: twice
`2·(P[Bad] + P[¬Fits]) + Σ_a cap a · t₀`. -/
def errSupF (w : ℕ) {m : ℕ} [Nonempty (Fin m)] (D K M Bk Ev OB : ℕ) (hK : 0 < K)
    (cap : Fin m → ℝ) (TrL : List ℕ → Finset (Fin m)) (t₀ : ℝ) (zx : ℤ) : ℝ≥0∞ :=
  ⨆ (l : List ℕ) (y : ℕ → ℝ) (d : ℕ → ℝ)
    (_ : Jl D K cap TrL t₀ zx l ≤ M ∧ (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      ∀ k, ((SGl D (TrL l) (τL K cap l) cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) (pos : ℕ),
    ((LevelStep.levelErr (w := w) K Bk y d ((Jl D K cap TrL t₀ zx l + 1) * m) Ev OB pos hK
        (SLl D (TrL l) (τL K cap l) cap t₀) +
      LevelStep.levelErr (w := w) K Bk y d ((Jl D K cap TrL t₀ zx l + 1) * m) Ev OB pos hK
        (SLl D (TrL l) (τL K cap l) cap t₀) + ENNReal.ofReal (∑ a, cap a * t₀)) +
     (LevelStep.levelErr (w := w) K Bk y d ((Jl D K cap TrL t₀ zx l + 1) * m) Ev OB pos hK
        (SLl D (TrL l) (τL K cap l) cap t₀) +
      LevelStep.levelErr (w := w) K Bk y d ((Jl D K cap TrL t₀ zx l + 1) * m) Ev OB pos hK
        (SLl D (TrL l) (τL K cap l) cap t₀) + ENNReal.ofReal (∑ a, cap a * t₀)))

set_option maxHeartbeats 800000 in
/-- **The law of one level step with the horizon as data, under fair bits.** The tree flags come
from a stage `mstS` given abstractly by its run theorem (flags `flL l` of the tree set `TrL l` of
the sampled priorities `l`). The output law of `levelStepH` is within
`2·P[badPriH] + errSupH` of `stepIdealH`: priorities from `priR m` (law `priLaw m`), then the
slot-model level law of the lumped schedule of `TrL l` and the tree times of `l`, with that draw's
own horizon `jx (gIdx zx)` — the faithful theorem's `M`. -/
theorem levelStepH2_close_faithful (hw : 2 ≤ w) {n m : ℕ} [Nonempty (Fin m)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ zx : ℤ} {t₀ : ℝ}
    {flL : List ℕ → ℕ → ℕ} {cap : Fin m → ℝ} {TrL : List ℕ → Finset (Fin m)} (st : State)
    (mstS : Stmt) {cMs : List ℕ → ℕ}
    (hmst : ∀ (l : List ℕ) (ω : ℕ → Bool) (s : State),
      EdgesIn Gr s.mem → (∀ j < m, s.mem (ORD + j) = j) → l.sum < 2 ^ w →
      (∀ f, f < m → s.mem (PB + f) = l.getD f 0) →
      (∀ f (hf : f < m), s.rmem (CB + f) = cap ⟨f, hf⟩) →
      ∃ s' c, Run w p mstS s ω s' c ∧ (∀ f, f < m → s'.mem (FB + f) = flL l f) ∧
        (∀ a, a < B → (a < FB ∨ FB + m ≤ a) → s'.mem a = s.mem a) ∧
        (∀ a, a < RB → s'.rmem a = s.rmem a) ∧ s'.pos = s.pos ∧ c ≤ cMs l)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hTrL : ∀ l (f : Fin m), f ∈ TrL l ↔ flL l f ≠ 0)
    (hcappos : ∀ a, 0 < cap a)
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hzx : z₀ ≤ zx) (hMx : (zx - z₀).toNat + m + 1 ≤ M)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (h2F : 2 * m ≤ FB) (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev)
    {P Z A T OB REC Lab Mp Nl Q : ℕ} {qc : ℝ}
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ J, J ≤ M → ∀ x ∈ procRegsU n m K P Z A T Ev ((J + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD,
      x.2 < 2 ^ w)
    (hsmallS : ∀ J, J ≤ M → ∀ x ∈ stopRegs n K P T J (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hKB : K ≤ 2 ^ Bk) (hBw : 2 ^ Bk < 2 ^ w) (hB1 : 1 ≤ Bk) (hZL : Z + K * n ≤ Lab)
    (hCL : CLay w n m Lab Mp Nl Q) (hOR : OB + (M + 1) * m ≤ REC) (hRT : REC + m ≤ T)
    (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w) (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w)
    (hHL : H + (M + 1) * m < 2 ^ w) :
    Close (coins.map (outMap w p (levelStepH n m FB CB PB B RB D E0 K M ONE Y DVA H Bk P Z A T Ev
        ORD OB REC Lab Mp Nl Q (Nat.ceil qc + 1) z₀ zx mstS) st (selAbs m REC)))
      (stepFaith Gr D K qc cap TrL t₀ zx st.pos)
      (coins (badPriH w m K cap TrL t₀ st.pos) + errSupF w D K M Bk Ev OB hK cap TrL t₀ zx +
        coins (badPriH w m K cap TrL t₀ st.pos)) := by
  classical
  have hxpos : 0 < gIdx 1 D zx :=
    lt_of_lt_of_le ht₀ ((lt_of_lt_of_le hz₀ ((gIdx_strictMono one_pos hD).monotone hzx)).le)
  have hw1 : 1 ≤ w := by omega
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  set Nb := badPriH w m K cap TrL t₀ st.pos with hNb
  have pre : ∀ ω, ω ∉ Nb → ∃ l nb st1 c1 y d,
      priR m (shift st.pos ω) = some (l, nb) ∧ GoodH K cap TrL t₀ l ∧
      Run w p (levelPreH m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀ zx mstS) st ω st1 c1 ∧
      st1.regs 234 = Jl D K cap TrL t₀ zx l ∧ Jl D K cap TrL t₀ zx l ≤ M ∧
      SlotIn ((Jl D K cap TrL t₀ zx l + 1) * m) H Y y d st1 ∧ st1.regs 15 = 0 ∧
      TabInE LevelStopE.eId Gr (SGl D (TrL l) (τL K cap l) cap t₀)
        ((Jl D K cap TrL t₀ zx l + 1) * m) Ev H
        (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        ORD st1.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((SGl D (TrL l) (τL K cap l) cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st1.regs 64 = K ∧ st1.regs 65 = Bk ∧
      LevelInputs.priOut m PB st1 = l := by
    intro ω hω
    have hB : ω ∉ Bad (priR m) st.pos (2 ^ w - 1) := fun h => hω (Or.inl h)
    obtain ⟨l, nb, hl, hn⟩ := LevelChain4.good_of_not_bad (w := w) hw1 hB
    have hG : GoodH K cap TrL t₀ l := by
      by_contra hG; exact hω (Or.inr ⟨l, nb, hl, hG⟩)
    obtain ⟨st1, c1, y, d, q, h234, hJM, hin, h15, hT, hy, hd, hm, h64, h65, -, hPBf, -⟩ :=
      levelPreH2_run (p := p) (τ := τL K cap l) (Tr := TrL l) (fl := flL l) (Bk := Bk) hw Gr st hl hn
        mstS (hmst l ω) hcapm hONE hdv edges ord (hTrL l) (fun f _ => rfl) (fun a => (hcappos a).le)
        (fun f _ => hcappos f) hD hK ht₀ hG hz₀ hz₀' hE hN hE0w hSw hTop hRBw hY hHw hBk h2F hzx
        hMx hOF hFP hPB hCB hRY hONEc hDVc hH hHE
    have hlen := LevelInputs.priR_length m _ l nb hl
    refine ⟨l, nb, st1, c1, y, d, hl, hG, q, h234, hJM, hin, h15, hT, hy, hd, hm, h64, h65, ?_⟩
    refine List.ext_getElem (by simp [LevelInputs.priOut, hlen]) fun i hi1 hi2 => ?_
    have hi : i < m := by simpa [LevelInputs.priOut] using hi1
    simp only [LevelInputs.priOut, List.getElem_map, List.getElem_range]
    rw [hPBf i hi, List.getD_eq_getElem _ _ (by omega)]
  refine seq_close_off (p := p) _ _ st (selAbs m REC) (LevelInputs.priOut m PB)
    (coins.map (rOut (priR m) st.pos)) (κF Gr D K qc cap TrL t₀ zx)
    (κF_prob hD (fun a => (hcappos a).le) hK hxpos) (measurableSet_badPriH st.pos) ?_ ?_
  · refine close_of_agree (measurable_outMap _ _ _)
      (measurable_rOut (LevelInputs.hasLaw_priR m).1 st.pos) (measurableSet_badPriH st.pos)
      fun ω hω => ?_
    obtain ⟨l, nb, st1, c1, y, d, hl, -, ⟨k, he⟩, -, -, -, -, -, -, -, -, -, -, hout⟩ := pre ω hω
    rw [outMap_of_normal (runS_of_exec he), hout]
    simp [rOut, hl]
  · intro ω hω st1' c' hr
    obtain ⟨l, nb, st1, c1, y, d, hl, hG, ⟨k, he⟩, h234, hJM, hin, h15, hT, hy, hd, hm, h64, h65,
      hout⟩ := pre ω hω
    have hst : st1' = st1 := by
      rw [runS_of_exec he] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      exact hr.2.1.symm
    subst hst
    rw [hout]
    set J := Jl D K cap TrL t₀ zx l with hJ
    have hsel : coins.map (outMap w p (LevelHorizon.selStop 234 (fun J => levelStop n m K P Z A T Ev
        ((J + 1) * m) H (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD OB REC Lab Mp Nl Q J (Nat.ceil qc + 1)) M)
        st1' (selAbs m REC)) =
        coins.map (outMap w p (levelStop n m K P Z A T Ev ((J + 1) * m) H
        (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        ORD OB REC Lab Mp Nl Q J (Nat.ceil qc + 1)) st1' (selAbs m REC)) := by
      congr 1
      funext ω'
      rw [LevelHorizon.outMap_selStop h1 M (by omega) (by omega), h234]
    rw [hsel]
    have hLJ : (J + 1) * m ≤ (M + 1) * m := Nat.mul_le_mul_right _ (by omega)
    have hxt : t₀ ≤ gIdx 1 D zx :=
      (lt_of_lt_of_le hz₀ ((gIdx_strictMono one_pos hD).monotone hzx)).le
    have hκ : κF Gr D K qc cap TrL t₀ zx l =
        faithLaw Gr D K qc (TrL l) (τL K cap l) cap (gIdx 1 D zx) := by simp [κF, hG]
    rw [hκ]
    have : IsProbabilityMeasure (coins.map (outMap w p (levelStop n m K P Z A T Ev ((J + 1) * m) H
        (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        ORD OB REC Lab Mp Nl Q J (Nat.ceil qc + 1)) st1' (selAbs m REC))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_outMap _ _ _).aemeasurable).2
        (by unfold coins; infer_instance)
    refine (close_of_some _ _ (e := LevelStep.levelErr (w := w) K Bk y d ((J + 1) * m) Ev OB
        st1'.pos hK (SLl D (TrL l) (τL K cap l) cap t₀) +
      LevelStep.levelErr (w := w) K Bk y d ((J + 1) * m) Ev OB st1'.pos hK
        (SLl D (TrL l) (τL K cap l) cap t₀) + ENNReal.ofReal (∑ a, cap a * t₀))
      (fun φ => ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
        φ (i, forest Gr i (LevelStopE4.selListO (slotEdgeE LevelStopE.eId) idL
          (fun _ : Fin m => gridSet 1 D) (TrL l) (τL K cap l)
          (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))).symm (fun s => s.toList))
          Gr K qc c (gIdx 1 D zx))) ∂(AllCells.cellLaw (fun _ : Fin m => gridSet 1 D) cap))
        (fun F => lintegral_faithLaw_alg hD (fun a => (hcappos a).le) hxpos F) ?_ ?_).mono ?_
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [ENNReal.inv_mul_cancel (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)]
      simp
    · intro φ hφ
      have key := DepthConcrete2.levelStopE_outMap_faithful (p := p) (n := n) hw LevelStopE.eId
        (lst := idL) (fun s a => mem_idL s a) (Γ := fun _ : Fin m => gridSet 1 D) (Tr := TrL l)
        (τ := τL K cap l) (cap := cap) (δ := 1 / ((D : ℝ) + 1))
        (fun _ => isGrid_gridSet one_pos hD)
        (by rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
            linarith) Gr qc (fun a => (hcappos a).le) ht₀ hxt hG (K := K) (P := P) (Z := Z)
        (A := A) (T := T) (Ev := Ev)
        (H := H) (TO := B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        (TL := B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) (OR := ORD) (Y := Y) (B := Bk) (OB := OB)
        (REC := REC) (Lab := Lab) (Mp := Mp) (Nl := Nl) (Q := Q) hy hd hm hK hKB (st0 := st1') φ hφ
      simp only at key
      rw [jx_relabel (sigmaOf (LevelStopE.eId (m := m))) D (TrL l) (τL K cap l) t₀ (gIdx 1 D zx),
        show Fintype.card (Fin m) + AllCells.jx (fun _ : Fin m => gridSet 1 D) (TrL l) (τL K cap l)
          t₀ (gIdx 1 D zx) * Fintype.card (Fin m) = (J + 1) * m by
            simp [Fintype.card_fin, hJ, Jl]; ring] at key
      exact key hin h15 hT hLay (hsmall J hJM) (hsmallS J hJM)
        (lt_of_le_of_lt (Nat.add_le_add_left hLJ H) hHL)
        (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add hLJ hLJ) Y) 1) hY)
        h64 h65 hBw hB1 hZL hCL (le_trans (Nat.add_le_add_left hLJ _) hOR) hRT hn1
        (lt_of_le_of_lt (Nat.add_le_add_right hJM 2) hM2) hqc h2T
    · exact le_iSup_of_le l (le_iSup_of_le y (le_iSup_of_le d
        (le_iSup_of_le ⟨hJM, hy, hd, hm⟩ (le_iSup_of_le st1'.pos le_rfl))))

set_option maxHeartbeats 800000 in
/-- **The machine level against the faithful level law, with the machine's initial tree.** The
output law (index, forest) of `levelStepH` with the MST stage is close to the faithful level law
(initial tree `mstSel` of the sampled priorities, horizon `x = gIdx zx`) integrated over the
priority law, with error `2·P[badPriH] + errSupF`. -/
theorem levelStepM_close_faithful (hw : 2 ≤ w) {n m : ℕ} [Nonempty (Fin m)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ zx : ℤ} {t₀ : ℝ}
    (st : State)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = Gr.cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hcappos : ∀ a, 0 < Gr.cap a)
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hzx : z₀ ≤ zx) (hMx : (zx - z₀).toNat + m + 1 ≤ M)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (hEO : 2 * m ≤ ORD) (hLw : B + m + n < 2 ^ w) (h2F : 2 * m ≤ FB) (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev)
    {P Z A T OB REC Lab Mp Nl Q : ℕ} {qc : ℝ}
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ J, J ≤ M → ∀ x ∈ procRegsU n m K P Z A T Ev ((J + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD,
      x.2 < 2 ^ w)
    (hsmallS : ∀ J, J ≤ M → ∀ x ∈ stopRegs n K P T J (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hKB : K ≤ 2 ^ Bk) (hBw : 2 ^ Bk < 2 ^ w) (hB1 : 1 ≤ Bk) (hZL : Z + K * n ≤ Lab)
    (hCL : CLay w n m Lab Mp Nl Q) (hOR : OB + (M + 1) * m ≤ REC) (hRT : REC + m ≤ T)
    (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w) (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w)
    (hHL : H + (M + 1) * m < 2 ^ w) :
    Close (coins.map (outMap w p (levelStepH n m FB CB PB B RB D E0 K M ONE Y DVA H Bk P Z A T Ev
        ORD OB REC Lab Mp Nl Q (Nat.ceil qc + 1) z₀ zx (MSTStage.mstStage n m FB CB PB ORD B (B + m) RB)) st (selAbs m REC)))
      (stepFaith Gr D K qc Gr.cap (trM Gr K) t₀ zx st.pos)
      (coins (badPriH w m K Gr.cap (trM Gr K) t₀ st.pos) +
        errSupF w D K M Bk Ev OB hK Gr.cap (trM Gr K) t₀ zx +
        coins (badPriH w m K Gr.cap (trM Gr K) t₀ st.pos))
    := by
  exact levelStepH2_close_faithful (p := p) hw Gr st (MSTStage.mstStage n m FB CB PB ORD B (B + m) RB)
    (mst_iface hw Gr hK hcappos hEO hOF hFP hPB hLw (by omega) (by omega)) hcapm hONE hdv edges ord
    (mem_trM Gr K) hcappos hD hK ht₀ hz₀ hz₀' hE hzx hMx hN hE0w hSw hTop hRBw hY hHw hBk h2F hOF
    hFP hPB hCB hRY hONEc hDVc hH hHE hLay hsmall hsmallS hKB hBw hB1 hZL hCL hOR hRT hn1 hM2 hqc
    h2T hHL

/-- **The per-draw faithful error, numerically**: `errSupF ≤ 2·(2·errB + Σ_a cap a · t₀)`. -/
theorem errSupF_le {m : ℕ} [Nonempty (Fin m)] {D K M Bk Ev OB : ℕ} {TrL : List ℕ → Finset (Fin m)}
    {cap : Fin m → ℝ} {t₀ : ℝ} {z₀ zx : ℤ} (hw : 2 < 2 ^ w) (hD : 1 ≤ D) (ht₀ : 0 < t₀)
    (hz₀ : t₀ < gIdx 1 D z₀) (hcap : ∀ a, 0 ≤ cap a) (hK : 0 < K) (hKB : K ≤ 2 ^ Bk)
    (hEv : Ev < OB) :
    errSupF w D K M Bk Ev OB hK cap TrL t₀ zx ≤
      2 * (2 * LevelStepErr.errB w m M K Bk Ev OB ((∑ a, cap a) * gIdx 1 D (z₀ + M)) +
        ENNReal.ofReal (∑ a, cap a * t₀)) := by
  unfold errSupF
  refine iSup_le fun l => iSup_le fun y => iSup_le fun d => iSup_le fun h => iSup_le fun pos => ?_
  obtain ⟨hJ, hy, hd, hm⟩ := h
  have hS : SLl D (TrL l) (τL K cap l) cap t₀ =
      relabelS (sigmaOf (LevelStopE.eId (m := m))) (SGl D (TrL l) (τL K cap l) cap t₀) :=
    (LevelStopE4.relabelS_symm _ _).symm
  have h1 := (LevelStepErr.levelErr_le (w := w) (pos := pos) (M := Jl D K cap TrL t₀ zx l) hw hD ht₀
    hz₀ hcap hK hKB hEv hy hd hm).trans (errB_mono hJ (mul_le_mul_of_nonneg_left
      ((gIdx_strictMono one_pos hD).monotone (Int.add_le_add_left (show ((Jl D K cap TrL t₀ zx l : ℕ) : ℤ) ≤ (M : ℤ) by exact_mod_cast hJ) z₀))
      (Finset.sum_nonneg fun a _ => hcap a)))
  rw [hS]
  have e : ∀ a b : ℝ≥0∞, (a + a + b) + (a + a + b) = 2 * (2 * a + b) := by intro a b; ring
  rw [e]
  gcongr

end Integrated

end

end ExactMinCut.Section10.LevelFaith

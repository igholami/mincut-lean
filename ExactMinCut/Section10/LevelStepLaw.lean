import Mathlib
import ExactMinCut.Section10.LevelStep

/-!
# The law of one level step under fair bits

`LevelStep.levelStep = levelPre ; levelStop` runs the table chain, priorities sampled from the
stream, followed by the stopping level. This file proves its output law under fair bits.

## Results

* `seq_close_off`: `DepthClose.seq_close` where the closeness of the second stage is required
  only off a measurable set `N` of bit streams; the error gains `P[N]`. `close_of_integrals`:
  closeness transfers between measures with equal integrals. `pmfPush`, `lintegral_pmfPush`,
  `pmfPush_prob`: the image of a PMF on a countable type as a measure on `Option _`.
* `chainL_runP`, `levelPre_runP`: `LevelChain4.chainL_run` and `LevelStep.levelPre_run`, which
  also state that the sampled priorities stay at `PB`. The prefix's abstraction is the priority
  list read back from memory (`LevelInputs.priOut`).
* **`levelStep_close`**: under layout / word-size facts and the input data in memory,
  `Close (law of levelStep) (stepIdeal …) (P[badPri] + errSup + P[badPri])`. The pieces:
  * `stepIdeal`: priorities `l` drawn by the reader `priR m`, whose law is `priLaw m`, the
    faithful `priorityLaw`. Then `κL l`: the slot-model level law (`levelLaw`) of the lumped
    schedule of the tree times `τL l f = 1024K/(2^{l_f} cap f)`, with horizon `M` and
    `L = (M + 1) m`, decoded to (index, forest) by `phiE`. `κL l` is a point mass on `none` when
    some tree time is `≤ t₀`.
  * `badPri`: the priority reader overflows, or some tree time is `≤ t₀`.
  * `errSup`: the level's `P[Bad] + P[¬Fits]` (`levelErr`, twice), uniformly over the priorities,
    slot values and stream position.
  The proof is `seq_close_off`. The first stage agrees with the reader off `badPri`
  (`close_of_agree`). From every state the prefix reaches off `badPri`, the stopping level is
  close to `κL l` (`DepthConcrete2.levelStopE_outMap_close`, with its ideal integrals
  `Ex levelLaw`).
* `coins_badPri_le`, `ex_notGood_le`, `coins_badPri_le_explicit`:
  `P[badPri] ≤ 2m/(2^w − 1) + Σ_{f ∈ Tr} t₀ cap f/(1024K)`. This uses the priority tail
  `P[R_f ≥ j] ≤ 2^{-j}` (`geom_tail`, `priLaw_tail`) and the threshold `jT`.

## Not done

* **The horizon.** The ideal law `κL` is the slot-model level with the program's fixed horizon
  `M`. It equals the faithful stop-exact step only when `M = jx (τ_l)`
  (`LevelStep.levelStep_faithful`, for each fixed draw). `jx` depends on the drawn tree times,
  and the stopping level reads the state at the horizon (`selListO … x`). So a larger fixed `M`
  is a different horizon, not the same output. Matching the faithful step under fair bits needs
  `jx` computed on the machine and `levelStop` with `M` as data.
* `errSup` is stated as a supremum. A numerical bound needs a uniform bound on
  `P[Bad (levelR …)]` (e.g. `bad_le` with `EBits`) and on `P[¬Fits]` over all draws.
* `DepthClose.DepthHypClose`'s `lev` is not instantiated: the copy and lift stages for the
  concrete programs are not composed with `levelStep`.
-/

namespace ExactMinCut.Section10.LevelStepLaw


open ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram
open ExactMinCut.Section09.ProcessProgram (setL setRegs)
open ExactMinCut.Section10.LevelChain2 ExactMinCut.Section10.LevelChain3
open ExactMinCut.Section10.LevelTables (tauProg tau_run)
open ExactMinCut.Section10.LevelTables2 (sortProg sortProg_sorted rank bef rank_surj rank_inj)
open ExactMinCut.Section10.LevelTables3 (tieProg tie_groups gc bnd InW gc_zero gc_mono gc_le)
open ExactMinCut.Section10.LevelTables6 (cntG ge_table)

open ExactMinCut.Section10.LevelChain4

noncomputable section

/-! ## Sequential composition, closeness off an exceptional set of bit streams -/

section SeqOff

open MeasureTheory ExactMinCut.Section10.DepthRun ExactMinCut.Section10.RecursionProgram
open scoped ENNReal

variable {w : ℕ} {p : Program} {β γ : Type}

lemma coins_isProb : IsProbabilityMeasure coins := by unfold coins; infer_instance

/-- **Sequential composition, closeness off an exceptional set.** As `DepthClose.seq_close`, but
the closeness of `t` from the state `s` reaches is only required for bit streams outside a
measurable set `N`, whose probability is paid in the error. -/
theorem seq_close_off (s t : Stmt) (st : State) (f : State → β) (a : State → γ)
    (μ : Measure (Option γ)) (κ : γ → Measure (Option β))
    (hκp : ∀ y, IsProbabilityMeasure (κ y)) {ε₁ ε₂ : ℝ≥0∞} {N : Set (ℕ → Bool)}
    (hN : MeasurableSet N)
    (h₁ : Close (coins.map (outMap w p s st a)) μ ε₁)
    (h₂ : ∀ ω, ω ∉ N → ∀ st1 c, runS w p s st ω = some (.normal, st1, c) →
      Close (coins.map (outMap w p t st1 f)) (κ (a st1)) ε₂) :
    Close (coins.map (outMap w p (.seq s t) st f))
      (μ.bind fun o => o.elim (Measure.dirac none) κ) (ε₁ + ε₂ + coins N) := by
  classical
  have := coins_isProb
  have hX := seq_law (w := w) (p := p) (γ := State) s t st f id
    (fun st1 => coins.map (outMap w p t st1 f)) (fun _ _ _ _ => rfl)
  rw [hX]
  intro F hF hF1
  set K' : Option State → Measure (Option β) :=
    fun o => o.elim (Measure.dirac none) (fun st1 => coins.map (outMap w p t st1 f)) with hK'
  set K'' : Option γ → Measure (Option β) := fun o => o.elim (Measure.dirac none) κ with hK''
  set G : Option γ → ℝ≥0∞ := fun o => ∫⁻ x, F x ∂K'' o with hG
  have hK'p : ∀ o, IsProbabilityMeasure (K' o) := fun o => by
    cases o with
    | none => exact Measure.dirac.isProbabilityMeasure
    | some st1 =>
      exact (Measure.isProbabilityMeasure_map_iff (measurable_outMap _ _ _).aemeasurable).2
        inferInstance
  have hK''p : ∀ o, IsProbabilityMeasure (K'' o) := fun o => by
    cases o with
    | none => exact Measure.dirac.isProbabilityMeasure
    | some y => exact hκp y
  have hG1 : ∀ o, G o ≤ 1 := fun o => by have := hK''p o; exact lintegral_le_one hF1
  have hA1 : ∀ o, ∫⁻ x, F x ∂K' o ≤ 1 := fun o => by have := hK'p o; exact lintegral_le_one hF1
  have eL : ∫⁻ x, F x ∂((coins.map (outMap w p s st id)).bind K') =
      ∫⁻ ω, (∫⁻ x, F x ∂K' (outMap w p s st id ω)) ∂coins := by
    rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable hF.aemeasurable,
      lintegral_map Measurable.of_discrete (measurable_outMap _ _ _)]
  have eR : ∫⁻ x, F x ∂(μ.bind K'') = ∫⁻ o, G o ∂μ := by
    rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable hF.aemeasurable]
  have eM : ∫⁻ o, G o ∂(coins.map (outMap w p s st a)) =
      ∫⁻ ω, G (outMap w p s st a ω) ∂coins :=
    lintegral_map Measurable.of_discrete (measurable_outMap _ _ _)
  have hpt : ∀ ω, (∫⁻ x, F x ∂K' (outMap w p s st id ω)) ≤
        G (outMap w p s st a ω) + ε₂ + N.indicator 1 ω ∧
      G (outMap w p s st a ω) ≤ (∫⁻ x, F x ∂K' (outMap w p s st id ω)) + ε₂ + N.indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ N
    · rw [Set.indicator_of_mem hω]
      exact ⟨(hA1 _).trans (by simp), (hG1 _).trans (by simp)⟩
    rcases hr : runS w p s st ω with _ | ⟨_ | v, st1, c⟩
    · have h1 : outMap w p s st id ω = none :=
        outMap_of_not_normal (fun _ _ h => by rw [hr] at h; cases h)
      have h2 : outMap w p s st a ω = none :=
        outMap_of_not_normal (fun _ _ h => by rw [hr] at h; cases h)
      simp only [h1, h2, hK', hG, hK'', Option.elim_none]
      exact ⟨le_self_add.trans le_self_add, le_self_add.trans le_self_add⟩
    · rw [outMap_of_normal hr, outMap_of_normal hr]
      simp only [hK', hG, hK'', Option.elim_some, id]
      obtain ⟨c1, c2⟩ := h₂ ω hω st1 c hr F hF hF1
      exact ⟨c1.trans le_self_add, c2.trans le_self_add⟩
    · have h1 : outMap w p s st id ω = none :=
        outMap_of_not_normal (fun _ _ h => by rw [hr] at h; cases h)
      have h2 : outMap w p s st a ω = none :=
        outMap_of_not_normal (fun _ _ h => by rw [hr] at h; cases h)
      simp only [h1, h2, hK', hG, hK'', Option.elim_none]
      exact ⟨le_self_add.trans le_self_add, le_self_add.trans le_self_add⟩
  have hGm : Measurable fun ω => G (outMap w p s st a ω) :=
    (Measurable.of_discrete (f := G)).comp (measurable_outMap _ _ _)
  have hAm : Measurable fun ω => ∫⁻ x, F x ∂K' (outMap w p s st id ω) :=
    (Measurable.of_discrete (f := fun o => ∫⁻ x, F x ∂K' o)).comp (measurable_outMap _ _ _)
  have hconst : ∀ (u : (ℕ → Bool) → ℝ≥0∞), Measurable u →
      ∫⁻ ω, (u ω + ε₂ + N.indicator 1 ω) ∂coins = ∫⁻ ω, u ω ∂coins + ε₂ + coins N := fun u hu => by
    rw [lintegral_add_right _ (measurable_one.indicator hN), lintegral_indicator_one hN,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  obtain ⟨c1, c2⟩ := h₁ G Measurable.of_discrete hG1
  rw [eL, eR]
  constructor
  · calc ∫⁻ ω, (∫⁻ x, F x ∂K' (outMap w p s st id ω)) ∂coins
        ≤ ∫⁻ ω, (G (outMap w p s st a ω) + ε₂ + N.indicator 1 ω) ∂coins :=
          lintegral_mono fun ω => (hpt ω).1
      _ = ∫⁻ ω, G (outMap w p s st a ω) ∂coins + ε₂ + coins N := hconst _ hGm
      _ = ∫⁻ o, G o ∂(coins.map (outMap w p s st a)) + ε₂ + coins N := by rw [eM]
      _ ≤ ∫⁻ o, G o ∂μ + ε₁ + ε₂ + coins N := by gcongr
      _ = ∫⁻ o, G o ∂μ + (ε₁ + ε₂ + coins N) := by ring
  · calc ∫⁻ o, G o ∂μ ≤ ∫⁻ o, G o ∂(coins.map (outMap w p s st a)) + ε₁ := c2
      _ = ∫⁻ ω, G (outMap w p s st a ω) ∂coins + ε₁ := by rw [eM]
      _ ≤ ∫⁻ ω, ((∫⁻ x, F x ∂K' (outMap w p s st id ω)) + ε₂ + N.indicator 1 ω) ∂coins + ε₁ := by
          gcongr with ω; exact (hpt ω).2
      _ = ∫⁻ ω, (∫⁻ x, F x ∂K' (outMap w p s st id ω)) ∂coins + ε₂ + coins N + ε₁ := by
          rw [hconst _ hAm]
      _ = ∫⁻ ω, (∫⁻ x, F x ∂K' (outMap w p s st id ω)) ∂coins + (ε₁ + ε₂ + coins N) := by ring

/-- Closeness transfers along measures with the same integrals. -/
lemma close_of_integrals {α : Type} [MeasurableSpace α] {μ ν ν' : Measure α} {ε : ℝ≥0∞}
    (h : Close μ ν ε) (he : ∀ g : α → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂ν = ∫⁻ x, g x ∂ν') :
    Close μ ν' ε := fun g hg h1 => by rw [← he g hg]; exact h g hg h1

end SeqOff

/-! ## The chain keeps the sampled priorities -/

section ChainP

variable {w : ℕ} {p : Program}

open ExactMinCut.Section09 ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
open ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
open ExactMinCut.Model.Programs (EdgesIn)
open ExactMinCut.Section10.LevelMerge (pSt PInv)
open ExactMinCut.Section10.LevelMerge2 (Hyp recK recP encZ)
open ExactMinCut.Section10.LevelTables5 (cf)
open ExactMinCut.Section10.LevelInputs (priR priProg)
open ExactMinCut.Section05 (shift)

set_option maxHeartbeats 1600000 in
/-- `LevelChain4.chainL_run`, also stating that the sampled priorities stay at `PB`. -/
theorem chainL_runP (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Ln Y DVA Ev H ORD : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    -- the sampled priorities
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    -- input data in memory
    (hfl : ∀ f, f < m → st.mem (FB + f) = fl f)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    -- the initial trees and their times
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
    -- the level's grid and start time
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hτ0 : ∀ f ∈ Tr, t₀ < τ f)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hLM : ∀ i, i < Ln → i / m ≤ M)
    -- word sizes
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * Ln + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + (Ln + Ln) + 1 < 2 ^ w) (hHw : H < 2 ^ w)
    -- layout
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * Ln + 9 ≤ H) (hHE : H + Ln ≤ Ev) :
    ∃ st' c y d, Run w p (chainL m FB CB PB B RB D E0 K M ONE Ln Y DVA H z₀) st ω st' c ∧
      SlotIn Ln H Y y d st' ∧ st'.regs 15 = 0 ∧
      LevelStopE3.TabInE LevelStopE.eId Gr
        (relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
          (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
            (fun _ : Fin m => gridSet 1 D)
            (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
            (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
            (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀))
        Ln Ev H (B + 5 * m + 3 * M + 2 * Ln + 7) (B + 4 * m + 3 * M + 2 * Ln + 7) ORD st'.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
          (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
            (fun _ : Fin m => gridSet 1 D)
            (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
            (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
            (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀)).mean
          (slotBatch (E := Fin m) k) (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st'.pos = st.pos + nb ∧ (∀ f, f < m → st'.mem (PB + f) = l.getD f 0) ∧
      c ≤ 9 * nb + (13 * nb + 60) * m + (45 * m + 30) * m + 13 * (1024 * K * (2 * D)) +
        13 * E0 + M * (26 * D + 13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 218) + 64 * M +
        84 * Ln + m * (13 * (D + 1 + D) + 40) + (13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 80) * Ln +
        182 * m + 1100 := by
  set R : ℕ → ℕ := fun f => l.getD f 0 with hRdef
  have hm0 : 0 < m := Fin.pos_iff_nonempty.2 inferInstance
  have hw1 : 1 ≤ w := by omega
  set c : ℕ → ℝ := fun f => if h : f < m then cap ⟨f, h⟩ else 0 with hcdef
  have hcin : ∀ f (hf : f < m), c f = cap ⟨f, hf⟩ := fun f hf => by simp [hcdef, hf]
  obtain ⟨g₀, hg0def⟩ : ∃ g₀ : ℕ, g₀ = 0 := ⟨0, rfl⟩
  -- 0. the priorities
  have qP0 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (priRegs m PB) st (by
      intro x hx; simp only [priRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp <;> omega)
  set sP0 : State := { st with regs := setRegs st.regs (priRegs m PB) } with hsP0
  obtain ⟨sP, cP, qP, hPout, hPfr, hPpos, hPrm, -, -, hcP⟩ :=
    LevelInputs.pri_run (p := p) (PR := PB) hw1 m 0 sP0 ω l nb
      (by simp [sP0, priRegs, setRegs]) (by simp [sP0, priRegs, setRegs])
      (by simp [sP0, priRegs, setRegs]) (by simpa [sP0] using hl) hn (by omega)
  have hPr : ∀ f, f < m → sP.mem (PB + f) = R f := fun f hf => by
    rw [show PB + f = PB + 0 + f by omega, hPout f hf]
  have hPo : ∀ a, (∀ i, i < m → a ≠ PB + i) → sP.mem a = st.mem a := fun a ha => by
    rw [hPfr a (fun i hi => by have := ha i hi; omega)]
  have hRle : ∀ f, R f ≤ nb := fun f => priR_le m _ l nb hl f
  -- 1. the front
  obtain ⟨sF0, cF, qF0, hOAF, hTDF, hKAF, hGCF, hStF, hgeF, hfrF, hrfF, hpF, hcF⟩ :=
    frontB_runC (p := p) (ω := ω) (m := m) (FB := FB) (CB := CB) (PB := PB) (B := B) (RB := RB)
      (fl := fl) (R := R) (c := c) (Rmax := nb) hw sP (by omega) hRle (by omega) (by omega)
      (by omega) (by omega) hRBw
      (fun f hf => ⟨by rw [hPo _ (fun i _ => by omega)]; exact hfl f hf, hPr f hf,
        by rw [hPrm, hcapm f hf, hcin f hf]⟩)
      (fun f hf hne => by rw [hcin f hf]; exact hcapT _ ((hTr ⟨f, hf⟩).2 hne))
  have hk0 : kT fl m ≤ m := length_trs_le fl m
  -- the zero cell for the initial group pointer
  have qZ := Run.store (w := w) (p := p) (ω := ω) (st := sF0) (a := .const (B + 4 * m + 5))
    (e := .const 0) (x := B + 4 * m + 5) (v := 0) (by simp [Expr.eval]; omega)
    (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
  set sF : State := { sF0 with mem := Function.update sF0.mem (B + 4 * m + 5) 0, touched := sF0.touch (B + 4 * m + 5) } with hsF
  have hZ : ∀ a, a ≠ B + 4 * m + 5 → sF.mem a = sF0.mem a := fun a ha => by
    simp only [sF]; rw [Function.update_of_ne ha]
  replace hOAF : ∀ r, r < kT fl m → sF.mem (B + m + r) = edT fl R c m r := fun r hr => by
    rw [hZ _ (by omega)]; exact hOAF r hr
  replace hTDF : ∀ f, f < m → fl f ≠ 0 → sF.rmem (RB + f) = 2 ^ R f * c f := hTDF
  replace hKAF : sF.mem (B + 4 * m + 3) = kT fl m := by rw [hZ _ (by omega)]; exact hKAF
  replace hGCF : sF.mem (B + 4 * m + 4) = gc (dsT fl R c m) (kT fl m) := by
    rw [hZ _ (by omega)]; exact hGCF
  replace hStF : ∀ i, i < kT fl m → bnd (dsT fl R c m) i →
      sF.mem (B + 3 * m + 1 + gc (dsT fl R c m) (i + 1)) = i := fun i hi hb => by
    have := gc_le (ds := dsT fl R c m) (i + 1)
    rw [hZ _ (by omega)]; exact hStF i hi hb
  replace hgeF : ∀ h, h ≤ gc (dsT fl R c m) (kT fl m) →
      sF.mem (B + 3 * m + 1 + h + 1) = cntG (dsT fl R c m) (kT fl m) h := fun h hh => by
    have := gc_le (ds := dsT fl R c m) (kT fl m)
    rw [hZ _ (by omega)]; exact hgeF h hh
  replace hfrF : ∀ a, (a < B ∨ B + 4 * m + 5 ≤ a) → a ≠ B + 4 * m + 5 → sF.mem a = sP.mem a :=
    fun a ha hne => by rw [hZ _ hne]; exact hfrF a ha
  replace hrfF : ∀ a, (a < RB ∨ RB + 2 * m ≤ a) → sF.rmem a = st.rmem a := fun a ha => by
    show sF0.rmem a = _
    rw [hrfF a ha, hPrm]
  replace hpF : sF.pos = st.pos + nb := by show sF0.pos = _; rw [hpF, hPpos]
  set k := kT fl m with hkdef
  set ds := dsT fl R c m with hdsdef
  set T : ℝ := 1024 * (K : ℝ) with hTdef
  set d := dTree fl R c m with hddef
  set pos := posT fl R c m with hposdef
  set idf : ℕ → Fin m := fun x => ⟨(trs fl m).getD x 0 % m, Nat.mod_lt _ hm0⟩ with hidfdef
  have hk : k ≤ m := length_trs_le fl m
  have hidf : ∀ x, x < k → (idf x : ℕ) = (trs fl m).getD x 0 := fun x hx =>
    Nat.mod_eq_of_lt (getD_trs_lt hx)
  have hmemx : ∀ x, x < k → (trs fl m).getD x 0 ∈ trs fl m := fun x hx => by
    rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
  have hxTr : ∀ x, x < k → idf x ∈ Tr := fun x hx => by
    rw [hTr]; rw [hidf x hx]; exact (mem_trs.1 (hmemx x hx)).2
  have hcx : ∀ x, x < k → c ((trs fl m).getD x 0) = cap (idf x) := fun x hx => by
    rw [hcin _ (getD_trs_lt hx)]; congr 1; exact Fin.ext (hidf x hx).symm
  have hdx : ∀ x, x < k → d x = 2 ^ R (idf x) * cap (idf x) := fun x hx => by
    simp only [hddef, dTree]; rw [hcx x hx, hidf x hx]
  have hdpos : ∀ x, x < k → 0 < d x := fun x hx => by
    rw [hdx x hx]; have := hcapT _ (hxTr x hx); positivity
  have hposs : ∀ r, r < k → pos r < k ∧ LevelTables2.rank d k (pos r) = r := fun r hr =>
    posR_spec hr
  have hTr' : Tr = (Finset.range k).image idf := by
    ext f
    rw [hTr, Finset.mem_image]
    constructor
    · intro hf
      have hmem : (f : ℕ) ∈ trs fl m := mem_trs.2 ⟨f.2, hf⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨x, Finset.mem_range.2 hx, Fin.ext ?_⟩
      rw [hidf x hx, List.getD_eq_getElem _ _ hx, hxe]
    · rintro ⟨x, hx, rfl⟩
      have := hxTr x (Finset.mem_range.1 hx)
      rwa [hTr] at this
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hT : 0 < T := by simp only [hTdef]; positivity
  have hτ' : ∀ x, x < k → τ (idf x) = T / d x := fun x hx => by
    rw [hτ _ (hxTr x hx), hdx x hx]
  have hmono : ∀ x y, x < k → y < k → x < y → idf x < idf y := by
    intro x y hx hy hxy
    rw [Fin.lt_def, hidf x hx, hidf y hy, List.getD_eq_getElem _ _ hx,
      List.getD_eq_getElem _ _ hy]
    exact List.pairwise_iff_getElem.1 (trs_sorted fl m) x y hx hy hxy
  set L := LevelTables6.Lg k d T pos with hLdef
  have hLp : L.Pairwise (· < ·) := LevelTables6.pairwise' hT hdpos hposs
  have hLm : ∀ y, y ∈ L ↔ ∃ f ∈ Tr, τ f = y := LevelTables6.memL hT hdpos hposs hTr' hτ'
  have hg₀P : PInv L g₀ t₀ := by
    rw [hg0def]
    refine ⟨Nat.zero_le _, fun i _ hi => absurd hi (Nat.not_lt_zero _), fun i h _ => ?_⟩
    obtain ⟨f, hf, hfe⟩ := (hLm _).1 (List.getElem_mem h)
    rw [← hfe]; exact hτ0 f hf
  -- 2. the tie tables are the merge inputs
  have hed : ∀ r, r < k → edT fl R c m r = (idf (pos r) : ℕ) := fun r hr => by
    rw [hidf _ (hposs r hr).1]; rfl
  have hedm : ∀ r, r < k → edT fl R c m r < m := fun r hr => by
    rw [hed r hr]; exact (idf (pos r)).2
  have hdsr : ∀ r, r < k → ds r = d (pos r) := fun r _ => rfl
  obtain ⟨hlen, hLv, hdg, hps, he, hdd, hposf⟩ :=
    LevelSchedule.tie_tables (ds := ds) (k := k) (OA := B + m) (TD := RB) (SA := B + 3 * m + 1)
      (K := K) (mem := sF.mem) (rmem := sF.rmem) hStF
      (fun r hr => by
        rw [hOAF r hr, hTDF _ (hedm r hr) (by
          rw [hed r hr, ← hTr]; exact hxTr _ (hposs r hr).1)]
        rw [hdsr r hr, hdx _ (hposs r hr).1, hed r hr, hcin _ (idf (pos r)).2])
      (fun r hr => by rw [hdsr r hr]; exact hdpos _ (hposs r hr).1)
  set G := gc ds k with hGdef
  have hGk : G ≤ k := gc_le k
  have hlen' : L.length = G := hlen
  have hg₀G : g₀ ≤ G := by have := hg₀P.1; omega
  set Smax := ((E0 : ℤ) + (z₀ + M) / D).toNat with hSmax
  have hexp : ∀ j, j ≤ M → ((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D).toNat ≤ Smax := fun j hj =>
    exp_le hD (by have := pSt_fst_le (D := D) (L := L) (z₀ := z₀) (g₀ := g₀) j; omega)
  have hz0 : ∀ j, 0 ≤ (E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D := fun j => by
    have h1 := LevelTables7.pSt_ge (D := D) (L := L) (z₀ := z₀) (g₀ := g₀) j
    have : (z₀ - 1) / (D : ℤ) ≤ (pSt 1 D L z₀ g₀ j).1 / (D : ℤ) :=
      Int.ediv_le_ediv (by omega) (by omega)
    omega
  have hSmw : D * (Smax + 1) + D < 2 ^ w := hSw
  have hD2 : 2 * D + 1 ≤ 1024 * K * (2 * D) := by nlinarith
  have Hm : Hyp w D E0 K G M (B + 3 * m + 1) (B + m) RB (B + 4 * m + 6) Smax L z₀ g₀
      (LevelSchedule.posf ds k) (fun g => sF.mem (B + m + LevelSchedule.posf ds k g))
      (fun g => ds (LevelSchedule.posf ds k g)) sF.mem sF.rmem :=
    { hw := hw1, hD := hD, hlen := hlen', hg₀ := hg₀G, hL := hLv, hdg := hdg, hps := hps,
      he := he, hd := hdd, hSAB := by omega,
      hOAB := fun g hg => by have := hposf g hg; omega
      hTDw := fun g hg => by
        have h1 := hposf g hg
        show RB + sF.mem (B + m + LevelSchedule.posf ds k g) < 2 ^ w
        rw [hOAF _ h1]; have := hedm _ h1; omega
      hBR := by omega, hD2 := by omega, hz := fun j _ => hz0 j
      hs := fun j hj => by
        have h1 := hexp j hj
        have : D * (((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D).toNat + 1) ≤ D * (Smax + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      hSm := hexp }
  -- 3. the middle
  obtain ⟨sM, cM, qM, hrec, hcode, hPAM, hfrM, hrmM, hpM, hcM⟩ :=
    midC_runC (p := p) (ω := ω) (GC := B + 4 * m + 4) (G0A := B + 4 * m + 5) (ONE := ONE)
      (PA := B + 4 * m + 5) sF Hm hGCF (by simp [sF, hg0def])
      (by rw [hrfF _ (Or.inl (by omega)), hONE]) hN hE0w (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
  have hPA : sM.mem (B + 4 * m + 5) = cntG ds k g₀ := by
    rw [hPAM, show B + 3 * m + 1 + 1 + g₀ = B + 3 * m + 1 + g₀ + 1 by omega, hgeF g₀ hg₀G]
  -- 4. the tree tables
  have hbM : ∀ a, a < B + 4 * m + 5 → sM.mem a = sF.mem a := fun a ha =>
    hfrM a (Or.inl (by omega)) (by omega)
  have htree : ∀ j, j < M → recK D L (pSt 1 D L z₀ g₀ j) ≠ 0 →
      B + 3 * m + 3 + recP D E0 L (pSt 1 D L z₀ g₀ j) < B + 4 * m + 3 * M + 2 * Ln + 7 ∧
      sM.mem (B + 3 * m + 3 + recP D E0 L (pSt 1 D L z₀ g₀ j)) =
        cntG ds k (recP D E0 L (pSt 1 D L z₀ g₀ j) + 1) := by
    intro j _ hk0
    have ht : LevelMerge2.isTree D L (pSt 1 D L z₀ g₀ j) := by
      by_contra h; simp [recK, h] at hk0
    have hp : recP D E0 L (pSt 1 D L z₀ g₀ j) = (pSt 1 D L z₀ g₀ j).2 := by
      simp [recP, ht]
    have hlt : (pSt 1 D L z₀ g₀ j).2 + 1 ≤ G := by rw [← hlen']; exact ht.1
    rw [hp]
    refine ⟨by omega, ?_⟩
    rw [hbM _ (by omega), show B + 3 * m + 3 + (pSt 1 D L z₀ g₀ j).2 =
      B + 3 * m + 1 + ((pSt 1 D L z₀ g₀ j).2 + 1) + 1 by omega]
    exact hgeF _ hlt
  obtain ⟨sT, cT, qT, hTLT, hTO0, hTOs, hbelT, hrmT, hpT, hcT⟩ :=
    tablesK_runC (p := p) (ω := ω) (k := k) (KA := B + 4 * m + 3) (OA := B + m)
      (TL := B + 4 * m + 3 * M + 2 * Ln + 7) (NR := M) (BR := B + 4 * m + 6)
      (GE := B + 3 * m + 3) (TO := B + 5 * m + 3 * M + 2 * Ln + 7) (PA := B + 4 * m + 5)
      (kind := fun j => recK D L (pSt 1 D L z₀ g₀ j))
      (pay := fun j => recP D E0 L (pSt 1 D L z₀ g₀ j))
      (ge := fun g => cntG ds k (g + 1)) hw1 sM
      (by rw [hbM _ (by omega)]; exact hKAF) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun j hj => (hrec j hj).1) (fun j hj => (hrec j hj).2)
      htree
  -- 5. the slot means
  set cz : ℕ → ℕ := fun b => encZ D E0 (pSt 1 D L z₀ g₀ b).1 with hczdef
  have hczb : ∀ b, b ≤ M → cz b / D ≤ Smax := fun b hb => by
    simp only [hczdef]; rw [encZ_div hD]; exact hexp b hb
  have hczw : ∀ b, b < M + 1 → cz b + 1 < 2 ^ w := fun b hb => by
    have h1 := encZ_lt (E0 := E0) hD (pSt 1 D L z₀ g₀ b).1
    have h2 := hexp b (by omega)
    have : D * (((E0 : ℤ) + (pSt 1 D L z₀ g₀ b).1 / D).toNat + 1) ≤ D * (Smax + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [hczdef]; omega
  have hrS : ∀ a, a < RB → sT.rmem a = st.rmem a := fun a ha => by
    rw [hrmT, hrmM, hrfF a (Or.inl ha)]
  obtain ⟨sS, cS, qS, hout, hfrS, hrfS, hpS, hcS⟩ :=
    meansStage_frameC (p := p) (ω := ω) (m := m) (D := D) (E0 := E0) (M := M) (cap := cap)
      (L := L) (z₀ := z₀) (g₀ := g₀) (cz := cz) hw1 (Ln := Ln) (ZT := B + 4 * m + 2 * M + 6)
      (SX := B + 4 * m + 3 * M + 7) (OR := B + 4 * m + 3 * M + Ln + 7) (CG := CB) (Y := Y)
      (DVA := DVA) (NB := M + 1) (Smax := Smax) sT hD (fun b _ => rfl) (fun b _ => hz0 b) hE hLM
      (fun b hb => by
        rw [hbelT _ (by omega), show B + 4 * m + 2 * M + 6 + b = B + 4 * m + 6 + 2 * M + b by omega]
        exact hcode b (by omega))
      hczw (fun i hi => by have := hLM i hi; omega) (by omega)
      (fun e he => by rw [hrS _ (by omega)]; exact hcapm e he)
      (by rw [hrS _ (by omega)]; exact hdv) (Or.inl (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hY
      (by have : Smax + 1 ≤ D * (Smax + 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega)
      (fun i hi => by
        unfold LevelTables8.sxW
        split_ifs
        · exact (Nat.div_le_div_right (Nat.sub_le _ _)).trans (hczb 0 (Nat.zero_le _))
        · exact hczb _ (by have := hLM i hi; omega))
  -- 6. assembly
  have hSfr : ∀ a, (a < B + 4 * m + 3 * M + 7 ∨ B + 4 * m + 3 * M + 2 * Ln + 7 ≤ a) →
      sS.mem a = sT.mem a := fun a ha => hfrS a (fun i hi => ⟨by omega, by omega⟩)
  have hbel : ∀ a, a < PB → sS.mem a = st.mem a := fun a ha => by
    rw [hSfr a (Or.inl (by omega)), hbelT a (by omega), hbM a (by omega),
      hfrF a (Or.inl (by omega)) (by omega), hPo a (fun i _ => by omega)]
  have hTab := LevelTables6.tabInE_merge hT hdpos hposs hTr' hτ' hD ht₀ hz₀ hz₀' hg₀P hmono Gr cap
    (L := Ln) (Ev := Ev) (H := H) (TO := B + 5 * m + 3 * M + 2 * Ln + 7)
    (TL := B + 4 * m + 3 * M + 2 * Ln + 7) (OR := ORD) (NR := M)
    (kind := fun j => recK D L (pSt 1 D L z₀ g₀ j))
    (pay := fun j => recP D E0 L (pSt 1 D L z₀ g₀ j)) (M := sS.mem)
    (fun j _ => rfl) (fun j _ => rfl)
    (fun r hr => by
      rw [hSfr _ (Or.inr (by omega)), hTLT r hr, hbM _ (by omega), hOAF r hr, hed r hr])
    (by rw [hSfr _ (Or.inr (by omega))]; exact hTO0)
    (fun b hb => by
      rw [hSfr _ (Or.inr (by omega)), hTOs b hb, hPA]; rfl)
    hLM (by omega) (by omega)
    (fun j => by
      have hj := j.2
      rw [hbel _ (by omega), hbel _ (by omega)]; exact edges j)
    (by omega) hHE
    (fun j hj => by rw [hbel _ (by omega)]; exact ord j hj) (by omega)
  obtain ⟨hys, hds, hmean, hdpos'⟩ := LevelTables7.slotIn_means (Tr := Tr) (τ := τ) (t₀ := t₀)
    hD ht₀ hcap hz₀ hz₀' hLp hLm hg₀P hE (rmem := sS.rmem) (Y := Y) (Ln := Ln) hout
  have hrel : relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
      (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
        (fun _ : Fin m => gridSet 1 D) (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
        (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
        (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀) =
      lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀ :=
    lumpSL_relabel (sigmaOf (LevelStopE.eId (m := m))) (fun _ : Fin m => gridSet 1 D) Tr τ idL
      cap t₀
  have hONEs : sS.rmem ONE = 1 := by
    rw [hrfS ONE (by omega), hrS ONE (by omega), hONE]
  have qE := LevelChain.setL_run (w := w) (p := p) (ω := ω) (slotRegs Ln H Y ONE) sS (by
      intro x hx; simp only [slotRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  refine ⟨_, _, _, _, qP0.seq (qP.seq (qF0.seq (qZ.seq (qM.seq (qT.seq (qS.seq qE)))))),
    ⟨by simp [setRegs, slotRegs], by simp [setRegs, slotRegs], by simp [setRegs, slotRegs],
      by simp [setRegs, slotRegs, hONEs], hys, hds⟩, by simp [setRegs, slotRegs],
    by rw [hrel]; exact hTab, fun i => LevelTables7.y_nonneg hD hcap i, hdpos',
    by rw [hrel]; exact hmean, by rw [hpS, hpT, hpM]; exact hpF, fun f hf => ?_, ?_⟩
  · show sS.mem (PB + f) = _
    rw [hSfr _ (Or.inl (by omega)), hbelT _ (by omega), hbM _ (by omega),
      hfrF _ (Or.inl (by omega)) (by omega), hPr f hf]
  simp only [Expr.size, priRegs, slotRegs, List.length_cons, List.length_nil]
  omega


end ChainP

/-! ## The level prefix keeps the sampled priorities -/

section PreP

open ExactMinCut.Section10.LevelStep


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


variable {w : ℕ} {p : Program}

/-- `LevelStep.levelPre_run`, also stating that the sampled priorities stay at `PB`. -/
theorem levelPre_runP (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    (hfl : ∀ f, f < m → st.mem (FB + f) = fl f)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hτ0 : ∀ f ∈ Tr, t₀ < τ f)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev) :
    ∃ st1 c1 y d, Run w p (levelPre m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀) st ω st1 c1 ∧
      SlotIn ((M + 1) * m) H Y y d st1 ∧ st1.regs 15 = 0 ∧
      TabInE LevelStopE.eId Gr (SGl D Tr τ cap t₀) ((M + 1) * m) Ev H
        (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        ORD st1.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((SGl D Tr τ cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st1.regs 64 = K ∧ st1.regs 65 = Bk ∧ st1.pos = st.pos + nb ∧
      (∀ f, f < m → st1.mem (PB + f) = l.getD f 0) ∧
      c1 ≤ 9 * nb + (13 * nb + 60) * m + (45 * m + 30) * m + 13 * (1024 * K * (2 * D)) +
        13 * E0 + M * (26 * D + 13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 218) + 64 * M +
        84 * ((M + 1) * m) + m * (13 * (D + 1 + D) + 40) +
        (13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 80) * ((M + 1) * m) + 182 * m + 1108 := by
  obtain ⟨s1, c, y, d, q, hin, h15, hT, hy, hd, hm, hpos, hPBf, hc⟩ :=
    chainL_runP (p := p) (ω := ω) (Ln := (M + 1) * m) hw Gr st hl hn hfl hcapm hONE hdv edges ord
      hTr hτ hcap hcapT hD hK ht₀ hτ0 hz₀ hz₀' hE (fun i hi => div_le_of_lt_succ_mul hi) hN hE0w
      hSw hTop hRBw hY hHw hOF hFP hPB hCB hRY hONEc hDVc hH hHE
  have hKw : K < 2 ^ w := by
    have : K ≤ 1024 * K * (2 * D) := by nlinarith
    omega
  have qg := LevelChain.setL_run (w := w) (p := p) (ω := ω) [(64, K), (65, Bk)] s1 (by
    intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> simpa)
  obtain ⟨r16, r17, r18, rone, rys, rds⟩ := hin
  refine ⟨_, _, y, d, q.seq qg, ⟨?_, ?_, ?_, ?_, rys, rds⟩, ?_, hT, hy, hd, hm, ?_, ?_, hpos, hPBf, ?_⟩
  · simp [setRegs, r16]
  · simp [setRegs, r17]
  · simp [setRegs, r18]
  · simpa [setRegs] using rone
  · simp [setRegs, h15]
  · simp [setRegs]
  · simp [setRegs]
  · simp only [List.length_cons, List.length_nil]; omega

end PreP

/-! ## The law of one level step under fair bits -/

section Law

open ExactMinCut.Section10.LevelStep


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


variable {w : ℕ} {p : Program}


/-- The image of a PMF on a countable type under a map into `Option _`, as a measure. -/
def pmfPush {α β : Type} (μ : PMF α) (φ : α → Option β) : Measure (Option β) :=
  Measure.sum fun a => μ a • Measure.dirac (φ a)

lemma lintegral_pmfPush {α β : Type} (μ : PMF α) (φ : α → Option β) (g : Option β → ℝ≥0∞) :
    ∫⁻ x, g x ∂(pmfPush μ φ) = ExactMinCut.Probability.Ex μ (fun a => g (φ a)) := by
  unfold pmfPush ExactMinCut.Probability.Ex
  rw [lintegral_sum_measure]
  refine tsum_congr fun a => ?_
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

lemma pmfPush_prob {α β : Type} (μ : PMF α) (φ : α → Option β) :
    IsProbabilityMeasure (pmfPush μ φ) := by
  constructor
  have h := lintegral_pmfPush μ φ (fun _ => 1)
  rw [lintegral_one] at h
  rw [h]
  unfold ExactMinCut.Probability.Ex
  simp

/-- The tree times of the sampled priorities `l`: `τ f = 1024K / (2^{l[f]} cap f)`. -/
def τL (K : ℕ) {m : ℕ} (cap : Fin m → ℝ) (l : List ℕ) : Fin m → ℝ :=
  fun f => 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f)

/-- The level's hypothesis on the sampled priorities: every tree time is above `t₀`. -/
def GoodL (K : ℕ) {m : ℕ} (cap : Fin m → ℝ) (Tr : Finset (Fin m)) (t₀ : ℝ) (l : List ℕ) : Prop :=
  ∀ f ∈ Tr, t₀ < τL K cap l f

/-- The exceptional bit streams: the priority reader overflows, or it returns priorities with a
tree time `≤ t₀`. -/
def badPri (w m K : ℕ) (cap : Fin m → ℝ) (Tr : Finset (Fin m)) (t₀ : ℝ) (pos : ℕ) :
    Set (ℕ → Bool) :=
  Bad (priR m) pos (2 ^ w - 1) ∪
    {ω | ∃ a n, priR m (shift pos ω) = some (a, n) ∧ ¬ GoodL K cap Tr t₀ a}

open Classical in
/-- **The ideal level law given the priorities `l`**: the slot-model level law of the schedule
`SGl` (horizon `M`, `L = (M + 1) m` slots), decoded to (index, forest); a point mass on `none`
for priorities violating the level's hypothesis. -/
def κL {n m : ℕ} [Nonempty (Fin m)] (Gr : Multigraph (Fin n) (Fin m)) (D K M : ℕ) (hK : 0 < K)
    (qc : ℝ) (cap : Fin m → ℝ) (Tr : Finset (Fin m)) (t₀ : ℝ) (l : List ℕ) :
    Measure (Option (ℕ × Finset (Fin m))) :=
  if GoodL K cap Tr t₀ l then
    pmfPush (levelLaw (relabelS (sigmaOf (LevelStopE.eId (m := m))) (SGl D Tr (τL K cap l) cap t₀))
      K hK ((M + 1) * m))
      (some ∘ DepthConcrete2.phiE Gr LevelStopE.eId (SGl D Tr (τL K cap l) cap t₀) K qc M)
  else Measure.dirac none

/-- **The ideal law of one level step**: priorities from the reader `priR m` (law `priLaw m`),
then the ideal level law `κL`. -/
def stepIdeal {n m : ℕ} [Nonempty (Fin m)] (Gr : Multigraph (Fin n) (Fin m)) (D K M : ℕ)
    (hK : 0 < K) (qc : ℝ) (cap : Fin m → ℝ) (Tr : Finset (Fin m)) (t₀ : ℝ) (pos : ℕ) :
    Measure (Option (ℕ × Finset (Fin m))) :=
  (coins.map (rOut (priR m) pos)).bind fun o =>
    o.elim (Measure.dirac none) (κL Gr D K M hK qc cap Tr t₀)

/-- The level's error, uniformly over the priorities, the slot values and the position. -/
def errSup (w : ℕ) {m : ℕ} [Nonempty (Fin m)] (D K M Bk Ev OB : ℕ) (hK : 0 < K) (cap : Fin m → ℝ)
    (Tr : Finset (Fin m)) (t₀ : ℝ) : ℝ≥0∞ :=
  ⨆ (l : List ℕ) (y : ℕ → ℝ) (d : ℕ → ℝ)
    (_ : (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      ∀ k, ((SGl D Tr (τL K cap l) cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) (pos : ℕ),
    (levelErr (w := w) K Bk y d ((M + 1) * m) Ev OB pos hK
        (relabelS (sigmaOf (LevelStopE.eId (m := m))) (SGl D Tr (τL K cap l) cap t₀)) +
      levelErr (w := w) K Bk y d ((M + 1) * m) Ev OB pos hK
        (relabelS (sigmaOf (LevelStopE.eId (m := m))) (SGl D Tr (τL K cap l) cap t₀)))

lemma measurableSet_badPri {m K : ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {t₀ : ℝ}
    (pos : ℕ) : MeasurableSet (badPri w m K cap Tr t₀ pos) := by
  have hr := (LevelInputs.hasLaw_priR m).1
  refine (((measurable_bits hr).comp (measurable_shift pos)) measurableSet_Ici).union ?_
  have : {ω | ∃ a n, priR m (shift pos ω) = some (a, n) ∧ ¬ GoodL K cap Tr t₀ a} =
      ⋃ a, ⋃ (_ : ¬ GoodL K cap Tr t₀ a), shift pos ⁻¹' (priR m).Out a := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Out, exists_prop]
    constructor
    · rintro ⟨a, n, h, hP⟩; exact ⟨a, hP, n, h⟩
    · rintro ⟨a, hP, n, h⟩; exact ⟨a, n, h, hP⟩
  rw [this]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
    measurable_shift pos (measurableSet_Out hr a)

/-- **The exceptional probability**: at most `2m/(2^w − 1)` (overflow of the priority reader)
plus the `priLaw`-probability that some tree time is `≤ t₀`. -/
theorem coins_badPri_le {m K : ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {t₀ : ℝ} (hw : 1 ≤ w)
    (pos : ℕ) :
    coins (badPri w m K cap Tr t₀ pos) ≤ 2 * m / (2 ^ w - 1 : ℕ) +
      ExactMinCut.Probability.Ex (LevelInputs.priLaw m)
        (fun a => ({a | ¬ GoodL K cap Tr t₀ a} : Set (List ℕ)).indicator 1 a) := by
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  refine (measure_union_le _ _).trans (add_le_add ?_ (coins_outSet (LevelInputs.hasLaw_priR m) pos
    (fun a => ¬ GoodL K cap Tr t₀ a)).le)
  have := bad_le (LevelInputs.hasLaw_priR m).1 pos (N := 2 ^ w - 1) (by omega)
  rwa [LevelInputs.EBits_priR] at this

lemma κL_prob {n m : ℕ} [Nonempty (Fin m)] (Gr : Multigraph (Fin n) (Fin m)) (D K M : ℕ)
    (hK : 0 < K) (qc : ℝ) (cap : Fin m → ℝ) (Tr : Finset (Fin m)) (t₀ : ℝ) (l : List ℕ) :
    IsProbabilityMeasure (κL Gr D K M hK qc cap Tr t₀ l) := by
  unfold κL
  split_ifs
  · exact pmfPush_prob _ _
  · exact Measure.dirac.isProbabilityMeasure

/-- **The law of one level step under fair bits.** Under layout / word-size facts and the input
data in memory (tree flags, capacities, edge and order tables, the real `1`, `dv`), the output law
of `levelStep` (index and selected forest, `selAbs`) is within
`2·P[badPri] + errSup` of the ideal step law `stepIdeal`: priorities drawn by `priR m` (law
`priLaw m`, the faithful `priorityLaw`), then the slot-model level law of the lumped schedule of
those priorities (`κL`). `P[badPri] ≤ 2m/(2^w − 1) + P_priLaw[some tree time ≤ t₀]`
(`coins_badPri_le`); `errSup` is the level's `P[Bad] + P[¬Fits]`, uniformly over the
priorities. -/
theorem levelStep_close (hw : 2 ≤ w) {n m : ℕ} [Nonempty (Fin m)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} (st : State)
    (hfl : ∀ f, f < m → st.mem (FB + f) = fl f)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev)
    {P Z A T OB REC Lab Mp Nl Q : ℕ} {qc : ℝ}
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev ((M + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD,
      x.2 < 2 ^ w)
    (hsmallS : ∀ x ∈ stopRegs n K P T M (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hKB : K ≤ 2 ^ Bk) (hBw : 2 ^ Bk < 2 ^ w) (hB1 : 1 ≤ Bk) (hZL : Z + K * n ≤ Lab)
    (hCL : CLay w n m Lab Mp Nl Q) (hOR : OB + (M + 1) * m ≤ REC) (hRT : REC + m ≤ T)
    (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w) (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w)
    (hHL : H + (M + 1) * m < 2 ^ w) :
    Close (coins.map (outMap w p (levelStep n m FB CB PB B RB D E0 K M ONE Y DVA H Bk P Z A T Ev
        ORD OB REC Lab Mp Nl Q (Nat.ceil qc + 1) z₀) st (selAbs m REC)))
      (stepIdeal Gr D K M hK qc cap Tr t₀ st.pos)
      (coins (badPri w m K cap Tr t₀ st.pos) + errSup w D K M Bk Ev OB hK cap Tr t₀ +
        coins (badPri w m K cap Tr t₀ st.pos)) := by
  classical
  have hw1 : 1 ≤ w := by omega
  set Nb := badPri w m K cap Tr t₀ st.pos with hNb
  -- the prefix runs on every good bit stream
  have pre : ∀ ω, ω ∉ Nb → ∃ l nb st1 c1 y d,
      priR m (shift st.pos ω) = some (l, nb) ∧ GoodL K cap Tr t₀ l ∧
      Run w p (levelPre m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀) st ω st1 c1 ∧
      SlotIn ((M + 1) * m) H Y y d st1 ∧ st1.regs 15 = 0 ∧
      TabInE LevelStopE.eId Gr (SGl D Tr (τL K cap l) cap t₀) ((M + 1) * m) Ev H
        (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        ORD st1.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((SGl D Tr (τL K cap l) cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st1.regs 64 = K ∧ st1.regs 65 = Bk ∧
      LevelInputs.priOut m PB st1 = l := by
    intro ω hω
    have hB : ω ∉ Bad (priR m) st.pos (2 ^ w - 1) := fun h => hω (Or.inl h)
    obtain ⟨l, nb, hl, hn⟩ := LevelChain4.good_of_not_bad (w := w) hw1 hB
    have hG : GoodL K cap Tr t₀ l := by
      by_contra hG; exact hω (Or.inr ⟨l, nb, hl, hG⟩)
    obtain ⟨st1, c1, y, d, q, hin, h15, hT, hy, hd, hm, h64, h65, -, hPBf, -⟩ :=
      levelPre_runP (p := p) (τ := τL K cap l) hw Gr st hl hn hfl hcapm hONE hdv edges ord hTr
        (fun f _ => rfl) hcap hcapT hD hK ht₀ hG hz₀ hz₀' hE hN hE0w hSw hTop hRBw hY hHw hBk hOF
        hFP hPB hCB hRY hONEc hDVc hH hHE
    have hlen := LevelInputs.priR_length m _ l nb hl
    refine ⟨l, nb, st1, c1, y, d, hl, hG, q, hin, h15, hT, hy, hd, hm, h64, h65, ?_⟩
    refine List.ext_getElem (by simp [LevelInputs.priOut, hlen]) fun i h1 h2 => ?_
    have hi : i < m := by simpa [LevelInputs.priOut] using h1
    simp only [LevelInputs.priOut, List.getElem_map, List.getElem_range]
    rw [hPBf i hi, List.getD_eq_getElem _ _ (by omega)]
  refine seq_close_off (p := p) _ _ st (selAbs m REC) (LevelInputs.priOut m PB)
    (coins.map (rOut (priR m) st.pos)) (κL Gr D K M hK qc cap Tr t₀)
    (κL_prob Gr D K M hK qc cap Tr t₀) (measurableSet_badPri st.pos) ?_ ?_
  · -- the priorities read back agree with the reader off the exceptional set
    refine close_of_agree (measurable_outMap _ _ _)
      (measurable_rOut (LevelInputs.hasLaw_priR m).1 st.pos) (measurableSet_badPri st.pos)
      fun ω hω => ?_
    obtain ⟨l, nb, st1, c1, y, d, hl, -, ⟨k, he⟩, -, -, -, -, -, -, -, -, hout⟩ := pre ω hω
    rw [outMap_of_normal (runS_of_exec he), hout]
    simp [rOut, hl]
  · -- from the state the prefix reaches, the level is close to `κL`
    intro ω hω st1' c' hr
    obtain ⟨l, nb, st1, c1, y, d, hl, hG, ⟨k, he⟩, hin, h15, hT, hy, hd, hm, h64, h65, hout⟩ :=
      pre ω hω
    have hst : st1' = st1 := by
      rw [runS_of_exec he] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      exact hr.2.1.symm
    subst hst
    rw [hout]
    obtain ⟨hc, hint⟩ := DepthConcrete2.levelStopE_outMap_close (p := p) (qc := qc) hw Gr
      LevelStopE.eId (SGl D Tr (τL K cap l) cap t₀) hy hd hm hK hKB hin h15 hT hLay hsmall
      hsmallS hHL hY h64 h65 hBw hB1 hZL rfl hCL hOR hRT hn1 hM2 hqc h2T
    have hκ : κL Gr D K M hK qc cap Tr t₀ l =
        pmfPush (levelLaw (relabelS (sigmaOf (LevelStopE.eId (m := m)))
          (SGl D Tr (τL K cap l) cap t₀)) K hK ((M + 1) * m))
          (some ∘ DepthConcrete2.phiE Gr LevelStopE.eId (SGl D Tr (τL K cap l) cap t₀) K qc M) := by
      simp [κL, hG]
    rw [hκ]
    refine (close_of_integrals hc fun g _ => ?_).mono ?_
    · rw [hint g, lintegral_pmfPush]; rfl
    · refine le_iSup_of_le l (le_iSup_of_le y (le_iSup_of_le d
        (le_iSup_of_le ⟨hy, hd, hm⟩ (le_iSup_of_le st1'.pos ?_))))
      exact le_rfl

end Law

/-! ## The priority tail: some tree time below `t₀` -/

section Tail

open ExactMinCut.Section09.CountSampler ExactMinCut.Probability
open ExactMinCut.Section10.LevelInputs (priLaw)
open scoped ENNReal

lemma geom_tail : ∀ j : ℕ,
    ∑' c, geomPMF c * (if j ≤ c then 1 else 0) = (2⁻¹ : ℝ≥0∞) ^ j
  | 0 => by
    simp only [Nat.zero_le, ↓reduceIte, mul_one, pow_zero]
    exact PMF.tsum_coe geomPMF
  | j + 1 => by
    rw [tsum_eq_zero_add' ENNReal.summable]
    have h0 : geomPMF 0 * (if j + 1 ≤ 0 then (1 : ℝ≥0∞) else 0) = 0 := by
      simp only [show ¬ (j + 1 ≤ 0) by omega, ↓reduceIte, mul_zero]
    have h : ∀ c, geomPMF (c + 1) * (if j + 1 ≤ c + 1 then (1 : ℝ≥0∞) else 0) =
        2⁻¹ * (geomPMF c * (if j ≤ c then 1 else 0)) := fun c => by
      have e : (if j + 1 ≤ c + 1 then (1 : ℝ≥0∞) else 0) = if j ≤ c then 1 else 0 := by
        by_cases hc : j ≤ c
        · simp only [show j + 1 ≤ c + 1 by omega, hc, ↓reduceIte]
        · simp only [show ¬ (j + 1 ≤ c + 1) by omega, hc, ↓reduceIte]
      rw [e, geomPMF_apply, geomPMF_apply, pow_succ (2⁻¹ : ℝ≥0∞) (c + 1), ← mul_assoc,
        mul_comm _ (2⁻¹ : ℝ≥0∞), mul_assoc]
    rw [h0, zero_add]
    simp_rw [h]
    rw [ENNReal.tsum_mul_left, geom_tail j, pow_succ, mul_comm]

/-- The `f`-th sampled priority is at least `j` with probability at most `2^{-j}`. -/
lemma priLaw_tail : ∀ (k f j : ℕ),
    Ex (priLaw k) (fun l => if j ≤ l.getD f 0 then 1 else 0) ≤ (2⁻¹ : ℝ≥0∞) ^ j
  | 0, f, j => by
    simp only [priLaw, Ex_pure, List.getD_nil]
    split_ifs with h
    · have : j = 0 := by omega
      simp [this]
    · simp [show j ≠ 0 by omega]
  | k + 1, f, j => by
    simp only [priLaw]
    rw [Ex_bind]
    simp_rw [Ex_map]
    rcases f with _ | f
    · simp only [Function.comp_def, List.getD_cons_zero, Ex_const]
      exact (geom_tail j).le
    · simp only [Function.comp_def, List.getD_cons_succ]
      calc ∑' c, geomPMF c * Ex (priLaw k) (fun l => if j ≤ l.getD f 0 then 1 else 0)
          ≤ ∑' c, geomPMF c * (2⁻¹ : ℝ≥0∞) ^ j :=
            ENNReal.tsum_le_tsum fun c => by gcongr; exact priLaw_tail k f j
        _ = (2⁻¹ : ℝ≥0∞) ^ j := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The threshold exponent of edge `f`: `⌈log₂ (1024K / (t₀ cap f))⌉`. -/
def jT (K : ℕ) {m : ℕ} (cap : Fin m → ℝ) (t₀ : ℝ) (f : Fin m) : ℕ :=
  ⌈Real.logb 2 (1024 * (K : ℝ) / (t₀ * cap f))⌉₊

lemma jT_le {K : ℕ} {m : ℕ} {cap : Fin m → ℝ} {t₀ : ℝ} {f : Fin m} {l : List ℕ}
    (hK : 0 < K) (ht₀ : 0 < t₀) (hc : 0 < cap f) (h : τL K cap l f ≤ t₀) :
    jT K cap t₀ f ≤ l.getD f 0 := by
  unfold jT
  rw [Nat.ceil_le]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : (0 : ℝ) < 2 ^ l.getD f 0 := by positivity
  unfold τL at h
  rw [div_le_iff₀ (by positivity)] at h
  have hc' : 1024 * (K : ℝ) / (t₀ * cap f) ≤ 2 ^ l.getD f 0 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hc'
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

lemma two_inv_pow_jT_le {K : ℕ} {m : ℕ} {cap : Fin m → ℝ} {t₀ : ℝ} {f : Fin m}
    (hK : 0 < K) (ht₀ : 0 < t₀) (hc : 0 < cap f) :
    (2⁻¹ : ℝ≥0∞) ^ jT K cap t₀ f ≤ ENNReal.ofReal (t₀ * cap f / (1024 * K)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set c : ℝ := 1024 * (K : ℝ) / (t₀ * cap f) with hcdef
  have hc0 : 0 < c := by positivity
  have hpow : c ≤ (2 : ℝ) ^ jT K cap t₀ f := by
    have h1 : Real.logb 2 c ≤ (jT K cap t₀ f : ℝ) := Nat.le_ceil _
    have h2 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) h1
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hc0, Real.rpow_natCast] at h2
  have hinv : ((2 : ℝ) ^ jT K cap t₀ f)⁻¹ ≤ t₀ * cap f / (1024 * K) := by
    have : t₀ * cap f / (1024 * K) = c⁻¹ := by rw [hcdef, inv_div]
    rw [this]; exact inv_anti₀ hc0 hpow
  calc (2⁻¹ : ℝ≥0∞) ^ jT K cap t₀ f = ENNReal.ofReal (((2 : ℝ) ^ jT K cap t₀ f)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hinv

/-- **The priority tail bound.** The probability under the priority law that some initial-tree
time `1024K / (2^{R_f} cap f)` is `≤ t₀` is at most `Σ_{f ∈ Tr} t₀ cap f / (1024K)`. -/
theorem ex_notGood_le {K m : ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {t₀ : ℝ}
    (hK : 0 < K) (ht₀ : 0 < t₀) (hcapT : ∀ f ∈ Tr, 0 < cap f) :
    Ex (priLaw m) (fun a => ({a | ¬ GoodL K cap Tr t₀ a} : Set (List ℕ)).indicator 1 a) ≤
      ∑ f ∈ Tr, ENNReal.ofReal (t₀ * cap f / (1024 * K)) := by
  classical
  have hpt : ∀ l : List ℕ, ({a | ¬ GoodL K cap Tr t₀ a} : Set (List ℕ)).indicator 1 l ≤
      ∑ f ∈ Tr, (if jT K cap t₀ f ≤ l.getD f 0 then (1 : ℝ≥0∞) else 0) := by
    intro l
    by_cases hl : GoodL K cap Tr t₀ l
    · rw [Set.indicator_of_notMem (by simpa using hl)]; positivity
    · rw [Set.indicator_of_mem (by simpa using hl), Pi.one_apply]
      simp only [GoodL, not_forall, not_lt] at hl
      obtain ⟨f, hf, hle⟩ := hl
      have hj := jT_le hK ht₀ (hcapT f hf) hle
      refine le_trans ?_ (Finset.single_le_sum (f := fun f =>
        if jT K cap t₀ f ≤ l.getD f 0 then (1 : ℝ≥0∞) else 0) (fun _ _ => by positivity) hf)
      simp only [hj, ↓reduceIte, le_refl]
  calc Ex (priLaw m) (fun a => ({a | ¬ GoodL K cap Tr t₀ a} : Set (List ℕ)).indicator 1 a)
      ≤ Ex (priLaw m) (fun l => ∑ f ∈ Tr, (if jT K cap t₀ f ≤ l.getD f 0 then (1 : ℝ≥0∞) else 0)) :=
        Ex_mono _ hpt
    _ = ∑ f ∈ Tr, Ex (priLaw m) (fun l => if jT K cap t₀ f ≤ l.getD f 0 then 1 else 0) := by
        unfold Ex
        simp_rw [Finset.mul_sum]
        exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ f ∈ Tr, (2⁻¹ : ℝ≥0∞) ^ jT K cap t₀ f :=
        Finset.sum_le_sum fun f _ => priLaw_tail m f _
    _ ≤ _ := Finset.sum_le_sum fun f hf => two_inv_pow_jT_le hK ht₀ (hcapT f hf)

/-- **The exceptional probability, explicitly.** For positive tree capacities,
`P[badPri] ≤ 2m/(2^w − 1) + Σ_{f ∈ Tr} t₀ cap f / (1024K)`. -/
theorem coins_badPri_le_explicit {w m K : ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {t₀ : ℝ}
    (hw : 1 ≤ w) (hK : 0 < K) (ht₀ : 0 < t₀) (hcapT : ∀ f ∈ Tr, 0 < cap f) (pos : ℕ) :
    coins (badPri w m K cap Tr t₀ pos) ≤ 2 * m / (2 ^ w - 1 : ℕ) +
      ∑ f ∈ Tr, ENNReal.ofReal (t₀ * cap f / (1024 * K)) :=
  (coins_badPri_le hw pos).trans (add_le_add le_rfl (ex_notGood_le hK ht₀ hcapT))

end Tail

end

end ExactMinCut.Section10.LevelStepLaw

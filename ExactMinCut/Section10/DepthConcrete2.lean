import Mathlib
import ExactMinCut.Section10.DepthConcrete
import ExactMinCut.Section10.DepthClose
import ExactMinCut.Section10.LevelStopE3
import ExactMinCut.Section10.LevelStopE4

/-!
# The identity-order stopping level in `outMap` form, against the faithful step

Paper reference: §10 (one recursive step on the machine; Algorithm 2 with the selection rule of
step 4, edge-identifier order).

This file puts the **identity-order stopping level** (`LevelStopProg.levelStop` run with the
computable identity slot-edge table, `LevelStopE3`) into the `outMap` form that the depth
composition (`DepthClose.DepthHypClose`) consumes, and links it to the **faithful step** of
`LevelStopE4.levelStopE_faithful`.

* **`levelStopE_outMap_close`**: the decoded machine output of the level
  (`DepthConcrete.selAbs m REC`: index register and record flags) is within `2ε` of the ideal law
  `coins.map (Option.map φ ∘ rOut r st0.pos)`, where `φ (i, hs)` is the index together with the
  `σ`-image of the relabelled selected forest at the stopping batch; the ideal law's integrals are
  `Ex levelLaw`. Here `ε = P[Bad] + P_levelLaw[¬ Fits]`.
* **`levelStopE_outMap_faithful`**: for every `[0,1]`-valued functional `φ` of (index, forest), the
  machine's decoded output integrated against `φ` is within `2ε + Σ_a c_a t` of the faithful
  stop-exact step on `G` (`selListO` with the paper's edge-identifier occurrence order), in both
  directions.
* **`depth_concrete_close`**: the depth composition specialised to errors of this shape: if every
  level is close to its ideal law within `εl r`, the base within `εb`, and copy/lift satisfy the
  stage interface, the depth-`s` program is within `εb + Σ εl r` (re-export of
  `DepthClose.depth_close_machine`, stated with the per-level error split
  `εl r = 2 ε_r + Σ_a c_a t_r`).
* **`small_t`**: the error term `Σ_a c_a t` is controlled by the free machine parameter `t`: for
  every `δ > 0` there is `t ∈ (0, x]` with `ofReal (Σ_a c_a t) ≤ δ`.

**What is not done (honest).** `DepthHypClose` is *not* instantiated end to end with the concrete
stages: the copy and lift stages' interface fields need the per-level input invariant `In`
(schedule tables, initial trees, layout registers) to be re-established on the quotient by the
copy stage, and those tables are only partly computed on the machine (`LevelTables*`,
`LevelMerge*`, `LevelSchedule`); and the ideal level law here is the relabelled slot-model law,
linked to the faithful tower `MainTheoremOrder.lawAtOrd` only through functionals
(`levelStopE_outMap_faithful`), not as an equality of kernels indexed over all quotient graphs.
-/

namespace ExactMinCut.Section10.DepthConcrete2

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.RunProgram ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.LevelContract
  ExactMinCut.Section10.LevelForest ExactMinCut.Section10.LevelFull
  ExactMinCut.Section10.LevelStopLoop ExactMinCut.Section10.DepthProgram ExactMinCut.Section05
  ExactMinCut.Section10.RecursionProgram ExactMinCut.StopMain
  ExactMinCut.Section10.LevelStopProg ExactMinCut.Section10.LevelStopE2
  ExactMinCut.Section10.LevelStopE3 ExactMinCut.Section09.CompSched
  ExactMinCut.Section10.DepthConcrete ExactMinCut.Section10.DepthRun

open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program} {n m : ℕ}

/-- The forest decoded from an ideal level output `(i, hs)`: the `σ`-image of the relabelled
selected forest at the stopping batch. -/
def phiE [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m))
    (e : Fin m ≃ Fin (Fintype.card (Fin m))) (S : Schedule (Fin m)) (K : ℕ) (qc : ℝ) (M : ℕ)
    (x : ℕ × List ℕ) : ℕ × Finset (Fin m) :=
  (x.1, (selF (relabelG G (sigmaOf e)) (relabelS (sigmaOf e) S) x.2
    (StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M x.2) x.1).image
    (sigmaOf e))

/-- **The identity-order stopping level in `outMap` form.** -/
theorem levelStopE_outMap_close [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (e : Fin m ≃ Fin (Fintype.card (Fin m))) (S : Schedule (Fin m))
    {K P Z A T Ev L H TO TL OR Y B OB REC Lab M Mp Nl Q : ℕ}
    {qc : ℝ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdgeE e k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabInE e G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hsmallS : ∀ x ∈ stopRegs n K P T M (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L = (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (hOR : OB + L ≤ REC) (hRT : REC + m ≤ T) (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w)
    (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w) :
    let r := levelR K B y d L
    let φ := phiE G e S K qc M
    let ε := coins (Bad r st0.pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw (relabelS (sigmaOf e) S) K hK0 L)
        (fun z => ({z | ¬ Fits (relabelS (sigmaOf e) S) Ev OB z.2} : Set _).indicator 1 z)
    Close (coins.map (outMap w p (levelStop n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M
        (Nat.ceil qc + 1)) st0 (selAbs m REC)))
      (coins.map (Option.map φ ∘ rOut r st0.pos)) (ε + ε) ∧
    (∀ f : Option (ℕ × Finset (Fin m)) → ℝ≥0∞,
      ∫⁻ x, f x ∂(coins.map (Option.map φ ∘ rOut r st0.pos)) =
        Probability.Ex (levelLaw (relabelS (sigmaOf e) S) K hK0 L) (fun a => f (some (φ a)))) := by
  intro r φ ε
  classical
  have hw2 : 2 < 2 ^ w := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hm' : ∀ k, ((relabelS (sigmaOf e) S).mean (slotBatch (E := Fin m) k)
      (slotEdge k) : ℝ) = y k / d k := by
    intro k
    simp only [relabelS]
    rw [sigma_slotEdge]
    exact hm k
  have hlaw := hasLaw_levelR (L := L) (relabelS (sigmaOf e) S) hK0 hK hy hd hm'
  set Pf : ℕ × List ℕ → Prop := fun z => Fits (relabelS (sigmaOf e) S) Ev OB z.2 with hPf
  set g := gOut r st0.pos (2 ^ w - 2) Pf with hg
  have hgm : Measurable g := measurable_gOut hlaw.1 st0.pos _ _
  have hφm : Measurable (Option.map φ) := Measurable.of_discrete
  set D := g ⁻¹' {none} with hD
  have hDm : MeasurableSet D := hgm (measurableSet_singleton _)
  have hagree : ∀ ω, ω ∉ D →
      outMap w p (levelStop n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M
        (Nat.ceil qc + 1)) st0 (selAbs m REC) ω = (Option.map φ ∘ g) ω := by
    intro ω hω
    rcases hgo : g ω with _ | ⟨i, hs⟩
    · exact absurd (by simp [hD, hgo]) hω
    · obtain ⟨st', c, ⟨k, hrun⟩, -, h60, -, hflag, -⟩ :=
        levelStopE_gOut_run (p := p) (qc := qc) hw G e S hy hd hin h15 hT hLay hsmall hsmallS
          hHL hYL h64 h65 hBw hB1 hZL hLM hCL hOR hRT hn1 hM2 hqc h2T hgo
      rw [outMap_of_normal (runS_of_exec hrun), Function.comp_apply, hgo, Option.map_some]
      show some (selAbs m REC st') = some (φ (i, hs))
      simp only [selAbs, h60, φ, phiE, Option.some.injEq, Prod.mk.injEq, true_and]
      ext f
      simp [hflag f]
  have h1 := close_of_agree (measurable_outMap _ _ _) (hφm.comp hgm) hDm hagree
  rw [← Measure.map_map hφm hgm] at h1
  have h2 := (levelStopE_close (w := w) (L := L) (Ev := Ev) (OB := OB) e S hy hd hm hK0 hK
    st0.pos hw2).1
  have h2' := h2.map hφm
  rw [Measure.map_map hφm (measurable_rOut hlaw.1 st0.pos)] at h2'
  have hDle : coins D ≤ ε := by
    calc coins D ≤ coins (Bad r st0.pos (2 ^ w - 2) ∪
          {ω | ∃ a n, r (shift st0.pos ω) = some (a, n) ∧ ¬ Pf a}) :=
          measure_mono (gOut_none_sub r st0.pos _ Pf)
      _ ≤ _ := measure_union_le _ _
      _ = ε := by rw [coins_outSet hlaw st0.pos (fun x => ¬ Pf x)]
  refine ⟨(DepthConcrete.Close.trans h1 h2').mono (by gcongr), fun f => ?_⟩
  rw [lintegral_map (measurable_of_countable f) (hφm.comp (measurable_rOut hlaw.1 st0.pos))]
  have := lintegral_rOut hlaw st0.pos (fun o => f (Option.map φ o))
  simpa [Function.comp_def] using this

/-- **The identity-order stopping level against the faithful step on `G`, in `outMap` form.**
With the machine run on `SG = relabelS σ⁻¹ S'` (`S'` the lumped schedule of the relabelled
parameters, horizon `M = jx …`), for every `[0,1]`-valued functional `φ` of (index, forest), the
decoded machine output of `levelStop` integrated against `φ` is within `2ε + Σ_a cap a · t` of the
faithful stop-exact step on `G` (paper's edge-identifier occurrence order `slotEdgeE e`), in both
directions. -/
theorem levelStopE_outMap_faithful [Nonempty (Fin m)] (hw : 2 ≤ w)
    (e : Fin m ≃ Fin (Fintype.card (Fin m)))
    {lst : Finset (Fin m) → List (Fin m)} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
    {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {cap : Fin m → ℝ} {δ : ℝ}
    (hΓ : ∀ a, Section09.IsGrid δ (Γ a)) (hδ : δ < 1) (G : Multigraph (Fin n) (Fin m)) (qc : ℝ)
    (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f)
    {K P Z A T Ev H TO TL OR Y B OB REC Lab Mp Nl Q : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, ((relabelS (sigmaOf e).symm (TieBreak.lumpSL (LevelStopE4.lstr (sigmaOf e) lst)
        (fun b => Γ (sigmaOf e b)) (Tr.map (sigmaOf e).symm.toEmbedding)
        (fun b => τ (sigmaOf e b)) (fun b => cap (sigmaOf e b)) t)).mean
          (slotBatch (E := Fin m) k) (slotEdgeE e k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {st0 : State}
    (φ : ℕ × Finset (Fin m) → ℝ≥0∞) (hφ : ∀ q, φ q ≤ 1) :
    let σ := sigmaOf e
    let S' := TieBreak.lumpSL (LevelStopE4.lstr σ lst) (fun b => Γ (σ b))
      (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b)) (fun b => cap (σ b)) t
    let SG := relabelS σ.symm S'
    let M := AllCells.jx (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b)) t x
    let L := Fintype.card (Fin m) + M * Fintype.card (Fin m)
    let r := levelR K B y d L
    let ε := coins (Bad r st0.pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw S' K hK0 L)
        (fun z => ({z | ¬ Fits S' Ev OB z.2} : Set _).indicator 1 z)
    let F : Option (ℕ × Finset (Fin m)) → ℝ≥0∞ := fun o => o.elim 0 φ
    let mach := ∫⁻ o, F o ∂(coins.map (outMap w p (levelStop n m K P Z A T Ev L H TO TL OR OB
        REC Lab Mp Nl Q M (Nat.ceil qc + 1)) st0 (selAbs m REC)))
    let algY := ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      φ (i, forest G i (LevelStopE4.selListO (slotEdgeE e) lst Γ Tr τ
        (LevelStopE4.lstr σ.symm (fun s => s.toList)) G K qc c x)) ∂(AllCells.cellLaw Γ cap)
    SlotIn L H Y y d st0 → st0.regs 15 = 0 → TabInE e G SG L Ev H TO TL OR st0.mem →
    LayoutU w n m K P Z A T →
    (∀ z ∈ procRegsU n m K P Z A T Ev L H TO TL OR, z.2 < 2 ^ w) →
    (∀ z ∈ stopRegs n K P T M (Nat.ceil qc + 1), z.2 < 2 ^ w) →
    H + L < 2 ^ w → Y + (L + L) + 1 < 2 ^ w →
    st0.regs 64 = K → st0.regs 65 = B → 2 ^ B < 2 ^ w → 1 ≤ B →
    Z + K * n ≤ Lab → CLay w n m Lab Mp Nl Q →
    OB + L ≤ REC → REC + m ≤ T → n + 1 < 2 ^ w → M + 2 < 2 ^ w → 0 ≤ qc → 2 * T < 2 ^ w →
    mach ≤ algY + (ε + ε + ENNReal.ofReal (∑ a, cap a * t)) ∧
      algY ≤ mach + (ε + ε + ENNReal.ofReal (∑ a, cap a * t)) := by
  intro σ S' SG M L r ε F mach algY hin h15 hT hLay hsmall hsmallS hHL hYL h64 h65 hBw hB1 hZL
    hCL hOR hRT hn1 hM2 hqc h2T
  classical
  have hw2 : 2 < 2 ^ w := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hLM : L = (M + 1) * m := by simp [L, Fintype.card_fin]; ring
  have hSS : relabelS σ SG = S' := LevelStopE4.relabelS_symm σ S'
  have hm' : ∀ k, ((relabelS σ SG).mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) =
      y k / d k := by
    intro k
    simp only [relabelS]
    rw [sigma_slotEdge]
    exact hm k
  have hlaw := hasLaw_levelR (L := L) (relabelS σ SG) hK0 hK hy hd hm'
  set Pf : ℕ × List ℕ → Prop := fun z => Fits (relabelS σ SG) Ev OB z.2 with hPf
  set g := gOut r st0.pos (2 ^ w - 2) Pf with hg
  have hgm : Measurable g := measurable_gOut hlaw.1 st0.pos _ _
  set φE := phiE G e SG K qc M with hφE
  have hφm : Measurable (Option.map φE) := Measurable.of_discrete
  set D := g ⁻¹' {none} with hD
  have hDm : MeasurableSet D := hgm (measurableSet_singleton _)
  have hagree : ∀ ω, ω ∉ D →
      outMap w p (levelStop n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M
        (Nat.ceil qc + 1)) st0 (selAbs m REC) ω = (Option.map φE ∘ g) ω := by
    intro ω hω
    rcases hgo : g ω with _ | ⟨i, hs⟩
    · exact absurd (by simp [hD, hgo]) hω
    · obtain ⟨st', c, ⟨k, hrun⟩, -, h60, -, hflag, -⟩ :=
        levelStopE_gOut_run (p := p) (qc := qc) hw G e SG hy hd hin h15 hT hLay hsmall hsmallS
          hHL hYL h64 h65 hBw hB1 hZL hLM hCL hOR hRT hn1 hM2 hqc h2T hgo
      rw [outMap_of_normal (runS_of_exec hrun), Function.comp_apply, hgo, Option.map_some]
      show some (selAbs m REC st') = some (φE (i, hs))
      simp only [selAbs, h60, φE, phiE, Option.some.injEq, Prod.mk.injEq, true_and]
      ext f
      simp [hflag f]
  have h1 := close_of_agree (measurable_outMap _ _ _) (hφm.comp hgm) hDm hagree
  have hFm : Measurable F := Measurable.of_discrete
  have hF1 : ∀ o, F o ≤ 1 := by
    intro o; cases o with
    | none => simp [F]
    | some q => exact hφ q
  obtain ⟨c1, c2⟩ := h1 F hFm hF1
  -- the ideal side is the faithful theorem's `ν`-integral
  have hFaith := LevelStopE4.levelStopE_faithful (n := n) e hlst hΓ hδ G qc hcap ht htx hτ
    (K := K) (B := B) (Ev := Ev) (OB := OB) hy hd hm hK0 hK st0.pos hw2 φ hφ
  simp only at hFaith
  obtain ⟨f1, f2⟩ := hFaith
  have hmid : ∫⁻ o, F o ∂(coins.map (Option.map φE ∘ g)) =
      ∫⁻ o, (fun o : Option (ℕ × List ℕ) => o.elim 0 fun q =>
        φ (q.1, (selF (relabelG G σ) S' q.2
          (StopMain.bselS (relabelG G σ) K qc S' M q.2) q.1).image σ)) o
        ∂(coins.map (gOut r st0.pos (2 ^ w - 2)
          (fun z => Fits (relabelS σ (relabelS σ.symm S')) Ev OB z.2))) := by
    rw [lintegral_map hFm (hφm.comp hgm), lintegral_map Measurable.of_discrete hgm]
    refine lintegral_congr fun ω => ?_
    simp only [Function.comp_apply]
    rcases hgo : g ω with _ | ⟨i, hs⟩
    · simp [F]
    · simp only [Option.map_some, F, Option.elim, φE, phiE]
      rw [show relabelS (sigmaOf e) SG = S' from hSS]
  have hDle : coins D ≤ ε := by
    calc coins D ≤ coins (Bad r st0.pos (2 ^ w - 2) ∪
          {ω | ∃ a n, r (shift st0.pos ω) = some (a, n) ∧ ¬ Pf a}) :=
          measure_mono (gOut_none_sub r st0.pos _ Pf)
      _ ≤ _ := measure_union_le _ _
      _ = ε := by rw [coins_outSet hlaw st0.pos (fun x => ¬ Pf x)]; simp only [ε, hPf, hSS]
  rw [hmid] at c1 c2
  constructor
  · calc mach ≤ _ + coins D := c1
      _ ≤ (algY + (ε + ENNReal.ofReal (∑ a, cap a * t))) + ε := by gcongr
      _ = algY + (ε + ε + ENNReal.ofReal (∑ a, cap a * t)) := by ring
  · calc algY ≤ _ + (ε + ENNReal.ofReal (∑ a, cap a * t)) := f2
      _ ≤ (mach + coins D) + (ε + ENNReal.ofReal (∑ a, cap a * t)) := by gcongr
      _ ≤ (mach + ε) + (ε + ENNReal.ofReal (∑ a, cap a * t)) := by gcongr
      _ = mach + (ε + ε + ENNReal.ofReal (∑ a, cap a * t)) := by ring

/-- **The error term is controlled by the free machine parameter `t`.** -/
theorem small_t {ι : Type} [Fintype ι] (cap : ι → ℝ) {x : ℝ} (hx : 0 < x) {δ : ℝ≥0∞}
    (hδ : 0 < δ) : ∃ t : ℝ, 0 < t ∧ t ≤ x ∧ ENNReal.ofReal (∑ a, cap a * t) ≤ δ := by
  set C := ∑ a, |cap a| + 1 with hC
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ a, |cap a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    linarith
  rcases ENNReal.lt_iff_exists_real_btwn.1 hδ with ⟨r, -, hr0, hr⟩
  have hrpos : 0 < r := ENNReal.ofReal_pos.1 hr0
  refine ⟨min x (r / C), lt_min hx (div_pos hrpos hCpos), min_le_left _ _, ?_⟩
  set t := min x (r / C)
  have ht0 : 0 ≤ t := (lt_min hx (div_pos hrpos hCpos)).le
  have hsum : ∑ a, cap a * t ≤ C * t := by
    rw [← Finset.sum_mul]
    have h1 : ∑ a, cap a ≤ ∑ a, |cap a| := Finset.sum_le_sum fun a _ => le_abs_self _
    exact mul_le_mul_of_nonneg_right (by linarith) ht0
  have hCt : C * t ≤ r := by
    have : t ≤ r / C := min_le_right _ _
    calc C * t ≤ C * (r / C) := mul_le_mul_of_nonneg_left this hCpos.le
      _ = r := by field_simp
  calc ENNReal.ofReal (∑ a, cap a * t) ≤ ENNReal.ofReal r :=
        ENNReal.ofReal_le_ofReal (hsum.trans hCt)
    _ ≤ δ := hr.le

/-- **Depth composition with per-level errors `2 ε_r + Σ_a c_a t_r`.** Under the stage interface
`DepthHypClose` with these per-level errors, the depth-`s` machine program is within
`εb + Σ_{r<s} (2 ε_r + ofReal (Σ_a c_a t_r))` of the bind-form depth law. -/
theorem depth_concrete_close {ι β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
    [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ] [Countable β] [Countable γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {base : Stmt} {level copy lift : ℕ → Stmt} {In : ℕ → ι → State → Prop}
    {dec : ℕ → ι → State → β} {absL : ℕ → ι → State → γ} {q : ι → γ → ι}
    {liftF : ι → γ → β → β} {lev : ℕ → ι → Measure (Option γ)} {ν0 : ι → Measure (Option β)}
    {εb : ℝ≥0∞} (ε : ℕ → ℝ≥0∞) (ct : ℕ → ℝ)
    (H : DepthClose.DepthHypClose w p base level copy lift In dec absL q liftF lev ν0 εb
      (fun r => ε r + ε r + ENNReal.ofReal (ct r))) (s : ℕ) :
    ∀ g st, In s g st →
      Close (coins.map (outMap w p (DepthProgram.depthProg base level copy lift s) st (dec s g)))
        (depthLaw ν0 lev q liftF s g)
        (εb + ∑ r ∈ Finset.range s, (ε r + ε r + ENNReal.ofReal (ct r))) :=
  DepthClose.depth_close_machine H s

end

end ExactMinCut.Section10.DepthConcrete2

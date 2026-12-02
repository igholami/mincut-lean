import Mathlib
import ExactMinCut.Section10.DepthRun

/-!
# The concrete level in `outMap` form

Paper reference: §10 (one recursive step on the machine).

`DepthRun.DepthHyp` asks for the output law of each stage in the form
`coins.map (outMap w p stage st abs)`. This file supplies that form for the concrete machine level
`LevelFull.levelAll`.

* `close_of_agree`: two maps of the bit stream that agree outside a measurable set `D` have
  laws within `coins D` (`RecursionProgram.Close`).
* `Close.trans`: closeness is transitive (distances add).
* `selAbs`: the decoded output of a level from the final state, the index register `60` and the
  record flags `REC + f`.
* **`levelAll_outMap_close`**: the machine level's decoded output law
  `coins.map (outMap w p levelAll st0 (selAbs m REC))` is within `2 ε` of the ideal law
  `coins.map (Option.map φ ∘ rOut r st0.pos)`, where `φ (i, hs) = (i, selF G S hs M i)` and the ideal
  reader output has exactly the law `levelLaw` (`levelAll_close`). Here
  `ε = P[Bad] + P_levelLaw[¬ Fits]`, with `P[Bad] ≤ E[bits]/(2^w − 2)`.

**What this does not do (honest).** `DepthHyp.level_law` asks for an *exact* equality of the level's
output law with a fixed law `lev r g` for every admissible input state. The concrete machine level
satisfies only the closeness above (its behaviour on the overflow and region-overflow events is not
controlled, and the law may depend on memory outside the stated inputs on those events), so
`DepthHyp` cannot be instantiated literally with `levelAll`; the composition over depths needs a
closeness version of `DepthRun.seq_law` (not written). Concrete per-depth memory regions and the
`Preserves` facts for `levelAll` / `copyProg` / `liftProg` (whose store addresses are register-
relative, so `Preserves` needs register invariants) are also not done; the per-level schedule tables
and initial trees remain memory inputs.
-/

namespace ExactMinCut.Section10.DepthConcrete

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.RunProgram ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.LevelContract
  ExactMinCut.Section10.LevelForest ExactMinCut.Section10.LevelFull
  ExactMinCut.Section10.RecursionProgram ExactMinCut.Section10.DepthProgram
  ExactMinCut.Section10.DepthRun ExactMinCut.Section05
open scoped ENNReal

noncomputable section

/-! ### Generic closeness facts -/

/-- Two maps of the bit stream that agree outside a measurable set `D` have laws within `coins D`. -/
theorem close_of_agree {α : Type} [MeasurableSpace α] {g g' : (ℕ → Bool) → α}
    (hg : Measurable g) (hg' : Measurable g') {D : Set (ℕ → Bool)} (hD : MeasurableSet D)
    (h : ∀ ω, ω ∉ D → g ω = g' ω) : Close (coins.map g) (coins.map g') (coins D) := by
  have hpt : ∀ (u u' : (ℕ → Bool) → α) (f : α → ℝ≥0∞), (∀ x, f x ≤ 1) →
      (∀ ω, ω ∉ D → u ω = u' ω) → ∀ ω, f (u ω) ≤ f (u' ω) + D.indicator 1 ω := by
    intro u u' f h1 huu ω
    by_cases hω : ω ∈ D
    · rw [Set.indicator_of_mem hω]; exact (h1 _).trans (by simp)
    · rw [huu ω hω]; exact le_self_add
  intro f hf h1
  rw [lintegral_map hf hg, lintegral_map hf hg']
  have hint : ∀ (u u' : (ℕ → Bool) → α), (∀ ω, ω ∉ D → u ω = u' ω) →
      ∫⁻ ω, f (u ω) ∂coins ≤ ∫⁻ ω, f (u' ω) ∂coins + coins D := by
    intro u u' huu
    calc ∫⁻ ω, f (u ω) ∂coins ≤ ∫⁻ ω, (f (u' ω) + D.indicator 1 ω) ∂coins :=
          lintegral_mono (hpt u u' f h1 huu)
      _ = ∫⁻ ω, f (u' ω) ∂coins + coins D := by
          rw [lintegral_add_right _ (measurable_one.indicator hD), lintegral_indicator_one hD]
  exact ⟨hint g g' h, hint g' g fun ω hω => (h ω hω).symm⟩

/-- Closeness is transitive. -/
theorem Close.trans {α : Type} [MeasurableSpace α] {μ ν ρ : Measure α} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : Close μ ν ε₁) (h₂ : Close ν ρ ε₂) : Close μ ρ (ε₁ + ε₂) := by
  intro f hf h1
  obtain ⟨a1, b1⟩ := h₁ f hf h1
  obtain ⟨a2, b2⟩ := h₂ f hf h1
  constructor
  · calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + ε₁ := a1
      _ ≤ ∫⁻ x, f x ∂ρ + ε₂ + ε₁ := by gcongr
      _ = ∫⁻ x, f x ∂ρ + (ε₁ + ε₂) := by ring
  · calc ∫⁻ x, f x ∂ρ ≤ ∫⁻ x, f x ∂ν + ε₂ := b2
      _ ≤ ∫⁻ x, f x ∂μ + ε₁ + ε₂ := by gcongr
      _ = ∫⁻ x, f x ∂μ + (ε₁ + ε₂) := by ring

/-! ### The decoded output of a level -/

/-- The decoded output of a level: the index register `60` and the record flags. -/
def selAbs (m REC : ℕ) (st : State) : ℕ × Finset (Fin m) :=
  (st.regs 60, Finset.univ.filter fun f : Fin m => st.mem (REC + f) = 1)

open scoped Classical in
/-- The machine output map vanishes only on `Bad ∪ {stops with ¬ P}`. -/
lemma gOut_none_sub {α : Type} (r : Reader α) (pos N : ℕ) (P : α → Prop) :
    gOut r pos N P ⁻¹' {none} ⊆
      Bad r pos N ∪ {ω | ∃ a n, r (shift pos ω) = some (a, n) ∧ ¬ P a} := by
  intro ω hω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, gOut] at hω
  rcases h : r (shift pos ω) with _ | ⟨a, n⟩
  · left
    show (N : ℝ≥0∞) ≤ r.bits (shift pos ω)
    rw [bits_of_none h]; exact le_top
  · rw [h] at hω
    simp only at hω
    by_cases hc : n < N ∧ P a
    · simp [hc] at hω
    · by_cases hn : n < N
      · right; exact ⟨a, n, h, fun hP => hc ⟨hn, hP⟩⟩
      · left
        show (N : ℝ≥0∞) ≤ r.bits (shift pos ω)
        rw [bits_of_some h]; exact_mod_cast not_lt.1 hn

variable {w : ℕ} {p : Program} {n m : ℕ}

/-- **The concrete level in `outMap` form.** The decoded output law of the machine level
`levelAll` (index register and record flags) is within `2 ε` of the ideal law, the image under
`φ (i, hs) = (i, selF G S hs M i)` of the reader output, whose law is exactly `levelLaw`;
`ε = P[Bad] + P_levelLaw[¬Fits]`. -/
theorem levelAll_outMap_close [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B REC Lab M Mp Nl Q : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L ≤ (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (hRT : REC + m ≤ T) :
    let r := levelR K B y d L
    let φ : ℕ × List ℕ → ℕ × Finset (Fin m) := fun x => (x.1, selF G S x.2 M x.1)
    let ε := coins (Bad r st0.pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw S K hK0 L)
        (fun x => ({x | ¬ Fits S Ev REC x.2} : Set _).indicator 1 x)
    Close (coins.map (outMap w p (levelAll n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q) st0
        (selAbs m REC)))
      (coins.map (Option.map φ ∘ rOut r st0.pos)) (ε + ε) ∧
    (∀ f : Option (ℕ × Finset (Fin m)) → ℝ≥0∞,
      ∫⁻ x, f x ∂(coins.map (Option.map φ ∘ rOut r st0.pos)) =
        Probability.Ex (levelLaw S K hK0 L) (fun a => f (some (φ a)))) := by
  intro r φ ε
  classical
  have hw2 : 2 < 2 ^ w := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hlaw := hasLaw_levelR (L := L) S hK0 hK hy hd hm
  set Pf : ℕ × List ℕ → Prop := fun x => Fits S Ev REC x.2 with hPf
  set g := gOut r st0.pos (2 ^ w - 2) Pf with hg
  have hgm : Measurable g := measurable_gOut hlaw.1 st0.pos _ _
  have hφm : Measurable (Option.map φ) := Measurable.of_discrete
  -- (a) agreement outside `{g = none}`
  set D := g ⁻¹' {none} with hD
  have hDm : MeasurableSet D := hgm (measurableSet_singleton _)
  have hagree : ∀ ω, ω ∉ D →
      outMap w p (levelAll n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q) st0 (selAbs m REC) ω =
        (Option.map φ ∘ g) ω := by
    intro ω hω
    rcases hgo : g ω with _ | ⟨i, hs⟩
    · exact absurd (by simp [hD, hgo]) hω
    · obtain ⟨st', c, ⟨k, hrun⟩, -, h60, hflag, -⟩ :=
        gOut_run (p := p) (M := M) hw G S hy hd hin h15 hT hLay hsmall hHL hYL h64 h65 hBw hB1
          hZL hLM hCL hRT hgo
      rw [outMap_of_normal (runS_of_exec hrun), Function.comp_apply, hgo, Option.map_some]
      show some (selAbs m REC st') = some (i, selF G S hs M i)
      simp only [selAbs, h60, Option.some.injEq, Prod.mk.injEq, true_and]
      ext f
      simp [hflag f]
  have h1 := close_of_agree (measurable_outMap _ _ _) (hφm.comp hgm) hDm hagree
  rw [← Measure.map_map hφm hgm] at h1
  -- (b) the machine output map against the reader output
  have h2 := (levelAll_close (w := w) (L := L) (Ev := Ev) (REC := REC) S hy hd hm hK0 hK st0.pos hw2).1
  have h2' := h2.map hφm
  rw [Measure.map_map hφm (measurable_rOut hlaw.1 st0.pos)] at h2'
  -- (c) `coins D ≤ ε`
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

end

end ExactMinCut.Section10.DepthConcrete

import Mathlib
import ExactMinCut.Section10.DepthConcrete

/-!
# Closeness version of the sequential-composition law, and depth composition with it

`DepthRun.seq_law` gives the *exact* output law of `s; t` when the output law of `t` is an exact
kernel of the abstraction of the state reached by `s`. Concrete machine levels only have output laws
*close* to their ideal laws (`DepthConcrete.levelAll_outMap_close`), so this file proves the
closeness version and composes it over depths.

* **`seq_close`**: if the output law of `s` (abstraction `a`) is within `ε₁` of `μ`, and from every
  state that `s` reaches normally the output law of `t` is within `ε₂` of `κ (a st1)`, then the
  output law of `s; t` is within `ε₁ + ε₂` of `μ.bind (o ↦ o.elim (dirac none) κ)`. (Abnormal
  halts and divergence of `s` are the outcome `none`, on both sides.) The proof writes `s; t`
  exactly in bind form with the *whole state* as abstraction (`seq_law` with `a := id`), then
  compares pointwise.
* **`DepthHypClose`**: the stage interface of `DepthRun.DepthHyp` with the base and level laws only
  required to be *close* to the ideal ones, and only on states satisfying the input invariant
  `In` (which each stage establishes for the next through `copy_run`).
* **`depth_close_machine`**: under `DepthHypClose`, the depth-`s` machine output law is within
  `εb + Σ_{r<s} εl r` of the bind-form depth law `DepthRun.depthLaw`.
* **`levelAll_close_ideal`**: the level part instantiated with the concrete `levelAll`: its decoded
  output law is within `2ε` (`ε = P[Bad] + P_levelLaw[¬ Fits]` at the start state) of a *fixed*
  ideal law `levIdeal` (independent of the start state), whose integrals are those of `levelLaw`
  pushed through `(i, hs) ↦ (i, selF G S hs M i)`.

**Not done here.** The copy and lift fields of `DepthHypClose` for the concrete `copyProg` /
`liftProg` with per-depth memory regions (register-relative frames), and the per-level schedule
tables and initial trees, which remain memory inputs of `levelAll`. The error `ε` of
`levelAll_close_ideal` depends on the start state only through `P[Bad]` at its stream position;
any uniform upper bound (e.g. `E[bits]/(2^w − 2)` from `levelAll_close`) can be used via
`Close.mono`.
-/

namespace ExactMinCut.Section10.DepthClose

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.RunProgram ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.LevelContract
  ExactMinCut.Section10.LevelForest ExactMinCut.Section10.LevelFull
  ExactMinCut.Section10.RecursionProgram ExactMinCut.Section10.DepthProgram
  ExactMinCut.Section10.DepthRun ExactMinCut.Section10.DepthConcrete ExactMinCut.Section05
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-! ### (1) The sequential-composition law, closeness version -/

section SeqClose

variable {β γ : Type}

private lemma coins_prob : IsProbabilityMeasure coins := by unfold coins; infer_instance

private lemma elim_prob {δ : Type} (κ : δ → Measure (Option β))
    (hκp : ∀ y, IsProbabilityMeasure (κ y)) (o : Option δ) :
    IsProbabilityMeasure (o.elim (Measure.dirac none) κ) := by
  cases o with
  | none => exact Measure.dirac.isProbabilityMeasure
  | some y => exact hκp y

/-- **Sequential composition, closeness version.** -/
theorem seq_close (s t : Stmt) (st : State) (f : State → β) (a : State → γ)
    (μ : Measure (Option γ)) (κ : γ → Measure (Option β))
    (hκp : ∀ y, IsProbabilityMeasure (κ y)) {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : Close (coins.map (outMap w p s st a)) μ ε₁)
    (h₂ : ∀ ω st1 c, runS w p s st ω = some (.normal, st1, c) →
      Close (coins.map (outMap w p t st1 f)) (κ (a st1)) ε₂) :
    Close (coins.map (outMap w p (.seq s t) st f))
      (μ.bind fun o => o.elim (Measure.dirac none) κ) (ε₁ + ε₂) := by
  classical
  have := coins_prob
  -- exact bind form with the whole state as abstraction
  have hX := seq_law (w := w) (p := p) (γ := State) s t st f id
    (fun st1 => coins.map (outMap w p t st1 f)) (fun _ _ _ _ => rfl)
  rw [hX]
  intro F hF hF1
  set K' : Option State → Measure (Option β) :=
    fun o => o.elim (Measure.dirac none) (fun st1 => coins.map (outMap w p t st1 f)) with hK'
  set K'' : Option γ → Measure (Option β) := fun o => o.elim (Measure.dirac none) κ with hK''
  set G : Option γ → ℝ≥0∞ := fun o => ∫⁻ x, F x ∂K'' o with hG
  have hG1 : ∀ o, G o ≤ 1 := fun o => by
    have := elim_prob κ hκp o
    exact lintegral_le_one hF1
  -- left side as an integral over the bits
  have eL : ∫⁻ x, F x ∂((coins.map (outMap w p s st id)).bind K') =
      ∫⁻ ω, (∫⁻ x, F x ∂K' (outMap w p s st id ω)) ∂coins := by
    rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable hF.aemeasurable,
      lintegral_map Measurable.of_discrete (measurable_outMap _ _ _)]
  have eR : ∫⁻ x, F x ∂(μ.bind K'') = ∫⁻ o, G o ∂μ := by
    rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable hF.aemeasurable]
  have eM : ∫⁻ o, G o ∂(coins.map (outMap w p s st a)) =
      ∫⁻ ω, G (outMap w p s st a ω) ∂coins :=
    lintegral_map Measurable.of_discrete (measurable_outMap _ _ _)
  -- pointwise comparison
  have hpt : ∀ ω, (∫⁻ x, F x ∂K' (outMap w p s st id ω)) ≤ G (outMap w p s st a ω) + ε₂ ∧
      G (outMap w p s st a ω) ≤ (∫⁻ x, F x ∂K' (outMap w p s st id ω)) + ε₂ := by
    intro ω
    rcases hr : runS w p s st ω with _ | ⟨_ | v, st1, c⟩
    · have h1 : outMap w p s st id ω = none :=
        outMap_of_not_normal (fun _ _ h => by rw [hr] at h; cases h)
      have h2 : outMap w p s st a ω = none :=
        outMap_of_not_normal (fun _ _ h => by rw [hr] at h; cases h)
      simp only [h1, h2, hK', hG, hK'', Option.elim_none]
      exact ⟨le_self_add, le_self_add⟩
    · rw [outMap_of_normal hr, outMap_of_normal hr]
      simp only [hK', hG, hK'', Option.elim_some, id]
      exact h₂ ω st1 c hr F hF hF1
    · have h1 : outMap w p s st id ω = none :=
        outMap_of_not_normal (fun _ _ h => by rw [hr] at h; cases h)
      have h2 : outMap w p s st a ω = none :=
        outMap_of_not_normal (fun _ _ h => by rw [hr] at h; cases h)
      simp only [h1, h2, hK', hG, hK'', Option.elim_none]
      exact ⟨le_self_add, le_self_add⟩
  have hGm : Measurable fun ω => G (outMap w p s st a ω) :=
    (Measurable.of_discrete (f := G)).comp (measurable_outMap _ _ _)
  have hAm : Measurable fun ω => ∫⁻ x, F x ∂K' (outMap w p s st id ω) :=
    (Measurable.of_discrete (f := fun o => ∫⁻ x, F x ∂K' o)).comp (measurable_outMap _ _ _)
  have hconst : ∀ (u : (ℕ → Bool) → ℝ≥0∞), Measurable u →
      ∫⁻ ω, (u ω + ε₂) ∂coins = ∫⁻ ω, u ω ∂coins + ε₂ := fun u hu => by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  obtain ⟨c1, c2⟩ := h₁ G Measurable.of_discrete hG1
  rw [eL, eR]
  constructor
  · calc ∫⁻ ω, (∫⁻ x, F x ∂K' (outMap w p s st id ω)) ∂coins
        ≤ ∫⁻ ω, (G (outMap w p s st a ω) + ε₂) ∂coins := lintegral_mono fun ω => (hpt ω).1
      _ = ∫⁻ ω, G (outMap w p s st a ω) ∂coins + ε₂ := hconst _ hGm
      _ = ∫⁻ o, G o ∂(coins.map (outMap w p s st a)) + ε₂ := by rw [eM]
      _ ≤ ∫⁻ o, G o ∂μ + ε₁ + ε₂ := by gcongr
      _ = ∫⁻ o, G o ∂μ + (ε₁ + ε₂) := by ring
  · calc ∫⁻ o, G o ∂μ ≤ ∫⁻ o, G o ∂(coins.map (outMap w p s st a)) + ε₁ := c2
      _ = ∫⁻ ω, G (outMap w p s st a ω) ∂coins + ε₁ := by rw [eM]
      _ ≤ ∫⁻ ω, ((∫⁻ x, F x ∂K' (outMap w p s st id ω)) + ε₂) ∂coins + ε₁ := by
          gcongr with ω; exact (hpt ω).2
      _ = ∫⁻ ω, (∫⁻ x, F x ∂K' (outMap w p s st id ω)) ∂coins + ε₂ + ε₁ := by
          rw [hconst _ hAm]
      _ = ∫⁻ ω, (∫⁻ x, F x ∂K' (outMap w p s st id ω)) ∂coins + (ε₁ + ε₂) := by ring

end SeqClose

/-! ### (2) The stage interface with closeness, (3) depth composition -/

section Depth

variable {ι β γ : Type}

/-- **The stage interface, closeness version.** Like `DepthRun.DepthHyp`, but the base and level
output laws are only required to be within `εb`, resp. `εl r`, of the ideal laws, and only from
states satisfying the input invariant `In`. -/
structure DepthHypClose (w : ℕ) (p : Program) (base : Stmt) (level copy lift : ℕ → Stmt)
    (In : ℕ → ι → State → Prop) (dec : ℕ → ι → State → β) (absL : ℕ → ι → State → γ)
    (q : ι → γ → ι) (liftF : ι → γ → β → β)
    (lev : ℕ → ι → Measure (Option γ)) (ν0 : ι → Measure (Option β))
    (εb : ℝ≥0∞) (εl : ℕ → ℝ≥0∞) : Prop where
  base_close : ∀ g st, In 0 g st → Close (coins.map (outMap w p base st (dec 0 g))) (ν0 g) εb
  level_close : ∀ r g st, In (r + 1) g st →
    Close (coins.map (outMap w p (level r) st (absL r g))) (lev r g) (εl r)
  copy_run : ∀ r g st ω st1 c, In (r + 1) g st →
    runS w p (level r) st ω = some (.normal, st1, c) →
    ∃ st2 c2, In r (q g (absL r g st1)) st2 ∧
      ∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2)
  lift_run : ∀ r g st ω st1 c st2 c2, In (r + 1) g st →
    runS w p (level r) st ω = some (.normal, st1, c) →
    (∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2)) →
    ∀ ω' st3 c3, runS w p (DepthProgram.depthProg base level copy lift r) st2 ω' =
      some (.normal, st3, c3) →
      ∃ st4 c4, (∀ ω'', runS w p (lift r) st3 ω'' = some (.normal, st4, c4)) ∧
        dec (r + 1) g st4 = liftF g (absL r g st1) (dec r (q g (absL r g st1)) st3)
  lev_prob : ∀ r g, IsProbabilityMeasure (lev r g)
  base_prob : ∀ g, IsProbabilityMeasure (ν0 g)

variable {base : Stmt} {level copy lift : ℕ → Stmt} {In : ℕ → ι → State → Prop}
  {dec : ℕ → ι → State → β} {absL : ℕ → ι → State → γ} {q : ι → γ → ι}
  {liftF : ι → γ → β → β} {lev : ℕ → ι → Measure (Option γ)} {ν0 : ι → Measure (Option β)}
  {εb : ℝ≥0∞} {εl : ℕ → ℝ≥0∞}

lemma depthLaw_prob' (hlp : ∀ r g, IsProbabilityMeasure (lev r g))
    (hbp : ∀ g, IsProbabilityMeasure (ν0 g)) :
    ∀ s g, IsProbabilityMeasure (depthLaw ν0 lev q liftF s g) := by
  intro s
  induction s with
  | zero => exact hbp
  | succ r ih =>
    intro g
    have := hlp r g
    rw [depthLaw_succ]
    refine isProb_bind Measurable.of_discrete fun o => ?_
    have := ih (qO q g o)
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

/-- **Depth composition with closeness.** Under `DepthHypClose`, from every input state the
output law of the nested machine program `depthProg s` is within `εb + Σ_{r<s} εl r` of the
bind-form depth law. -/
theorem depth_close_machine
    (H : DepthHypClose w p base level copy lift In dec absL q liftF lev ν0 εb εl) (s : ℕ) :
    ∀ g st, In s g st →
      Close (coins.map (outMap w p (DepthProgram.depthProg base level copy lift s) st (dec s g)))
        (depthLaw ν0 lev q liftF s g) (εb + ∑ r ∈ Finset.range s, εl r) := by
  have hDp := depthLaw_prob' (q := q) (liftF := liftF) H.lev_prob H.base_prob
  induction s with
  | zero =>
    intro g st h
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    exact H.base_close g st h
  | succ r ih =>
    intro g st hin
    have hκp : ∀ x, IsProbabilityMeasure
        ((depthLaw ν0 lev q liftF r (q g x)).map (Option.map (liftF g x))) := fun x => by
      have := hDp r (q g x)
      exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2
        inferInstance
    rw [DepthProgram.depthProg_succ]
    have hseq := seq_close (w := w) (p := p) (level r)
      (.seq (copy r) (.seq (DepthProgram.depthProg base level copy lift r) (lift r))) st (dec (r + 1) g) (absL r g) (lev r g)
      (fun x => (depthLaw ν0 lev q liftF r (q g x)).map (Option.map (liftF g x))) hκp
      (H.level_close r g st hin) (ε₂ := εb + ∑ r' ∈ Finset.range r, εl r') ?_
    · have hk : (fun o : Option γ => o.elim (Measure.dirac none)
          (fun x => (depthLaw ν0 lev q liftF r (q g x)).map (Option.map (liftF g x)))) =
          fun o => (depthLaw ν0 lev q liftF r (qO q g o)).map (liftO liftF g o) := by
        funext o
        cases o with
        | none =>
          have := hDp r g
          show Measure.dirac none = (depthLaw ν0 lev q liftF r g).map (fun _ => none)
          rw [Measure.map_const, measure_univ, one_smul]
        | some x => rfl
      rw [hk, ← depthLaw_succ] at hseq
      refine hseq.mono (le_of_eq ?_)
      rw [Finset.sum_range_succ]
      ring
    · intro ω st1 c hlev
      obtain ⟨st2, c2, hin2, hcopy⟩ := H.copy_run r g st ω st1 c hin hlev
      rw [outMap_seq_det hcopy,
        seq_law (DepthProgram.depthProg base level copy lift r) (lift r) st2 (dec (r + 1) g)
          (dec r (q g (absL r g st1)))
          (fun y => Measure.dirac (some (liftF g (absL r g st1) y))) ?_]
      · have hbd : (coins.map (outMap w p (DepthProgram.depthProg base level copy lift r) st2
            (dec r (q g (absL r g st1))))).bind
            (fun o => o.elim (Measure.dirac none)
              (fun y => Measure.dirac (some (liftF g (absL r g st1) y)))) =
            (coins.map (outMap w p (DepthProgram.depthProg base level copy lift r) st2
              (dec r (q g (absL r g st1))))).map (Option.map (liftF g (absL r g st1))) := by
          rw [← Measure.bind_dirac_eq_map _
            (Measurable.of_discrete (f := Option.map (liftF g (absL r g st1))))]
          congr 1
          funext o
          cases o <;> rfl
        rw [hbd]
        exact (ih _ st2 hin2).map Measurable.of_discrete
      · intro ω' st3 c3 hin3
        obtain ⟨st4, c4, hl, hdec⟩ :=
          H.lift_run r g st ω st1 c st2 c2 hin hlev hcopy ω' st3 c3 hin3
        rw [law_det hl, hdec]

end Depth

/-! ### (4) The level part, instantiated with the concrete `levelAll` -/

section Level

/-- Two measures with the same integrals of all functions are equal. -/
lemma measure_eq_of_lintegral {α : Type} [MeasurableSpace α] {μ ν : Measure α}
    (h : ∀ f : α → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μ = ∫⁻ x, f x ∂ν) : μ = ν := by
  ext A hA
  have := h (A.indicator 1) (measurable_one.indicator hA)
  rwa [lintegral_indicator_one hA, lintegral_indicator_one hA] at this

variable {n m : ℕ}

/-- The fixed ideal level law: the reader's output, read from stream position `0`, pushed through
`(i, hs) ↦ (i, selF G S hs M i)`. -/
def levIdeal [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m)) (S : Schedule (Fin m)) (K B L M : ℕ)
    (y d : ℕ → ℝ) : Measure (Option (ℕ × Finset (Fin m))) :=
  coins.map (Option.map (fun x : ℕ × List ℕ => (x.1, selF G S x.2 M x.1)) ∘
    rOut (levelR K B y d L) 0)

/-- **The level part of `DepthHypClose` for the concrete `levelAll`.** From every start state
satisfying `levelAll_run`'s hypotheses, the decoded output law of `levelAll` is within `2 ε` of the
fixed ideal law `levIdeal` (independent of the start state), where
`ε = P[Bad] + P_levelLaw[¬ Fits]`; the ideal law's integrals are those of `levelLaw` pushed through
`(i, hs) ↦ (i, selF G S hs M i)`. -/
theorem levelAll_close_ideal [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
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
    let ε := coins (Bad (levelR K B y d L) st0.pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw S K hK0 L)
        (fun x => ({x | ¬ Fits S Ev REC x.2} : Set _).indicator 1 x)
    Close (coins.map (outMap w p (levelAll n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q) st0
        (selAbs m REC)))
      (levIdeal G S K B L M y d) (ε + ε) ∧
    (∀ f : Option (ℕ × Finset (Fin m)) → ℝ≥0∞,
      ∫⁻ x, f x ∂(levIdeal G S K B L M y d) =
        Probability.Ex (levelLaw S K hK0 L) (fun a => f (some (a.1, selF G S a.2 M a.1)))) := by
  intro ε
  obtain ⟨hc, hint⟩ := levelAll_outMap_close (p := p) hw G S hy hd hm hK0 hK hin h15 hT hLay hsmall
    hHL hYL h64 h65 hBw hB1 hZL hLM hCL hRT
  -- the same law read from position `0`
  have hint0 : ∀ f : Option (ℕ × Finset (Fin m)) → ℝ≥0∞,
      ∫⁻ x, f x ∂(levIdeal G S K B L M y d) =
        Probability.Ex (levelLaw S K hK0 L) (fun a => f (some (a.1, selF G S a.2 M a.1))) := by
    intro f
    have hlaw := hasLaw_levelR (L := L) S hK0 hK hy hd hm
    have hφm : Measurable (Option.map (fun x : ℕ × List ℕ => (x.1, selF G S x.2 M x.1))) :=
      Measurable.of_discrete
    rw [levIdeal, lintegral_map (measurable_of_countable f) (hφm.comp (measurable_rOut hlaw.1 0))]
    have := lintegral_rOut hlaw 0
      (fun o => f (Option.map (fun x : ℕ × List ℕ => (x.1, selF G S x.2 M x.1)) o))
    simpa [Function.comp_def] using this
  have heq : coins.map (Option.map (fun x : ℕ × List ℕ => (x.1, selF G S x.2 M x.1)) ∘
      rOut (levelR K B y d L) st0.pos) = levIdeal G S K B L M y d :=
    measure_eq_of_lintegral fun f _ => by rw [hint f, hint0 f]
  refine ⟨?_, hint0⟩
  rw [← heq]
  exact hc

end Level

end

end ExactMinCut.Section10.DepthClose

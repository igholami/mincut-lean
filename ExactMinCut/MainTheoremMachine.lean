import Mathlib
import ExactMinCut.MainTheoremWork
import ExactMinCut.Model.ProbLogic2

/-!
# The main theorem on the machine's own bit stream: realized work, explicit closeness error

Paper reference: Theorem 1.2 (the capped procedure), §10.3.

`MainTheoremWork` reduces the work hypothesis to one trial, but the trial space there is
`(tree, oracle coins)`: the recursion's randomness is integrated out in the mathematical tree law
`mainLawOrd`, so its machine cost is not a random variable on that space. This file rebuilds the
trial space on the machine's bits:

* one machine trial is `x = (ω, c) ∈ (ℕ → Bool) × (E → ℕ → Bool)` with law
  `mtrial E = coins ⊗ coinSpace E`: the recursion's fair bits `ω` and the oracle's coins `c`;
* the machine produces the tree `tr ω` (a measurable map, e.g. the depth program's output map
  with a fallback on its failure event) and the oracle runs on `(tr ω, c)`;
* the work of the trial is any measurable `wk x` (e.g. the realized machine cost
  `haltCost … ω`, truncated: `truncWork`), and the total work is `∑_i wk (x_i)`;
* `machCapped`: the capped procedure on the machine's trials.

Main results.

* `close_prod`, `close_pi`: closeness is additive over independent products
  (`B` trials: `B · ε`).
* `close_trial`: if the machine tree law `coins.map tr` is `ε`-close to the tree law `Lw.μ`, the
  machine trial law (pushed to `(tree, coins)`) is `ε`-close to `trialμ G Lw`.
* `lintegral_truncWork`: `∫ min(cost, K) ≤ ∫ 1_good · cost + K · P[goodᶜ]` (the off-good-event
  part of the work is paid at the cap).
* **`machine_correctness_cap`**: for every connected multigraph with positive capacities, if the
  machine's tree law is `ε`-close to `mainLawOrd` and one machine trial's expected work is at most
  `W₁`, the capped procedure with **realized** total work `∑_i wk(x_i)` and cap `6 B W₁` always
  returns a cut capacity (`≥ λ`) and returns `λ` with probability `> 2/3 − B · ε`.
* `machine_correctness_id`: the same with the paper's edge-identifier order.

**The error term does not vanish under the existing hypotheses.** For the levels available on the
machine, `ε` collects `P[Bad]` (reader exceeds `2^w − 2` bits; `≤ E[bits]/(2^w − 2)`), `P[¬Fits]`
(events overflow their region; Markov), and the frozen-horizon term `∑_a c_a t`
(`levelStop_faithful`), summed over the depths (`depth_close`). Each is positive for a fixed word
size `w` and horizon; the success bound is `2/3 − B·ε` with `B = 4000·1000^s`, so it is meaningful
only when `B·ε` is small, i.e. for `w` large enough (`2^w ≫ B · E[bits]`) and the horizon chosen
accordingly. This file does **not** prove that the machine tree law is close to `mainLawOrd`: that is
the hypothesis `hclose`, to be supplied by the composed depth program (`DepthConcrete2`,
`LevelChain*`).
-/

namespace ExactMinCut.MachineMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section10
  ExactMinCut.Section10.RecursionProgram ExactMinCut.OrderMain ExactMinCut.WorkMain
  ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
open ExactMinCut.Model (coins)
open ExactMinCut.Section08 (TreeLaw)
open scoped ENNReal

noncomputable section

/-! ### Closeness of products -/

section Prod

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- One direction of `Close.prod`. -/
lemma prod_le {μ ν : Measure α} {μ' ν' : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] {ε ε' : ℝ≥0∞}
    (h : ∀ g : α → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) → ∫⁻ x, g x ∂μ ≤ ∫⁻ x, g x ∂ν + ε)
    (h' : ∀ g : β → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) → ∫⁻ x, g x ∂μ' ≤ ∫⁻ x, g x ∂ν' + ε')
    (f : α × β → ℝ≥0∞) (hf : Measurable f) (h1 : ∀ z, f z ≤ 1) :
    ∫⁻ z, f z ∂(μ.prod μ') ≤ ∫⁻ z, f z ∂(ν.prod ν') + (ε + ε') := by
  have hg : Measurable fun x => ∫⁻ y, f (x, y) ∂μ' := hf.lintegral_prod_right'
  have hg1 : ∀ x, ∫⁻ y, f (x, y) ∂μ' ≤ 1 := fun x => lintegral_le_one fun y => h1 (x, y)
  have hk : Measurable fun y => ∫⁻ x, f (x, y) ∂ν := hf.lintegral_prod_left'
  have hk1 : ∀ y, ∫⁻ x, f (x, y) ∂ν ≤ 1 := fun y => lintegral_le_one fun x => h1 (x, y)
  calc ∫⁻ z, f z ∂(μ.prod μ') = ∫⁻ x, ∫⁻ y, f (x, y) ∂μ' ∂μ := lintegral_prod _ hf.aemeasurable
    _ ≤ ∫⁻ x, ∫⁻ y, f (x, y) ∂μ' ∂ν + ε := h _ hg hg1
    _ = ∫⁻ y, ∫⁻ x, f (x, y) ∂ν ∂μ' + ε := by
        rw [← lintegral_prod _ hf.aemeasurable, lintegral_prod_symm' _ hf]
    _ ≤ (∫⁻ y, ∫⁻ x, f (x, y) ∂ν ∂ν' + ε') + ε := add_le_add (h' _ hk hk1) le_rfl
    _ = ∫⁻ z, f z ∂(ν.prod ν') + (ε + ε') := by
        rw [lintegral_prod_symm' _ hf]; ring

/-- **Closeness of products**: the distances add. -/
theorem close_prod {μ ν : Measure α} {μ' ν' : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] {ε ε' : ℝ≥0∞}
    (h : Close μ ν ε) (h' : Close μ' ν' ε') : Close (μ.prod μ') (ν.prod ν') (ε + ε') :=
  fun f hf h1 =>
    ⟨prod_le (fun g hg hg1 => (h g hg hg1).1) (fun g hg hg1 => (h' g hg hg1).1) f hf h1,
      prod_le (fun g hg hg1 => (h g hg hg1).2) (fun g hg hg1 => (h' g hg hg1).2) f hf h1⟩

/-- **Closeness of `B` independent copies**: distance `B · ε`. -/
theorem close_pi {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ≥0∞} (h : Close μ ν ε) :
    ∀ B : ℕ, Close (Measure.pi fun _ : Fin B => μ) (Measure.pi fun _ : Fin B => ν) (B * ε)
  | 0 => by
    intro f hf h1
    have e : ∀ ρ : Measure (Fin 0 → α), IsProbabilityMeasure ρ →
        ∫⁻ x, f x ∂ρ = f (fun i => i.elim0) := by
      intro ρ hρ
      have : f = fun _ => f (fun i => i.elim0) := by
        funext x; congr 1; funext i; exact i.elim0
      rw [this, lintegral_const, measure_univ, mul_one]
    rw [e _ inferInstance, e _ inferInstance]
    simp
  | B + 1 => by
    have hB := close_pi h B
    have hp := close_prod h hB
    have eμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) => μ) 0).symm
    have eν := (measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) => ν) 0).symm
    have hm := hp.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B + 1) => α) 0).symm.measurable
    rw [eμ.map_eq, eν.map_eq] at hm
    refine hm.mono (le_of_eq ?_)
    push_cast; ring

end Prod

/-! ### The machine trial space -/

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]

/-- One machine trial: the recursion's fair bits and the oracle's coins. -/
abbrev MΩ₁ (E : Type) [Fintype E] := (ℕ → Bool) × (E → ℕ → Bool)

/-- The law of one machine trial. -/
def mtrial (E : Type) [Fintype E] : Measure (MΩ₁ E) := coins.prod (Section05.coinSpace E)

instance : IsProbabilityMeasure (mtrial E) := by unfold mtrial; infer_instance

/-- The trial outcome seen by the oracle: the machine's tree and the coins. -/
def mΦ (tr : (ℕ → Bool) → Finset E) (x : MΩ₁ E) : Finset E × (E → ℕ → Bool) := (tr x.1, x.2)

omit [DecidableEq E] in
lemma measurable_mΦ {tr : (ℕ → Bool) → Finset E} (htr : Measurable tr) : Measurable (mΦ tr) :=
  (htr.comp measurable_fst).prodMk measurable_snd

omit [DecidableEq E] [DecidableEq V] in
/-- **One machine trial is close to one mathematical trial.** -/
theorem close_trial (G : Multigraph V E) (Lw : TreeLaw G) {tr : (ℕ → Bool) → Finset E}
    (htr : Measurable tr) {ε : ℝ≥0∞} (hclose : Close (coins.map tr) Lw.μ ε) :
    Close ((mtrial E).map (mΦ tr)) (trialμ G Lw) ε := by
  have := Lw.isProb
  have e : (mtrial E).map (mΦ tr) = (coins.map tr).prod (Section05.coinSpace E) := by
    rw [mtrial, ← Measure.map_id (μ := Section05.coinSpace E),
      Measure.map_prod_map _ _ htr measurable_id, Measure.map_id]
    rfl
  rw [e, trialμ]
  simpa using close_prod hclose (close_refl (Section05.coinSpace E))

/-- The trial outcomes of `B` machine trials. -/
def mΦs {B : ℕ} (tr : (ℕ → Bool) → Finset E) (ω : Fin B → MΩ₁ E) :
    Fin B → Finset E × (E → ℕ → Bool) := fun i => mΦ tr (ω i)

omit [DecidableEq E] [DecidableEq V] in
/-- **`B` machine trials are `B·ε`-close to `B` mathematical trials.** -/
theorem close_trials (G : Multigraph V E) (Lw : TreeLaw G) {tr : (ℕ → Bool) → Finset E}
    (htr : Measurable tr) {ε : ℝ≥0∞} (hclose : Close (coins.map tr) Lw.μ ε) (B : ℕ) :
    Close ((Measure.pi fun _ : Fin B => mtrial E).map (mΦs tr)) (trials G Lw B) (B * ε) := by
  have := Lw.isProb
  have e : mΦs (B := B) tr = fun ω i => mΦ tr (ω i) := rfl
  rw [e, Measure.pi_map_pi (fun _ => (measurable_mΦ htr).aemeasurable), trials]
  exact close_pi (close_trial G Lw htr hclose) B

/-! ### Truncated work -/

/-- The truncated work: the realized cost, capped at `K`. -/
def truncWork (cost : (ℕ → Bool) → ℝ≥0∞) (K : ℝ≥0∞) (x : MΩ₁ E) : ℝ≥0∞ := min (cost x.1) K

omit [DecidableEq E] in
lemma measurable_truncWork {cost : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable cost) (K : ℝ≥0∞) :
    Measurable (truncWork (E := E) cost K) :=
  (hc.comp measurable_fst).min measurable_const

omit [DecidableEq E] in
/-- **Expected truncated work**: the cost on the good event plus the cap times the probability of
the bad event. -/
theorem lintegral_truncWork {cost : (ℕ → Bool) → ℝ≥0∞} (hc : Measurable cost) (K : ℝ≥0∞)
    {good : Set (ℕ → Bool)} (hg : MeasurableSet good) :
    ∫⁻ x, truncWork (E := E) cost K x ∂(mtrial E) ≤
      ∫⁻ ω, good.indicator cost ω ∂coins + K * coins goodᶜ := by
  have hpt : ∀ ω, min (cost ω) K ≤ good.indicator cost ω + goodᶜ.indicator (fun _ => K) ω := by
    intro ω
    by_cases h : ω ∈ good
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simpa using h), add_zero]
      exact min_le_left _ _
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (by simpa using h), zero_add]
      exact min_le_right _ _
  have hfst : ∫⁻ x, truncWork (E := E) cost K x ∂(mtrial E) = ∫⁻ ω, min (cost ω) K ∂coins := by
    have hm : MeasurePreserving Prod.fst (mtrial E) coins := by
      unfold mtrial; exact measurePreserving_fst
    exact hm.lintegral_comp (f := fun ω => min (cost ω) K) (hc.min measurable_const)
  rw [hfst]
  calc ∫⁻ ω, min (cost ω) K ∂coins
      ≤ ∫⁻ ω, (good.indicator cost ω + goodᶜ.indicator (fun _ => K) ω) ∂coins := lintegral_mono hpt
    _ = ∫⁻ ω, good.indicator cost ω ∂coins + K * coins goodᶜ := by
        rw [lintegral_add_right (fun ω => good.indicator cost ω)
            (measurable_const.indicator hg.compl), lintegral_indicator_const hg.compl]

/-! ### The capped procedure on the machine's trials -/

/-- The machine's procedure: the least trial output on the machine's trees. -/
def machOut (G : Multigraph V E) (hconn : G.Spans univ) (r : V) (hV : 1 < Fintype.card V)
    {B : ℕ} (hB : 0 < B) (tr : (ℕ → Bool) → Finset E) (ω : Fin B → MΩ₁ E) : ℝ :=
  minOut G hconn r hV hB (mΦs tr ω)

/-- **The capped machine procedure**: if the realized total work reaches `6W`, the retained
single-vertex cut; otherwise the least trial output. -/
def machCapped (G : Multigraph V E) (hconn : G.Spans univ) (r : V) (hV : 1 < Fintype.card V)
    {B : ℕ} (hB : 0 < B) (tr : (ℕ → Bool) → Finset E) (wk : MΩ₁ E → ℝ≥0∞) (W : ℝ≥0∞)
    (ω : Fin B → MΩ₁ E) : ℝ :=
  if 6 * W ≤ trialsWork wk ω then G.cutCap {r} else machOut G hconn r hV hB tr ω

section Main

variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **Main correctness theorem on the machine's bit stream.** For every multigraph with positive
capacities and `λ > 0`: let the machine's tree map `tr` (on the recursion's fair bits) have a law
`ε`-close to the faithful tree law `mainLawOrd`, and let one machine trial's work `wk` (a measurable
function of the trial's bits, e.g. its truncated realized cost) have expectation `≤ W₁`. Then the
capped procedure over `B = trialsCount s` machine trials, with **realized** total work
`∑_i wk(x_i)` and cap parameter `W = B·W₁`, always returns a cut capacity (hence `≥ λ`) and
returns `λ` with probability `> 2/3 − B·ε`. -/
theorem machine_correctness_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    {tr : (ℕ → Bool) → Finset E} (htr : Measurable tr) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : Close (coins.map tr) (mainLawOrd σ hlst s v G hpos hlam).μ ε)
    {wk : MΩ₁ E → ℝ≥0∞} (hwk : Measurable wk) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0) (hWt : W₁ ≠ ⊤)
    (hW : ∫⁻ x, wk x ∂(mtrial E) ≤ W₁) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) tr wk (trialsCount s * W₁) ω) ∧
      (∀ ω, G.minCut ≤ machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) tr wk (trialsCount s * W₁) ω) ∧
      2 / 3 - trialsCount s * ε.toReal <
        (Measure.pi fun _ : Fin (trialsCount s) => mtrial E).real
          {ω | machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) tr wk (trialsCount s * W₁) ω = G.minCut} := by
  set hconn := spans_of_pos hlam
  set hV := one_lt_card_of_minCut_pos hlam
  set B := trialsCount s
  have hB := trialsCount_pos s
  set Lw := mainLawOrd σ hlst s v G hpos hlam
  set W : ℝ≥0∞ := (B : ℝ≥0∞) * W₁
  have hcut : ∀ ω, ∃ S, Multigraph.IsCut S ∧
      G.cutCap S = machCapped G hconn r hV hB tr wk W ω := by
    intro ω
    unfold machCapped
    split_ifs
    · exact ⟨{r}, isCut_singleton hV, rfl⟩
    · exact minOut_isCut G hconn r hV hB _
  refine ⟨hcut, fun ω => ?_, ?_⟩
  · obtain ⟨S, hS, hSeq⟩ := hcut ω
    rw [← hSeq]; exact G.minCut_le hS
  -- the probability
  set P := Measure.pi fun _ : Fin B => mtrial E
  set A := {θ : Fin B → Finset E × (E → ℕ → Bool) | minOut G hconn r hV hB θ = G.minCut}
  have hA : MeasurableSet A := by
    have : A = ⋃ i, (fun θ : Fin B → Finset E × (E → ℕ → Bool) => θ i) ⁻¹'
        {p | trialOut G hconn r hV p = G.minCut} := by
      ext θ
      simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
      exact minOut_eq_iff G hconn r hV hB θ
    rw [this]
    exact MeasurableSet.iUnion fun i => (measurable_pi_apply i) (measurableSet_win G hconn r hV)
  have hΦ : Measurable (mΦs (B := B) tr) :=
    Measurable.of_eval fun i => (measurable_mΦ htr).comp (measurable_pi_apply i)
  -- the mathematical trials succeed with probability `> 5/6`
  have h56 : 5 / 6 < (trials G Lw B).real A := (main_correctness_order σ hlst s v G hpos hlam r).2.2
  -- transfer to the machine trials
  have hcl := (close_trials G Lw htr hclose B).set hA
  rw [Measure.map_apply hΦ hA] at hcl
  have hBε : (B : ℝ≥0∞) * ε ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε
  have hT : (trials G Lw B).real A ≤ P.real (mΦs tr ⁻¹' A) + B * ε.toReal := by
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hBε⟩) hcl.2
    rw [ENNReal.toReal_add (measure_ne_top _ _) hBε, ENNReal.toReal_mul,
      ENNReal.toReal_natCast] at h2
    simpa [measureReal_def] using h2
  -- the cap
  have hwm : Measurable (trialsWork (B := B) wk) := measurable_trialsWork hwk
  have hint : ∫⁻ ω, trialsWork wk ω ∂P ≤ W := by
    rw [lintegral_trialsWork _ hwk]; exact mul_le_mul' le_rfl hW
  have hW0' : W ≠ 0 := mul_ne_zero (by exact_mod_cast hB.ne') hW0
  have hWt' : W ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hWt
  have hC := cap_prob_le P (trialsWork wk) hwm.aemeasurable hW0' hWt' hint
  set C := {ω : Fin B → MΩ₁ E | 6 * W ≤ trialsWork wk ω}
  set Succ := {ω | machCapped G hconn r hV hB tr wk W ω = G.minCut}
  have hsub : mΦs tr ⁻¹' A ⊆ Succ ∪ C := by
    intro ω hω
    by_cases hc : 6 * W ≤ trialsWork wk ω
    · exact Or.inr hc
    · left
      show machCapped G hconn r hV hB tr wk W ω = G.minCut
      unfold machCapped
      simp only [hc, ite_false]
      exact hω
  have hU : P.real (mΦs tr ⁻¹' A) ≤ P.real Succ + P.real C :=
    (measureReal_mono hsub).trans (measureReal_union_le Succ C)
  linarith

end Main

/-! ### The paper's order -/

section EdgeId

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **Main correctness theorem on the machine's bit stream, paper's edge-identifier order.** -/
theorem machine_correctness_id (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : Close (coins.map tr)
      (mainLawOrd (sigmaOf Section10.LevelStopE.eId) (mem_idL (m := m)) s v G hpos hlam).μ ε)
    {wk : MΩ₁ (Fin m) → ℝ≥0∞} (hwk : Measurable wk) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0)
    (hWt : W₁ ≠ ⊤) (hW : ∫⁻ x, wk x ∂(mtrial (Fin m)) ≤ W₁) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) tr wk (trialsCount s * W₁) ω) ∧
      (∀ ω, G.minCut ≤ machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) tr wk (trialsCount s * W₁) ω) ∧
      2 / 3 - trialsCount s * ε.toReal <
        (Measure.pi fun _ : Fin (trialsCount s) => mtrial (Fin m)).real
          {ω | machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) tr wk (trialsCount s * W₁) ω = G.minCut} :=
  machine_correctness_cap (sigmaOf Section10.LevelStopE.eId) mem_idL s v G hpos hlam r htr hε
    hclose hwk hW0 hWt hW

/-- **Realized machine cost as the work.** The instance of `machine_correctness_id` whose
per-trial work is the realized halting cost of a machine program `prog` from state `st` on the
recursion's bits, truncated at `K`; the work hypothesis becomes a bound on the expected cost on a
good event plus `K` times the probability of its complement. -/
theorem machine_correctness_id_cost (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : Close (coins.map tr)
      (mainLawOrd (sigmaOf Section10.LevelStopE.eId) (mem_idL (m := m)) s v G hpos hlam).μ ε)
    (w : ℕ) (p : Model.Program) (prog : Model.Stmt) (st : Model.State) (K : ℝ≥0∞)
    {good : Set (ℕ → Bool)} (hg : MeasurableSet good) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0)
    (hWt : W₁ ≠ ⊤)
    (hW : ∫⁻ ω, good.indicator (Model.haltCost w p prog st) ω ∂coins + K * coins goodᶜ ≤ W₁) :
    let wk := truncWork (E := Fin m) (Model.haltCost w p prog st) K
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) tr wk (trialsCount s * W₁) ω) ∧
      (∀ ω, G.minCut ≤ machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) tr wk (trialsCount s * W₁) ω) ∧
      2 / 3 - trialsCount s * ε.toReal <
        (Measure.pi fun _ : Fin (trialsCount s) => mtrial (Fin m)).real
          {ω | machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) tr wk (trialsCount s * W₁) ω = G.minCut} := by
  intro wk
  have hc : Measurable (Model.haltCost w p prog st) := Model.measurable_haltCost prog st
  exact machine_correctness_id s v G hpos hlam r htr hε hclose (measurable_truncWork hc K) hW0 hWt
    ((lintegral_truncWork hc K hg).trans hW)

end EdgeId

end

end ExactMinCut.MachineMain

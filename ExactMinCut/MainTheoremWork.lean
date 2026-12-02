import Mathlib
import ExactMinCut.MainTheoremOrder

/-!
# The main theorem with the work cap stated per trial

Paper reference: §10.3 (bound (30): the expected work of one trial), Theorem 1.2 (the capped
procedure over `B = trialsCount s` independent trials).

`OrderMain.main_faithful_order_all` (and `_id`, `_whp`, `_depth`) take an abstract work variable
`work : RunΩ E s → ℝ≥0∞` on the space of all `B` trials, with `∫ work ≤ W` as hypothesis. The
paper's accounting is per trial: the total work is the sum of the trials' works, and its
expectation is `B` times one trial's expected work (linearity, (30)). This file makes that step
formal, so that the remaining hypothesis is a bound on **one trial's** expected work under the
trial law `trialμ G (mainLawOrd …)`:

* `lintegral_trialsWork`: for independent trials, `∫ ∑_{i<B} f(ω_i) = B · ∫ f` (exact);
* `main_faithful_order_trial`: the faithful main theorem with `work := trialsWork f` and
  `W := B · W₁`, from `∫ f d(trialμ) ≤ W₁` (only required on connected graphs, where the trials
  are actually run);
* `main_faithful_order_id_trial`: the same in the paper's edge-identifier order;
* `main_faithful_order_depth_trial`: the same at the paper's depth `s(n) ≤ log* n + 1`.

**What is still abstract.** The per-trial work `f` is a function of the trial outcome
`(tree, oracle coins)`; the recursion's own randomness is integrated out in the mathematical tree
law `mainLawOrd`. A machine instantiation needs `f` to be (a bound on) the machine cost of one
trial, whose recursion part is the depth program over the per-level stopping programs
(`Section10/LevelCost.lean` bounds one level's expected cost on its good event).
-/

namespace ExactMinCut.WorkMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section10
  ExactMinCut.OrderMain ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
open scoped ENNReal

noncomputable section

/-! ### Linearity over independent trials -/

/-- The total work of the trials: the sum of the per-trial works. -/
def trialsWork {α : Type*} {B : ℕ} (f : α → ℝ≥0∞) (ω : Fin B → α) : ℝ≥0∞ := ∑ i, f (ω i)

lemma measurable_trialsWork {α : Type*} [MeasurableSpace α] {B : ℕ} {f : α → ℝ≥0∞}
    (hf : Measurable f) : Measurable (trialsWork (B := B) f) :=
  Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)

/-- **Linearity over independent trials**: `∫ ∑_{i<B} f(ω_i) d(μ^B) = B · ∫ f dμ`. -/
theorem lintegral_trialsWork {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {B : ℕ} {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, trialsWork f ω ∂(Measure.pi fun _ : Fin B => μ) = B * ∫⁻ x, f x ∂μ := by
  unfold trialsWork
  rw [lintegral_finsetSum (s := Finset.univ) (f := fun i (ω : Fin B → α) => f (ω i))
    fun i _ => hf.comp (measurable_pi_apply i)]
  have h : ∀ i : Fin B, ∫⁻ ω, f (ω i) ∂(Measure.pi fun _ : Fin B => μ) = ∫⁻ x, f x ∂μ :=
    fun i => (measurePreserving_eval (fun _ : Fin B => μ) i).lintegral_comp hf
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### The main theorems with a per-trial work bound -/

section Main

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- On a disconnected graph the output does not depend on the work variable. -/
lemma finalOut_not_spans (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (h : ¬ G.Spans univ) (work work' : RunΩ E s → ℝ≥0∞) (W W' : ℝ≥0∞) :
    finalOut G hV r s work W = finalOut G hV r s work' W' := by
  funext ω; simp [finalOut, dite_eq_right h]

/-- **Main correctness theorem with a per-trial work bound** (occurrence order `σ ∘ slotEdge`).
The capped procedure with total work `∑_i f(trial i)` and cap parameter `W = B · W₁` always returns
a cut capacity (hence `≥ λ`) and returns `λ` with probability `> 2/3`, provided one trial's
expected work under the trial law is at most `W₁`. -/
theorem main_faithful_order_trial (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (f : Finset E × (E → ℕ → Bool) → ℝ≥0∞) (hf : Measurable f) (W₁ : ℝ≥0∞) (hW0 : W₁ ≠ 0)
    (hWt : W₁ ≠ ⊤)
    (hW : ∀ h : G.Spans univ,
      ∫⁻ x, f x ∂(trialμ G (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h))) ≤
        W₁) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalOut G hV r s (trialsWork f) (trialsCount s * W₁) ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s (trialsWork f) (trialsCount s * W₁) ω) ∧
      2 / 3 < (finalLawOrd σ hlst s v G hpos hV).real
        {ω | finalOut G hV r s (trialsWork f) (trialsCount s * W₁) ω = G.minCut} := by
  have hB0 : (trialsCount s : ℝ≥0∞) ≠ 0 := by exact_mod_cast (trialsCount_pos s).ne'
  have hBW0 : (trialsCount s : ℝ≥0∞) * W₁ ≠ 0 := mul_ne_zero hB0 hW0
  have hBWt : (trialsCount s : ℝ≥0∞) * W₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hWt
  by_cases h : G.Spans univ
  · have hL : finalLawOrd σ hlst s v G hpos hV =
        trials G (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h))
          (trialsCount s) := by
      rw [finalLawOrd, dite_eq_left h]
    refine main_faithful_order_all σ hlst s v G hpos hV r (trialsWork f) _
      (measurable_trialsWork hf).aemeasurable hBW0 hBWt ?_
    rw [hL, trials, lintegral_trialsWork _ hf]
    exact mul_le_mul' le_rfl (hW h)
  · have h0 := main_faithful_order_all σ hlst s v G hpos hV r (fun _ => 0)
      ((trialsCount s : ℝ≥0∞) * W₁) measurable_const.aemeasurable hBW0 hBWt (by simp)
    rwa [finalOut_not_spans G hV r s h (trialsWork f) (fun _ => 0)]

/-- **At the paper's depth** `s = s(n) ≤ log* n + 1`, with a per-trial work bound. -/
theorem main_faithful_order_depth_trial (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (f : Finset E × (E → ℕ → Bool) → ℝ≥0∞) (hf : Measurable f) (W₁ : ℝ≥0∞) (hW0 : W₁ ≠ 0)
    (hWt : W₁ ≠ ⊤)
    (hW : ∀ h : G.Spans univ,
      ∫⁻ x, f x ∂(trialμ G (mainLawOrd σ hlst (depth (Fintype.card V)) v G hpos
        (minCut_pos_of_spans G hpos hV h))) ≤ W₁) :
    depth (Fintype.card V) ≤ logStar (Fintype.card V) + 1 ∧
      (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S =
        finalOut G hV r (depth (Fintype.card V)) (trialsWork f)
          (trialsCount (depth (Fintype.card V)) * W₁) ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r (depth (Fintype.card V)) (trialsWork f)
          (trialsCount (depth (Fintype.card V)) * W₁) ω) ∧
      2 / 3 < (finalLawOrd σ hlst (depth (Fintype.card V)) v G hpos hV).real
        {ω | finalOut G hV r (depth (Fintype.card V)) (trialsWork f)
          (trialsCount (depth (Fintype.card V)) * W₁) ω = G.minCut} :=
  ⟨depth_le_logStar_add_one _,
    main_faithful_order_trial σ hlst (depth (Fintype.card V)) v G hpos hV r f hf W₁ hW0 hWt hW⟩

end Main

section EdgeId

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **Main correctness theorem in the paper's deterministic order, per-trial work bound**:
occurrences and tree ties ordered by edge identifier (edges `Fin m`); total work
`∑_i f(trial i)`, cap parameter `B · W₁`, hypothesis on one trial's expected work. -/
theorem main_faithful_order_id_trial (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (f : Finset (Fin m) × (Fin m → ℕ → Bool) → ℝ≥0∞) (hf : Measurable f) (W₁ : ℝ≥0∞)
    (hW0 : W₁ ≠ 0) (hWt : W₁ ≠ ⊤)
    (hW : ∀ h : G.Spans univ,
      ∫⁻ x, f x ∂(trialμ G (mainLawOrd (sigmaOf Section10.LevelStopE.eId) (mem_idL (m := m)) s
        v G hpos (minCut_pos_of_spans G hpos hV h))) ≤ W₁) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalOut G hV r s (trialsWork f) (trialsCount s * W₁) ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s (trialsWork f) (trialsCount s * W₁) ω) ∧
      2 / 3 < (finalLawOrd (sigmaOf Section10.LevelStopE.eId) (mem_idL (m := m)) s v G hpos
        hV).real {ω | finalOut G hV r s (trialsWork f) (trialsCount s * W₁) ω = G.minCut} :=
  main_faithful_order_trial (sigmaOf Section10.LevelStopE.eId) mem_idL s v G hpos hV r f hf W₁
    hW0 hWt hW

end EdgeId

end

end ExactMinCut.WorkMain

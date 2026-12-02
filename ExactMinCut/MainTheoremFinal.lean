import Mathlib
import ExactMinCut.Section10.AlgStepFinal
import ExactMinCut.MainTheorem2

/-!
# The main correctness theorem on the faithful algorithm law (complete form)

This file restates the correctness and success-probability part of Theorems 1.1/1.2 on the
**faithful** tree law `Section10.AlgStepFinal.mainLawFull` (the algorithm's own all-cells process
law, all initial trees drawn from the predecessor, uncapped `jointLaw` priorities), including:

* the **work cap** of the procedure, whose abort probability is derived by Markov from an
  expected-work bound (`MainTheoremCap.cappedOut`, `cap_prob_le`);
* the **`λ = 0` case**: the procedure first tests connectivity and returns `0` on a disconnected
  graph (`minCut_eq_zero_iff`; the test is a verified machine program, `connCheck_triple`);
* **independent repetition** for the `n^{−d}` remark after Theorem 1.2;
* the paper's **depth** `s = s(n) ≤ log* n + 1`.

Main results:
* `main_final_all`: for every multigraph with positive capacities and at least two vertices, the
  complete capped procedure always returns the capacity of a nontrivial cut (hence a value `≥ λ`)
  and returns `λ` with probability `> 2/3`.
* `main_final_whp`: `R = ⌈d·log₂ n⌉₊ + 1` independent repetitions return `λ` with probability
  `≥ 1 − n^{−d}`.
* `main_final_depth`: `main_final_all` at the depth `s = depth n`, with `depth n ≤ log* n + 1`.

## Remaining hypothesis (exactly one)

* **Expected work.** The work variable `work` of a run and a bound `W` with
  `∫⁻ work ≤ W` (with `W ≠ 0, ⊤`, and `work` measurable) are hypotheses. They stand for the
  running-time analysis (`Section10/RunningTime.lean`), which composes per-component cost
  hypotheses; no single verified machine program for the whole recursion exists yet, so `work` is
  not a concrete program cost. On a disconnected graph no randomness is used and the bound is only
  about the trivial point-mass run.

## Not covered

* **Running time on the machine model.** The bounds `O_h(m + n L_h(n))` and
  `O((m+n) 2^{O(log* n)})` are proved only as a composition of component cost hypotheses
  (`RunningTime.lean`), not for one verified machine program of the whole algorithm.
-/

namespace ExactMinCut

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section10
  ExactMinCut.Section10.AlgStepFinal
open scoped ENNReal

variable {E : Type} [Fintype E] [DecidableEq E]
variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The complete capped procedure on the faithful law -/

/-- **The complete procedure's output**: test connectivity; if disconnected return `0`, otherwise
the capped minimum over the trials. -/
noncomputable def finalOut (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞) (ω : RunΩ E s) : ℝ :=
  if h : G.Spans univ then cappedOut G h r hV (trialsCount_pos s) work W ω else 0

/-- **The complete procedure's law**: on a connected graph the trials of the faithful tree law,
otherwise a point mass (no randomness is used). -/
noncomputable def finalLaw (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLawFull s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (finalLaw s v G hpos hV) := by
  unfold finalLaw; split_ifs <;> infer_instance

lemma finalOut_isCut (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞) (ω : RunΩ E s) :
    ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω := by
  unfold finalOut
  split_ifs with h
  · exact cappedOut_isCut G h r hV (trialsCount_pos s) work W (minOut_isCut G h r hV _) ω
  · exact zero_cut_of_minCut_eq_zero G hV (minCut_eq_zero_of_not_spans G h)

lemma minCut_le_finalOut (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞) (ω : RunΩ E s) :
    G.minCut ≤ finalOut G hV r s work W ω := by
  obtain ⟨S, hS, hSeq⟩ := finalOut_isCut G hV r s work W ω
  rw [← hSeq]
  exact G.minCut_le hS

/-- The success event is measurable when the work variable is. -/
lemma measurableSet_finalOut_eq (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞) (hwm : Measurable work) :
    MeasurableSet {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} := by
  by_cases h : G.Spans univ
  · have hmin : MeasurableSet {ω : RunΩ E s | minOut G h r hV (trialsCount_pos s) ω = G.minCut} := by
      have : {ω : RunΩ E s | minOut G h r hV (trialsCount_pos s) ω = G.minCut} =
          ⋃ i, (fun ω : RunΩ E s => ω i) ⁻¹' {p | trialOut G h r hV p = G.minCut} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
        exact minOut_eq_iff G h r hV _ ω
      rw [this]
      exact MeasurableSet.iUnion fun i => (measurable_pi_apply i) (measurableSet_win G h r hV)
    have hC : MeasurableSet {ω : RunΩ E s | 6 * W ≤ work ω} :=
      measurableSet_le measurable_const hwm
    have : {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} =
        ({ω | 6 * W ≤ work ω} ∩ {_ω | G.cutCap {r} = G.minCut}) ∪
          ({ω | 6 * W ≤ work ω}ᶜ ∩
            {ω | minOut G h r hV (trialsCount_pos s) ω = G.minCut}) := by
      ext ω
      simp only [finalOut, dite_eq_left h, cappedOut, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases hc : 6 * W ≤ work ω <;> simp [hc]
    rw [this]
    exact (hC.inter (MeasurableSet.const _)).union (hC.compl.inter hmin)
  · have : {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} = Set.univ := by
      ext ω
      simp [finalOut, dite_eq_right h, minCut_eq_zero_of_not_spans G h]
    rw [this]; exact MeasurableSet.univ

/-- **Main correctness theorem, complete form.** For every multigraph with positive capacities and
at least two vertices (connected or not), every depth `s`, bookkeeping `v`, root `r`, and every
work variable with expectation at most `W` under the procedure's law (standing for the running-time
hypotheses), the complete capped procedure on the faithful algorithm law
* always returns the capacity of a nontrivial cut, hence a value `≥ λ`;
* returns exactly `λ` with probability `> 2/3`. -/
theorem main_final_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLaw s v G hpos hV)) (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLaw s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLaw s v G hpos hV).real {ω | finalOut G hV r s work W ω = G.minCut} := by
  refine ⟨finalOut_isCut G hV r s work W, minCut_le_finalOut G hV r s work W, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hL : finalLaw s v G hpos hV =
        trials G (mainLawFull s v G hpos hlam) (trialsCount s) := by
      rw [finalLaw, dite_eq_left h]
    rw [hL] at hwm hW
    have hm := (main_correctness_full_cap s v G hpos hlam r work W hwm hW0 hWt hW).2.2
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

/-! ## Independent repetition -/

/-- **Amplification with per-run success `> 2/3`.** Among `R` independent runs some run succeeds
with probability `≥ 1 − (1/3)^R`. -/
theorem pi_some_success_third {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) (h23 : 2 / 3 < μ.real A)
    (R : ℕ) :
    1 - (1 / 3 : ℝ) ^ R ≤ (Measure.pi fun _ : Fin R => μ).real {ω | ∃ j, ω j ∈ A} := by
  have hc : {ω : Fin R → Ω | ∃ j, ω j ∈ A} = {ω | ∀ j, ω j ∉ A}ᶜ := by
    ext ω; simp
  rw [hc, probReal_compl_eq_one_sub (measurableSet_all_fail hA R), pi_all_fail μ A R]
  have h0 : 0 ≤ μ.real Aᶜ := measureReal_nonneg
  have h1 : μ.real Aᶜ ≤ 1 / 3 := by rw [probReal_compl_eq_one_sub hA]; linarith
  linarith [pow_le_pow_left₀ h0 h1 R]

/-- `(1/3)^R ≤ n^{−d}` once `R ≥ d·log₂ n` (`n ≥ 1`). -/
lemma third_pow_le_rpow {n d : ℝ} (hn : 1 ≤ n) {R : ℕ}
    (hR : d * Real.logb 2 n ≤ R) : (1 / 3 : ℝ) ^ R ≤ n ^ (-d) := by
  have hn0 : 0 < n := by linarith
  have h1 : (1 / 3 : ℝ) ^ R ≤ (1 / 2 : ℝ) ^ R :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) R
  have h2 : (1 / 2 : ℝ) ^ R = (2 : ℝ) ^ (-(R : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have h3 : (2 : ℝ) ^ (-(R : ℝ)) ≤ (2 : ℝ) ^ (-(d * Real.logb 2 n)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : (2 : ℝ) ^ (-(d * Real.logb 2 n)) = n ^ (-d) := by
    rw [show -(d * Real.logb 2 n) = Real.logb 2 n * (-d) by ring, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hn0]
  linarith

/-- `R` independent repetitions of the complete capped procedure. -/
noncomputable def finalRepLaw (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (R : ℕ) : Measure (Fin R → RunΩ E s) :=
  Measure.pi fun _ => finalLaw s v G hpos hV

/-- The least value over `R ≥ 1` repetitions. -/
noncomputable def finalRepOut (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞) {R : ℕ} (hR : 0 < R) (ω : Fin R → RunΩ E s) : ℝ :=
  univ.inf' ⟨⟨0, hR⟩, mem_univ _⟩ fun j => finalOut G hV r s work W (ω j)

lemma finalRepOut_eq_iff (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞) {R : ℕ} (hR : 0 < R) (ω : Fin R → RunΩ E s) :
    finalRepOut G hV r s work W hR ω = G.minCut ↔
      ∃ j, finalOut G hV r s work W (ω j) = G.minCut := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := exists_mem_eq_inf'
      (⟨⟨0, hR⟩, mem_univ _⟩ : (univ : Finset (Fin R)).Nonempty)
      fun j => finalOut G hV r s work W (ω j)
    exact ⟨j, hj ▸ h⟩
  · rintro ⟨j, hj⟩
    exact le_antisymm (hj ▸ inf'_le _ (mem_univ j))
      (le_inf' _ _ fun j _ => minCut_le_finalOut G hV r s work W (ω j))

/-- **High-probability version** (remark after Theorem 1.2), on the faithful law with the work
cap. For every real `d`, with `R = ⌈d·log₂ n⌉₊ + 1` independent repetitions (`n = |V|`), the least
returned value is always the capacity of a nontrivial cut (hence `≥ λ`) and equals `λ` except with
probability at most `n^{−d}`. -/
theorem main_final_whp (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : Measurable work) (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLaw s v G hpos hV) ≤ W) (d : ℝ) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      (∀ ω, G.minCut ≤ finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      1 - (Fintype.card V : ℝ) ^ (-d) ≤
        (finalRepLaw s v G hpos hV (repCount d (Fintype.card V))).real
          {ω | finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω = G.minCut} := by
  set R := repCount d (Fintype.card V)
  have hR := repCount_pos d (Fintype.card V)
  refine ⟨fun ω => ?_, fun ω => le_inf' _ _ fun j _ => minCut_le_finalOut G hV r s work W (ω j),
    ?_⟩
  · obtain ⟨j, -, hj⟩ := exists_mem_eq_inf'
      (⟨⟨0, hR⟩, mem_univ _⟩ : (univ : Finset (Fin R)).Nonempty)
      fun j => finalOut G hV r s work W (ω j)
    rw [finalRepOut, hj]
    exact finalOut_isCut G hV r s work W (ω j)
  · have hset : {ω : Fin R → RunΩ E s | finalRepOut G hV r s work W hR ω = G.minCut} =
        {ω | ∃ j, ω j ∈ {ω' : RunΩ E s | finalOut G hV r s work W ω' = G.minCut}} := by
      ext ω; simp only [Set.mem_ofPred_eq]; exact finalRepOut_eq_iff G hV r s work W hR ω
    rw [hset, finalRepLaw]
    have h1 := pi_some_success_third (finalLaw s v G hpos hV)
      (measurableSet_finalOut_eq G hV r s work W hwm)
      (main_final_all s v G hpos hV r work W hwm.aemeasurable hW0 hWt hW).2.2 R
    have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV.le
    have h2 := third_pow_le_rpow hn (le_repCount d (Fintype.card V))
    linarith

/-- **Main correctness at the paper's depth** `s = s(n)`, with `s(n) ≤ log* n + 1`. -/
theorem main_final_depth (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E (depth (Fintype.card V)) → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLaw (depth (Fintype.card V)) v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLaw (depth (Fintype.card V)) v G hpos hV) ≤ W) :
    depth (Fintype.card V) ≤ logStar (Fintype.card V) + 1 ∧
      (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      2 / 3 < (finalLaw (depth (Fintype.card V)) v G hpos hV).real
        {ω | finalOut G hV r (depth (Fintype.card V)) work W ω = G.minCut} :=
  ⟨depth_le_logStar_add_one _,
    main_final_all (depth (Fintype.card V)) v G hpos hV r work W hwm hW0 hWt hW⟩

end ExactMinCut

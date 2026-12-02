import Mathlib
import ExactMinCut.Section06.CompletedPrefix

/-!
# Main correctness theorem on the fully faithful law

This file restates the complete main theorem (all graphs, high probability, paper's depth) for the
procedure whose law is `finalLawAlg`:

* the base level is Section 6 with the algorithm's own prefix rule (a uniform member of the
  *actually completed* prefix of forests; no use of `λ`), `Section06/CompletedPrefix.lean`;
* every recursive level is the faithful step of `Section10/AlgStepFinal.lean` (uncapped geometric
  priorities, all predecessor tree edges as initial trees, the all-cells process law);
* `trialsCount s` independent Algorithm 1 trials, the minimum, and the work cap;
* a connectivity test first (`λ = 0` on disconnected graphs).

Results:
* `main_faithful_all`: always a nontrivial cut capacity (hence `≥ λ`), and `= λ` w.p. `> 2/3`;
* `main_faithful_whp`: `⌈d·log₂ n⌉₊ + 1` independent repetitions give `≥ 1 − n^{−d}`;
* `main_faithful_depth`: the same at the paper's depth `s = depth n ≤ log* n + 1`.

**Sole remaining hypothesis.** The expected-work bound `∫⁻ work ≤ W` (with `W ≠ 0, ⊤`), where
`work` is an abstract (a.e.-)measurable work variable on the procedure's probability space. It
stands for the running-time hypotheses of `Section10/RunningTime.lean`; the cap's abort probability
`≤ 1/6` is *derived* from it by Markov.

**Not covered.** The running time of the procedure on the machine model: `work` is not yet defined
as the cost of a single verified machine program for the whole algorithm, and the component cost
bounds behind `RunningTime.lean` are not all discharged by verified programs.
-/

namespace ExactMinCut

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section10

open scoped ENNReal

variable {E : Type} [Fintype E] [DecidableEq E]
variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Main correctness theorem on the fully faithful law.** For every multigraph with positive
capacities and at least two vertices (connected or not), the complete capped procedure always
returns the capacity of a nontrivial cut (hence `≥ λ`) and returns exactly `λ` with probability
`> 2/3`, given only the expected-work bound. -/
theorem main_faithful_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLawAlg s v G hpos hV)) (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawAlg s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawAlg s v G hpos hV).real {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_final_all_alg s v G hpos hV r work W hwm hW0 hWt hW

/-- `R` independent repetitions of the complete faithful procedure. -/
noncomputable def faithfulRepLaw (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (R : ℕ) : Measure (Fin R → RunΩ E s) :=
  Measure.pi fun _ => finalLawAlg s v G hpos hV

/-- **High-probability version on the fully faithful law.** For every real `d`, with
`R = ⌈d·log₂ n⌉₊ + 1` independent repetitions (`n = |V|`), the least returned value is always the
capacity of a nontrivial cut (hence `≥ λ`) and equals `λ` except with probability at most
`n^{−d}`. -/
theorem main_faithful_whp (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : Measurable work) (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawAlg s v G hpos hV) ≤ W) (d : ℝ) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      (∀ ω, G.minCut ≤ finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      1 - (Fintype.card V : ℝ) ^ (-d) ≤
        (faithfulRepLaw s v G hpos hV (repCount d (Fintype.card V))).real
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
    rw [hset, faithfulRepLaw]
    have h1 := pi_some_success_third (finalLawAlg s v G hpos hV)
      (measurableSet_finalOut_eq G hV r s work W hwm)
      (main_faithful_all s v G hpos hV r work W hwm.aemeasurable hW0 hWt hW).2.2 R
    have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV.le
    have h2 := third_pow_le_rpow hn (le_repCount d (Fintype.card V))
    linarith

/-- **Main correctness on the fully faithful law at the paper's depth** `s = s(n)`, with
`s(n) ≤ log* n + 1`. -/
theorem main_faithful_depth (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E (depth (Fintype.card V)) → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawAlg (depth (Fintype.card V)) v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawAlg (depth (Fintype.card V)) v G hpos hV) ≤ W) :
    depth (Fintype.card V) ≤ logStar (Fintype.card V) + 1 ∧
      (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      2 / 3 < (finalLawAlg (depth (Fintype.card V)) v G hpos hV).real
        {ω | finalOut G hV r (depth (Fintype.card V)) work W ω = G.minCut} :=
  ⟨depth_le_logStar_add_one _,
    main_faithful_all (depth (Fintype.card V)) v G hpos hV r work W hwm hW0 hWt hW⟩

end ExactMinCut

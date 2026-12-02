import Mathlib
import ExactMinCut.MainTheoremR
import ExactMinCut.Section10.RunningTime

/-!
# Main correctness theorem with the recursion's work cap

Paper reference: §1, Theorem 1.2 and §10.4: the procedure is stopped once its total work exceeds
a fixed multiple of its expected work; by Markov's inequality this happens with probability at
most `1/6`, and then the retained cut is returned.

`MainTheoremR.main_correctness_R` states the success probability `> 5/6` of the uncapped
procedure and, separately, `> 2/3` after subtracting *any number* `abort ≤ 1/6`. This file models
the cap on the same probability space (`trials G (mainLawLit …) (trialsCount s)`) and derives the
`abort ≤ 1/6` bound from Markov (`Section10.cap_abort`) instead of assuming it.

**The work random variable is abstract.** `work : Ω → ℝ≥0∞` is any a.e.-measurable function on
the trial space with `∫⁻ work ≤ W`, `W ≠ 0, ⊤`. The hypothesis `hW` stands for the running-time
hypotheses of `Section10/RunningTime.lean` (`theorem_1_2_work`: the expected total work is at most
`c_S(m+n) + B·C₁((s+1)m + n(s+1)²)`); it is **not** derived from a machine program here, because
no single verified machine program for the whole recursion exists yet. Any concrete work
measure satisfying `hW` (for example an operation count of a future verified program) can be
substituted.

**The retained cut.** On abort the procedure returns `G.cutCap {r}`, the cut of a single vertex
(the paper retains the best cut found so far; any genuine cut suffices for soundness).

* `cappedOut`: `cutCap {r}` if `6W ≤ work ω`, else `minOut ω`.
* `cappedOut_isCut`, `minCut_le_cappedOut`: every returned value is a cut capacity, hence `≥ λ`.
* `cap_prob_le`: `P[6W ≤ work] ≤ 1/6` (Markov).
* `main_correctness_cap`: `2/3 < P[cappedOut = λ]`, with no abort hypothesis.
-/

namespace ExactMinCut

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section10 ExactMinCut.Probability

open scoped ENNReal

variable {E : Type} [Fintype E] [DecidableEq E]
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The capped output: the retained single-vertex cut when the work reaches `6W`, otherwise the
minimum over the trials. -/
noncomputable def cappedOut (G : Multigraph V E) (hconn : G.Spans univ) (r : V)
    (hV : 1 < Fintype.card V) {B : ℕ} (hB : 0 < B)
    (work : (Fin B → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (ω : Fin B → Finset E × (E → ℕ → Bool)) : ℝ :=
  if 6 * W ≤ work ω then G.cutCap {r} else minOut G hconn r hV hB ω

/-- A single vertex is a cut when there are at least two vertices. -/
lemma isCut_singleton {r : V} (hV : 1 < Fintype.card V) : Multigraph.IsCut ({r} : Finset V) := by
  refine ⟨singleton_nonempty r, ?_⟩
  intro h
  have : (univ : Finset V).card = 1 := by rw [← h]; simp
  rw [card_univ] at this
  omega

/-- **Every capped output is a cut capacity.** -/
theorem cappedOut_isCut (G : Multigraph V E) (hconn : G.Spans univ) (r : V)
    (hV : 1 < Fintype.card V) {B : ℕ} (hB : 0 < B)
    (work : (Fin B → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hmin : ∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = minOut G hconn r hV hB ω)
    (ω : Fin B → Finset E × (E → ℕ → Bool)) :
    ∃ S, Multigraph.IsCut S ∧ G.cutCap S = cappedOut G hconn r hV hB work W ω := by
  unfold cappedOut
  split_ifs
  · exact ⟨{r}, isCut_singleton hV, rfl⟩
  · exact hmin ω

/-- **Markov for the cap.** -/
theorem cap_prob_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (work : Ω → ℝ≥0∞) (hwm : AEMeasurable work μ) {W : ℝ≥0∞} (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂μ ≤ W) : μ.real {ω | 6 * W ≤ work ω} ≤ 1 / 6 := by
  have h := cap_abort μ work hwm hW0 hWt hW
  have h' := ENNReal.toReal_mono (by norm_num) h
  simpa [measureReal_def] using h'

/-- **Main correctness theorem with the work cap.** On every multigraph with positive capacities
and `λ > 0`, for the literal algorithm law and any work random variable whose expectation is at
most `W` (standing for the running-time hypotheses of `RunningTime.lean`), the capped procedure
always returns the capacity of a cut, hence a value `≥ λ`, and returns `λ` with probability
`> 2/3`. No abort hypothesis remains. -/
theorem main_correctness_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawLit s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawLit s v G hpos hlam) (trialsCount s)) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) work W ω) ∧
      (∀ ω, G.minCut ≤ cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) work W ω) ∧
      2 / 3 < (trials G (mainLawLit s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨h1, -, h5, -⟩ := main_correctness_R s v G hpos hlam r
  set μ := trials G (mainLawLit s v G hpos hlam) (trialsCount s)
  have hcut := cappedOut_isCut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
    (trialsCount_pos s) work W h1
  refine ⟨hcut, fun ω => ?_, ?_⟩
  · obtain ⟨S, hS, hSeq⟩ := hcut ω
    rw [← hSeq]
    exact G.minCut_le hS
  · set A := {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
      (trialsCount_pos s) ω = G.minCut}
    set C := {ω | 6 * W ≤ work ω}
    set P := {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
      (trialsCount_pos s) work W ω = G.minCut}
    have hsub : A ⊆ P ∪ C := by
      intro ω hω
      by_cases hc : 6 * W ≤ work ω
      · exact Or.inr hc
      · left
        show cappedOut _ _ _ _ _ _ _ ω = _
        unfold cappedOut
        simp only [hc, ite_false]
        exact hω
    have hA : μ.real A ≤ μ.real P + μ.real C :=
      (measureReal_mono hsub).trans (measureReal_union_le P C)
    have hC := cap_prob_le μ work hwm hW0 hWt hW
    linarith
end ExactMinCut

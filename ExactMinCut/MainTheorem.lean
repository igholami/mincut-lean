import Mathlib
import ExactMinCut.Section10.Theorem_10_1_Final
import ExactMinCut.Section10.Theorem_10_2_Final
import ExactMinCut.Foundations.IteratedLog

/-!
# Main correctness theorem (the probabilistic part of Theorems 1.1 and 1.2)

Paper reference: §1, Theorems 1.1 and 1.2. Both state that exact global minimum cut "can be
computed with success probability at least two thirds", that "the algorithm always returns a
nontrivial cut with its exact capacity", and give running-time bounds (`O_h(m + n L_h(n))` resp.
`O((m+n) 2^{O(log* n)})`).

## What is proved here

The composed randomized procedure of §10, as a mathematical object:

1. draw a tree `T` from the recursive law `lawAt s` of Theorem 10.1 (`theorem_10_1_final`);
2. run `B = 4000·1000^s` independent trials, each drawing a tree from that law and running
   Algorithm 1 (Theorem 5.1, `Section05.output`) with fresh coins on its rooted version;
3. return the least value (`minOut`).

`main_correctness`: for every multigraph `G` on vertex type `V` with positive edge capacities and
`λ(G) > 0`, every depth `s`, every vertex-count bookkeeping `v` and every initial-tree selector
`tp`:
* **soundness**: every possible returned value is the capacity of a nontrivial cut (so `≥ λ`);
* **success**: the returned value equals `λ` with probability `> 5/6`;
* **with abort accounting**: for any abort probability `≤ 1/6`, the success bound exceeds `2/3`.

`main_correctness_depth` instantiates the depth with the paper's `s(n)` of (26)
(`Foundations.IteratedLog.depth`), which satisfies `s(n) ≤ log* n + 1`
(`depth_le_logStar_add_one`).

`zero_cut_of_minCut_eq_zero`: for `λ = 0` (with at least two vertices), some nontrivial cut has
capacity `0`. The procedure above is not stated for this case (its recursion requires `λ > 0`).

## What is NOT covered (honest list)

* **Running time.** The bounds `O_h(m + n L_h(n))` (Theorem 1.1) and `O((m+n) 2^{O(log* n)})`
  (Theorem 1.2) on the WordRAM-style machine model are not proved for the composed procedure. Only
  some components have verified machine implementations with cost bounds (the capped sampling pass
  of Algorithm 1, connected components, tree passes); the recursion of §§8–10 is a mathematical
  law (`lawAt`), not a machine program.
* **Machine-level implementation of the recursion** (event lists, cells, contraction, recursive
  calls) is not formalized; `lawAt` is the law such an implementation would sample from.
* **Initial-tree selector.** `lawAt` takes a deterministic per-graph selector `tp` of initial
  trees (any choice works, including `∅`); in the paper the initial trees are drawn from the
  predecessor law. The guarantee holds for every selector.
* **Abort / work cap of the recursion.** The laws describe the uncapped recursion; the work cap
  only affects running time and its failure probability enters here as a number `abort ≤ 1/6`.
  (Algorithm 1's own cap is modelled exactly: `Section05.CappedSampling`.)
* **Base law.** The depth-0 law is chosen (`choose`) among laws with the guarantee provided by
  Section 6 (`base_good`); only its guarantee is used.
* **The `n^{−d}` amplification remark** after Theorem 1.2 is not formalized separately.
-/

namespace ExactMinCut

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section10
open scoped ENNReal

variable {E : Type} [Fintype E] [DecidableEq E]

/-- A positive minimum cut forces at least one edge. -/
lemma nonempty_edges_of_minCut_pos {V : Type} [Fintype V] [DecidableEq V] {G : Multigraph V E}
    (hlam : 0 < G.minCut) : Nonempty E := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  obtain ⟨S, -, hS⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hb : G.boundary S = ∅ := Finset.eq_empty_of_isEmpty _
  have h0 : G.cutCap S = 0 := by
    simp [Multigraph.cutCap, Multigraph.capOf, hb]
  linarith

/-- The number of independent trials at depth `s`. -/
def trialsCount (s : ℕ) : ℕ := 4000 * 1000 ^ s

lemma trialsCount_pos (s : ℕ) : 0 < trialsCount s := by unfold trialsCount; positivity

section Main

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The tree law of Theorem 10.1 at depth `s` for a multigraph with positive capacities and
`λ > 0`. -/
noncomputable def mainLaw (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) :
    TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAt tp s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLaw_guarantee
    (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLaw tp s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact theorem_10_1_final tp s v G hpos hlam

/-- **Main correctness theorem** (probabilistic part of Theorems 1.1/1.2). For every multigraph
with positive capacities and `λ > 0`, every depth `s`, root `r`, bookkeeping `v` and initial-tree
selector `tp`: running `4000·1000^s` independent trials (tree from the Theorem 10.1 law, then
Algorithm 1 with fresh coins) and returning the least value
* always returns the capacity of a nontrivial cut, hence a value `≥ λ`;
* returns exactly `λ` with probability `> 5/6`;
* and, for any abort probability `≤ 1/6`, succeeds with probability `> 2/3`. -/
theorem main_correctness
    (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut)
    (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLaw tp s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} ∧
      ∀ abort : ℝ, abort ≤ 1 / 6 →
        2 / 3 < (trials G (mainLaw tp s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} - abort := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLaw tp s v G hpos hlam) (mainLaw_guarantee tp s v G hpos hlam) hmin hlam
    (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  refine ⟨h1, h2, h5, fun abort ha => ?_⟩
  unfold trialsCount
  linarith

/-- **Main correctness theorem with the paper's depth** `s(n)` of (26), `n = |V|`; note
`s(n) ≤ log* n + 1` (`depth_le_logStar_add_one`). -/
theorem main_correctness_depth
    (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V) :
    depth (Fintype.card V) ≤ logStar (Fintype.card V) + 1 ∧
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos (depth (Fintype.card V))) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos (depth (Fintype.card V))) ω) ∧
      5 / 6 < (trials G (mainLaw tp (depth (Fintype.card V)) v G hpos hlam)
          (trialsCount (depth (Fintype.card V)))).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos (depth (Fintype.card V))) ω = G.minCut} :=
  ⟨depth_le_logStar_add_one _,
    (main_correctness tp (depth (Fintype.card V)) v G hpos hlam r).1,
    (main_correctness tp (depth (Fintype.card V)) v G hpos hlam r).2.1,
    (main_correctness tp (depth (Fintype.card V)) v G hpos hlam r).2.2.1⟩

/-- For `λ = 0` (at least two vertices), some nontrivial cut has capacity `0`. -/
lemma zero_cut_of_minCut_eq_zero (G : Multigraph V E) (hV : 1 < Fintype.card V)
    (h0 : G.minCut = 0) : ∃ S, Multigraph.IsCut S ∧ G.cutCap S = 0 := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut hV
  exact ⟨S, hS, hSeq.trans h0⟩

end Main

end ExactMinCut

import Mathlib
import ExactMinCut.MainTheoremMSTBase
import ExactMinCut.Section06.Section6Raw2

/-!
# The machine-faithful base law: Section 6 with the machine's scale law and the stored MST

Paper reference: §6.2 ("Compute any maximum spanning tree for the aggregate capacities, and let
`w` be its least edge capacity … An endpoint failure returns the stored tree"), §6.3 ("an empty
prefix returns the stored tree"). The DFS spanning tree of the paper's §9 ("store a DFS spanning
tree for use on abort") belongs to the recursive step's abort, not to the base.

**The paper's stored tree.** It is the maximum spanning tree for the aggregate capacities, the same
tree that gives the bracket `w`. The machine's Section 6 program (`Section6Raw2.sec6Raw2_law`:
`msfB`'s maximum spanning tree `T` of the pair graph, stored on original edges as
`T.image firstRep`) matches it. `CompletedPrefix.baseFamLitAlg` instead uses an arbitrary spanning
tree (`hex.choose`) and the ideal scale law `testPMF`.

* `machLawAlg`: the machine-faithful base law on the aggregated graph. It is `fullAlg` with the
  machine's scale law `μ0W` (the decoded law of the division-free scale chain) and a stored tree
  `T₀`, repaired to a tree law.
* `machLawAlg_eq`: no repair is needed. The law is exactly the law of `fullAlg`'s returned tree,
  because the returned tree spans with probability one (`fullAlg_not_spanning_zero`).
* **`machLawAlg_guarantee`**: the common guarantee `1/200 = targetProb 0`, from Corollary 6.2 for the
  machine scale law (`fullAlg_cor_6_2_machineW`) and `repair_lower`. It holds for every spanning
  stored tree, in particular the paper's maximum spanning tree.
* **`machine_eq_machLaw`** (`h0` with `ε₀ = 0` on the aggregated graph): the machine's decoded
  output law in the form `sec6Raw2_law` proves is exactly `machLawAlg` (wrapped in `some`).

**Not done (needed to turn this into a base family `B0` on every recursion instance).**
1. A verified aggregation program. The recursion's instances are quotients with loops and parallel
   edges. `sec6Raw2_law` takes the loop-free simple pair graph `G`, the pair table, the summed pair
   capacities and the original capacities. Computing these (loop deletion, grouping parallel edges
   by endpoint pair, summing) has no verified program. With it, `B0 H` is `machLawAlg` relabelled
   through the aggregation, as in `baseLitPosAlg`.
2. Ties among pair capacities: not an obstacle. `TieWeights.sec6Raw2_law_tie` gives the same
   output law without `Function.Injective G.cap` (`msfB` breaks ties by edge index); what remains
   is to feed `machine_eq_machLaw` from it.
3. The per-instance parameters of `machLawAlg_guarantee`: the layout, the bracket conditions,
   `hδ : ∑ testBound + δ₂ ≤ 1/2000`, and `hLc`. These must be discharged per instance (the bracket
   from the maximum spanning tree, `Section06.bracket_agg`; the test budget from the choice of
   `L_s`, as in `baseLitPosAlg`).
-/

namespace ExactMinCut.MachineBase

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section06
  ExactMinCut.Section06.Section6Final ExactMinCut.Model ExactMinCut.Section10
open ExactMinCut.Section06.Section6Full (UofM UofM_pos)
open ExactMinCut.Section06.ScaleProg ExactMinCut.Section06.ScaleChain ExactMinCut.Section06.ScaleChainW
  ExactMinCut.Section09.CountSampler
open scoped ENNReal

noncomputable section

section Law

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m)) {ord : Fin nv → ℕ}
variable {O : Type} [Fintype O] {pair : O → Fin m} {c : O → ℝ}

/-- **The machine-faithful base law** on the aggregated graph: Section 6's returned tree
(`fullAlg`) with the machine's scale law `μ0W` (the decoded law of the division-free scale chain
from the post-prefix state `st`) and the stored tree `T₀` (the machine's maximum spanning tree on
original edges), repaired to a tree law. -/
def machLawAlg (L : ℕ) (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Simple G) (hV : 1 < Fintype.card (Fin nv)) (C : CPar) (h WA : ℕ) (st : State)
    {wr : ℝ} (hwr : 0 < wr) (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    (T₀ : Finset O) (hT₀ : (origGraph G pair c hc).IsSpanningTree T₀) :
    TreeLaw (origGraph G pair c hc) :=
  repairLaw (origGraph G pair c hc)
    (fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA st) (UofM wr) (UofM_pos hwr) hc
      hsurj).toMeasure
    (fun ω => treeAlg G L T₀ ω) T₀ hT₀ (outcome_measurable _)

/-- **No repair is needed**: the base law is exactly the law of `fullAlg`'s returned tree (the
returned tree is a spanning tree with probability one). This is the law `Section6Raw2.sec6Raw2_law`
proves for the machine program (inside `optLaw`). -/
theorem machLawAlg_eq (L : ℕ) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card (Fin nv)) (C : CPar) (h WA : ℕ) (st : State) {wr : ℝ} (hwr : 0 < wr)
    (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (T₀ : Finset O)
    (hT₀ : (origGraph G pair c hc).IsSpanningTree T₀) :
    (machLawAlg (w := w) (p := p) G L hinj hloop hsimple hV C h WA st hwr hc hsurj T₀ hT₀).μ =
      ((fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA st) (UofM wr) (UofM_pos hwr) hc
        hsurj).map (treeAlg G L T₀)).toMeasure := by
  set P := fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA st) (UofM wr) (UofM_pos hwr) hc
    hsurj
  rw [← PMF.toMeasure_map _ _ (outcome_measurable _)]
  show P.toMeasure.map (repairF (origGraph G pair c hc) T₀ fun ω => treeAlg G L T₀ ω) = _
  refine Measure.map_congr ?_
  have h0 := fullAlg_not_spanning_zero (G := G) (L := L) (hinj := hinj) (hloop := hloop)
    (hsimple := hsimple) (hV := hV) (μS := μ0W w p C m nv h WA st) (Uof := UofM wr)
    (hpos := UofM_pos hwr) (hc := hc) (hsurj := hsurj) hT₀
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h0
  simp only [Set.mem_ofPred_eq, repairF] at hω ⊢
  intro hs
  exact hω (by simp [hs])

/-- **The machine-faithful base law has the common guarantee `1/200`.** The conditions are those of
`fullAlg_cor_6_2_machineW` (Corollary 6.2 for the machine scale law): the layouts, the bracket
`wr ≤ λ ≤ 2^T wr/16`, the per-test failure budget, and a spanning stored tree. -/
theorem machLawAlg_guarantee {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card (Fin nv)) (hMA : MAOrder G ord)
    (hlam : 0 < G.minCut) (hwr : 0 < wr) (hT : 0 < C.T)
    (hwl : wr ≤ G.minCut) (hTl : 16 * G.minCut ≤ 2 ^ C.T * wr)
    (L : ℕ) (hL32 : 32000 ≤ L) (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    (hcap : ∀ e, G.cap e = pcap pair c e) (T₀ : Finset O)
    (hT₀ : (origGraph G pair c hc).IsSpanningTree T₀)
    {δ₂ : ℝ} (hδ2 : 0 < δ₂)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card (Fin nv) : ℝ) - 1) / δ₂) ≤ L)
    (hδ : ∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr (LsOf h) i + δ₂ ≤ 1 / 2000) :
    HasCommonGuarantee _
      (machLawAlg (w := w) (p := p) G L hinj hloop hsimple hV C h WA st hwr hc hsurj T₀ hT₀)
      (1 / 200) := by
  set P := fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA st) (UofM wr) (UofM_pos hwr) hc
    hsurj with hPdef
  set μ := P.toMeasure with hμdef
  set H := origGraph G pair c hc with hHdef
  have hmeas : Measurable (repairF H T₀ (fun ω : Section06.Outcome ℕ (Fin m) O => treeAlg G L T₀ ω)) := outcome_measurable _
  have hmin : H.minCut = G.minCut := origGraph_minCut G hc hcap
  have hcor := fun B₀ B₁ B₂ hc₀ hc₁ hc₂ => fullAlg_cor_6_2_machineW (p := p) G ord hh hC hL hWA
    hin hinj hloop hsimple hV hMA hlam hwr hT hwl hTl L hL32 hc hsurj hcap T₀ hδ2 hLc hδ B₀ B₁ B₂
    hc₀ hc₁ hc₂
  show HasCommonGuarantee H (repairLaw H μ (fun ω : Section06.Outcome ℕ (Fin m) O => treeAlg G L T₀ ω) T₀ hT₀ hmeas) (1 / 200)
  have hns : μ.real {ω | ¬H.IsSpanningTree (treeAlg G L T₀ ω)} = 0 := by
    rw [measureReal_def, hμdef, hPdef, fullAlg_not_spanning_zero hT₀, ENNReal.toReal_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    have hcB : ∑ x ∈ B, c x ≤ 49 / 100 * G.minCut := by rw [← hmin]; exact hB
    have h1 := (hcor B ∅ ∅ hcB (by simp; positivity) (by simp; positivity)).1
    have hlow := repair_lower H μ (fun ω : Section06.Outcome ℕ (Fin m) O => treeAlg G L T₀ ω) T₀ hT₀ hmeas (fun T => Disjoint T B)
    have heq : {ω : Section06.Outcome ℕ (Fin m) O | Disjoint (treeAlg G L T₀ ω) B} =
        {ω | (treeAlg G L T₀ ω ∩ B).card ≤ 0} := by
      ext ω; simp [Finset.disjoint_iff_inter_eq_empty]
    rw [heq] at hlow
    have h1' : (97 : ℝ) / 10000 ≤
        μ.real {ω : Section06.Outcome ℕ (Fin m) O | (treeAlg G L T₀ ω ∩ B).card ≤ 0} := h1
    linarith
  · intro B hB
    have hcB : ∑ x ∈ B, c x ≤ 37 / 50 * G.minCut := by rw [← hmin]; exact hB
    have h1 := (hcor ∅ B ∅ (by simp; positivity) hcB (by simp; positivity)).2.1
    have hlow := repair_lower H μ (fun ω : Section06.Outcome ℕ (Fin m) O => treeAlg G L T₀ ω) T₀ hT₀ hmeas
      (fun T => (T ∩ B).card ≤ 1)
    have h1' : (2521 : ℝ) / 10000 ≤
        μ.real {ω : Section06.Outcome ℕ (Fin m) O | (treeAlg G L T₀ ω ∩ B).card ≤ 1} := h1
    linarith
  · intro S hS
    have hcB : ∑ x ∈ H.boundary S, c x ≤ G.minCut := by
      have h1 : ∑ x ∈ H.boundary S, c x = H.cutCap S := rfl
      rw [h1, hS.2, hmin]
    have h1 := (hcor ∅ ∅ (H.boundary S) (by simp; positivity) (by simp; positivity) hcB).2.2
    have hlow := repair_lower H μ (fun ω : Section06.Outcome ℕ (Fin m) O => treeAlg G L T₀ ω) T₀ hT₀ hmeas
      (fun T => (T ∩ H.boundary S).card ≤ 2)
    have h1' : (326 : ℝ) / 1000 < μ.real {ω : Section06.Outcome ℕ (Fin m) O |
        (treeAlg G L T₀ ω ∩ H.boundary S).card ≤ 2} := h1
    linarith

/-- **`h0` with `ε₀ = 0` on the aggregated graph.** If a machine's decoded output law is the
`optLaw` form proved by `Section6Raw2.sec6Raw2_law`, it is exactly the machine-faithful base law
(wrapped in `some`). -/
theorem machine_eq_machLaw (L : ℕ) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card (Fin nv)) (C : CPar) (h WA : ℕ) (st : State) {wr : ℝ} (hwr : 0 < wr)
    (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (T₀ : Finset O)
    (hT₀ : (origGraph G pair c hc).IsSpanningTree T₀) {X : Measure (Option (Finset O))}
    (hX : X = Section6Program.optLaw
      ((fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA st) (UofM wr) (UofM_pos hwr) hc
        hsurj).map (treeAlg G L T₀))) :
    X = (machLawAlg (w := w) (p := p) G L hinj hloop hsimple hV C h WA st hwr hc hsurj T₀
      hT₀).μ.map some := by
  rw [hX, machLawAlg_eq, Section6Program.optLaw, PMF.toMeasure_map _ _ measurable_from_top]

end Law

end

end ExactMinCut.MachineBase

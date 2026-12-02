import Mathlib
import ExactMinCut.Section10.Step_Law
import ExactMinCut.Section06.Base_Distribution2

/-!
# Theorem 10.1: the induction over depths, for tree laws

Paper reference: §10, Theorem 10.1 ("starting from the base distribution of Lemma 6.1 and applying
Theorem 9.9 `s` times gives a distribution with common guarantee `p_s = (1/200)·1000^{−s}`") and
Theorem 10.2 (amplification).

**(1) Base level.** `baseLaw` turns the Section 6 procedure (`Section06.full`) into a `TreeLaw` of
the original multigraph `origGraph G pair c hc`: the returned tree is kept when it is a spanning
tree and replaced by a fixed spanning tree otherwise (`repairLaw`). Non-spanning outputs have
probability at most `P[Evᶜ] ≤ 1/2000` (`full_bad`, `full_not_spanning_zero`), so Corollary 6.2's
bounds drop by at most `1/2000`; `base_guarantee` shows the common guarantee `1/200 = targetProb 0`.
The bridge between the pair graph and the original multigraph is `origGraph_cutCap`,
`origGraph_minCut` (every cut has the same capacity in both).

**(2) Induction.** `Solvable E Adm p`: every admissible multigraph on edge type `E` (vertex types in
one universe) has a tree law with common guarantee `p`.
* `step_solvable`: with one constant `Cst` (from `step_budget`), at depth `r < s`, if the class
  `Adm` is solvable with `p ≥ targetProb r`, then every graph carrying `StepData` (the schedule
  law and conditions of `outerLaw_guarantee` at `K = Cst(s+1+L_{s−r+1}(v))`,
  `R = L_{s−r}(v)⁴`) whose selected quotients are all in `Adm` has a tree law with common
  guarantee `targetProb (r+1)`. The predecessor kernel is built by choice from `Solvable`.
* `AdmAt`: the admissible classes by depth: depth `0` is `BaseData` (a Section 6 instance), depth
  `r+1` is `StepData` whose selected quotients are admissible at depth `r`.
* `theorem_10_1`: for every `s` and every depth `r ≤ s`, `AdmAt r` is solvable with
  `targetProb r`; in particular a graph admissible at depth `s` has a tree law with common
  guarantee `targetProb s = (1/200)·1000^{−s}`.

**(3) Theorem 10.2.** `theorem_10_2`: a trial draws a tree from a law with common guarantee
`targetProb s` and succeeds with probability `f T ≥ 1/10` whenever `T` crosses a fixed minimum cut
at most twice (Theorem 5.1, `Section05.theorem_5_1`, for the rooted version of `T`). Then each
trial succeeds with probability `≥ targetProb s / 10`, `4000·1000^s` independent trials all fail
with probability `< 1/6`, and with an abort probability `≤ 1/6` the success exceeds `2/3`.

**What remains as hypotheses.**
* `StepData`'s schedule conditions (envelope, mesh, horizon, crossing-mean budgets) and avoidance
  on `ν` (see `Step_Law.lean`); they are not derived from the algorithm's grid schedule here.
* That the graphs met in the recursion are admissible is the definition of `AdmAt`; the
  depth/vertex bookkeeping `v` and its relation to the chain of (30) are not tied together.
* Theorem 5.1 enters through `f`; the conversion of a spanning `Finset` of edges into the
  `RootedTree` used in `Section05` and the independence of trials are not formalized.
-/

namespace ExactMinCut.Section10

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Probability
open scoped ENNReal

noncomputable section

/-! ## The pair graph and the original multigraph -/

section Bridge

variable {V E O : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype O]

lemma origGraph_cutCap (G : Multigraph V E) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
    (hcap : ∀ e, G.cap e = Section06.pcap pair c e) (S : Finset V) :
    (Section06.origGraph G pair c hc).cutCap S = G.cutCap S := by
  have hL : (Section06.origGraph G pair c hc).cutCap S =
      ∑ a, if G.Crosses S (pair a) then c a else 0 := by
    unfold Multigraph.cutCap Multigraph.capOf Multigraph.boundary
    rw [Finset.sum_filter]
    rfl
  have hR : G.cutCap S = ∑ a, if G.Crosses S (pair a) then c a else 0 := by
    unfold Multigraph.cutCap Multigraph.capOf
    simp_rw [hcap, Section06.pcap, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]
    simp [Multigraph.boundary]
  rw [hL, hR]

lemma origGraph_minCut (G : Multigraph V E) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
    (hcap : ∀ e, G.cap e = Section06.pcap pair c e) :
    (Section06.origGraph G pair c hc).minCut = G.minCut := by
  unfold Multigraph.minCut
  have : (Section06.origGraph G pair c hc).cutCap = G.cutCap :=
    funext (origGraph_cutCap G hc hcap)
  rw [this]

end Bridge

/-! ## Repairing a random edge set into a tree law -/

section Repair

variable {Ω V O : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [Fintype O]
  [DecidableEq O]

/-- Keep `X ω` when it is a spanning tree, else return the fixed spanning tree `T₀`. -/
def repairF (H : Multigraph V O) (T₀ : Finset O) (X : Ω → Finset O) (ω : Ω) : Finset O :=
  if H.IsSpanningTree (X ω) then X ω else T₀

/-- The law of the repaired output: a tree law. -/
def repairLaw (H : Multigraph V O) (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Finset O)
    (T₀ : Finset O) (hT₀ : H.IsSpanningTree T₀) (hX : Measurable (repairF H T₀ X)) :
    TreeLaw H where
  μ := μ.map (repairF H T₀ X)
  isProb := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  spanning := by
    rw [ae_map_iff hX.aemeasurable MeasurableSpace.measurableSet_top]
    refine Filter.Eventually.of_forall fun ω => ?_
    unfold repairF
    split_ifs with h
    · exact h
    · exact hT₀

lemma repair_lower (H : Multigraph V O) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Finset O) (T₀ : Finset O) (hT₀ : H.IsSpanningTree T₀)
    (hX : Measurable (repairF H T₀ X)) (Q : Finset O → Prop) :
    μ.real {ω | Q (X ω)} - μ.real {ω | ¬H.IsSpanningTree (X ω)} ≤
      (repairLaw H μ X T₀ hT₀ hX).μ.real {T | Q T} := by
  show _ ≤ (μ.map (repairF H T₀ X)).real {T | Q T}
  rw [map_measureReal_apply hX MeasurableSpace.measurableSet_top]
  have hsub : {ω | Q (X ω)} ⊆ repairF H T₀ X ⁻¹' {T | Q T} ∪ {ω | ¬H.IsSpanningTree (X ω)} := by
    intro ω hω
    by_cases h : H.IsSpanningTree (X ω)
    · left
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, repairF, h, ite_true]
      exact hω
    · right; exact h
  have := (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  linarith

end Repair

/-! ## (1) The base level -/

section Base

variable {V E O : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
  [Fintype O]

open Section06 in
/-- **The base level has common guarantee `1/200` (Corollary 6.2 as Definition 8.1).** Under the
hypotheses of `base_distribution_cor_6_2'`, the repaired output of the Section 6 procedure is a
tree law of the original multigraph with common guarantee `1/200`. -/
theorem base_guarantee (G : Multigraph V E) (L : ℕ) {ord : V → ℕ}
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card V) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair)
    (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (hcap : ∀ e, G.cap e = pcap pair c e)
    {w Ls : ℝ} (hw : 0 < w) {T : ℕ} (hT : 0 < T) (hwl : w ≤ G.minCut)
    (hTl : 16 * G.minCut ≤ 2 ^ T * w)
    (hLs : 20 * Real.log (8000 * (T + 1) * (Fintype.card V : ℝ) ^ 4) ≤ Ls)
    (a : ℕ → (E × Fin (nDraw Ls) → Draw E) → ℝ)
    (hlo : ∀ i ω, sampMin G ord hV (2 ^ i * w) Ls ω ≤ a i ω)
    (hhi : ∀ i ω, a i ω ≤ 3 * sampMin G ord hV (2 ^ i * w) Ls ω)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / (1 / 4000)) ≤ L) :
    ∃ Lw : TreeLaw (origGraph G pair c hc), HasCommonGuarantee _ Lw (1 / 200) := by
  set P := full G L hinj hloop hsimple hV (testPMF G ord w Ls T)
    (Ubs (testOut (T := T) a) w T) (Ubs_pos (testOut (T := T) a) hw T) hc hsurj with hPdef
  set μ := P.toMeasure with hμdef
  set H := origGraph G pair c hc with hHdef
  have hn : (1 : ℝ) ≤ Fintype.card V := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
    linarith
  have hLs0 := (Ls_facts hn hLs).1
  have hsum := sum_testBound_le G ord (lam := G.minCut) (w := w) hLs hn
  have hδ1 := scale_bad_le (μS := testPMF G ord w Ls T) (testOut (T := T) a) hT hwl hTl
    (testBound G ord G.minCut w Ls) (testBound_nonneg G ord G.minCut w Ls)
    (fun i hi => testErr_le hV (hinj := hinj) hloop hsimple hMA hlam hw hLs0 a hlo hhi i hi)
  have hbad := full_bad (hinj := hinj) (hloop := hloop) (hsimple := hsimple) (hV := hV)
    (hpos := Ubs_pos (testOut (T := T) a) hw T) (hc := hc) (hsurj := hsurj) hMA hlam hL
    (sum_nonneg fun i _ => testBound_nonneg G ord G.minCut w Ls i)
    (by norm_num : (0 : ℝ) < 1 / 4000) hδ1 hLc
  have hEvc : μ.real (Ev G L (Ubs (testOut (T := T) a) w T))ᶜ ≤ 1 / 2000 := by
    have := hbad; rw [← hμdef] at this; linarith
  have hz := full_not_spanning_zero (G := G) (L := L) (hinj := hinj) (hloop := hloop)
    (hsimple := hsimple) (hV := hV) (μS := testPMF G ord w Ls T) (Uof := Ubs (testOut (T := T) a) w T)
    (hpos := Ubs_pos (testOut (T := T) a) hw T) (hc := hc) (hsurj := hsurj) hlam hL
  -- non-spanning outputs have probability at most `1/2000`
  have hns : μ.real {ω : Outcome (TestΩ E Ls T) E O | ¬H.IsSpanningTree (tree ω)} ≤ 1 / 2000 := by
    have hsub : {ω : Outcome (TestΩ E Ls T) E O | ¬H.IsSpanningTree (tree ω)} ⊆ (Ev G L (Ubs (testOut (T := T) a) w T))ᶜ ∪
        {ω : Outcome (TestΩ E Ls T) E O | ω ∈ Ev G L (Ubs (testOut (T := T) a) w T) ∧ ¬H.IsSpanningTree (tree ω)} := by
      intro ω hω
      by_cases h : ω ∈ Ev G L (Ubs (testOut (T := T) a) w T)
      · exact Or.inr ⟨h, hω⟩
      · exact Or.inl h
    have h0 : μ.real {ω : Outcome (TestΩ E Ls T) E O | ω ∈ Ev G L (Ubs (testOut (T := T) a) w T) ∧ ¬H.IsSpanningTree (tree ω)} = 0 := by
      rw [measureReal_def, hμdef, hz, ENNReal.toReal_zero]
    have := (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    linarith
  -- a spanning tree exists: the analysis event has positive probability
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset O, H.IsSpanningTree T₀ := by
    have hpos : μ (Ev G L (Ubs (testOut (T := T) a) w T)) ≠ 0 := by
      intro h0
      have h1 : μ.real (Ev G L (Ubs (testOut (T := T) a) w T)) = 0 := by
        rw [measureReal_def, h0, ENNReal.toReal_zero]
      have h2 := measureReal_compl (μ := μ) (outcome_measurableSet (Ev G L (Ubs (testOut (T := T) a) w T)))
      rw [probReal_univ] at h2
      linarith
    rw [hμdef, Ne, PMF.toMeasure_apply_eq_zero_iff _ (outcome_measurableSet _)] at hpos
    obtain ⟨ω, hωs, hωe⟩ := Set.not_disjoint_iff.1 hpos
    exact ⟨tree ω, tree_spanning hlam hL hωs hωe⟩
  have hmeas : Measurable (repairF H T₀ (fun ω : Outcome (TestΩ E Ls T) E O => tree ω)) :=
    outcome_measurable _
  have hmin : H.minCut = G.minCut := origGraph_minCut G hc hcap
  refine ⟨repairLaw H μ (fun ω : Outcome (TestΩ E Ls T) E O => tree ω) T₀ hT₀ hmeas, ?_, ?_, ?_⟩
  · intro B hB
    have hcB : ∑ x ∈ B, c x ≤ 49 / 100 * G.minCut := by rw [← hmin]; exact hB
    have hcor := (base_distribution_cor_6_2' G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap
      hw hT hwl hTl hLs a hlo hhi hLc B ∅ ∅ hcB (by simp; positivity) (by simp; positivity)).1
    have hlow := repair_lower H μ (fun ω : Outcome (TestΩ E Ls T) E O => tree ω) T₀ hT₀ hmeas (fun T => Disjoint T B)
    have heq : {ω : Outcome (TestΩ E Ls T) E O | Disjoint (tree ω) B} = {ω : Outcome (TestΩ E Ls T) E O | (tree ω ∩ B).card ≤ 0} := by
      ext ω
      simp [Finset.disjoint_iff_inter_eq_empty]
    rw [heq] at hlow
    have : μ.real {ω : Outcome (TestΩ E Ls T) E O | (tree ω ∩ B).card ≤ 0} ≥ 97 / 10000 := hcor
    linarith
  · intro B hB
    have hcB : ∑ x ∈ B, c x ≤ 37 / 50 * G.minCut := by rw [← hmin]; exact hB
    have hcor := (base_distribution_cor_6_2' G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap
      hw hT hwl hTl hLs a hlo hhi hLc ∅ B ∅ (by simp; positivity) hcB (by simp; positivity)).2.1
    have hlow := repair_lower H μ (fun ω : Outcome (TestΩ E Ls T) E O => tree ω) T₀ hT₀ hmeas (fun T => (T ∩ B).card ≤ 1)
    have : μ.real {ω : Outcome (TestΩ E Ls T) E O | (tree ω ∩ B).card ≤ 1} ≥ 2521 / 10000 := hcor
    linarith
  · intro S hS
    have hcB : ∑ x ∈ H.boundary S, c x ≤ G.minCut := by
      have h1 : ∑ x ∈ H.boundary S, c x = H.cutCap S := rfl
      rw [h1, hS.2, hmin]
    have hcor := (base_distribution_cor_6_2' G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap
      hw hT hwl hTl hLs a hlo hhi hLc ∅ ∅ (H.boundary S) (by simp; positivity)
      (by simp; positivity) hcB).2.2
    have hlow := repair_lower H μ (fun ω : Outcome (TestΩ E Ls T) E O => tree ω) T₀ hT₀ hmeas
      (fun T => (T ∩ H.boundary S).card ≤ 2)
    have : μ.real {ω : Outcome (TestΩ E Ls T) E O | (tree ω ∩ H.boundary S).card ≤ 2} > 326 / 1000 := hcor
    linarith

end Base

/-! ## (2) The induction over depths -/

section Tower

universe u v

variable {E : Type v} [Fintype E] [DecidableEq E]

/-- A class of admissible multigraphs on the edge type `E` (vertex types in universe `u`). -/
abbrev GraphClass (E : Type v) := ∀ (W : Type u) [Fintype W] [DecidableEq W], Multigraph W E → Prop

/-- Every admissible multigraph has a tree law with common guarantee `p`. -/
def Solvable (Adm : GraphClass.{u} E) (p : ℝ) : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : Multigraph W E), Adm W H →
    ∃ Lw : TreeLaw H, HasCommonGuarantee H Lw p

lemma targetProb_le_one (r : ℕ) : targetProb r ≤ 1 := by
  unfold targetProb
  have : (1000 : ℝ)⁻¹ ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- The sample size `K = Cst(s+1+L_{s−r+1}(v_r))` at depth `r`. -/
def Kof (Cst s r : ℕ) (v : ℕ → ℕ) : ℕ := Cst * (s + 1 + iterLog (s - r + 1) (v r))

/-- The shrink parameter `R = L_{s−r}(v_r)⁴` at depth `r`. -/
def Rof (s r : ℕ) (v : ℕ → ℕ) : ℝ := (iterLog (s - r) (v r) : ℝ) ^ 4

variable [Nonempty E]

/-- **The data of one recursive step on `G`** (Theorem 9.9's setting): a law `ν` over initial-tree
schedules, the horizon `M`, the component target `qc`, and the conditions of
`outerLaw_guarantee` at sample size `K` and shrink parameter `R`. -/
structure StepData {V : Type u} [Fintype V] [DecidableEq V] (G : Multigraph V E) (K : ℕ) (R : ℝ) where
  Ω : Type
  ν : PMF Ω
  S : Ω → Schedule E
  M : ℕ
  qc : ℝ
  hlam : 0 < G.minCut
  hR : 1 ≤ R
  hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc
  hlo : ∀ ω a j, (1 - 1 / (1024 * (K : ℝ) + 1)) * G.cap a * (S ω).t j ≤ cumMean (S ω) a (j + 1)
  hhi : ∀ ω a j, cumMean (S ω) a (j + 1) ≤ G.cap a * (S ω).t j
  hmesh : ∀ ω j, (S ω).t (j + 1) - (S ω).t j ≤ 1 / (1024 * (K : ℝ) + 1) * (S ω).t (j + 1)
  ht0 : ∀ ω, 0 ≤ (S ω).t 0
  hmono : ∀ ω j, (S ω).t j ≤ (S ω).t (j + 1)
  ht0small : ∀ ω, G.minCut * (S ω).t 0 ≤ 1 / 1000
  hTlo : ∀ ω, 2002 / 1000 * K / G.minCut ≤ (S ω).t M
  hThi : ∀ ω, (S ω).t M ≤ 2004 / 1000 * K / G.minCut
  hvB : ∀ ω (B : Finset E), G.capOf B ≤ 74 / 100 * G.minCut →
    ∀ h, ∑ b ∈ B, cumB (S ω) b h ≤ 3 * K
  hvC : ∀ ω (C : Finset V), G.IsMinCut C →
    ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB (S ω) a h ≤ 3 * K
  havoidB : ∀ B : Finset E, G.capOf B ≤ 74 / 100 * G.minCut →
    ENNReal.ofReal (998 / 1000) ≤ Ex ν (fun ω => if TreesAvoid (S ω) B then 1 else 0)
  havoidC : ∀ C : Finset V, G.IsMinCut C →
    ENNReal.ofReal (998 / 1000) ≤ Ex ν (fun ω => if TreesNoCross G (S ω) C then 1 else 0)

lemma nonempty_of_minCut_pos {V : Type u} [Fintype V] [DecidableEq V] {G : Multigraph V E}
    (h : 0 < G.minCut) : Nonempty V := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have : ¬(Multigraph.cuts (V := V)).Nonempty := by
    rintro ⟨S, hS⟩
    simp only [Multigraph.cuts, mem_filter, mem_univ, true_and] at hS
    obtain ⟨x, -⟩ := hS.1
    exact hne.elim x
  unfold Multigraph.minCut at h
  rw [dite_eq_right_iff.2 (fun h' => absurd h' this)] at h
  exact lt_irrefl _ h

/-- **One step of the induction (Theorem 9.9 for tree laws).** With one constant `Cst`: if the
class `Adm` is solvable with `p ≥ targetProb r`, every graph with step data at depth `r < s` whose
selected quotients all lie in `Adm` has a tree law with common guarantee `targetProb (r+1)`. -/
theorem step_solvable : ∃ Cst : ℕ, 1000 ≤ Cst ∧ ∀ (s r : ℕ) (v : ℕ → ℕ), r < s →
    ∀ (Adm : GraphClass.{u} E) (p : ℝ), targetProb r ≤ p → p ≤ 1 → Solvable Adm p →
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : Multigraph V E)
      (D : StepData G (Kof Cst s r v) (Rof s r v)),
      (∀ ω h b i, Adm _ (G.quotient (Quotient.mk (jSetoid G (selF G (D.S ω) h b i))))) →
      ∃ Lw : TreeLaw G, HasCommonGuarantee G Lw (targetProb (r + 1)) := by
  obtain ⟨Cst, hC, hb⟩ := step_budget
  refine ⟨Cst, hC, fun s r v hrs Adm p hpr hp1 hsol V _ _ G D hadm => ?_⟩
  have : Nonempty V := nonempty_of_minCut_pos D.hlam
  have hp : 0 ≤ p := (targetProb_pos r).le.trans hpr
  let P : ∀ ω, PredKernel G (D.S ω) p := fun ω =>
    { law := fun h b i => (hsol _ _ (hadm ω h b i)).choose
      guar := fun h b i => (hsol _ _ (hadm ω h b i)).choose_spec }
  have hKn : 1000 ≤ Kof Cst s r v := by unfold Kof; nlinarith
  have hK : 0 < Kof Cst s r v := by omega
  have hg := outerLaw_guarantee (S := D.S) (K := Kof Cst s r v) hp hp1 D.ν P hKn rfl D.hlam
    D.hlo D.hhi D.hmesh D.ht0 D.hmono D.ht0small D.hTlo D.hThi D.hR D.hq
    (by have := hb s r (v r) hrs p hpr; unfold Kof Rof; exact this) D.hvB D.hvC D.havoidB D.havoidC
  refine ⟨_, hg.mono ?_ ?_ ?_⟩ <;>
  · have : targetProb (r + 1) = targetProb r / 1000 := by
      unfold targetProb; rw [pow_succ]; ring
    rw [this]
    linarith

/-- **The admissible classes by depth.** Depth `0` is a given base class; depth `r+1` consists of
the graphs with step data whose selected quotients are all admissible at depth `r`. -/
def AdmAt (Cst s : ℕ) (v : ℕ → ℕ) (Base : GraphClass.{u} E) : ℕ → GraphClass.{u} E
  | 0 => Base
  | r + 1 => fun W (_ : Fintype W) (_ : DecidableEq W) H =>
      ∃ D : StepData H (Kof Cst s r v) (Rof s r v),
        ∀ ω h b i, AdmAt Cst s v Base r _ (H.quotient (Quotient.mk (jSetoid H (selF H (D.S ω) h b i))))

/-- **Theorem 10.1 (probability part, for tree laws).** With one constant `Cst`: if the base class
is solvable with `targetProb 0 = 1/200`, then for every depth `r ≤ s` the graphs admissible at
depth `r` have tree laws with common guarantee `targetProb r = (1/200)·1000^{−r}`. -/
theorem theorem_10_1 : ∃ Cst : ℕ, 1000 ≤ Cst ∧ ∀ (s : ℕ) (v : ℕ → ℕ) (Base : GraphClass.{u} E),
    Solvable Base (targetProb 0) →
    ∀ r, r ≤ s → Solvable (AdmAt Cst s v Base r) (targetProb r) := by
  obtain ⟨Cst, hC, hstep⟩ := step_solvable (E := E)
  refine ⟨Cst, hC, fun s v Base hbase r hr => ?_⟩
  induction r with
  | zero => exact hbase
  | succ r ih =>
    intro W _ _ H hH
    obtain ⟨D, hD⟩ := hH
    exact hstep s r v (by omega) _ (targetProb r) le_rfl (targetProb_le_one r) (ih (by omega))
      W H D hD

/-! ### The base class -/

open Section06 in
/-- **A Section 6 instance presenting `H`**: `H` is the original multigraph of a pair graph `G`
with the hypotheses of `base_guarantee`. -/
structure BaseData (W : Type u) [Fintype W] [DecidableEq W] (H : Multigraph W E) where
  E' : Type v
  [fE : Fintype E']
  [dE : DecidableEq E']
  G : Multigraph W E'
  L : ℕ
  ord : W → ℕ
  hinj : Function.Injective ord
  hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2
  hsimple : Simple G
  hV : 1 < Fintype.card W
  pair : E → E'
  c : E → ℝ
  hc : ∀ a, 0 < c a
  hsurj : Function.Surjective pair
  hMA : MAOrder G ord
  hlam : 0 < G.minCut
  hL : 32000 ≤ L
  hcap : ∀ e, G.cap e = pcap pair c e
  w : ℝ
  Ls : ℝ
  hw : 0 < w
  T : ℕ
  hT : 0 < T
  hwl : w ≤ G.minCut
  hTl : 16 * G.minCut ≤ 2 ^ T * w
  hLs : 20 * Real.log (8000 * (T + 1) * (Fintype.card W : ℝ) ^ 4) ≤ Ls
  a : ℕ → (E' × Fin (nDraw Ls) → Draw E') → ℝ
  hlo : ∀ i ω, sampMin G ord hV (2 ^ i * w) Ls ω ≤ a i ω
  hhi : ∀ i ω, a i ω ≤ 3 * sampMin G ord hV (2 ^ i * w) Ls ω
  hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card W : ℝ) - 1) / (1 / 4000)) ≤ L
  heq : H = origGraph G pair c hc

/-- The base class: multigraphs presented by a Section 6 instance. -/
def BaseClass : GraphClass.{u} E := fun W _ _ H => Nonempty (BaseData W H)

/-- **The base class is solvable with `targetProb 0 = 1/200`** (Corollary 6.2 via
`base_guarantee`). -/
theorem base_solvable : Solvable (BaseClass.{u} (E := E)) (targetProb 0) := by
  intro W _ _ H ⟨D⟩
  let _ := D.fE
  let _ := D.dE
  have : Nonempty W := Fintype.card_pos_iff.1 (by have := D.hV; omega)
  obtain ⟨Lw, hLw⟩ := base_guarantee D.G D.L D.hinj D.hloop D.hsimple D.hV D.hc D.hsurj D.hMA
    D.hlam D.hL D.hcap D.hw D.hT D.hwl D.hTl D.hLs D.a D.hlo D.hhi D.hLc
  have h0 : targetProb 0 = 1 / 200 := by simp [targetProb]
  rw [h0, D.heq]
  exact ⟨Lw, by convert hLw⟩

/-- **Theorem 10.1 from the Section 6 base.** Graphs admissible at depth `r ≤ s` over the base
class have tree laws with common guarantee `targetProb r`. -/
theorem theorem_10_1_base : ∃ Cst : ℕ, 1000 ≤ Cst ∧ ∀ (s : ℕ) (v : ℕ → ℕ) (r : ℕ), r ≤ s →
    Solvable (AdmAt Cst s v (BaseClass.{u} (E := E)) r) (targetProb r) := by
  obtain ⟨Cst, hC, h⟩ := theorem_10_1.{u} (E := E)
  exact ⟨Cst, hC, fun s v r hr => h s v _ base_solvable r hr⟩

end Tower

/-! ## (3) Theorem 10.2: one trial and amplification -/

section Amplify

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Theorem 10.2.** Let a trial draw `T` from a tree law with common guarantee `targetProb s`
and succeed with probability `f T ∈ [0,1]`, where `f T ≥ 1/10` whenever `T` crosses the fixed
minimum cut `S` at most twice (Theorem 5.1). Then a trial succeeds with probability
`q ≥ targetProb s / 10`; `4000·1000^s` independent trials all fail with probability `< 1/6`, and
with an abort probability `≤ 1/6` the overall success exceeds `2/3`. -/
theorem theorem_10_2 {G : Multigraph V E} (s : ℕ) (Lw : TreeLaw G)
    (hg : HasCommonGuarantee G Lw (targetProb s)) {S : Finset V} (hS : G.IsMinCut S)
    (f : Finset E → ℝ) (hf0 : ∀ T, 0 ≤ f T) (hf1 : ∀ T, f T ≤ 1)
    (hf : ∀ T, (T ∩ G.boundary S).card ≤ 2 → 1 / 10 ≤ f T) {abort : ℝ} (habort : abort ≤ 1 / 6) :
    targetProb s / 10 ≤ ∫ T, f T ∂Lw.μ ∧
      (1 - ∫ T, f T ∂Lw.μ) ^ (4000 * 1000 ^ s) < 1 / 6 ∧
      2 / 3 < 1 - (abort + (1 - ∫ T, f T ∂Lw.μ) ^ (4000 * 1000 ^ s)) := by
  have := Lw.isProb
  set A : Set (Finset E) := {T | (T ∩ G.boundary S).card ≤ 2}
  have hA : targetProb s ≤ Lw.μ.real A := hg.2.2 S hS
  have hle : ∀ T, A.indicator (fun _ => (1 / 10 : ℝ)) T ≤ f T := by
    intro T
    by_cases h : T ∈ A
    · rw [Set.indicator_of_mem h]; exact hf T h
    · rw [Set.indicator_of_notMem h]; exact hf0 T
  have hint : Integrable f Lw.μ := Integrable.of_finite
  have hlow : Lw.μ.real A * (1 / 10) ≤ ∫ T, f T ∂Lw.μ := by
    have := integral_mono (Integrable.of_finite) hint hle
    rwa [integral_indicator_const _ MeasurableSpace.measurableSet_top, smul_eq_mul] at this
  have hq : targetProb s / 10 ≤ ∫ T, f T ∂Lw.μ := by nlinarith
  have hq1 : ∫ T, f T ∂Lw.μ ≤ 1 := by
    have := integral_mono hint (integrable_const (1 : ℝ)) hf1
    simpa using this
  exact ⟨hq, theorem_10_amplify s hq hq1 habort⟩

end Amplify

end

end ExactMinCut.Section10

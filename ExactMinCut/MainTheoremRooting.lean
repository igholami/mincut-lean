import Mathlib
import ExactMinCut.MainTheoremOracle

/-!
# Any rooting of the trial tree, and jointly satisfiable error choices

Paper reference: §10.4 (the trials), §5.5 (Algorithm 1 on a rooted spanning tree), §9.1.

**(A) Any rooting.** `Theorem_10_2_Final` runs Algorithm 1 on the rooted tree
`rt G hconn r T = rootOf …`, whose parent function is defined with `Classical.choose`. A machine
that roots the tree (e.g. `Model.Programs.RootF.rootForest`, depth-first search) produces *some*
rooted tree on the same edges, not necessarily that one. So the oracle start-state hypothesis
`hO : PIn G (rt G h r T) …` of `MainTheoremOracle` cannot be met by a program. This file removes
that obstacle. All that Theorem 5.1 needs from the rooted tree is that it crosses a cut at most as
often as `T` does:

* `Rooting G`: a rooted tree for every edge set `T`, with at least one tree edge, crossing every
  vertex set `S` at most `|T ∩ δ(S)|` times when `T` is a spanning tree;
* `stdRooting`: `rt` is a rooting (`card_treeBoundary_le`);
* `succR_gt`, `trial_successR`, `all_failR`, **`trials_success_marginR`**: the trials with Algorithm
  1 on `ρ.tree T` succeed with probability `> 43/50`, for every rooting `ρ`;
* `mtOut_lawR`: a machine trial whose oracle start state encodes `ρ.tree T` has the law of the
  trial output on `ρ`;
* **`machine_oracle_finalR`**: the main theorem of `MainTheoremOracle` with the oracle start state
  encoding **any** rooting: `hO : ∀ T, PIn G (ρ.tree T) …`.

**(B) The horizon term is not removed by the all-cells law.** `AllCells.alg_le_of_slot_allCells`
removes the analysis parameter `t₀` from the *mathematical* bound: the algorithm's law over all
grid cells splits exactly at every `t` into low cells and slot counts. The machine level, however,
samples only the slots above its horizon `t` (lumping everything below into the first batch,
`lumpSL`). The term `∑_a c_a t` of `levelStop_faithful` bounds the probability that a low cell is
nonempty. That event is real for the machine, which does not simulate the (infinitely many) low
cells, so the all-cells law does not remove it. It is removed by choosing `t` small, at the price
of more slots.

**(C) The choices are jointly satisfiable.** The three conditions of
`MachineMain.level_errors_absorbed` are coupled: the expected bits `X_l` and the expected events
`N_l` of level `l` depend on its horizon `t_l`. Resolving them in the order `t_l`, then `cap_l`,
then `w` always succeeds (`choices_satisfiable`):
* `t_l := 1/(150·B·D·(H_l + 1))`, where `H_l ≥ ∑_a c_a` bounds the level's horizon coefficient;
* `cap_l := ⌈150·B·D·N_l(t_l)⌉`;
* `w ≥ w₀ := ⌈log₂(⌈75·B·∑_l X_l(t_l)⌉ + 3)⌉`.
`machine_final_two_thirds_w0` restates the main theorem with these choices and the single
word-size condition `w ≥ w₀` (plus the decomposition of the closeness error and the closeness
itself). **Not proved:** that `X_l(t_l)` and `N_l(t_l)` are polynomial in `n, m, B` (so that
`w₀ = O(log(nmB))`). That needs a bound on the number of grid batches between `t_l` and the
level's time horizon (`jx`), which depends on the grid (`IsGrid` only requires density). It also
needs a bound on the total rate `∑_a c_a x`, i.e. on the normalisation of the capacities.
-/

namespace ExactMinCut.MachineMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section10
  ExactMinCut.Section10.RecursionProgram ExactMinCut.OrderMain ExactMinCut.WorkMain
  ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
open ExactMinCut.Model (coins exec Program Stmt State haltCost haltCost_eq measurable_haltCost)
open ExactMinCut.Section05 (output coinSpace outputVec sharedVec coinVec)
open ExactMinCut.Section05.Alg1Full (alg1Full PIn PLay prepCost)
open ExactMinCut.Section08 (TreeLaw HasCommonGuarantee)
open scoped ENNReal

noncomputable section

/-! ### (A) Rootings -/

section Rooting

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A rooting of the trial's edge set: any rooted tree crossing every cut at most as often as a
spanning tree `T` does. -/
structure Rooting (G : Multigraph V E) where
  tree : Finset E → RootedTree V
  ne : ∀ T, (univ : Finset (tree T).TEdge).Nonempty
  bd : ∀ T, G.IsSpanningTree T → ∀ S : Finset V,
    (treeBoundary (tree T) S).card ≤ (T ∩ G.boundary S).card

/-- `rt` (the rooting of `Theorem_10_2_Final`) is a rooting. -/
def stdRooting (G : Multigraph V E) (hconn : G.Spans univ) (r : V) (hV : 1 < Fintype.card V) :
    Rooting G where
  tree := rt G hconn r
  ne := rt_ne G hconn r hV
  bd := fun T hT S => by
    have hspan : spanOf G T = T := ite_eq_left_iff.2 fun h => absurd hT.1 h
    have := card_treeBoundary_le (spanOf_spans G hconn T) r S
    calc (treeBoundary (rt G hconn r T) S).card ≤ (spanOf G T ∩ G.boundary S).card := this
      _ = (T ∩ G.boundary S).card := by rw [hspan]

variable {G : Multigraph V E} (ρ : Rooting G)

/-- Algorithm 1 on the rooted tree `ρ.tree T`. -/
def outR (T : Finset E) (c : E → ℕ → Bool) : ℝ := output G (ρ.tree T) (ρ.ne T) c

/-- The per-tree success with the rooting `ρ`. -/
def succR (T : Finset E) : ℝ := (coinSpace E {c | outR ρ T c = G.minCut}).toReal

/-- One trial's output with the rooting `ρ`. -/
def trialOutR (p : Finset E × (E → ℕ → Bool)) : ℝ := outR ρ p.1 p.2

lemma measurable_outR (T : Finset E) : Measurable (outR ρ T) := by
  have : outR ρ T = fun c => outputVec G (ρ.tree T) (ρ.ne T)
      (coinVec (treePathSystem G (ρ.tree T)) (Section05.retained G (ρ.tree T) (ρ.ne T)) c) :=
    funext fun c => Section05.output_eq_outputVec _ c
  rw [this]
  exact (Section05.measurable_outputVec _).comp
    (Measurable.of_eval fun a => (Section05.measurable_coinPair _ _).comp (measurable_pi_apply a))

lemma measurable_trialOutR : Measurable (trialOutR ρ) :=
  measurable_from_prod_countable_right fun T => measurable_outR ρ T

lemma succR_nonneg (T : Finset E) : 0 ≤ succR ρ T := ENNReal.toReal_nonneg

lemma succR_le_one (T : Finset E) : succR ρ T ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top
    (prob_le_one (μ := coinSpace E) (s := {c | outR ρ T c = G.minCut}))
  rwa [ENNReal.toReal_one] at this

lemma minCut_le_outR (T : Finset E) (c : E → ℕ → Bool) : G.minCut ≤ outR ρ T c :=
  Section05.minCut_le_output _ c

/-- **Theorem 5.1 for the trial, any rooting.** -/
theorem succR_gt {T : Finset E} (hT : G.IsSpanningTree T) (hpos : 0 < G.minCut) {S : Finset V}
    (hS : G.IsMinCut S) (hB : (T ∩ G.boundary S).card ≤ 2) : 1 / 10 < succR ρ T := by
  have hB' : (treeBoundary (ρ.tree T) S).card ≤ 2 := (ρ.bd T hT S).trans hB
  have h := Section05.theorem_5_1 (G := G) (T := ρ.tree T) (ρ.ne T) hpos hS hB'
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (measure_ne_top _ _)).1 h

/-- One trial succeeds with probability `∫ succR dLw`. -/
theorem trial_successR (Lw : TreeLaw G) :
    (trialμ G Lw).real {p | trialOutR ρ p = G.minCut} = ∫ T, succR ρ T ∂Lw.μ := by
  have := Lw.isProb
  have hm : MeasurableSet {p | trialOutR ρ p = G.minCut} :=
    measurable_trialOutR ρ (measurableSet_singleton _)
  rw [measureReal_def, trialμ, Measure.prod_apply hm]
  have h : ∀ T, coinSpace E (Prod.mk T ⁻¹' {p | trialOutR ρ p = G.minCut}) =
      ENNReal.ofReal (succR ρ T) := by
    intro T
    rw [succR, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ (succR_nonneg ρ)), ENNReal.toReal_ofReal (integral_nonneg (succR_nonneg ρ))]

/-- All `B` trials fail with probability `(1 − q)^B`. -/
theorem all_failR (Lw : TreeLaw G) (B : ℕ) :
    (trials G Lw B).real {θ | ∀ i, trialOutR ρ (θ i) ≠ G.minCut} =
      (1 - ∫ T, succR ρ T ∂Lw.μ) ^ B := by
  have := Lw.isProb
  set A := {p | trialOutR ρ p = G.minCut}
  have hm : MeasurableSet A := measurable_trialOutR ρ (measurableSet_singleton _)
  have hset : {θ : Fin B → Finset E × (E → ℕ → Bool) | ∀ i, trialOutR ρ (θ i) ≠ G.minCut} =
      Set.pi Set.univ fun _ => Aᶜ := by
    ext θ; simp [A]
  rw [hset, measureReal_def, trials, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def, probReal_compl_eq_one_sub hm,
    trial_successR]

/-- **The trials with any rooting succeed with probability `> 43/50`.** -/
theorem trials_success_marginR (s : ℕ) (Lw : TreeLaw G)
    (hg : HasCommonGuarantee G Lw (targetProb s)) (hpos : 0 < G.minCut) :
    43 / 50 < (trials G Lw (trialsCount s)).real
      {θ | ∃ i, trialOutR ρ (θ i) = G.minCut} := by
  have := Lw.isProb
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hpos)
  set q := ∫ T, succR ρ T ∂Lw.μ
  set A : Set (Finset E) := {T | (T ∩ G.boundary S).card ≤ 2}
  have hA : targetProb s ≤ Lw.μ.real A := hg.2.2 S ⟨hS, hSeq⟩
  have hle : A.indicator (fun _ => (1 / 10 : ℝ)) ≤ᵐ[Lw.μ] succR ρ := by
    filter_upwards [Lw.spanning] with T hT
    by_cases h : T ∈ A
    · rw [Set.indicator_of_mem h]; exact (succR_gt ρ hT hpos ⟨hS, hSeq⟩ h).le
    · rw [Set.indicator_of_notMem h]; exact succR_nonneg ρ T
  have hlow : Lw.μ.real A * (1 / 10) ≤ q := by
    have := integral_mono_ae Integrable.of_finite Integrable.of_finite hle
    rwa [integral_indicator_const _ MeasurableSpace.measurableSet_top, smul_eq_mul] at this
  have hq : targetProb s / 10 ≤ q := by nlinarith
  have hq1 : q ≤ 1 := by
    have := integral_mono (μ := Lw.μ) Integrable.of_finite (integrable_const (1 : ℝ))
      (succR_le_one ρ)
    simpa using this
  have hm : (1 - q) ^ (trialsCount s) < 7 / 50 := miss_lt_seven_fiftieths s hq hq1
  have hmeas : MeasurableSet
      {θ : Fin (trialsCount s) → Finset E × (E → ℕ → Bool) | ∀ i, trialOutR ρ (θ i) ≠ G.minCut} := by
    have : {θ : Fin (trialsCount s) → Finset E × (E → ℕ → Bool) |
        ∀ i, trialOutR ρ (θ i) ≠ G.minCut} =
        ⋂ i, (fun θ : Fin (trialsCount s) → Finset E × (E → ℕ → Bool) => θ i) ⁻¹'
          {p | trialOutR ρ p = G.minCut}ᶜ := by
      ext θ; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply i) (measurable_trialOutR ρ (measurableSet_singleton _)).compl
  have hset : {θ : Fin (trialsCount s) → Finset E × (E → ℕ → Bool) |
      ∃ i, trialOutR ρ (θ i) = G.minCut} =
      {θ | ∀ i, trialOutR ρ (θ i) ≠ G.minCut}ᶜ := by
    ext θ; simp
  rw [hset, probReal_compl_eq_one_sub hmeas, all_failR]
  linarith

end Rooting

/-! ### The machine oracle on any rooting -/

section Machine

variable {n m : ℕ} {L : Section05.Selection.Addr} {F0 CB RB a₀ w₀ w : ℕ} {p : Program}

/-- **Exact law of one machine trial, any rooting.** -/
theorem mtOut_lawR {G : Multigraph (Fin n) (Fin m)} (ρ : Rooting G)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {oSt : Finset (Fin m) → State}
    (hO : ∀ T, PIn G (ρ.tree T) L RB a₀ (oSt T)) :
    Measurable (mtOut (n := n) w p L F0 CB RB tr oSt) ∧
      mtrial2.map (mtOut (n := n) w p L F0 CB RB tr oSt) =
        ((coins.map tr).prod (coinSpace (Fin m))).map (trialOutR ρ) := by
  have hF : Measurable fun q : Finset (Fin m) × (ℕ → Bool) =>
      moOut w p (alg1Full n m L F0 CB RB) (oSt q.1) q.2 :=
    measurable_from_prod_countable_right fun T => measurable_moOut (ρ.ne T) lay pl (hO T)
  have hY : Measurable (mtOut (n := n) w p L F0 CB RB tr oSt) :=
    hF.comp ((htr.comp measurable_fst).prodMk measurable_snd)
  refine ⟨hY, ?_⟩
  have hto := measurable_trialOutR ρ
  ext s hs
  rw [Measure.map_apply hY hs, Measure.map_apply hto hs, mtrial2,
    Measure.prod_apply (hY hs), Measure.prod_apply (hto hs),
    lintegral_map (measurable_from_top) htr]
  refine lintegral_congr fun ω₁ => ?_
  have hlaw := oracle_law (p := p) (ρ.ne (tr ω₁)) lay pl (hO (tr ω₁))
  have h1 : Prod.mk ω₁ ⁻¹' (mtOut (n := n) w p L F0 CB RB tr oSt ⁻¹' s) =
      moOut w p (alg1Full n m L F0 CB RB) (oSt (tr ω₁)) ⁻¹' s := rfl
  have h2 : Prod.mk (tr ω₁) ⁻¹' (trialOutR ρ ⁻¹' s) =
      output G (ρ.tree (tr ω₁)) (ρ.ne (tr ω₁)) ⁻¹' s := rfl
  rw [h1, h2, ← Measure.map_apply (measurable_moOut (ρ.ne (tr ω₁)) lay pl (hO (tr ω₁))) hs, hlaw,
    Measure.map_apply (f := output G (ρ.tree (tr ω₁)) (ρ.ne (tr ω₁)))
      (measurable_outR ρ (tr ω₁)) hs]

variable (σ : Fin m ≃ Fin m) {lst : Finset (Fin m) → List (Fin m)}
  (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **Main theorem with the machine recursion and the machine oracle on any rooting.** As
`machine_oracle_final`, but the oracle's start state need only encode *some* rooting `ρ` of the
trial tree (a rooted tree crossing every cut at most as often as the spanning tree does), e.g. the
one a depth-first search computes. -/
theorem machine_oracle_finalR (s : ℕ) (v : ℕ → ℕ) (G : Multigraph (Fin n) (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n)) (r : Fin n) (ρ : Rooting G)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {oSt : Finset (Fin m) → State}
    (hO : ∀ T, PIn G (ρ.tree T) L RB a₀ (oSt T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    {wk : MΩ₂ → ℝ≥0∞} (hwk : Measurable wk) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0) (hWt : W₁ ≠ ⊤)
    (hW : ∫⁻ x, wk x ∂mtrial2 ≤ W₁) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * W₁) ω) ∧
      (∀ ω, G.minCut ≤ machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * W₁) ω) ∧
      2 / 3 + 2 / 75 - trialsCount s * ε.toReal <
        (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
          {ω | machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * W₁) ω = G.minCut} := by
  set B := trialsCount s
  have hB := trialsCount_pos s
  set W : ℝ≥0∞ := (B : ℝ≥0∞) * W₁
  have hcut : ∀ ω, ∃ S, Multigraph.IsCut S ∧
      G.cutCap S = machOFinal G r s w p L F0 CB RB tr oSt wk W ω := by
    intro ω
    unfold machOFinal
    split_ifs with h
    · unfold machOCapped
      split_ifs
      · exact ⟨{r}, isCut_singleton hV, rfl⟩
      · obtain ⟨i, -, hi⟩ := exists_mem_eq_inf'
          (⟨⟨0, hB⟩, mem_univ _⟩ : (univ : Finset (Fin B)).Nonempty)
          fun i => mtOut (n := n) w p L F0 CB RB tr oSt (ω i)
        rw [hi]
        exact moOut_isCut (ρ.ne _) lay pl (hO _) _
    · exact zero_cut_of_minCut_eq_zero G hV (minCut_eq_zero_of_not_spans G h)
  refine ⟨hcut, fun ω => ?_, ?_⟩
  · obtain ⟨S, hS, hSeq⟩ := hcut ω
    rw [← hSeq]; exact G.minCut_le hS
  by_cases hsp : G.Spans univ
  swap
  · have : {ω : Fin B → MΩ₂ | machOFinal G r s w p L F0 CB RB tr oSt wk W ω = G.minCut} =
        Set.univ := by
      ext ω
      simp [machOFinal, hsp, minCut_eq_zero_of_not_spans G hsp]
    rw [this, probReal_univ]
    have : (0 : ℝ) ≤ B * ε.toReal := by positivity
    linarith
  have hlam := minCut_pos_of_spans G hpos hV hsp
  set Lw := mainLawOrd σ hlst s v G hpos hlam
  have := Lw.isProb
  set Y := mtOut (n := n) w p L F0 CB RB tr oSt
  obtain ⟨hY, hlaw1⟩ := mtOut_lawR (p := p) ρ lay pl htr hO
  set P := Measure.pi fun _ : Fin B => mtrial2
  set SS := {y : Fin B → ℝ | ∃ i, y i = G.minCut}
  have hSS : MeasurableSet SS := by
    have : SS = ⋃ i, (fun y : Fin B → ℝ => y i) ⁻¹' {G.minCut} := by ext y; simp [SS]
    rw [this]
    exact MeasurableSet.iUnion fun i => measurable_pi_apply i (measurableSet_singleton _)
  have hYY : Measurable fun (ω : Fin B → MΩ₂) (i : Fin B) => Y (ω i) :=
    Measurable.of_eval fun i => hY.comp (measurable_pi_apply i)
  have hto := measurable_trialOutR ρ
  have hTT : Measurable fun (θ : Fin B → Finset (Fin m) × (Fin m → ℕ → Bool)) (i : Fin B) =>
      trialOutR ρ (θ i) :=
    Measurable.of_eval fun i => hto.comp (measurable_pi_apply i)
  have hlawY : P.map (fun ω i => Y (ω i)) =
      Measure.pi fun _ : Fin B => ((coins.map tr).prod (coinSpace (Fin m))).map (trialOutR ρ) := by
    rw [Measure.pi_map_pi (fun _ => hY.aemeasurable), hlaw1]
  have hlawM : (trials G Lw B).map (fun θ i => trialOutR ρ (θ i)) =
      Measure.pi fun _ : Fin B => (trialμ G Lw).map (trialOutR ρ) := by
    rw [trials, Measure.pi_map_pi (fun _ => hto.aemeasurable)]
  have hc1 : Close (((coins.map tr).prod (coinSpace (Fin m))).map (trialOutR ρ))
      ((trialμ G Lw).map (trialOutR ρ)) ε := by
    rw [trialμ]
    simpa using (close_prod (hclose hsp) (close_refl (coinSpace (Fin m)))).map hto
  have hcl := (close_pi hc1 B).set hSS
  rw [← hlawY, ← hlawM, Measure.map_apply hYY hSS, Measure.map_apply hTT hSS] at hcl
  have h43 := trials_success_marginR ρ s Lw (mainLawOrd_guarantee σ hlst s v G hpos hlam) hlam
  have hAeq : {θ : Fin B → Finset (Fin m) × (Fin m → ℕ → Bool) |
      ∃ i, trialOutR ρ (θ i) = G.minCut} = (fun θ i => trialOutR ρ (θ i)) ⁻¹' SS := rfl
  rw [hAeq] at h43
  have hBε : (B : ℝ≥0∞) * ε ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε
  have hT : (trials G Lw B).real ((fun θ i => trialOutR ρ (θ i)) ⁻¹' SS) ≤
      P.real ((fun ω i => Y (ω i)) ⁻¹' SS) + B * ε.toReal := by
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hBε⟩) hcl.2
    rw [ENNReal.toReal_add (measure_ne_top _ _) hBε, ENNReal.toReal_mul,
      ENNReal.toReal_natCast] at h2
    simpa [measureReal_def] using h2
  have hwm : Measurable (trialsWork (B := B) wk) := measurable_trialsWork hwk
  have hint : ∫⁻ ω, trialsWork wk ω ∂P ≤ W := by
    rw [lintegral_trialsWork _ hwk]; exact mul_le_mul' le_rfl hW
  have hW0' : W ≠ 0 := mul_ne_zero (by exact_mod_cast hB.ne') hW0
  have hWt' : W ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hWt
  have hC := cap_prob_le P (trialsWork wk) hwm.aemeasurable hW0' hWt' hint
  set C := {ω : Fin B → MΩ₂ | 6 * W ≤ trialsWork wk ω}
  set Succ := {ω | machOFinal G r s w p L F0 CB RB tr oSt wk W ω = G.minCut}
  have hsub : (fun ω i => Y (ω i)) ⁻¹' SS ⊆ Succ ∪ C := by
    intro ω hω
    by_cases hc : 6 * W ≤ trialsWork wk ω
    · exact Or.inr hc
    · left
      obtain ⟨i, hi⟩ := hω
      show machOFinal G r s w p L F0 CB RB tr oSt wk W ω = G.minCut
      simp only [machOFinal, hsp, ite_true, machOCapped, hc, ite_false]
      refine le_antisymm ?_ ?_
      · exact (inf'_le _ (mem_univ i)).trans (le_of_eq hi)
      · refine le_inf' _ _ fun j _ => ?_
        obtain ⟨S, hS, hSeq⟩ := moOut_isCut (p := p) (ρ.ne (tr (ω j).1)) lay pl (hO _) (ω j).2
        show G.minCut ≤ moOut w p (alg1Full n m L F0 CB RB) (oSt (tr (ω j).1)) (ω j).2
        rw [← hSeq]
        exact G.minCut_le hS
  have hU : P.real ((fun ω i => Y (ω i)) ⁻¹' SS) ≤ P.real Succ + P.real C :=
    (measureReal_mono hsub).trans (measureReal_union_le Succ C)
  linarith

end Machine

/-! ### (C) Jointly satisfiable choices of horizon, event region and word size -/

/-- The horizon of level `l`: `t = 1/(150·B·D·(H + 1))`. -/
def horizonChoice (B D : ℕ) (H : ℝ) : ℝ := 1 / (150 * B * D * (H + 1))

/-- The event region of level `l`: `cap = ⌈150·B·D·N⌉`. -/
def capChoice (B D : ℕ) (N : ℝ) : ℕ := ⌈150 * (B : ℝ) * D * N⌉₊

/-- The word-size threshold: `w₀ = ⌈log₂(⌈75·B·∑ X⌉ + 3)⌉`. -/
def wordThreshold (B : ℕ) (Xsum : ℝ) : ℕ := Nat.clog 2 (⌈75 * (B : ℝ) * Xsum⌉₊ + 3)

/-- **The choices are jointly satisfiable.** Let level `l` have horizon coefficient `H_l ≥ 0`
(`hor_l ≤ H_l·t_l`) and expected events `N_l(t) ≥ 0`. Choose `t_l = horizonChoice`, then
`cap_l = capChoice B D (N_l(t_l))`, then any `w ≥ wordThreshold B (∑_l X_l(t_l))`. Then all three
conditions of `level_errors_absorbed` hold. -/
theorem choices_satisfiable {B D w : ℕ} (hB : 0 < B) (hD : 0 < D) {H : ℕ → ℝ} (hH : ∀ l, 0 ≤ H l)
    {Xf Nf : ℕ → ℝ → ℝ} (hX0 : ∀ l t, 0 ≤ Xf l t)
    (hw : wordThreshold B (∑ l ∈ Finset.range D, Xf l (horizonChoice B D (H l))) ≤ w) :
    2 < 2 ^ w ∧
      75 * B * ∑ l ∈ Finset.range D, Xf l (horizonChoice B D (H l)) ≤ 2 ^ w - 2 ∧
      (∀ l, 150 * B * D * Nf l (horizonChoice B D (H l)) ≤
        (capChoice B D (Nf l (horizonChoice B D (H l))) : ℝ) + 1) ∧
      (∀ l, 150 * B * D * (H l * horizonChoice B D (H l)) ≤ 1) := by
  set Xs := ∑ l ∈ Finset.range D, Xf l (horizonChoice B D (H l))
  have hXs : 0 ≤ Xs := Finset.sum_nonneg fun l _ => hX0 l _
  have hpow : ⌈75 * (B : ℝ) * Xs⌉₊ + 3 ≤ 2 ^ w :=
    (Nat.clog_le_iff_le_pow (by norm_num)).1 hw
  have hpowR : ((⌈75 * (B : ℝ) * Xs⌉₊ + 3 : ℕ) : ℝ) ≤ 2 ^ w := by exact_mod_cast hpow
  have hceil : 75 * (B : ℝ) * Xs ≤ ⌈75 * (B : ℝ) * Xs⌉₊ := Nat.le_ceil _
  refine ⟨by omega, ?_, fun l => ?_, fun l => ?_⟩
  · push_cast at hpowR; linarith
  · unfold capChoice
    have := Nat.le_ceil (150 * (B : ℝ) * D * Nf l (horizonChoice B D (H l)))
    linarith
  · unfold horizonChoice
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have hH1 : 0 < H l + 1 := by linarith [hH l]
    have hden : (0 : ℝ) < 150 * B * D * (H l + 1) := by positivity
    rw [mul_one_div, ← mul_div_assoc, div_le_one hden]
    have : 150 * (B : ℝ) * D * H l ≤ 150 * B * D * (H l + 1) := by nlinarith
    linarith

/-- **Main theorem with the paper's constant and a single word-size condition.** Suppose the
closeness error of the machine tree law decomposes over `D` levels, with horizons, event regions
and word size chosen as in `choices_satisfiable`:
`ε ≤ ∑_l (bad_l + nf_l + hor_l)`, `bad_l ≤ X_l/(2^w − 2)`, `(cap_l + 1)·nf_l ≤ N_l`,
`hor_l ≤ H_l·t_l`. Then `w ≥ wordThreshold B (∑_l X_l)` gives success probability `> 2/3`. The
oracle start state encodes any rooting. -/
theorem machine_final_two_thirds_w0 {n m : ℕ} {L : Section05.Selection.Addr}
    {F0 CB RB a₀ w₀ w : ℕ} {p : Program} (σ : Fin m ≃ Fin m) {lst : Finset (Fin m) → List (Fin m)}
    (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (s : ℕ) (v : ℕ → ℕ) (G : Multigraph (Fin n) (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n)) (r : Fin n) (ρ : Rooting G)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {oSt : Finset (Fin m) → State}
    (hO : ∀ T, PIn G (ρ.tree T) L RB a₀ (oSt T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    {D : ℕ} (hD : 0 < D) {H : ℕ → ℝ} (hH : ∀ l, 0 ≤ H l) {Xf Nf : ℕ → ℝ → ℝ}
    (hX0 : ∀ l t, 0 ≤ Xf l t) {bad nf hor : ℕ → ℝ}
    (hdec : ε.toReal ≤ ∑ l ∈ Finset.range D, (bad l + nf l + hor l))
    (hbad : ∀ l < D, bad l ≤ Xf l (horizonChoice (trialsCount s) D (H l)) / (2 ^ w - 2))
    (hnf : ∀ l < D, ((capChoice (trialsCount s) D (Nf l (horizonChoice (trialsCount s) D (H l))) :
      ℝ) + 1) * nf l ≤ Nf l (horizonChoice (trialsCount s) D (H l)))
    (hhor : ∀ l < D, hor l ≤ H l * horizonChoice (trialsCount s) D (H l))
    (hw : wordThreshold (trialsCount s)
      (∑ l ∈ Finset.range D, Xf l (horizonChoice (trialsCount s) D (H l))) ≤ w)
    {wk : MΩ₂ → ℝ≥0∞} (hwk : Measurable wk) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0) (hWt : W₁ ≠ ⊤)
    (hW : ∫⁻ x, wk x ∂mtrial2 ≤ W₁) :
    2 / 3 < (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
      {ω | machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * W₁) ω = G.minCut} := by
  set B := trialsCount s
  obtain ⟨hw2, hX, hcap, hhc⟩ := choices_satisfiable (Nf := Nf) (trialsCount_pos s) hD hH hX0 hw
  have hBD : (0 : ℝ) ≤ 150 * B * D := by positivity
  have hBε := level_errors_absorbed (B := B) (D := D) (bad := bad) (nf := nf) (hor := hor)
    (X := fun l => Xf l (horizonChoice B D (H l)))
    (N := fun l => Nf l (horizonChoice B D (H l)))
    (cap := fun l => (capChoice B D (Nf l (horizonChoice B D (H l))) : ℝ)) hw2 hdec hbad hX
    (fun l _ => by positivity) hnf (fun l _ => hcap l)
    (fun l hl => (mul_le_mul_of_nonneg_left (hhor l hl) hBD).trans (hhc l))
  have := (machine_oracle_finalR (p := p) σ hlst s v G hpos hV r ρ lay pl htr hO hε hclose hwk hW0
    hWt hW).2.2
  linarith

end

end ExactMinCut.MachineMain

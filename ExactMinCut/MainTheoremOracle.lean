import Mathlib
import ExactMinCut.MainTheoremMachine2
import ExactMinCut.Section10.LevelCost

/-!
# The oracle is the machine program itself: exact law of Algorithm 1 on one bit stream

Paper reference: §5.5 (Algorithm 1 on one shared bit stream), Theorem 1.2.

In `MainTheoremMachine2` the trial's oracle is the mathematical `trialOut` on per-edge coins
`E → ℕ → Bool`. The machine's Algorithm 1 (`Alg1Full.alg1Full`) only contributes its cost. This
file replaces the oracle by the machine program.

* `moOut`: the value in real register `78` of the halting run (the program's result).
* `moOut_eq_outputVec`: from a valid start state, on **every** bit stream, the machine's result is
  `outputVec (sharedVec ω)` (`alg1Full_correct`). The program halts on every stream, with no
  overflow event.
* **`oracle_law`** (exact): the law of the machine's result under fair bits equals the law of
  Algorithm 1's output `Section05.output` on independent per-edge coins
  (`shared_eq_coinSpace`, `output_eq_outputVec`). Exact equality, no error term.
* `mtOut_law`: one machine trial (recursion bits `ω₁`, oracle bits `ω₂`, both fair) outputs
  `moOut (oSt (tr ω₁)) ω₂`. Its law is exactly the law of `trialOut` under
  `(coins.map tr) ⊗ coinSpace`.
* **`machine_oracle_final`**: the complete procedure on every multigraph `G` on `Fin n` with edges
  `Fin m`. The recursion is the machine tree map `tr`, and the oracle of every trial is the
  machine's Algorithm 1 on its own bit stream. The work is any measurable per-trial work, e.g. the
  truncated recursion cost plus the oracle's halting cost, which is `≤ prepCost + alg1Cost + 1`
  on every stream (`haltCost_alg1Full_le`). The output is always a cut capacity `≥ λ`, and equals
  `λ` with probability `> 2/3 + 2/75 − B·ε`.
* `machine_oracle_final_cost`: the instance whose work is the realized machine cost (truncated
  recursion cost plus the oracle's realized halting cost).

**The paper's constant, explicit conditions.**
* `level_errors_absorbed`: suppose the closeness error decomposes over `D` levels as
  `ε ≤ ∑_l (bad_l + nf_l + hor_l)` (the form `depth_close` produces from `levelStop_close` and
  `levelStop_faithful`). Then `B·ε ≤ 2/75` under three explicit choices:
  * word size: `bad_l ≤ X_l/(2^w − 2)` and `75·B·∑ X_l ≤ 2^w − 2`;
  * event region: `(cap_l + 1)·nf_l ≤ N_l` and `cap_l + 1 ≥ 150·B·D·N_l`;
  * horizon: `150·B·D·hor_l ≤ 1`.
* `level_notFits_real`: the overflow hypothesis holds for every level, with `N_l` the level's
  expected number of events (Markov).
* `machine_final_two_thirds_explicit`: success probability `> 2/3` under these conditions.

**Inputs that remain hypotheses.**
* The decomposition of the tree law's closeness error into per-level terms. This needs the
  composed depth program (`depth_close` applied to the machine levels with their tables), which is
  not done here. The horizon term `hor_l = ∑_a c_a t_l` must be made small by `t_l`. `X_l` and
  `N_l` grow as `t_l` shrinks (more slots), so the three conditions must be met together, by
  choosing `t_l`, then `cap_l`, then `w`.
* The oracle's start state `oSt T` (parent array of the rooted tree, edge ends, capacities, stream
  position): `hO : ∀ T, PIn …`. No program here writes it from the recursion's output flags.
* The layouts `lay`, `pl` (address ranges and word-size bounds `200(m+n) < 2^w`, `RB + m < 2^w`).
* The recursion's closeness `hclose` (as in `MainTheoremMachine2`).
-/

namespace ExactMinCut.MachineMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section10
  ExactMinCut.Section10.RecursionProgram ExactMinCut.OrderMain ExactMinCut.WorkMain
  ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
open ExactMinCut.Model (coins exec Program Stmt State haltCost haltCost_eq measurable_haltCost
  exec_unique)
open ExactMinCut.Section05 (output coinSpace outputVec sharedVec coinVec)
open ExactMinCut.Section05.Alg1Full (alg1Full PIn PLay prepCost)
open ExactMinCut.Section08 (TreeLaw)
open scoped ENNReal

noncomputable section

/-! ### The machine's result -/

/-- The machine's result: real register `78` of the halting run (`0` if it does not halt). -/
def moOut (w : ℕ) (p : Program) (s : Stmt) (S0 : State) (ω : ℕ → Bool) : ℝ :=
  if h : ∃ N, (exec w p ω N s S0).isSome then
    ((exec w p ω (Nat.find h) s S0).get (Nat.find_spec h)).2.1.rregs 78
  else 0

lemma moOut_eq {w : ℕ} {p : Program} {s : Stmt} {S0 st' : State} {ω : ℕ → Bool} {N : ℕ}
    {o : Model.Outcome} {c : ℕ} (he : exec w p ω N s S0 = some (o, st', c)) :
    moOut w p s S0 ω = st'.rregs 78 := by
  have hex : ∃ N, (exec w p ω N s S0).isSome := ⟨N, by rw [he]; rfl⟩
  unfold moOut
  rw [dite_eq_left hex]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  have := exec_unique hr he
  simp only [hr, Option.get_some, this]

section Oracle

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
  {L : Section05.Selection.Addr} {F0 CB RB a₀ w₀ w : ℕ} {p : Program}

/-- Algorithm 1's output as a cut capacity, for every coin vector. -/
lemma outputVec_isCut (hT : (univ : Finset T.TEdge).Nonempty) (v : Fin m → Bool × ℝ≥0∞) :
    ∃ S, Multigraph.IsCut S ∧ G.cutCap S = outputVec G T hT v := by
  unfold outputVec Section05.outputSW
  split_ifs
  · exact Section05.retained_isCut hT
  · set s := Section05.candVals G T (Section05.retained G T hT)
      (univ.filter fun a => (v a).1 = true)
    have hm : s.min' (insert_nonempty _ _) ∈ s := min'_mem _ _
    generalize s.min' (insert_nonempty _ _) = x at hm ⊢
    rcases mem_insert.1 hm with h | h
    · rw [h]; exact Section05.retained_isCut hT
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      have hne := Section05.family_ne G hq
      exact ⟨T.sub2 q.1 q.2, (Section05.candidate_cut G T hne).1,
        (Section05.candidate_cut G T hne).2⟩

/-- **The machine's result is Algorithm 1's output on the shared stream**, on every bit stream. -/
theorem moOut_eq_outputVec (hT : (univ : Finset T.TEdge).Nonempty)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w) {S0 : State}
    (hS0 : PIn G T L RB a₀ S0) :
    ∃ R : ℕ → ℝ, (∀ a : Fin m, Section05.xOf R a =
        (treePathSystem G T).coinNum (Section05.retained G T hT) a ∧
        Section05.DOf R a = 2 * Section05.retained G T hT) ∧
      moOut w p (alg1Full n m L F0 CB RB) S0 =
        fun ω => outputVec G T hT (sharedVec (R := R) (a₀ := a₀) (Equiv.refl (Fin m)) ω) := by
  obtain ⟨R, hR, hrun⟩ := Section05.Alg1Full.alg1Full_correct (p := p) (a₀ := a₀) hT lay pl hS0
  refine ⟨R, hR, funext fun ω => ?_⟩
  obtain ⟨N, st', c, he, -, h78⟩ := hrun ω
  rw [moOut_eq he, h78]

lemma measurable_moOut (hT : (univ : Finset T.TEdge).Nonempty)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w) {S0 : State}
    (hS0 : PIn G T L RB a₀ S0) : Measurable (moOut w p (alg1Full n m L F0 CB RB) S0) := by
  obtain ⟨R, -, h⟩ := moOut_eq_outputVec (p := p) hT lay pl hS0
  rw [h]
  exact (Section05.measurable_outputVec hT).comp (Section05.measurable_sharedVec _)

lemma moOut_isCut (hT : (univ : Finset T.TEdge).Nonempty)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w) {S0 : State}
    (hS0 : PIn G T L RB a₀ S0) (ω : ℕ → Bool) :
    ∃ S, Multigraph.IsCut S ∧ G.cutCap S = moOut w p (alg1Full n m L F0 CB RB) S0 ω := by
  obtain ⟨R, -, h⟩ := moOut_eq_outputVec (p := p) hT lay pl hS0
  rw [h]
  exact outputVec_isCut hT _

/-- **The machine oracle has exactly Algorithm 1's output law.** Under fair bits, the machine's
result has the same law as `Section05.output` on independent per-edge coins. -/
theorem oracle_law (hT : (univ : Finset T.TEdge).Nonempty)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w) {S0 : State}
    (hS0 : PIn G T L RB a₀ S0) :
    coins.map (moOut w p (alg1Full n m L F0 CB RB) S0) =
      (coinSpace (Fin m)).map (output G T hT) := by
  obtain ⟨R, hR, h⟩ := moOut_eq_outputVec (p := p) hT lay pl hS0
  have hsv := Section05.measurable_sharedVec (R := R) (a₀ := a₀) (Equiv.refl (Fin m))
  have hov := Section05.measurable_outputVec (G := G) hT
  have hcv : Measurable (coinVec (treePathSystem G T) (Section05.retained G T hT)) :=
    Measurable.of_eval fun a => (Section05.measurable_coinPair _ _).comp (measurable_pi_apply a)
  have hshared := Section05.shared_eq_coinSpace (R := R) (a₀ := a₀)
    (treePathSystem G T) (Equiv.refl (Fin m)) (Section05.retained G T hT) hR
  have hout : output G T hT = outputVec G T hT ∘
      coinVec (treePathSystem G T) (Section05.retained G T hT) :=
    funext fun c => Section05.output_eq_outputVec hT c
  rw [h, hout, ← Measure.map_map hov hcv, ← hshared, Measure.map_map hov hsv]
  rfl

end Oracle

/-! ### One machine trial with the machine oracle -/

/-- One machine trial: the recursion's bits and the oracle's bits. -/
abbrev MΩ₂ := (ℕ → Bool) × (ℕ → Bool)

/-- The law of one machine trial. -/
def mtrial2 : Measure MΩ₂ := coins.prod coins

instance : IsProbabilityMeasure mtrial2 := by unfold mtrial2; infer_instance

section Trial

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (hconn : G.Spans univ) (r : Fin n)
  {L : Section05.Selection.Addr} {F0 CB RB a₀ w₀ w : ℕ} {p : Program}

/-- The output of one machine trial: the machine oracle run from `oSt (tr ω₁)` on `ω₂`. -/
def mtOut (w : ℕ) (p : Program) (L : Section05.Selection.Addr) (F0 CB RB : ℕ)
    (tr : (ℕ → Bool) → Finset (Fin m)) (oSt : Finset (Fin m) → State) (x : MΩ₂) : ℝ :=
  moOut w p (alg1Full n m L F0 CB RB) (oSt (tr x.1)) x.2

variable {G hconn r}

lemma measurable_mtOut (hV : 1 < Fintype.card (Fin n)) (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {oSt : Finset (Fin m) → State}
    (hO : ∀ T, PIn G (rt G hconn r T) L RB a₀ (oSt T)) :
    Measurable (mtOut (n := n) w p L F0 CB RB tr oSt) := by
  have hF : Measurable fun q : Finset (Fin m) × (ℕ → Bool) =>
      moOut w p (alg1Full n m L F0 CB RB) (oSt q.1) q.2 :=
    measurable_from_prod_countable_right fun T =>
      measurable_moOut (rt_ne G hconn r hV T) lay pl (hO T)
  exact hF.comp ((htr.comp measurable_fst).prodMk measurable_snd)

/-- **Exact law of one machine trial.** -/
theorem mtOut_law (hV : 1 < Fintype.card (Fin n)) (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {oSt : Finset (Fin m) → State}
    (hO : ∀ T, PIn G (rt G hconn r T) L RB a₀ (oSt T)) :
    mtrial2.map (mtOut (n := n) w p L F0 CB RB tr oSt) =
      ((coins.map tr).prod (coinSpace (Fin m))).map (trialOut G hconn r hV) := by
  have hY := measurable_mtOut (p := p) hV lay pl htr hO
  have hto := measurable_trialOut G hconn r hV
  ext s hs
  rw [Measure.map_apply hY hs, Measure.map_apply hto hs, mtrial2,
    Measure.prod_apply (hY hs), Measure.prod_apply (hto hs),
    lintegral_map (measurable_from_top) htr]
  refine lintegral_congr fun ω₁ => ?_
  have hlaw := oracle_law (p := p) (rt_ne G hconn r hV (tr ω₁)) lay pl (hO (tr ω₁))
  have h1 : Prod.mk ω₁ ⁻¹' (mtOut (n := n) w p L F0 CB RB tr oSt ⁻¹' s) =
      moOut w p (alg1Full n m L F0 CB RB) (oSt (tr ω₁)) ⁻¹' s := rfl
  have h2 : Prod.mk (tr ω₁) ⁻¹' (trialOut G hconn r hV ⁻¹' s) =
      output G (rt G hconn r (tr ω₁)) (rt_ne G hconn r hV (tr ω₁)) ⁻¹' s := rfl
  rw [h1, h2, ← Measure.map_apply (measurable_moOut (rt_ne G hconn r hV (tr ω₁)) lay pl
      (hO (tr ω₁))) hs, hlaw, Measure.map_apply (f := output G (rt G hconn r (tr ω₁)) (rt_ne G hconn r hV (tr ω₁)))
      (measurable_outT G hconn r hV (tr ω₁)) hs]

end Trial

/-! ### The complete procedure with the machine oracle -/

section Final

variable {n m : ℕ} {L : Section05.Selection.Addr} {F0 CB RB a₀ w₀ w : ℕ} {p : Program}

/-- The capped procedure with the machine oracle. -/
def machOCapped (G : Multigraph (Fin n) (Fin m)) (r : Fin n) {B : ℕ} (hB : 0 < B)
    (w : ℕ) (p : Program) (L : Section05.Selection.Addr) (F0 CB RB : ℕ)
    (tr : (ℕ → Bool) → Finset (Fin m)) (oSt : Finset (Fin m) → State)
    (wk : MΩ₂ → ℝ≥0∞) (W : ℝ≥0∞) (ω : Fin B → MΩ₂) : ℝ :=
  if 6 * W ≤ trialsWork wk ω then G.cutCap {r}
  else univ.inf' ⟨⟨0, hB⟩, mem_univ _⟩ fun i => mtOut (n := n) w p L F0 CB RB tr oSt (ω i)

/-- **The complete procedure with the machine oracle**: connectivity test, then the capped
procedure. -/
def machOFinal (G : Multigraph (Fin n) (Fin m)) (r : Fin n) (s : ℕ)
    (w : ℕ) (p : Program) (L : Section05.Selection.Addr) (F0 CB RB : ℕ)
    (tr : (ℕ → Bool) → Finset (Fin m)) (oSt : Finset (Fin m) → State)
    (wk : MΩ₂ → ℝ≥0∞) (W : ℝ≥0∞) (ω : Fin (trialsCount s) → MΩ₂) : ℝ :=
  if G.Spans univ then machOCapped G r (trialsCount_pos s) w p L F0 CB RB tr oSt wk W ω else 0

variable (σ : Fin m ≃ Fin m) {lst : Finset (Fin m) → List (Fin m)}
  (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **Main theorem with the machine recursion and the machine oracle.** For every multigraph on
`Fin n` (edges `Fin m`) with positive capacities and at least two vertices: the procedure whose
trials run the machine tree map `tr` on the recursion bits and the machine's Algorithm 1 on the
oracle bits, capped by the realized work `∑_i wk(x_i) ≥ 6·B·W₁`, always returns a cut capacity
(`≥ λ`). It returns `λ` with probability `> 2/3 + 2/75 − B·ε`, given the closeness `ε` of the tree
law and the per-trial expected work `≤ W₁` (both required only on connected graphs). -/
theorem machine_oracle_final (s : ℕ) (v : ℕ → ℕ) (G : Multigraph (Fin n) (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n)) (r : Fin n)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {oSt : Finset (Fin m) → State}
    (hO : ∀ (h : G.Spans univ) T, PIn G (rt G h r T) L RB a₀ (oSt T))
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
  -- soundness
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
        exact moOut_isCut (rt_ne G h r hV _) lay pl (hO h _) _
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
  have hY : Measurable Y := measurable_mtOut (hconn := hsp) (r := r) hV lay pl htr (hO hsp)
  set P := Measure.pi fun _ : Fin B => mtrial2
  -- the success event in output space
  set SS := {y : Fin B → ℝ | ∃ i, y i = G.minCut}
  have hSS : MeasurableSet SS := by
    have : SS = ⋃ i, (fun y : Fin B → ℝ => y i) ⁻¹' {G.minCut} := by ext y; simp [SS]
    rw [this]
    exact MeasurableSet.iUnion fun i => measurable_pi_apply i (measurableSet_singleton _)
  have hYY : Measurable fun (ω : Fin B → MΩ₂) (i : Fin B) => Y (ω i) :=
    Measurable.of_eval fun i => hY.comp (measurable_pi_apply i)
  have hto := measurable_trialOut G hsp r hV
  have hTT : Measurable fun (θ : Fin B → Finset (Fin m) × (Fin m → ℕ → Bool)) (i : Fin B) =>
      trialOut G hsp r hV (θ i) :=
    Measurable.of_eval fun i => hto.comp (measurable_pi_apply i)
  -- the law of the outputs
  have hlawY : P.map (fun ω i => Y (ω i)) =
      Measure.pi fun _ : Fin B =>
        ((coins.map tr).prod (coinSpace (Fin m))).map (trialOut G hsp r hV) := by
    rw [Measure.pi_map_pi (fun _ => hY.aemeasurable),
      mtOut_law (hconn := hsp) (r := r) hV lay pl htr (hO hsp)]
  have hlawM : (trials G Lw B).map (fun θ i => trialOut G hsp r hV (θ i)) =
      Measure.pi fun _ : Fin B => (trialμ G Lw).map (trialOut G hsp r hV) := by
    rw [trials, Measure.pi_map_pi (fun _ => hto.aemeasurable)]
  have hc1 : Close (((coins.map tr).prod (coinSpace (Fin m))).map (trialOut G hsp r hV))
      ((trialμ G Lw).map (trialOut G hsp r hV)) ε := by
    rw [trialμ]
    simpa using (close_prod (hclose hsp) (close_refl (coinSpace (Fin m)))).map hto
  have hcl := (close_pi hc1 B).set hSS
  rw [← hlawY, ← hlawM, Measure.map_apply hYY hSS, Measure.map_apply hTT hSS] at hcl
  -- mathematical success
  have h43 := trials_success_margin σ hlst s v G hpos hlam r
  have hAeq : {θ : Fin B → Finset (Fin m) × (Fin m → ℕ → Bool) |
      minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) hB θ = G.minCut} =
      (fun θ i => trialOut G hsp r hV (θ i)) ⁻¹' SS := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SS]
    exact minOut_eq_iff G _ r _ hB θ
  rw [hAeq] at h43
  have hBε : (B : ℝ≥0∞) * ε ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε
  have hT : (trials G Lw B).real ((fun θ i => trialOut G hsp r hV (θ i)) ⁻¹' SS) ≤
      P.real ((fun ω i => Y (ω i)) ⁻¹' SS) + B * ε.toReal := by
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
        obtain ⟨S, hS, hSeq⟩ := moOut_isCut (p := p) (rt_ne G hsp r hV (tr (ω j).1)) lay pl
          (hO hsp _) (ω j).2
        show G.minCut ≤ moOut w p (alg1Full n m L F0 CB RB) (oSt (tr (ω j).1)) (ω j).2
        rw [← hSeq]
        exact G.minCut_le hS
  have hU : P.real ((fun ω i => Y (ω i)) ⁻¹' SS) ≤ P.real Succ + P.real C :=
    (measureReal_mono hsub).trans (measureReal_union_le Succ C)
  linarith

/-- **The realized machine cost as the work**: truncated recursion cost of `prog` (on the
recursion bits) plus the realized halting cost of the machine oracle (on the oracle bits, at most
`prepCost n m + alg1Cost n m + 1` on every stream). -/
theorem machine_oracle_final_cost (s : ℕ) (v : ℕ → ℕ) (G : Multigraph (Fin n) (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n)) (r : Fin n)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {oSt : Finset (Fin m) → State}
    (hO : ∀ (h : G.Spans univ) T, PIn G (rt G h r T) L RB a₀ (oSt T))
    (hOall : ∀ T, ∃ T' : RootedTree (Fin n), (univ : Finset T'.TEdge).Nonempty ∧
      PIn G T' L RB a₀ (oSt T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    (prog : Stmt) (st : State) (K : ℝ≥0∞) {good : Set (ℕ → Bool)} (hg : MeasurableSet good)
    {Wrec : ℝ≥0∞}
    (hWrec : ∫⁻ ω, good.indicator (haltCost w p prog st) ω ∂coins + K * coins goodᶜ ≤ Wrec)
    (hW0 : Wrec + ((prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ 0)
    (hWt : Wrec + ((prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ ⊤) :
    let Cor : ℝ≥0∞ := ((prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞)
    let wk : MΩ₂ → ℝ≥0∞ := fun x => min (haltCost w p prog st x.1) K +
      haltCost w p (alg1Full n m L F0 CB RB) (oSt (tr x.1)) x.2
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * (Wrec + Cor)) ω) ∧
      (∀ ω, G.minCut ≤
        machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * (Wrec + Cor)) ω) ∧
      2 / 3 + 2 / 75 - trialsCount s * ε.toReal <
        (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
          {ω | machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * (Wrec + Cor)) ω =
            G.minCut} := by
  intro Cor wk
  have hc : Measurable (haltCost w p prog st) := measurable_haltCost prog st
  have h1 : Measurable fun x : MΩ₂ => min (haltCost w p prog st x.1) K :=
    (hc.comp measurable_fst).min measurable_const
  have hF : Measurable fun q : Finset (Fin m) × (ℕ → Bool) =>
      haltCost w p (alg1Full n m L F0 CB RB) (oSt q.1) q.2 :=
    measurable_from_prod_countable_right fun T =>
      (measurable_haltCost (w := w) (p := p) (alg1Full n m L F0 CB RB) (oSt T) :)
  have h2 : Measurable fun x : MΩ₂ => haltCost w p (alg1Full n m L F0 CB RB) (oSt (tr x.1)) x.2 :=
    hF.comp ((htr.comp measurable_fst).prodMk measurable_snd)
  have hor : ∀ x : MΩ₂, haltCost w p (alg1Full n m L F0 CB RB) (oSt (tr x.1)) x.2 ≤ Cor := by
    intro x
    obtain ⟨T', hT', hP⟩ := hOall (tr x.1)
    exact haltCost_alg1Full_le hT' lay pl hP x.2
  have hW : ∫⁻ x, wk x ∂mtrial2 ≤ Wrec + Cor := by
    have hfst : ∫⁻ x, min (haltCost w p prog st x.1) K ∂mtrial2 =
        ∫⁻ ω, min (haltCost w p prog st ω) K ∂coins := by
      have hm : MeasurePreserving Prod.fst mtrial2 coins := by
        unfold mtrial2; exact measurePreserving_fst
      exact hm.lintegral_comp (f := fun ω => min (haltCost w p prog st ω) K) (hc.min measurable_const)
    have htr' : ∫⁻ ω, min (haltCost w p prog st ω) K ∂coins ≤ Wrec := by
      have := lintegral_truncWork (E := Fin m) hc K hg
      unfold truncWork at this
      have hm : MeasurePreserving Prod.fst (mtrial (Fin m)) coins := by
        unfold mtrial; exact measurePreserving_fst
      rw [hm.lintegral_comp (f := fun ω => min (haltCost w p prog st ω) K)
        (hc.min measurable_const)] at this
      exact this.trans hWrec
    calc ∫⁻ x, wk x ∂mtrial2
        = ∫⁻ x, min (haltCost w p prog st x.1) K ∂mtrial2 +
            ∫⁻ x, haltCost w p (alg1Full n m L F0 CB RB) (oSt (tr x.1)) x.2 ∂mtrial2 :=
          lintegral_add_left h1 _
      _ ≤ Wrec + ∫⁻ _, Cor ∂mtrial2 := by
          rw [hfst]; exact add_le_add htr' (lintegral_mono hor)
      _ = Wrec + Cor := by simp
  exact machine_oracle_final σ hlst s v G hpos hV r lay pl htr hO hε hclose (h1.add h2) hW0 hWt hW

/-! ### Absorbing the level errors: region size, horizon and word size -/

/-- **The level errors are absorbed by explicit choices.** Let the recursion's closeness error be
bounded by a sum over `D` levels of a bad-bits term, an event-overflow term and a horizon term,
`ε ≤ ∑_{l<D} (bad_l + nf_l + hor_l)`, the form produced by `depth_close` from the per-level errors
of `levelStop_close`/`levelStop_faithful`. Suppose further:
* `bad_l ≤ X_l/(2^w − 2)` (`P[Bad] ≤ E[bits]/(2^w − 2)`) and the word size satisfies
  `75·B·∑_l X_l ≤ 2^w − 2`;
* `(cap_l + 1)·nf_l ≤ N_l` (Markov, `notFits_le`, `N_l` the expected number of events) and the
  event region is chosen with `cap_l + 1 ≥ 150·B·D·N_l`;
* the horizon is chosen with `150·B·D·hor_l ≤ 1` (for `hor_l = ∑_a c_a t_l`: `t_l ≤ 1/(150 B D ∑_a c_a)`).
Then `B·ε ≤ 2/75`. -/
theorem level_errors_absorbed {B D w : ℕ} {bad nf hor X N cap : ℕ → ℝ} {ε : ℝ≥0∞}
    (hw : 2 < 2 ^ w) (hε : ε.toReal ≤ ∑ l ∈ Finset.range D, (bad l + nf l + hor l))
    (hbad : ∀ l < D, bad l ≤ X l / (2 ^ w - 2))
    (hX : 75 * B * ∑ l ∈ Finset.range D, X l ≤ 2 ^ w - 2)
    (hcap0 : ∀ l < D, 0 < cap l + 1) (hnf : ∀ l < D, (cap l + 1) * nf l ≤ N l)
    (hcap : ∀ l < D, 150 * B * D * N l ≤ cap l + 1)
    (hhor : ∀ l < D, 150 * B * D * hor l ≤ 1) :
    B * ε.toReal ≤ 2 / 75 := by
  have hd : (0 : ℝ) < 2 ^ w - 2 := by
    have : (2 : ℝ) < 2 ^ w := by exact_mod_cast hw
    linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  -- the bad-bits part
  have h1 : B * ∑ l ∈ Finset.range D, bad l ≤ 1 / 75 := by
    have hs : ∑ l ∈ Finset.range D, bad l ≤ (∑ l ∈ Finset.range D, X l) / (2 ^ w - 2) := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun l hl => hbad l (Finset.mem_range.1 hl)
    calc B * ∑ l ∈ Finset.range D, bad l ≤ B * ((∑ l ∈ Finset.range D, X l) / (2 ^ w - 2)) :=
          mul_le_mul_of_nonneg_left hs hB0
      _ ≤ 1 / 75 := by
          rw [mul_div_assoc', div_le_iff₀ hd]; linarith
  -- the overflow and horizon parts
  have h2 : B * ∑ l ∈ Finset.range D, (nf l + hor l) ≤ 1 / 75 := by
    rcases Nat.eq_zero_or_pos D with hD | hD
    · subst hD; simp
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have hterm : ∀ l ∈ Finset.range D, B * (nf l + hor l) ≤ 2 / (150 * D) := by
      intro l hl
      have hl' := Finset.mem_range.1 hl
      have hc := hcap0 l hl'
      have hn1 : 150 * B * D * nf l ≤ 1 := by
        have a := hnf l hl'
        have b := hcap l hl'
        have : (cap l + 1) * (150 * B * D * nf l) ≤ (cap l + 1) * 1 := by
          have hBD : (0 : ℝ) ≤ 150 * B * D := by positivity
          nlinarith
        exact le_of_mul_le_mul_left this hc
      have hh := hhor l hl'
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc B * ∑ l ∈ Finset.range D, (nf l + hor l)
        = ∑ l ∈ Finset.range D, B * (nf l + hor l) := Finset.mul_sum _ _ _
      _ ≤ ∑ _l ∈ Finset.range D, 2 / (150 * (D : ℝ)) := Finset.sum_le_sum hterm
      _ = 1 / 75 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
          ring
  have hsplit : ∑ l ∈ Finset.range D, (bad l + nf l + hor l) =
      ∑ l ∈ Finset.range D, bad l + ∑ l ∈ Finset.range D, (nf l + hor l) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
  calc B * ε.toReal ≤ B * ∑ l ∈ Finset.range D, (bad l + nf l + hor l) :=
        mul_le_mul_of_nonneg_left hε hB0
    _ = B * ∑ l ∈ Finset.range D, bad l + B * ∑ l ∈ Finset.range D, (nf l + hor l) := by
        rw [hsplit]; ring
    _ ≤ 2 / 75 := by linarith

/-- **Main theorem with the paper's constant, explicit conditions.** The complete procedure with
the machine recursion and the machine oracle returns `λ` with probability `> 2/3` when the tree
law's closeness error decomposes into the per-level errors and the word size, event regions and
horizons satisfy the explicit conditions of `level_errors_absorbed`. -/
theorem machine_final_two_thirds_explicit (s : ℕ) (v : ℕ → ℕ) (G : Multigraph (Fin n) (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n)) (r : Fin n)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {oSt : Finset (Fin m) → State}
    (hO : ∀ (h : G.Spans univ) T, PIn G (rt G h r T) L RB a₀ (oSt T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    {D : ℕ} {bad nf hor X N cap : ℕ → ℝ}
    (hdec : ε.toReal ≤ ∑ l ∈ Finset.range D, (bad l + nf l + hor l))
    (hw : 2 < 2 ^ w) (hbad : ∀ l < D, bad l ≤ X l / (2 ^ w - 2))
    (hX : 75 * trialsCount s * ∑ l ∈ Finset.range D, X l ≤ 2 ^ w - 2)
    (hcap0 : ∀ l < D, 0 < cap l + 1) (hnf : ∀ l < D, (cap l + 1) * nf l ≤ N l)
    (hcap : ∀ l < D, 150 * trialsCount s * D * N l ≤ cap l + 1)
    (hhor : ∀ l < D, 150 * trialsCount s * D * hor l ≤ 1)
    {wk : MΩ₂ → ℝ≥0∞} (hwk : Measurable wk) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0) (hWt : W₁ ≠ ⊤)
    (hW : ∫⁻ x, wk x ∂mtrial2 ≤ W₁) :
    2 / 3 < (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
      {ω | machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * W₁) ω = G.minCut} := by
  have hBε := level_errors_absorbed (B := trialsCount s) hw hdec hbad hX hcap0 hnf hcap hhor
  have := (machine_oracle_final (p := p) σ hlst s v G hpos hV r lay pl htr hO hε hclose hwk hW0 hWt
    hW).2.2
  linarith

end Final

/-! ### The event-overflow term of one level (Markov) -/

open ExactMinCut.Section09 ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram in
/-- **The overflow hypothesis `hnf` of `level_errors_absorbed` holds for every level**: with an
event region of `cap` events (`Ev + 2·cap ≤ T`), the level's `P_levelLaw[¬Fits]` satisfies
`(cap + 1)·P[¬Fits] ≤ ∑_{k<L} (trLen_k + mean_k)`, the expected number of events. -/
theorem level_notFits_real {m : ℕ} [Nonempty (Fin m)] (S : Schedule (Fin m)) {K : ℕ} (hK0 : 0 < K)
    (L : ℕ) {Ev T cap : ℕ} (hcap : Ev + 2 * cap ≤ T) :
    ((cap + 1 : ℕ) : ℝ) * (Probability.Ex (levelLaw S K hK0 L)
        (fun z => ({z | ¬ Fits S Ev T z.2} : Set _).indicator 1 z)).toReal ≤
      (∑ k ∈ Finset.range L, (((trLen S k : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal (S.mean (slotBatch (E := Fin m) k) (slotEdge k)))).toReal := by
  have e : (fun z : ℕ × List ℕ => ({z | ¬ Fits S Ev T z.2} : Set _).indicator 1 z) =
      fun z => ({hs | ¬ Fits S Ev T hs} : Set (List ℕ)).indicator (1 : List ℕ → ℝ≥0∞) z.2 := by
    funext z; by_cases h : Fits S Ev T z.2 <;> simp [Set.indicator, h]
  rw [e, Section10.LevelCost.Ex_levelLaw_snd S hK0 L
    (fun hs => ({hs | ¬ Fits S Ev T hs} : Set (List ℕ)).indicator (1 : List ℕ → ℝ≥0∞) hs)]
  have h := notFits_le S L hcap
  rw [Ex_len_evsOf S L] at h
  have hfin : (∑ k ∈ Finset.range L, (((trLen S k : ℕ) : ℝ≥0∞) +
      ENNReal.ofReal (S.mean (slotBatch (E := Fin m) k) (slotEdge k)))) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun k _ => ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _,
      ENNReal.ofReal_ne_top⟩
  have h2 := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2

end

end ExactMinCut.MachineMain

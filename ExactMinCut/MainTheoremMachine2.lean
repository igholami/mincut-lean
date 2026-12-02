import Mathlib
import ExactMinCut.MainTheoremMachine
import ExactMinCut.Section05.Algorithm1Full

/-!
# The machine main theorem with the paper's constant `2/3`, the oracle's cost, and all graphs

Paper reference: Theorem 1.2, §10.4 (amplification), §5.5 (Algorithm 1).

`MainTheoremMachine.machine_correctness_cap` gives success probability `> 2/3 − B·ε`, where `ε` is
the distance of the machine tree law from `mainLawOrd`. That bound throws away slack. This file
recovers the slack and uses it to absorb `B·ε`.

**Where the slack is.** One trial succeeds with probability `q ≥ targetProb s / 10`, and
`B · targetProb s / 10 = 2` (`trials_mul_prob`, `B = 4000·1000^s`). So the `B` mathematical trials
all miss with probability `(1 − q)^B ≤ e^{−2} < 7/50` (`miss_lt_seven_fiftieths`), not just
`< 1/6`. They succeed with probability `> 43/50` (`trials_success_margin`). Subtracting the Markov
abort `≤ 1/6` leaves `43/50 − 1/6 = 2/3 + 2/75`. The margin `δ = 2/75` absorbs `B·ε` whenever
`B·ε ≤ 2/75`.

**Results.**
* `machine_correctness_margin`: success probability `> 2/3 + 2/75 − B·ε`, for connected graphs.
* `machine_final` / `machine_final_two_thirds`: the complete procedure on **every** graph
  (connectivity test first: a disconnected graph returns `0 = λ` and runs no trials). The output is
  always a cut capacity `≥ λ`. It equals `λ` with probability `> 2/3 + 2/75 − B·ε`, and with
  probability `> 2/3` (the paper's constant) once `B·ε ≤ 2/75`.
* **Word size** (`word_size_absorbs`): suppose `ε ≤ X/(2^w − 2) + η`, where `X` is an expected bit
  count (the `P[Bad] ≤ E[bits]/(2^w − 2)` term of `levelStop_close`/`depth_close`, summed over the
  levels) and `η` collects the other error terms. If `75·B·X ≤ 2^w − 2` and `B·η ≤ 1/75`, then
  `B·ε ≤ 2/75`. At the paper's depth `s = s(n)` (`trialsCount_depth_le`),
  `B ≤ 4000·1000^{log* n + 1}`. So the condition holds when
  `2^w ≥ 2 + 75·4000·1000^{log* n + 1}·X`, i.e. when
  `w ≥ log₂ X + 10·(log* n + 1) + 19`. Here `log₂(75·4000) < 19` and `log₂ 1000 < 10`. When `X` is
  polynomial in `n, m` (it is a sum over the levels of `O(L + ∑ means)`, `EBits_levelR`), this is
  `w ≥ C·log(nm) + O(log* n)`, a word size of the paper's word-RAM order `Θ(log n)`. **Not
  covered:** `η`. It holds the event-overflow term (Markov, controlled by the event-region size)
  and the frozen-horizon term `∑_a c_a t` (controlled by the horizon `t`). Neither depends on
  `w`, and this file proves no bound on them. They must be made `≤ 1/(75·B)` by the choice of the
  region size and of `t`.
* **The oracle's cost in the work** (`machine_final_oracle`): the per-trial work is the truncated
  realized recursion cost plus an oracle cost `oc x` with the verified worst-case bound
  `oc x ≤ Cor`. For the machine's Algorithm 1 (`Alg1Full.alg1Full`), `haltCost_alg1Full_le` gives
  `Cor = prepCost n m + alg1Cost n m + 1` for **every** bit stream. This bound is polynomial
  (`O(n³m + n⁴ + …)`), not the paper's `O(m + n)`. Only the capped sampling pass `capPass` is
  verified at `9060(m+n) + 8`. **Missing link:** the machine oracle reads one shared bit stream,
  while the trial's oracle coins are per-edge streams `E → ℕ → Bool` (`Section05.output`). No
  theorem identifies the machine oracle's output with `trialOut` on the trial's own coins. So
  `oc` is the oracle's cost but is not yet tied to the oracle output used by `minOut`.
-/

namespace ExactMinCut.MachineMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section10
  ExactMinCut.Section10.RecursionProgram ExactMinCut.OrderMain ExactMinCut.WorkMain
  ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
open ExactMinCut.Model (coins)
open ExactMinCut.Section08 (TreeLaw)
open scoped ENNReal

noncomputable section

/-! ### The amplification margin -/

lemma exp_neg_two_lt_seven_fiftieths : Real.exp (-2) < 7 / 50 := by
  have he := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hgt : 50 / 7 < Real.exp 2 := by rw [h2]; nlinarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- **All `B = 4000·1000^s` trials miss with probability `< 7/50`** (not only `< 1/6`). -/
lemma miss_lt_seven_fiftieths (s : ℕ) {q : ℝ} (hq : targetProb s / 10 ≤ q) (hq1 : q ≤ 1) :
    (1 - q) ^ (4000 * 1000 ^ s) < 7 / 50 := by
  have hq0 : 0 ≤ targetProb s / 10 := by have := targetProb_pos s; positivity
  have hB : ((4000 * 1000 ^ s : ℕ) : ℝ) * (targetProb s / 10) = 2 := by
    push_cast; rw [← trials_mul_prob s]; ring
  have hmono : (1 - q) ^ (4000 * 1000 ^ s) ≤ (1 - targetProb s / 10) ^ (4000 * 1000 ^ s) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h1 : (1 - targetProb s / 10) ^ (4000 * 1000 ^ s) ≤
      Real.exp (-(targetProb s / 10)) ^ (4000 * 1000 ^ s) :=
    pow_le_pow_left₀ (by linarith [hq, hq1])
      (by have := Real.add_one_le_exp (-(targetProb s / 10)); linarith) _
  have h2 : Real.exp (-(targetProb s / 10)) ^ (4000 * 1000 ^ s) = Real.exp (-2) := by
    rw [← Real.exp_nat_mul, ← hB]; ring_nf
  linarith [exp_neg_two_lt_seven_fiftieths]

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]

/-- **The mathematical trials succeed with probability `> 43/50`** (the paper's amplification,
kept with its margin over `5/6`). -/
theorem trials_success_margin (σ : E ≃ E) {lst : Finset E → List E}
    (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V) :
    43 / 50 < (trials G (mainLawOrd σ hlst s v G hpos hlam) (trialsCount s)).real
      {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
        (trialsCount_pos s) ω = G.minCut} := by
  set hconn := spans_of_pos hlam
  set hV := one_lt_card_of_minCut_pos hlam
  set Lw := mainLawOrd σ hlst s v G hpos hlam
  have := Lw.isProb
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut hV
  have h := theorem_10_2_final G hconn r hV s Lw (mainLawOrd_guarantee σ hlst s v G hpos hlam)
    ⟨hS, hSeq⟩ hlam (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨-, -, hq, heq, -, -⟩ := h
  have hq1 : ∫ T, succ G hconn r hV T ∂Lw.μ ≤ 1 := by
    have := integral_mono (μ := Lw.μ) Integrable.of_finite (integrable_const (1 : ℝ))
      (succ_le_one G hconn r hV)
    simpa using this
  have hm : (1 - ∫ T, succ G hconn r hV T ∂Lw.μ) ^ (trialsCount s) < 7 / 50 :=
    miss_lt_seven_fiftieths s hq hq1
  have heq' : (trials G Lw (trialsCount s)).real
      {ω | minOut G hconn r hV (trialsCount_pos s) ω = G.minCut} =
      1 - (1 - ∫ T, succ G hconn r hV T ∂Lw.μ) ^ (trialsCount s) := heq
  rw [heq']
  linarith

/-! ### The machine theorem with the margin (connected graphs) -/

section Main

variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **Machine main theorem with the amplification margin** (connected graphs): success probability
`> 2/3 + 2/75 − B·ε`. -/
theorem machine_correctness_margin (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    {tr : (ℕ → Bool) → Finset E} (htr : Measurable tr) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : Close (coins.map tr) (mainLawOrd σ hlst s v G hpos hlam).μ ε)
    {wk : MΩ₁ E → ℝ≥0∞} (hwk : Measurable wk) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0) (hWt : W₁ ≠ ⊤)
    (hW : ∫⁻ x, wk x ∂(mtrial E) ≤ W₁) :
    2 / 3 + 2 / 75 - trialsCount s * ε.toReal <
      (Measure.pi fun _ : Fin (trialsCount s) => mtrial E).real
        {ω | machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) tr wk (trialsCount s * W₁) ω = G.minCut} := by
  set hconn := spans_of_pos hlam
  set hV := one_lt_card_of_minCut_pos hlam
  set B := trialsCount s
  have hB := trialsCount_pos s
  set Lw := mainLawOrd σ hlst s v G hpos hlam
  set W : ℝ≥0∞ := (B : ℝ≥0∞) * W₁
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
  have h43 : 43 / 50 < (trials G Lw B).real A := trials_success_margin σ hlst s v G hpos hlam r
  have hcl := (close_trials G Lw htr hclose B).set hA
  rw [Measure.map_apply hΦ hA] at hcl
  have hBε : (B : ℝ≥0∞) * ε ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε
  have hT : (trials G Lw B).real A ≤ P.real (mΦs tr ⁻¹' A) + B * ε.toReal := by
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

/-! ### The complete procedure on every graph -/

/-- **The complete machine procedure**: test connectivity. On a disconnected graph return `0`;
otherwise run the capped machine procedure. -/
def machFinal (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (tr : (ℕ → Bool) → Finset E) (wk : MΩ₁ E → ℝ≥0∞) (W : ℝ≥0∞)
    (ω : Fin (trialsCount s) → MΩ₁ E) : ℝ :=
  if h : G.Spans univ then machCapped G h r hV (trialsCount_pos s) tr wk W ω else 0

/-- **The complete machine procedure on every multigraph.** For every multigraph with positive
capacities and at least two vertices, the output is always a cut capacity (hence `≥ λ`). If the
machine tree law is `ε`-close to `mainLawOrd` and one machine trial's expected work is `≤ W₁`
(required only on connected graphs, where the trials run), the output is `λ` with probability
`> 2/3 + 2/75 − B·ε`. -/
theorem machine_final (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    {tr : (ℕ → Bool) → Finset E} (htr : Measurable tr) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    {wk : MΩ₁ E → ℝ≥0∞} (hwk : Measurable wk) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0) (hWt : W₁ ≠ ⊤)
    (hW : ∫⁻ x, wk x ∂(mtrial E) ≤ W₁) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = machFinal G hV r s tr wk (trialsCount s * W₁) ω) ∧
      (∀ ω, G.minCut ≤ machFinal G hV r s tr wk (trialsCount s * W₁) ω) ∧
      2 / 3 + 2 / 75 - trialsCount s * ε.toReal <
        (Measure.pi fun _ : Fin (trialsCount s) => mtrial E).real
          {ω | machFinal G hV r s tr wk (trialsCount s * W₁) ω = G.minCut} := by
  have hcut : ∀ ω, ∃ S, Multigraph.IsCut S ∧
      G.cutCap S = machFinal G hV r s tr wk (trialsCount s * W₁) ω := by
    intro ω
    unfold machFinal
    split_ifs with h
    · unfold machCapped
      split_ifs
      · exact ⟨{r}, isCut_singleton hV, rfl⟩
      · exact minOut_isCut G h r hV _ _
    · exact zero_cut_of_minCut_eq_zero G hV (minCut_eq_zero_of_not_spans G h)
  refine ⟨hcut, fun ω => ?_, ?_⟩
  · obtain ⟨S, hS, hSeq⟩ := hcut ω
    rw [← hSeq]; exact G.minCut_le hS
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hm := machine_correctness_margin σ hlst s v G hpos hlam r htr hε (hclose h) hwk hW0 hWt
      hW
    have hset : {ω : Fin (trialsCount s) → MΩ₁ E |
        machFinal G hV r s tr wk (trialsCount s * W₁) ω = G.minCut} =
        {ω | machCapped G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) tr wk (trialsCount s * W₁) ω = G.minCut} := by
      ext ω; simp [machFinal, dite_eq_left h]
    rw [hset]
    exact hm
  · have : {ω : Fin (trialsCount s) → MΩ₁ E |
        machFinal G hV r s tr wk (trialsCount s * W₁) ω = G.minCut} = Set.univ := by
      ext ω
      simp [machFinal, dite_eq_right h, minCut_eq_zero_of_not_spans G h]
    rw [this, probReal_univ]
    have : (0 : ℝ) ≤ trialsCount s * ε.toReal := by positivity
    linarith

/-- **The paper's constant.** Under the hypotheses of `machine_final`, if `B·ε ≤ 2/75` the complete
machine procedure returns `λ` with probability `> 2/3`. -/
theorem machine_final_two_thirds (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    {tr : (ℕ → Bool) → Finset E} (htr : Measurable tr) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hBε : trialsCount s * ε.toReal ≤ 2 / 75)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    {wk : MΩ₁ E → ℝ≥0∞} (hwk : Measurable wk) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0) (hWt : W₁ ≠ ⊤)
    (hW : ∫⁻ x, wk x ∂(mtrial E) ≤ W₁) :
    2 / 3 < (Measure.pi fun _ : Fin (trialsCount s) => mtrial E).real
      {ω | machFinal G hV r s tr wk (trialsCount s * W₁) ω = G.minCut} := by
  have := (machine_final σ hlst s v G hpos hV r htr hε hclose hwk hW0 hWt hW).2.2
  linarith

end Main

/-! ### The word-size condition -/

/-- **A word-size condition absorbs `B·ε`.** If `ε ≤ X/(2^w − 2) + η` (`X`: expected bits; `η`:
the other error terms), `75·B·X ≤ 2^w − 2`, `2 < 2^w` and `B·η ≤ 1/75`, then `B·ε ≤ 2/75`. -/
theorem word_size_absorbs {B w : ℕ} {X η : ℝ} {ε : ℝ≥0∞} (hw : 2 < 2 ^ w)
    (hε : ε.toReal ≤ X / (2 ^ w - 2) + η) (hBX : 75 * B * X ≤ 2 ^ w - 2)
    (hη : B * η ≤ 1 / 75) : B * ε.toReal ≤ 2 / 75 := by
  have hd : (0 : ℝ) < 2 ^ w - 2 := by
    have : (2 : ℝ) < 2 ^ w := by exact_mod_cast hw
    linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have h1 : B * (X / (2 ^ w - 2)) ≤ 1 / 75 := by
    rw [mul_div_assoc', div_le_iff₀ hd]; linarith
  calc B * ε.toReal ≤ B * (X / (2 ^ w - 2) + η) := mul_le_mul_of_nonneg_left hε hB0
    _ = B * (X / (2 ^ w - 2)) + B * η := by ring
    _ ≤ 2 / 75 := by linarith

/-- At the paper's depth `s(n)`, the number of trials is at most `4000·1000^{log* n + 1}`. -/
theorem trialsCount_depth_le (n : ℕ) :
    trialsCount (depth n) ≤ 4000 * 1000 ^ (logStar n + 1) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (depth_le_logStar_add_one n))

/-- **The word-size condition at the paper's depth**:
`2^w ≥ 2 + 75·4000·1000^{log* n + 1}·X` and `B·η ≤ 1/75` give `B·ε ≤ 2/75` for
`B = trialsCount (s(n))`. -/
theorem word_size_absorbs_depth {n w : ℕ} {X η : ℝ} {ε : ℝ≥0∞} (hX : 0 ≤ X) (hw : 2 < 2 ^ w)
    (hε : ε.toReal ≤ X / (2 ^ w - 2) + η)
    (hBX : 75 * (4000 * 1000 ^ (logStar n + 1) : ℕ) * X ≤ 2 ^ w - 2)
    (hη : (trialsCount (depth n) : ℝ) * η ≤ 1 / 75) :
    (trialsCount (depth n) : ℝ) * ε.toReal ≤ 2 / 75 := by
  refine word_size_absorbs hw hε (le_trans ?_ hBX) hη
  have : (trialsCount (depth n) : ℝ) ≤ (4000 * 1000 ^ (logStar n + 1) : ℕ) := by
    exact_mod_cast trialsCount_depth_le n
  have h75 : (0 : ℝ) ≤ 75 := by norm_num
  nlinarith

/-! ### The oracle's cost -/

section Oracle

open ExactMinCut.Model (haltCost haltCost_eq measurable_haltCost Program Stmt State)

open ExactMinCut.Model ExactMinCut.Section05 ExactMinCut.Section05.Alg1Full
  ExactMinCut.Section05.Pipeline ExactMinCut.Section05.Selection in
/-- **Worst-case cost of the machine's Algorithm 1** (preparation, sampling, candidates,
evaluation) from a valid start state: at most `prepCost n m + alg1Cost n m + 1` for every bit
stream. -/
theorem haltCost_alg1Full_le {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
    {L : Addr} {F0 CB RB a₀ w₀ w : ℕ} {p : Program}
    (hT : (univ : Finset T.TEdge).Nonempty) (lay : Alg1.Layout n m L F0 CB RB w₀ w)
    (pl : PLay n m L RB w) {S0 : State} (hS0 : PIn G T L RB a₀ S0) (ω : ℕ → Bool) :
    haltCost w p (alg1Full n m L F0 CB RB) S0 ω ≤
      ((prepCost n m + Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨_, -, hrun⟩ := alg1Full_correct (p := p) (a₀ := a₀) hT lay pl hS0
  obtain ⟨N, st', c, he, hc, -⟩ := hrun ω
  rw [haltCost_eq he]
  exact_mod_cast hc

variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **Recursion cost plus oracle cost as the work.** The per-trial work is the realized recursion
cost of `prog` on the trial's recursion bits, truncated at `K`, plus an oracle cost `oc` with a
worst-case bound `Cor` (e.g. `haltCost_alg1Full_le`). If the recursion's expected cost on its good
event plus `K·P[bad]` is at most `W_rec`, the complete machine procedure, capped at
`6·B·(W_rec + Cor)`, is always a cut capacity `≥ λ` and returns `λ` with probability
`> 2/3 + 2/75 − B·ε`. -/
theorem machine_final_oracle (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    {tr : (ℕ → Bool) → Finset E} (htr : Measurable tr) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    (w : ℕ) (p : Program) (prog : Stmt) (st : State) (K : ℝ≥0∞)
    {good : Set (ℕ → Bool)} (hg : MeasurableSet good)
    {oc : MΩ₁ E → ℝ≥0∞} (hoc : Measurable oc) {Cor : ℝ≥0∞} (hocle : ∀ x, oc x ≤ Cor)
    {Wrec : ℝ≥0∞} (hWrec : ∫⁻ ω, good.indicator (haltCost w p prog st) ω ∂coins + K * coins goodᶜ ≤
      Wrec) (hW0 : Wrec + Cor ≠ 0) (hWt : Wrec + Cor ≠ ⊤) :
    let wk : MΩ₁ E → ℝ≥0∞ := fun x => truncWork (haltCost w p prog st) K x + oc x
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = machFinal G hV r s tr wk (trialsCount s * (Wrec + Cor)) ω) ∧
      (∀ ω, G.minCut ≤ machFinal G hV r s tr wk (trialsCount s * (Wrec + Cor)) ω) ∧
      2 / 3 + 2 / 75 - trialsCount s * ε.toReal <
        (Measure.pi fun _ : Fin (trialsCount s) => mtrial E).real
          {ω | machFinal G hV r s tr wk (trialsCount s * (Wrec + Cor)) ω = G.minCut} := by
  intro wk
  have hc : Measurable (haltCost w p prog st) := measurable_haltCost prog st
  have hmt : Measurable (truncWork (E := E) (haltCost w p prog st) K) := measurable_truncWork hc K
  have hwk : Measurable wk := hmt.add hoc
  have hW : ∫⁻ x, wk x ∂(mtrial E) ≤ Wrec + Cor := by
    calc ∫⁻ x, wk x ∂(mtrial E)
        = ∫⁻ x, truncWork (haltCost w p prog st) K x ∂(mtrial E) + ∫⁻ x, oc x ∂(mtrial E) :=
          lintegral_add_left hmt _
      _ ≤ Wrec + ∫⁻ _, Cor ∂(mtrial E) :=
          add_le_add ((lintegral_truncWork hc K hg).trans hWrec) (lintegral_mono hocle)
      _ = Wrec + Cor := by simp
  exact machine_final σ hlst s v G hpos hV r htr hε hclose hwk hW0 hWt hW

end Oracle

end

end ExactMinCut.MachineMain

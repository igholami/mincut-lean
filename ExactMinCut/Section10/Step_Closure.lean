import Mathlib
import ExactMinCut.Section09.GuaranteeTransfer
import ExactMinCut.Section09.Lemma_9_3
import ExactMinCut.Section10.Closure_Chain

/-!
# One closure step for the minimum-cut guarantee, wired from the slot-form pieces

Paper reference: §9.6, Theorem 9.9 and its proof, specialised to the third guarantee (a fixed
minimum cut is crossed at most twice).

This file composes
* `cut_closure` (slot form of Theorem 9.9 for a fixed minimum cut),
* `cut_hgood` (the predecessor's guarantee transferred to the selected quotient),
* `markov_15` (the stopping error (15)),
* `cut_fail_le` (Lemma 9.8's collection) and
* `theorem_9_9_total` (the final arithmetic),
into a single statement `step_closure`.

**The stopping rule.** The selected batch boundary is the fixed horizon `M` (`b₀ h = M`). The
stopping failure is the event `StopEv`: the history is too short (probability zero under the slot
law, `Ex_short`), or the last partition still has more than `q_cap = qc + 1` components at the
horizon. `stop_bound` bounds it by `markov_15`. The closure argument itself only needs a valid
boundary with `t_M ≤ T_max`; keeping the component event in the failure budget is what later makes
the quotient small.

* `le_toReal_of_ofReal_le`: the `ℝ≥0∞ → ℝ` conversion used to read the closures as real numbers.
* `exp_factor_le_two`: `e^{αt₀} ≤ 2` when `λ t₀ ≤ 1/1000` (the factor `E₀` of `markov_15`).
* `eps_cond`: the side condition `hε` of `markov_15` for `δ = 1/(1024K+1)`, `K ≥ 1000` and
  `t_M ≤ 2.004K/λ`.
* `step_closure_cond`: the conditional success `≥ p/200 − p/10000` (as a real number) for the
  predecessor kernel's lifted trees.
* `step_closure`: with initial-tree avoidance `≥ .998`, cap failure `≤ p/10000` and the affine
  composition over initial-tree histories, the next level's success exceeds `p/1000`.

**Hypotheses that remain** (all explicit in `step_closure`):
* the predecessor kernel `P : PredKernel G S p` (the induction hypothesis of §10);
* the schedule conditions of the slot model (`hlo`, `hhi`, `hmesh`, monotonicity, `λ t₀ ≤ 1/1000`,
  `2.002K/λ ≤ t_M ≤ 2.004K/λ`) and the crossing-mean budget `hv`;
* the initial trees of the schedule do not cross `C` (the conditioning on (12));
* the numeric budget `4010 (R+1) K e^{−a₀K} ≤ p/10000` (which `depth_fail` supplies along the
  chain) and `n/(2R) ≤ qc`;
* `havoid`, `hcap`, `hsucc`: avoidance (12), the cap failure, and the composition over
  initial-tree histories (as in `theorem_9_9_total`).
-/

namespace ExactMinCut.Section10

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Probability Real MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- Reading an `ℝ≥0∞` lower bound as a real one. -/
lemma le_toReal_of_ofReal_le {x : ℝ} {y : ℝ≥0∞} (hy : y ≠ ⊤) (h : ENNReal.ofReal x ≤ y) :
    x ≤ y.toReal := by
  by_cases hx : x ≤ 0
  · exact hx.trans ENNReal.toReal_nonneg
  · exact (ENNReal.ofReal_le_iff_le_toReal hy).1 h

/-- An expectation of values at most `1` is at most `1`. -/
lemma Ex_le_one {β : Type*} (μ : PMF β) {f : β → ℝ≥0∞} (hf : ∀ b, f b ≤ 1) : Ex μ f ≤ 1 :=
  (Ex_mono μ hf).trans (Ex_const μ 1).le

/-- Short histories have probability zero under `hist`. -/
lemma Ex_short (P : List ℕ → PMF ℕ) (n : ℕ) :
    Ex (hist P n) (fun h => if h.length < n then 1 else 0) = 0 := by
  unfold Ex
  refine ENNReal.tsum_eq_zero.2 fun h => ?_
  by_cases hh : hist P n h = 0
  · simp [hh]
  · simp [hist_length P n h hh]

/-- `e^{αt₀} ≤ 2` for `α = (1 − 10⁻⁵)λ/2002` when `0 ≤ λ t₀ ≤ 1/1000`. -/
lemma exp_factor_le_two {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) (hsmall : lam * t ≤ 1 / 1000) :
    exp ((1 - 1 / 10 ^ 5) * (lam / 2002) * t) ≤ 2 := by
  have hx : (1 - 1 / 10 ^ 5) * (lam / 2002) * t ≤ log 2 := by
    have h1 : (1 - 1 / 10 ^ 5) * (lam / 2002) * t ≤ lam * t / 2002 := by
      have : 0 ≤ lam * t := mul_nonneg hlam.le ht
      have e : (1 - 1 / 10 ^ 5) * (lam / 2002) * t = (1 - 1 / 10 ^ 5) * (lam * t / 2002) := by ring
      rw [e]
      have : 0 ≤ lam * t / 2002 := by positivity
      nlinarith
    have h2 := Real.log_two_gt_d9
    have h3 : lam * t / 2002 ≤ 1 / 1000 / 2002 := by
      exact div_le_div_of_nonneg_right hsmall (by norm_num)
    linarith
  calc exp ((1 - 1 / 10 ^ 5) * (lam / 2002) * t) ≤ exp (log 2) := exp_le_exp.2 hx
    _ = 2 := exp_log (by norm_num)

/-- The side condition `hε` of `markov_15` for the mesh `δ = 1/(1024K+1)`. -/
lemma eps_cond {K : ℕ} (hK : 1000 ≤ K) {lam tM δ : ℝ} (hlam : 0 < lam) (htM0 : 0 ≤ tM)
    (htM : tM ≤ 2004 / 1000 * K / lam) (hδ : δ = 1 / (1024 * K + 1)) :
    2 * δ * (1 + (1 - 1 / 10 ^ 5) * (lam / 2002) * tM) ≤ 1 / 10 ^ 5 := by
  have hK' : (1000 : ℝ) ≤ K := by exact_mod_cast hK
  have hlt : lam * tM ≤ 2004 / 1000 * K := by
    have := mul_le_mul_of_nonneg_left htM hlam.le
    rwa [mul_div_cancel₀ _ hlam.ne'] at this
  have hlt0 : 0 ≤ lam * tM := mul_nonneg hlam.le htM0
  have hA : (1 - 1 / 10 ^ 5) * (lam / 2002) * tM ≤ (K : ℝ) / 999 := by
    have e : (1 - 1 / 10 ^ 5) * (lam / 2002) * tM = (1 - 1 / 10 ^ 5) * (lam * tM) / 2002 := by
      ring
    rw [e, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hA0 : 0 ≤ (1 - 1 / 10 ^ 5) * (lam / 2002) * tM := by
    have : 0 ≤ lam / 2002 * tM := by positivity
    nlinarith
  subst hδ
  have hden : (0 : ℝ) < 1024 * K + 1 := by positivity
  calc 2 * (1 / (1024 * (K : ℝ) + 1)) * (1 + (1 - 1 / 10 ^ 5) * (lam / 2002) * tM)
      ≤ 2 * (1 / (1024 * (K : ℝ) + 1)) * (1 + K / 999) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (1 + K / 999) / (1024 * K + 1) := by ring
    _ ≤ 1 / 10 ^ 5 := by
        rw [div_le_div_iff₀ hden (by norm_num)]
        nlinarith

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- The stopping failure: the history is too short, or the last partition still has more than
`qc + 1` components. -/
def StopEv (G : Multigraph V E) (K : ℕ) (S : Schedule E) (n : ℕ) (qc : ℝ) (h : List ℕ) : Prop :=
  h.length < n ∨ qc ≤ (cnt G (stOf G K S h) (K - 1) : ℝ) - 1

/-- **The stopping error (15) for `StopEv`.** -/
theorem stop_bound {G : Multigraph V E} {K : ℕ} (S : Schedule E) (hK : 1 ≤ K) [Nonempty V]
    {M : ℕ} {δ qc R : ℝ} (hlam : 0 < G.minCut)
    (hδ : 0 ≤ δ) (ht0 : 0 ≤ S.t 0) (hmono : ∀ i, S.t i ≤ S.t (i + 1))
    (hmesh : ∀ i, S.t (i + 1) - S.t i ≤ δ * S.t (i + 1))
    (hlo : ∀ a i, (1 - δ) * G.cap a * S.t i ≤ cumMean S a (i + 1))
    (hhi : ∀ a i, cumMean S a (i + 1) ≤ G.cap a * S.t i)
    (hε : 2 * δ * (1 + (1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t M) ≤ 1 / 10 ^ 5)
    (hT : 2002 / 1000 * K / G.minCut ≤ S.t M) (hR : 0 < R)
    (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) :
    Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
        (fun h => if StopEv G K S ((M + 1) * Fintype.card E) qc h then 1 else 0) ≤
      ENNReal.ofReal (2002 * R * exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) *
        exp (-(K / 3000000))) := by
  set n := (M + 1) * Fintype.card E
  have hpt : ∀ h, (if StopEv G K S n qc h then (1 : ℝ≥0∞) else 0) ≤
      (if h.length < n then 1 else 0) +
        (if qc ≤ (cnt G (stOf G K S h) (K - 1) : ℝ) - 1 then 1 else 0) := by
    intro h
    unfold StopEv
    by_cases h1 : h.length < n
    · simp [h1]
    · by_cases h2 : qc ≤ (cnt G (stOf G K S h) (K - 1) : ℝ) - 1
      · simp [h1, h2]
      · simp [h1, h2]
  refine (Ex_mono _ hpt).trans ?_
  rw [Ex_add, Ex_short, zero_add]
  exact markov_15 (G := G) S hK hlam hδ ht0 hmono hmesh hlo hhi hε hT hR hq

/-- **Conditional success of one step (minimum-cut guarantee), as a real number.** The selected
boundary is the horizon `M`; `q h i` is the probability that the predecessor's lifted tree
`selF ∪ T` crosses the fixed minimum cut `C` at most twice. -/
theorem step_closure_cond {G : Multigraph V E} {K : ℕ} {S : Schedule E} [Nonempty V]
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (P : PredKernel G S p)
    {C : Finset V} (hC : G.IsMinCut C) (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB S a h ≤ 3 * K)
    {M : ℕ} (hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M)
    (hThi : S.t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000) :
    p / 200 - p / 10000 ≤
      (Ex (hist (slotLawS S) ((M + 1) * Fintype.card E)) (fun h => ENNReal.ofReal
        ((∑ i : Fin K, (P.law h M i).μ.real
          {T | ((selF G S h M i ∪ T) ∩ G.boundary C).card ≤ 2}) / K))).toReal := by
  have hK1 : 1 ≤ K := by omega
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hM0 : 0 ≤ S.t M := le_trans (by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    positivity) hTlo
  have hε := eps_cond hKn hlam hM0 hThi hδ
  set E0 := exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) with hE0def
  have hE0 : 0 ≤ E0 := (exp_pos _).le
  have hE0' : E0 ≤ 2 := exp_factor_le_two hlam ht0 ht0small
  have hstop := stop_bound (G := G) (K := K) S hK1 hlam hδ0 ht0 hmono hmesh hlo hhi hε hTlo
    (by linarith) hq
  -- the closure's `hsum` from Lemma 9.8 and the budget
  have hsum := (cut_fail_le hK1 hR hE0 hE0' (Es := ENNReal.ofReal
    (2002 * R * E0 * exp (-(K / 3000000)))) le_rfl).trans (ENNReal.ofReal_le_ofReal hbudget)
  have hcut : ∑ a ∈ univ.filter (G.Crosses C), G.cap a ≤ G.minCut := by
    have := hC.2
    unfold Multigraph.cutCap Multigraph.capOf Multigraph.boundary at this
    rw [this]
  have hstopdef : ∀ h, ¬StopEv G K S ((M + 1) * Fintype.card E) qc h →
      ((fun _ : List ℕ => M) h + 1) * Fintype.card E ≤ h.length ∧
        S.t ((fun _ : List ℕ => M) h) ≤ 2004 / 1000 * K / G.minCut := by
    intro h hh
    unfold StopEv at hh
    push Not at hh
    exact ⟨hh.1, hThi⟩
  have hmain := cut_closure G K S C hKn hδ hlam hcut htrees hlo hhi hmesh ht0 hmono ht0small hv
    ((M + 1) * Fintype.card E) (fun _ => M) (StopEv G K S ((M + 1) * Fintype.card E) qc)
    hstopdef hstop hp hp1 hsum
    (fun h i => (P.law h M i).μ.real {T | ((selF G S h M i ∪ T) ∩ G.boundary C).card ≤ 2})
    (fun _ _ => measureReal_nonneg)
    (cut_hgood hp1 P hC htrees (fun _ => M))
  refine le_toReal_of_ofReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top
    (Ex_le_one _ fun h => ?_)) hmain
  apply ENNReal.ofReal_le_one.2
  have hKpos : (0 : ℝ) < K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    linarith
  rw [div_le_one hKpos]
  calc ∑ i : Fin K, (P.law h M i).μ.real {T | ((selF G S h M i ∪ T) ∩ G.boundary C).card ≤ 2}
      ≤ ∑ _i : Fin K, (1 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        have := (P.law h M i).isProb
        exact measureReal_le_one
    _ = K := by simp

/-- **One closure step (Theorem 9.9, minimum-cut guarantee, slot form).** Given the predecessor
kernel with guarantee `p`, the schedule conditions, the budget `(23) ≤ p/10000`, and the outer
quantities (avoidance `≥ .998`, cap failure `≤ p/10000`, and the composition of the conditional
success `sc` over initial-tree histories into the next level's success `g'`), the next level's
success exceeds `p/1000`. -/
theorem step_closure {G : Multigraph V E} {K : ℕ} {S : Schedule E} [Nonempty V]
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (P : PredKernel G S p)
    {C : Finset V} (hC : G.IsMinCut C) (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB S a h ≤ 3 * K)
    {M : ℕ} (hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M)
    (hThi : S.t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {avoid cap g' : ℝ} (havoid : 998 / 1000 ≤ avoid) (hcap : cap ≤ p / 10000)
    (hsucc : avoid * (Ex (hist (slotLawS S) ((M + 1) * Fintype.card E)) (fun h => ENNReal.ofReal
        ((∑ i : Fin K, (P.law h M i).μ.real
          {T | ((selF G S h M i ∪ T) ∩ G.boundary C).card ≤ 2}) / K))).toReal - cap ≤ g') :
    p / 1000 < g' := by
  have hsc := step_closure_cond hp.le hp1 P hC htrees hKn hδ hlam hlo hhi hmesh ht0 hmono
    ht0small hv hTlo hThi hR hq hbudget
  have := theorem_9_9_total hp havoid hsc hcap
  linarith

/-- **The budget along the chain.** With the constant `C` of `depth_fail`, at depth `r < s` with
`R = L_{s−r}(v)⁴` and `K = C(s+1+L_{s−r+1}(v))`, the budget hypothesis of `step_closure` holds for
every `p ≥ targetProb r`. -/
theorem step_budget :
    ∃ C : ℕ, 1000 ≤ C ∧ ∀ (s r v : ℕ), r < s → ∀ p : ℝ, targetProb r ≤ p →
      4010 * (((iterLog (s - r) v : ℝ) ^ 4) + 1) *
          ((C * (s + 1 + iterLog (s - r + 1) v) : ℕ) : ℝ) *
          exp (-(Section09.a₀ * ((C * (s + 1 + iterLog (s - r + 1) v) : ℕ) : ℝ))) ≤
        p / 10000 := by
  obtain ⟨C, hC, hd⟩ := depth_fail
  exact ⟨C, hC, fun s r v hrs p hp => (hd s r v hrs).trans (by linarith)⟩

end

end ExactMinCut.Section10

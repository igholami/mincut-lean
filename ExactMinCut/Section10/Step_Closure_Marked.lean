import Mathlib
import ExactMinCut.Section10.Step_Closure
import ExactMinCut.Section09.InitialTreeAvoidance

/-!
# One closure step for the marked-set guarantees, the combined step, and avoidance (12)

Paper reference: §9.6, Theorem 9.9 and its proof, for the first two guarantees (a marked set of
capacity `≤ .49λ` is avoided; a marked set of capacity `≤ .74λ` is met at most once), and the
avoidance display (12) of the §9 introduction.

This file is the companion of `Step_Closure.lean` (which handles the minimum-cut guarantee). It
composes `marked49_closure` / `marked74_closure` with `marked49_hgood` / `marked74_hgood`,
`stop_bound` (the stopping error (15) via `markov_15`) and `marked49_fail_le` /
`marked74_fail_le` (Lemma 9.8's collection).

* `step_closure_49_cond`, `step_closure_74_cond`: the conditional success `≥ p/200 − p/10000`
  (as a real number) for the predecessor kernel's lifted trees.
* `step_closure_49`, `step_closure_74`: with avoidance `≥ .998`, cap failure `≤ p/10000` and the
  affine composition over initial-tree histories, the next level's success exceeds `p/1000`.
* `step_closure_all`: the combined step: from one predecessor kernel with common guarantee `p`,
  the next level's success exceeds `p/1000` for every minimum cut, every marked set of capacity
  `≤ .49λ` and every marked set of capacity `≤ .74λ` (each with its own outer quantities).
* `avoid_of_eq_12`: the avoidance probability of (12), read as a real number, is at least `.998`
  on the priority space `jointLaw` (complement of the event of `eq_12`, by subadditivity; no
  measurability is needed).

**Modelling hypothesis for avoidance.** `eq_12` lives on the priority/representative space
`jointLaw`, while the slot closures are conditional on one fixed initial-tree history (a fixed
schedule `S` whose `S.trees` avoid the target). The link used here is the one the paper uses: the
outer success is the affine composition `avoid · sc − cap ≤ g'` (`hsucc`) where `avoid` is the
`jointLaw` probability that no marked initial-tree representative appears by `T_max`, and on that
event the schedule's initial trees avoid the target (`htB`/`htrees`, assumed for the schedule
being conditioned on). `avoid_of_eq_12` discharges `havoid` for that choice of `avoid`. The
identification of the slot schedule's initial trees with the representatives drawn under
`jointLaw` (and the integration of the conditional bound over initial-tree histories, which
`hsucc` stands for) is not formalized.

**What is not done.** The next level is stated as three real success bounds, not as a `TreeLaw`
with `HasCommonGuarantee`: building the mixture law of the composed procedure (outer slot process,
uniform index, predecessor kernel, lift) as one measure on `Finset E` is not formalized.
-/

namespace ExactMinCut.Section10

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Probability Real MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- Averages of probabilities lie in `[0,1]`, so the expectation is finite. -/
lemma Ex_avg_ne_top {K : ℕ} (hK1 : 1 ≤ K) (μ : PMF (List ℕ)) (f : List ℕ → Fin K → ℝ)
    (hf1 : ∀ h i, f h i ≤ 1) :
    Ex μ (fun h => ENNReal.ofReal ((∑ i, f h i) / K)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (Ex_le_one _ fun h => ?_)
  apply ENNReal.ofReal_le_one.2
  have hKpos : (0 : ℝ) < K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    linarith
  rw [div_le_one hKpos]
  calc ∑ i, f h i ≤ ∑ _i : Fin K, (1 : ℝ) := sum_le_sum fun i _ => hf1 h i
    _ = K := by simp

/-- **Conditional success of one step (marked set `≤ .49λ`), as a real number.** -/
theorem step_closure_49_cond {G : Multigraph V E} {K : ℕ} {S : Schedule E} [Nonempty V]
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (P : PredKernel G S p)
    {B : Finset E} (hBcap : ∑ b ∈ B, G.cap b ≤ 49 / 100 * G.minCut)
    (htB : ∀ b, ∀ e ∈ S.trees b, e ∉ B)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K)
    {M : ℕ} (hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M)
    (hThi : S.t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000) :
    p / 200 - p / 10000 ≤
      (Ex (hist (slotLawS S) ((M + 1) * Fintype.card E)) (fun h => ENNReal.ofReal
        ((∑ i : Fin K, (P.law h M i).μ.real
          {T | Disjoint (selF G S h M i ∪ T) B}) / K))).toReal := by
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
  have hsum := (marked49_fail_le hK1 hR hE0 hE0' (Es := ENNReal.ofReal
    (2002 * R * E0 * exp (-(K / 3000000)))) le_rfl).trans (ENNReal.ofReal_le_ofReal hbudget)
  have hstopdef : ∀ h, ¬StopEv G K S ((M + 1) * Fintype.card E) qc h →
      ((fun _ : List ℕ => M) h + 1) * Fintype.card E ≤ h.length ∧
        S.t ((fun _ : List ℕ => M) h) ≤ 2004 / 1000 * K / G.minCut := by
    intro h hh
    unfold StopEv at hh
    push Not at hh
    exact ⟨hh.1, hThi⟩
  have hKr : (1000 : ℝ) ≤ K := by exact_mod_cast hKn
  have hmain := marked49_closure G K S B hlam hKr hBcap hhi hv
    ((M + 1) * Fintype.card E) (fun _ => M) (StopEv G K S ((M + 1) * Fintype.card E) qc)
    hstopdef hstop hp hp1 hsum
    (fun h i => (P.law h M i).μ.real {T | Disjoint (selF G S h M i ∪ T) B})
    (fun _ _ => measureReal_nonneg)
    (marked49_hgood hp1 P hBcap htB (fun _ => M))
  refine le_toReal_of_ofReal_le (Ex_avg_ne_top hK1 _ _
    (fun h i => ?_)) hmain
  have := (P.law h M i).isProb
  exact measureReal_le_one

/-- **Conditional success of one step (marked set `≤ .74λ`), as a real number.** -/
theorem step_closure_74_cond {G : Multigraph V E} {K : ℕ} {S : Schedule E} [Nonempty V]
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (P : PredKernel G S p)
    {B : Finset E} (hBcap : ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut)
    (htB : ∀ b, ∀ e ∈ S.trees b, e ∉ B)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K)
    {M : ℕ} (hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M)
    (hThi : S.t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000) :
    p / 200 - p / 10000 ≤
      (Ex (hist (slotLawS S) ((M + 1) * Fintype.card E)) (fun h => ENNReal.ofReal
        ((∑ i : Fin K, (P.law h M i).μ.real
          {T | ((selF G S h M i ∪ T) ∩ B).card ≤ 1}) / K))).toReal := by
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
  have hsum := (marked74_fail_le hK1 hR hE0 hE0' (Es := ENNReal.ofReal
    (2002 * R * E0 * exp (-(K / 3000000)))) le_rfl).trans (ENNReal.ofReal_le_ofReal hbudget)
  have hstopdef : ∀ h, ¬StopEv G K S ((M + 1) * Fintype.card E) qc h →
      ((fun _ : List ℕ => M) h + 1) * Fintype.card E ≤ h.length ∧
        S.t ((fun _ : List ℕ => M) h) ≤ 2004 / 1000 * K / G.minCut := by
    intro h hh
    unfold StopEv at hh
    push Not at hh
    exact ⟨hh.1, hThi⟩
  have hmain := marked74_closure G K S B hlam hKn hδ hBcap hlo hhi hv
    ((M + 1) * Fintype.card E) (fun _ => M) (StopEv G K S ((M + 1) * Fintype.card E) qc)
    hstopdef hstop hp hp1 hsum
    (fun h i => (P.law h M i).μ.real {T | ((selF G S h M i ∪ T) ∩ B).card ≤ 1})
    (fun _ _ => measureReal_nonneg)
    (marked74_hgood hp1 P hBcap htB (fun _ => M))
  refine le_toReal_of_ofReal_le (Ex_avg_ne_top hK1 _ _
    (fun h i => ?_)) hmain
  have := (P.law h M i).isProb
  exact measureReal_le_one

/-- **One closure step (Theorem 9.9, marked set `≤ .49λ`, slot form).** -/
theorem step_closure_49 {G : Multigraph V E} {K : ℕ} {S : Schedule E} [Nonempty V]
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (P : PredKernel G S p)
    {B : Finset E} (hBcap : ∑ b ∈ B, G.cap b ≤ 49 / 100 * G.minCut)
    (htB : ∀ b, ∀ e ∈ S.trees b, e ∉ B)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K)
    {M : ℕ} (hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M)
    (hThi : S.t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {avoid cap g' : ℝ} (havoid : 998 / 1000 ≤ avoid) (hcap : cap ≤ p / 10000)
    (hsucc : avoid * (Ex (hist (slotLawS S) ((M + 1) * Fintype.card E)) (fun h => ENNReal.ofReal
        ((∑ i : Fin K, (P.law h M i).μ.real
          {T | Disjoint (selF G S h M i ∪ T) B}) / K))).toReal - cap ≤ g') :
    p / 1000 < g' := by
  have hsc := step_closure_49_cond hp.le hp1 P hBcap htB hKn hδ hlam hlo hhi hmesh ht0 hmono
    ht0small hv hTlo hThi hR hq hbudget
  have := theorem_9_9_total hp havoid hsc hcap
  linarith

/-- **One closure step (Theorem 9.9, marked set `≤ .74λ`, slot form).** -/
theorem step_closure_74 {G : Multigraph V E} {K : ℕ} {S : Schedule E} [Nonempty V]
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (P : PredKernel G S p)
    {B : Finset E} (hBcap : ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut)
    (htB : ∀ b, ∀ e ∈ S.trees b, e ∉ B)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K)
    {M : ℕ} (hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M)
    (hThi : S.t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {avoid cap g' : ℝ} (havoid : 998 / 1000 ≤ avoid) (hcap : cap ≤ p / 10000)
    (hsucc : avoid * (Ex (hist (slotLawS S) ((M + 1) * Fintype.card E)) (fun h => ENNReal.ofReal
        ((∑ i : Fin K, (P.law h M i).μ.real
          {T | ((selF G S h M i ∪ T) ∩ B).card ≤ 1}) / K))).toReal - cap ≤ g') :
    p / 1000 < g' := by
  have hsc := step_closure_74_cond hp.le hp1 P hBcap htB hKn hδ hlam hlo hhi hmesh ht0 hmono
    ht0small hv hTlo hThi hR hq hbudget
  have := theorem_9_9_total hp havoid hsc hcap
  linarith

/-- **The combined step.** One predecessor kernel with common guarantee `p` (all three
guarantees on every selected quotient) gives, at the next level, success `> p/1000` for every
minimum cut, every marked set of capacity `≤ .49λ` and every marked set of capacity `≤ .74λ`.
The schedule conditions are shared; the crossing-mean budget, the initial-tree conditioning and
the outer quantities (avoidance, cap failure, composition into the next level's success `g'`) are
supplied per target. -/
theorem step_closure_all {G : Multigraph V E} {K : ℕ} {S : Schedule E} [Nonempty V]
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (P : PredKernel G S p)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    {M : ℕ} (hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M)
    (hThi : S.t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    (avoid cap g' : Finset E → ℝ) (avoidC capC gC : Finset V → ℝ) :
    -- marked set `≤ .49λ`
    (∀ B : Finset E, ∑ b ∈ B, G.cap b ≤ 49 / 100 * G.minCut →
      (∀ b, ∀ e ∈ S.trees b, e ∉ B) → (∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K) →
      998 / 1000 ≤ avoid B → cap B ≤ p / 10000 →
      avoid B * (Ex (hist (slotLawS S) ((M + 1) * Fintype.card E)) (fun h => ENNReal.ofReal
        ((∑ i : Fin K, (P.law h M i).μ.real
          {T | Disjoint (selF G S h M i ∪ T) B}) / K))).toReal - cap B ≤ g' B →
      p / 1000 < g' B) ∧
    -- marked set `≤ .74λ`
    (∀ B : Finset E, ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut →
      (∀ b, ∀ e ∈ S.trees b, e ∉ B) → (∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K) →
      998 / 1000 ≤ avoid B → cap B ≤ p / 10000 →
      avoid B * (Ex (hist (slotLawS S) ((M + 1) * Fintype.card E)) (fun h => ENNReal.ofReal
        ((∑ i : Fin K, (P.law h M i).μ.real
          {T | ((selF G S h M i ∪ T) ∩ B).card ≤ 1}) / K))).toReal - cap B ≤ g' B →
      p / 1000 < g' B) ∧
    -- minimum cut
    (∀ C : Finset V, G.IsMinCut C →
      (∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e) →
      (∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB S a h ≤ 3 * K) →
      998 / 1000 ≤ avoidC C → capC C ≤ p / 10000 →
      avoidC C * (Ex (hist (slotLawS S) ((M + 1) * Fintype.card E)) (fun h => ENNReal.ofReal
        ((∑ i : Fin K, (P.law h M i).μ.real
          {T | ((selF G S h M i ∪ T) ∩ G.boundary C).card ≤ 2}) / K))).toReal - capC C ≤ gC C →
      p / 1000 < gC C) := by
  refine ⟨fun B hB htB hv ha hc hs => ?_, fun B hB htB hv ha hc hs => ?_,
    fun C hC htr hv ha hc hs => ?_⟩
  · exact step_closure_49 hp hp1 P hB htB hKn hδ hlam hlo hhi hmesh ht0 hmono ht0small hv hTlo
      hThi hR hq hbudget ha hc hs
  · exact step_closure_74 hp hp1 P hB htB hKn hδ hlam hlo hhi hmesh ht0 hmono ht0small hv hTlo
      hThi hR hq hbudget ha hc hs
  · exact step_closure hp hp1 P hC htr hKn hδ hlam hlo hhi hmesh ht0 hmono ht0small hv hTlo
      hThi hR hq hbudget ha hc hs

/-! ### Avoidance (12) as a real probability -/

section Avoid

open ExactMinCut.Section07

variable {E' α : Type*} [Fintype E'] [DecidableEq E'] [Fintype α] [DecidableEq α]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]
variable {pr : α → E'} {co : α → ℝ}

/-- In a probability space, `P[Aᶜ] ≥ 1 − P[A]` without measurability (subadditivity). -/
lemma one_sub_le_real_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) : 1 - μ.real A ≤ μ.real Aᶜ := by
  have h := measureReal_union_le (μ := μ) A Aᶜ
  rw [Set.union_compl_self, probReal_univ] at h
  linarith

/-- **Avoidance (12), real form.** The `jointLaw` probability that no marked initial-tree
representative appears by `T_max = 2.004K/λ` (priority threshold `1024λ/2.004`) is at least
`.998`. This is the `havoid` input of the closure steps for `avoid` chosen as this probability. -/
theorem avoid_of_eq_12 (hco : ∀ a, 0 < co a) (hne : ∀ e, ∃ a, pr a = e) (B : Finset α)
    {lam : ℝ} (hlam : 0 < lam) (hB : ∑ b ∈ B, co b ≤ lam) :
    998 / 1000 ≤ (jointLaw hco hne).real {ω | ∃ e, ω.2 e ∈ B ∧
        ENNReal.ofReal (1024 * lam / (2004 / 1000)) ≤ kappa (pairCap pr co) ω.1 e}ᶜ := by
  have hprob : IsProbabilityMeasure (jointLaw hco hne) := by
    unfold jointLaw; infer_instance
  set A := {ω : (E' → ℕ) × (E' → α) | ∃ e, ω.2 e ∈ B ∧
        ENNReal.ofReal (1024 * lam / (2004 / 1000)) ≤ kappa (pairCap pr co) ω.1 e}
  have h12 := (eq_12 hco hne B hlam hB).2
  have hA : (jointLaw hco hne).real A ≤ 2 / 1000 := by
    unfold Measure.real
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) h12.le
  have := one_sub_le_real_compl (jointLaw hco hne) A
  linarith

end Avoid

end

end ExactMinCut.Section10

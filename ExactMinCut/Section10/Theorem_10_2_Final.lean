import Mathlib
import ExactMinCut.Section10.Theorem_10_1
import ExactMinCut.Section05.SharedStream
import ExactMinCut.Section06.Base_Distribution3

/-!
# Theorem 10.2 with Theorem 5.1 as the trial

Paper reference: §10, Theorem 10.2: "Run `B = 4000·1000^s` independent trials; each draws a tree
from the final distribution and runs Algorithm 1 on it. Return the least value found."

`Theorem_10_1.theorem_10_2` takes the per-tree success as an abstract function `f`. This file
supplies it from Algorithm 1 and models the independent trials.

**(1) Rooting a spanning edge set.** `rootOf G F hF r` turns any spanning edge set `F` (every two
vertices joined by `F`) and a root `r` into a `RootedTree`: the depth of `x` is the least number of
`F`-steps from `r` to `x` (`dep`), and the parent of `x ≠ r` is an `F`-neighbour one step closer
(`par`). Each tree edge `v — parent v` is realised by an edge `edgeOf v ∈ F` with exactly these
ends; `edgeOf` is injective (`edgeOf_injective`, by depths), and crosses `S` exactly when `v` does
(`crosses_edgeOf`). Hence `card_treeBoundary_le`: the rooted tree crosses `S` at most as often as
`F` does; in particular a spanning tree crossing a minimum cut at most twice gives a rooted tree
that two-respects it.

**(2) The per-tree success.** For a tree `T` the trial runs Algorithm 1
(`Section05.output`) on the rooted version of `T` (of `univ` if `T` does not span, a null event
under a tree law): `outT T ω`. `succ T = P_coins[outT T = λ] ∈ [0,1]`, and `succ T > 1/10` whenever
`T` is a spanning tree crossing a minimum cut at most twice (`succ_gt`, from
`Section05.theorem_5_1`). Every `outT T ω` is a genuine cut capacity (`outT_isCut`), so `≥ λ`.

**(3) Independent trials.** One trial lives on `Finset E × (E → ℕ → Bool)` with law
`trialμ = Lw.μ ⊗ coinSpace E`; its success probability is `∫ succ dLw` (`trial_success`, Fubini
via `Measure.prod_apply`, measurability of Algorithm 1's output from `measurable_outputVec`).
`B` trials are `Measure.pi` of `B` copies. `theorem_10_2_final`:
* soundness: the returned least value is always a cut capacity `≥ λ`;
* all `B` trials fail with probability exactly `(1 − q)^B`, `q = ∫ succ dLw ≥ targetProb s / 10`;
* hence `P[returned value = λ] = 1 − (1 − q)^B > 5/6`, and with an abort probability `≤ 1/6`
  the overall success exceeds `2/3`.

The tree law `Lw` with common guarantee `targetProb s` is an input (Theorem 10.1 produces it under
the hypotheses listed in `Theorem_10_1.lean`); the abort probability enters as a number, as in
`theorem_10_amplify`.
-/

namespace ExactMinCut.Section10

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08
open scoped ENNReal

noncomputable section

/-! ## (1) Rooting a spanning edge set -/

section Rooting

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E) (F : Finset E)

/-- One `F`-step from `a` to `b`. -/
def Adj (a b : V) : Prop := ∃ e ∈ F, G.ends e = (a, b) ∨ G.ends e = (b, a)

/-- `x` is reachable from `r` in exactly `k` `F`-steps. -/
def Reach (r : V) : ℕ → V → Prop
  | 0, x => x = r
  | k + 1, x => ∃ y, Reach r k y ∧ Adj G F y x

variable {G F}

lemma reach_of_joined {r x : V} (h : G.Joined F r x) : ∃ k, Reach G F r k x := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail b c _ hab ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, (⟨b, hk, hab⟩ : ∃ y, Reach G F r k y ∧ Adj G F y c)⟩

variable (hF : G.Spans F) (r : V)
include hF

/-- The depth: least number of `F`-steps from the root. -/
def dep (x : V) : ℕ := Nat.find (reach_of_joined (hF r x))

lemma dep_spec (x : V) : Reach G F r (dep hF r x) x := Nat.find_spec (reach_of_joined (hF r x))

lemma dep_le {x : V} {k : ℕ} (h : Reach G F r k x) : dep hF r x ≤ k := Nat.find_min' _ h

lemma dep_eq_zero {x : V} : dep hF r x = 0 ↔ x = r := by
  constructor
  · intro h; have := dep_spec hF r x; rw [h] at this; exact this
  · intro hx; exact Nat.le_zero.1 (dep_le hF r (k := 0) hx)

lemma exists_par {x : V} (hx : x ≠ r) : ∃ y, dep hF r y + 1 = dep hF r x ∧ Adj G F y x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => hx ((dep_eq_zero hF r).1 h))
  have hs := dep_spec hF r x
  rw [hk] at hs
  obtain ⟨y, hy, hadj⟩ := hs
  have h1 := dep_le hF r hy
  have h2 : dep hF r x ≤ dep hF r y + 1 := dep_le hF r (k := dep hF r y + 1)
    (⟨y, dep_spec hF r y, hadj⟩ : ∃ z, Reach G F r (dep hF r y) z ∧ Adj G F z x)
  exact ⟨y, by omega, hadj⟩

/-- The parent: an `F`-neighbour one step closer to the root. -/
def par (x : V) : V := if hx : x = r then r else Classical.choose (exists_par hF r hx)

lemma par_spec {x : V} (hx : x ≠ r) :
    dep hF r (par hF r x) + 1 = dep hF r x ∧ Adj G F (par hF r x) x := by
  unfold par; rw [dite_eq_right_of_eq_false (eq_false hx)]; exact Classical.choose_spec (exists_par hF r hx)

/-- **The rooted version of a spanning edge set.** -/
def rootOf : RootedTree V where
  root := r
  parent := par hF r
  depth := dep hF r
  parent_root := by unfold par; rw [dite_eq_left_of_eq_true (eq_true rfl)]
  depth_parent := fun v hv => (par_spec hF r hv).1

@[simp] lemma rootOf_root : (rootOf hF r).root = r := rfl
@[simp] lemma rootOf_parent : (rootOf hF r).parent = par hF r := rfl

/-- The edge of `F` realising the tree edge `v — parent v`. -/
def edgeOf (v : (rootOf hF r).TEdge) : E := Classical.choose (par_spec hF r v.2).2

lemma edgeOf_spec (v : (rootOf hF r).TEdge) :
    edgeOf hF r v ∈ F ∧ (G.ends (edgeOf hF r v) = (par hF r v.1, v.1) ∨
      G.ends (edgeOf hF r v) = (v.1, par hF r v.1)) :=
  Classical.choose_spec (par_spec hF r v.2).2

lemma edgeOf_injective : Function.Injective (edgeOf hF r) := by
  intro v w h
  have hv := (edgeOf_spec hF r v).2
  have hw := (edgeOf_spec hF r w).2
  rw [h] at hv
  have dv := (par_spec hF r v.2).1
  have dw := (par_spec hF r w.2).1
  apply Subtype.ext
  rcases hv with hv | hv <;> rcases hw with hw | hw <;> rw [hv] at hw <;>
    simp only [Prod.mk.injEq] at hw
  · exact hw.2
  · exfalso
    have e1 := congrArg (dep hF r) hw.1
    have e2 := congrArg (dep hF r) hw.2
    omega
  · exfalso
    have e1 := congrArg (dep hF r) hw.1
    have e2 := congrArg (dep hF r) hw.2
    omega
  · exact hw.1

lemma crosses_edgeOf (S : Finset V) (v : (rootOf hF r).TEdge) :
    G.Crosses S (edgeOf hF r v) ↔ ¬(v.1 ∈ S ↔ par hF r v.1 ∈ S) := by
  unfold Multigraph.Crosses
  rcases (edgeOf_spec hF r v).2 with h | h <;> (rw [h, ne_eq, eq_iff_iff]; try tauto)

/-- **The rooted tree crosses `S` at most as often as `F` does.** -/
theorem card_treeBoundary_le (S : Finset V) :
    (treeBoundary (rootOf hF r) S).card ≤ (F ∩ G.boundary S).card := by
  rw [← card_image_of_injective _ (edgeOf_injective hF r)]
  apply card_le_card
  intro a ha
  obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
  rw [mem_treeBoundary] at hv
  refine mem_inter.2 ⟨(edgeOf_spec hF r v).1, ?_⟩
  simp only [Multigraph.boundary, mem_filter, mem_univ, true_and]
  exact (crosses_edgeOf hF r S v).2 hv

end Rooting

/-! ## (2) The per-tree success: Algorithm 1 on the rooted tree -/

section Trial

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E) (hconn : G.Spans univ) (r : V) (hV : 1 < Fintype.card V)

/-- The edge set the trial roots: `T` itself if it spans, otherwise all edges. -/
def spanOf (T : Finset E) : Finset E := if G.Spans T then T else univ

include hconn in
lemma spanOf_spans (T : Finset E) : G.Spans (spanOf G T) := by
  unfold spanOf
  split_ifs with h
  · exact h
  · exact hconn

/-- The rooted tree on which a trial with tree `T` runs Algorithm 1. -/
def rt (T : Finset E) : RootedTree V := rootOf (spanOf_spans G hconn T) r

include hV in
lemma rt_ne (T : Finset E) : (univ : Finset (rt G hconn r T).TEdge).Nonempty := by
  obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card hV r
  exact ⟨⟨v, hv⟩, mem_univ _⟩

/-- **One trial's output**: Algorithm 1 (`Section05.output`) on the rooted version of `T`. -/
def outT (T : Finset E) (ω : E → ℕ → Bool) : ℝ :=
  Section05.output G (rt G hconn r T) (rt_ne G hconn r hV T) ω

/-- **The per-tree success**: the probability over the coins that the trial returns `λ`. -/
def succ (T : Finset E) : ℝ :=
  (Section05.coinSpace E {ω | outT G hconn r hV T ω = G.minCut}).toReal

lemma succ_nonneg (T : Finset E) : 0 ≤ succ G hconn r hV T := ENNReal.toReal_nonneg

lemma succ_le_one (T : Finset E) : succ G hconn r hV T ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top
    (prob_le_one (μ := Section05.coinSpace E) (s := {ω | outT G hconn r hV T ω = G.minCut}))
  rw [ENNReal.toReal_one] at this
  exact this

/-- Every trial output is a genuine cut capacity. -/
lemma outT_isCut (T : Finset E) (ω : E → ℕ → Bool) :
    ∃ S, Multigraph.IsCut S ∧ G.cutCap S = outT G hconn r hV T ω :=
  Section05.output_isCut _ ω

lemma minCut_le_outT (T : Finset E) (ω : E → ℕ → Bool) : G.minCut ≤ outT G hconn r hV T ω :=
  Section05.minCut_le_output _ ω

/-- **Theorem 5.1 for the trial.** A spanning tree crossing a minimum cut at most twice succeeds
with probability greater than `1/10`. -/
theorem succ_gt {T : Finset E} (hT : G.IsSpanningTree T) (hpos : 0 < G.minCut) {S : Finset V}
    (hS : G.IsMinCut S) (hB : (T ∩ G.boundary S).card ≤ 2) : 1 / 10 < succ G hconn r hV T := by
  have hspan : spanOf G T = T := ite_eq_left_iff.2 fun h => absurd hT.1 h
  have h2 : (spanOf G T ∩ G.boundary S).card ≤ 2 := by rw [hspan]; exact hB
  have hB' : (treeBoundary (rt G hconn r T) S).card ≤ 2 :=
    (card_treeBoundary_le (spanOf_spans G hconn T) r S).trans h2
  have h := Section05.theorem_5_1 (G := G) (T := rt G hconn r T) (rt_ne G hconn r hV T) hpos hS hB'
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (measure_ne_top _ _)).1 h

lemma measurable_outT (T : Finset E) : Measurable (outT G hconn r hV T) := by
  have : outT G hconn r hV T = fun ω => Section05.outputVec G (rt G hconn r T)
      (rt_ne G hconn r hV T) (Section05.coinVec (treePathSystem G (rt G hconn r T))
        (Section05.retained G (rt G hconn r T) (rt_ne G hconn r hV T)) ω) :=
    funext fun ω => Section05.output_eq_outputVec _ ω
  rw [this]
  exact (Section05.measurable_outputVec _).comp
    (Measurable.of_eval fun a => (Section05.measurable_coinPair _ _).comp (measurable_pi_apply a))

end Trial

/-! ## (3) Independent trials -/

section Trials

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E) (hconn : G.Spans univ) (r : V) (hV : 1 < Fintype.card V)

/-- The law of one trial: a tree from `Lw`, independent coins. -/
def trialμ (Lw : TreeLaw G) : Measure (Finset E × (E → ℕ → Bool)) :=
  Lw.μ.prod (Section05.coinSpace E)

instance (Lw : TreeLaw G) : IsProbabilityMeasure (trialμ G Lw) := by
  have := Lw.isProb; unfold trialμ; infer_instance

/-- One trial's output on its outcome. -/
def trialOut (p : Finset E × (E → ℕ → Bool)) : ℝ := outT G hconn r hV p.1 p.2

lemma measurable_trialOut : Measurable (trialOut G hconn r hV) :=
  measurable_from_prod_countable_right fun T => measurable_outT G hconn r hV T

lemma measurableSet_win : MeasurableSet {p | trialOut G hconn r hV p = G.minCut} :=
  measurable_trialOut G hconn r hV (measurableSet_singleton G.minCut)

/-- **One trial succeeds with probability `∫ succ dLw`** (Fubini). -/
theorem trial_success (Lw : TreeLaw G) :
    (trialμ G Lw).real {p | trialOut G hconn r hV p = G.minCut} =
      ∫ T, succ G hconn r hV T ∂Lw.μ := by
  have := Lw.isProb
  rw [measureReal_def, trialμ, Measure.prod_apply (measurableSet_win G hconn r hV)]
  have h : ∀ T, Section05.coinSpace E
      (Prod.mk T ⁻¹' {p | trialOut G hconn r hV p = G.minCut}) =
      ENNReal.ofReal (succ G hconn r hV T) := by
    intro T
    rw [succ, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ (succ_nonneg G hconn r hV)),
    ENNReal.toReal_ofReal (integral_nonneg (succ_nonneg G hconn r hV))]

/-- `B` independent trials. -/
def trials (Lw : TreeLaw G) (B : ℕ) : Measure (Fin B → Finset E × (E → ℕ → Bool)) :=
  Measure.pi fun _ => trialμ G Lw

instance (Lw : TreeLaw G) (B : ℕ) : IsProbabilityMeasure (trials G Lw B) := by
  unfold trials; infer_instance

/-- **The returned value**: the least output over the trials. -/
def minOut {B : ℕ} (hB : 0 < B) (ω : Fin B → Finset E × (E → ℕ → Bool)) : ℝ :=
  univ.inf' ⟨⟨0, hB⟩, mem_univ _⟩ fun i => trialOut G hconn r hV (ω i)

/-- **Soundness:** the returned value is a genuine cut capacity. -/
lemma minOut_isCut {B : ℕ} (hB : 0 < B) (ω : Fin B → Finset E × (E → ℕ → Bool)) :
    ∃ S, Multigraph.IsCut S ∧ G.cutCap S = minOut G hconn r hV hB ω := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (⟨⟨0, hB⟩, mem_univ _⟩ : (univ : Finset (Fin B)).Nonempty)
    fun i => trialOut G hconn r hV (ω i)
  rw [minOut, hi]
  exact outT_isCut G hconn r hV _ _

lemma minCut_le_minOut {B : ℕ} (hB : 0 < B) (ω : Fin B → Finset E × (E → ℕ → Bool)) :
    G.minCut ≤ minOut G hconn r hV hB ω :=
  le_inf' _ _ fun _ _ => minCut_le_outT G hconn r hV _ _

lemma minOut_eq_iff {B : ℕ} (hB : 0 < B) (ω : Fin B → Finset E × (E → ℕ → Bool)) :
    minOut G hconn r hV hB ω = G.minCut ↔ ∃ i, trialOut G hconn r hV (ω i) = G.minCut := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := exists_mem_eq_inf'
      (⟨⟨0, hB⟩, mem_univ _⟩ : (univ : Finset (Fin B)).Nonempty)
      fun i => trialOut G hconn r hV (ω i)
    exact ⟨i, hi ▸ h⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ inf'_le _ (mem_univ i)) (minCut_le_minOut G hconn r hV hB ω)

/-- **Independence:** all `B` trials fail with probability exactly `(1 − q)^B`. -/
theorem all_fail (Lw : TreeLaw G) (B : ℕ) :
    (trials G Lw B).real {ω | ∀ i, trialOut G hconn r hV (ω i) ≠ G.minCut} =
      (1 - ∫ T, succ G hconn r hV T ∂Lw.μ) ^ B := by
  set A := {p | trialOut G hconn r hV p = G.minCut}
  have hset : {ω : Fin B → Finset E × (E → ℕ → Bool) | ∀ i, trialOut G hconn r hV (ω i) ≠ G.minCut}
      = Set.pi Set.univ fun _ => Aᶜ := by
    ext ω; simp [A]
  rw [hset, measureReal_def, trials, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def,
    probReal_compl_eq_one_sub (measurableSet_win G hconn r hV), trial_success]

/-- **The trials succeed with probability `1 − (1 − q)^B`.** -/
theorem trials_success (Lw : TreeLaw G) {B : ℕ} (hB : 0 < B) :
    (trials G Lw B).real {ω | minOut G hconn r hV hB ω = G.minCut} =
      1 - (1 - ∫ T, succ G hconn r hV T ∂Lw.μ) ^ B := by
  have hset : {ω | minOut G hconn r hV hB ω = G.minCut} =
      {ω : Fin B → Finset E × (E → ℕ → Bool) | ∀ i, trialOut G hconn r hV (ω i) ≠ G.minCut}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, minOut_eq_iff, not_forall, not_not]
  have hmeas : MeasurableSet
      {ω : Fin B → Finset E × (E → ℕ → Bool) | ∀ i, trialOut G hconn r hV (ω i) ≠ G.minCut} := by
    have : {ω : Fin B → Finset E × (E → ℕ → Bool) | ∀ i, trialOut G hconn r hV (ω i) ≠ G.minCut}
        = ⋂ i, (fun ω : Fin B → Finset E × (E → ℕ → Bool) => ω i) ⁻¹'
          {p | trialOut G hconn r hV p = G.minCut}ᶜ := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply i) (measurableSet_win G hconn r hV).compl
  rw [hset, probReal_compl_eq_one_sub hmeas, all_fail]

/-- **Theorem 10.2 (end to end).** Let `Lw` be a tree law with common guarantee `targetProb s`
(Theorem 10.1), `S` a minimum cut, `λ > 0`. Run `B = 4000·1000^s` independent trials, each drawing
a tree from `Lw` and running Algorithm 1 on its rooted version with fresh coins, and return the
least value. Then:
* the returned value is always a genuine cut capacity, hence `≥ λ`;
* a single trial succeeds with probability `q = ∫ succ dLw ≥ targetProb s / 10`;
* the returned value equals `λ` with probability exactly `1 − (1 − q)^B > 5/6`;
* with an abort probability `≤ 1/6`, the overall success exceeds `2/3`. -/
theorem theorem_10_2_final (s : ℕ) (Lw : TreeLaw G) (hg : HasCommonGuarantee G Lw (targetProb s))
    {S : Finset V} (hS : G.IsMinCut S) (hpos : 0 < G.minCut) {abort : ℝ} (habort : abort ≤ 1 / 6)
    (hB : 0 < 4000 * 1000 ^ s) :
    (∀ ω, ∃ S', Multigraph.IsCut S' ∧ G.cutCap S' = minOut G hconn r hV hB ω) ∧
      (∀ ω, G.minCut ≤ minOut G hconn r hV hB ω) ∧
      targetProb s / 10 ≤ ∫ T, succ G hconn r hV T ∂Lw.μ ∧
      (trials G Lw (4000 * 1000 ^ s)).real {ω | minOut G hconn r hV hB ω = G.minCut} =
        1 - (1 - ∫ T, succ G hconn r hV T ∂Lw.μ) ^ (4000 * 1000 ^ s) ∧
      5 / 6 < (trials G Lw (4000 * 1000 ^ s)).real {ω | minOut G hconn r hV hB ω = G.minCut} ∧
      2 / 3 < 1 - (abort + (1 - ∫ T, succ G hconn r hV T ∂Lw.μ) ^ (4000 * 1000 ^ s)) := by
  have := Lw.isProb
  set q := ∫ T, succ G hconn r hV T ∂Lw.μ with hqdef
  set A : Set (Finset E) := {T | (T ∩ G.boundary S).card ≤ 2}
  have hA : targetProb s ≤ Lw.μ.real A := hg.2.2 S hS
  have hle : A.indicator (fun _ => (1 / 10 : ℝ)) ≤ᵐ[Lw.μ] succ G hconn r hV := by
    filter_upwards [Lw.spanning] with T hT
    by_cases h : T ∈ A
    · rw [Set.indicator_of_mem h]; exact (succ_gt G hconn r hV hT hpos hS h).le
    · rw [Set.indicator_of_notMem h]; exact succ_nonneg G hconn r hV T
  have hlow : Lw.μ.real A * (1 / 10) ≤ q := by
    have := integral_mono_ae Integrable.of_finite Integrable.of_finite hle
    rwa [integral_indicator_const _ MeasurableSpace.measurableSet_top, smul_eq_mul] at this
  have hq : targetProb s / 10 ≤ q := by nlinarith
  have hq1 : q ≤ 1 := by
    have := integral_mono (μ := Lw.μ) Integrable.of_finite (integrable_const (1 : ℝ))
      (succ_le_one G hconn r hV)
    simpa using this
  obtain ⟨h6, h23⟩ := theorem_10_amplify s hq hq1 habort
  have hsucc := trials_success G hconn r hV Lw hB
  refine ⟨minOut_isCut G hconn r hV hB, minCut_le_minOut G hconn r hV hB, hq, hsucc, ?_, h23⟩
  rw [hsucc]; linarith

end Trials

/-! ## The side conditions follow from a minimum cut with `λ > 0` -/

lemma one_lt_card_of_isMinCut {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : Multigraph V E} {S : Finset V} (hS : G.IsMinCut S) :
    1 < Fintype.card V := by
  obtain ⟨⟨x, hx⟩, hne⟩ := hS.1
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra h; push Not at h; exact hne (eq_univ_of_forall h)
  exact Fintype.one_lt_card_iff.2 ⟨x, y, fun h => hy (h ▸ hx)⟩

lemma spans_of_pos {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Multigraph V E} (hpos : 0 < G.minCut) : G.Spans univ :=
  Section06.spans_of_minCut_pos G hpos

end

end ExactMinCut.Section10

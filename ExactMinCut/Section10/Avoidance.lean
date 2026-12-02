import Mathlib
import ExactMinCut.Section10.Step_Data
import ExactMinCut.Section10.Step_Closure_Marked
import ExactMinCut.Section06.Lemma_6_1_Joint

/-!
# Avoidance: the schedule law built from the priority/representative law of (12)

Paper reference: §8.2 (an initial-tree edge `f` is introduced at analytical time `L/κ_f` through a
proportional original representative), §9 introduction, display (12).

`Step_Data.lean` builds every field of `StepData` from the rounded grids except the two avoidance
bounds, which it takes for an abstract schedule law `ν` on a finite type carrying the initial trees
`Tr ω` and their times `τ ω`. Here `ν`, `Tr`, `τ` are **constructed from `jointLaw`** (the law of
priorities and representatives used by (12)), and both avoidance bounds are **proved** from (12).

**Setting.** The edges of `G` are the original edges (`E`); `pr : E → P` sends an original edge to
its aggregated pair, every pair has an original (`hne`), capacities are positive (`hco`). The
predecessor tree is a set `Tp` of pairs. A pair `f` has priority `κ_f = 2^{R_f} c_f`, an original
representative `ρ_f` (proportional to capacity, independent of the priorities), and is introduced
at time `L/κ_f` with `L = 1024K`. Representatives of distinct pairs are distinct (`pr ρ_f = f`), so an
original edge `a` carries the time `L/κ_{pr a}`; this type-level identification resolves the
pair/original mismatch between (12) (stated on `α`) and the slot model (stated on `E`): here
`α = E`.

**The finite schedule space.** `StepData` needs one horizon index for all outcomes, so the outcome
space is finite: `Ω = (P → Fin (N+1)) × (P → E)`, the head counts capped at `N` and the
representatives; `ν` is the pushforward of `jointLaw` under the capping map (`capMap`).
* `Tr ω` is the set of representatives of tree pairs introduced by `T_max = 2.004K/λ`, i.e. with
  `κ_f ≥ L/T_max = 1024λ/2.004` (the paper's "initial-tree edge introduced by `T_max`"). Trees
  introduced later lie beyond the frozen horizon `t_M ≤ T_max` and play no role in the slot
  statements (`Step_Data` freezes the schedule after batch `M`); omitting them from `Tr` is the
  modelling choice of this file.
* Capping is harmless once `2^N c_f ≥ 1024λ/2.004` for every pair (`trees_cap_eq`): the capped and
  uncapped introduced sets coincide; for the avoidance bounds no condition on `N` is needed, since
  capping only lowers priorities.

**Results.**
* `avoidB_of_eq_12`: `P_ν[Tr ω ∩ B = ∅] ≥ .998` for every `B` with `c(B) ≤ λ`.
* `avoidC_of_eq_12`: `P_ν[no edge of Tr ω crosses C] ≥ .998` for every minimum cut `C`.
* `stepData_of_jointLaw`: the full `StepData`, with **no avoidance hypothesis left**.

**Remaining modelling statement.** That the slot schedule's initial trees are exactly these
representatives at these times is the definition used here (it is how §8.2 inserts initial trees);
the identification of this construction with an implemented algorithm is not formalized.
-/

namespace ExactMinCut.Section10

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section07 ExactMinCut.Section08
  ExactMinCut.Section09 ExactMinCut.Probability
open scoped ENNReal

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E P : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype P] [DecidableEq P]
  [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- The finite schedule outcome space: capped head counts and representatives. -/
abbrev SchedOmega (P E : Type) (N : ℕ) : Type := (P → Fin (N + 1)) × (P → E)

instance (N : ℕ) : MeasurableSpace (Fin (N + 1)) := ⊤

/-- Cap the head counts at `N`. -/
def capMap (N : ℕ) (ω : (P → ℕ) × (P → E)) : SchedOmega P E N :=
  (fun f => ⟨min (ω.1 f) N, Nat.lt_succ_of_le (min_le_right _ _)⟩, ω.2)

omit [Fintype E] [DecidableEq E] [Nonempty E] [DiscreteMeasurableSpace E] [DecidableEq P] in
lemma measurable_capMap (N : ℕ) : Measurable (capMap (P := P) (E := E) N) := by
  refine Measurable.prodMk ?_ measurable_snd
  refine Measurable.of_eval fun f => ?_
  have h1 : Measurable fun ω : (P → ℕ) × (P → E) => ω.1 f :=
    (measurable_pi_apply f).comp measurable_fst
  exact (measurable_from_nat (f := fun j : ℕ =>
    (⟨min j N, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N + 1)))).comp h1

instance (N : ℕ) : MeasurableSingletonClass (Fin (N + 1)) := ⟨fun _ => trivial⟩

variable (pr : E → P) (cap : E → ℝ)

/-- The priority threshold of `T_max = 2.004K/λ` with `L = 1024K`. -/
def thr (lam : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1024 * lam / (2004 / 1000))

/-- The initial-tree representatives introduced by `T_max` (capped head counts). -/
def treesOf (Tp : Finset P) (lam : ℝ) {N : ℕ} (ω : SchedOmega P E N) : Finset E :=
  (Tp.filter fun f => thr lam ≤ kappa (pairCap pr cap) (fun g => (ω.1 g : ℕ)) f).image ω.2

/-- Introduction times `L/κ_{pr a}` with `L = 1024K`. -/
def timesOf (K : ℕ) {N : ℕ} (ω : SchedOmega P E N) (a : E) : ℝ :=
  1024 * K / (2 ^ ((ω.1 (pr a) : ℕ)) * pairCap pr cap (pr a))

variable {pr cap}

/-- The schedule law: the pushforward of `jointLaw` under capping. -/
def schedLaw (hco : ∀ a, 0 < cap a) (hne : ∀ f, ∃ a, pr a = f) (N : ℕ) : PMF (SchedOmega P E N) :=
  @Measure.toPMF _ _ _ _ ((jointLaw hco hne).map (capMap N))
    (by
      have : IsProbabilityMeasure (jointLaw hco hne) := by unfold jointLaw; infer_instance
      infer_instance)

omit [Nonempty E] in
/-- `Ex` of an indicator under `schedLaw` is the `jointLaw` probability of the preimage. -/
lemma Ex_schedLaw (hco : ∀ a, 0 < cap a) (hne : ∀ f, ∃ a, pr a = f) (N : ℕ)
    (A : Set (SchedOmega P E N)) :
    Ex (schedLaw hco hne N) (fun ω => if ω ∈ A then 1 else 0) =
      jointLaw hco hne (capMap N ⁻¹' A) := by
  have : IsProbabilityMeasure (jointLaw hco hne) := by unfold jointLaw; infer_instance
  have hA : MeasurableSet A := A.to_countable.measurableSet
  rw [ExactMinCut.Section06.Ex_indicator_eq, ← PMF.toMeasure_apply_eq_toOuterMeasure]
  unfold schedLaw
  rw [Measure.toPMF_toMeasure, Measure.map_apply (measurable_capMap N) hA]

omit [Nonempty E] in
/-- Capping only lowers priorities. -/
lemma kappa_cap_le (N : ℕ) (ω : (P → ℕ) × (P → E)) (f : P) :
    kappa (pairCap pr cap) (fun g => ((capMap N ω).1 g : ℕ)) f ≤ kappa (pairCap pr cap) ω.1 f := by
  unfold kappa capMap
  gcongr
  · norm_num
  · exact min_le_left _ _

omit [Nonempty E] in
/-- Capping changes nothing once `2^N c_f` reaches the threshold for every pair. -/
lemma trees_cap_eq (Tp : Finset P) (lam : ℝ) (N : ℕ)
    (hN : ∀ f, thr lam ≤ 2 ^ N * ENNReal.ofReal (pairCap pr cap f)) (ω : (P → ℕ) × (P → E)) :
    treesOf pr cap Tp lam (capMap N ω) =
      (Tp.filter fun f => thr lam ≤ kappa (pairCap pr cap) ω.1 f).image ω.2 := by
  unfold treesOf
  congr 1
  refine Finset.filter_congr fun f _ => ?_
  constructor
  · intro h; exact h.trans (kappa_cap_le N ω f)
  · intro h
    by_cases hR : ω.1 f ≤ N
    · have : ((capMap N ω).1 f : ℕ) = ω.1 f := by simp [capMap, min_eq_left hR]
      unfold kappa; simp only [this]; exact h
    · have : ((capMap N ω).1 f : ℕ) = N := by
        simp [capMap, min_eq_right (le_of_not_ge hR)]
      unfold kappa; simp only [this]; exact hN f

omit [Nonempty E] in
/-- `1 − P[A] ≤ P[Aᶜ]` in `ℝ≥0∞` for a probability measure. -/
lemma ofReal_le_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Set Ω) {x : ℝ} (hx : 0 ≤ x) (h : μ A < ENNReal.ofReal x) :
    ENNReal.ofReal (1 - x) ≤ μ Aᶜ := by
  have hu : (1 : ℝ≥0∞) ≤ μ A + μ Aᶜ := by
    rw [← measure_univ (μ := μ), ← Set.union_compl_self A]; exact measure_union_le _ _
  by_cases hx1 : 1 ≤ x
  · simp [ENNReal.ofReal_of_nonpos (by linarith : 1 - x ≤ 0)]
  have hsplit : ENNReal.ofReal (1 - x) + ENNReal.ofReal x = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hx]; simp
  have h2 : ENNReal.ofReal (1 - x) + ENNReal.ofReal x ≤ μ Aᶜ + ENNReal.ofReal x := by
    rw [hsplit]
    calc (1 : ℝ≥0∞) ≤ μ A + μ Aᶜ := hu
      _ ≤ ENNReal.ofReal x + μ Aᶜ := by gcongr
      _ = μ Aᶜ + ENNReal.ofReal x := add_comm _ _
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2

omit [Nonempty E] in
/-- **Avoidance of a marked set, from (12).** -/
theorem avoidB_of_eq_12 (hco : ∀ a, 0 < cap a) (hne : ∀ f, ∃ a, pr a = f) (N : ℕ)
    (Tp : Finset P) {lam : ℝ} (hlam : 0 < lam) (B : Finset E) (hB : ∑ b ∈ B, cap b ≤ lam) :
    ENNReal.ofReal (998 / 1000) ≤
      Ex (schedLaw hco hne N) (fun ω => if Disjoint (treesOf pr cap Tp lam ω) B then 1 else 0) := by
  have : IsProbabilityMeasure (jointLaw hco hne) := by unfold jointLaw; infer_instance
  have hEx := Ex_schedLaw hco hne N {ω | Disjoint (treesOf pr cap Tp lam ω) B}
  have hEx' : Ex (schedLaw hco hne N)
      (fun ω => if Disjoint (treesOf pr cap Tp lam ω) B then 1 else 0) =
      jointLaw hco hne (capMap N ⁻¹' {ω | Disjoint (treesOf pr cap Tp lam ω) B}) := by
    rw [← hEx]; congr 1; funext ω; split_ifs <;> simp_all
  rw [hEx']
  set A := {ω : (P → ℕ) × (P → E) | ∃ e, ω.2 e ∈ B ∧
        ENNReal.ofReal (1024 * lam / (2004 / 1000)) ≤ kappa (pairCap pr cap) ω.1 e}
  have h12 := (eq_12 hco hne B hlam hB).2
  have hc := ofReal_le_compl (jointLaw hco hne) A (by norm_num) h12
  have h1 : (1 : ℝ) - 2 / 1000 = 998 / 1000 := by norm_num
  rw [h1] at hc
  refine hc.trans (measure_mono fun ω hω => ?_)
  simp only [Set.mem_compl_iff, A, Set.mem_ofPred_eq, not_exists, not_and] at hω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [Finset.disjoint_left]
  intro a ha haB
  simp only [treesOf, Finset.mem_image, Finset.mem_filter] at ha
  obtain ⟨f, ⟨-, hf⟩, rfl⟩ := ha
  exact hω f (by simpa [capMap] using haB) ((show thr lam ≤ _ from hf).trans (kappa_cap_le N ω f))

omit [Nonempty E] in
/-- **Avoidance of a minimum cut, from (12).** -/
theorem avoidC_of_eq_12 (G : Multigraph V E) (hco : ∀ a, 0 < G.cap a)
    (hne : ∀ f, ∃ a, pr a = f) (N : ℕ) (Tp : Finset P) (hlam : 0 < G.minCut) (C : Finset V)
    (hC : G.IsMinCut C) :
    ENNReal.ofReal (998 / 1000) ≤
      Ex (schedLaw hco hne N)
        (fun ω => if ∀ f ∈ treesOf pr G.cap Tp G.minCut ω, ¬G.Crosses C f then 1 else 0) := by
  have hB : ∑ b ∈ univ.filter (G.Crosses C), G.cap b ≤ G.minCut := le_of_eq hC.2
  refine (avoidB_of_eq_12 hco hne N Tp hlam _ hB).trans (Ex_mono _ fun ω => ?_)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    intro f hf hcr
    exact Finset.disjoint_left.1 h1 hf (by simp [hcr])
  · exact zero_le
  · exact le_rfl

/-- **Step data with avoidance proved from (12).** The schedule law is `schedLaw` (the capped
pushforward of `jointLaw`), the initial trees are the representatives introduced by `T_max`, the
times are `L/κ`; every field of `StepData` is now derived. -/
def stepData_of_jointLaw (G : Multigraph V E) (K : ℕ) (R : ℝ) (Γ : E → Set ℝ) (t₀ : ℝ)
    (pr : E → P) (hco : ∀ a, 0 < G.cap a) (hne : ∀ f, ∃ a, pr a = f) (N : ℕ) (Tp : Finset P)
    (hlam : 0 < G.minCut) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (ht₀ : 0 < t₀)
    (ht0small : G.minCut * t₀ ≤ 1 / 1000) : StepData G K R :=
  stepData_of_grid G K R (schedLaw hco hne N) Γ (treesOf pr G.cap Tp G.minCut)
    (timesOf pr G.cap K) t₀ hlam hK hR hΓ ht₀ ht0small
    (fun B hB => avoidB_of_eq_12 hco hne N Tp hlam B
      (hB.trans (by nlinarith [hlam] : 74 / 100 * G.minCut ≤ G.minCut)))
    (fun C hC => avoidC_of_eq_12 G hco hne N Tp hlam C hC)

end

end ExactMinCut.Section10

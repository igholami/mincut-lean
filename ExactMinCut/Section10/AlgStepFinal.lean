import Mathlib
import ExactMinCut.Section10.AlgStep
import ExactMinCut.MainTheoremCap

/-!
# The algorithm's step with all initial trees and uncapped priorities; the capped main theorem

Paper reference: §8.2 (every edge `f` of the predecessor tree is introduced at time `L/κ_f`,
`L = 1024K`, `κ_f = 2^{R_f} c_f`), §9 introduction (the state is read at `T_max = 2.004K/λ`), (12),
§10.4 (work cap).

`AlgStep.lean` runs the algorithm's step with initial-tree set `treesOf` (the trees with priority at
least `thr = 1024λ/2.004`) under the *capped* schedule law `schedLaw … 0`, and notes as an
unproved point that trees introduced later play no role. This file removes that point and the
capping:

* **Priority–time correspondence** (`time_le_iff`): with `L = 1024K` and `T_max = xT K λ`,
  `L/(2^R c) ≤ T_max ⟺ thr λ ≤ 2^R c` (for `c, λ > 0`).
* **Late trees never enter** (`evAlg_filter`): the algorithm's event list up to `x` only sees the
  initial trees with time `≤ x`; hence (`algLaw_filter`) the step law with *all* initial trees `T₀`
  equals the step law with the trees introduced by `T_max`, and (`introU_eq`) those are exactly the
  trees with `κ ≥ thr`.
* **The uncapped schedule law** `nuU`: the PMF of `jointLaw` itself (priorities geometric, not
  capped), on the countable space `(E → ℕ) × (E → E)`. The representatives are a.s. the edges
  themselves (`jointLaw_bad`: pairs = edges, `pr = id`).
* `algOuterFull`: mixture over `ω ∼ nuU` of the algorithm's step with **all** predecessor tree
  edges `T₀` as initial trees, at times `1024K/(2^{R_f} c_f)` (`timesU`).
* `algOuterFull_guarantee`: Theorem 9.9 for it, avoidance from (12) (`avoidU_B`, `avoidU_C`).
* The tower `lawAtFull`, `theorem_10_1_full`, and the main theorems `main_correctness_full`
  and **`main_correctness_full_cap`** (the work cap's abort `≤ 1/6` derived by Markov from
  `∫ work ≤ W`, as in `MainTheoremCap.lean`; the work variable remains abstract there).
-/

namespace ExactMinCut.Section10.AlgStepFinal

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section07 ExactMinCut.Section08
  ExactMinCut.Section09 ExactMinCut.Section09.AllCells ExactMinCut.Probability
  ExactMinCut.Section10.AlgStep Real
open scoped ENNReal

noncomputable section

/-! ### Late initial trees never enter the event list -/

section Events

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

/-- **The event list up to `x` only sees the initial trees introduced by `x`.** -/
lemma evAlg_filter (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (c : E × ℝ → ℕ) (x : ℝ) :
    evAlg Γ Tr τ c x = evAlg Γ (Tr.filter fun f => τ f ≤ x) τ c x := by
  have ht : times Γ Tr τ c x = times Γ (Tr.filter fun f => τ f ≤ x) τ c x := by
    unfold times
    congr 2
    ext f
    simp only [Finset.mem_filter]
    tauto
  unfold evAlg
  rw [← ht]
  refine List.flatMap_congr fun p hp => ?_
  have hpx := times_le ((Finset.mem_sort _).1 hp)
  unfold evAt
  have hF : (Tr.filter fun f => τ f = p) =
      ((Tr.filter fun f => τ f ≤ x).filter fun f => τ f = p) := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hpx⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  rw [hF]

end Events

/-! ### Priority–time correspondence -/

/-- **Priority–time correspondence.** With `L = 1024K` and `T_max = xT K λ = 2.004K/λ`, a tree edge
of capacity `c > 0` and head count `R` is introduced by `T_max` iff its priority reaches
`thr λ = 1024λ/2.004`. -/
lemma time_le_iff {K : ℕ} (hK : 0 < K) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (R : ℕ) :
    1024 * (K : ℝ) / (2 ^ R * c) ≤ xT K lam ↔ thr lam ≤ 2 ^ R * ENNReal.ofReal c := by
  have hpow : (2 : ℝ≥0∞) ^ R * ENNReal.ofReal c = ENNReal.ofReal (2 ^ R * c) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp
  rw [hpow]
  unfold thr xT
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have h2 : (0 : ℝ) < 2 ^ R * c := by positivity
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set X := (2 : ℝ) ^ R * c with hX
  rw [div_le_iff₀ h2, div_le_iff₀ (by norm_num : (0 : ℝ) < 2004 / 1000)]
  have e1 : 2004 / 1000 * (K : ℝ) / lam * X = (2004 / 1000 * X) * K / lam := by ring
  rw [e1, le_div_iff₀ hlam]
  constructor
  · intro h
    have : (K : ℝ) * (1024 * lam) ≤ K * (X * (2004 / 1000)) := by nlinarith
    exact le_of_mul_le_mul_left this hK'
  · intro h
    have := mul_le_mul_of_nonneg_left h hK'.le
    nlinarith

/-! ### The uncapped schedule law -/

section Sched

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Introduction times `1024K/(2^{R_f} c_f)` of the initial-tree edges (pairs = edges). -/
def timesU (cap : E → ℝ) (K : ℕ) (ω : (E → ℕ) × (E → E)) (f : E) : ℝ :=
  1024 * K / (2 ^ ω.1 f * cap f)

/-- The initial-tree edges introduced by `T_max`. -/
def introU (cap : E → ℝ) (K : ℕ) (lam : ℝ) (T₀ : Finset E) (ω : (E → ℕ) × (E → E)) : Finset E :=
  T₀.filter fun f => timesU cap K ω f ≤ xT K lam

lemma pairCap_id (cap : E → ℝ) : pairCap (id : E → E) cap = cap := by
  funext e
  unfold pairCap
  rw [Finset.sum_eq_single e]
  · intro b hb hbe
    simp only [Finset.mem_filter, id] at hb
    exact absurd hb.2 hbe
  · intro h; simp at h

/-- **The introduced trees are exactly those with priority `≥ thr`.** -/
lemma introU_eq (cap : E → ℝ) (hpos : ∀ a, 0 < cap a) {K : ℕ} (hK : 0 < K) {lam : ℝ}
    (hlam : 0 < lam) (T₀ : Finset E) (ω : (E → ℕ) × (E → E)) :
    introU cap K lam T₀ ω = T₀.filter fun f => thr lam ≤ kappa (pairCap (id : E → E) cap) ω.1 f := by
  unfold introU
  refine Finset.filter_congr fun f _ => ?_
  rw [pairCap_id]
  unfold kappa timesU
  exact time_le_iff hK hlam (hpos f) (ω.1 f)

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]

lemma jointLaw_isProb (cap : E → ℝ) (hpos : ∀ a, 0 < cap a) :
    IsProbabilityMeasure (jointLaw (pr := (id : E → E)) hpos (fun f => ⟨f, rfl⟩)) := by
  unfold jointLaw; infer_instance

/-- **The uncapped schedule law**: the PMF of `jointLaw` (pairs = edges). -/
def nuU (cap : E → ℝ) (hpos : ∀ a, 0 < cap a) : PMF ((E → ℕ) × (E → E)) :=
  haveI := jointLaw_isProb cap hpos
  (jointLaw (pr := (id : E → E)) hpos (fun f => ⟨f, rfl⟩)).toPMF

lemma Ex_nuU (cap : E → ℝ) (hpos : ∀ a, 0 < cap a) (A : Set ((E → ℕ) × (E → E))) :
    Ex (nuU cap hpos) (fun ω => if ω ∈ A then 1 else 0) =
      jointLaw (pr := (id : E → E)) hpos (fun f => ⟨f, rfl⟩) A := by
  have := jointLaw_isProb cap hpos
  rw [ExactMinCut.Section06.Ex_indicator_eq, ← PMF.toMeasure_apply_eq_toOuterMeasure]
  unfold nuU
  rw [Measure.toPMF_toMeasure]

/-- **The representatives are a.s. the edges themselves** (pairs = edges). -/
lemma jointLaw_bad (cap : E → ℝ) (hpos : ∀ a, 0 < cap a) :
    jointLaw (pr := (id : E → E)) hpos (fun f => ⟨f, rfl⟩) {ω | ∃ f, ω.2 f ≠ f} = 0 := by
  have hset : {ω : (E → ℕ) × (E → E) | ∃ f, ω.2 f ≠ f} =
      (Set.univ : Set (E → ℕ)) ×ˢ (⋃ f : E, Function.eval f ⁻¹' {a : E | a ≠ f}) := by
    ext ω; simp
  rw [hset]
  unfold jointLaw
  rw [Measure.prod_prod]
  have h0 : Measure.pi (fun e => (repPMF (pr := (id : E → E)) hpos (fun f => ⟨f, rfl⟩) e).toMeasure)
      (⋃ f : E, Function.eval f ⁻¹' {a : E | a ≠ f}) = 0 := by
    refine measure_iUnion_null fun f => Measure.pi_eval_preimage_null _ ?_
    rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    rw [Set.disjoint_left]
    intro a ha hne
    rw [PMF.mem_support_iff] at ha
    apply ha
    simp only [repPMF, PMF.ofFintype_apply, id]
    exact ite_eq_right_iff.2 fun h => absurd h hne
  rw [h0, mul_zero]

/-- **Avoidance of a marked set from (12)**, for all initial trees introduced by `T_max`. -/
theorem avoidU_B (cap : E → ℝ) (hpos : ∀ a, 0 < cap a) {K : ℕ} (hK : 0 < K) {lam : ℝ}
    (hlam : 0 < lam) (T₀ B : Finset E) (hB : ∑ b ∈ B, cap b ≤ lam) :
    ENNReal.ofReal (998 / 1000) ≤
      Ex (nuU cap hpos) (fun ω => if Disjoint (introU cap K lam T₀ ω) B then 1 else 0) := by
  have := jointLaw_isProb cap hpos
  set μ := jointLaw (pr := (id : E → E)) hpos (fun f => ⟨f, rfl⟩)
  have hEx := Ex_nuU cap hpos {ω | Disjoint (introU cap K lam T₀ ω) B}
  have hEx' : Ex (nuU cap hpos) (fun ω => if Disjoint (introU cap K lam T₀ ω) B then 1 else 0) =
      μ {ω | Disjoint (introU cap K lam T₀ ω) B} := by
    rw [← hEx]; congr 1; funext ω; split_ifs <;> simp_all
  rw [hEx']
  set A := {ω : (E → ℕ) × (E → E) | ∃ e, ω.2 e ∈ B ∧
        ENNReal.ofReal (1024 * lam / (2004 / 1000)) ≤ kappa (pairCap (id : E → E) cap) ω.1 e}
  have h12 := (eq_12 (pr := (id : E → E)) hpos (fun f => ⟨f, rfl⟩) B hlam hB).2
  have hc := Section10.ofReal_le_compl μ A (by norm_num) h12
  have h1 : (1 : ℝ) - 2 / 1000 = 998 / 1000 := by norm_num
  rw [h1] at hc
  have hsub : Aᶜ ⊆ {ω | Disjoint (introU cap K lam T₀ ω) B} ∪ {ω | ∃ f, ω.2 f ≠ f} := by
    intro ω hω
    by_cases hr : ∃ f, ω.2 f ≠ f
    · exact Or.inr hr
    · left
      push Not at hr
      simp only [Set.mem_compl_iff, A, Set.mem_ofPred_eq, not_exists, not_and] at hω
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he heB
      rw [introU_eq cap hpos hK hlam] at he
      have hk := (Finset.mem_filter.1 he).2
      exact hω e (by rw [hr e]; exact heB) hk
  calc ENNReal.ofReal (998 / 1000) ≤ μ Aᶜ := hc
    _ ≤ μ ({ω | Disjoint (introU cap K lam T₀ ω) B} ∪ {ω | ∃ f, ω.2 f ≠ f}) := measure_mono hsub
    _ ≤ μ {ω | Disjoint (introU cap K lam T₀ ω) B} + μ {ω | ∃ f, ω.2 f ≠ f} :=
        measure_union_le _ _
    _ = μ {ω | Disjoint (introU cap K lam T₀ ω) B} := by
        rw [show μ {ω | ∃ f, ω.2 f ≠ f} = 0 from jointLaw_bad cap hpos, add_zero]

end Sched

/-! ### The algorithm's step with all initial trees -/

section Outer

variable {V : Type*} {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ}

lemma treeLaw_ext {L L' : TreeLaw G} (h : L.μ = L'.μ) : L = L' := by
  cases L; cases L'; cases h; rfl

/-- **All initial trees give the same step law as those introduced by `T_max`.** -/
lemma algLaw_filter (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hlam : 0 < G.minCut) (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) :
    algLaw hK hΓ hlam Tr τ P = algLaw hK hΓ hlam (Tr.filter fun f => τ f ≤ xT K G.minCut) τ P := by
  refine treeLaw_ext ?_
  show algMeasure Γ Tr τ (xT K G.minCut) K P =
    algMeasure Γ (Tr.filter fun f => τ f ≤ xT K G.minCut) τ (xT K G.minCut) K P
  unfold algMeasure
  congr 1
  funext T
  congr 2
  funext c
  rw [evAlg_filter Γ Tr τ c]

/-- **The algorithm's recursive step** with all predecessor tree edges `T₀` as initial trees, at
times `1024K/(2^{R_f} c_f)`, the priorities and representatives drawn from (12)'s law itself. -/
def algOuterFull (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hlam : 0 < G.minCut) (hpos : ∀ a, 0 < G.cap a) (T₀ : Finset E) (P : ForestKernel G p) :
    TreeLaw G :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  pmfMix (nuU G.cap hpos) (fun ω => algLaw hK hΓ hlam T₀ (timesU G.cap K ω) P)

/-- **Theorem 9.9 for the algorithm's step with all initial trees.** -/
theorem algOuterFull_guarantee [Nonempty V] (hK : 1 ≤ K) (hKn : 1000 ≤ K)
    (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
    (hpos : ∀ a, 0 < G.cap a) (T₀ : Finset E) (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000) :
    HasCommonGuarantee G (algOuterFull hK hΓ hlam hpos T₀ P) (p / 1000) := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  have hnum := closure_numeric hp
  have hK0 : 0 < K := by omega
  have hfil : ∀ ω, algLaw hK hΓ hlam T₀ (timesU G.cap K ω) P =
      algLaw hK hΓ hlam (introU G.cap K G.minCut T₀ ω) (timesU G.cap K ω) P :=
    fun ω => algLaw_filter hK hΓ hlam T₀ _ P
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun C hC => ?_⟩
  · have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) B)
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ B hBl).trans (ite_conv _ _ _ _)))
    rw [hfil ω]
    exact alg_49 hK hKn hΓ hlam P hp hp1 hR hbudget hB
      (fun e he heB => Finset.disjoint_left.1 hg he heB)
  · have hB' : G.capOf B ≤ 74 / 100 * G.minCut := by
      rw [show (74 : ℝ) / 100 = 37 / 50 by norm_num]; exact hB
    have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) B)
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ B hBl).trans (ite_conv _ _ _ _)))
    rw [hfil ω]
    exact alg_74 hK hKn hΓ hlam P hp hp1 hR hbudget hB'
      (fun e he heB => Finset.disjoint_left.1 hg he heB)
  · have hBC : ∑ b ∈ univ.filter (G.Crosses C), G.cap b ≤ G.minCut := le_of_eq hC.2
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) (univ.filter (G.Crosses C)))
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ _ hBC).trans (ite_conv _ _ _ _)))
    rw [hfil ω]
    exact alg_cut hK hKn hΓ hlam P hp hp1 hR hbudget hC
      (fun e he hcr => Finset.disjoint_left.1 hg he (by simp [hcr]))

end Outer

/-! ### The tower and the main theorems -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- The algorithm's step at depth `r` with all initial trees `T₀`. -/
def algStepFull (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ) (prev : Family E (targetProb r))
    {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H)
    (hlam : 0 < H.minCut) : TreeLaw H :=
  algOuterFull (one_le_Kof s r v) (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v))
    (fun _ => grid_ok _ (one_le_Kof s r v)) hlam hH.2.1 T₀ (kernelOf prev hH)

lemma algStepFull_guarantee (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H (algStepFull T₀ s r v prev H hH hlam) (targetProb (r + 1)) := by
  have hb := step_budget.choose_spec.2 s r (v r) hrs (targetProb r) le_rfl
  have hg := algOuterFull_guarantee (one_le_Kof s r v) (Kof_ge s r v)
    (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v)) (fun _ => grid_ok _ (one_le_Kof s r v))
    hlam hH.2.1 T₀ (kernelOf prev hH) (targetProb_pos r).le (targetProb_le_one r)
    (one_le_Rof v hrs) (by unfold Kof Rof; exact hb)
  rw [targetProb_succ]
  exact hg

/-- One recursive step on families: initial trees drawn from the predecessor law on the same
graph, all of them introduced at their priority times. -/
def stepFamFull (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨mixLaw (prev W H hH).1 (fun T₀ => algStepFull T₀ s r v prev H hH hlam),
      mixLaw_guarantee _ _ fun T₀ => algStepFull_guarantee T₀ s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam),
      diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

/-- **The algorithm's laws by depth** (literal Section 6 base; uncapped priorities; all initial
trees). -/
def lawAtFull (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFamLit
  | r + 1, h => stepFamFull s r v (by omega) (lawAtFull s v r (by omega))

theorem lawAtFull_succ_of_pos (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAtFull s v (r + 1) h W H hH).1 =
      mixLaw (lawAtFull s v r (by omega) W H hH).1
        (fun T₀ => algStepFull T₀ s r v (lawAtFull s v r (by omega)) H hH hlam) := by
  show (stepFamFull s r v _ (lawAtFull s v r _) W H hH).1 = _
  unfold stepFamFull
  simp only [hlam, ↓reduceDIte]

end Tower

section Main

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]

/-- The tree law at depth `s` of the algorithm (all initial trees, uncapped priorities). -/
def mainLawFull (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtFull s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawFull_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawFull s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact (lawAtFull s v s le_rfl V G _).2

/-- **Main correctness theorem** for the algorithm's law with all initial trees and uncapped
priorities. -/
theorem main_correctness_full (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawFull s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawFull s v G hpos hlam) (mainLawFull_guarantee s v G hpos hlam) hmin hlam
    (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  exact ⟨h1, h2, h5⟩

/-- **Main correctness theorem with the work cap**, on the algorithm's law: the capped procedure
always returns a cut capacity `≥ λ` and returns `λ` with probability `> 2/3`; the cap's abort
probability is derived by Markov from `∫ work ≤ W`. -/
theorem main_correctness_full_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawFull s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawFull s v G hpos hlam) (trialsCount s)) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) work W ω) ∧
      (∀ ω, G.minCut ≤ cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) work W ω) ∧
      2 / 3 < (trials G (mainLawFull s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨h1, -, h5⟩ := main_correctness_full s v G hpos hlam r
  set μ := trials G (mainLawFull s v G hpos hlam) (trialsCount s)
  have hcut := cappedOut_isCut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
    (trialsCount_pos s) work W h1
  refine ⟨hcut, fun ω => ?_, ?_⟩
  · obtain ⟨S, hS, hSeq⟩ := hcut ω
    rw [← hSeq]
    exact G.minCut_le hS
  · set A := {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
      (trialsCount_pos s) ω = G.minCut}
    set C := {ω | 6 * W ≤ work ω}
    set P := {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
      (trialsCount_pos s) work W ω = G.minCut}
    have hsub : A ⊆ P ∪ C := by
      intro ω hω
      by_cases hc : 6 * W ≤ work ω
      · exact Or.inr hc
      · left
        show cappedOut _ _ _ _ _ _ _ ω = _
        unfold cappedOut
        simp only [hc, ite_false]
        exact hω
    have hA : μ.real A ≤ μ.real P + μ.real C :=
      (measureReal_mono hsub).trans (measureReal_union_le P C)
    have hC := cap_prob_le μ work hwm hW0 hWt hW
    linarith

end Main

end

end ExactMinCut.Section10.AlgStepFinal

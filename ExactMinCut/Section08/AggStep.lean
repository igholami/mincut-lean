import Mathlib
import ExactMinCut.Section08.Bridge82

/-!
# The recursive step with aggregated pairs (§7–§8.2 as written)

Paper reference: §7 (Lemma 7.1: one priority `κ_e = 2^{R_e} c_e` per aggregated pair, `c_e` the
summed capacity; Lemma 7.3: one capacity-proportional original representative per pair), §8.2
("Each aggregated pair `e` has priority `κ_e`, and `T` is a maximum spanning tree for these
priorities … Choose one original-edge representative for every pair in `T` … Introduce the
representative of each tree edge `f` … at analytical time `L/κ_f`. For each group `E_f`, apply
Lemma 8.2 with denominator `κ_f`").

The steps of `MSTMain` / `Bridge82` take pairs = original edges. Here the instance `H` (a quotient,
with loops and parallel edges) is aggregated:

* `NL H`: the non-loop original edges; `Pairs H`: the realized non-loop endpoint pairs (`Sym2`);
  `prA`: the aggregation map; `pairG H`: the pair graph, capacity `pairCap prA` (summed).
* `aggLaw`: the law of `(R, ρ)` — one geometric head count per pair and one capacity-proportional
  representative per pair (`Section07.jointLaw` with `pr = prA`; loops are not pairs).
* `aggTree` (the Kruskal maximum spanning tree of the pairs, identifier tie-break `ids`), `aggTr`
  (its representatives, original edges), `aggTimes` (original edge `a` carries `L/κ_{pr a}`),
  `aggA` (the deadlines: connection times of `aggTr`).
* `algOuterAgg`: the step: priorities and representatives from `aggLaw`, initial trees `aggTr` at
  times `aggTimes`, each original edge reading the paper grid `gridSet (aggA a) (1024K)`.
* **`algOuterAgg_guarantee`**: the common guarantee `p/1000` — the avoidance bound is (12) for the
  general aggregation map (`avoid_agg`, from `Section09.eq_12` and the a.s. fiber property of the
  representatives `aggLaw_bad`).
* **Loops**: `cutAt_dropRows` and `algLawSO_eq_paper_drop` — the step law is the law of the §8.2
  counts pushed through the selection with every loop's counts deleted (loops generate nothing),
  `algOuterAgg_apply`.
-/

namespace ExactMinCut.AggStep

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Probability ExactMinCut.Section10
  ExactMinCut.Section10.AlgStep ExactMinCut.StopMain ExactMinCut.StopExact
  ExactMinCut.Section10.LevelStopE4 ExactMinCut.OrderMain ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.TieMain ExactMinCut.MSTMain ExactMinCut.Bridge82
open scoped ENNReal NNReal

noncomputable section

/-! ### Pairs -/

section Pairs

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
variable (H : Multigraph W E)

/-- The non-loop original edges. -/
abbrev NL : Type := {a : E // (H.ends a).1 ≠ (H.ends a).2}

/-- The unordered endpoint pair of an edge. -/
def pairOf (a : E) : Sym2 W := s((H.ends a).1, (H.ends a).2)

/-- The aggregated pairs: realized non-loop endpoint pairs. -/
abbrev Pairs : Type := {z : Sym2 W // ∃ a : NL H, pairOf H a.1 = z}

/-- The aggregation map. -/
def prA (a : NL H) : Pairs H := ⟨pairOf H a.1, a, rfl⟩

lemma prA_surj : ∀ f : Pairs H, ∃ a, prA H a = f :=
  fun f => ⟨f.2.choose, Subtype.ext f.2.choose_spec⟩

/-- Capacities of the non-loop originals. -/
def coA (a : NL H) : ℝ := H.cap a.1

/-- A fixed original of each pair (used only for the pair graph's endpoints). -/
def rep0 (f : Pairs H) : NL H := f.2.choose

lemma pairOf_rep0 (f : Pairs H) : pairOf H (rep0 H f).1 = f.1 := f.2.choose_spec

/-- **The pair graph**: one edge per aggregated pair, capacity the summed capacity `c_e`. -/
def pairG : Multigraph W (Pairs H) where
  ends f := H.ends (rep0 H f).1
  cap := Section07.pairCap (prA H) (coA H)
  cap_nonneg _ := sum_nonneg fun a _ => H.cap_nonneg a.1

variable {H}

lemma pairCap_pos (hpos : ∀ a, 0 < H.cap a) (f : Pairs H) : 0 < (pairG H).cap f := by
  obtain ⟨a, ha⟩ := prA_surj H f
  exact Finset.sum_pos (fun b _ => hpos b.1) ⟨a, by simp [ha]⟩

/-- Two edges with the same unordered pair have their endpoints joined by each other. -/
lemma joined_of_pairOf_eq {F : Finset E} {a b : E} (hb : b ∈ F) (h : pairOf H a = pairOf H b) :
    H.Joined F (H.ends a).1 (H.ends a).2 := by
  unfold pairOf at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact joined_of_mem H hb
  · rw [h1, h2]; exact joined_symm H (joined_of_mem H hb)

end Pairs

/-! ### The law of priorities and representatives -/

section Law

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
variable (H : Multigraph W E)

/-- The discrete measurable structure on the non-loop originals. -/
@[instance_reducible] def nlMeas : MeasurableSpace (NL H) := ⊤

attribute [local instance] nlMeas

lemma nlDisc : DiscreteMeasurableSpace (NL H) := ⟨fun _ => trivial⟩

attribute [local instance] nlDisc

variable {H}

lemma aggJoint_isProb (hpos : ∀ a, 0 < H.cap a) :
    IsProbabilityMeasure (Section07.jointLaw (pr := prA H) (co := coA H) (fun a => hpos a.1)
      (prA_surj H)) := by
  unfold Section07.jointLaw; infer_instance

/-- **The law of the initial-tree history**: one geometric head count per aggregated pair, and one
capacity-proportional representative per pair, all independent (`Section07.jointLaw`). -/
def aggLaw (hpos : ∀ a, 0 < H.cap a) : PMF ((Pairs H → ℕ) × (Pairs H → NL H)) :=
  haveI := aggJoint_isProb hpos
  (Section07.jointLaw (pr := prA H) (co := coA H) (fun a => hpos a.1) (prA_surj H)).toPMF

lemma Ex_aggLaw (hpos : ∀ a, 0 < H.cap a) (A : Set ((Pairs H → ℕ) × (Pairs H → NL H))) :
    Ex (aggLaw hpos) (fun ω => if ω ∈ A then 1 else 0) =
      Section07.jointLaw (pr := prA H) (co := coA H) (fun a => hpos a.1) (prA_surj H) A := by
  have := aggJoint_isProb hpos
  rw [ExactMinCut.Section06.Ex_indicator_eq, ← PMF.toMeasure_apply_eq_toOuterMeasure]
  unfold aggLaw
  rw [Measure.toPMF_toMeasure]

/-- **Representatives lie in their pair's fiber almost surely.** -/
lemma aggLaw_bad (hpos : ∀ a, 0 < H.cap a) :
    Section07.jointLaw (pr := prA H) (co := coA H) (fun a => hpos a.1) (prA_surj H)
      {ω | ∃ f, prA H (ω.2 f) ≠ f} = 0 := by
  have hset : {ω : (Pairs H → ℕ) × (Pairs H → NL H) | ∃ f, prA H (ω.2 f) ≠ f} =
      (Set.univ : Set (Pairs H → ℕ)) ×ˢ
        (⋃ f : Pairs H, Function.eval f ⁻¹' {a : NL H | prA H a ≠ f}) := by
    ext ω; simp
  rw [hset]
  unfold Section07.jointLaw
  rw [Measure.prod_prod]
  have h0 : Measure.pi (fun f => (Section07.repPMF (pr := prA H) (co := coA H)
      (fun a => hpos a.1) (prA_surj H) f).toMeasure)
      (⋃ f : Pairs H, Function.eval f ⁻¹' {a : NL H | prA H a ≠ f}) = 0 := by
    refine measure_iUnion_null fun f => Measure.pi_eval_preimage_null _ ?_
    rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    rw [Set.disjoint_left]
    intro a ha hne
    rw [PMF.mem_support_iff] at ha
    apply ha
    simp only [Section07.repPMF, PMF.ofFintype_apply]
    exact ite_eq_right_iff.2 fun h => absurd h hne
  rw [h0, mul_zero]

/-- The good event for a marked set `B` of original edges: representatives in their fibers, and
no pair of priority `≥ thr λ` has its representative in `B`. -/
def GoodB (lam : ℝ) (B : Finset E) (ω : (Pairs H → ℕ) × (Pairs H → NL H)) : Prop :=
  (∀ f, prA H (ω.2 f) = f) ∧
    ¬∃ f, (ω.2 f).1 ∈ B ∧ thr lam ≤ Section07.kappa (pairG H).cap ω.1 f

/-- **(12) for the aggregated step**: with `c(B) ≤ λ`, the good event has probability `≥ .998`. -/
theorem avoid_agg (hpos : ∀ a, 0 < H.cap a) {lam : ℝ} (hlam : 0 < lam) (B : Finset E)
    (hB : ∑ b ∈ B, H.cap b ≤ lam) :
    ENNReal.ofReal (998 / 1000) ≤ Ex (aggLaw hpos) (fun ω => if GoodB lam B ω then 1 else 0) := by
  have := aggJoint_isProb hpos
  set μ := Section07.jointLaw (pr := prA H) (co := coA H) (fun a => hpos a.1) (prA_surj H)
  have hEx : Ex (aggLaw hpos) (fun ω => if GoodB lam B ω then 1 else 0) =
      μ {ω | GoodB lam B ω} := by
    rw [← Ex_aggLaw hpos]; rfl
  rw [hEx]
  set B' : Finset (NL H) := B.subtype fun a => (H.ends a).1 ≠ (H.ends a).2
  have hB' : ∑ b ∈ B', coA H b ≤ lam := by
    refine le_trans ?_ hB
    show ∑ b ∈ B', H.cap b.1 ≤ _
    rw [Finset.sum_subtype_eq_sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun b _ _ => H.cap_nonneg b
  set A := {ω : (Pairs H → ℕ) × (Pairs H → NL H) | ∃ e, ω.2 e ∈ B' ∧
        ENNReal.ofReal (1024 * lam / (2004 / 1000)) ≤
          Section07.kappa (Section07.pairCap (prA H) (coA H)) ω.1 e}
  have h12 := (eq_12 (pr := prA H) (co := coA H) (fun a => hpos a.1) (prA_surj H) B' hlam hB').2
  have hc := Section10.ofReal_le_compl μ A (by norm_num) h12
  have h1 : (1 : ℝ) - 2 / 1000 = 998 / 1000 := by norm_num
  rw [h1] at hc
  have hsub : Aᶜ ⊆ {ω | GoodB lam B ω} ∪ {ω | ∃ f, prA H (ω.2 f) ≠ f} := by
    intro ω hω
    by_cases hr : ∃ f, prA H (ω.2 f) ≠ f
    · exact Or.inr hr
    · left
      push Not at hr
      refine ⟨hr, ?_⟩
      rintro ⟨f, hfB, hk⟩
      exact hω ⟨f, by simpa [B'] using hfB, hk⟩
  calc ENNReal.ofReal (998 / 1000) ≤ μ Aᶜ := hc
    _ ≤ μ ({ω | GoodB lam B ω} ∪ {ω | ∃ f, prA H (ω.2 f) ≠ f}) := measure_mono hsub
    _ ≤ μ {ω | GoodB lam B ω} + μ {ω | ∃ f, prA H (ω.2 f) ≠ f} := measure_union_le _ _
    _ = μ {ω | GoodB lam B ω} := by rw [aggLaw_bad hpos, add_zero]

end Law

/-! ### The step -/

section Step

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] [Nonempty E]
variable (H : Multigraph W E)

/-- **The initial tree of pairs**: the Kruskal maximum spanning tree of the pair priorities
`κ_f = 2^{R_f} c_f` (identifier tie-break `ids`). -/
def aggTree (K : ℕ) (ids : List (Pairs H)) (ω : (Pairs H → ℕ) × (Pairs H → NL H)) :
    Finset (Pairs H) :=
  mstSel (pairG H) K ids (ω.1, id)

/-- **The initial-tree edges**: the representatives of the tree pairs (original edges). -/
def aggTr (K : ℕ) (ids : List (Pairs H)) (ω : (Pairs H → ℕ) × (Pairs H → NL H)) : Finset E :=
  (aggTree H K ids ω).image fun f => (ω.2 f).1

/-- **The times**: an original non-loop edge `a` carries `L/κ_{pr a}` (`L = 1024K`); loops `1`. -/
def aggTimes (K : ℕ) (ω : (Pairs H → ℕ) × (Pairs H → NL H)) (a : E) : ℝ :=
  if h : (H.ends a).1 ≠ (H.ends a).2 then timesU (pairG H).cap K (ω.1, id) (prA H ⟨a, h⟩) else 1

/-- **The deadlines** `A_a`: connection times of `a` in the initial-tree edges. -/
def aggA (K : ℕ) (ids : List (Pairs H)) (ω : (Pairs H → ℕ) × (Pairs H → NL H)) : E → ℝ :=
  connT H (aggTr H K ids ω) (aggTimes H K ω)

variable {H}

lemma aggTimes_pos {K : ℕ} (hK : 1 ≤ K) (hpos : ∀ a, 0 < H.cap a) (ω) (a : E) :
    0 < aggTimes H K ω a := by
  unfold aggTimes
  split_ifs with h
  · unfold timesU
    have := pairCap_pos hpos (prA H ⟨a, h⟩)
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    show 0 < 1024 * (K : ℝ) / (2 ^ ω.1 (prA H ⟨a, h⟩) * (pairG H).cap (prA H ⟨a, h⟩))
    positivity
  · exact one_pos

lemma aggA_pos {K : ℕ} (hK : 1 ≤ K) (hpos : ∀ a, 0 < H.cap a) (ids : List (Pairs H)) (ω)
    (a : E) : 0 < aggA H K ids ω a :=
  connT_pos (fun f _ => aggTimes_pos hK hpos ω f) a

/-- On a representative of a pair (in its fiber), the time is the pair's time. -/
lemma aggTimes_rep (K : ℕ) (ω : (Pairs H → ℕ) × (Pairs H → NL H)) (f : Pairs H)
    (hf : prA H (ω.2 f) = f) :
    aggTimes H K ω (ω.2 f).1 = timesU (pairG H).cap K (ω.1, id) f := by
  unfold aggTimes
  rw [dite_eq_left (ω.2 f).2]
  rw [show (⟨(ω.2 f).1, (ω.2 f).2⟩ : NL H) = ω.2 f from rfl, hf]

/-- **Under the good event, no initial-tree edge of `B` is introduced by `T_max`.** -/
lemma agg_avoid {K : ℕ} (hK : 1 ≤ K) (hpos : ∀ a, 0 < H.cap a) {lam : ℝ} (hlam : 0 < lam)
    (ids : List (Pairs H)) {B : Finset E} {ω} (hg : GoodB lam B ω) :
    ∀ e ∈ (aggTr H K ids ω).filter (fun a => aggTimes H K ω a ≤ xT K lam), e ∉ B := by
  intro e he heB
  obtain ⟨he1, he2⟩ := mem_filter.1 he
  obtain ⟨f, -, rfl⟩ := mem_image.1 he1
  rw [aggTimes_rep K ω f (hg.1 f)] at he2
  apply hg.2
  refine ⟨f, heB, ?_⟩
  have hc := pairCap_pos hpos f
  have := (time_le_iff (by omega) hlam hc (ω.1 f)).1 he2
  unfold Section07.kappa
  exact this

end Step

section Outer

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) {G : Multigraph V E} {p : ℝ} {K : ℕ} (lst : Finset E → List E)

/-- **The recursive step with aggregated pairs and the paper's cells.** Priorities and
representatives per pair from `aggLaw`; initial trees the representatives of the maximum spanning
tree of the pairs, at times `L/κ_f`; each original edge `a` reads `gridSet (A_a) (1024K)`. -/
def algOuterAgg (hK : 1 ≤ K) (hpos : ∀ a, 0 < G.cap a) (qc : ℝ) (ids : List (Pairs G))
    (P : ForestKernel G p) : TreeLaw G :=
  pmfMix (aggLaw hpos) fun ω => algLawSO σ lst hK
    (paper_grid_ok hK (aggA_pos hK hpos ids ω)) qc (aggTr G K ids ω) (aggTimes G K ω) P

variable {lst} in
/-- **Theorem 9.9 for the aggregated step**: the common guarantee `p/1000`. -/
theorem algOuterAgg_guarantee (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) [Nonempty V] (hK : 1 ≤ K)
    (hKn : 1000 ≤ K) (hlam : 0 < G.minCut) (hpos : ∀ a, 0 < G.cap a) (ids : List (Pairs G))
    (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * Real.exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) :
    HasCommonGuarantee G (algOuterAgg σ lst hK hpos qc ids P) (p / 1000) := by
  have hnum : p / 1000 ≤ 998 / 1000 * (p / 200 - 2 * (p / 10000)) := by nlinarith
  have hτ : ∀ ω, ∀ f ∈ aggTr G K ids ω, 0 < aggTimes G K ω f :=
    fun ω f _ => aggTimes_pos hK hpos ω f
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun C hC => ?_⟩
  · have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _ (fun ω => GoodB G.minCut B ω) (fun ω hg => ?_)
      (avoid_agg hpos hlam B hBl))
    exact alg_49SO σ hlst hK hKn (paper_grid_ok hK (aggA_pos hK hpos ids ω)) hlam P hp hp1 hR
      hbudget hq (hτ ω) hB (agg_avoid hK hpos hlam ids hg)
  · have hB' : G.capOf B ≤ 74 / 100 * G.minCut := by
      rw [show (74 : ℝ) / 100 = 37 / 50 by norm_num]; exact hB
    have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _ (fun ω => GoodB G.minCut B ω) (fun ω hg => ?_)
      (avoid_agg hpos hlam B hBl))
    exact alg_74SO σ hlst hK hKn (paper_grid_ok hK (aggA_pos hK hpos ids ω)) hlam P hp hp1 hR
      hbudget hq (hτ ω) hB' (agg_avoid hK hpos hlam ids hg)
  · have hBC : ∑ b ∈ univ.filter (G.Crosses C), G.cap b ≤ G.minCut := le_of_eq hC.2
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => GoodB G.minCut (univ.filter (G.Crosses C)) ω) (fun ω hg => ?_)
      (avoid_agg hpos hlam _ hBC))
    exact alg_cutSO σ hlst hK hKn (paper_grid_ok hK (aggA_pos hK hpos ids ω)) hlam P hp hp1 hR
      hbudget hq (hτ ω) hC (fun e he hcr => agg_avoid hK hpos hlam ids hg e he (by simp [hcr]))

end Outer

/-! ### Dropping loop cells, and the step law as the §8.2 generation -/

section Drop

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E}

/-- The loops of `G`. -/
def loops (G : Multigraph V E) : Finset E := univ.filter fun a => (G.ends a).1 = (G.ends a).2

/-- Delete the rows (edges) in `L` of a count configuration. -/
def dropRows (L : Finset E) (n : E → ℕ → ℕ) : E → ℕ → ℕ := fun a i => if a ∈ L then 0 else n a i

/-- Deadlines with loops cut at `0` (all their cells removed). -/
def dropA (L : Finset E) (A : E → ℝ) : E → ℝ := fun a => if a ∈ L then 0 else A a

/-- **Loops never need cells**: a deadline function remains valid when every loop's deadline is
set to `0`. -/
lemma deadlineOK_dropA {Tr : Finset E} {τ : E → ℝ} {A : E → ℝ} (h : DeadlineOK G Tr τ A) :
    DeadlineOK G Tr τ (dropA (loops G) A) := by
  intro a
  by_cases ha : a ∈ loops G
  · have he : (G.ends a).1 = (G.ends a).2 := (mem_filter.1 ha).2
    rw [he]; exact joined_refl G _ _
  · simpa [dropA, ha] using h a

/-- **Reading the paper cells, deleting the loops' rows, and placing them back is the cut at the
loop-dropped deadlines.** -/
lemma cutAt_dropRows {D : ℕ} (A : E → ℝ) (hA : ∀ a, 0 < A a) (hD : 0 < D) (L : Finset E)
    (c : E × ℝ → ℕ) :
    CutAt (fun b => gridSet (A b) D) (dropA L A) c (embP A D (dropRows L (readP A D c))) := by
  intro a p
  have key := cutAt_embP_readP A hA hD c a p
  by_cases haL : a ∈ L
  · have hA0 : dropA L A a = 0 := by simp [dropA, haL]
    rw [hA0]
    by_cases hp : p ∈ gridSet (A a) D
    · have hp0 : ¬p ≤ 0 := not_le.2 ((isGrid_gridSet (hA a) hD).pos p hp)
      rw [ite_eq_right hp0]
      rw [cv_eq_of_mem (Γ := fun b => gridSet (A b) D) hp]
      unfold embP dropRows
      split_ifs <;> rfl
    · simp [cv, hp]
  · have hA' : dropA L A a = A a := by simp [dropA, haL]
    rw [hA', ← key]
    unfold cv embP dropRows
    simp [haL]

variable (σ : E ≃ E) {K : ℕ} {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

include hlst in
/-- **The step law as the §8.2 generation with loops dropped.** With the paper grids, deadlines
`A` satisfying `DeadlineOK`: the step law is the law of the §8.2 counts (independent Poisson on the
paper cells, means `paperMean`) with every loop's counts deleted, placed on their cells and pushed
through the selection. -/
theorem algLawSO_eq_paper_drop (hK : 1 ≤ K) (A : E → ℝ) (hA : ∀ a, 0 < A a) (qc : ℝ)
    (Tr : Finset E) (τ : E → ℝ) (hdl : DeadlineOK G Tr τ A) {p : ℝ} (P : ForestKernel G p)
    (S : Set (Finset E)) :
    (algLawSO σ lst hK (paper_grid_ok hK hA) qc Tr τ P).μ S =
      ∫⁻ n, kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc
          (fun b => gridSet (A b) (1024 * K)) Tr τ
          (embP A (1024 * K) (dropRows (loops G) n))) S
        ∂(TZero.lowLaw (paperMean G.cap A (1024 * K))) := by
  have hD : 1 ≤ 1024 * K := by omega
  have hD0 : 0 < 1024 * K := hD
  set Γ : E → Set ℝ := fun b => gridSet (A b) (1024 * K)
  rw [algLawSO_apply σ hlst hK (paper_grid_ok hK hA) qc Tr τ P S]
  have hfin : ∀ᵐ c ∂(cellLaw Γ G.cap), ∀ y, (occSet Γ c y).Finite := by
    have h := ae_all_iff.2 fun n : ℕ => ae_occSet_finite (paper_grid_ok hK hA) (mesh_lt_one hK)
      G.cap_nonneg (x := (n : ℝ) + 1) (by positivity)
    filter_upwards [h] with c hc
    exact occSet_finite_of_nat hc
  have h1 : (fun c => kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc Γ Tr τ c) S)
      =ᵐ[cellLaw Γ G.cap] fun c => kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc
        Γ Tr τ (embP A (1024 * K) (dropRows (loops G) (readP A (1024 * K) c)))) S := by
    filter_upwards [hfin] with c hc
    exact kerL_selListAllO_cut hlst (deadlineOK_dropA hdl)
      (cutAt_dropRows A hA hD0 (loops G) c) K qc hc P S
  rw [lintegral_congr_ae h1]
  have hmeas := measurable_readP (E := E) A (1024 * K)
  have hmap := cellLaw_map_readP G.cap A hA hD
  have hF : AEMeasurable (fun n => kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc
      Γ Tr τ (embP A (1024 * K) (dropRows (loops G) n))) S)
      (TZero.lowLaw (paperMean G.cap A (1024 * K))) :=
    aemeasurable_of_countable finSupp_countable
      (lowLaw_paper_finSupp_compl G.cap A hD0 fun a => mul_nonneg (G.cap_nonneg a) (hA a).le) _
  rw [← hmap] at hF ⊢
  rw [lintegral_map' hF hmeas.aemeasurable]

end Drop

section Apply

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E}

/-- Connectivity in the pair graph transfers to the representatives. -/
lemma joined_pair_to_reps (ω : (Pairs G → ℕ) × (Pairs G → NL G))
    (hf : ∀ f, prA G (ω.2 f) = f) {T : Finset (Pairs G)} {u v : V}
    (h : (pairG G).Joined T u v) : G.Joined (T.image fun f => (ω.2 f).1) u v := by
  have hg : ∀ g ∈ T, G.Joined (T.image fun f => (ω.2 f).1)
      ((pairG G).ends g).1 ((pairG G).ends g).2 := by
    intro g hgT
    have hmem : (ω.2 g).1 ∈ T.image fun f => (ω.2 f).1 := mem_image_of_mem _ hgT
    refine joined_of_pairOf_eq hmem ?_
    show pairOf G (rep0 G g).1 = _
    rw [pairOf_rep0]
    have := congrArg Subtype.val (hf g)
    exact this.symm
  induction h with
  | refl => exact joined_refl G _ _
  | tail _ hab ih =>
    obtain ⟨g, hgT, h1 | h1⟩ := hab
    · have h2 := hg g hgT; rw [h1] at h2; exact joined_trans G ih h2
    · have h2 := hg g hgT; rw [h1] at h2; exact joined_trans G ih (joined_symm G h2)

/-- **The representatives join the ends of every original edge** (representatives in their fibers,
`ids` listing every pair). -/
lemma aggTr_joined {K : ℕ} {ids : List (Pairs G)} (hids : ∀ f, f ∈ ids)
    (ω : (Pairs G → ℕ) × (Pairs G → NL G)) (hf : ∀ f, prA G (ω.2 f) = f) (a : E) :
    G.Joined (aggTr G K ids ω) (G.ends a).1 (G.ends a).2 := by
  by_cases ha : (G.ends a).1 = (G.ends a).2
  · rw [ha]; exact joined_refl G _ _
  · set f := prA G ⟨a, ha⟩
    have : Nonempty (Pairs G) := ⟨f⟩
    have h1 := mstSel_joined (pairG G) K hids (ω.1, id) f
    have h2 := joined_pair_to_reps ω hf h1
    -- the pair graph's ends of `f` are the ends of `rep0 f`, which has the same pair as `a`
    have hp : pairOf G (rep0 G f).1 = pairOf G a := by rw [pairOf_rep0]; rfl
    show G.Joined (aggTr G K ids ω) _ _
    unfold pairOf at hp
    rcases Sym2.eq_iff.1 hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2]; exact h2
    · rw [← e1, ← e2]; exact joined_symm G h2

/-- Configurations of positive probability have their representatives in their fibers. -/
lemma fiber_of_pos (hpos : ∀ a, 0 < G.cap a) {ω : (Pairs G → ℕ) × (Pairs G → NL G)}
    (hω : aggLaw hpos ω ≠ 0) : ∀ f, prA G (ω.2 f) = f := by
  by_contra hb
  push Not at hb
  apply hω
  let _ : MeasurableSpace (NL G) := nlMeas G
  have _ : DiscreteMeasurableSpace (NL G) := nlDisc G
  unfold aggLaw
  rw [Measure.toPMF_apply]
  exact measure_mono_null (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hb)
    (aggLaw_bad hpos)

variable (σ : E ≃ E) {p : ℝ} {K : ℕ} {lst : Finset E → List E}

/-- **The aggregated step's law is the §8.2 generation pushed through the selection**: average
over the initial-tree history `ω` (`aggLaw`: pair priorities and representatives) of the
expectation over the §8.2 counts (independent Poisson on the paper cells of every original edge,
means `c_a A_a 2^{−r−1}/D`, loops' counts deleted) of the selection's kernel. -/
theorem algOuterAgg_apply (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (hK : 1 ≤ K)
    (hpos : ∀ a, 0 < G.cap a) (qc : ℝ) {ids : List (Pairs G)} (hids : ∀ f, f ∈ ids)
    (P : ForestKernel G p) (S : Set (Finset E)) :
    (algOuterAgg σ lst hK hpos qc ids P).μ S =
      Ex (aggLaw hpos) fun ω => ∫⁻ n, kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst
          G K qc (fun b => gridSet (aggA G K ids ω b) (1024 * K)) (aggTr G K ids ω)
          (aggTimes G K ω) (embP (aggA G K ids ω) (1024 * K) (dropRows (loops G) n))) S
        ∂(TZero.lowLaw (paperMean G.cap (aggA G K ids ω) (1024 * K))) := by
  unfold algOuterAgg
  rw [pmfMix_apply]
  unfold ExactMinCut.Probability.Ex
  refine tsum_congr fun ω => ?_
  by_cases hω : aggLaw hpos ω = 0
  · rw [hω, zero_mul, zero_mul]
  · congr 1
    exact algLawSO_eq_paper_drop σ hlst hK _ (aggA_pos hK hpos ids ω) qc _ _
      (deadlineOK_connT (aggTr_joined hids ω (fiber_of_pos hpos hω))) P S

end Apply

end

end ExactMinCut.AggStep

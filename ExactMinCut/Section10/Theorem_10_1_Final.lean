import Mathlib
import ExactMinCut.Section10.Theorem_10_1
import ExactMinCut.Section10.Avoidance
import ExactMinCut.Section06.Base_Distribution3

/-!
# Theorem 10.1 for every multigraph: the recursive tree laws by depth

Paper reference: §10, Theorem 10.1 ("starting from the base distribution of Lemma 6.1 and applying
Theorem 9.9 `s` times gives a distribution with common guarantee `p_s = (1/200)·1000^{−s}`").

`Theorem_10_1.lean` proves the induction for an abstract class `AdmAt` whose depth-`(r+1)` members
are required to carry `StepData` and to have all selected quotients admissible at depth `r`. That
class cannot be closed under the recursion as stated: a selected quotient may collapse to a single
vertex (then `λ = 0`, so it carries no `StepData`), contraction creates loops (the base class
`BaseClass` presents only loopless graphs), and the base class demands a literal equality
`H = origGraph …` although the aggregate pair graph sorts the ends of every edge. This file
replaces the abstract class by a concrete one and builds the laws explicitly.

**The class.** `Good H`: `H` has a vertex, all capacities are positive, and either `H` has exactly
one vertex or `λ(H) > 0`. Loops are allowed.
* `good_quotient`: `Good` is closed under every quotient along a surjection (so under every
  selected contraction `H / CQ(selF …)`): capacities are unchanged, and a quotient with at least
  two vertices has `λ ≥ λ(H) > 0` by (10).

**Relabelling.** `Relabel H H' j`: `H'` is `H` with its loops deleted and the ends of each edge
possibly swapped, along an embedding `j` of edge types. Spanning trees, cut capacities, the
minimum cut and minimum cuts correspond, and a tree law of `H'` pushed forward along `j` keeps
its common guarantee (`Relabel.guarantee`).

**The base level** (`base_good`). A good graph with one vertex has the point law at `∅`
(`diracLaw`, guarantee `1` for every event). A good graph with `λ > 0` has at least two vertices;
its loop-deleted graph `loopDel H` is loopless with positive capacities, so the Section 6
procedure applies (`base_distribution_choices`, `bracket_agg`, `base_guarantee`, with explicit
`L`, `L_s` and the approximation `a = sampMin`, which lies within Matula's guarantee), and the
resulting law of the original multigraph of the pair graph relabels to a law of `H` with common
guarantee `1/200`.

**The recursion** (`lawAt`). One constant `towerC` (from `step_budget`). For depths `r < s`:
`lawAt (r+1) H` is, when `λ(H) > 0`, the mixture `outerLaw` over the slot process of the step data
`stepDataAt` (built by `stepData_of_jointLaw`, with grids `gridSet 1 (1024K)`, `t₀ = 1/(1000λ)`,
pairs = edges, and the initial-tree set `tp H` given by an arbitrary selector `tp`), whose
predecessor kernel on every selected quotient is `lawAt r` of that quotient; when `H` has one
vertex it is the point law at `∅`. The guarantee is carried along the recursion.
* `theorem_10_1_final`: every multigraph with positive capacities and `λ > 0` has, at depth `s`,
  the law `lawAt s` with common guarantee `targetProb s = (1/200)·1000^{−s}`.
* `lawAt_succ_of_pos`: at depth `r+1` with `λ > 0`, `lawAt` is literally the mixture over the
  step's slot process of the lifted depth-`r` laws of the selected quotients.
* `good_solvable`: the class `Good` is `Solvable` with `targetProb r` for every `r ≤ s`.

**What this does and does not show.**
* The existential statement `good_solvable` alone is weak: since `targetProb r ≤ 1/200`, it
  already follows from the base level by monotonicity. The content is `lawAt`: the law at each
  depth is the recursive mixture of the previous depth's laws, as in the algorithm.
* The initial-tree selector `tp` is deterministic per graph (any choice works, including `∅`); in
  the algorithm the initial trees are drawn from the predecessor law. The base law at depth `0` is
  chosen among the laws `base_guarantee` provides (it is the repaired Section 6 output, but the
  statement exposes only its guarantee). The work cap and vertex-count bookkeeping (needed only for
  running time) are not part of the laws.
-/

namespace ExactMinCut.Section10

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Probability
open scoped ENNReal

noncomputable section

/-! ## Relabelling along an embedding of edge types -/

section Relabel

variable {V E E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype E']
  [DecidableEq E']

/-- `H'` is `H` with loops deleted and ends possibly swapped, along the embedding `j`. -/
structure Relabel (H : Multigraph V E) (H' : Multigraph V E') (j : E' ↪ E) : Prop where
  ends : ∀ e, H'.ends e = H.ends (j e) ∨ H'.ends e = (H.ends (j e)).swap
  cap : ∀ e, H'.cap e = H.cap (j e)
  loop : ∀ a, (∀ e, j e ≠ a) → (H.ends a).1 = (H.ends a).2

variable {H : Multigraph V E} {H' : Multigraph V E'} {j : E' ↪ E}

lemma Relabel.crosses (hR : Relabel H H' j) (S : Finset V) (e : E') :
    H'.Crosses S e ↔ H.Crosses S (j e) := by
  unfold Multigraph.Crosses
  rcases hR.ends e with h | h
  · rw [h]
  · rw [h, Prod.fst_swap, Prod.snd_swap]; exact ne_comm

lemma Relabel.boundary (hR : Relabel H H' j) (S : Finset V) :
    H.boundary S = (H'.boundary S).map j := by
  ext a
  simp only [Multigraph.boundary, mem_filter, mem_univ, true_and, mem_map]
  constructor
  · intro ha
    by_cases hr : ∃ e, j e = a
    · obtain ⟨e, rfl⟩ := hr; exact ⟨e, (hR.crosses S e).2 ha, rfl⟩
    · push Not at hr
      exfalso
      unfold Multigraph.Crosses at ha
      rw [hR.loop a hr] at ha
      exact ha rfl
  · rintro ⟨e, he, rfl⟩; exact (hR.crosses S e).1 he

lemma Relabel.capOf_map (hR : Relabel H H' j) (F : Finset E') :
    H.capOf (F.map j) = H'.capOf F := by
  unfold Multigraph.capOf
  rw [sum_map]
  exact sum_congr rfl fun e _ => (hR.cap e).symm

lemma Relabel.cutCap (hR : Relabel H H' j) (S : Finset V) : H.cutCap S = H'.cutCap S := by
  unfold Multigraph.cutCap
  rw [hR.boundary, hR.capOf_map]

lemma Relabel.minCut (hR : Relabel H H' j) : H.minCut = H'.minCut := by
  have h : H.cutCap = H'.cutCap := funext hR.cutCap
  unfold Multigraph.minCut
  rw [h]

lemma Relabel.isMinCut (hR : Relabel H H' j) {S : Finset V} (h : H.IsMinCut S) :
    H'.IsMinCut S :=
  ⟨h.1, by rw [← hR.cutCap, ← hR.minCut]; exact h.2⟩

lemma pair_swap_iff {p q : V × V} (h : q = p ∨ q = p.swap) (a b : V) :
    (q = (a, b) ∨ q = (b, a)) ↔ (p = (a, b) ∨ p = (b, a)) := by
  obtain ⟨x, y⟩ := p
  rcases h with rfl | rfl
  · exact Iff.rfl
  · simp only [Prod.swap_prod_mk, Prod.mk.injEq]; tauto

lemma Relabel.joined (hR : Relabel H H' j) (F : Finset E') (u v : V) :
    H.Joined (F.map j) u v ↔ H'.Joined F u v := by
  have hrel : (fun a b => ∃ e ∈ F.map j, H.ends e = (a, b) ∨ H.ends e = (b, a)) =
      (fun a b => ∃ e ∈ F, H'.ends e = (a, b) ∨ H'.ends e = (b, a)) := by
    funext a b
    apply propext
    simp only [mem_map]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, h⟩; exact ⟨e, he, (pair_swap_iff (hR.ends e) a b).2 h⟩
    · rintro ⟨e, he, h⟩; exact ⟨j e, ⟨e, he, rfl⟩, (pair_swap_iff (hR.ends e) a b).1 h⟩
  unfold Multigraph.Joined
  rw [hrel]

lemma Relabel.isSpanningTree (hR : Relabel H H' j) {F : Finset E'} (hF : H'.IsSpanningTree F) :
    H.IsSpanningTree (F.map j) := by
  refine ⟨fun u v => (hR.joined F u v).2 (hF.1 u v), ?_, ?_⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := mem_map.1 ha
    have := hF.2.1 e he
    rcases hR.ends e with h | h
    · rw [h] at this; exact this
    · rw [h] at this; exact fun h' => this h'.symm
  · rw [card_map]; exact hF.2.2

lemma measurable_finset_fun {α β : Type*} (f : Finset α → Finset β) : Measurable f :=
  fun _ _ => trivial

/-- The pushforward of a tree law of `H'` along `j`. -/
def Relabel.law (hR : Relabel H H' j) (L : TreeLaw H') : TreeLaw H where
  μ := L.μ.map (Finset.map j)
  isProb := by
    have := L.isProb
    exact (Measure.isProbabilityMeasure_map_iff (measurable_finset_fun _).aemeasurable).2
      inferInstance
  spanning := by
    rw [ae_map_iff (measurable_finset_fun _).aemeasurable trivial]
    filter_upwards [L.spanning] with T hT using hR.isSpanningTree hT

lemma Relabel.law_real (hR : Relabel H H' j) (L : TreeLaw H') (A : Set (Finset E)) :
    (hR.law L).μ.real A = L.μ.real ((Finset.map j) ⁻¹' A) := by
  simp only [Relabel.law, measureReal_def]
  rw [Measure.map_apply (measurable_finset_fun _) trivial]

/-- **Relabelling keeps the common guarantee.** -/
theorem Relabel.guarantee (hR : Relabel H H' j) (L : TreeLaw H') {p : ℝ}
    (hg : HasCommonGuarantee H' L p) : HasCommonGuarantee H (hR.law L) p := by
  have hcapB : ∀ B : Finset E, H'.capOf (B.preimage j j.injective.injOn) ≤ H.capOf B := by
    intro B
    rw [← hR.capOf_map]
    unfold Multigraph.capOf
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => H.cap_nonneg _
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_map.1 hx
    exact mem_preimage.1 he
  have hinter : ∀ (T : Finset E') (B : Finset E),
      T.map j ∩ B = (T ∩ B.preimage j j.injective.injOn).map j := by
    intro T B
    ext x
    simp only [mem_inter, mem_map, mem_preimage]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hx⟩; exact ⟨e, ⟨he, hx⟩, rfl⟩
    · rintro ⟨e, ⟨he, hx⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩, hx⟩
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun S hS => ?_⟩
  · rw [hR.law_real]
    have := hg.1 _ ((hcapB B).trans (by rw [← hR.minCut]; exact hB))
    convert this using 2
    ext T
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, hinter, map_eq_empty]
  · rw [hR.law_real]
    have := hg.2.1 _ ((hcapB B).trans (by rw [← hR.minCut]; exact hB))
    convert this using 2
    ext T
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hinter, card_map]
  · rw [hR.law_real]
    have := hg.2.2 S (hR.isMinCut hS)
    convert this using 2
    ext T
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hR.boundary, ← map_inter, card_map]

end Relabel

/-! ## One vertex: the point law at `∅` -/

section Dirac

variable {W E : Type*} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

lemma spanning_empty (H : Multigraph W E) (h : Fintype.card W = 1) : H.IsSpanningTree ∅ := by
  have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.1 h.le
  refine ⟨fun u v => ?_, by simp, by simp [h]⟩
  rw [Subsingleton.elim u v]
  exact Relation.ReflTransGen.refl

/-- The point law at the empty tree (the spanning tree of a one-vertex graph). -/
def diracLaw (H : Multigraph W E) (h : Fintype.card W = 1) : TreeLaw H where
  μ := Measure.dirac ∅
  isProb := inferInstance
  spanning := (ae_dirac_iff (p := fun T => H.IsSpanningTree T)
    MeasurableSpace.measurableSet_top).2 (spanning_empty H h)

lemma diracLaw_guarantee (H : Multigraph W E) (h : Fintype.card W = 1) {p : ℝ} (hp : p ≤ 1) :
    HasCommonGuarantee H (diracLaw H h) p := by
  have key : ∀ A : Set (Finset E), ∅ ∈ A → p ≤ (diracLaw H h).μ.real A := by
    intro A hA
    simp only [diracLaw, measureReal_def, Measure.dirac_apply_of_mem hA, ENNReal.toReal_one]
    exact hp
  exact ⟨fun B _ => key _ (by simp), fun B _ => key _ (by simp), fun S _ => key _ (by simp)⟩

end Dirac

/-! ## The class of good graphs -/

section Good

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Good graphs**: a vertex, positive capacities, and one vertex or a positive minimum cut. -/
def Good {W : Type*} [Fintype W] [DecidableEq W] (H : Multigraph W E) : Prop :=
  Nonempty W ∧ (∀ e, 0 < H.cap e) ∧ (Fintype.card W = 1 ∨ 0 < H.minCut)

lemma one_lt_card_of_minCut_pos {W : Type*} [Fintype W] [DecidableEq W] {H : Multigraph W E}
    (h : 0 < H.minCut) : 1 < Fintype.card W := by
  by_contra hc
  push Not at hc
  have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.1 hc
  have : ¬(Multigraph.cuts (V := W)).Nonempty := by
    rintro ⟨S, hS⟩
    simp only [Multigraph.cuts, mem_filter, mem_univ, true_and] at hS
    obtain ⟨⟨x, hx⟩, hne⟩ := hS
    apply hne
    ext y
    simp [Subsingleton.elim y x, hx]
  unfold Multigraph.minCut at h
  simp [this] at h

lemma card_one_of_good {W : Type*} [Fintype W] [DecidableEq W] {H : Multigraph W E}
    (hH : Good H) (hlam : ¬0 < H.minCut) : Fintype.card W = 1 :=
  hH.2.2.resolve_right hlam

/-- **`Good` is closed under quotients along surjections** (in particular under every selected
contraction). -/
lemma good_quotient {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    {H : Multigraph W E} (hH : Good H) {π : W → W'} (hπ : Function.Surjective π) :
    Good (H.quotient π) := by
  obtain ⟨⟨w⟩, hc, hm⟩ := hH
  refine ⟨⟨π w⟩, fun e => hc e, ?_⟩
  have h1 : 1 ≤ Fintype.card W' := Fintype.card_pos_iff.2 ⟨π w⟩
  have hle : Fintype.card W' ≤ Fintype.card W := Fintype.card_le_of_surjective π hπ
  rcases hm with h | h
  · left; omega
  · by_cases h2 : Fintype.card W' = 1
    · exact Or.inl h2
    · exact Or.inr (lt_of_lt_of_le h (H.minCut_le_minCut_quotient hπ (by omega)))

end Good

/-! ## The base level for good graphs -/

section Base

variable {E : Type} [Fintype E] [DecidableEq E]

/-- `H` with its loops deleted. -/
def loopDel {W : Type*} [Fintype W] [DecidableEq W] (H : Multigraph W E) :
    Multigraph W {e : E // (H.ends e).1 ≠ (H.ends e).2} where
  ends e := H.ends e.1
  cap e := H.cap e.1
  cap_nonneg e := H.cap_nonneg e.1

lemma matSort_ends {V : Type} [Fintype V] [DecidableEq V] {a b : V} {p : MatAE V}
    (h : matSort a b = some p) : p.1 = (a, b) ∨ p.1 = (b, a) := by
  unfold matSort at h
  by_cases h1 : matRk a < matRk b
  · simp only [h1, dite_true, Option.some.injEq] at h
    left; rw [← h]
  · by_cases h2 : matRk b < matRk a
    · simp only [h1, h2, dite_true, dite_false, Option.some.injEq] at h
      right; rw [← h]
    · simp [h1, h2] at h

/-- **The base level for good graphs**: common guarantee `targetProb 0 = 1/200`. -/
theorem base_good {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H) :
    ∃ L : TreeLaw H, HasCommonGuarantee H L (targetProb 0) := by
  have h0 : targetProb 0 = 1 / 200 := by simp [targetProb]
  obtain ⟨hne, hpos, h1 | hlam⟩ := hH
  · exact ⟨diracLaw H h1, diracLaw_guarantee H h1 (by rw [h0]; norm_num)⟩
  have := hne
  have hV := one_lt_card_of_minCut_pos hlam
  set Go := loopDel H with hGo
  have hloop : ∀ a, (Go.ends a).1 ≠ (Go.ends a).2 := fun a => a.2
  have hposo : ∀ a, 0 < Go.cap a := fun a => hpos a.1
  have hR0 : Relabel H Go (Function.Embedding.subtype _) :=
    ⟨fun _ => Or.inl rfl, fun _ => rfl, fun a ha => by
      by_contra h; exact ha ⟨a, h⟩ rfl⟩
  have hlamo : 0 < Go.minCut := by rw [← hR0.minCut]; exact hlam
  obtain ⟨⟨ord, hinj, hMA⟩, Tm, hTm, f, hf, hmin⟩ :=
    Section06.base_distribution_choices Go hloop hV hlamo
  obtain ⟨hwl, hTl⟩ := Section06.bracket_agg Go hloop hV hTm hf hmin
  have hw : 0 < (Section06.aggG Go hloop).cap f := Section06.agg_cap_pos Go hloop hposo f
  have hlamG : 0 < (Section06.aggG Go hloop).minCut := by
    rw [Section06.minCut_agg]; exact hlamo
  set n : ℝ := (Fintype.card W : ℝ)
  set L : ℕ := max 32000 ⌈2 * 5120000 * Real.log (2 * 5120000 * (n - 1) / (1 / 4000))⌉₊
  have hL : 32000 ≤ L := le_max_left _ _
  have hLc : 2 * 5120000 * Real.log (2 * 5120000 * (n - 1) / (1 / 4000)) ≤ L :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  set Ls : ℝ := 20 * Real.log (8000 * ((Section06.scaleT Go : ℕ) + 1) * n ^ 4)
  have hsm : ∀ i ω, 0 ≤ Section06.sampMin (Section06.aggG Go hloop) ord hV
      (2 ^ i * (Section06.aggG Go hloop).cap f) Ls ω :=
    fun i ω => le_inf' _ _ fun S _ => Nat.cast_nonneg _
  obtain ⟨Lw, hLw⟩ := base_guarantee (Section06.aggG Go hloop) L hinj
    (Section06.agg_loopless Go hloop) (Section06.agg_simple Go hloop) hV (c := Go.cap) hposo
    (Section06.aggPair_surj Go hloop) hMA hlamG hL (fun e => Section06.agg_cap Go hloop e) hw
    (Section06.scaleT_pos Go) hwl hTl le_rfl
    (fun i ω => Section06.sampMin (Section06.aggG Go hloop) ord hV
      (2 ^ i * (Section06.aggG Go hloop).cap f) Ls ω)
    (fun i ω => le_rfl) (fun i ω => by have := hsm i ω; linarith) hLc
  have hR : Relabel H (Section06.origGraph (Section06.aggG Go hloop) (Section06.aggPair Go hloop)
      Go.cap hposo) (Function.Embedding.subtype _) := by
    refine ⟨fun e => ?_, fun _ => rfl, hR0.loop⟩
    have hs := matSort_ends (Section06.aggPairV_spec Go hloop e)
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr h
  exact ⟨hR.law Lw, by rw [h0]; exact hR.guarantee Lw (by convert hLw)⟩

end Base

/-! ## The recursive laws by depth -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- A law with common guarantee `p` for every good graph. -/
abbrev Family (E : Type) [Fintype E] [DecidableEq E] (p : ℝ) :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E), Good H →
    {L : TreeLaw H // HasCommonGuarantee H L p}

/-- The base family (Section 6, relabelled). -/
def baseFam : Family E (targetProb 0) := fun _ _ _ H hH =>
  ⟨(base_good H hH).choose, (base_good H hH).choose_spec⟩

/-- The constant of the recursion (from `step_budget`). -/
def towerC : ℕ := step_budget.choose

lemma towerC_ge : 1000 ≤ towerC := step_budget.choose_spec.1

lemma one_le_Kof (s r : ℕ) (v : ℕ → ℕ) : 1 ≤ Kof towerC s r v := by
  unfold Kof
  have := towerC_ge
  nlinarith

lemma one_le_Rof {s r : ℕ} (v : ℕ → ℕ) (h : r < s) : 1 ≤ Rof s r v := by
  obtain ⟨k, hk⟩ : ∃ k, s - r = k + 1 := ⟨s - r - 1, by omega⟩
  unfold Rof
  rw [hk, iterLog_succ]
  have h2 : (2 : ℝ) ≤ ((max 2 (Nat.clog 2 (iterLog k (v r))) : ℕ) : ℝ) := by
    exact_mod_cast le_max_left _ _
  exact one_le_pow₀ (by linarith)

lemma grid_ok (K : ℕ) (hK : 1 ≤ K) :
    IsGrid (1 / (1024 * (K : ℝ) + 1)) (gridSet 1 (1024 * K)) := by
  have h := isGrid_gridSet (A := 1) one_pos (D := 1024 * K) (by omega)
  rwa [show ((1024 * K : ℕ) : ℝ) = 1024 * (K : ℝ) by push_cast; ring] at h

/-- **The step data at depth `r`** (Avoidance: schedule law from (12), grids `gridSet 1 (1024K)`,
`t₀ = 1/(1000λ)`, pairs = edges, initial-tree set `Tp`). -/
def stepDataAt (Tp : Finset E) (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hpos : ∀ e, 0 < H.cap e) (hlam : 0 < H.minCut) :
    StepData H (Kof towerC s r v) (Rof s r v) :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  stepData_of_jointLaw H (Kof towerC s r v) (Rof s r v)
    (fun _ => gridSet 1 (1024 * Kof towerC s r v)) (1 / (1000 * H.minCut)) (id : E → E) hpos
    (fun f => ⟨f, rfl⟩) 0 Tp hlam (one_le_Kof s r v) (one_le_Rof v hrs)
    (fun _ => grid_ok _ (one_le_Kof s r v)) (by positivity)
    (by field_simp; norm_num)

/-- The predecessor kernel on every selected quotient, from a family. -/
def famKernel {p : ℝ} (prev : Family E p) {W : Type} [Fintype W] [DecidableEq W]
    {H : Multigraph W E} (hH : Good H) (S : Schedule E) : PredKernel H S p where
  law h b i := (prev _ (H.quotient (Quotient.mk (jSetoid H (selF H S h b i))))
    (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩))).1
  guar h b i := (prev _ (H.quotient (Quotient.mk (jSetoid H (selF H S h b i))))
    (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩))).2

lemma Kof_pos (s r : ℕ) (v : ℕ → ℕ) : 0 < Kof towerC s r v := one_le_Kof s r v

/-- The guarantee of one recursive step (Theorem 9.9 for the mixture). -/
lemma stepGuar (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) {W : Type}
    [Fintype W] [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H)
    (hlam : 0 < H.minCut) :
    HasCommonGuarantee H
      (outerLaw (K := Kof towerC s r v) (stepDataAt (tp H) s r v hrs H hH.2.1 hlam).ν
        (fun ω => famKernel prev hH ((stepDataAt (tp H) s r v hrs H hH.2.1 hlam).S ω))
        (stepDataAt (tp H) s r v hrs H hH.2.1 hlam).M (Kof_pos s r v))
      (targetProb (r + 1)) := by
  set D := stepDataAt (tp H) s r v hrs H hH.2.1 hlam
  have hKn : 1000 ≤ Kof towerC s r v := by
    unfold Kof; have := towerC_ge; nlinarith
  have hb := step_budget.choose_spec.2 s r (v r) hrs (targetProb r) le_rfl
  have hg := outerLaw_guarantee (S := D.S) (K := Kof towerC s r v) (targetProb_pos r).le
    (targetProb_le_one r) D.ν (fun ω => famKernel prev hH (D.S ω)) hKn rfl D.hlam
    D.hlo D.hhi D.hmesh D.ht0 D.hmono D.ht0small D.hTlo D.hThi D.hR D.hq
    (by unfold Kof Rof; exact hb) D.hvB D.hvC D.havoidB D.havoidC
  rw [targetProb_succ]
  exact hg

/-- **One recursive step on families**: the mixture over the step's slot process of the
predecessor laws of the selected quotients (point law on one-vertex graphs). -/
def stepFam (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨outerLaw (K := Kof towerC s r v) (stepDataAt (tp H) s r v hrs H hH.2.1 hlam).ν
        (fun ω => famKernel prev hH ((stepDataAt (tp H) s r v hrs H hH.2.1 hlam).S ω))
        (stepDataAt (tp H) s r v hrs H hH.2.1 hlam).M (Kof_pos s r v),
      stepGuar tp s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam),
      diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

/-- **The laws by depth**: the base family at depth `0`, one recursive step per depth. -/
def lawAt (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFam
  | r + 1, h => stepFam tp s r v (by omega) (lawAt tp s v r (by omega))

/-- **Theorem 10.1 for every multigraph.** For every multigraph with positive capacities and
`λ > 0` and every depth `s`, the recursive law `lawAt s` has common guarantee
`targetProb s = (1/200)·1000^{−s}`. -/
theorem theorem_10_1_final
    (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E)
    (hpos : ∀ e, 0 < H.cap e) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H
      (lawAt tp s v s le_rfl W H
        ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
          Or.inr hlam⟩).1
      (targetProb s) :=
  (lawAt tp s v s le_rfl W H _).2

/-- **The law at depth `r+1` is the recursive mixture**: for `λ > 0` it is `outerLaw` over the
step's slot process, with predecessor kernel `lawAt r` on every selected quotient. -/
theorem lawAt_succ_of_pos
    (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAt tp s v (r + 1) h W H hH).1 =
      outerLaw (K := Kof towerC s r v) (stepDataAt (tp H) s r v (by omega) H hH.2.1 hlam).ν
        (fun ω => famKernel (lawAt tp s v r (by omega)) hH
          ((stepDataAt (tp H) s r v (by omega) H hH.2.1 hlam).S ω))
        (stepDataAt (tp H) s r v (by omega) H hH.2.1 hlam).M (Kof_pos s r v) := by
  show (stepFam tp s r v _ (lawAt tp s v r _) W H hH).1 = _
  unfold stepFam
  simp only [hlam, ↓reduceDIte]

/-- The class of good graphs is solvable with `targetProb r` at every depth `r ≤ s`
(existential form; see the module docstring for why the explicit `lawAt` is the content). -/
theorem good_solvable (r : ℕ) :
    Solvable.{0} (E := E) (fun _ _ _ H => Good H) (targetProb r) := by
  intro W _ _ H hH
  exact ⟨(lawAt (fun _ => ∅) r (fun _ => 0) r le_rfl W H hH).1,
    (lawAt (fun _ => ∅) r (fun _ => 0) r le_rfl W H hH).2⟩

end Tower

end

end ExactMinCut.Section10

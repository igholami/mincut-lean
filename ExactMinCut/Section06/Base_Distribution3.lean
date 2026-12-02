import Mathlib
import ExactMinCut.Section06.Base_Distribution2
import ExactMinCut.Section06.ScaleBracket
import ExactMinCut.Graph.MatulaRec
import ExactMinCut.Graph.KKT

/-!
# The base tree distribution, part 3: the aggregate pair graph and the scale bracket

Paper reference: §6.1–6.2. "Aggregate parallel edges into pairs … Compute any maximum spanning tree
for the aggregate capacities, and let `w` be its least edge capacity. Then `w ≤ λ ≤ s w`."

This file discharges the last structural hypotheses of `base_distribution_cor_6_2'`.

* **The pair graph is built from the original multigraph.** For an original loopless multigraph
  `Go` with positive capacities, `AggE Go` is the set of unordered vertex pairs used by at least one
  original edge, `aggPair` sends an original edge to its pair, and `aggG` is the pair graph with
  aggregate capacities `pcap`. It is loopless (`agg_loopless`), simple (`agg_simple`), every pair
  has an original edge (`aggPair_surj`, by construction), every pair has positive capacity
  (`agg_cap_pos`), and every cut has the same capacity as in `Go` (`cutCap_agg`), so
  `λ(aggG) = λ(Go)` (`minCut_agg`).
* **The bracket.** `λ > 0` makes the graph connected (`spans_of_minCut_pos`), so a maximum spanning
  tree of the pair graph exists (`exists_maxST_agg`) and has a least edge `f` (`exists_least`). With
  `w = c(f)` and `T = ⌈log₂(16 s)⌉ + 1` (`scaleT`, `s` the number of pairs), `scale_bracket` gives
  `w ≤ λ` and `16 λ ≤ 2^T w` (`bracket_agg`). An MA order exists (`exists_MAOrder`).
* **`base_distribution`.** For every loopless original multigraph with positive capacities, at least
  two vertices and `λ > 0`, every MA order, every maximum spanning tree and least tree edge, and
  every approximation with Matula's guarantee, the composed Section 6 procedure returns a set `T` of
  original edges with Corollary 6.2's three bounds. The only remaining hypotheses are the parameter
  conditions `L ≥ 32000`, the `L_choice` bound on `L` (`δ₂ = 1/4000`) and
  `L_s ≥ 20 log(8000 (T+1) n⁴)`.

**Not covered.** Matula's algorithm enters through its guarantee (the approximation `a` is any
function within it; `a = sampMin` qualifies). Running time and work caps are not addressed.
-/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 MeasureTheory

noncomputable section

/-! ## Connectivity from a positive minimum cut -/

section Conn

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A positive minimum cut makes the multigraph connected. -/
lemma spans_of_minCut_pos (G : Multigraph V E) (h : 0 < G.minCut) : G.Spans univ := by
  intro u v
  by_contra hj
  set S := comp G univ u with hSdef
  have hS : Multigraph.IsCut S := by
    refine ⟨⟨u, self_mem_comp _ _⟩, fun hU => ?_⟩
    have : v ∈ S := hU ▸ mem_univ v
    exact hj (mem_comp.1 this)
  have hb : G.boundary S = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    have hc : G.Crosses S e := (mem_filter.1 he).2
    have hj' : G.Joined univ (G.ends e).1 (G.ends e).2 :=
      Relation.ReflTransGen.single ⟨e, mem_univ _, Or.inl rfl⟩
    apply hc
    simp only [S, mem_comp]
    exact propext ⟨fun h => joined_trans G h hj', fun h => joined_trans G h (joined_symm G hj')⟩
  have h1 := G.minCut_le hS
  have h2 : G.cutCap S = 0 := by
    unfold Multigraph.cutCap Multigraph.capOf
    rw [hb, sum_empty]
  linarith

end Conn

/-! ## The aggregate pair graph -/

section Agg

variable {V O : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
variable (Go : Multigraph V O)

/-- Unordered vertex pairs used by at least one original edge. -/
abbrev AggE := {p : MatAE V // ∃ a, matSort (Go.ends a).1 (Go.ends a).2 = some p}

variable (hloop : ∀ a, (Go.ends a).1 ≠ (Go.ends a).2)

/-- The pair of an original edge (as a sorted pair). -/
def aggPairV (a : O) : MatAE V := Classical.choose (matSort_isSome (hloop a))

lemma aggPairV_spec (a : O) : matSort (Go.ends a).1 (Go.ends a).2 = some (aggPairV Go hloop a) :=
  Classical.choose_spec (matSort_isSome (hloop a))

/-- The pair of an original edge. -/
def aggPair (a : O) : AggE Go := ⟨aggPairV Go hloop a, a, aggPairV_spec Go hloop a⟩

/-- **The aggregate pair graph.** -/
def aggG : Multigraph V (AggE Go) where
  ends p := p.1.1
  cap p := pcap (aggPair Go hloop) Go.cap p
  cap_nonneg _ := sum_nonneg fun a _ => Go.cap_nonneg a

lemma agg_cap (e : AggE Go) : (aggG Go hloop).cap e = pcap (aggPair Go hloop) Go.cap e := rfl

/-- Every pair has an original edge. -/
lemma aggPair_surj : Function.Surjective (aggPair Go hloop) := by
  rintro ⟨q, a, ha⟩
  refine ⟨a, Subtype.ext ?_⟩
  have h1 := aggPairV_spec Go hloop a
  rw [ha] at h1
  exact (Option.some.inj h1).symm

lemma agg_loopless : ∀ p, ((aggG Go hloop).ends p).1 ≠ ((aggG Go hloop).ends p).2 := by
  intro p h
  have := p.1.2
  simp only [aggG] at h
  rw [h] at this
  exact lt_irrefl _ this

lemma agg_simple : Simple (aggG Go hloop) := by
  intro p q h
  simp only [aggG] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
  · have hp := p.1.2; have hq := q.1.2
    rw [h1, h2] at hp
    exact absurd (lt_trans hp hq) (lt_irrefl _)

/-- Every pair has positive aggregate capacity. -/
lemma agg_cap_pos (hpos : ∀ a, 0 < Go.cap a) (e : AggE Go) : 0 < (aggG Go hloop).cap e := by
  obtain ⟨a, ha⟩ := aggPair_surj Go hloop e
  rw [agg_cap]
  unfold pcap
  exact sum_pos (fun b _ => hpos b) ⟨a, mem_filter.2 ⟨mem_univ _, ha⟩⟩

lemma crosses_aggPair (S : Finset V) (a : O) :
    Go.Crosses S a ↔ (aggG Go hloop).Crosses S (aggPair Go hloop a) := by
  unfold Multigraph.Crosses
  exact matSort_crosses (aggPairV_spec Go hloop a) S

/-- **Aggregation preserves every cut capacity.** -/
theorem cutCap_agg (S : Finset V) : (aggG Go hloop).cutCap S = Go.cutCap S := by
  unfold Multigraph.cutCap Multigraph.capOf
  have hmaps : ∀ a ∈ Go.boundary S, aggPair Go hloop a ∈ (aggG Go hloop).boundary S := by
    intro a ha
    exact mem_filter.2 ⟨mem_univ _, (crosses_aggPair Go hloop S a).1 (mem_filter.1 ha).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun p hp => ?_
  rw [agg_cap]
  unfold pcap
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [mem_filter, mem_univ, true_and, Multigraph.boundary]
  constructor
  · intro h
    refine ⟨(crosses_aggPair Go hloop S a).2 ?_, h⟩
    rw [h]; exact (mem_filter.1 hp).2
  · exact fun h => h.2

theorem minCut_agg : (aggG Go hloop).minCut = Go.minCut := by
  have h : (aggG Go hloop).cutCap = Go.cutCap := funext (cutCap_agg Go hloop)
  unfold Multigraph.minCut
  rw [h]

/-! ## The scale bracket -/

/-- The number of thresholds: `T = ⌈log₂(16 s)⌉ + 1`, `s` the number of pairs. -/
def scaleT : ℕ := Nat.clog 2 (16 * Fintype.card (AggE Go)) + 1

lemma scaleT_pos : 0 < scaleT Go := Nat.succ_pos _

lemma pow_scaleT : (16 * Fintype.card (AggE Go) : ℝ) ≤ 2 ^ scaleT Go := by
  have h1 : 16 * Fintype.card (AggE Go) ≤ 2 ^ Nat.clog 2 (16 * Fintype.card (AggE Go)) :=
    Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (16 * Fintype.card (AggE Go)) ≤ 2 ^ scaleT Go :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  exact_mod_cast h1.trans h2

/-- A maximum spanning tree of the pair graph exists when `λ > 0`. -/
lemma exists_maxST_agg [Nonempty V] (hlam : 0 < Go.minCut) :
    ∃ Tm, (aggG Go hloop).IsMaxST (aggG Go hloop).cap Tm := by
  have hsp : (aggG Go hloop).Spans univ :=
    spans_of_minCut_pos _ (by rw [minCut_agg]; exact hlam)
  set l := (univ : Finset (AggE Go)).toList
  have hl : l.toFinset = univ := Finset.toList_toFinset _
  have hK := kruskal_isSpanningTree (aggG Go hloop) l (hl ▸ hsp)
  obtain ⟨Tm, hTm⟩ := exists_maxSTOn (G := aggG Go hloop) (X := univ) (aggG Go hloop).cap
    ⟨_, subset_univ _, hK⟩
  exact ⟨Tm, hTm.2.1, fun T' hT' => hTm.2.2 T' (subset_univ _) hT'⟩

/-- A spanning tree on at least two vertices has a least edge. -/
lemma exists_least (hV : 1 < Fintype.card V) {Tm : Finset (AggE Go)}
    (hTm : (aggG Go hloop).IsMaxST (aggG Go hloop).cap Tm) :
    ∃ f ∈ Tm, ∀ g ∈ Tm, (aggG Go hloop).cap f ≤ (aggG Go hloop).cap g := by
  have hne : Tm.Nonempty := by
    rw [← card_pos]
    have := hTm.1.2.2
    omega
  obtain ⟨f, hf, hmin⟩ := Tm.exists_min_image (aggG Go hloop).cap hne
  exact ⟨f, hf, hmin⟩

/-- **The bracket**: `w ≤ λ` and `16 λ ≤ 2^T w` for `w` the least maximum-spanning-tree capacity. -/
theorem bracket_agg (hV : 1 < Fintype.card V) {Tm : Finset (AggE Go)}
    (hTm : (aggG Go hloop).IsMaxST (aggG Go hloop).cap Tm) {f : AggE Go} (hf : f ∈ Tm)
    (hmin : ∀ g ∈ Tm, (aggG Go hloop).cap f ≤ (aggG Go hloop).cap g) :
    (aggG Go hloop).cap f ≤ (aggG Go hloop).minCut ∧
      16 * (aggG Go hloop).minCut ≤ 2 ^ scaleT Go * (aggG Go hloop).cap f := by
  obtain ⟨h1, h2⟩ := scale_bracket hV hTm hf hmin
  refine ⟨h1, ?_⟩
  have hw : 0 ≤ (aggG Go hloop).cap f := (aggG Go hloop).cap_nonneg f
  have hp := pow_scaleT Go
  calc 16 * (aggG Go hloop).minCut
      ≤ 16 * (Fintype.card (AggE Go) * (aggG Go hloop).cap f) := by linarith
    _ = (16 * Fintype.card (AggE Go) : ℝ) * (aggG Go hloop).cap f := by ring
    _ ≤ 2 ^ scaleT Go * (aggG Go hloop).cap f := mul_le_mul_of_nonneg_right hp hw

/-! ## The base distribution -/

/-- **The base tree distribution (Corollary 6.2) for the composed Section 6 procedure.** For a
loopless original multigraph `Go` with positive capacities, `n ≥ 2` and `λ > 0`: aggregate into the
pair graph, take any MA order `ord`, any maximum spanning tree `Tm` of the pair graph and a least
tree edge `f` (`w = c(f)`, `T = scaleT`), run the scale tests with any approximation `a` within
Matula's guarantee, and the forest process with `L` forests. The returned set of original edges
satisfies Corollary 6.2's three bounds for every edge sets `B₀, B₁, B₂` of the stated capacities.
Only the parameter conditions on `L` and `L_s` remain as hypotheses. -/
theorem base_distribution [Nonempty V] (hpos : ∀ a, 0 < Go.cap a)
    (hV : 1 < Fintype.card V) (hlam : 0 < Go.minCut)
    {ord : V → ℕ} (hinj : Function.Injective ord) (hMA : MAOrder (aggG Go hloop) ord)
    {Tm : Finset (AggE Go)} (hTm : (aggG Go hloop).IsMaxST (aggG Go hloop).cap Tm)
    {f : AggE Go} (hf : f ∈ Tm)
    (hmin : ∀ g ∈ Tm, (aggG Go hloop).cap f ≤ (aggG Go hloop).cap g)
    (L : ℕ) (hL : 32000 ≤ L)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / (1 / 4000)) ≤ L)
    {Ls : ℝ}
    (hLs : 20 * Real.log (8000 * (scaleT Go + 1) * (Fintype.card V : ℝ) ^ 4) ≤ Ls)
    (a : ℕ → (AggE Go × Fin (nDraw Ls) → Draw (AggE Go)) → ℝ)
    (hlo : ∀ i ω, sampMin (aggG Go hloop) ord hV (2 ^ i * (aggG Go hloop).cap f) Ls ω ≤ a i ω)
    (hhi : ∀ i ω, a i ω ≤ 3 * sampMin (aggG Go hloop) ord hV (2 ^ i * (aggG Go hloop).cap f) Ls ω)
    (B₀ B₁ B₂ : Finset O)
    (hc₀ : ∑ a ∈ B₀, Go.cap a ≤ 49 / 100 * Go.minCut)
    (hc₁ : ∑ a ∈ B₁, Go.cap a ≤ 37 / 50 * Go.minCut)
    (hc₂ : ∑ a ∈ B₂, Go.cap a ≤ Go.minCut) :
    have μ := (full (aggG Go hloop) L hinj (agg_loopless Go hloop) (agg_simple Go hloop) hV
      (testPMF (aggG Go hloop) ord ((aggG Go hloop).cap f) Ls (scaleT Go))
      (Ubs (testOut a) ((aggG Go hloop).cap f) (scaleT Go))
      (Ubs_pos (testOut a) (agg_cap_pos Go hloop hpos f) (scaleT Go)) hpos
      (aggPair_surj Go hloop)).toMeasure
    97 / 10000 ≤ μ.real {ω | (tree ω ∩ B₀).card ≤ 0} ∧
      2521 / 10000 ≤ μ.real {ω | (tree ω ∩ B₁).card ≤ 1} ∧
      326 / 1000 < μ.real {ω | (tree ω ∩ B₂).card ≤ 2} := by
  have hlamA := minCut_agg Go hloop
  obtain ⟨hwl, hTl⟩ := bracket_agg Go hloop hV hTm hf hmin
  have h := base_distribution_cor_6_2' (aggG Go hloop) L hinj (agg_loopless Go hloop)
    (agg_simple Go hloop) hV hpos (aggPair_surj Go hloop) hMA (by rw [hlamA]; exact hlam) hL
    (agg_cap Go hloop) (agg_cap_pos Go hloop hpos f) (scaleT_pos Go) hwl hTl hLs a hlo hhi hLc
    B₀ B₁ B₂ (by rw [hlamA]; exact hc₀) (by rw [hlamA]; exact hc₁) (by rw [hlamA]; exact hc₂)
  dsimp only at h ⊢
  convert h using 8 <;> first | (ext; simp only [Finset.mem_inter]) | (congr 1; exact Subsingleton.elim _ _)

/-- The choices made by the procedure exist: an MA order, a maximum spanning tree of the pair
graph, and a least tree edge. -/
theorem base_distribution_choices [Nonempty V] (hV : 1 < Fintype.card V) (hlam : 0 < Go.minCut) :
    (∃ ord : V → ℕ, Function.Injective ord ∧ MAOrder (aggG Go hloop) ord) ∧
      ∃ Tm, (aggG Go hloop).IsMaxST (aggG Go hloop).cap Tm ∧
        ∃ f ∈ Tm, ∀ g ∈ Tm, (aggG Go hloop).cap f ≤ (aggG Go hloop).cap g := by
  refine ⟨exists_MAOrder (aggG Go hloop), ?_⟩
  obtain ⟨Tm, hTm⟩ := exists_maxST_agg Go hloop hlam
  exact ⟨Tm, hTm, exists_least Go hloop hV hTm⟩

end Agg

end

end ExactMinCut.Section06

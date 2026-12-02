import Mathlib
import ExactMinCut.Section06.Base_Distribution
import ExactMinCut.Section06.ScaleSelection

/-!
# The base tree distribution, part 2: the scale tests as a PMF, and the returned tree spans

Paper reference: §6.2 (scale selection) and §6.3–6.4 (the returned tree). This file discharges two
hypotheses left by `Base_Distribution.lean`.

**(A) The per-test error bounds.** Each threshold `k_i = 2^i w` (`i ≤ T`) gets its own independent
sampler, as in `ScaleTest.lean`: `M = ⌈L_s⌉ + 1` draws per pair `e`, each landing on `e` with
probability `p = L_s c_{k_i}(e)/(k_i M)` (`≤ 1` because `c_k(e) ≤ k`) and nowhere otherwise
(`drawPMF`). Every certificate cut then has mean count `(L_s/k_i) c_{k_i}(δS)` (`mean_eq`).
`sampMin` is the sampled minimum cut. The approximation `a i ω` is any value with
`sampMin ≤ a ≤ 3 sampMin` (Matula's guarantee, `Graph/MatulaRec.lean`; `a = sampMin` itself is
allowed). Test `i` is true iff `a i ω < L_s/2`. The tests' joint law `testPMF` is the product of the
`T + 1` samplers, converted to a PMF (`Measure.toPMF`).
* `testErr_le`: each test errs with probability at most `bᵢ` (`test_low` below `λ`,
  `test_high` above `16λ`, `0` in between).
* `sum_testBound_le`: if `L_s ≥ 20 log(8000 (T+1) n⁴)` then `∑_{i ≤ T} bᵢ ≤ 1/4000`.
* `base_distribution_cor_6_2'`: **Corollary 6.2 for the composed procedure with these tests**,
  with no remaining hypothesis about test errors (`δ₂ = 1/4000`).

**(B) The returned tree spans.** `ForestInv`: every forest `F_j` of a reachable process state has
no loops and satisfies `|F_j| + c(F_j) = n` (each accepted pair joins two components).
* `full_spanning`: every outcome in the support of `full` that lies in the analysis event `Ev`
  has a spanning tree `F_idx` of the pair graph and representatives with `pair (r e) = e`.
* `tree_spanning`: on the same outcomes the returned set of original edges `tree ω` is a spanning
  tree of the original multigraph `origGraph` (ends through `pair`, capacities `c`).
* `full_not_spanning_zero`: `P[E ∧ T not a spanning tree] = 0`.

**What is not covered.** Matula's algorithm is not run inside the PMF: the approximation enters
through its guarantee. `w ≤ λ` and `16λ ≤ 2^T w` remain hypotheses (from the bracket of
`ScaleBracket.lean`). Running time and work caps are not addressed.
-/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability MeasureTheory
open scoped ENNReal

noncomputable section

/-! ## (B) The returned tree is a spanning tree -/

section Spanning

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
variable (G : Multigraph V E) (L : ℕ)

/-- Every forest has no loops and `|F_j| + c(F_j) = n`. -/
def ForestInv (st : PState E) : Prop :=
  ∀ j, (st.acc j).card + compCount G (st.acc j) = Fintype.card V ∧
    ∀ e ∈ st.acc j, (G.ends e).1 ≠ (G.ends e).2

lemma joined_of_mem' {F : Finset E} {e : E} (he : e ∈ F) :
    G.Joined F (G.ends e).1 (G.ends e).2 :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl rfl⟩

lemma forestInv_empty : ForestInv G (PState.empty : PState E) := by
  intro j
  refine ⟨?_, ?_⟩
  · simp only [PState.empty, card_empty, zero_add]
    exact compCount_empty G
  · simp [PState.empty]

lemma forestInv_insert {st : PState E} (hI : ForestInv G st) {e : E} {j0 : ℕ}
    (hnj : ¬G.Joined (st.acc j0) (G.ends e).1 (G.ends e).2) :
    ForestInv G { st with acc := Function.update st.acc j0 (insert e (st.acc j0)) } := by
  intro j
  rcases eq_or_ne j j0 with rfl | hj
  · simp only [Function.update_self]
    have hnot : e ∉ st.acc j := fun h => hnj (joined_of_mem' G h)
    refine ⟨?_, ?_⟩
    · rw [card_insert_of_notMem hnot]
      have h1 := compCount_insert_of_not_joined (G := G) hnj
      have h2 := (hI j).1
      omega
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · intro heq
        apply hnj
        have hr : G.Joined (st.acc j) (G.ends x).1 (G.ends x).1 := Relation.ReflTransGen.refl
        exact heq ▸ hr
      · exact (hI _).2 x hx
  · simp only [Function.update_of_ne hj]
    exact hI j

lemma forestInv_choose {st : PState E} (hR : Reach G st) (hI : ForestInv G st) (o : Option E) :
    ForestInv G (choose G L st o) := by
  unfold Reach at hR
  cases o with
  | none => exact hI
  | some e =>
    simp only [choose, step]
    split_ifs with h
    · refine forestInv_insert G hI ?_
      have hs := (Nat.find_spec h).2
      simp only [joinedAt, hR.2, empty_union] at hs
      convert hs using 5
      simp only [joinedAt, hR.2, empty_union]
    · exact hI

lemma forestInv_lawAt (q : PMF (Option E)) :
    ∀ t, ∀ st ∈ (lawAt G L q t).support, ForestInv G st
  | 0 => by
    intro st hst
    simp only [lawAt, PMF.support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact forestInv_empty G
  | t + 1 => by
    intro st hst
    simp only [lawAt, PMF.mem_support_bind_iff, nextLaw, PMF.support_map, Set.mem_image] at hst
    obtain ⟨st₀, h₀, o, -, rfl⟩ := hst
    exact forestInv_choose G L (reach_lawAt G L q t st₀ h₀) (forestInv_lawAt q t st₀ h₀) o

/-- A zero prefix deficit makes every forest of the prefix a spanning tree. -/
lemma spanning_of_deficit {st : PState E} (hR : Reach G st) (hI : ForestInv G st) {k j : ℕ}
    (hd : deficit G st k = 0) (hj : j < k) : G.IsSpanningTree (st.acc j) := by
  have h1 : cnt G st j - 1 = 0 := (sum_eq_zero_iff.1 hd) j (mem_range.2 hj)
  unfold Reach at hR
  have hcnt : cnt G st j = compCount G (st.acc j) := by simp [cnt, hR.2]
  have hc : compCount G (st.acc j) ≤ 1 := by omega
  have hpos := compCount_pos (G := G) (st.acc j)
  refine ⟨spans_of_compCount_le_one hc, (hI j).2, ?_⟩
  have := (hI j).1
  omega

/-- The original multigraph: each original edge has the ends of its pair. -/
def origGraph {O : Type*} (pair : O → E) (c : O → ℝ) (hc : ∀ a, 0 < c a) : Multigraph V O where
  ends a := G.ends (pair a)
  cap := c
  cap_nonneg a := (hc a).le

variable {G} in
/-- Representatives of a spanning tree of pairs form a spanning tree of original edges. -/
lemma spanning_image {O : Type*} [Fintype O] [DecidableEq O] {pair : O → E} {c : O → ℝ}
    (hc : ∀ a, 0 < c a) {F : Finset E} (hF : G.IsSpanningTree F) (r : E → O)
    (hr : ∀ e ∈ F, pair (r e) = e) : (origGraph G pair c hc).IsSpanningTree (F.image r) := by
  refine ⟨fun u v => ?_, ?_, ?_⟩
  · have huv : G.Joined F u v := hF.1 u v
    unfold Multigraph.Joined at huv ⊢
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) u v huv
    obtain ⟨e, he, h⟩ := hab
    refine ⟨r e, mem_image_of_mem r he, ?_⟩
    show G.ends (pair (r e)) = (a, b) ∨ G.ends (pair (r e)) = (b, a)
    rw [hr e he]
    exact h
  · intro a ha
    obtain ⟨e, he, rfl⟩ := mem_image.1 ha
    show (G.ends (pair (r e))).1 ≠ (G.ends (pair (r e))).2
    rw [hr e he]
    exact hF.2.1 e he
  · have hinj : Set.InjOn r F := by
      intro x hx y hy hxy
      have := congrArg pair hxy
      rwa [hr x hx, hr y hy] at this
    rw [card_image_of_injOn hinj]
    exact hF.2.2

variable {O S : Type*} [Fintype O]
variable {G} {L} {ord : V → ℕ} {hinj : Function.Injective ord}
  {hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2} {hsimple : Simple G} {hV : 1 < Fintype.card V}
  {μS : PMF S} {Uof : S → ℝ} {hpos : ∀ s, 0 < Uof s}
  {pair : O → E} {c : O → ℝ} {hc : ∀ a, 0 < c a} {hsurj : Function.Surjective pair}

lemma repLaw_support {r : E → O} (hr : r ∈ (repLaw hc hsurj).support) (e : E) :
    pair (r e) = e := by
  rw [PMF.mem_support_iff] at hr
  simp only [repLaw, PMF.ofFintype_apply] at hr
  have h := (prod_ne_zero_iff.1 hr) e (mem_univ _)
  by_contra hne
  apply h
  simp [repProb, hne]

lemma idxLaw_support {k j : ℕ} (hk : 0 < k) (hj : j ∈ (idxLaw k).support) : j < k := by
  unfold idxLaw at hj
  split_ifs at hj
  rw [PMF.support_uniformOfFinset] at hj
  exact mem_range.1 hj

/-- **On the analysis event the chosen forest spans and the representatives are consistent.** -/
theorem full_spanning (hlam : 0 < G.minCut) (hL : 32000 ≤ L) {ω : Outcome S E O}
    (hω : ω ∈ (full G L hinj hloop hsimple hV μS Uof hpos hc hsurj).support)
    (hev : ω ∈ Ev G L Uof) :
    G.IsSpanningTree (ω.st.acc ω.idx) ∧ ∀ e, pair (ω.rep e) = e := by
  unfold full at hω
  rw [PMF.mem_support_bind_iff] at hω
  obtain ⟨p, hp, hωp⟩ := hω
  unfold joint at hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨s, -, hsp⟩ := hp
  rw [PMF.support_map] at hsp
  obtain ⟨st, hst, rfl⟩ := hsp
  unfold tail at hωp
  rw [PMF.mem_support_bind_iff] at hωp
  obtain ⟨j, hj, hωj⟩ := hωp
  rw [PMF.support_map] at hωj
  obtain ⟨r, hr, rfl⟩ := hωj
  simp only [Ev, Bad, Set.mem_ofPred_eq, not_or, not_not, not_lt, Nat.le_zero] at hev
  obtain ⟨hg, hd⟩ := hev
  have hk := kOf_pos G L Uof hlam hL hg
  have hjk := idxLaw_support hk hj
  have hR := reach_lawAt G L _ _ st hst
  have hI := forestInv_lawAt G L _ _ st hst
  exact ⟨spanning_of_deficit G hR hI hd hjk, repLaw_support hr⟩

/-- **On the analysis event the returned set of original edges is a spanning tree.** -/
theorem tree_spanning (hlam : 0 < G.minCut) (hL : 32000 ≤ L) {ω : Outcome S E O}
    (hω : ω ∈ (full G L hinj hloop hsimple hV μS Uof hpos hc hsurj).support)
    (hev : ω ∈ Ev G L Uof) :
    (origGraph G pair c hc).IsSpanningTree (tree ω) := by
  obtain ⟨hsp, hrep⟩ := full_spanning hlam hL hω hev
  unfold tree
  exact spanning_image hc hsp ω.rep fun e _ => hrep e

/-- **`P[E ∧ T is not a spanning tree] = 0`.** -/
theorem full_not_spanning_zero (hlam : 0 < G.minCut) (hL : 32000 ≤ L) :
    (full G L hinj hloop hsimple hV μS Uof hpos hc hsurj).toMeasure
      {ω | ω ∈ Ev G L Uof ∧ ¬(origGraph G pair c hc).IsSpanningTree (tree ω)} = 0 := by
  rw [PMF.toMeasure_apply_eq_zero_iff _ (outcome_measurableSet _)]
  rw [Set.disjoint_left]
  rintro ω hω ⟨hev, hns⟩
  exact hns (tree_spanning hlam hL hω hev)

end Spanning

/-! ## (A) The scale tests as a PMF -/

section Tests

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A sampler draw: an edge, or nowhere. -/
def Draw (E : Type*) := Option E

instance : MeasurableSpace (Draw E) := ⊤
instance : DiscreteMeasurableSpace (Draw E) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance : Fintype (Draw E) := inferInstanceAs (Fintype (Option E))
instance : DecidableEq (Draw E) := inferInstanceAs (DecidableEq (Option E))

/-- The edge a draw lands on. -/
def drawEdge : Draw E → Option E := id

/-- Clamping to `[0, 1]`. -/
def clamp01 (p : ℝ) : ℝ := min 1 (max 0 p)

lemma clamp01_nonneg (p : ℝ) : 0 ≤ clamp01 p := le_min zero_le_one (le_max_left _ _)
lemma clamp01_le_one (p : ℝ) : clamp01 p ≤ 1 := min_le_left _ _
lemma clamp01_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : clamp01 p = p := by
  unfold clamp01; rw [max_eq_right h0, min_eq_right h1]

/-- The value of a draw's PMF. -/
def drawFun (e : E) (p : ℝ) : Option E → ℝ≥0∞
  | none => ENNReal.ofReal (1 - clamp01 p)
  | some x => if x = e then ENNReal.ofReal (clamp01 p) else 0

/-- One draw: lands on `e` with probability `p` (clamped), nowhere otherwise. -/
def drawPMF (e : E) (p : ℝ) : PMF (Draw E) :=
  PMF.ofFintype (drawFun e p) (by
    show ∑ x : Option E, drawFun e p x = 1
    rw [Fintype.sum_option]
    simp only [drawFun, sum_ite_eq', mem_univ, ite_true]
    rw [← ENNReal.ofReal_add (by linarith [clamp01_le_one p]) (clamp01_nonneg p)]
    simp)

/-- Mass of the draws landing in a boundary. -/
lemma drawPMF_landIn (H : Multigraph V E) (e : E) (p : ℝ) (S : Finset V) :
    (drawPMF e p).toMeasure.real (landIn H drawEdge S) =
      if e ∈ H.boundary S then clamp01 p else 0 := by
  rw [measureReal_def, PMF.toMeasure_apply_fintype]
  have hmem : ∀ x : Option E, x ∈ landIn H drawEdge S ↔ x ∈ (H.boundary S).image some := by
    intro x
    constructor
    · rintro ⟨y, hy, h⟩
      exact mem_image.2 ⟨y, hy, h.symm⟩
    · intro hx
      obtain ⟨y, hy, h⟩ := mem_image.1 hx
      show ∃ e ∈ H.boundary S, drawEdge x = some e
      exact ⟨y, hy, h.symm⟩
  have : ∑ x : Draw E, (landIn H drawEdge S).indicator (drawPMF e p) x =
      ∑ x : Option E, (if x ∈ (H.boundary S).image some then drawFun e p x else 0) := by
    refine sum_congr rfl fun x _ => ?_
    rw [Set.indicator_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hmem x).1 h1) h2
    · exact absurd ((hmem x).2 h2) h1
    · rfl
  rw [this, Fintype.sum_option]
  simp only [mem_image, reduceCtorEq, and_false, exists_false, ite_false, zero_add,
    Option.some.injEq, exists_eq_right, drawFun]
  by_cases he : e ∈ H.boundary S
  · rw [sum_eq_single e (fun y _ hy => by simp [hy]) (by simp)]
    simp [he, clamp01_nonneg]
  · rw [sum_eq_zero (fun y _ => by
      by_cases hy : y = e
      · subst hy; simp [he]
      · simp [hy])]
    simp [he]

variable (G : Multigraph V E) (ord : V → ℕ)

/-- Number of draws per pair. -/
def nDraw (Ls : ℝ) : ℕ := ⌈Ls⌉₊ + 1

/-- The sampler at threshold `k`: draw `(e, j)` lands on `e` with probability
`L_s c_k(e) / (k M)`. -/
def sampler (k Ls : ℝ) : E × Fin (nDraw Ls) → Measure (Draw E) :=
  fun x => (drawPMF x.1 (Ls * clipped G ord k x.1 / (k * nDraw Ls))).toMeasure

instance (k Ls : ℝ) (x : E × Fin (nDraw Ls)) : IsProbabilityMeasure (sampler G ord k Ls x) := by
  unfold sampler; infer_instance

lemma clipped_le (k : ℝ) (hk : 0 ≤ k) (e : E) : clipped G ord k e ≤ k := by
  unfold clipped
  have := lo_nonneg (G := G) (ord := ord) e
  exact max_le hk (by linarith [min_le_left k (hi G ord e)])

/-- **The sampler has the required cut means.** -/
theorem mean_eq {k Ls : ℝ} (hk : 0 < k) (hLs : 0 ≤ Ls) (S : Finset V) :
    meanCnt (sampler G ord k Ls) (landIn (certGraph G ord k) drawEdge S) =
      Ls / k * (certGraph G ord k).cutCap S := by
  have hM : (0 : ℝ) < nDraw Ls := by unfold nDraw; positivity
  have hLM : Ls ≤ nDraw Ls := by
    unfold nDraw; push_cast; linarith [Nat.le_ceil Ls]
  have hp : ∀ e, clamp01 (Ls * clipped G ord k e / (k * nDraw Ls)) =
      Ls * clipped G ord k e / (k * nDraw Ls) := by
    intro e
    have h0 := clipped_nonneg (G := G) (ord := ord) k e
    have h1 := clipped_le G ord k hk.le e
    apply clamp01_eq (by positivity)
    rw [div_le_one (by positivity)]
    calc Ls * clipped G ord k e ≤ Ls * k := mul_le_mul_of_nonneg_left h1 hLs
      _ ≤ nDraw Ls * k := mul_le_mul_of_nonneg_right hLM hk.le
      _ = k * nDraw Ls := by ring
  unfold meanCnt sampler
  simp only [drawPMF_landIn, hp]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbd : (certGraph G ord k).boundary S = G.boundary S := rfl
  rw [certGraph_cutCap, hbd, mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [sum_ite_mem, univ_inter]
  refine sum_congr rfl fun e _ => ?_
  field_simp

variable (hV : 1 < Fintype.card V)

lemma cuts_nonempty (hV : 1 < Fintype.card V) :
    ((univ : Finset (Finset V)).filter Multigraph.IsCut).Nonempty := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v⟩ := this
  refine ⟨{v}, mem_filter.2 ⟨mem_univ _, singleton_nonempty v, fun h => ?_⟩⟩
  have := congrArg card h
  rw [card_singleton, card_univ] at this
  omega

/-- The sampled minimum cut. -/
def sampMin (k Ls : ℝ) (ω : E × Fin (nDraw Ls) → Draw E) : ℝ :=
  ((univ : Finset (Finset V)).filter Multigraph.IsCut).inf' (cuts_nonempty hV)
    fun S => (ExactMinCut.Probability.cnt (landIn (certGraph G ord k) drawEdge S) ω : ℝ)

lemma sampMin_attain (k Ls : ℝ) (ω : E × Fin (nDraw Ls) → Draw E) :
    ∃ S, Multigraph.IsCut S ∧
      sampMin G ord hV k Ls ω = ExactMinCut.Probability.cnt (landIn (certGraph G ord k) drawEdge S) ω := by
  obtain ⟨S, hS, heq⟩ := exists_mem_eq_inf' (cuts_nonempty hV)
    (fun S => (ExactMinCut.Probability.cnt (landIn (certGraph G ord k) drawEdge S) ω : ℝ))
  exact ⟨S, (mem_filter.1 hS).2, heq⟩

lemma sampMin_le (k Ls : ℝ) (ω : E × Fin (nDraw Ls) → Draw E) (S : Finset V)
    (hS : Multigraph.IsCut S) :
    sampMin G ord hV k Ls ω ≤ ExactMinCut.Probability.cnt (landIn (certGraph G ord k) drawEdge S) ω :=
  inf'_le _ (mem_filter.2 ⟨mem_univ _, hS⟩)

/-- The all-cut bound at threshold `k`. -/
def lowSum (k Ls : ℝ) : ℝ :=
  ∑ j ∈ Ico 1 (⌊(certGraph G ord k).capOf univ / k⌋₊ + 1),
    (Fintype.card V : ℝ) ^ (2 * (j + 1)) * Real.exp (-(j * Ls / 8))

/-- The error bound of test `i`. -/
def testBound (lam w Ls : ℝ) (i : ℕ) : ℝ :=
  if 2 ^ i * w ≤ lam then lowSum G ord (2 ^ i * w) Ls
  else if 16 * lam ≤ 2 ^ i * w then Real.exp (-(Ls / 20)) else 0

lemma testBound_nonneg (lam w Ls : ℝ) (i : ℕ) : 0 ≤ testBound G ord lam w Ls i := by
  unfold testBound lowSum
  split_ifs
  · exact sum_nonneg fun j _ => by positivity
  · positivity
  · exact le_rfl

/-- The sample space of the `T + 1` tests. -/
abbrev TestΩ (E : Type*) (Ls : ℝ) (T : ℕ) := Fin (T + 1) → E × Fin (nDraw Ls) → Draw E

/-- The product law of the `T + 1` independent tests. -/
def testMeasure (w Ls : ℝ) (T : ℕ) : Measure (TestΩ E Ls T) :=
  Measure.pi fun i : Fin (T + 1) => Measure.pi (sampler G ord (2 ^ (i : ℕ) * w) Ls)

instance (w Ls : ℝ) (T : ℕ) : IsProbabilityMeasure (testMeasure G ord w Ls T) := by
  unfold testMeasure; infer_instance

/-- The tests' law as a PMF. -/
def testPMF (w Ls : ℝ) (T : ℕ) : PMF (TestΩ E Ls T) := (testMeasure G ord w Ls T).toPMF

/-- The test outcomes: test `i` is true iff the approximation is below `L_s/2`. -/
def testOut {Ls : ℝ} {T : ℕ} (a : ℕ → (E × Fin (nDraw Ls) → Draw E) → ℝ) (s : TestΩ E Ls T)
    (i : ℕ) : Bool :=
  if h : i < T + 1 then decide (a i (s ⟨i, h⟩) < Ls / 2) else false

variable {G ord}

lemma measure_eq_ofReal {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X) : μ A = ENNReal.ofReal (μ.real A) := by
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Each test errs with probability at most `bᵢ`.** -/
theorem testErr_le {hinj : Function.Injective ord} (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Simple G) (hMA : MAOrder G ord) (hlam : 0 < G.minCut) {w Ls : ℝ} (hw : 0 < w)
    (hLs : 0 ≤ Ls) {T : ℕ} (a : ℕ → (E × Fin (nDraw Ls) → Draw E) → ℝ)
    (hlo : ∀ i ω, sampMin G ord hV (2 ^ i * w) Ls ω ≤ a i ω)
    (hhi : ∀ i ω, a i ω ≤ 3 * sampMin G ord hV (2 ^ i * w) Ls ω) (i : ℕ) (hi : i ≤ T) :
    Ex (testPMF G ord w Ls T) (fun s => if TestErr G.minCut (testOut a s) w i then 1 else 0) ≤
      ENNReal.ofReal (testBound G ord G.minCut w Ls i) := by
  have hiT : i < T + 1 := by omega
  set k : ℝ := 2 ^ i * w with hkdef
  have hk : 0 < k := by positivity
  set B : Set (E × Fin (nDraw Ls) → Draw E) :=
    {ω | TestErr G.minCut (fun j => if j = i then decide (a i ω < Ls / 2) else false) w i}
  have hA : {s : TestΩ E Ls T | TestErr G.minCut (testOut a s) w i} =
      (Function.eval (⟨i, hiT⟩ : Fin (T + 1))) ⁻¹' B := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval, B, TestErr, testOut,
      hiT, ↓reduceDIte, ite_true]
  have hEx : Ex (testPMF G ord w Ls T)
      (fun s => if TestErr G.minCut (testOut a s) w i then 1 else 0) =
      Measure.pi (sampler G ord k Ls) B := by
    have h1 := Ex_indicator_eq (testPMF G ord w Ls T)
      {s : TestΩ E Ls T | TestErr G.minCut (testOut a s) w i}
    simp only [Set.mem_ofPred_eq] at h1
    rw [h1, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ ((Set.to_countable _).measurableSet),
      testPMF, Measure.toPMF_toMeasure, hA]
    have hmp := measurePreserving_eval
      (fun j : Fin (T + 1) => Measure.pi (sampler G ord (2 ^ (j : ℕ) * w) Ls)) ⟨i, hiT⟩
    exact hmp.measure_preimage ((Set.to_countable _).measurableSet.nullMeasurableSet)
  rw [hEx, measure_eq_ofReal]
  apply ENNReal.ofReal_le_ofReal
  unfold testBound
  rw [← hkdef]
  split_ifs with h1 h2
  · -- low threshold: the error is "test true"
    refine le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _))
      (test_low hinj hloop hsimple hMA hV drawEdge (sampler G ord k Ls) hk hLs h1
        (mean_eq G ord hk hLs) (sampMin G ord hV k Ls) (a i) (sampMin_attain G ord hV k Ls)
        (hlo i))
    simp only [B, TestErr, Set.mem_ofPred_eq, ite_true] at hω
    rcases hω with ⟨h, -⟩ | ⟨-, h⟩
    · simpa using h
    · exfalso; linarith
  · -- high threshold: the error is "test false"
    refine le_trans (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _))
      (test_high G ord hV drawEdge (sampler G ord k Ls) hk hLs h2
        (mean_eq G ord hk hLs) (sampMin G ord hV k Ls) (a i)
        (fun ω S hS => sampMin_le G ord hV k Ls ω S hS) (hhi i))
    simp only [B, TestErr, Set.mem_ofPred_eq, ite_true] at hω
    rcases hω with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h h1
    · simpa using h
  · -- in between: no error is possible
    have : B = ∅ := by
      ext ω
      simp only [B, TestErr, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact h1 h
      · exact h2 h
    rw [this, measureReal_empty]

/-! ### The sum of the test bounds -/

lemma lowSum_le_aux {n Ls : ℝ} (N : ℕ) (hq : n ^ 2 * Real.exp (-(Ls / 8)) ≤ 1 / 2) :
    ∑ j ∈ Ico 1 (N + 1), n ^ (2 * (j + 1)) * Real.exp (-(j * Ls / 8)) ≤
      2 * n ^ 4 * Real.exp (-(Ls / 8)) := by
  have hterm : ∀ j : ℕ, n ^ (2 * (j + 1)) * Real.exp (-(j * Ls / 8)) =
      n ^ 2 * (n ^ 2 * Real.exp (-(Ls / 8))) ^ j := by
    intro j
    rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_add, mul_one, pow_add]
    ring_nf
  simp_rw [hterm, ← mul_sum]
  set q := n ^ 2 * Real.exp (-(Ls / 8)) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := N + 1) hq0 (by linarith)
  rw [pow_one] at hg
  have h2 : q / (1 - q) ≤ 2 * q := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc n ^ 2 * ∑ i ∈ Ico 1 (N + 1), q ^ i ≤ n ^ 2 * (q / (1 - q)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ n ^ 2 * (2 * q) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * n ^ 4 * Real.exp (-(Ls / 8)) := by rw [hqdef]; ring

/-- Numeric consequences of `L_s ≥ 20 log(8000 (T+1) n⁴)`. -/
lemma Ls_facts {n Ls : ℝ} {T : ℕ} (hn : 1 ≤ n)
    (hLs : 20 * Real.log (8000 * (T + 1) * n ^ 4) ≤ Ls) :
    0 ≤ Ls ∧ n ^ 2 * Real.exp (-(Ls / 8)) ≤ 1 / 2 ∧
      2 * n ^ 4 * Real.exp (-(Ls / 8)) ≤ 1 / (4000 * (T + 1)) ∧
      Real.exp (-(Ls / 20)) ≤ 1 / (4000 * (T + 1)) := by
  set x : ℝ := 8000 * (T + 1) * n ^ 4 with hxdef
  have hT : (1 : ℝ) ≤ T + 1 := by have : (0 : ℝ) ≤ T := Nat.cast_nonneg T; linarith
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have hn4 : n ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hn (by norm_num)
  have hn4' : 1 ≤ n ^ 4 := one_le_pow₀ hn
  have hx1 : 1 ≤ x := by
    rw [hxdef]; nlinarith [mul_le_mul hT hn4' zero_le_one (by linarith)]
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLs0 : 0 ≤ Ls := by linarith
  have he20 : Real.exp (-(Ls / 20)) ≤ 1 / x := by
    rw [one_div, ← Real.exp_log hx0, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have he8 : Real.exp (-(Ls / 8)) ≤ 1 / x :=
    (Real.exp_le_exp.2 (by linarith)).trans he20
  have hxT : 4000 * (T + 1) ≤ x := by
    rw [hxdef]; nlinarith [mul_le_mul_of_nonneg_left hn4' (by linarith : (0 : ℝ) ≤ T + 1)]
  refine ⟨hLs0, ?_, ?_, ?_⟩
  · calc n ^ 2 * Real.exp (-(Ls / 8)) ≤ n ^ 2 * (1 / x) :=
          mul_le_mul_of_nonneg_left he8 (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ hx0, hxdef]
          nlinarith [mul_le_mul_of_nonneg_left hn4 (by linarith : (0 : ℝ) ≤ 8000 * (T + 1))]
  · calc 2 * n ^ 4 * Real.exp (-(Ls / 8)) ≤ 2 * n ^ 4 * (1 / x) :=
          mul_le_mul_of_nonneg_left he8 (by positivity)
      _ = 1 / (4000 * (T + 1)) := by
          rw [hxdef]; field_simp; ring
  · exact he20.trans (one_div_le_one_div_of_le (by positivity) hxT)

variable (G ord)

/-- **The test bounds sum to at most `1/4000`** once `L_s ≥ 20 log(8000 (T+1) n⁴)`. -/
theorem sum_testBound_le {lam w Ls : ℝ} {T : ℕ}
    (hLs : 20 * Real.log (8000 * (T + 1) * (Fintype.card V : ℝ) ^ 4) ≤ Ls)
    (hn : (1 : ℝ) ≤ Fintype.card V) :
    ∑ i ∈ range (T + 1), testBound G ord lam w Ls i ≤ 1 / 4000 := by
  obtain ⟨-, hq, h8, h20⟩ := Ls_facts hn hLs
  have hb : ∀ i, testBound G ord lam w Ls i ≤ 1 / (4000 * (T + 1)) := by
    intro i
    unfold testBound
    split_ifs
    · unfold lowSum
      exact (lowSum_le_aux _ hq).trans h8
    · exact h20
    · positivity
  calc ∑ i ∈ range (T + 1), testBound G ord lam w Ls i ≤
        ∑ _i ∈ range (T + 1), 1 / (4000 * ((T : ℝ) + 1)) := sum_le_sum fun i _ => hb i
    _ = 1 / 4000 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        field_simp

end Tests

/-! ## Corollary 6.2 with the test sampler -/

section Final

variable {V E O : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
  [Fintype O]

/-- **Corollary 6.2 for the composed procedure, with the scale tests realised.** The scale tests
are the independent samplers of `testPMF` (any approximation `a` with Matula's guarantee relative
to the sampled minimum cut); `L_s ≥ 20 log(8000 (T+1) n⁴)`; `L` satisfies `L_choice` for
`δ₂ = 1/4000`. Then the returned original-edge set `T` satisfies the three bounds of
Corollary 6.2. -/
theorem base_distribution_cor_6_2' (G : Multigraph V E) (L : ℕ) {ord : V → ℕ}
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card V) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair)
    (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (hcap : ∀ e, G.cap e = pcap pair c e)
    {w Ls : ℝ} (hw : 0 < w) {T : ℕ} (hT : 0 < T) (hwl : w ≤ G.minCut)
    (hTl : 16 * G.minCut ≤ 2 ^ T * w)
    (hLs : 20 * Real.log (8000 * (T + 1) * (Fintype.card V : ℝ) ^ 4) ≤ Ls)
    (a : ℕ → (E × Fin (nDraw Ls) → Draw E) → ℝ)
    (hlo : ∀ i ω, sampMin G ord hV (2 ^ i * w) Ls ω ≤ a i ω)
    (hhi : ∀ i ω, a i ω ≤ 3 * sampMin G ord hV (2 ^ i * w) Ls ω)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / (1 / 4000)) ≤ L)
    (B₀ B₁ B₂ : Finset O)
    (hc₀ : ∑ a ∈ B₀, c a ≤ 49 / 100 * G.minCut) (hc₁ : ∑ a ∈ B₁, c a ≤ 37 / 50 * G.minCut)
    (hc₂ : ∑ a ∈ B₂, c a ≤ G.minCut) :
    let μ := (full G L hinj hloop hsimple hV (testPMF G ord w Ls T)
      (Ubs (testOut a) w T) (Ubs_pos (testOut a) hw T) hc hsurj).toMeasure
    97 / 10000 ≤ μ.real {ω | (tree ω ∩ B₀).card ≤ 0} ∧
      2521 / 10000 ≤ μ.real {ω | (tree ω ∩ B₁).card ≤ 1} ∧
      326 / 1000 < μ.real {ω | (tree ω ∩ B₂).card ≤ 2} := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
    linarith
  have hLs0 := (Ls_facts hn hLs).1
  have hsum := sum_testBound_le G ord (lam := G.minCut) (w := w) hLs hn
  exact base_distribution_cor_6_2 (hinj := hinj) (hloop := hloop) (hsimple := hsimple) (hV := hV)
    (μS := testPMF G ord w Ls T) (hc := hc) (hsurj := hsurj) hMA hlam hL hcap (testOut a) hw hT
    hwl hTl (testBound G ord G.minCut w Ls) (testBound_nonneg G ord G.minCut w Ls)
    (fun i hi => testErr_le hV (hinj := hinj) hloop hsimple hMA hlam hw hLs0 a hlo hhi i hi)
    (by norm_num) hLc (by linarith) B₀ B₁ B₂ hc₀ hc₁ hc₂

end Final

end

end ExactMinCut.Section06

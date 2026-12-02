import Mathlib
import ExactMinCut.Section05.Abort
import ExactMinCut.Section05.FamilyEvaluation
import ExactMinCut.Graph.Components

/-!
# Theorem 5.1: the end-to-end statement (mathematical content)

Paper reference: §5.5, Algorithm 1 and Theorem 5.1: "Algorithm 1 always returns the capacity of a
genuine cut. If the tree two-respects some minimum cut, it returns `λ` with probability greater
than `1/10`."

**The algorithm as a function of the coins.** Given the coin outcome `ω` (one fair-bit stream per
original edge, `coinSpace`):

1. `retained`: the fallback `μ = min_g A(g)`, the best one-respecting cut.
2. `sampleSet μ ω`: the sample drawn by the exact ratio coins with law (2) (`coinOut`).
3. If the coins exceed the cap `200(m + n)` (`capAbort`), return `μ`.
4. Otherwise return the least of `μ` and the values `D(e,f)` of the candidate family
   (`Theorem_5_1b.family`) of the sample.

* `output_isCut`, `minCut_le_output` (soundness): every returned value is the capacity of a genuine
  cut, so it is never below `λ`.
* `output_eq_eval`: when the coins do not abort and the family is nonempty, the returned value is
  `min(μ, ·)` of the value computed by the bottom-up pass over the laminar oriented candidate shores
  (`FamilyEvaluation.family_min_eq`), with the contraction of the sample realised by the component
  map `compMap`.
* `theorem_5_1` (success): if `λ > 0` and some minimum cut crosses at most two tree edges, then
  `P[output = λ] > 1/10`. The proof connects Lemma 5.3's event for the coins' sample to the
  condition `Σ(e) = Σ(f) ≠ ∅` of `optimum_mem_family` (via `sigma_eq_iff` and
  `boundary_sub2`) and removes the abort through `theorem_5_1_probability'`.

Not covered here: running time (linear-time construction of the family and of the pass), and the
reading of one shared bit stream instead of per-edge streams (see `Abort.lean`).
-/

namespace ExactMinCut.Section05

open Finset Classical ExactMinCut.Graph MeasureTheory ExactMinCut.Probability

noncomputable section

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-! ### The contraction of a sample, realised by components -/

section Contraction

variable (G : Multigraph V α) (F : Finset α)

/-- Each vertex goes to its `F`-component. -/
def compMap : V → {C // C ∈ comps G F} := fun v => ⟨comp G F v, mem_comps.2 ⟨v, rfl⟩⟩

lemma compMap_surj : Function.Surjective (compMap G F) := by
  rintro ⟨C, hC⟩
  obtain ⟨v, rfl⟩ := mem_comps.1 hC
  exact ⟨v, rfl⟩

lemma compMap_fib (u w : V) : compMap G F u = compMap G F w ↔ G.Joined F u w := by
  rw [compMap, compMap, Subtype.mk.injEq]
  exact comp_eq_iff

end Contraction

variable (G : Multigraph V α) (T : RootedTree V)

/-! ### The algorithm -/

/-- The fallback: the best one-respecting value `μ = min_g A(g)`. -/
def retained (hT : (univ : Finset T.TEdge).Nonempty) : ℝ :=
  univ.inf' hT (treePathSystem G T).A

/-- The sample drawn by the ratio coins. -/
def sampleSet (μ : ℝ) (ω : α → ℕ → Bool) : Finset α :=
  univ.filter fun a => (treePathSystem G T).coinOut μ ω a = true

/-- The values compared in step 4: the fallback and every candidate pair value. -/
def candVals (μ : ℝ) (samp : Finset α) : Finset ℝ :=
  insert μ ((family G T samp).image fun q => (treePathSystem G T).D q.1 q.2)

/-- **The output of Algorithm 1** as a function of the coins. -/
def output (hT : (univ : Finset T.TEdge).Nonempty) (ω : α → ℕ → Bool) : ℝ :=
  if ω ∈ (treePathSystem G T).capAbort (retained G T hT) (Fintype.card V) then retained G T hT
  else (candVals G T (retained G T hT) (sampleSet G T (retained G T hT) ω)).min'
    (insert_nonempty _ _)

variable {G T}

lemma retained_le (hT : (univ : Finset T.TEdge).Nonempty) (g : T.TEdge) :
    retained G T hT ≤ (treePathSystem G T).A g :=
  inf'_le _ (mem_univ g)

lemma retained_isCut (hT : (univ : Finset T.TEdge).Nonempty) :
    ∃ S, Multigraph.IsCut S ∧ G.cutCap S = retained G T hT := by
  obtain ⟨g, -, hg⟩ := exists_mem_eq_inf' hT (treePathSystem G T).A
  refine ⟨T.sub g, isCut_sub T g, ?_⟩
  rw [retained, hg, A_eq_cutCap]

lemma output_le_retained (hT : (univ : Finset T.TEdge).Nonempty) (ω : α → ℕ → Bool) :
    output G T hT ω ≤ retained G T hT := by
  unfold output
  split_ifs
  · exact le_rfl
  · exact min'_le _ _ (mem_insert_self _ _)

/-- **Soundness.** Every returned value is the capacity of a genuine cut. -/
theorem output_isCut (hT : (univ : Finset T.TEdge).Nonempty) (ω : α → ℕ → Bool) :
    ∃ S, Multigraph.IsCut S ∧ G.cutCap S = output G T hT ω := by
  unfold output
  split_ifs
  · exact retained_isCut hT
  · set s := candVals G T (retained G T hT) (sampleSet G T (retained G T hT) ω)
    have hm : s.min' (insert_nonempty _ _) ∈ s := min'_mem _ _
    generalize s.min' (insert_nonempty _ _) = x at hm ⊢
    rcases mem_insert.1 hm with h | h
    · rw [h]; exact retained_isCut hT
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      have hne := family_ne G hq
      exact ⟨T.sub2 q.1 q.2, (candidate_cut G T hne).1, (candidate_cut G T hne).2⟩

/-- **Soundness.** The output is never below the minimum cut. -/
theorem minCut_le_output (hT : (univ : Finset T.TEdge).Nonempty) (ω : α → ℕ → Bool) :
    G.minCut ≤ output G T hT ω := by
  obtain ⟨S, hS, h⟩ := output_isCut hT ω
  rw [← h]; exact G.minCut_le hS

/-- **The returned value is the bottom-up evaluation.** Without abort and with a nonempty family,
the output is `min(μ, ·)` of the minimum of the values computed by the pass over the oriented
candidate shores, and those values are the shores' cut capacities. -/
theorem output_eq_eval (hT : (univ : Finset T.TEdge).Nonempty) (ω : α → ℕ → Bool)
    (hab : ω ∉ (treePathSystem G T).capAbort (retained G T hT) (Fintype.card V)) (r : V)
    (h : (family G T (sampleSet G T (retained G T hT) ω)).Nonempty) :
    let samp := sampleSet G T (retained G T hT) ω
    Laminar (candShores G T samp r) ∧
      (∀ A ∈ candShores G T samp r, evalCut (candShores G T samp r) G A = G.cutCap A) ∧
      ∃ H : (candShores G T samp r).Nonempty,
        output G T hT ω = min (retained G T hT)
          ((candShores G T samp r).inf' H (evalCut (candShores G T samp r) G)) := by
  intro samp
  obtain ⟨hL, -, hev, hmin⟩ := family_min_eq G (compMap G samp) (compMap_surj G samp)
    (compMap_fib G samp) r h
  refine ⟨hL, hev, by unfold candShores; exact (h.image _).image _, ?_⟩
  rw [hmin]
  have hinf : ∀ q ∈ family G T samp,
      (family G T samp).inf' h (fun q => G.cutCap (T.sub2 q.1 q.2)) ≤
        (treePathSystem G T).D q.1 q.2 := fun q hq =>
    (inf'_le (fun q : T.TEdge × T.TEdge => G.cutCap (T.sub2 q.1 q.2)) hq).trans_eq
      (D_eq_cutCap G T q.1 q.2).symm
  obtain ⟨q₀, hq₀, hq₀v⟩ := exists_mem_eq_inf' h fun q => G.cutCap (T.sub2 q.1 q.2)
  unfold output
  rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
  apply le_antisymm
  · apply le_min (min'_le _ _ (mem_insert_self _ _))
    rw [hq₀v, ← D_eq_cutCap]
    exact min'_le _ _ (mem_insert_of_mem (mem_image.2 ⟨q₀, hq₀, rfl⟩))
  · apply le_min' _ _ _
    intro y hy
    rcases mem_insert.1 hy with hy | hy
    · rw [hy]; exact min_le_left _ _
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
      exact (min_le_right _ _).trans (hinf q hq)

/-! ### Success probability -/

/-- A shortest optimal pair exists whenever some pair of distinct tree edges attains `λ`. -/
lemma exists_shortestOptimal {e₀ f₀ : T.TEdge} (hne : e₀ ≠ f₀)
    (hD : (treePathSystem G T).D e₀ f₀ = G.minCut) :
    ∃ e f, (treePathSystem G T).IsShortestOptimalPair e f ∧
      (treePathSystem G T).D e f = G.minCut := by
  set Opt := (univ : Finset (T.TEdge × T.TEdge)).filter
    fun p => p.1 ≠ p.2 ∧ (treePathSystem G T).D p.1 p.2 = G.minCut
  have hOpt : Opt.Nonempty := ⟨(e₀, f₀), mem_filter.2 ⟨mem_univ _, hne, hD⟩⟩
  obtain ⟨p, hp, hmin⟩ := Opt.exists_min_image (fun p => (treePathSystem G T).len p.1 p.2) hOpt
  obtain ⟨-, hp1, hp2⟩ := mem_filter.1 hp
  refine ⟨p.1, p.2, ⟨hp1, fun e' f' h => hp2 ▸ minCut_le_D G T h, fun e' f' h heq => ?_⟩, hp2⟩
  exact hmin (e', f') (mem_filter.2 ⟨mem_univ _, h, heq.trans hp2⟩)

lemma mem_F_iff (e : T.TEdge) (a : α) :
    a ∈ (treePathSystem G T).F e ↔ e ∈ treePath G T a := by
  rw [F_eq_boundary, mem_treePath_iff]
  simp [Multigraph.boundary]

/-- **Lemma 5.3's event gives the condition of `optimum_mem_family`.** If the sample misses the
cut of `(e,f)` but contains some edge of `cutBoundary ∪ common`, then `Σ(e) = Σ(f) ≠ ∅`. -/
lemma sigma_of_event {e f : T.TEdge} {samp : Finset α}
    (h1 : ∀ a ∈ (treePathSystem G T).cutBoundary e f, a ∉ samp)
    (h2 : ∃ a ∈ (treePathSystem G T).cutBoundary e f ∪ (treePathSystem G T).common e f,
      a ∈ samp) :
    sigma G T samp e = sigma G T samp f ∧ sigma G T samp e ≠ ∅ := by
  have hcb : ∀ a, G.Crosses (T.sub2 e f) a → a ∈ (treePathSystem G T).cutBoundary e f := by
    intro a ha
    have : a ∈ G.boundary (T.sub2 e f) := by simp [Multigraph.boundary, ha]
    rw [boundary_sub2] at this
    exact this
  refine ⟨(sigma_eq_iff samp e f).2 fun a ha hc => h1 a (hcb a hc) ha, ?_⟩
  obtain ⟨a, ha, has⟩ := h2
  rcases mem_union.1 ha with hc | hc
  · exact absurd has (h1 a hc)
  · have haF : a ∈ (treePathSystem G T).F e := (mem_inter.1 hc).1
    rw [mem_F_iff] at haF
    exact nonempty_iff_ne_empty.1 ⟨a, mem_filter.2 ⟨has, haF⟩⟩

/-- **Theorem 5.1 (end to end).** If `λ > 0` and the tree crosses some minimum cut at most twice,
Algorithm 1 returns `λ` with probability greater than `1/10` over the coins. -/
theorem theorem_5_1 (hT : (univ : Finset T.TEdge).Nonempty) (hpos : 0 < G.minCut)
    {S : Finset V} (hS : G.IsMinCut S) (hB : (treeBoundary T S).card ≤ 2) :
    ENNReal.ofReal (1 / 10) < coinSpace α {ω | output G T hT ω = G.minCut} := by
  set μ := retained G T hT with hμdef
  have hμ : ∀ g, μ ≤ (treePathSystem G T).A g := retained_le hT
  have hlm : G.minCut ≤ μ := by
    obtain ⟨S', hS', h⟩ := retained_isCut (G := G) hT
    rw [hμdef, ← h]; exact G.minCut_le hS'
  by_cases hc : μ = G.minCut
  · -- the one-respecting fallback is already optimal: the output is always `λ`
    have : {ω | output G T hT ω = G.minCut} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_antisymm ((output_le_retained hT ω).trans hc.le) (minCut_le_output hT ω)
    rw [this, measure_univ]
    exact ENNReal.ofReal_lt_one.2 (by norm_num)
  have hlt : G.minCut < μ := lt_of_le_of_ne hlm (Ne.symm hc)
  rcases minCut_attained_of_two_respecting G T hS hB with ⟨g, hg⟩ | ⟨e₀, f₀, hne, hD⟩
  · exact absurd (hμ g) (by rw [hg]; exact not_le.2 hlt)
  obtain ⟨e, f, hopt, hDef⟩ := exists_shortestOptimal hne hD
  have hDμ : (treePathSystem G T).D e f < μ := hDef ▸ hlt
  have hbetter : ∀ g, (treePathSystem G T).D e f < (treePathSystem G T).A g :=
    fun g => lt_of_lt_of_le hDμ (hμ g)
  have hμpos : 0 < μ := lt_of_lt_of_le hpos hlm
  refine lt_of_lt_of_le (theorem_5_1_probability' G T hopt hμpos hμ hDμ) (measure_mono ?_)
  rintro ω ⟨⟨hEv1, hEv2⟩, hab⟩
  set samp := sampleSet G T μ ω with hsamp
  have hmem : ∀ a, a ∈ samp ↔ (treePathSystem G T).coinOut μ ω a = true := by
    intro a; simp [hsamp, sampleSet]
  have h1 : ∀ a ∈ (treePathSystem G T).cutBoundary e f, a ∉ samp := by
    intro a ha has
    have := hEv1 a ha
    rw [(hmem a).1 has] at this
    exact Bool.noConfusion this
  have h2 : ∃ a ∈ (treePathSystem G T).cutBoundary e f ∪ (treePathSystem G T).common e f,
      a ∈ samp := by
    by_contra hcon
    push Not at hcon
    apply hEv2
    intro a ha
    have := hcon a ha
    rw [hmem] at this
    simpa using this
  obtain ⟨hSig, hSne⟩ := sigma_of_event h1 h2
  have hle : output G T hT ω ≤ G.minCut := by
    unfold output
    rw [ite_eq_right_of_eq_false _ _ (eq_false hab), ← hDef]
    rcases optimum_mem_family (samp := samp) hopt hbetter hμ hSig hSne with h | h
    · exact min'_le _ _ (mem_insert_of_mem (mem_image.2 ⟨_, h, rfl⟩))
    · rw [(treePathSystem G T).D_comm]
      exact min'_le _ _ (mem_insert_of_mem (mem_image.2 ⟨_, h, rfl⟩))
  exact le_antisymm hle (minCut_le_output hT ω)

end

end ExactMinCut.Section05

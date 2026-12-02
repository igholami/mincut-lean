import Mathlib
import ExactMinCut.MachineBase
import ExactMinCut.MainTheoremR

/-!
# The machine-faithful base family on every recursion instance

Paper reference: §6 (the base distribution), §6.2 (the stored maximum spanning tree, the bracket
`w ≤ λ ≤ s·w`, the test sample size `L_s`).

**(3) The guarantee's hypotheses, discharged** (`machLawAlg_guarantee_mst`):
* the bracket `wr = min_T c` from the maximum spanning tree `T` (`ScaleBracket.scale_bracket`:
  `wr ≤ λ ≤ m·wr`), so `16λ ≤ 2^{C.T}·wr` once `2^{C.T} ≥ 16m` (`TOf`, `pow_TOf`);
* the test budget `∑_{i≤T} testBound ≤ 1/4000` from `L_s = 2h`, `h = hOf nv T`
  (`sum_testBound_le`, `LsOf_hOf`), with `δ₂ = 1/4000`;
* the forest count `L = baseLnum nv` (`hLc`, `L ≥ 32000`);
* the stored tree `T.image firstRep` spans (`Section6Complete.t0_spanning`).

**`base_of_tie_law`** (`h0` with `ε₀ = 0` on the pair graph). Fed the conclusion of
`TieWeights.sec6Raw2_law_tie`, which carries no distinct-capacity hypothesis, the machine's decoded
output law is `B.μ.map some` for a pair-graph tree law `B` with the guarantee `1/200`.

**Relabelling to every instance.**
* `vertexLift`, `vertexLift_guarantee`: a vertex renaming `W ≃ Fin nv` preserves the guarantee.
  This is `liftLaw` with the empty forest, plus `cut_transfer`/`marked49_transfer`/
  `marked74_transfer`.
* `AggSpec`: the specification an aggregation program must meet. The pair graph is loop-free and
  simple, every non-loop edge of the instance is an original edge of a pair with the same ends,
  capacities match, and pair capacities are sums. `AggSpec.relabel` makes it a `Relabel`.
* `instance_guarantee`: the pair-graph law relabelled to the instance keeps the guarantee.
* `MachData`, `MachData.law`, `MachData.guarantee`, `B0`, `B0_some`: the machine-faithful base
  family. On every instance for which the machine supplies base data (vertex renaming, aggregation
  meeting `AggSpec`, the pair-graph law of `base_of_tie_law`), the relabelled machine law;
  otherwise `baseFamLitAlg`. Guarantee `targetProb 0` everywhere.
* **`main_faithful_machineBase`**: the faithful main theorem (`MSTBase.main_faithful_B_all`) with
  base family `B0 sel`, in the paper's identifier orders.

**Not done.** The aggregation program itself, i.e. a verified machine program whose output meets
`AggSpec` for the recursion's quotient instances (loop deletion, grouping parallel edges by
endpoint pair, summing capacities, the pair table). Until it exists, `sel` must be supplied, and the
machine branch of `B0` is used only on instances where the aggregated data is given. `hex`
(connectivity of the pair graph, for `sec6Raw2_law_tie`) follows from `λ > 0` through the
relabelling. That step is not spelled out here.
-/

namespace ExactMinCut.MachineBaseInst

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section06
  ExactMinCut.Section06.Section6Final ExactMinCut.Model ExactMinCut.Section10 ExactMinCut.MachineBase
  ExactMinCut.Section09
open ExactMinCut.Section06.Section6Full (UofM UofM_pos)
open ExactMinCut.Section06.ScaleProg ExactMinCut.Section06.ScaleChain ExactMinCut.Section06.ScaleChainW
  ExactMinCut.Section09.CountSampler
open scoped ENNReal

noncomputable section

/-! ### (3) The guarantee's hypotheses from the maximum spanning tree and the parameters -/

section Discharge

variable {w w₀ : ℕ} {p : Program}
variable {nv m mo : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m)) {ord : Fin nv → ℕ}
variable {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

/-- The test sample-size index: `L_s = 2h ≥ 20 log(8000 (T+1) n⁴)`. -/
def hOf (nv T : ℕ) : ℕ := ⌈10 * Real.log (8000 * ((T : ℝ) + 1) * (nv : ℝ) ^ 4)⌉₊ + 1

lemma hOf_pos (nv T : ℕ) : 1 ≤ hOf nv T := Nat.le_add_left 1 _

lemma LsOf_hOf (nv T : ℕ) : 20 * Real.log (8000 * ((T : ℝ) + 1) * (nv : ℝ) ^ 4) ≤ LsOf (hOf nv T) := by
  unfold LsOf hOf
  have := Nat.le_ceil (10 * Real.log (8000 * ((T : ℝ) + 1) * (nv : ℝ) ^ 4))
  push_cast
  linarith

/-- The number of scale doublings: `2^T ≥ 16 m`. -/
def TOf (m : ℕ) : ℕ := Nat.clog 2 (16 * m) + 1

lemma TOf_pos (m : ℕ) : 0 < TOf m := Nat.succ_pos _

lemma pow_TOf (m : ℕ) : (16 * m : ℝ) ≤ 2 ^ TOf m := by
  have h1 : 16 * m ≤ 2 ^ Nat.clog 2 (16 * m) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (16 * m) ≤ 2 ^ TOf m :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  exact_mod_cast h1.trans h2

/-- **The machine-faithful base law has guarantee `1/200`, with every parameter discharged.** On the
pair graph: the bracket is the least capacity of the maximum spanning tree `T` (`scale_bracket`),
`C.T` doublings with `2^{C.T} ≥ 16 m`, `L_s = 2h` with `h ≥ hOf nv C.T` (test budget
`sum_testBound_le`), `L = baseLnum nv`, and the stored tree is `T` on original edges. The machine
supplies the MA order `ord` and the post-prefix state `S` (`sec6Raw2_law` produces both). -/
theorem machLawAlg_guarantee_mst {C : CPar} {h WA : ℕ} (hh : h = hOf nv C.T)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card (Fin nv)) (hlam : 0 < G.minCut)
    (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (hcap : ∀ e, G.cap e = pcap pair c e)
    (hGpos : ∀ e, 0 < G.cap e)
    {T : Finset (Fin m)} (hT : G.IsMaxSTOn univ G.cap T) (hTne : T.Nonempty)
    (hCT : (16 * m : ℝ) ≤ 2 ^ C.T)
    (hinj : Function.Injective ord) (hMA : MAOrder G ord)
    {S : State} (hin : WIn G ord C WA (T.inf' hTne G.cap) S) :
    let wr := T.inf' hTne G.cap
    have hwr : 0 < wr := (Finset.lt_inf'_iff _).2 fun e _ => hGpos e
    have hT₀ : (origGraph G pair c hc).IsSpanningTree (T.image (Section6Complete.firstRep pair hsurj)) :=
      Section6Complete.t0_spanning pair hsurj hc hT.2.1
    HasCommonGuarantee _ (machLawAlg (w := w) (p := p) G (baseLnum nv) hinj hloop hsimple hV C h WA
      S hwr hc hsurj (T.image (Section6Complete.firstRep pair hsurj)) hT₀) (1 / 200) := by
  intro wr hwr hT₀
  have hCT0 : 0 < C.T := by
    by_contra h0
    push Not at h0
    have : C.T = 0 := by omega
    rw [this, pow_zero] at hCT
    have hm : (1 : ℝ) ≤ m := by
      obtain ⟨e, -⟩ := hTne
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact e.elim0)
    linarith
  -- the bracket
  obtain ⟨f, hf, hfeq⟩ := exists_mem_eq_inf' hTne G.cap
  have hmin : ∀ g ∈ T, G.cap f ≤ G.cap g := fun g hg => hfeq ▸ inf'_le _ hg
  have hTmax : G.IsMaxST G.cap T := ⟨hT.2.1, fun T' hT' => hT.2.2 T' (subset_univ _) hT'⟩
  obtain ⟨hwl, hwu⟩ := ExactMinCut.Section06.scale_bracket (G := G) hV hTmax hf hmin
  have hwr_eq : wr = G.cap f := hfeq
  have hwl' : wr ≤ G.minCut := by rw [hwr_eq]; exact hwl
  have hTl : 16 * G.minCut ≤ 2 ^ C.T * wr := by
    rw [hwr_eq]
    rw [Fintype.card_fin] at hwu
    have hw0 : 0 ≤ G.cap f := (hGpos f).le
    nlinarith
  -- the test budget
  have hn : (1 : ℝ) ≤ Fintype.card (Fin nv) := by exact_mod_cast hV.le
  have hLs : 20 * Real.log (8000 * ((C.T : ℝ) + 1) * (Fintype.card (Fin nv) : ℝ) ^ 4) ≤ LsOf h := by
    rw [hh, Fintype.card_fin]; exact LsOf_hOf nv C.T
  have hsum := ExactMinCut.Section06.sum_testBound_le G ord (lam := G.minCut) (w := wr) hLs hn
  have hδ : ∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr (LsOf h) i + 1 / 4000 ≤
      1 / 2000 := by linarith
  -- the forest count
  have hL32 : 32000 ≤ baseLnum nv := le_max_left _ _
  have hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card (Fin nv) : ℝ) - 1) / (1 / 4000))
      ≤ (baseLnum nv : ℝ) := by
    rw [Fintype.card_fin]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have hh1 : 1 ≤ h := by rw [hh]; exact hOf_pos nv C.T
  convert machLawAlg_guarantee (p := p) G hh1 hC hL hWA hin hinj hloop hsimple hV hMA hlam hwr hCT0 hwl' hTl (baseLnum nv)
    hL32 hc hsurj hcap _ hT₀ (by norm_num : (0 : ℝ) < 1 / 4000) hLc hδ

/-- **The machine base program's law on the pair graph, with guarantee (`h0`, `ε₀ = 0`).** Feed it
the conclusion of `TieWeights.sec6Raw2_law_tie` (no distinct-capacity hypothesis): for the decoded
output law `X` of the machine's Section 6 program, there is a tree law on the original edges with
the common guarantee `1/200` whose law, wrapped in `some`, is exactly `X`. -/
theorem base_of_tie_law {C : CPar} {h WA : ℕ} (hh : h = hOf nv C.T)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card (Fin nv)) (hlam : 0 < G.minCut)
    (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (hcap : ∀ e, G.cap e = pcap pair c e)
    (hGpos : ∀ e, 0 < G.cap e) (hCT : (16 * m : ℝ) ≤ 2 ^ C.T)
    {X : Measure (Option (Finset (Fin mo)))}
    (hX : ∃ T : Finset (Fin m), ∃ hTne : T.Nonempty, G.IsMaxSTOn univ G.cap T ∧
      ∃ ord : Fin nv → ℕ, ∃ hinj : Function.Injective ord, MAOrder G ord ∧
        ∃ S, WIn G ord C WA (T.inf' hTne G.cap) S ∧
        X = Section6Program.optLaw
          ((fullAlg G (baseLnum nv) hinj hloop hsimple hV (μ0W w p C m nv h WA S)
            (UofM (T.inf' hTne G.cap)) (UofM_pos ((Finset.lt_inf'_iff _).2 fun e _ => hGpos e))
            hc hsurj).map (treeAlg G (baseLnum nv) (T.image (Section6Complete.firstRep pair hsurj))))) :
    ∃ B : TreeLaw (origGraph G pair c hc), HasCommonGuarantee _ B (1 / 200) ∧ X = B.μ.map some := by
  obtain ⟨T, hTne, hT, ord, hinj, hMA, S, hin, hXeq⟩ := hX
  have hwr : 0 < T.inf' hTne G.cap := (Finset.lt_inf'_iff _).2 fun e _ => hGpos e
  have hT₀ : (origGraph G pair c hc).IsSpanningTree
      (T.image (Section6Complete.firstRep pair hsurj)) :=
    Section6Complete.t0_spanning pair hsurj hc hT.2.1
  refine ⟨machLawAlg (w := w) (p := p) G (baseLnum nv) hinj hloop hsimple hV C h WA S hwr hc
    hsurj _ hT₀, ?_, ?_⟩
  · exact machLawAlg_guarantee_mst (w := w) (w₀ := w₀) (p := p) G hh hC hL hWA hloop hsimple hV
      hlam hc hsurj hcap hGpos hT hTne hCT hinj hMA hin
  · exact machine_eq_machLaw G (baseLnum nv) hinj hloop hsimple hV C h WA S hwr hc hsurj _ hT₀ hXeq

end Discharge

/-! ### Relabelling to every recursion instance -/

section Relabel

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-- **Vertex relabelling.** A tree law on `H` with vertices renamed by a bijection `e` lifts to `H`
(the trees are the same edge sets). -/
def vertexLift {nv : ℕ} (H : Multigraph W E) (e : W ≃ Fin nv) (L : TreeLaw (H.quotient e)) :
    TreeLaw H :=
  liftLaw H e.surjective (F := ∅)
    (fun u v => by rw [joined_empty_iff]; exact e.injective.eq_iff)
    (fun _ h => absurd h (Finset.notMem_empty _)) (by rw [card_empty, compCount_empty]; simp) L

/-- The guarantee survives vertex relabelling. -/
theorem vertexLift_guarantee {nv : ℕ} (H : Multigraph W E) (e : W ≃ Fin nv)
    (L : TreeLaw (H.quotient e)) {p : ℝ} (hp1 : p ≤ 1) (hg : HasCommonGuarantee _ L p) :
    HasCommonGuarantee H (vertexLift H e L) p := by
  have hπ : ∀ u v, e u = e v ↔ H.Joined (∅ : Finset E) u v := fun u v => by
    rw [joined_empty_iff]; exact e.injective.eq_iff
  have hloop : ∀ x ∈ (∅ : Finset E), (H.ends x).1 ≠ (H.ends x).2 :=
    fun _ h => absurd h (Finset.notMem_empty _)
  have hfor : (∅ : Finset E).card + compCount H (∅ : Finset E) = Fintype.card W := by
    rw [card_empty, compCount_empty]; simp
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun S hS => ?_⟩
  · have := marked49_transfer (G := H) e.surjective L hp1 hg hB (Finset.disjoint_empty_left B)
    unfold vertexLift
    rw [liftLaw_real H e.surjective hπ hloop hfor L (fun T => Disjoint T B)]
    simpa using this
  · have hB' : H.capOf B ≤ 74 / 100 * H.minCut := by
      rw [show (74 : ℝ) / 100 = 37 / 50 by norm_num]; exact hB
    have := marked74_transfer (G := H) e.surjective hπ L hp1 hg hB'
      (Or.inl (Finset.disjoint_empty_left B))
    unfold vertexLift
    rw [liftLaw_real H e.surjective hπ hloop hfor L (fun T => (T ∩ B).card ≤ 1)]
    simpa using this
  · have := cut_transfer (G := H) e.surjective hπ L hp1 hg hS (Or.inl (by simp))
    unfold vertexLift
    rw [liftLaw_real H e.surjective hπ hloop hfor L (fun T => (T ∩ H.boundary S).card ≤ 2)]
    simpa using this

/-- **The aggregation specification.** On a graph `H` with vertices `Fin nv`: the pair graph `G` is
loop-free and simple, every non-loop edge of `H` is an original edge `orig a` of some pair `pair a`
with the same ends, its capacity is `c a`, and a pair's capacity is the sum over its originals.
This is what the aggregation program must output. -/
structure AggSpec {nv m mo : ℕ} (H : Multigraph (Fin nv) E) (G : Multigraph (Fin nv) (Fin m))
    (pair : Fin mo → Fin m) (c : Fin mo → ℝ) (orig : Fin mo ↪ E) : Prop where
  ends : ∀ a, G.ends (pair a) = H.ends (orig a) ∨ G.ends (pair a) = (H.ends (orig a)).swap
  cap : ∀ a, c a = H.cap (orig a)
  loop : ∀ x, (∀ a, orig a ≠ x) → (H.ends x).1 = (H.ends x).2
  loopless : ∀ e, (G.ends e).1 ≠ (G.ends e).2
  simple : Simple G
  surj : Function.Surjective pair
  pcap : ∀ e, G.cap e = pcap pair c e

omit [Fintype E] [DecidableEq E] in
/-- The aggregation specification is a relabelling of `H` to the original-edge graph. -/
theorem AggSpec.relabel {nv m mo : ℕ} {H : Multigraph (Fin nv) E} {G : Multigraph (Fin nv) (Fin m)}
    {pair : Fin mo → Fin m} {c : Fin mo → ℝ} {orig : Fin mo ↪ E}
    (hA : AggSpec H G pair c orig) (hc : ∀ a, 0 < c a) :
    Relabel H (origGraph G pair c hc) orig :=
  ⟨fun a => hA.ends a, fun a => hA.cap a, hA.loop⟩

/-- **The machine base law on an instance**: a pair-graph tree law with the guarantee, relabelled
to the instance through the aggregation and the vertex renaming. -/
theorem instance_guarantee {nv m mo : ℕ} (H : Multigraph W E) (e : W ≃ Fin nv)
    {G : Multigraph (Fin nv) (Fin m)} {pair : Fin mo → Fin m} {c : Fin mo → ℝ} {orig : Fin mo ↪ E}
    (hA : AggSpec (H.quotient e) G pair c orig) (hc : ∀ a, 0 < c a)
    (B : TreeLaw (origGraph G pair c hc)) (hB : HasCommonGuarantee _ B (1 / 200)) :
    HasCommonGuarantee H (vertexLift H e ((hA.relabel hc).law B)) (1 / 200) :=
  vertexLift_guarantee H e _ (by norm_num) ((hA.relabel hc).guarantee B hB)

end Relabel

/-! ### The machine base family and the main theorem -/

section Family

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The machine's base data on an instance `H`: the vertex renaming, the aggregation (with its
specification) and a pair-graph tree law with the guarantee (for the machine, the law of
`base_of_tie_law`). -/
structure MachData {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) where
  nv : ℕ
  m : ℕ
  mo : ℕ
  e : W ≃ Fin nv
  G : Multigraph (Fin nv) (Fin m)
  pair : Fin mo → Fin m
  c : Fin mo → ℝ
  orig : Fin mo ↪ E
  hc : ∀ a, 0 < c a
  agg : AggSpec (H.quotient e) G pair c orig
  B : TreeLaw (origGraph G pair c hc)
  hB : HasCommonGuarantee _ B (1 / 200)

/-- The tree law on the instance given by the machine's base data. -/
def MachData.law {W : Type} [Fintype W] [DecidableEq W] {H : Multigraph W E} (md : MachData H) :
    TreeLaw H :=
  vertexLift H md.e ((md.agg.relabel md.hc).law md.B)

lemma MachData.guarantee {W : Type} [Fintype W] [DecidableEq W] {H : Multigraph W E}
    (md : MachData H) : HasCommonGuarantee H md.law (targetProb 0) := by
  have h0 : targetProb 0 = 1 / 200 := by simp [targetProb]
  rw [h0]
  exact instance_guarantee H md.e md.agg md.hc md.B md.hB

/-- **The machine-faithful base family.** On every instance for which the machine supplies its base
data (`sel`), the relabelled machine law; otherwise `baseFamLitAlg`. It has the guarantee
`targetProb 0` everywhere. -/
def B0 (sel : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E), Good H →
    Option (MachData H)) : Family E (targetProb 0) := fun W _ _ H hH =>
  match sel W H hH with
  | some md => ⟨md.law, md.guarantee⟩
  | none => baseFamLitAlg W H hH

lemma B0_some (sel : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E), Good H →
    Option (MachData H)) {W : Type} [Fintype W] [DecidableEq W] {H : Multigraph W E}
    {hH : Good H} {md : MachData H} (h : sel W H hH = some md) : (B0 sel W H hH).1 = md.law := by
  unfold B0; rw [h]

end Family

section Main

open ExactMinCut.MSTBase ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
  ExactMinCut.Section10.LevelStopE4

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **The faithful main theorem with the machine-faithful base family**, edges `Fin m`, the
paper's identifier orders: for every selection of machine base data, the complete capped procedure
always returns a cut capacity (`≥ λ`) and returns `λ` with probability `> 2/3`, given the
expected-work bound. -/
theorem main_faithful_machineBase
    (sel : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W (Fin m)), Good H →
      Option (MachData H))
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ (Fin m) s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLawB (sigmaOf LevelStopE.eId) (mem_idL (m := m))
      (List.finRange m) (B0 sel) s v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawB (sigmaOf LevelStopE.eId) (mem_idL (m := m))
      (List.finRange m) (B0 sel) s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawB (sigmaOf LevelStopE.eId) (mem_idL (m := m)) (List.finRange m) (B0 sel)
        s v G hpos hV).real {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_faithful_B_all (sigmaOf LevelStopE.eId) mem_idL (List.finRange m) (B0 sel) s v G hpos hV r
    work W hwm hW0 hWt hW

end Main

end

end ExactMinCut.MachineBaseInst

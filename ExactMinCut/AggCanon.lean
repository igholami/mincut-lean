import Mathlib
import ExactMinCut.MachineBaseInst

/-!
# Canonical aggregation data, pair-graph connectivity, and a selection with no fallback

Paper reference: §6.1 ("aggregate parallel edges into pairs"), §6.2.

* **`hex_of_aggSpec`**: for aggregation data meeting `MachineBaseInst.AggSpec` on an instance with
  `λ > 0` and at least two vertices, the pair graph has `λ > 0` and a spanning tree. This is the
  hypothesis `hex` of `TieWeights.sec6Raw2_law_tie`: renaming vertices does not lower `λ`
  (`minCut_le_minCut_quotient`), the relabelling preserves it (`Relabel.minCut`,
  `origGraph_minCut`), and a connected graph has a Kruskal spanning tree.
* **`exists_aggSpec`**: canonical aggregation data exist on every graph on `Fin nv` with positive
  capacities. The originals are the non-loop edges (`loopDel`) and the pairs are the sorted
  endpoint pairs used (`Section06.aggG`), both indexed by `Fintype.equivFin`. All seven `AggSpec`
  fields come from `aggG`'s properties (`matSort_ends`, `agg_loopless`, `agg_simple`,
  `aggPair_surj`, `agg_cap`).
* `Provider`: a pair-graph base law with the guarantee for every connected pair graph (for the
  machine, the law of `base_of_tie_law`).
* **`selCanon`, `selCanon_some`**: the selection built from the canonical aggregation and a
  provider. On every instance with `λ > 0` it returns machine data, so `B0 (selCanon prov)` has
  **no `baseFamLitAlg` fallback** on any instance with `λ > 0`.

**Not done: the aggregation program.** No verified machine program yet writes the aggregation data
into the memory layout `sec6Raw2_law_tie` consumes (pair ends at `C.ZE`, pair capacities at real
`0 + e`, the pair table at `PR`, original capacities at `CAP`, `Tab PT`, `LH`, `TLay`). The
canonical data here use `Fintype.equivFin` for the labels. A program must produce the same labels,
or the provider must be shown independent of the labelling, for the machine's law to be the
provider's law on the canonical data. The provider itself is a parameter: for the machine it is
`base_of_tie_law`'s law, which exists under the layout and word-size hypotheses of
`sec6Raw2_law_tie`.
-/

namespace ExactMinCut.AggCanon

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section06
  ExactMinCut.Section10 ExactMinCut.MachineBaseInst
open scoped ENNReal

noncomputable section

section Conn

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-- **Pair-graph connectivity (`hex` of `sec6Raw2_law_tie`) from `λ > 0`.** If the aggregation data
meets `AggSpec` for an instance with `λ > 0` and at least two vertices, the pair graph has a
spanning tree. -/
theorem hex_of_aggSpec {nv m mo : ℕ} (H : Multigraph W E) (e : W ≃ Fin nv)
    {G : Multigraph (Fin nv) (Fin m)} {pair : Fin mo → Fin m} {c : Fin mo → ℝ} {orig : Fin mo ↪ E}
    (hA : AggSpec (H.quotient e) G pair c orig) (hc : ∀ a, 0 < c a) (hlam : 0 < H.minCut)
    (hV : 1 < Fintype.card W) : (0 < G.minCut) ∧ ∃ T₁, G.IsSpanningTree T₁ := by
  have hVn : 1 < Fintype.card (Fin nv) := by rw [← Fintype.card_congr e]; exact hV
  have h1 : H.minCut ≤ (H.quotient e).minCut := H.minCut_le_minCut_quotient e.surjective hVn
  have h2 : (H.quotient e).minCut = (origGraph G pair c hc).minCut := (hA.relabel hc).minCut
  have h3 : (origGraph G pair c hc).minCut = G.minCut := origGraph_minCut G hc hA.pcap
  have hlamG : 0 < G.minCut := by linarith
  have hnv : 0 < nv := by rw [Fintype.card_fin] at hVn; omega
  have : Nonempty (Fin nv) := ⟨⟨0, hnv⟩⟩
  have hsp : G.Spans univ := spans_of_minCut_pos G hlamG
  refine ⟨hlamG, kruskal G (univ : Finset (Fin m)).toList, kruskal_isSpanningTree G _ ?_⟩
  rw [Finset.toList_toFinset]; exact hsp

end Conn

/-! ### Canonical aggregation data -/

section Canon

variable {E : Type} [Fintype E] [DecidableEq E]

/-- **Canonical aggregation data exist** for every graph on `Fin nv` with positive capacities:
the original edges are the non-loop edges, the pairs are the sorted endpoint pairs used
(`Section06.aggG` of the loop-free graph), both indexed through `Fintype.equivFin`. -/
theorem exists_aggSpec {nv : ℕ} (H : Multigraph (Fin nv) E) (hpos : ∀ e, 0 < H.cap e) :
    ∃ m mo : ℕ, ∃ G : Multigraph (Fin nv) (Fin m), ∃ pair : Fin mo → Fin m, ∃ c : Fin mo → ℝ,
      ∃ orig : Fin mo ↪ E, (∀ a, 0 < c a) ∧ AggSpec H G pair c orig := by
  set O := {e : E // (H.ends e).1 ≠ (H.ends e).2}
  set Go := loopDel H
  have hloopO : ∀ a, (Go.ends a).1 ≠ (Go.ends a).2 := fun a => a.2
  set A := aggG Go hloopO
  set eA := Fintype.equivFin (AggE Go)
  set eO := Fintype.equivFin O
  let G : Multigraph (Fin nv) (Fin (Fintype.card (AggE Go))) :=
    { ends := fun k => A.ends (eA.symm k), cap := fun k => A.cap (eA.symm k),
      cap_nonneg := fun k => A.cap_nonneg _ }
  let pair : Fin (Fintype.card O) → Fin (Fintype.card (AggE Go)) :=
    fun a => eA (aggPair Go hloopO (eO.symm a))
  let c : Fin (Fintype.card O) → ℝ := fun a => H.cap (eO.symm a).1
  let orig : Fin (Fintype.card O) ↪ E := eO.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hc : ∀ a, 0 < c a := fun a => hpos _
  refine ⟨_, _, G, pair, c, orig, hc, ⟨fun a => ?_, fun a => rfl, fun x hx => ?_, fun k => ?_,
    ?_, ?_, fun k => ?_⟩⟩
  · -- ends
    have key : G.ends (pair a) = (aggPairV Go hloopO (eO.symm a)).1 := by
      show A.ends (eA.symm (eA (aggPair Go hloopO (eO.symm a)))) = _
      rw [Equiv.symm_apply_apply]; rfl
    rw [key]
    rcases matSort_ends (aggPairV_spec Go hloopO (eO.symm a)) with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  · -- loops are exactly the non-originals
    by_contra hne
    exact hx (eO ⟨x, hne⟩) (by simp [orig, Function.Embedding.subtype]; rfl)
  · exact agg_loopless Go hloopO (eA.symm k)
  · -- simple
    intro k l hkl
    exact eA.symm.injective (agg_simple Go hloopO (eA.symm k) (eA.symm l) hkl)
  · -- every pair has an original
    intro k
    obtain ⟨a, ha⟩ := aggPair_surj Go hloopO (eA.symm k)
    exact ⟨eO a, by simp [pair, ha]⟩
  · -- pair capacities are sums
    show A.cap (eA.symm k) = ∑ a ∈ univ.filter (fun a => pair a = k), c a
    rw [agg_cap]
    unfold pcap
    refine Finset.sum_bij' (fun a _ => eO a) (fun a _ => eO.symm a) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      simp [pair, ha]
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      have : eA (aggPair Go hloopO (eO.symm a)) = k := ha
      rw [← this, Equiv.symm_apply_apply]
    · intro a _; simp
    · intro a _; simp
    · intro a _; simp [c]; rfl

end Canon

/-! ### A selection with no fallback on instances with `λ > 0` -/

section Select

variable {E : Type} [Fintype E] [DecidableEq E]

/-- A provider of pair-graph base laws with the guarantee: for aggregation data meeting `AggSpec`
on a connected pair graph, a tree law on the original edges with the guarantee `1/200`. For the
machine it is the law of `base_of_tie_law` (the machine's Section 6 program on that data). -/
abbrev Provider : Type :=
  ∀ {nv m mo : ℕ} (G : Multigraph (Fin nv) (Fin m)) (pair : Fin mo → Fin m) (c : Fin mo → ℝ)
    (hc : ∀ a, 0 < c a), (0 < G.minCut) →
    {B : TreeLaw (origGraph G pair c hc) // HasCommonGuarantee _ B (1 / 200)}

/-- **The selection from the canonical aggregation.** On every instance with positive capacities and
`λ > 0`, the vertex renaming `Fintype.equivFin`, the canonical aggregation data (`exists_aggSpec`)
and the provider's law. Instances with `λ = 0` (one vertex) get `none`. -/
def selCanon (prov : Provider) (W : Type) [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hH : Good H) : Option (MachData H) :=
  if hlam : 0 < H.minCut then
    let e := Fintype.equivFin W
    let hpos : ∀ x, 0 < (H.quotient e).cap x := hH.2.1
    let hex := exists_aggSpec (H.quotient e) hpos
    let m := hex.choose
    let mo := hex.choose_spec.choose
    let G := hex.choose_spec.choose_spec.choose
    let pair := hex.choose_spec.choose_spec.choose_spec.choose
    let c := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let orig := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let hc := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    let hA := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2
    let hG := (hex_of_aggSpec H e hA hc hlam (one_lt_card_of_minCut_pos hlam)).1
    let B := prov G pair c hc hG
    some ⟨_, m, mo, e, G, pair, c, orig, hc, hA, B.1, B.2⟩
  else none

/-- **No fallback on instances with `λ > 0`**: the base family `B0 (selCanon prov)` is the
relabelled provider law on every instance with `λ > 0`. -/
theorem selCanon_some (prov : Provider) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    ∃ md : MachData H, selCanon prov W H hH = some md ∧ (B0 (selCanon prov) W H hH).1 = md.law := by
  cases h : selCanon prov W H hH with
  | none =>
    unfold selCanon at h
    split at h
    · exact absurd h (Option.some_ne_none _)
    · contradiction
  | some md => exact ⟨md, rfl, B0_some _ h⟩

end Select

end

end ExactMinCut.AggCanon

import Mathlib
import ExactMinCut.MainTheoremMST

/-!
# The step's initial tree is the unique maximum spanning tree for the tie-broken priority key

Paper reference: Lemma 7.1 ("`T` is a maximum spanning tree for these priorities", ties by integer
identifier), §9.

`MSTMain.mstSel H K ids ω` is the Kruskal pass over `mstList`: the identifier listing `ids`,
stable-sorted by tree time `1024K/(2^{R_e} c_e)` (increasing tree time = decreasing priority
`κ_e`; equal priorities keep the identifier order). Ranking the edges by their position in
`mstList` gives a strict real weight `mstRank` (`−position`), the encoding of the lexicographic key
(priority, then identifier).

* `pairwise_idxOf`: in a duplicate-free list, earlier elements have smaller index.
* `mstList_sorted`: `mstList` is sorted by tree time, i.e. by decreasing priority.
* **`mstSel_eq_maxST`**: if `ids` lists every edge once, **every** maximum spanning tree of `H` for
  the rank weight equals `mstSel`. So `mstSel` is the unique maximum spanning tree for the
  tie-broken key (`Graph.kruskal_eq_maxST`).
-/

namespace ExactMinCut.KruskalTie

open Finset Classical ExactMinCut.Graph ExactMinCut.Section10.AlgStepFinal ExactMinCut.MSTMain

noncomputable section

lemma pairwise_idxOf {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) :
    l.Pairwise fun a b => l.idxOf a < l.idxOf b := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h1 := List.get_idxOf hl ⟨i, hi⟩
  have h2 := List.get_idxOf hl ⟨j, hj⟩
  simp only [List.get_eq_getElem] at h1 h2
  rw [h1, h2]
  exact hij

variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-- The edges in the order Kruskal scans them: by tree time, ties by identifier. -/
def mstList (H : Multigraph W E) (K : ℕ) (ids : List E) (ω : (E → ℕ) × (E → E)) : List E :=
  ids.mergeSort fun a b => decide (timesU H.cap K ω a ≤ timesU H.cap K ω b)

omit [Fintype W] [DecidableEq W] [Fintype E] in
lemma mstSel_eq_kruskal (H : Multigraph W E) (K : ℕ) (ids : List E) (ω : (E → ℕ) × (E → E)) :
    mstSel H K ids ω = kruskal H (mstList H K ids ω) := rfl

omit [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] in
/-- **The scan order is by tree time** (decreasing priority `2^{R_e} c_e`). -/
theorem mstList_sorted (H : Multigraph W E) (K : ℕ) (ids : List E) (ω : (E → ℕ) × (E → E)) :
    (mstList H K ids ω).Pairwise fun a b => timesU H.cap K ω a ≤ timesU H.cap K ω b := by
  have h := List.pairwise_mergeSort
    (le := fun a b => decide (timesU H.cap K ω a ≤ timesU H.cap K ω b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
    (fun a b => by
      rcases le_total (timesU H.cap K ω a) (timesU H.cap K ω b) with h | h <;> simp [h]) ids
  exact h.imp fun hab => by simpa using hab

/-- The rank weight: minus the position in the scan order (the lexicographic key). -/
def mstRank (H : Multigraph W E) (K : ℕ) (ids : List E) (ω : (E → ℕ) × (E → E)) (e : E) : ℝ :=
  -((mstList H K ids ω).idxOf e : ℝ)

/-- **Uniqueness.** If `ids` lists every edge exactly once, every maximum spanning tree for the rank
weight (priority, ties by identifier) is the step's initial tree `mstSel`. -/
theorem mstSel_eq_maxST (H : Multigraph W E) (K : ℕ) {ids : List E} (hnd : ids.Nodup)
    (hall : ∀ e, e ∈ ids) (ω : (E → ℕ) × (E → E)) {T : Finset E}
    (hT : H.IsMaxSTOn univ (mstRank H K ids ω) T) : T = mstSel H K ids ω := by
  set l := mstList H K ids ω with hldef
  have hperm : l.Perm ids := List.mergeSort_perm ids _
  have hnd' : l.Nodup := hperm.nodup_iff.2 hnd
  have huniv : l.toFinset = univ := by
    ext e; simp [hperm.mem_iff, hall e]
  have hl : l.Pairwise fun a b => mstRank H K ids ω b < mstRank H K ids ω a :=
    (pairwise_idxOf l hnd').imp fun {a b} h => by
      unfold mstRank
      rw [← hldef]
      have : (l.idxOf a : ℝ) < l.idxOf b := by exact_mod_cast h
      linarith
  rw [← huniv] at hT
  rw [mstSel_eq_kruskal]
  exact kruskal_eq_maxST (G := H) hl hT

end

end ExactMinCut.KruskalTie

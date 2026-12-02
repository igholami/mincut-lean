import Mathlib
import ExactMinCut.Model.Programs.LinPM.HierMach
import ExactMinCut.Model.Programs.LinPM.Komlos
import ExactMinCut.Model.Programs.LinPM.KomlosBits

/-!
# Komlós's query sets on a numbered tree: the recursions the machine computes

Paper reference: §4 (linear-time tree path minima, [DRT1992, BuchsbaumEtAl2008]); Komlós's scheme
(`LinPM/Komlos.lean`) on a tree given by a parent array, numbered so that parents come first
(`IsTree n P0`: root `0`, `P0 x < x`), as `treeOf hT` (`LinPM/HierMach.lean`).

The queries are `q` pairs `(ql i, qa i)` with `qa i` an ancestor of `ql i` (leaf-to-ancestor
half-queries); `Qs` is their set and `Aq c` the set `A(c)` of `Komlos.lean` for the vertex `c`.

* **`A_rec`** (bottom-up recursion, what the mask pass computes): `A(y)` is the set of depths of
  the queries starting at `y`, together with `A(c) \ {depth y}` over the children `c > y` of `y`.
* `Aq_lt`, `Aq_root`, `Aq_sub`: the elements of `A(x)` are below `depth x`; `A(root) = ∅`;
  `A(x) ⊆ A(P0 x) ∪ {depth (P0 x)}`.
* `vm_top`, `vm_below`, `vm_query` (top-down recursion, what the answer pass computes):
  `vm x (depth (P0 x)) = w x`, `vm x d = w x ⊓ vm (P0 x) d` below, and for a query the vertical
  minimum `vm (ql i) (depth (qa i))` is the minimum on the tree path from `ql i` up to `qa i`.
* **`sum_Aq_le`**: `∑_x |A(x)| ≤ (D + 1)·q` when all depths are at most `D`.
-/

namespace ExactMinCut.Model.Programs.LinPM

open ExactMinCut.Graph Finset

noncomputable section

variable {n : ℕ} {P0 : ℕ → ℕ} (hT : IsTree n P0)

/-! ### The numbered tree -/

lemma dep_zero (P0 : ℕ → ℕ) (h0 : P0 0 = 0) : dep P0 0 = 0 := by
  rw [dep]; simp [h0]

include hT in
lemma dep_succ {x : ℕ} (hx : x < n) (h0 : 0 < x) : dep P0 x = dep P0 (P0 x) + 1 := by
  rw [dep]; simp [hT.lt x hx h0]

lemma treeOf_depth_root : (treeOf hT).depth (treeOf hT).root = 0 := dep_zero P0 hT.root

lemma treeOf_parent_val (x : Fin n) : (((treeOf hT).parent x : Fin n) : ℕ) = P0 x := rfl

lemma treeOf_depth (x : Fin n) : (treeOf hT).depth x = dep P0 x := rfl

lemma treeOf_ne_root {x : Fin n} : x ≠ (treeOf hT).root ↔ 0 < (x : ℕ) := by
  constructor
  · intro h; rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · exact absurd (Fin.ext h0) h
    · exact h0
  · intro h he; rw [he] at h; exact absurd h (lt_irrefl 0)

/-- The parent as a vertex of `Fin n`. -/
lemma treeOf_parent_eq {c y : Fin n} (h : P0 c = y) : (treeOf hT).parent c = y :=
  Fin.ext (by rw [treeOf_parent_val, h])

/-! ### Queries -/

variable {q : ℕ} (ql qa : Fin q → Fin n)

/-- The set of queries. -/
def Qs : Finset (Fin n × Fin n) := univ.image fun i => (ql i, qa i)

/-- The query endpoints as functions on `ℕ`. -/
def qlN (i : ℕ) : ℕ := if h : i < q then ql ⟨i, h⟩ else 0

/-- The upper query endpoints as functions on `ℕ`. -/
def qaN (i : ℕ) : ℕ := if h : i < q then qa ⟨i, h⟩ else 0

/-- `A(c)` for a vertex number `c` (empty if `c ≥ n`). -/
def Aq (c : ℕ) : Finset ℕ := if h : c < n then A (treeOf hT) (Qs ql qa) ⟨c, h⟩ else ∅

/-- The depths of the queries among the first `j` that start at `y` and are proper. -/
def own (j y : ℕ) : Finset ℕ :=
  ((range j).filter fun i => qlN ql i = y ∧ dep P0 (qaN qa i) < dep P0 y).image
    fun i => dep P0 (qaN qa i)

lemma mem_own {j y d : ℕ} : d ∈ own (P0 := P0) ql qa j y ↔
    ∃ i < j, qlN ql i = y ∧ dep P0 (qaN qa i) < dep P0 y ∧ dep P0 (qaN qa i) = d := by
  unfold own
  simp only [mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨hi, h1, h2⟩, rfl⟩; exact ⟨i, hi, h1, h2, rfl⟩
  · rintro ⟨i, hi, h1, h2, rfl⟩; exact ⟨i, ⟨hi, h1, h2⟩, rfl⟩

lemma own_succ (j y : ℕ) : own (P0 := P0) ql qa (j + 1) y =
    if qlN ql j = y ∧ dep P0 (qaN qa j) < dep P0 y then
      insert (dep P0 (qaN qa j)) (own (P0 := P0) ql qa j y)
    else own (P0 := P0) ql qa j y := by
  unfold own
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [image_insert]
  · rfl

lemma own_zero (y : ℕ) : own (P0 := P0) ql qa 0 y = ∅ := by simp [own]

lemma Aq_of_lt {c : ℕ} (h : c < n) : Aq hT ql qa c = A (treeOf hT) (Qs ql qa) ⟨c, h⟩ := by
  simp [Aq, h]

lemma qlN_of_lt {i : ℕ} (hi : i < q) : qlN ql i = ql ⟨i, hi⟩ := by simp [qlN, hi]

lemma qaN_of_lt {i : ℕ} (hi : i < q) : qaN qa i = qa ⟨i, hi⟩ := by simp [qaN, hi]

variable {ql qa}

/-- **Bottom-up recursion.** -/
theorem A_rec (hQ : ∀ i, (treeOf hT).Anc (ql i) (qa i)) {y : ℕ} (hy : y < n) :
    Aq hT ql qa y = own (P0 := P0) ql qa q y ∪
      ((Ico (y + 1) n).filter fun c => 0 < c ∧ P0 c = y).biUnion
        fun c => (Aq hT ql qa c).erase (dep P0 y) := by
  set T := treeOf hT
  have hr : T.depth T.root = 0 := treeOf_depth_root hT
  ext d
  rw [Aq_of_lt hT ql qa hy]
  simp only [mem_union, mem_biUnion, mem_filter, mem_Ico, mem_erase, mem_own]
  constructor
  · intro hd
    obtain ⟨qq, hq, rfl⟩ := mem_image.1 hd
    rw [mem_filter] at hq
    obtain ⟨hqQ, hq1, hq2, hq3⟩ := hq
    obtain ⟨i, -, rfl⟩ := mem_image.1 hqQ
    have hlt : T.depth (qa i) < T.depth ⟨y, hy⟩ := T.depth_lt_of_anc hq2 hq3
    have hai : qaN qa i = qa i := qaN_of_lt qa i.2
    by_cases hiy : ql i = ⟨y, hy⟩
    · left
      refine ⟨i, i.2, ?_, ?_, ?_⟩
      · rw [qlN_of_lt ql i.2, hiy]
      · rw [hai]; exact hlt
      · rw [hai]; rfl
    · right
      have hdl : T.depth ⟨y, hy⟩ < T.depth (ql i) := T.depth_lt_of_anc hq1 hiy
      set c := ancAt T (ql i) (T.depth ⟨y, hy⟩ + 1)
      have hcd : T.depth c = T.depth ⟨y, hy⟩ + 1 := depth_ancAt hr (by omega)
      have hcanc : T.Anc (ql i) c := ancAt_anc _ _
      have hcne : c ≠ T.root := by
        intro h; rw [h, hr] at hcd; omega
      have hpc : T.parent c = ⟨y, hy⟩ := by
        have h1 : T.Anc (ql i) (T.parent c) := T.anc_trans hcanc (T.anc_parent c)
        have h2 : T.depth (T.parent c) = T.depth ⟨y, hy⟩ := by
          have := T.depth_parent c hcne; omega
        exact anc_eq_of_depth h1 hq1 h2
      have hc0 : 0 < (c : ℕ) := (treeOf_ne_root hT).1 hcne
      have hPc : P0 c = y := by rw [← treeOf_parent_val hT c, hpc]
      have hyc : y < c := by have := hT.lt c c.2 hc0; omega
      refine ⟨c, ⟨⟨by omega, c.2⟩, hc0, hPc⟩, ?_, ?_⟩
      · exact Nat.ne_of_lt hlt
      · rw [Aq_of_lt hT ql qa c.2]
        refine mem_image.2 ⟨(ql i, qa i), mem_filter.2 ⟨hqQ, hcanc, ?_, ?_⟩, rfl⟩
        · exact T.anc_trans (by rw [← hpc]; exact T.anc_parent c) hq2
        · intro hc
          have h' : T.depth (⟨c, c.2⟩ : Fin n) = T.depth (qa i) := congrArg T.depth hc
          simp only [Fin.eta] at h'
          omega
  · rintro (⟨i, hi, h1, h2, rfl⟩ | ⟨c, ⟨⟨hc1, hc2⟩, hc0, hPc⟩, hne, hcd⟩)
    · have hli : ql ⟨i, hi⟩ = ⟨y, hy⟩ := Fin.ext (by rw [← qlN_of_lt ql hi]; exact h1)
      have hai : qaN qa i = qa ⟨i, hi⟩ := qaN_of_lt qa hi
      refine mem_image.2 ⟨(ql ⟨i, hi⟩, qa ⟨i, hi⟩), mem_filter.2 ⟨mem_image.2 ⟨⟨i, hi⟩,
        mem_univ _, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
      · rw [hli]; exact T.anc_refl _
      · rw [← hli]; exact hQ _
      · intro he
        have : ((qa ⟨i, hi⟩ : Fin n) : ℕ) = y := (congrArg Fin.val he).symm
        rw [hai, this] at h2
        exact lt_irrefl _ h2
      · rw [hai]; rfl
    · rw [Aq_of_lt hT ql qa hc2] at hcd
      obtain ⟨qq, hq, rfl⟩ := mem_image.1 hcd
      rw [mem_filter] at hq
      obtain ⟨hqQ, hq1, hq2, hq3⟩ := hq
      have hcne : (⟨c, hc2⟩ : Fin n) ≠ T.root := (treeOf_ne_root hT).2 hc0
      have hpc : T.parent ⟨c, hc2⟩ = ⟨y, hy⟩ := treeOf_parent_eq hT hPc
      refine mem_image.2 ⟨qq, mem_filter.2 ⟨hqQ, T.anc_trans hq1 (hpc ▸ T.anc_parent _), ?_, ?_⟩,
        rfl⟩
      · have := ((T.anc_iff_of_ne_root (x := ⟨c, hc2⟩) qq.2).1 hq2).resolve_left (Ne.symm hq3)
        rwa [hpc] at this
      · intro he; apply hne; rw [← he]; rfl

variable (ql qa)

/-- The elements of `A(x)` are depths of proper ancestors. -/
lemma Aq_lt {x d : ℕ} (hd : d ∈ Aq hT ql qa x) : x < n ∧ d < dep P0 x := by
  by_cases hx : x < n
  · rw [Aq_of_lt hT ql qa hx] at hd
    obtain ⟨qq, hq, rfl⟩ := mem_image.1 hd
    rw [mem_filter] at hq
    exact ⟨hx, (treeOf hT).depth_lt_of_anc hq.2.2.1 hq.2.2.2⟩
  · simp [Aq, hx] at hd

lemma Aq_root : Aq hT ql qa 0 = ∅ := by
  ext d; constructor
  · intro hd; have := (Aq_lt hT ql qa hd).2; rw [dep_zero P0 hT.root] at this; omega
  · simp

/-- **The parent's set suffices.** -/
lemma Aq_sub {x d : ℕ} (hx : x < n) (h0 : 0 < x) (hd : d ∈ Aq hT ql qa x) :
    d ≤ dep P0 (P0 x) ∧ (d ≠ dep P0 (P0 x) → d ∈ Aq hT ql qa (P0 x)) := by
  have hlt := (Aq_lt hT ql qa hd).2
  rw [dep_succ hT hx h0] at hlt
  refine ⟨by omega, fun hne => ?_⟩
  have hpx : P0 x < n := by have := hT.lt x hx h0; omega
  rw [Aq_of_lt hT ql qa hx] at hd
  rw [Aq_of_lt hT ql qa hpx]
  have := A_sub (T := treeOf hT) (Qs := Qs ql qa) ⟨x, hx⟩ hd
  rw [mem_insert] at this
  rcases this with h | h
  · exact absurd h hne
  · exact h

/-! ### The vertical minima -/

variable (W : ℕ → ℝ)

/-- The weights of the tree edges (edge `g` is `g — P0 g`), with `⊤` adjoined. -/
def wtW : (treeOf hT).TEdge → WithTop ℝ := fun g => ((W g : ℝ) : WithTop ℝ)

/-- **At the parent's depth** the vertical minimum is the weight of the edge above `x`. -/
lemma vm_top {x : ℕ} (hx : x < n) (h0 : 0 < x) :
    vm (treeOf hT) (wtW hT W) ⟨x, hx⟩ (dep P0 (P0 x)) = ((W x : ℝ) : WithTop ℝ) := by
  set T := treeOf hT
  have hr : T.depth T.root = 0 := treeOf_depth_root hT
  have hne : (⟨x, hx⟩ : Fin n) ≠ T.root := (treeOf_ne_root hT).2 h0
  have hpd : T.depth (T.parent ⟨x, hx⟩) = dep P0 (P0 x) := rfl
  rw [← hpd, vm_step (wtW hT W) hr hne le_rfl]
  have : vm T (wtW hT W) (T.parent ⟨x, hx⟩) (T.depth (T.parent ⟨x, hx⟩)) = ⊤ := by
    unfold vm ancAt
    rw [Nat.sub_self, Function.iterate_zero_apply, RootedTree.vertMin_self]
  rw [this, inf_top_eq]; rfl

/-- **Below the parent's depth** the vertical minimum recurses to the parent. -/
lemma vm_below {x : ℕ} (hx : x < n) (h0 : 0 < x) {d : ℕ} (hd : d ≤ dep P0 (P0 x)) :
    vm (treeOf hT) (wtW hT W) ⟨x, hx⟩ d = ((W x : ℝ) : WithTop ℝ) ⊓
      vm (treeOf hT) (wtW hT W) ⟨P0 x, by have := hT.lt x hx h0; omega⟩ d := by
  have hne : (⟨x, hx⟩ : Fin n) ≠ (treeOf hT).root := (treeOf_ne_root hT).2 h0
  rw [vm_step (wtW hT W) (treeOf_depth_root hT) hne hd]
  rfl

/-- **The answer of a query** is the minimum on the tree path from `ql i` up to `qa i`. -/
lemma vm_query (hQ : ∀ i, (treeOf hT).Anc (ql i) (qa i)) (i : Fin q) :
    vm (treeOf hT) (wtW hT W) (ql i) (dep P0 (qa i)) =
      ((treeOf hT).vert (ql i) (qa i)).inf (wtW hT W) := by
  have hr := treeOf_depth_root hT
  have hle : (treeOf hT).depth (qa i) ≤ (treeOf hT).depth (ql i) := by
    by_cases h : ql i = qa i
    · rw [h]
    · exact ((treeOf hT).depth_lt_of_anc (hQ i) h).le
  have : ancAt (treeOf hT) (ql i) ((treeOf hT).depth (qa i)) = qa i :=
    anc_eq_of_depth (ancAt_anc _ _) (hQ i) (depth_ancAt hr hle)
  unfold vm
  change ((treeOf hT).vert (ql i) (ancAt (treeOf hT) (ql i) ((treeOf hT).depth (qa i)))).inf _ = _
  rw [this]

/-! ### The total size of the query sets -/

/-- **`∑_x |A(x)| ≤ (D + 1)·q`.** -/
theorem sum_Aq_le {D : ℕ} (hD : ∀ x < n, dep P0 x ≤ D) :
    ∑ x ∈ range n, (Aq hT ql qa x).card ≤ (D + 1) * q := by
  set T := treeOf hT
  have e : ∑ x ∈ range n, (Aq hT ql qa x).card = ∑ x : Fin n, (A T (Qs ql qa) x).card := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => (Aq hT ql qa x).card)]
    refine sum_congr rfl fun x _ => ?_
    rw [Aq_of_lt hT ql qa x.2]
  rw [e]
  have hsplit : ∑ x : Fin n, (A T (Qs ql qa) x).card =
      ∑ k ∈ range (D + 1), ∑ x ∈ univ.filter (fun x : Fin n => T.depth x = k),
        (A T (Qs ql qa) x).card := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (D + 1)) (g := fun x => T.depth x)
      (fun x _ => by rw [mem_range]; have := hD x x.2; exact Nat.lt_succ_of_le this)]
  rw [hsplit]
  have hQc : (Qs ql qa).card ≤ q := by
    unfold Qs; exact card_image_le.trans (by simp)
  calc ∑ k ∈ range (D + 1), ∑ x ∈ univ.filter (fun x : Fin n => T.depth x = k),
        (A T (Qs ql qa) x).card ≤ ∑ _k ∈ range (D + 1), q :=
        sum_le_sum fun k _ => (level_budget (T := T) (Qs := Qs ql qa) k).trans hQc
    _ = (D + 1) * q := by simp

end

end ExactMinCut.Model.Programs.LinPM

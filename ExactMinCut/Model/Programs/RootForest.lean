import Mathlib
import ExactMinCut.Model.Programs.ComponentsLinear
import ExactMinCut.Model.Programs.Frames
import ExactMinCut.Model.Programs.LightFilter
import ExactMinCut.Section08.RunProgram
import ExactMinCut.Graph.MaxSpanningTree

/-!
# Rooting a forest on the machine (verified, linear time)

A forest `G` on `Fin n` with edges `Fin m` (the input edge list is the forest, `G.IsForest univ`)
is turned into the rooted representation used by `LCAProgram.lean` and `LightFilter.lean`: a parent
array, depths, a flag per vertex, and the id of each flagged vertex's parent edge. The trees of the
forest are hung under one common root (vertex `0`) through unflagged links.

**Program.** The linear-time depth-first search of `ComponentsLinear.lean` (`CCLin`), with a
*pre-pass* `preX` before every iteration of its loop body. The pre-pass re-reads the search state,
decides which branch the body is about to take, and writes the extra arrays (word memory, below the
search's work area `B`):
* `PAR = 2m`, `DEP = 2m + n`, `FLG = 2m + 2n`, `PE = 2m + 3n` (one cell per vertex);
* when the body will push a neighbour `u` of `v` through endpoint slot `k`:
  `PAR[u] := v`, `DEP[u] := DEP[v] + 1`, `FLG[u] := 1`, `PE[u] := k / 2` (the edge of the slot);
* when the body will open a new component at `s`: `PAR[s] := 0`, `DEP[s] := [c > 0]`,
  `FLG[s] := 0` (the first component is opened at `s = 0`, which becomes the root).

The search body itself is unchanged, so its verified branch triples are reused; a syntactic frame
(`RunProgram.above_frame`) shows that the body never writes below `B`.

**Mathematics.** A ghost extension `Ext` of the abstract search state and an invariant `XInv`:
every labelled vertex has a labelled parent; depths decrease by one towards the root `0`; flagged
vertices are non-root and their parent edge joins them to their parent; exactly `c` labelled
vertices are unflagged. At the end every vertex is labelled; the parent array with the depths is a
`RootedTree (Fin n)`; flagged parent edges are pairwise distinct (depth argument); since `G` is a
forest there are `n − c = m` flagged vertices (`c` is the number of components,
`Frames.compCount_eq_of_fibres`), so every edge is the parent edge of exactly one flagged vertex.

**Main result.** `rootForest_triple`: with `0 < n`, `G.IsForest univ`, `2m + 4n ≤ B` and
`B + 3n + 2m + 2 < 2^w`, from the input (registers `0 = n`, `1 = m`, `2 = B`, edge array at
`< 2m`) the program halts normally with the edge array unchanged and a rooted tree `T` (root `0`)
such that `PAR[v] = T.parent v`, `DEP[v] = T.depth v`, `FLG[v] ∈ {0, 1}`; every flagged `v` is
non-root with `PE[v] < m` an edge with ends `{v, T.parent v}`; and every edge `e` is `PE[v]` for
exactly one flagged `v`. Cost `≤ 600 n + 640 m + 60` (linear).

`forestOf_univ`: for `0 < m`, this gives `pe : Fin n → Fin m` with `Light.ParentEdges` and
`Light.forestOf T pe (flagged) = univ`, the representation `LightFilter.lean` consumes. (Its
absolute layout puts the parent array at `n + v`; here the arrays sit at `2m + …`, and moving them
is not done.)
-/

namespace ExactMinCut.Model.Programs.RootF

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs ExactMinCut.Model.Programs.CCLin
  Finset

/-! ### The ghost extension and its invariant -/

/-- Parent, depth, flag and parent-edge arrays. -/
structure Ext where
  par : ℕ → ℕ
  dep : ℕ → ℕ
  flg : ℕ → ℕ
  pe : ℕ → ℕ

/-- Push `u` from `v` through slot `k`. -/
def pushExt (e : Ext) (v u k : ℕ) : Ext :=
  { par := Function.update e.par u v, dep := Function.update e.dep u (e.dep v + 1),
    flg := Function.update e.flg u 1, pe := Function.update e.pe u (k / 2) }

/-- Open a component at `s` (with `c` components so far). -/
def openExt (e : Ext) (s c : ℕ) : Ext :=
  { par := Function.update e.par s 0, dep := Function.update e.dep s (if 0 < c then 1 else 0),
    flg := Function.update e.flg s 0, pe := e.pe }

section Abstract

variable (n m : ℕ) (EP : ℕ → ℕ)

/-- The labelled vertices. -/
def labd (σ : AS) : Finset ℕ := (range n).filter fun x => σ.lab x ≠ n

/-- The invariant of the extension. -/
structure XInv (σ : AS) (e : Ext) : Prop where
  cs : σ.c ≤ σ.s
  par : ∀ x < n, σ.lab x ≠ n → e.par x < n ∧ σ.lab (e.par x) ≠ n
  root : 0 < n → σ.lab 0 ≠ n → e.par 0 = 0 ∧ e.dep 0 = 0
  dep : ∀ x < n, σ.lab x ≠ n → x ≠ 0 → e.dep (e.par x) + 1 = e.dep x
  dep_le : ∀ x < n, σ.lab x ≠ n → e.dep x + 1 ≤ (labd n σ).card
  flg : ∀ x < n, σ.lab x ≠ n → e.flg x = 0 ∨ e.flg x = 1
  edge : ∀ x < n, σ.lab x ≠ n → e.flg x = 1 → x ≠ 0 ∧ e.pe x < m ∧
    ((EP (2 * e.pe x) = x ∧ EP (2 * e.pe x + 1) = e.par x) ∨
      (EP (2 * e.pe x) = e.par x ∧ EP (2 * e.pe x + 1) = x))
  cnt : ((range n).filter fun x => σ.lab x ≠ n ∧ e.flg x = 0).card = σ.c

end Abstract

/-- Counting after a pointwise change of a predicate at a fresh point. -/
lemma card_filter_upd {n a : ℕ} {P P' : ℕ → Prop} [DecidablePred P] [DecidablePred P']
    (ha : a < n) (hPa : ¬ P a) (hx : ∀ x, x ≠ a → (P' x ↔ P x)) :
    ((range n).filter P').card = ((range n).filter P).card + if P' a then 1 else 0 := by
  by_cases h : P' a
  · have e : (range n).filter P' = insert a ((range n).filter P) := by
      ext x
      simp only [mem_filter, mem_range, mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [ha, h]
      · rw [hx x hxa]; simp [hxa]
    rw [e, card_insert_of_notMem (by simp [hPa]), ite_eq_left h]
  · have e : (range n).filter P' = (range n).filter P := by
      ext x
      simp only [mem_filter, mem_range]
      by_cases hxa : x = a
      · subst hxa; simp [h, hPa]
      · rw [hx x hxa]
    rw [e, ite_eq_right h]; rfl

/-- The edge of a slot: its two endpoint slots are `k` and `oth k`. -/
lemma slot_pair (k : ℕ) :
    (2 * (k / 2) = k ∧ 2 * (k / 2) + 1 = oth k) ∨ (2 * (k / 2) = oth k ∧ 2 * (k / 2) + 1 = k) := by
  unfold oth
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · left; rw [h]; omega
  · right; rw [h]; omega

section Steps

variable {n m : ℕ} {EP NX : ℕ → ℕ} {J : ℕ → ℕ → Prop}

lemma labd_mono_push {σ : AS} {u v nk : ℕ} (hc : σ.c - 1 ≠ n) (y : ℕ) (hy : σ.lab y ≠ n) :
    (pushSt σ v u nk).lab y ≠ n := by
  simp only [pushSt, Function.update_apply]; split_ifs <;> assumption

/-- **The extension under a push.** -/
theorem xinv_push {σ : AS} {R : ℕ → List ℕ} {e : Ext} (hH : Hyp n (2 * m) EP J)
    (h : AInv n (2 * m) EP NX J σ R) (hx : XInv n m EP σ e) (ht : σ.t ≠ 0) {k : ℕ}
    (hk : σ.hd (σ.stk (σ.t - 1)) = k + 1) (hu : σ.lab (EP (oth k)) = n) (nk : ℕ) :
    XInv n m EP (pushSt σ (σ.stk (σ.t - 1)) (EP (oth k)) nk)
      (pushExt e (σ.stk (σ.t - 1)) (EP (oth k)) k) := by
  classical
  obtain ⟨hvn, hkM, hkv, hun, hvlab, -⟩ := scan_facts hH h ht hk
  set v := σ.stk (σ.t - 1) with hv
  set u := EP (oth k) with hu_def
  have hcn := h.c_le
  have hc1 : 1 ≤ σ.c := by omega
  have hcn' : σ.c - 1 ≠ n := by omega
  have hvl : σ.lab v ≠ n := by omega
  have huv : u ≠ v := by intro e'; rw [e'] at hu; exact hvl hu
  have h0 : σ.lab 0 ≠ n := h.below 0 (by have := hx.cs; omega)
  have hu0 : u ≠ 0 := by intro e'; rw [e'] at hu; exact h0 hu
  have hlab' : ∀ y, (pushSt σ v u nk).lab y = if y = u then σ.c - 1 else σ.lab y := by
    intro y; simp only [pushSt, Function.update_apply]
  have hlabd' : ∀ y, (pushSt σ v u nk).lab y ≠ n ↔ y = u ∨ σ.lab y ≠ n := by
    intro y; rw [hlab' y]; by_cases hy : y = u
    · simp [hy, hcn']
    · simp [hy]
  have hcard : (labd n (pushSt σ v u nk)).card = (labd n σ).card + 1 := by
    have := card_filter_upd (P := fun x => σ.lab x ≠ n)
      (P' := fun x => (pushSt σ v u nk).lab x ≠ n) hun (by simp [hu])
      (fun x hxa => by rw [hlabd' x]; simp [hxa])
    rw [ite_eq_left ((hlabd' u).2 (Or.inl rfl))] at this
    exact this
  have hpar_ne : ∀ y, σ.lab y ≠ n → y ≠ u := fun y hy e' => hy (e' ▸ hu)
  refine ⟨hx.cs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxn hxl
    rcases (hlabd' x).1 hxl with rfl | hxl'
    · simp only [pushExt, Function.update_self]
      exact ⟨hvn, (hlabd' v).2 (Or.inr hvl)⟩
    · have hxu : x ≠ u := hpar_ne x hxl'
      simp only [pushExt, Function.update_of_ne hxu]
      obtain ⟨h1, h2⟩ := hx.par x hxn hxl'
      exact ⟨h1, (hlabd' _).2 (Or.inr h2)⟩
  · intro hn hl0
    have h0' : σ.lab 0 ≠ n := h0
    simp only [pushExt, Function.update_of_ne (Ne.symm hu0)]
    exact hx.root hn h0'
  · intro x hxn hxl hx0
    rcases (hlabd' x).1 hxl with rfl | hxl'
    · simp only [pushExt, Function.update_self, Function.update_of_ne (Ne.symm huv)]
    · have hxu : x ≠ u := hpar_ne x hxl'
      have hpu : e.par x ≠ u := hpar_ne _ (hx.par x hxn hxl').2
      simp only [pushExt, Function.update_of_ne hxu, Function.update_of_ne hpu]
      exact hx.dep x hxn hxl' hx0
  · intro x hxn hxl
    rw [hcard]
    rcases (hlabd' x).1 hxl with rfl | hxl'
    · simp only [pushExt, Function.update_self]
      have := hx.dep_le v hvn hvl; omega
    · have hxu : x ≠ u := hpar_ne x hxl'
      simp only [pushExt, Function.update_of_ne hxu]
      have := hx.dep_le x hxn hxl'; omega
  · intro x hxn hxl
    rcases (hlabd' x).1 hxl with rfl | hxl'
    · simp [pushExt]
    · have hxu : x ≠ u := hpar_ne x hxl'
      simp only [pushExt, Function.update_of_ne hxu]
      exact hx.flg x hxn hxl'
  · intro x hxn hxl hf
    rcases (hlabd' x).1 hxl with rfl | hxl'
    · simp only [pushExt, Function.update_self]
      refine ⟨hu0, by omega, ?_⟩
      rcases slot_pair k with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · right; rw [e2, e1, hkv]; exact ⟨rfl, rfl⟩
      · left; rw [e2, e1, hkv]; exact ⟨rfl, rfl⟩
    · have hxu : x ≠ u := hpar_ne x hxl'
      simp only [pushExt, Function.update_of_ne hxu] at hf ⊢
      exact hx.edge x hxn hxl' hf
  · show _ = σ.c
    rw [← hx.cnt]
    have := card_filter_upd (P := fun x => σ.lab x ≠ n ∧ e.flg x = 0)
      (P' := fun x => (pushSt σ v u nk).lab x ≠ n ∧ (pushExt e v u k).flg x = 0) hun
      (by simp [hu])
      (fun x hxa => by
        simp only [pushExt, Function.update_of_ne hxa]
        rw [hlabd' x]; simp [hxa])
    rw [this, ite_eq_right (by simp [pushExt])]; rfl

/-- **The extension when a component is opened.** -/
theorem xinv_open {σ : AS} {R : ℕ → List ℕ} {e : Ext} (h : AInv n (2 * m) EP NX J σ R)
    (hx : XInv n m EP σ e) (hs : σ.s < n) (hlab : σ.lab σ.s = n) :
    XInv n m EP (openSt σ) (openExt e σ.s σ.c) := by
  classical
  have hcn : σ.c < n := open_room h hs hlab
  set s := σ.s with hs_def
  have hlab' : ∀ y, (openSt σ).lab y = if y = s then σ.c else σ.lab y := by
    intro y; simp only [openSt, Function.update_apply]; rfl
  have hlabd' : ∀ y, (openSt σ).lab y ≠ n ↔ y = s ∨ σ.lab y ≠ n := by
    intro y; rw [hlab' y]; by_cases hy : y = s
    · simp [hy]; omega
    · simp [hy]
  have hpar_ne : ∀ y, σ.lab y ≠ n → y ≠ s := fun y hy e' => hy (e' ▸ hlab)
  have hcs : σ.c = 0 ↔ s = 0 := by
    constructor
    · intro hc0; by_contra hs0
      have h0 := h.below 0 (by omega)
      rcases h.lab_lt 0 (by omega) with h1 | h1
      · exact h0 h1
      · omega
    · intro hs0; have := hx.cs; omega
  have hcard : (labd n (openSt σ)).card = (labd n σ).card + 1 := by
    have := card_filter_upd (P := fun x => σ.lab x ≠ n)
      (P' := fun x => (openSt σ).lab x ≠ n) hs (by simp [hlab])
      (fun x hxa => by rw [hlabd' x]; simp [hxa])
    rw [ite_eq_left ((hlabd' s).2 (Or.inl rfl))] at this
    exact this
  refine ⟨by show σ.c + 1 ≤ σ.s + 1; have := hx.cs; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxn hxl
    rcases (hlabd' x).1 hxl with rfl | hxl'
    · simp only [openExt, Function.update_self]
      refine ⟨by omega, (hlabd' 0).2 ?_⟩
      by_cases hs0 : s = 0
      · exact Or.inl hs0.symm
      · exact Or.inr (h.below 0 (by omega))
    · have hxs : x ≠ s := hpar_ne x hxl'
      simp only [openExt, Function.update_of_ne hxs]
      obtain ⟨h1, h2⟩ := hx.par x hxn hxl'
      exact ⟨h1, (hlabd' _).2 (Or.inr h2)⟩
  · intro hn hl0
    by_cases hs0 : s = 0
    · have hc0 : σ.c = 0 := hcs.2 hs0
      simp [openExt, hs0, hc0]
    · have h0 : σ.lab 0 ≠ n := h.below 0 (by omega)
      simp only [openExt, Function.update_of_ne (Ne.symm hs0)]
      exact hx.root hn h0
  · intro x hxn hxl hx0
    rcases (hlabd' x).1 hxl with rfl | hxl'
    · have hc0 : 0 < σ.c := by
        rcases Nat.eq_zero_or_pos σ.c with h0 | h0
        · exact absurd (hcs.1 h0) hx0
        · exact h0
      have h0 : σ.lab 0 ≠ n := h.below 0 (by omega)
      have hr := hx.root (by omega) h0
      simp only [openExt, Function.update_self, Function.update_of_ne (Ne.symm hx0), hr.2,
        ite_eq_left hc0]
    · have hxs : x ≠ s := hpar_ne x hxl'
      have hps : e.par x ≠ s := hpar_ne _ (hx.par x hxn hxl').2
      simp only [openExt, Function.update_of_ne hxs, Function.update_of_ne hps]
      exact hx.dep x hxn hxl' hx0
  · intro x hxn hxl
    rw [hcard]
    rcases (hlabd' x).1 hxl with rfl | hxl'
    · simp only [openExt, Function.update_self]
      by_cases hc0 : 0 < σ.c
      · rw [ite_eq_left hc0]
        have hs0 : s ≠ 0 := fun h' => by have := hcs.2 h'; omega
        have h0 : σ.lab 0 ≠ n := h.below 0 (by omega)
        have : 0 < (labd n σ).card :=
          card_pos.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), h0⟩⟩
        omega
      · rw [ite_eq_right hc0]; omega
    · have hxs : x ≠ s := hpar_ne x hxl'
      simp only [openExt, Function.update_of_ne hxs]
      have := hx.dep_le x hxn hxl'; omega
  · intro x hxn hxl
    rcases (hlabd' x).1 hxl with rfl | hxl'
    · simp [openExt]
    · have hxs : x ≠ s := hpar_ne x hxl'
      simp only [openExt, Function.update_of_ne hxs]
      exact hx.flg x hxn hxl'
  · intro x hxn hxl hf
    rcases (hlabd' x).1 hxl with rfl | hxl'
    · simp [openExt] at hf
    · have hxs : x ≠ s := hpar_ne x hxl'
      simp only [openExt, Function.update_of_ne hxs] at hf ⊢
      exact hx.edge x hxn hxl' hf
  · show _ = σ.c + 1
    have := card_filter_upd (P := fun x => σ.lab x ≠ n ∧ e.flg x = 0)
      (P' := fun x => (openSt σ).lab x ≠ n ∧ (openExt e s σ.c).flg x = 0) hs
      (by simp [hlab])
      (fun x hxa => by
        simp only [openExt, Function.update_of_ne hxa]
        rw [hlabd' x]; simp [hxa])
    rw [this, ite_eq_left ⟨(hlabd' s).2 (Or.inl rfl), by simp [openExt]⟩, hx.cnt]

theorem xinv_skip {σ : AS} {e : Ext} (hx : XInv n m EP σ e) (v nk : ℕ) :
    XInv n m EP (skipSt σ v nk) e :=
  ⟨hx.cs, hx.par, hx.root, hx.dep, hx.dep_le, hx.flg, hx.edge, hx.cnt⟩

theorem xinv_pop {σ : AS} {e : Ext} (hx : XInv n m EP σ e) : XInv n m EP (popSt σ) e :=
  ⟨hx.cs, hx.par, hx.root, hx.dep, hx.dep_le, hx.flg, hx.edge, hx.cnt⟩

theorem xinv_next {σ : AS} {e : Ext} (hx : XInv n m EP σ e) : XInv n m EP (nextSt σ) e :=
  ⟨by show σ.c ≤ σ.s + 1; have := hx.cs; omega, hx.par, hx.root, hx.dep, hx.dep_le, hx.flg,
    hx.edge, hx.cnt⟩

/-- At the start nothing is labelled. -/
theorem xinv_init {σ : AS} {e : Ext} (hc : σ.c = 0) (hs : σ.s = 0)
    (hlab : ∀ x < n, σ.lab x = n) : XInv n m EP σ e := by
  refine ⟨by omega, fun x hx hl => absurd (hlab x hx) hl, fun hn hl => absurd (hlab 0 hn) hl,
    fun x hx hl => absurd (hlab x hx) hl, fun x hx hl => absurd (hlab x hx) hl,
    fun x hx hl => absurd (hlab x hx) hl, fun x hx hl => absurd (hlab x hx) hl, ?_⟩
  rw [hc, card_eq_zero, filter_eq_empty_iff]
  intro x hx ⟨hl, _⟩; exact hl (hlab x (mem_range.1 hx))

end Steps

/-! ### The final state -/

section Final

variable {n m : ℕ} {EP : ℕ → ℕ}

/-- **The parent array is a rooted tree** once every vertex is labelled. -/
def finalTree {σ : AS} {e : Ext} (hn : 0 < n) (hx : XInv n m EP σ e)
    (hall : ∀ x < n, σ.lab x ≠ n) : RootedTree (Fin n) where
  root := ⟨0, hn⟩
  parent v := ⟨e.par v, (hx.par v v.2 (hall v v.2)).1⟩
  depth v := e.dep v
  parent_root := Fin.ext (hx.root hn (hall 0 hn)).1
  depth_parent v hv := hx.dep v v.2 (hall v v.2) (fun h => hv (Fin.ext h))

/-- Flagged parent edges are pairwise distinct. -/
theorem pe_inj {σ : AS} {e : Ext} (hx : XInv n m EP σ e) (hall : ∀ x < n, σ.lab x ≠ n)
    {x y : ℕ} (hxn : x < n) (hyn : y < n) (hfx : e.flg x = 1) (hfy : e.flg y = 1)
    (hp : e.pe x = e.pe y) : x = y := by
  obtain ⟨hx0, -, hex⟩ := hx.edge x hxn (hall x hxn) hfx
  obtain ⟨hy0, -, hey⟩ := hx.edge y hyn (hall y hyn) hfy
  have dx := hx.dep x hxn (hall x hxn) hx0
  have dy := hx.dep y hyn (hall y hyn) hy0
  rw [hp] at hex
  rcases hex with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hey with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rw [a1] at b1; exact b1
  · rw [a1] at b1; rw [a2] at b2
    rw [b2] at dx; rw [← b1] at dy; omega
  · rw [a1] at b1; rw [a2] at b2
    rw [b1] at dx; rw [← b2] at dy; omega
  · rw [a2] at b2; exact b2

/-- **Every edge is the parent edge of exactly one flagged vertex**, when there are `n − m`
components (`G` a forest). -/
theorem pe_surj {σ : AS} {e : Ext} (hx : XInv n m EP σ e) (hall : ∀ x < n, σ.lab x ≠ n)
    (hcm : σ.c + m = n) {j : ℕ} (hj : j < m) : ∃ x < n, e.flg x = 1 ∧ e.pe x = j := by
  classical
  set A := (range n).filter fun x => e.flg x = 1 with hA
  have hU : ((range n).filter fun x => ¬ e.flg x = 1) =
      (range n).filter fun x => σ.lab x ≠ n ∧ e.flg x = 0 := by
    ext x
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hxn, hf⟩
      exact ⟨hxn, hall x hxn, (hx.flg x hxn (hall x hxn)).resolve_right hf⟩
    · rintro ⟨hxn, -, hf⟩; exact ⟨hxn, by omega⟩
  have hsplit := card_filter_add_card_filter_not (s := range n) (p := fun x => e.flg x = 1)
  rw [hU, hx.cnt, card_range] at hsplit
  have hAc : A.card = m := by rw [hA]; omega
  have hsub : A.image e.pe ⊆ range m := by
    intro y hy
    obtain ⟨x, hxA, rfl⟩ := mem_image.1 hy
    obtain ⟨hxn, hfx⟩ := mem_filter.1 hxA
    exact mem_range.2 (hx.edge x (mem_range.1 hxn) (hall x (mem_range.1 hxn)) hfx).2.1
  have hcard : (A.image e.pe).card = m := by
    rw [card_image_of_injOn, hAc]
    intro x hxA y hyA hxy
    obtain ⟨hxn, hfx⟩ := mem_filter.1 (mem_coe.1 hxA)
    obtain ⟨hyn, hfy⟩ := mem_filter.1 (mem_coe.1 hyA)
    exact pe_inj hx hall (mem_range.1 hxn) (mem_range.1 hyn) hfx hfy hxy
  have heq : A.image e.pe = range m :=
    eq_of_subset_of_card_le hsub (by rw [hcard, card_range])
  have hjm : j ∈ A.image e.pe := heq ▸ mem_range.2 hj
  obtain ⟨x, hxA, hxj⟩ := mem_image.1 hjm
  obtain ⟨hxn, hfx⟩ := mem_filter.1 hxA
  exact ⟨x, mem_range.1 hxn, hfx, hxj⟩

end Final

/-! ### The pre-pass -/

/-- Write the extension for a push: `PAR[u] := v`, `DEP[u] := DEP[v] + 1`, `FLG[u] := 1`,
`PE[u] := k / 2` (`v` in `r14`, `k` in `r16`, `u` in `r17`; `PAR = r10 = 2m`, `n = r0`). -/
def pushX : Stmt :=
  .seq (.store (.bin .add (.reg 10) (.reg 17)) (.reg 14))
    (.seq (.store (.bin .add (.bin .add (.reg 10) (.reg 0)) (.reg 17))
        (.bin .add (.load (.bin .add (.bin .add (.reg 10) (.reg 0)) (.reg 14))) (.const 1)))
      (.seq (.store (.bin .add (.bin .add (.bin .add (.reg 10) (.reg 0)) (.reg 0)) (.reg 17))
          (.const 1))
        (.store (.bin .add (.bin .add (.bin .add (.bin .add (.reg 10) (.reg 0)) (.reg 0)) (.reg 0))
          (.reg 17)) (.bin .div (.reg 16) (.const 2)))))

/-- Slot `k = p − 1`, other end `u`; if `u` is unlabelled, write the push extension. -/
def scanX : Stmt :=
  .seq (.assign 16 (.bin .sub (.reg 15) (.const 1)))
    (.seq (.assign 17 (.load (.bin .sub (.bin .add (.reg 16) (.const 1))
        (.bin .mul (.const 2) (.bin .mod (.reg 16) (.const 2))))))
      (.cond (.bin .eq (.load (.bin .add (.reg 2) (.reg 17))) (.reg 0)) pushX .nop))

/-- Stack non-empty: top `v`, list pointer `p`. -/
def busyX : Stmt :=
  .seq (.assign 14 (.load (.bin .add (.reg 9) (.bin .sub (.reg 4) (.const 1)))))
    (.seq (.assign 15 (.load (.bin .add (.reg 7) (.reg 14))))
      (.cond (.reg 15) scanX .nop))

/-- Write the extension for opening at `s` (`r3`): `PAR[s] := 0`, `DEP[s] := [c > 0]`,
`FLG[s] := 0`. -/
def openX : Stmt :=
  .seq (.store (.bin .add (.reg 10) (.reg 3)) (.const 0))
    (.seq (.store (.bin .add (.bin .add (.reg 10) (.reg 0)) (.reg 3)) (.bin .lt (.const 0) (.reg 5)))
      (.store (.bin .add (.bin .add (.bin .add (.reg 10) (.reg 0)) (.reg 0)) (.reg 3)) (.const 0)))

/-- Stack empty: if `s` is unlabelled, write the opening extension. -/
def idleX : Stmt :=
  .cond (.bin .eq (.load (.bin .add (.reg 2) (.reg 3))) (.reg 0)) openX .nop

/-- The pre-pass. -/
def preX : Stmt := .cond (.reg 4) busyX idleX

/-- One iteration: the pre-pass, then the unchanged search body. -/
def bodyR : Stmt := .seq preX dfsBody

/-- The search loop with the pre-pass. -/
def dfsLoopR : Stmt := .loop (.bin .add (.reg 4) (.bin .lt (.reg 3) (.reg 0))) bodyR

/-- The whole program. -/
def rootForest : Stmt :=
  .seq setup
    (.seq (.assign 3 (.const 0))
      (.seq initLoopL
        (.seq (.assign 3 (.const 0))
          (.seq buildLoop
            (.seq (.seq (.assign 3 (.const 0)) (.seq (.assign 4 (.const 0)) (.assign 5 (.const 0))))
              dfsLoopR)))))

/-- The extension arrays in memory. -/
def XRep (n m : ℕ) (e : Ext) (st : State) : Prop :=
  ∀ x < n, st.mem (2 * m + x) = e.par x ∧ st.mem (2 * m + n + x) = e.dep x ∧
    st.mem (2 * m + n + n + x) = e.flg x ∧ st.mem (2 * m + n + n + n + x) = e.pe x

/-- The pre-pass keeps registers `< 14` and memory outside `[2m, B)`. -/
def Frm (m B : ℕ) (st st' : State) : Prop :=
  (∀ r < 14, st'.regs r = st.regs r) ∧ ∀ x, (x < 2 * m ∨ B ≤ x) → st'.mem x = st.mem x

section Machine

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m B : ℕ} {EPf NXf : ℕ → ℕ}

lemma rep_frm {σ : AS} {st st' : State} (hR : Rep n m B EPf NXf σ st) (hF : Frm m B st st') :
    Rep n m B EPf NXf σ st' := by
  obtain ⟨hr, hm⟩ := hF
  exact ⟨by rw [hr 0 (by omega), hR.r0], by rw [hr 1 (by omega), hR.r1],
    by rw [hr 2 (by omega), hR.r2], by rw [hr 7 (by omega), hR.r7], by rw [hr 8 (by omega), hR.r8],
    by rw [hr 9 (by omega), hR.r9], by rw [hr 10 (by omega), hR.r10],
    by rw [hr 3 (by omega), hR.r3], by rw [hr 4 (by omega), hR.r4], by rw [hr 5 (by omega), hR.r5],
    fun k hk => by rw [hm k (Or.inl hk), hR.ed k hk],
    fun k hk => by rw [hm _ (Or.inr (by omega)), hR.nx k hk],
    fun x hx => by rw [hm _ (Or.inr (by omega)), hR.lab x hx],
    fun x hx => by rw [hm _ (Or.inr (by omega)), hR.hd x hx],
    fun i hi => by rw [hm _ (Or.inr (by omega)), hR.stk i hi]⟩

lemma xrep_frame {e : Ext} {st st' : State} (hX : XRep n m e st) (hBm : 2 * m + 4 * n ≤ B)
    (hmem : ∀ x, x < B → st'.mem x = st.mem x) : XRep n m e st' := by
  intro x hx
  rw [hmem _ (by omega), hmem _ (by omega), hmem _ (by omega), hmem _ (by omega)]
  exact hX x hx

/-- **Pre-pass, push branch.** -/
theorem prePush_triple {σ : AS} {st : State} {e : Ext} (hR : Rep n m B EPf NXf σ st)
    (hX : XRep n m e st) (hBm : 2 * m + 4 * n ≤ B) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w)
    (ht : σ.t ≠ 0) (htn : σ.t ≤ n)
    {v k u : ℕ} (hv : σ.stk (σ.t - 1) = v) (hvn : v < n) (hk : σ.hd v = k + 1) (hkm : k < 2 * m)
    (hu : EPf (oth k) = u) (hun : u < n) (hlab : σ.lab u = n) (hdv : e.dep v + 1 ≤ n) :
    Triple w p ω (· = st) preX
      (fun o st' => o = .normal ∧ Frm m B st st' ∧ XRep n m (pushExt e v u k) st') 120 := by
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hothm : oth k < 2 * m := oth_lt hkm
  have hmo : st.mem (k + 1 - 2 * (k % 2)) = u := by rw [← hu]; exact hR.ed _ hothm
  have hdep := (hX v hvn).2.1
  refine triple_cost_mono (T_condT (v := σ.t) (by simp [Expr.eval, hR.r4]) ht
    (T_seq (T_assign (v := v) ?_) (T_seq (T_assign (v := k + 1) ?_)
      (T_condT ?_ (Nat.succ_ne_zero k)
        (T_seq (T_assign (v := k) ?_)
          (T_seq (T_assign (v := u) ?_)
            (T_condT (v := 1) ?_ one_ne_zero
              (T_seq (T_store (x := 2 * m + u) (v := v) ?_ ?_)
                (T_seq (T_store (x := 2 * m + n + u) (v := e.dep v + 1) ?_ ?_)
                  (T_seq (T_store (x := 2 * m + n + n + u) (v := 1) ?_ ?_)
                    (T_fin (T_store (x := 2 * m + n + n + n + u) (v := k / 2) ?_ ?_) ?_))))))))))) ?_
  · have h2 : σ.t - 1 < 2 ^ w := by omega
    have h3 : B + n + n + 2 * m + (σ.t - 1) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r9, hR.r4, h1, h2, h3, hR.stk _ (show σ.t - 1 < n by omega), hv]
  · have h3 : B + n + v < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r7, h3, hR.hd _ hvn, hk]
  · simp [Expr.eval]
  · have h3 : k < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h1, h3]
  · have h3 : k + 1 < 2 ^ w := by omega
    have h4 : k + 1 - 2 * (k % 2) < 2 ^ w := by omega
    have h5 : 2 * (k % 2) < 2 ^ w := by omega
    have h6 : k % 2 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h1, h2, h3, h4, h5, h6, hmo]
  · have h3 : B + u < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r2, hR.r0, h3, hR.lab _ hun, hlab, h1]
  · have h3 : 2 * m + u < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r10, h3]
  · simp [Expr.eval]
  · have h3 : 2 * m + n < 2 ^ w := by omega
    have h4 : 2 * m + n + u < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r10, hR.r0, h3, h4]
  · have h3 : 2 * m + n < 2 ^ w := by omega
    have h4 : 2 * m + n + v < 2 ^ w := by omega
    have h5 : e.dep v + 1 < 2 ^ w := by omega
    have hne : 2 * m + n + v ≠ 2 * m + u := by omega
    simp [Expr.eval, BinOp.eval, hR.r10, hR.r0, h1, h3, h4, h5, hne, hdep]
  · have h3 : 2 * m + n < 2 ^ w := by omega
    have h4 : 2 * m + n + n < 2 ^ w := by omega
    have h5 : 2 * m + n + n + u < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r10, hR.r0, h3, h4, h5]
  · simp [Expr.eval, h1]
  · have h3 : 2 * m + n < 2 ^ w := by omega
    have h4 : 2 * m + n + n < 2 ^ w := by omega
    have h5 : 2 * m + n + n + n < 2 ^ w := by omega
    have h6 : 2 * m + n + n + n + u < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r10, hR.r0, h3, h4, h5, h6]
  · have h3 : k / 2 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h2, h3]
  · refine ⟨rfl, ⟨fun r hr => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
    · simp only [Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    · simp only [Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    · simp only [Function.update_apply, pushExt]
      obtain ⟨a1, a2, a3, a4⟩ := hX x hx
      by_cases hxu : x = u
      · subst hxu
        refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right hxu, a1]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right hxu, a2]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right hxu, a3]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right hxu, a4]
  · simp [Expr.size]

/-- **Pre-pass, skip branch** (neighbour already labelled): nothing is written. -/
theorem preSkip_triple {σ : AS} {st : State} {e : Ext} (hR : Rep n m B EPf NXf σ st)
    (hX : XRep n m e st) (hBm : 2 * m + 4 * n ≤ B) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w)
    (ht : σ.t ≠ 0) (htn : σ.t ≤ n)
    {v k u : ℕ} (hv : σ.stk (σ.t - 1) = v) (hvn : v < n) (hk : σ.hd v = k + 1) (hkm : k < 2 * m)
    (hu : EPf (oth k) = u) (hun : u < n) (hlab : σ.lab u ≠ n) :
    Triple w p ω (· = st) preX
      (fun o st' => o = .normal ∧ Frm m B st st' ∧ XRep n m e st') 120 := by
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hothm : oth k < 2 * m := oth_lt hkm
  have hmo : st.mem (k + 1 - 2 * (k % 2)) = u := by rw [← hu]; exact hR.ed _ hothm
  refine triple_cost_mono (T_condT (v := σ.t) (by simp [Expr.eval, hR.r4]) ht
    (T_seq (T_assign (v := v) ?_) (T_seq (T_assign (v := k + 1) ?_)
      (T_condT ?_ (Nat.succ_ne_zero k)
        (T_seq (T_assign (v := k) ?_)
          (T_seq (T_assign (v := u) ?_)
            (T_condF ?_ (T_fin T_nop ?_)))))))) ?_
  · have h2 : σ.t - 1 < 2 ^ w := by omega
    have h3 : B + n + n + 2 * m + (σ.t - 1) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r9, hR.r4, h1, h2, h3, hR.stk _ (show σ.t - 1 < n by omega), hv]
  · have h3 : B + n + v < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r7, h3, hR.hd _ hvn, hk]
  · simp [Expr.eval]
  · have h3 : k < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h1, h3]
  · have h3 : k + 1 < 2 ^ w := by omega
    have h4 : k + 1 - 2 * (k % 2) < 2 ^ w := by omega
    have h5 : 2 * (k % 2) < 2 ^ w := by omega
    have h6 : k % 2 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h1, h2, h3, h4, h5, h6, hmo]
  · have h3 : B + u < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r2, hR.r0, h3, hR.lab _ hun, hlab]
  · refine ⟨rfl, ⟨fun r hr => ?_, fun x _ => rfl⟩, hX⟩
    simp only [Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · simp [Expr.size]

/-- **Pre-pass, pop branch** (list exhausted): nothing is written. -/
theorem prePop_triple {σ : AS} {st : State} {e : Ext} (hR : Rep n m B EPf NXf σ st)
    (hX : XRep n m e st) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (ht : σ.t ≠ 0) (htn : σ.t ≤ n)
    (hvn : σ.stk (σ.t - 1) < n) (hk : σ.hd (σ.stk (σ.t - 1)) = 0) :
    Triple w p ω (· = st) preX
      (fun o st' => o = .normal ∧ Frm m B st st' ∧ XRep n m e st') 120 := by
  have h1 : 1 < 2 ^ w := by omega
  refine triple_cost_mono (T_condT (v := σ.t) (by simp [Expr.eval, hR.r4]) ht
    (T_seq (T_assign (v := σ.stk (σ.t - 1)) ?_) (T_seq (T_assign (v := 0) ?_)
      (T_condF ?_ (T_fin T_nop ?_))))) ?_
  · have h2 : σ.t - 1 < 2 ^ w := by omega
    have h3 : B + n + n + 2 * m + (σ.t - 1) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r9, hR.r4, h1, h2, h3, hR.stk _ (show σ.t - 1 < n by omega)]
  · have h3 : B + n + σ.stk (σ.t - 1) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r7, h3, hR.hd _ hvn, hk]
  · simp [Expr.eval]
  · refine ⟨rfl, ⟨fun r hr => ?_, fun x _ => rfl⟩, hX⟩
    simp only [Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp [Expr.size]

/-- **Pre-pass, open branch.** -/
theorem preOpen_triple {σ : AS} {st : State} {e : Ext} (hR : Rep n m B EPf NXf σ st)
    (hX : XRep n m e st) (hBm : 2 * m + 4 * n ≤ B) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w)
    (ht : σ.t = 0) (hs : σ.s < n) (hcn : σ.c < n) (hlab : σ.lab σ.s = n) :
    Triple w p ω (· = st) preX
      (fun o st' => o = .normal ∧ Frm m B st st' ∧ XRep n m (openExt e σ.s σ.c) st') 120 := by
  have h1 : 1 < 2 ^ w := by omega
  have h0 : 0 < 2 ^ w := by omega
  refine triple_cost_mono (T_condF (by simp [Expr.eval, hR.r4, ht])
    (T_condT (v := 1) ?_ one_ne_zero
      (T_seq (T_store (x := 2 * m + σ.s) (v := 0) ?_ ?_)
        (T_seq (T_store (x := 2 * m + n + σ.s) (v := if 0 < σ.c then 1 else 0) ?_ ?_)
          (T_fin (T_store (x := 2 * m + n + n + σ.s) (v := 0) ?_ ?_) ?_))))) ?_
  · have h3 : B + σ.s < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r2, hR.r3, hR.r0, h3, hR.lab _ hs, hlab, h1]
  · have h3 : 2 * m + σ.s < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r10, hR.r3, h3]
  · simp [Expr.eval, h0]
  · have h3 : 2 * m + n < 2 ^ w := by omega
    have h4 : 2 * m + n + σ.s < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r10, hR.r0, hR.r3, h3, h4]
  · by_cases hc : 0 < σ.c <;> simp [Expr.eval, BinOp.eval, hR.r5, hc, h0, h1]
  · have h3 : 2 * m + n < 2 ^ w := by omega
    have h4 : 2 * m + n + n < 2 ^ w := by omega
    have h5 : 2 * m + n + n + σ.s < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r10, hR.r0, hR.r3, h3, h4, h5]
  · simp [Expr.eval, h0]
  · refine ⟨rfl, ⟨fun r _ => rfl, fun x hx => ?_⟩, fun x hx => ?_⟩
    · simp only [Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [Function.update_apply, openExt]
      obtain ⟨a1, a2, a3, a4⟩ := hX x hx
      by_cases hxs : x = σ.s
      · rw [hxs] at a1 a2 a3 a4 ⊢
        refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right hxs, a1]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right hxs, a2]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right hxs, a3]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), a4]
  · simp [Expr.size]

/-- **Pre-pass, next branch** (start vertex already labelled): nothing is written. -/
theorem preNext_triple {σ : AS} {st : State} {e : Ext} (hR : Rep n m B EPf NXf σ st)
    (hX : XRep n m e st) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (ht : σ.t = 0) (hs : σ.s < n)
    (hlab : σ.lab σ.s ≠ n) :
    Triple w p ω (· = st) preX
      (fun o st' => o = .normal ∧ Frm m B st st' ∧ XRep n m e st') 120 := by
  refine triple_cost_mono (T_condF (by simp [Expr.eval, hR.r4, ht])
    (T_condF ?_ (T_fin T_nop ⟨rfl, ⟨fun r _ => rfl, fun x _ => rfl⟩, hX⟩))) ?_
  · have h3 : B + σ.s < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r2, hR.r3, hR.r0, h3, hR.lab _ hs, hlab]
  · simp [Expr.size]

end Machine

/-! ### One iteration and the loop -/

/-- The base registers of the search's work area (all `≥ B`). -/
def RsX : ℕ → Prop := fun r => r = 2 ∨ r = 7 ∨ r = 8 ∨ r = 9

lemma above_dfsBody : Section08.RunProgram.Above RsX dfsBody := by
  simp [Section08.RunProgram.Above, RsX, dfsBody, busyS, scanS, pushS, popS, idleS, openS, Section08.RunProgram.lead]

/-- Loop invariant: the search invariant of `CCLin` plus the extension. -/
def DIX (n m B : ℕ) (EPf : ℕ → ℕ) (J : ℕ → ℕ → Prop) (K : ℕ) (st : State) : Prop :=
  ∃ NXf σ R e, Rep n m B EPf NXf σ st ∧ AInv n (2 * m) EPf NXf J σ R ∧ Φ n σ R = K ∧
    XRep n m e st ∧ XInv n m EPf σ e

section Loop

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m B : ℕ} {EPf NXf : ℕ → ℕ}

/-- Compose the pre-pass with a branch of the unchanged search body. -/
lemma compose_step {σ σ' : AS} {e' : Ext} {st : State} {c₁ c₂ : ℕ}
    (hR : Rep n m B EPf NXf σ st) (hBm : 2 * m + 4 * n ≤ B)
    (t₁ : Triple w p ω (· = st) preX
      (fun o st' => o = .normal ∧ Frm m B st st' ∧ XRep n m e' st') c₁)
    (t₂ : ∀ st₁, Rep n m B EPf NXf σ st₁ → Triple w p ω (· = st₁) dfsBody
      (fun o st' => o = .normal ∧ Rep n m B EPf NXf σ' st') c₂) :
    Triple w p ω (· = st) bodyR
      (fun o st' => o = .normal ∧ Rep n m B EPf NXf σ' st' ∧ XRep n m e' st') (c₁ + c₂ + 1) := by
  refine triple_seq t₁ ?_
  rintro st₁ ⟨hF, hX₁⟩
  have hR₁ := rep_frm hR hF
  have h0 : ∀ r, RsX r → B ≤ st₁.regs r := by
    rintro r (rfl | rfl | rfl | rfl)
    · rw [hR₁.r2]
    · rw [hR₁.r7]; omega
    · rw [hR₁.r8]; omega
    · rw [hR₁.r9]; omega
  obtain ⟨N, o, st₂, c, hex, ⟨⟨ho, hR₂⟩, -, hmem⟩, hc⟩ :=
    Section08.RunProgram.triple_above (Rs := RsX) (L := B) st₁ (t₂ st₁ hR₁) above_dfsBody h0 st₁ rfl
  exact ⟨N, o, st₂, c, hex, ⟨ho, hR₂, xrep_frame hX₁ hBm hmem⟩, hc⟩

theorem bodyR_triple {J : ℕ → ℕ → Prop} (hH : Hyp n (2 * m) EPf J) (hBm : 2 * m + 4 * n ≤ B)
    (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (K : ℕ) :
    Triple w p ω (DIX n m B EPf J (K + 1)) bodyR (fun o st => o = .normal ∧ DIX n m B EPf J K st)
      281 := by
  rintro st ⟨NXf, σ, R, e, hR, hA, hΦ, hX, hXI⟩
  have hBm' : 2 * m ≤ B := by omega
  have hg := guard_of_pos hA (by omega)
  have htn := stk_le hA
  have hcn := hA.c_le
  by_cases ht : σ.t = 0
  · have hs : σ.s < n := by omega
    by_cases hl : σ.lab σ.s = n
    · obtain ⟨hA', hΦ'⟩ := step_open hH hA ht hs hl
      have hc := open_room hA hs hl
      obtain ⟨N, o, st', c, hex, ⟨ho, hR', hX'⟩, hcost⟩ :=
        compose_step (p := p) (ω := ω) hR hBm (preOpen_triple hR hX hBm hW ht hs hc hl)
          (fun st₁ hR₁ => open_triple hR₁ hBm' hW ht hs hc hl) st rfl
      exact ⟨N, o, st', c, hex, ⟨ho, NXf, _, R, _, hR', hA', by omega, hX',
        xinv_open hA hXI hs hl⟩, by omega⟩
    · obtain ⟨hA', hΦ'⟩ := step_next hA hs hl
      obtain ⟨N, o, st', c, hex, ⟨ho, hR', hX'⟩, hcost⟩ :=
        compose_step (p := p) (ω := ω) hR hBm (preNext_triple hR hX hW ht hs hl)
          (fun st₁ hR₁ => next_triple hR₁ hW ht hs hl) st rfl
      exact ⟨N, o, st', c, hex, ⟨ho, NXf, _, R, _, hR', hA', by omega, hX', xinv_next hXI⟩,
        by omega⟩
  · have hvt : σ.t - 1 < σ.t := by omega
    have hvn := hA.stk_lt _ hvt
    by_cases hk0 : σ.hd (σ.stk (σ.t - 1)) = 0
    · obtain ⟨hA', hΦ'⟩ := step_pop hA ht hk0
      obtain ⟨N, o, st', c, hex, ⟨ho, hR', hX'⟩, hcost⟩ :=
        compose_step (p := p) (ω := ω) hR hBm (prePop_triple hR hX hW ht htn hvn hk0)
          (fun st₁ hR₁ => pop_triple hR₁ hW ht htn hvn hk0) st rfl
      exact ⟨N, o, st', c, hex, ⟨ho, NXf, _, R, _, hR', hA', by omega, hX', xinv_pop hXI⟩,
        by omega⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      obtain ⟨-, hkM, -, hun, hvlab, -⟩ := scan_facts hH hA ht hk
      by_cases hu : σ.lab (EPf (oth k)) = n
      · obtain ⟨R', hA', hΦ'⟩ := step_push hH hA ht hk hu
        have hdv : e.dep (σ.stk (σ.t - 1)) + 1 ≤ n := by
          have h1 := hXI.dep_le _ hvn (by omega)
          have h2 : (labd n σ).card ≤ n := by
            have := card_filter_le (range n) (fun x => σ.lab x ≠ n)
            rw [card_range] at this; exact this
          omega
        obtain ⟨N, o, st', c, hex, ⟨ho, hR', hX'⟩, hcost⟩ :=
          compose_step (p := p) (ω := ω) hR hBm
            (prePush_triple hR hX hBm hW ht htn rfl hvn hk hkM rfl hun hu hdv)
            (fun st₁ hR₁ => push_triple hR₁ hBm' hW ht (push_room hA hun hu) (by omega) hcn rfl
              hvn hk hkM rfl hun hu) st rfl
        exact ⟨N, o, st', c, hex, ⟨ho, NXf, _, R', _, hR', hA', by omega, hX',
          xinv_push hH hA hXI ht hk hu _⟩, by omega⟩
      · obtain ⟨R', hA', hΦ'⟩ := step_skip hH hA ht hk hu
        obtain ⟨N, o, st', c, hex, ⟨ho, hR', hX'⟩, hcost⟩ :=
          compose_step (p := p) (ω := ω) hR hBm
            (preSkip_triple hR hX hBm hW ht htn rfl hvn hk hkM rfl hun hu)
            (fun st₁ hR₁ => skip_triple hR₁ hBm' hW ht htn rfl hvn hk hkM rfl hun hu) st rfl
        exact ⟨N, o, st', c, hex, ⟨ho, NXf, _, R', _, hR', hA', by omega, hX', xinv_skip hXI _ _⟩,
          by omega⟩

/-- The search loop with the pre-pass: `K` iterations of cost at most `287` each. -/
theorem dfsLoopR_triple {J : ℕ → ℕ → Prop} (hH : Hyp n (2 * m) EPf J) (hBm : 2 * m + 4 * n ≤ B)
    (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (K : ℕ) :
    Triple w p ω (DIX n m B EPf J K) dfsLoopR (fun o st => o = .normal ∧ DIX n m B EPf J 0 st)
      (K * 287 + 6) := by
  have h1 : 1 < 2 ^ w := by omega
  have hguard : ∀ NXf σ st, Rep n m B EPf NXf σ st → σ.t ≤ n →
      (Expr.bin .add (.reg 4) (.bin .lt (.reg 3) (.reg 0))).eval w st =
        some (σ.t + if σ.s < n then 1 else 0) := by
    intro NXf σ st hR htn
    by_cases hs : σ.s < n
    · have h3 : σ.t + 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hR.r4, hR.r3, hR.r0, hs, h1, h3]
    · have h3 : σ.t < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hR.r4, hR.r3, hR.r0, hs, h3]
  have h := triple_loop (I := DIX n m B EPf J) (e := .bin .add (.reg 4) (.bin .lt (.reg 3) (.reg 0)))
    (b := 281) (fun k st hst => ?_) (fun st hst => ?_) (bodyR_triple (p := p) (ω := ω) hH hBm hW) K
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨NXf, σ, R, e, hR, hA, hΦ, -⟩ := hst
    have hg := guard_of_pos hA (by omega)
    refine ⟨_, hguard NXf σ st hR (stk_le hA), ?_⟩
    rcases hg with hg | hg
    · omega
    · rw [ite_eq_left hg]; omega
  · obtain ⟨NXf, σ, R, e, hR, hA, hΦ, -⟩ := hst
    obtain ⟨ht, hs⟩ := stop_of_zero hA hΦ
    rw [hguard NXf σ st hR (stk_le hA), ht, ite_eq_right (by omega)]

end Loop

/-! ### The whole program -/

/-- The postcondition: the edge array is kept, and the arrays `PAR`, `DEP`, `FLG`, `PE` at
`2m`, `2m + n`, `2m + 2n`, `2m + 3n` describe a rooted tree with root `0` whose flagged parent
edges are exactly the edges of `G`, each once. -/
def RootPost (n m : ℕ) (G : Multigraph (Fin n) (Fin m)) (st : State) : Prop :=
  EdgesIn G st.mem ∧ ∃ T : RootedTree (Fin n), (T.root : ℕ) = 0 ∧
    (∀ v : Fin n, st.mem (2 * m + v) = T.parent v ∧ st.mem (2 * m + n + v) = T.depth v ∧
      (st.mem (2 * m + n + n + v) = 0 ∨ st.mem (2 * m + n + n + v) = 1)) ∧
    (∀ v : Fin n, st.mem (2 * m + n + n + v) = 1 → v ≠ T.root ∧
      ∃ h : st.mem (2 * m + n + n + n + v) < m,
        G.ends ⟨_, h⟩ = (v, T.parent v) ∨ G.ends ⟨_, h⟩ = (T.parent v, v)) ∧
    (∀ j : Fin m, ∃! v : Fin n, st.mem (2 * m + n + n + v) = 1 ∧ st.mem (2 * m + n + n + n + v) = j)

section Main

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m B : ℕ} {G : Multigraph (Fin n) (Fin m)}

theorem start_dfsX {EPf : ℕ → ℕ} {J : ℕ → ℕ → Prop} (hH : Hyp n (2 * m) EPf J)
    (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) :
    Triple w p ω (BI n m B EPf 0)
      (.seq (.assign 3 (.const 0)) (.seq (.assign 4 (.const 0)) (.assign 5 (.const 0))))
      (fun o st => o = .normal ∧ DIX n m B EPf J (2 * n + 2 * m) st) 8 := by
  rintro st0 ⟨hF, -, -, hlab, hch⟩
  have h0 : 0 < 2 ^ w := by omega
  refine triple_cost_mono (T_seq (T_assign (v := 0) (by simp [Expr.eval, h0]))
    (T_seq (T_assign (v := 0) (by simp [Expr.eval, h0]))
      (T_fin (T_assign (v := 0) (by simp [Expr.eval, h0])) ?_))) (by simp [Expr.size]) st0 rfl
  refine ⟨rfl, fun j => st0.mem (B + n + n + j),
    ⟨0, 0, 0, fun x => st0.mem (B + x), fun x => st0.mem (B + n + x),
      fun i => st0.mem (B + n + n + 2 * m + i)⟩, adjL EPf (2 * m),
    ⟨fun x => st0.mem (2 * m + x), fun x => st0.mem (2 * m + n + x),
      fun x => st0.mem (2 * m + n + n + x), fun x => st0.mem (2 * m + n + n + n + x)⟩,
    ?_, ?_, ?_, fun x _ => ⟨rfl, rfl, rfl, rfl⟩, xinv_init rfl rfl hlab⟩
  · exact ⟨by simp [hF.r0], by simp [hF.r1], by simp [hF.r2], by simp [hF.r7], by simp [hF.r8],
      by simp [hF.r9], by simp [hF.r10], by simp, by simp, by simp, hF.ed, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact (init_inv (NX := fun j => st0.mem (B + n + n + j))
      (σ := ⟨0, 0, 0, fun x => st0.mem (B + x), fun x => st0.mem (B + n + x),
        fun i => st0.mem (B + n + n + 2 * m + i)⟩) hH rfl rfl rfl hlab
      (fun x hx => by simpa using hch x hx)).1
  · exact (init_inv (NX := fun j => st0.mem (B + n + n + j))
      (σ := ⟨0, 0, 0, fun x => st0.mem (B + x), fun x => st0.mem (B + n + x),
        fun i => st0.mem (B + n + n + 2 * m + i)⟩) hH rfl rfl rfl hlab
      (fun x hx => by simpa using hch x hx)).2

/-- The final state of the search with the pre-pass gives the rooted forest. -/
theorem final_root (hn : 0 < n) (hF : G.IsForest univ) {st : State}
    (h : DIX n m B (ep G) (JG G) 0 st) : RootPost n m G st := by
  classical
  obtain ⟨NXf, σ, R, e, hR, hA, hΦ, hX, hXI⟩ := h
  obtain ⟨hE, hlt, hiff, hused⟩ := final_post (G := G) ⟨NXf, σ, R, hR, hA, hΦ⟩
  obtain ⟨ht, hs⟩ := stop_of_zero hA hΦ
  have hall : ∀ x < n, σ.lab x ≠ n := fun x hx => hA.below x (by omega)
  -- the number of components
  let π : Fin n → Fin (st.regs 5) := fun x => ⟨st.mem (B + x), hlt x⟩
  have hsurj : Function.Surjective π := fun l => by
    obtain ⟨x, hx⟩ := hused l l.2; exact ⟨x, Fin.ext hx⟩
  have hcc := Frames.compCount_eq_of_fibres (G := G) (B := univ) hsurj
    (fun u v => by rw [Fin.ext_iff]; exact hiff u v)
  have hforest : (univ : Finset (Fin m)).card + compCount G univ = Fintype.card (Fin n) := hF
  rw [card_univ, Fintype.card_fin, Fintype.card_fin, hcc, hR.r5] at hforest
  have hcm : σ.c + m = n := by omega
  have hoth : ∀ j : ℕ, oth (2 * j) = 2 * j + 1 := fun j => by unfold oth; omega
  refine ⟨hE, finalTree hn hXI hall, rfl, fun v => ?_, fun v hv => ?_, fun j => ?_⟩
  · obtain ⟨a1, a2, a3, -⟩ := hX v v.2
    refine ⟨a1, a2, ?_⟩
    rw [a3]; exact hXI.flg v v.2 (hall v v.2)
  · obtain ⟨-, -, a3, a4⟩ := hX v v.2
    rw [a3] at hv
    obtain ⟨hv0, hpm, hed⟩ := hXI.edge v v.2 (hall v v.2) hv
    refine ⟨fun h' => hv0 (congrArg Fin.val h'), by rw [a4]; exact hpm, ?_⟩
    have hj : st.mem (2 * m + n + n + n + v) = e.pe v := a4
    obtain ⟨b1, b2⟩ := ep_edge (G := G) ⟨e.pe v, hpm⟩
    simp only at b1 b2
    rw [hoth] at b2
    have hfin : (⟨st.mem (2 * m + n + n + n + v), by rw [hj]; exact hpm⟩ : Fin m) =
        ⟨e.pe v, hpm⟩ := Fin.ext hj
    rw [hfin]
    rcases hed with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · left
      exact Prod.ext (Fin.ext (by rw [← b1, c1])) (Fin.ext (by rw [← b2, c2]; rfl))
    · right
      exact Prod.ext (Fin.ext (by rw [← b1, c1]; rfl)) (Fin.ext (by rw [← b2, c2]))
  · obtain ⟨x, hxn, hfx, hpx⟩ := pe_surj hXI hall hcm j.2
    refine ⟨⟨x, hxn⟩, ⟨?_, ?_⟩, fun y ⟨hy1, hy2⟩ => ?_⟩
    · rw [(hX x hxn).2.2.1]; exact hfx
    · rw [(hX x hxn).2.2.2]; exact hpx
    · rw [(hX y y.2).2.2.1] at hy1
      rw [(hX y y.2).2.2.2] at hy2
      exact Fin.ext (pe_inj hXI hall y.2 hxn hy1 hfx (by rw [hy2, hpx]))

/-- **Rooting a forest (correctness and cost).** For a forest `G` on `Fin n`, `0 < n`, given as
its edge list (registers `0 = n`, `1 = m`, `2 = B`, edge array at addresses `< 2m`), with
`2m + 4n ≤ B` and `B + 3n + 2m + 2 < 2^w`, the program halts normally in a state satisfying
`RootPost`, at cost `≤ 600 n + 640 m + 60` (linear). -/
theorem rootForest_triple (hn : 0 < n) (hF : G.IsForest univ) (hBm : 2 * m + 4 * n ≤ B)
    (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) :
    Triple w p ω (fun st => st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 2 = B ∧ EdgesIn G st.mem)
      rootForest (fun o st => o = .normal ∧ RootPost n m G st) (600 * n + 640 * m + 60) := by
  have hBm' : 2 * m ≤ B := by omega
  have t1 := setup_triple (p := p) (ω := ω) (G := G) hW
  have t2 := zero3_init (p := p) (ω := ω) (G := G) hW
  have t3 := initLoopL_triple (p := p) (ω := ω) (n := n) (m := m) (B := B) (EPf := ep G) hBm' hW n
  have t4 := zero3_build (p := p) (ω := ω) (G := G) hW
  have t5 := buildLoop_triple (p := p) (ω := ω) (n := n) (m := m) (B := B) (EPf := ep G) hBm' hW
    (fun k hk => ep_lt hk) (2 * m)
  have t6 := start_dfsX (p := p) (ω := ω) (n := n) (m := m) (B := B) (J := JG G) hyp_G hW
  have t7 := dfsLoopR_triple (p := p) (ω := ω) (n := n) (m := m) (B := B) (EPf := ep G)
    (J := JG G) hyp_G hBm hW (2 * n + 2 * m)
  have t7' : Triple w p ω (DIX n m B (ep G) (JG G) (2 * n + 2 * m)) dfsLoopR
      (fun o st => o = .normal ∧ RootPost n m G st) ((2 * n + 2 * m) * 287 + 6) :=
    triple_conseq t7 (fun _ h => h) (fun _ _ ⟨ho, h⟩ => ⟨ho, final_root hn hF h⟩) le_rfl
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4 (triple_seq t5
    (triple_seq t6 t7')))))
  exact triple_cost_mono hall (by omega)

/-- **The forest in `LightFilter`'s representation.** For `0 < m`, the flagged parent edges of a
`RootPost` state are a choice `pe : Fin n → Fin m` with `Light.ParentEdges`, and they are all of
`G`'s edges: `Light.forestOf T pe (flagged) = univ`. -/
theorem forestOf_univ (hm : 0 < m) (T : RootedTree (Fin n)) (F P : Fin n → ℕ)
    (hedge : ∀ v, F v = 1 → v ≠ T.root ∧ ∃ h : P v < m,
      G.ends ⟨_, h⟩ = (v, T.parent v) ∨ G.ends ⟨_, h⟩ = (T.parent v, v))
    (huniq : ∀ j : Fin m, ∃! v, F v = 1 ∧ P v = j) :
    ∃ pe : Fin n → Fin m, Light.ParentEdges T G pe (fun v => F v = 1) ∧
      Light.forestOf T pe (fun v => F v = 1) = univ ∧ ∀ v, F v = 1 → (pe v : ℕ) = P v := by
  classical
  let pe : Fin n → Fin m := fun v => if h : P v < m then ⟨P v, h⟩ else ⟨0, hm⟩
  have hpe : ∀ v, F v = 1 → ∃ h : P v < m, pe v = ⟨P v, h⟩ := fun v hv => by
    obtain ⟨-, h, -⟩ := hedge v hv
    exact ⟨h, by simp only [pe, h, ↓reduceDIte]⟩
  refine ⟨pe, fun v _ hv => ?_, ?_, fun v hv => ?_⟩
  · obtain ⟨h, hpv⟩ := hpe v hv
    rw [hpv]
    obtain ⟨-, h', hor⟩ := hedge v hv
    exact hor
  · ext j
    simp only [Light.forestOf, mem_image, mem_filter, mem_univ, true_and, iff_true]
    obtain ⟨v, ⟨hv1, hv2⟩, -⟩ := huniq j
    obtain ⟨h, hpv⟩ := hpe v hv1
    exact ⟨v, ⟨(hedge v hv1).1, hv1⟩, by rw [hpv]; exact Fin.ext hv2⟩
  · obtain ⟨h, hpv⟩ := hpe v hv
    rw [hpv]

end Main

end ExactMinCut.Model.Programs.RootF

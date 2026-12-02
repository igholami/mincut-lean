import Mathlib
import ExactMinCut.Section05.FamilyEvaluation
import ExactMinCut.Model.Programs.TreeDP

/-!
# The candidate evaluation as a verified machine program

Paper reference: §5.4, Lemma 5.7 ("A postorder sum then gives each shore's boundary capacity") and
Algorithm 1, step 4 (return the best candidate).

This file links the verified reverse tree pass of `Model/Programs/TreeDP.lean` to the evaluation of
a laminar family (`FamilyEvaluation.lean`).

**(1) The hierarchy as a rooted tree on `Fin N`.** For a laminar family `L` of nonempty sets, the
members of `fam L = insert univ L` are numbered by `hEnc : Fin N ≃ fam L` (`N = |fam L|`).
`famTree L hL hne` is the rooted tree whose root is `univ` and whose parent of a member `A ≠ univ`
is the smallest strictly larger member (as in `Lemma_5_7.hierarchy`, restricted to shore nodes).
`famTree_anc_iff`: its ancestor relation is inclusion of shores.

**(2) Values.** `homeVal L G i = Σ_{vHome v = A_i} deg(v) − 2 Σ_{eHome a = A_i} c(a)`.
`subtree_homeVal`: the subtree sum of `homeVal` at node `i` is `c(δ A_i)` (via `evalCut_eq`).

**(3) The program.** `evalProg = revLoop; r4 := 0; evLoop`: the reverse pass of `TreeDP`
(subtree sums in place at real addresses `2N + i`), then one pass over the nodes keeping the
minimum over the non-root nodes at real address `3N` (register `4` flags whether a value has been
seen). `evalProg_triple` (any rooted tree on `Fin n` with a topological order in memory): the
output is the minimum over non-root nodes of the subtree sums, at cost `≤ 90 n + 10`.

**Results.**
* `evalProg_family`: for a laminar family `L` of nonempty sets with `univ ∉ L` and `L ≠ ∅`, from
  the hierarchy layout and the home values in memory, the program halts with
  `rmem (3N) = min_{A ∈ L} c(δA)`, at cost `≤ 90 N + 10`.
* `evalProg_candidates`: the same for Theorem 5.1's candidate shores: the output is
  `min_{(e,f) ∈ family} c(δ(sub2 e f))`.
* `exists_topo`: every rooted tree on `Fin n` has a topological order (parents first).

**Assumed in memory (not implemented here).** The parent array and a topological order of the
hierarchy (`TreeDP.Layout`), and the home values `homeVal` at real addresses `2N + i`. Computing
these — building the hierarchy by interval sorting, and the edge homes `eHome` by LCA queries — is
not implemented on the machine.
-/

namespace ExactMinCut.Section05

open Finset Classical ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs.TreeDP

noncomputable section

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-! ### (1) The hierarchy as a rooted tree on `Fin N` -/

section Tree

variable (L : Finset (Finset V))

/-- The number of hierarchy nodes (members of `L` and the universal set). -/
abbrev hN : ℕ := (fam L).card

/-- Numbering of the hierarchy nodes. -/
def hEnc : Fin (hN L) ≃ {A // A ∈ fam L} := (fam L).equivFin.symm

/-- The shore of node `i`. -/
def nodeSet (i : Fin (hN L)) : Finset V := (hEnc L i).1

/-- The node of a member. -/
def nodeOf (A : Finset V) (hA : A ∈ fam L) : Fin (hN L) := (hEnc L).symm ⟨A, hA⟩

lemma nodeSet_mem (i : Fin (hN L)) : nodeSet L i ∈ fam L := (hEnc L i).2

@[simp] lemma nodeSet_nodeOf (A : Finset V) (hA : A ∈ fam L) : nodeSet L (nodeOf L A hA) = A := by
  simp [nodeSet, nodeOf]

lemma nodeOf_nodeSet (i : Fin (hN L)) : nodeOf L (nodeSet L i) (nodeSet_mem L i) = i := by
  simp [nodeSet, nodeOf]

lemma nodeSet_inj {i j : Fin (hN L)} (h : nodeSet L i = nodeSet L j) : i = j :=
  (hEnc L).injective (Subtype.ext h)

lemma nodeOf_eq_iff {A : Finset V} {hA : A ∈ fam L} {i : Fin (hN L)} :
    nodeOf L A hA = i ↔ A = nodeSet L i := by
  constructor
  · rintro rfl; simp
  · rintro rfl; exact nodeOf_nodeSet L i

/-- Parent pointers: the smallest strictly larger member (the root points to itself). -/
def fParent (i : Fin (hN L)) : Fin (hN L) :=
  if h : nodeSet L i = univ then i
  else nodeOf L (pick (above L (nodeSet L i)))
    (above_subset _ (pick_spec (above_nonempty (L := L) h)).1)

/-- The root: the universal set. -/
def fRoot : Fin (hN L) := nodeOf L univ univ_mem_fam

variable {L}

lemma nodeSet_ne_univ {i : Fin (hN L)} (hi : i ≠ fRoot L) : nodeSet L i ≠ univ := by
  intro h; apply hi; apply nodeSet_inj L; simp [fRoot, h]

lemma fParent_of_ne {i : Fin (hN L)} (h : nodeSet L i ≠ univ) :
    fParent L i = nodeOf L (pick (above L (nodeSet L i)))
      (above_subset _ (pick_spec (above_nonempty (L := L) h)).1) := by
  unfold fParent; simp [h]

variable (L)

/-- **The hierarchy of a laminar family as a rooted tree on `Fin N`.** -/
def famTree (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty) : RootedTree (Fin (hN L)) where
  root := fRoot L
  parent := fParent L
  depth i := (above L (nodeSet L i)).card
  parent_root := by unfold fParent; simp [fRoot]
  depth_parent := by
    intro i hi
    have hAu := nodeSet_ne_univ hi
    have hAL : nodeSet L i ∈ L := (mem_insert.1 (nodeSet_mem L i)).resolve_left hAu
    obtain ⟨h1, h2⟩ := above_eq_insert hL (hne _ hAL) hAu
    have hc := congrArg card h1
    rw [card_insert_of_notMem h2] at hc
    rw [fParent_of_ne hAu, nodeSet_nodeOf]
    omega

variable {L} (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty)

lemma nodeSet_subset_parent (i : Fin (hN L)) :
    nodeSet L i ⊆ nodeSet L ((famTree L hL hne).parent i) := by
  show nodeSet L i ⊆ nodeSet L (fParent L i)
  by_cases h : nodeSet L i = univ
  · unfold fParent; simp [h]
  · rw [fParent_of_ne h, nodeSet_nodeOf]
    exact (mem_filter.1 (pick_spec (above_nonempty (L := L) h)).1).2.subset

/-- **The ancestor relation of the hierarchy is inclusion of shores.** -/
theorem famTree_anc_iff (i j : Fin (hN L)) :
    (famTree L hL hne).Anc i j ↔ nodeSet L i ⊆ nodeSet L j := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k generalizing i with
    | zero => exact subset_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (nodeSet_subset_parent hL hne i).trans (ih _)
  · intro h
    suffices H : ∀ m i, (above L (nodeSet L i)).card = m → ∀ j, nodeSet L i ⊆ nodeSet L j →
        (famTree L hL hne).Anc i j from H _ i rfl j h
    intro m
    induction m with
    | zero =>
      intro i hc j hij
      have hu : nodeSet L i = univ := by
        by_contra hu
        have := card_pos.2 (above_nonempty (L := L) hu)
        omega
      have hj : nodeSet L j = univ := eq_univ_of_forall fun x => hij (hu ▸ mem_univ x)
      rw [nodeSet_inj L (hu.trans hj.symm)]
      exact RootedTree.anc_refl _ _
    | succ m ih =>
      intro i hc j hij
      by_cases hEq : nodeSet L i = nodeSet L j
      · rw [nodeSet_inj L hEq]; exact RootedTree.anc_refl _ _
      have hu : nodeSet L i ≠ univ := by
        intro hu; rw [hu, above_univ, card_empty] at hc; omega
      have hAL : nodeSet L i ∈ L := (mem_insert.1 (nodeSet_mem L i)).resolve_left hu
      obtain ⟨h1, h2⟩ := above_eq_insert hL (hne _ hAL) hu
      obtain ⟨x, hx⟩ := hne _ hAL
      have hjab : nodeSet L j ∈ above L (nodeSet L i) :=
        mem_filter.2 ⟨nodeSet_mem L j, ssubset_of_subset_of_ne hij hEq⟩
      have hsub := pick_subset hL (above_subset _) x
        (fun C hC => (mem_filter.1 hC).2.subset hx) (above_nonempty hu) _ hjab
      have hpar : (famTree L hL hne).parent i = nodeOf L (pick (above L (nodeSet L i)))
          (above_subset _ (pick_spec (above_nonempty (L := L) hu)).1) := fParent_of_ne hu
      have hc' : (above L (nodeSet L ((famTree L hL hne).parent i))).card = m := by
        rw [hpar, nodeSet_nodeOf]
        rw [h1, card_insert_of_notMem h2] at hc
        omega
      refine RootedTree.anc_trans _ (RootedTree.anc_parent _ i) (ih _ hc' j ?_)
      rw [hpar, nodeSet_nodeOf]
      exact hsub

/-- The non-root nodes are numbered by the members of `L` other than `univ`. -/
lemma image_nonroot (huniv : (univ : Finset V) ∉ L) :
    (univ.filter fun i : Fin (hN L) => i ≠ (famTree L hL hne).root).image (nodeSet L) = L := by
  ext A
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (mem_insert.1 (nodeSet_mem L i)).resolve_left (nodeSet_ne_univ hi)
  · intro hA
    refine ⟨nodeOf L A (mem_insert_of_mem hA), ?_, nodeSet_nodeOf _ _ _⟩
    intro h
    have := (nodeOf_eq_iff L).1 h
    change A = nodeSet L (fRoot L) at this
    rw [fRoot, nodeSet_nodeOf] at this
    exact huniv (this ▸ hA)

end Tree

/-! ### (2) The home values and their subtree sums -/

section Values

variable {L : Finset (Finset V)}

/-- Fibre sums over homes: summing, over the nodes inside `X`, the items whose home is that node,
gives the sum over the items whose home lies inside `X`. -/
lemma sum_homes {ι : Type*} [Fintype ι] (h : ι → Finset V) (hh : ∀ x, h x ∈ fam L) (f : ι → ℝ)
    (X : Finset V) :
    ∑ u ∈ univ.filter (fun u : Fin (hN L) => nodeSet L u ⊆ X),
        ∑ x ∈ univ.filter (fun x => h x = nodeSet L u), f x =
      ∑ x ∈ univ.filter (fun x => h x ⊆ X), f x := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun x => h x ⊆ X))
    (t := univ.filter (fun u : Fin (hN L) => nodeSet L u ⊆ X))
    (g := fun x => nodeOf L (h x) (hh x)) ?_ f]
  · refine sum_congr rfl fun u hu => sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter, mem_univ, true_and, nodeOf_eq_iff] at hu ⊢
    constructor
    · intro hx; exact ⟨hx ▸ hu, hx⟩
    · exact fun hx => hx.2
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, nodeSet_nodeOf] at hx ⊢
    exact hx

variable (L) in
/-- The value placed at node `i`: degrees of the vertices homed there minus twice the capacities of
the edges homed there. -/
def homeVal (G : Multigraph V α) (i : Fin (hN L)) : ℝ :=
  ∑ v ∈ univ.filter (fun v => vHome L v = nodeSet L i), wdeg G v -
    2 * ∑ a ∈ univ.filter (fun a => eHome L G a = nodeSet L i), G.cap a

variable (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty)

/-- **The subtree sum of the home values at a node is that shore's cut capacity.** -/
theorem subtree_homeVal (G : Multigraph V α) (x : Fin (hN L)) :
    ∑ u ∈ univ.filter (fun u => (famTree L hL hne).Anc u x), homeVal L G u =
      G.cutCap (nodeSet L x) := by
  have hf : univ.filter (fun u => (famTree L hL hne).Anc u x) =
      univ.filter (fun u => nodeSet L u ⊆ nodeSet L x) := by
    ext u; simp [famTree_anc_iff hL hne]
  rw [hf]
  simp only [homeVal, sum_sub_distrib, ← mul_sum]
  rw [sum_homes (vHome L) vHome_mem, sum_homes (eHome L G) eHome_mem,
    ← evalCut_eq G hL (nodeSet_mem L x)]
  rfl

end Values

/-! ### A topological order exists -/

section Topo

variable {n : ℕ} (T : RootedTree (Fin n))

/-- Strict order by depth, then by index. -/
def topoRel (u v : Fin n) : Prop := T.depth u < T.depth v ∨ (T.depth u = T.depth v ∧ u < v)

/-- The rank of a vertex in that order. -/
def topoRank (v : Fin n) : ℕ := (univ.filter fun u => topoRel T u v).card

variable {T}

lemma topoRank_lt_of {u v : Fin n} (h : topoRel T u v) : topoRank T u < topoRank T v := by
  apply card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and, topoRel, Fin.lt_def] at hx h ⊢
    omega
  · have hu : u ∈ univ.filter (fun x => topoRel T x v) := by simp [h]
    have := (mem_filter.1 (hsub hu)).2
    rcases this with h' | ⟨_, h'⟩ <;> exact lt_irrefl _ h'

lemma topoRank_lt_n (v : Fin n) : topoRank T v < n := by
  have : (univ.filter fun u => topoRel T u v) ⊂ univ := by
    refine ⟨subset_univ _, fun h => ?_⟩
    have := (mem_filter.1 (h (mem_univ v))).2
    rcases this with h' | ⟨_, h'⟩ <;> exact lt_irrefl _ h'
  have := card_lt_card this
  rw [card_univ, Fintype.card_fin] at this
  exact this

lemma topoRank_inj : Function.Injective fun v : Fin n => (⟨topoRank T v, topoRank_lt_n v⟩ : Fin n) := by
  intro u v h
  simp only [Fin.mk.injEq] at h
  by_contra hne
  have : topoRel T u v ∨ topoRel T v u := by
    unfold topoRel
    rcases lt_trichotomy (T.depth u) (T.depth v) with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_or_gt_of_ne hne with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl h1)
  rcases this with h' | h'
  · have := topoRank_lt_of h'; omega
  · have := topoRank_lt_of h'; omega

variable (T) in
/-- **Every rooted tree on `Fin n` has a topological order** (parents before children). -/
theorem exists_topo : ∃ σ : Fin n ≃ Fin n, Topo T σ := by
  let r : Fin n → Fin n := fun v => ⟨topoRank T v, topoRank_lt_n v⟩
  have hb : Function.Bijective r := Finite.injective_iff_bijective.1 topoRank_inj
  refine ⟨(Equiv.ofBijective r hb).symm, fun v hv => ?_⟩
  simp only [Equiv.symm_symm, Equiv.ofBijective_apply, r, Fin.mk_lt_mk]
  apply topoRank_lt_of
  left
  have := T.depth_parent v hv
  omega

end Topo

/-! ### (3) The program -/

section Prog

/-- `3n` (register `1` holds `n`). -/
def evThree : Expr := .bin .add two_n (.reg 1)

/-- The subtree sum of the current node `i` (real address `2n + i`). -/
def evVal : RExpr := .load (.bin .add two_n (.reg 0))

/-- The running minimum (real address `3n`). -/
def evAcc : RExpr := .load evThree

/-- One step: skip the root (`i = parent i`); otherwise update the running minimum (register `4`
is `0` until the first value has been stored). -/
def evStep : Stmt :=
  .cond (.bin .eq (.reg 0) (.load (.bin .add (.reg 1) (.reg 0)))) .nop
    (.cond (.reg 4)
      (.cond (.rle evVal evAcc) (.rstore evThree evVal) .nop)
      (.seq (.rstore evThree evVal) (.assign 4 (.const 1))))

/-- One iteration: the step, then `i := i + 1`. -/
def evBody : Stmt := .seq evStep (.assign 0 (.bin .add (.reg 0) (.const 1)))

/-- The minimum pass over the nodes `i = regs 0, …, n − 1`. -/
def evLoop : Stmt := .loop (.bin .lt (.reg 0) (.reg 1)) evBody

/-- **The evaluation program**: subtree sums (reverse pass), then the minimum over non-root
nodes. -/
def evalProg : Stmt := .seq revLoop (.seq (.assign 4 (.const 0)) evLoop)

variable {n : ℕ}

/-- The running minimum as an element of `WithTop ℝ` (`⊤` before the first value). -/
def accOf (st : State) (n : ℕ) : WithTop ℝ :=
  if st.regs 4 = 0 then ⊤ else ((st.rmem (n + n + n) : ℝ) : WithTop ℝ)

/-- Invariant of the minimum pass with `k` iterations remaining. -/
def MInv (T : RootedTree (Fin n)) (val : Fin n → ℝ) (k : ℕ) (st : State) : Prop :=
  st.regs 1 = n ∧ (∀ v : Fin n, st.mem (n + v) = T.parent v) ∧ st.regs 0 + k = n ∧
    (∀ x : Fin n, st.rmem (n + n + x) = val x) ∧
    accOf st n = (univ.filter fun x : Fin n => x ≠ T.root ∧ (x : ℕ) < st.regs 0).inf
      (fun x => ((val x : ℝ) : WithTop ℝ))

lemma filter_succ (T : RootedTree (Fin n)) (x : Fin n) :
    (univ.filter fun y : Fin n => y ≠ T.root ∧ (y : ℕ) < x + 1) =
      if x = T.root then univ.filter (fun y : Fin n => y ≠ T.root ∧ (y : ℕ) < x)
      else insert x (univ.filter fun y : Fin n => y ≠ T.root ∧ (y : ℕ) < x) := by
  split_ifs with h
  · ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
      · exact h2
      · exact absurd (h ▸ Fin.ext h2) h1
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · ext y
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl (Fin.ext h2)
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨h1, by omega⟩

/-- The invariant step, for any final state with the right effect. -/
theorem minv_step {T : RootedTree (Fin n)} {val : Fin n → ℝ} {k : ℕ} {st st' : State} {x : Fin n}
    (hI : MInv T val (k + 1) st) (hx : st.regs 0 = x)
    (h1 : st'.regs 1 = n) (h0 : st'.regs 0 = x + 1) (hm : st'.mem = st.mem)
    (hr : ∀ a, a ≠ n + n + n → st'.rmem a = st.rmem a)
    (hacc : accOf st' n =
      if x = T.root then accOf st n else ((val x : ℝ) : WithTop ℝ) ⊓ accOf st n) :
    MInv T val k st' := by
  obtain ⟨_, hpar, hcnt, hval, hacc0⟩ := hI
  refine ⟨h1, fun v => by rw [hm, hpar v], by omega, fun y => ?_, ?_⟩
  · rw [hr _ (by have := y.2; omega), hval y]
  · rw [hacc, h0, filter_succ T x]
    split_ifs with h
    · rw [hacc0, hx]
    · rw [inf_insert, hacc0, hx]

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem triple_seq_rstore {a : Expr} {e : RExpr} {t : Stmt} {M : State → Prop}
    {Q : Outcome → State → Prop} {B : ℕ} (h : Triple w p ω M t Q B) :
    Triple w p ω (fun st => ∃ x v, a.eval w st = some x ∧ e.eval w st = some v ∧
      M { st with rmem := Function.update st.rmem x v, touched := st.touch x })
      (.seq (.rstore a e) t) Q (a.size + e.size + 1 + B + 1) :=
  triple_seq (triple_conseq (triple_rstore a e (fun o st => o = .normal ∧ M st))
    (fun _ ⟨x, v, h1, h2, h3⟩ => ⟨x, v, h1, h2, rfl, h3⟩) (fun _ _ h => h) le_rfl) h

/-- **One iteration of the minimum pass** (cost `≤ 40`). -/
theorem evBody_triple (hw : 3 * n + 2 < 2 ^ w) (T : RootedTree (Fin n)) (val : Fin n → ℝ)
    (k : ℕ) :
    Triple w p ω (MInv T val (k + 1)) evBody (fun o st => o = .normal ∧ MInv T val k st) 40 := by
  have hw0 := pos_w hw
  let Qf : Outcome → State → Prop := fun o st => o = .normal ∧ MInv T val k st
  let Qb : Outcome → State → Prop := fun o st => o = .normal ∧
    ∃ v, (Expr.bin .add (.reg 0) (.const 1)).eval w st = some v ∧
      Qf .normal { st with regs := Function.update st.regs 0 v }
  have hs : Triple w p ω _ evStep Qb _ :=
    triple_cond_wp (triple_nop Qb)
      (triple_cond_wp (triple_cond_wp (triple_rstore _ _ Qb) (triple_nop Qb))
        (triple_seq_rstore (triple_assign (w := w) (p := p) (ω := ω) 4 (.const 1) Qb)))
  have hb := triple_seq hs (triple_assign (w := w) (p := p) (ω := ω) 0
    (.bin .add (.reg 0) (.const 1)) Qf)
  refine triple_conseq hb ?_ (fun _ _ h => h) (by
    simp [Expr.size, RExpr.size, evThree, evVal, evAcc, two_n])
  intro st hI
  have hI0 := hI
  obtain ⟨hr1, hpar, hcnt, hval, hacc0⟩ := hI
  obtain ⟨x, hx⟩ : ∃ x : Fin n, (x : ℕ) = st.regs 0 := ⟨⟨st.regs 0, by omega⟩, rfl⟩
  have hxn : (x : ℕ) < n := x.2
  have hpn : (T.parent x : ℕ) < n := (T.parent x).2
  have hw1 : 1 < 2 ^ w := by omega
  have hnx : n + (x : ℕ) < 2 ^ w := by omega
  have hnn : n + n < 2 ^ w := by omega
  have hnnx : n + n + (x : ℕ) < 2 ^ w := by omega
  have hnnn : n + n + n < 2 ^ w := by omega
  have hx1 : (x : ℕ) + 1 < 2 ^ w := by omega
  have hvx : st.rmem (n + n + x) = val x := hval x
  -- the final increment, for any intermediate state `st'` with the right effect
  have fin : ∀ st' : State, st'.regs 0 = x → st'.regs 1 = n → st'.mem = st.mem →
      (∀ a, a ≠ n + n + n → st'.rmem a = st.rmem a) →
      accOf { st' with regs := Function.update st'.regs 0 (x + 1) } n =
        (if x = T.root then accOf st n else ((val x : ℝ) : WithTop ℝ) ⊓ accOf st n) →
      Qb .normal st' := by
    intro st' h0 h1 hm hr hacc
    refine ⟨rfl, (x : ℕ) + 1, by simp [Expr.eval, BinOp.eval, h0, hx1, hw1], rfl, ?_⟩
    exact minv_step hI0 hx.symm (by simp [h1]) (by simp) hm hr hacc
  refine ⟨if (x : ℕ) = (T.parent x : ℕ) then 1 else 0, by
    simp [Expr.eval, BinOp.eval, hr1, ← hx, hnx, hpar x]; split_ifs <;> first | rfl | omega,
    ?_, ?_⟩
  · -- the root: nothing to do
    intro hne
    have hxp : (x : ℕ) = T.parent x := by by_contra h; simp [h] at hne
    have hroot : x = T.root := parent_eq_self_iff.1 (Fin.ext hxp).symm
    refine fin st hx.symm hr1 rfl (fun _ _ => rfl) ?_
    rw [ite_eq_left_of_eq_true _ _ (eq_true hroot)]
    simp [accOf]
  · intro h0
    have hxp : (x : ℕ) ≠ T.parent x := by intro h; simp [h] at h0
    have hroot : x ≠ T.root := fun h => hxp (by rw [h, T.parent_root])
    refine ⟨st.regs 4, by simp [Expr.eval], ?_, ?_⟩
    · -- a value has been seen: compare
      intro h4
      refine ⟨if val x ≤ st.rmem (n + n + n) then 1 else 0, ?_, ?_, ?_⟩
      · simp [Expr.eval, RExpr.eval, BinOp.eval, evVal, evAcc, evThree, two_n, hr1, ← hx, hnn,
          hnnx, hnnn, hw0, hvx]
      · intro hle
        have hle' : val x ≤ st.rmem (n + n + n) := by by_contra h; simp [h] at hle
        refine ⟨n + n + n, val x, by simp [Expr.eval, BinOp.eval, evThree, two_n, hr1, hnn, hnnn],
          by simp [RExpr.eval, Expr.eval, BinOp.eval, evVal, two_n, hr1, ← hx, hnn, hnnx, hvx], ?_⟩
        refine fin _ hx.symm hr1 rfl (fun a ha => by simp [Function.update_of_ne ha]) ?_
        rw [ite_eq_right_of_eq_false _ _ (eq_false hroot)]
        simp only [accOf, Function.update_apply, show (4 : ℕ) ≠ 0 by omega, ite_false, h4]
        exact (inf_eq_left.2 (WithTop.coe_le_coe.2 hle')).symm
      · intro hle
        have hle' : ¬ val x ≤ st.rmem (n + n + n) := by intro h; simp [h] at hle
        refine fin st hx.symm hr1 rfl (fun _ _ => rfl) ?_
        rw [ite_eq_right_of_eq_false _ _ (eq_false hroot)]
        simp only [accOf, Function.update_apply, show (4 : ℕ) ≠ 0 by omega, ite_false, h4]
        exact (inf_eq_right.2 (WithTop.coe_le_coe.2 (le_of_lt (not_le.1 hle')))).symm
    · -- the first value
      intro h4
      refine ⟨n + n + n, val x, by simp [Expr.eval, BinOp.eval, evThree, two_n, hr1, hnn, hnnn],
        by simp [RExpr.eval, Expr.eval, BinOp.eval, evVal, two_n, hr1, ← hx, hnn, hnnx, hvx], 1,
        by simp [Expr.eval, hw1], ?_⟩
      refine fin _ (by simp [hx]) (by simp [hr1]) rfl
        (fun a ha => by simp [Function.update_of_ne ha]) ?_
      rw [ite_eq_right_of_eq_false _ _ (eq_false hroot)]
      simp [accOf, h4]

/-- **The minimum pass** (cost `≤ 44 n + 4`). -/
theorem evLoop_triple (hw : 3 * n + 2 < 2 ^ w) (T : RootedTree (Fin n)) (val : Fin n → ℝ) :
    Triple w p ω (MInv T val n) evLoop (fun o st => o = .normal ∧ MInv T val 0 st)
      (44 * n + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := MInv T val)
    (e := .bin .lt (.reg 0) (.reg 1)) (b := 40)
    (fun k st hI => ⟨1, by
      obtain ⟨hr1, _, hc, _⟩ := hI
      have hlt : st.regs 0 < n := by omega
      simp [Expr.eval, BinOp.eval, hr1, hlt, hw1], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨hr1, _, hc, _⟩ := hI
      have : st.regs 0 = n := by omega
      simp [Expr.eval, BinOp.eval, hr1, this])
    (evBody_triple hw T val) n
  exact triple_cost_mono h (by simp [Expr.size]; ring_nf; omega)

/-- **The evaluation program on any rooted tree.** From the layout of `TreeDP` (parents and a
topological order), `n` in register `0` and values `V0` at real addresses `2n + x`, the program
halts with the subtree sums at `2n + x` and, as the running minimum, the minimum of the subtree
sums over the non-root nodes. Cost `≤ 90 n + 10`. -/
theorem evalProg_triple (hw : 3 * n + 2 < 2 ^ w) (T : RootedTree (Fin n)) (σ : Fin n ≃ Fin n)
    (htopo : Topo T σ) (V0 : Fin n → ℝ) :
    Triple w p ω (fun st => Layout T σ st ∧ st.regs 0 = n ∧
        ∀ x : Fin n, st.rmem (n + n + x) = V0 x) evalProg
      (fun o st => o = .normal ∧
        accOf st n = (univ.filter fun x : Fin n => x ≠ T.root).inf
          (fun x => ((∑ u ∈ univ.filter (fun u => T.Anc u x), V0 u : ℝ) : WithTop ℝ)))
      (90 * n + 10) := by
  let val : Fin n → ℝ := fun x => ∑ u ∈ univ.filter (fun u => T.Anc u x), V0 u
  have hrev := triple_loop (w := w) (p := p) (ω := ω) (I := RInv T σ V0)
    (e := .reg 0) (b := 38)
    (fun k st hI => ⟨k + 1, by simp [Expr.eval, hI.2.1], by omega⟩)
    (fun st hI => by simp [Expr.eval, hI.2.1])
    (revBody_triple hw V0 htopo) n
  have hw1 : 1 < 2 ^ w := by omega
  have hinit : Triple w p ω (RInv T σ V0 0) (.assign 4 (.const 0))
      (fun o st => o = .normal ∧ MInv T val n st) 2 := by
    refine triple_conseq (triple_assign 4 (.const 0) _) ?_ (fun _ _ h => h) (by simp [Expr.size])
    intro st hI
    obtain ⟨⟨hr1, -, hpar⟩, h0, -, hacc⟩ := hI
    refine ⟨0, by simp [Expr.eval], rfl, by simp [hr1], fun v => hpar v, by simp [h0],
      fun x => ?_, ?_⟩
    · simp only [hacc x, S_zero]; rfl
    · simp [accOf, h0]
  have hall := triple_seq hrev (triple_seq hinit (evLoop_triple hw T val))
  refine triple_conseq hall (fun st ⟨hl, h0, hV⟩ => ⟨hl, h0, le_rfl, fun x => ?_⟩)
    (fun o st ⟨ho, hI⟩ => ⟨ho, ?_⟩) (by simp [Expr.size]; ring_nf; omega)
  · rw [S_top, sum_singleton, hV]
  · obtain ⟨-, -, hc, -, hacc⟩ := hI
    rw [hacc]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    have := x.2
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by omega⟩

end Prog

/-! ### The evaluation of a laminar family, and of the candidate family -/

section Family

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable (G : Multigraph V α) {L : Finset (Finset V)}

/-- **The evaluation program computes the minimum cut capacity over a laminar family.** For a
laminar family `L` of nonempty sets with `univ ∉ L` and `L ≠ ∅`, from the hierarchy layout (parent
array and a topological order of `famTree`) and the home values at real addresses `2N + i`, the
program halts with a value flagged in register `4` and `rmem (3N) = min_{A ∈ L} c(δA)`, at cost
`≤ 90 N + 10`. -/
theorem evalProg_family (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty)
    (huniv : (univ : Finset V) ∉ L) (hLne : L.Nonempty) (σ : Fin (hN L) ≃ Fin (hN L))
    (htopo : Topo (famTree L hL hne) σ) (hw : 3 * hN L + 2 < 2 ^ w) :
    Triple w p ω (fun st => Layout (famTree L hL hne) σ st ∧ st.regs 0 = hN L ∧
        ∀ x : Fin (hN L), st.rmem (hN L + hN L + x) = homeVal L G x) evalProg
      (fun o st => o = .normal ∧ st.regs 4 ≠ 0 ∧
        st.rmem (hN L + hN L + hN L) = L.inf' hLne G.cutCap)
      (90 * hN L + 10) := by
  refine triple_conseq (evalProg_triple hw (famTree L hL hne) σ htopo (homeVal L G))
    (fun _ h => h) (fun o st ⟨ho, hacc⟩ => ⟨ho, ?_⟩) le_rfl
  simp only [subtree_homeVal hL hne G] at hacc
  have key : (univ.filter fun x : Fin (hN L) => x ≠ (famTree L hL hne).root).inf
      (fun x => ((G.cutCap (nodeSet L x) : ℝ) : WithTop ℝ)) =
      ((L.inf' hLne G.cutCap : ℝ) : WithTop ℝ) := by
    rw [coe_inf']
    exact (inf_image _ (nodeSet L) (WithTop.some ∘ G.cutCap)).symm.trans
      (congrArg (fun s => s.inf (WithTop.some ∘ G.cutCap)) (image_nonroot hL hne huniv))
  rw [key] at hacc
  unfold accOf at hacc
  split_ifs at hacc with h4
  · exact absurd hacc.symm (WithTop.coe_ne_top)
  · exact ⟨h4, WithTop.coe_injective hacc⟩

variable {T : RootedTree V} {samp : Finset α}

lemma univ_not_mem_candShores (r : V) : (univ : Finset V) ∉ candShores G T samp r := by
  intro h
  obtain ⟨S, -, hS⟩ := mem_image.1 h
  exact notMem_awayFrom r S (hS ▸ mem_univ r)

/-- **Theorem 5.1's candidate evaluation on the machine.** With the contraction `π` of the sample
(as in `family_min_eq`), from the layout of the hierarchy of the oriented candidate shores and their
home values, the program halts with `rmem (3N) = min_{(e,f) ∈ family} c(δ(sub2 e f))`, at cost
`≤ 90 N + 10`, `N` the number of hierarchy nodes. -/
theorem evalProg_candidates {W : Type*} [Fintype W] [DecidableEq W] (π : V → W)
    (hsurj : Function.Surjective π) (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w) (r : V)
    (h : (family G T samp).Nonempty)
    (σ : Fin (hN (candShores G T samp r)) ≃ Fin (hN (candShores G T samp r)))
    (htopo : Topo (famTree (candShores G T samp r) (family_laminar π hsurj hπ r)
      (candShores_nonempty_mem G)) σ)
    (hw : 3 * hN (candShores G T samp r) + 2 < 2 ^ w) :
    Triple w p ω (fun st => Layout (famTree (candShores G T samp r) (family_laminar π hsurj hπ r)
          (candShores_nonempty_mem G)) σ st ∧ st.regs 0 = hN (candShores G T samp r) ∧
        ∀ x : Fin (hN (candShores G T samp r)),
          st.rmem (hN (candShores G T samp r) + hN (candShores G T samp r) + x) =
          homeVal (candShores G T samp r) G x) evalProg
      (fun o st => o = .normal ∧
        st.rmem (hN (candShores G T samp r) + hN (candShores G T samp r) +
            hN (candShores G T samp r)) =
          (family G T samp).inf' h fun q => G.cutCap (T.sub2 q.1 q.2))
      (90 * hN (candShores G T samp r) + 10) := by
  have hLne : (candShores G T samp r).Nonempty := by
    unfold candShores; exact (h.image _).image _
  have hfam := family_min_eq G π hsurj hπ r h
  refine triple_conseq (evalProg_family G (family_laminar π hsurj hπ r)
    (candShores_nonempty_mem G) (univ_not_mem_candShores G r) hLne σ htopo hw)
    (fun _ h => h) (fun o st ⟨ho, _, hv⟩ => ⟨ho, ?_⟩) le_rfl
  exact hv.trans ((evalCut_min G hfam.1 hLne).symm.trans hfam.2.2.2)

end Family

end

end ExactMinCut.Section05

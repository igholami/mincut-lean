import Mathlib
import ExactMinCut.Section05.Lemma_5_7
import ExactMinCut.Section05.Theorem_5_1b

/-!
# Evaluating the candidate family by one bottom-up pass over its laminar forest

Paper reference: §5.4, Lemma 5.7 ("Construct a hierarchy `H` … A postorder sum then gives each
shore's boundary capacity") and Algorithm 1, step 4 (return the best candidate).

`Lemma_5_7.lean` already builds the hierarchy of a laminar family as a rooted tree
(`hierarchy`, acyclic because its depth strictly decreases along parent pointers) and proves the
endpoint/LCA charge identity. This file gives the equivalent *degree/inside-edge* form of the
bottom-up pass, which is the form an implementation evaluates:

* `children A`: the members whose parent (smallest strictly larger member) is `A`;
  `card_lt_of_mem_children` (the child relation strictly decreases cardinality, so it is acyclic),
  `children_disjoint` (distinct children are disjoint), `exists_child` (every member strictly
  inside `A` lies in some child of `A`).
* `sum_tree`: for any items `x` assigned to members `h x` (their *home*), the sum over items whose
  home lies inside `A` equals the sum over items whose home is `A` plus the same quantity at each
  child (the postorder recursion).
* `cutCap_eq_deg_sub`: `c(δS) = Σ_{v∈S} deg(v) − 2·c(E[S])`.
* `eHome a`: the minimal member containing both endpoints of `a`; `vHome v`: the minimal member
  containing `v`. `inside_eq_home` and `mem_iff_vHome`: `a ∈ E[A] ↔ eHome a ⊆ A` and
  `v ∈ A ↔ vHome v ⊆ A` for members `A`.
* `evalCut`: the value computed by the pass (degree sum minus twice the inside capacity, both
  accumulated over homes inside `A`); `evalCut_eq` shows it is `c(δA)` for every member;
  `evalCut_rec` gives the recursion at each member.
* `family_min_eq`: for the candidate family of Theorem 5.1 (shores oriented away from a vertex
  `r`), the minimum of `evalCut` over the laminar family equals the minimum candidate cut
  capacity.

The path-order approach (`Theorem_5_1b.lean`) already gives laminarity, so the cactus is not
needed for this correctness statement. The linear-time construction of the forest (interval
sorting) and its machine implementation are not addressed here.
-/

namespace ExactMinCut.Section05

open Finset Classical ExactMinCut.Graph

noncomputable section

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-! ### The forest structure of a laminar family -/

section Forest

variable {L : Finset (Finset V)}

/-- The children of `A`: members whose smallest strictly larger member is `A`. -/
def children (L : Finset (Finset V)) (A : Finset V) : Finset (Finset V) :=
  L.filter fun C => C ≠ univ ∧ pick (above L C) = A

lemma mem_children {A C : Finset V} :
    C ∈ children L A ↔ C ∈ L ∧ C ≠ univ ∧ pick (above L C) = A := by
  simp [children]

/-- A child is strictly inside its parent. -/
lemma ssubset_of_mem_children {A C : Finset V} (h : C ∈ children L A) : C ⊂ A := by
  obtain ⟨-, hCu, rfl⟩ := mem_children.1 h
  exact (mem_filter.1 (pick_spec (above_nonempty (L := L) hCu)).1).2

/-- The child relation strictly decreases cardinality, so it has no cycles. -/
lemma card_lt_of_mem_children {A C : Finset V} (h : C ∈ children L A) : C.card < A.card :=
  card_lt_card (ssubset_of_mem_children h)

lemma parent_mem_fam {A C : Finset V} (h : C ∈ children L A) : A ∈ fam L := by
  obtain ⟨-, hCu, rfl⟩ := mem_children.1 h
  exact above_subset C (pick_spec (above_nonempty (L := L) hCu)).1

variable (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty)
include hL hne

/-- Distinct children of the same member are disjoint. -/
lemma children_disjoint {A C C' : Finset V} (hC : C ∈ children L A) (hC' : C' ∈ children L A)
    (hCC' : C ≠ C') : Disjoint C C' := by
  have hCL := (mem_children.1 hC).1
  have hCL' := (mem_children.1 hC').1
  -- if `C ⊂ C'` then `C' ∈ above C`, so `A = pick (above C) ⊆ C' ⊂ A`
  have key : ∀ {D D' : Finset V}, D ∈ children L A → D' ∈ children L A → D ⊂ D' → False := by
    intro D D' hD hD' hss
    obtain ⟨hDL, hDu, hpD⟩ := mem_children.1 hD
    obtain ⟨x, hx⟩ := hne D hDL
    have hD'above : D' ∈ above L D :=
      mem_filter.2 ⟨mem_insert_of_mem (mem_children.1 hD').1, hss⟩
    have hsub := pick_subset hL (above_subset D) x
      (fun E hE => (mem_filter.1 hE).2.subset hx) (above_nonempty hDu) D' hD'above
    rw [hpD] at hsub
    exact (ssubset_of_mem_children hD').not_subset hsub
  rcases hL C hCL C' hCL' with h | h | h
  · exact absurd (key hC hC' (ssubset_of_subset_of_ne h hCC')) id
  · exact absurd (key hC' hC (ssubset_of_subset_of_ne h (Ne.symm hCC'))) id
  · exact h

/-- Every member strictly inside a member `A` lies inside some child of `A`. -/
lemma exists_child {A B : Finset V} (hA : A ∈ fam L) (hB : B ∈ fam L) (hBA : B ⊂ A) :
    ∃ C ∈ children L A, B ⊆ C := by
  have hBu : B ≠ univ := by rintro rfl; exact hBA.2 (subset_univ A)
  have hBL : B ∈ L := (mem_insert.1 hB).resolve_left hBu
  obtain ⟨x, hx⟩ := hne B hBL
  set t := (fam L).filter fun C => B ⊆ C ∧ C ⊂ A with ht
  have htne : t.Nonempty := ⟨B, mem_filter.2 ⟨hB, subset_refl _, hBA⟩⟩
  obtain ⟨C, hCt, hCmax⟩ := t.exists_max_image card htne
  obtain ⟨hCf, hBC, hCA⟩ := mem_filter.1 hCt
  have hCu : C ≠ univ := by rintro rfl; exact hCA.2 (subset_univ A)
  have hCL : C ∈ L := (mem_insert.1 hCf).resolve_left hCu
  refine ⟨C, mem_children.2 ⟨hCL, hCu, ?_⟩, hBC⟩
  -- the smallest member above `C` is `A`
  obtain ⟨hp, -⟩ := pick_spec (above_nonempty (L := L) hCu)
  have hAabove : A ∈ above L C := mem_filter.2 ⟨hA, hCA⟩
  have hPA := pick_subset hL (above_subset C) x
    (fun E hE => (mem_filter.1 hE).2.subset (hBC hx)) (above_nonempty hCu) A hAabove
  by_contra hne'
  have hPt : pick (above L C) ∈ t :=
    mem_filter.2 ⟨above_subset C hp, hBC.trans (mem_filter.1 hp).2.subset,
      ssubset_of_subset_of_ne hPA hne'⟩
  have := hCmax _ hPt
  have := card_lt_card (mem_filter.1 hp).2
  omega

/-- **The postorder recursion.** Items `x` with homes `h x` in the family: the sum over items whose
home lies inside a member `A` is the sum over items whose home is `A` plus the same quantity at
every child of `A`. -/
theorem sum_tree {X : Type*} [Fintype X] (h : X → Finset V) (hh : ∀ x, h x ∈ fam L)
    (f : X → ℝ) {A : Finset V} (hA : A ∈ fam L) :
    ∑ x ∈ univ.filter (fun x => h x ⊆ A), f x =
      ∑ x ∈ univ.filter (fun x => h x = A), f x +
        ∑ C ∈ children L A, ∑ x ∈ univ.filter (fun x => h x ⊆ C), f x := by
  have hsplit : univ.filter (fun x => h x ⊆ A) =
      univ.filter (fun x => h x = A) ∪
        (children L A).biUnion fun C => univ.filter (fun x => h x ⊆ C) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion]
    constructor
    · intro hx
      by_cases hxA : h x = A
      · exact Or.inl hxA
      · obtain ⟨C, hC, hxC⟩ :=
          exists_child hL hne hA (hh x) (ssubset_of_subset_of_ne hx hxA)
        exact Or.inr ⟨C, hC, hxC⟩
    · rintro (hx | ⟨C, hC, hxC⟩)
      · exact hx.le
      · exact hxC.trans (ssubset_of_mem_children hC).subset
  -- items with a home inside a child have a nonempty home
  have hhne : ∀ x C, C ∈ children L A → h x ⊆ C → (h x).Nonempty := by
    intro x C hC hxC
    have hxu : h x ≠ univ := by
      intro hu
      have hCu := (mem_children.1 hC).2.1
      exact hCu (eq_univ_of_forall fun y => hxC (hu ▸ mem_univ y))
    exact hne _ ((mem_insert.1 (hh x)).resolve_left hxu)
  rw [hsplit, sum_union, sum_biUnion]
  · intro C hC C' hC' hCC'
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_univ, true_and] at hx hx'
    obtain ⟨y, hy⟩ := hhne x C hC hx
    exact disjoint_left.1 (children_disjoint hL hne hC hC' hCC') (hx hy) (hx' hy)
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hx hx'
    obtain ⟨C, hC, hxC⟩ := hx'
    rw [hx] at hxC
    exact (ssubset_of_mem_children hC).not_subset hxC

end Forest

/-! ### Degrees and inside edges -/

/-- Weighted degree (loops counted twice). -/
def wdeg (G : Multigraph V α) (v : V) : ℝ :=
  ∑ a, G.cap a * ((if (G.ends a).1 = v then 1 else 0) + (if (G.ends a).2 = v then 1 else 0))

/-- Edges with both endpoints in `S`. -/
def insideE (G : Multigraph V α) (S : Finset V) : Finset α :=
  univ.filter fun a => (G.ends a).1 ∈ S ∧ (G.ends a).2 ∈ S

/-- **`c(δS) = Σ_{v∈S} deg(v) − 2·c(E[S])`.** -/
theorem cutCap_eq_deg_sub (G : Multigraph V α) (S : Finset V) :
    G.cutCap S = ∑ v ∈ S, wdeg G v - 2 * G.capOf (insideE G S) := by
  have h1 : ∑ v ∈ S, wdeg G v = ∑ a, G.cap a *
      ((if (G.ends a).1 ∈ S then 1 else 0) + (if (G.ends a).2 ∈ S then 1 else 0)) := by
    unfold wdeg
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, sum_add_distrib, sum_ite_eq, sum_ite_eq]
  rw [h1]
  simp only [Multigraph.cutCap, Multigraph.capOf, Multigraph.boundary, insideE]
  rw [sum_filter, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold Multigraph.Crosses
  by_cases h1 : (G.ends a).1 ∈ S <;> by_cases h2 : (G.ends a).2 ∈ S <;> simp [h1, h2]
  ring

/-! ### Homes of edges and vertices -/

section Homes

variable (L : Finset (Finset V)) (G : Multigraph V α)

/-- Members containing both endpoints of `a`. -/
def pairCont (a : α) : Finset (Finset V) :=
  (fam L).filter fun B => (G.ends a).1 ∈ B ∧ (G.ends a).2 ∈ B

/-- The home of an edge: the smallest member containing both endpoints. -/
def eHome (a : α) : Finset V := pick (pairCont L G a)

/-- The home of a vertex: the smallest member containing it. -/
def vHome (v : V) : Finset V := pick (containing L v)

variable {L G}

lemma pairCont_nonempty (a : α) : (pairCont L G a).Nonempty :=
  ⟨univ, mem_filter.2 ⟨univ_mem_fam, mem_univ _, mem_univ _⟩⟩

lemma eHome_mem (a : α) : eHome L G a ∈ fam L :=
  filter_subset _ _ (pick_spec (pairCont_nonempty (L := L) (G := G) a)).1

lemma vHome_mem (v : V) : vHome L v ∈ fam L :=
  containing_subset v (pick_spec (containing_nonempty (L := L) v)).1

lemma ends_mem_eHome (a : α) : (G.ends a).1 ∈ eHome L G a ∧ (G.ends a).2 ∈ eHome L G a :=
  (mem_filter.1 (pick_spec (pairCont_nonempty (L := L) (G := G) a)).1).2

lemma mem_vHome (v : V) : v ∈ vHome L v :=
  (mem_filter.1 (pick_spec (containing_nonempty (L := L) v)).1).2

variable (hL : Laminar L)
include hL

/-- An edge lies inside a member iff its home does. -/
lemma inside_iff_eHome {A : Finset V} (hA : A ∈ fam L) (a : α) :
    ((G.ends a).1 ∈ A ∧ (G.ends a).2 ∈ A) ↔ eHome L G a ⊆ A := by
  constructor
  · intro h
    exact pick_subset hL (filter_subset _ _) (G.ends a).1 (fun C hC => (mem_filter.1 hC).2.1)
      (pairCont_nonempty a) A (mem_filter.2 ⟨hA, h⟩)
  · intro h
    exact ⟨h (ends_mem_eHome a).1, h (ends_mem_eHome a).2⟩

/-- A vertex lies in a member iff its home does. -/
lemma mem_iff_vHome {A : Finset V} (hA : A ∈ fam L) (v : V) : v ∈ A ↔ vHome L v ⊆ A := by
  constructor
  · intro h
    exact pick_subset hL (containing_subset v) v (fun C hC => (mem_filter.1 hC).2)
      (containing_nonempty v) A (mem_filter.2 ⟨hA, h⟩)
  · intro h; exact h (mem_vHome v)

lemma insideE_eq {A : Finset V} (hA : A ∈ fam L) :
    insideE G A = univ.filter fun a => eHome L G a ⊆ A := by
  ext a; simp only [insideE, mem_filter, mem_univ, true_and]; exact inside_iff_eHome hL hA a

lemma shore_eq {A : Finset V} (hA : A ∈ fam L) :
    A = univ.filter fun v => vHome L v ⊆ A := by
  ext v; simp only [mem_filter, mem_univ, true_and]; exact mem_iff_vHome hL hA v

end Homes

/-! ### The value computed by the pass -/

/-- The value computed bottom-up at a member `A`: degree sum minus twice the inside capacity, both
accumulated over items whose home lies inside `A`. -/
def evalCut (L : Finset (Finset V)) (G : Multigraph V α) (A : Finset V) : ℝ :=
  ∑ v ∈ univ.filter (fun v => vHome L v ⊆ A), wdeg G v -
    2 * ∑ a ∈ univ.filter (fun a => eHome L G a ⊆ A), G.cap a

variable {L : Finset (Finset V)} (G : Multigraph V α)

/-- **The pass computes every member's cut capacity.** -/
theorem evalCut_eq (hL : Laminar L) {A : Finset V} (hA : A ∈ fam L) :
    evalCut L G A = G.cutCap A := by
  rw [cutCap_eq_deg_sub, evalCut, ← shore_eq hL hA, insideE_eq hL hA]
  rfl

/-- **The recursion at each member** (postorder): own vertex degrees and own edges plus the
children's accumulated quantities. -/
theorem evalCut_rec (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty) {A : Finset V} (hA : A ∈ fam L) :
    evalCut L G A =
      (∑ v ∈ univ.filter (fun v => vHome L v = A), wdeg G v +
          ∑ C ∈ children L A, ∑ v ∈ univ.filter (fun v => vHome L v ⊆ C), wdeg G v) -
        2 * (∑ a ∈ univ.filter (fun a => eHome L G a = A), G.cap a +
          ∑ C ∈ children L A, ∑ a ∈ univ.filter (fun a => eHome L G a ⊆ C), G.cap a) := by
  rw [evalCut, sum_tree hL hne (vHome L) vHome_mem (wdeg G) hA,
    sum_tree hL hne (eHome L G) eHome_mem G.cap hA]

/-- The minimum computed over a laminar family equals its minimum cut capacity. -/
theorem evalCut_min (hL : Laminar L) (h : L.Nonempty) :
    L.inf' h (evalCut L G) = L.inf' h G.cutCap :=
  inf'_congr h rfl fun _ hA => evalCut_eq G hL (mem_insert_of_mem hA)

/-! ### The candidate family of Theorem 5.1 -/

lemma awayFrom_nonempty {S : Finset V} (hS : Multigraph.IsCut S) (r : V) :
    (awayFrom r S).Nonempty := by
  unfold awayFrom
  split_ifs
  · obtain ⟨x, -, hx⟩ := Finset.exists_of_ssubset (ssubset_univ_iff.2 hS.2)
    exact ⟨x, mem_compl.2 hx⟩
  · exact hS.1

lemma cutCap_awayFrom (r : V) (S : Finset V) : G.cutCap (awayFrom r S) = G.cutCap S := by
  unfold awayFrom; split_ifs
  · exact G.cutCap_compl S
  · rfl

variable {T : RootedTree V} {samp : Finset α}

lemma family_ne {q : T.TEdge × T.TEdge} (hq : q ∈ family G T samp) : q.1 ≠ q.2 := by
  obtain ⟨s, h, x, y, hxy, hy, -, rfl⟩ := mem_family hq
  intro heq
  have := (clsSeq_spec G T samp s h.1 h.2).2.2 x y hxy hy
  simp only at heq
  rw [heq] at this
  exact lt_irrefl _ this

/-- The candidate shores, oriented away from `r`. -/
def candShores (G : Multigraph V α) (T : RootedTree V) (samp : Finset α) (r : V) :
    Finset (Finset V) :=
  ((family G T samp).image fun q => T.sub2 q.1 q.2).image (awayFrom r)

lemma candShores_nonempty_mem {r : V} : ∀ A ∈ candShores G T samp r, A.Nonempty := by
  intro A hA
  obtain ⟨S, hS, rfl⟩ := mem_image.1 hA
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hS
  exact awayFrom_nonempty (isCut_sub2 T (family_ne G hq)) r

/-- **Evaluation of the candidate family.** With the contraction `π` of the sample, the oriented
candidate shores form a laminar family of nonempty sets, the pass computes each one's cut
capacity, and the minimum of the computed values equals the minimum candidate cut capacity
`min_{(e,f)} c(δ(sub2 e f))`. -/
theorem family_min_eq {W : Type*} [Fintype W] [DecidableEq W] (π : V → W)
    (hsurj : Function.Surjective π) (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w) (r : V)
    (h : (family G T samp).Nonempty) :
    Laminar (candShores G T samp r) ∧ (∀ A ∈ candShores G T samp r, A.Nonempty) ∧
      (∀ A ∈ candShores G T samp r, evalCut (candShores G T samp r) G A = G.cutCap A) ∧
      (candShores G T samp r).inf' (by unfold candShores; exact (h.image _).image _)
          (evalCut (candShores G T samp r) G) =
        (family G T samp).inf' h fun q => G.cutCap (T.sub2 q.1 q.2) := by
  have hL : Laminar (candShores G T samp r) := family_laminar π hsurj hπ r
  refine ⟨hL, candShores_nonempty_mem G, fun A hA => evalCut_eq G hL (mem_insert_of_mem hA), ?_⟩
  rw [evalCut_min G hL]
  unfold candShores
  rw [inf'_image, inf'_image]
  exact inf'_congr _ rfl fun q _ => cutCap_awayFrom G r _

end

end ExactMinCut.Section05

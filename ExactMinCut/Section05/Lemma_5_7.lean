import Mathlib
import ExactMinCut.Graph.LCA

/-!
# Lemma 5.7: evaluating a laminar family of cuts with one hierarchy

Paper reference: §5.4, Lemma 5.7 and the end of the proof of Lemma 5.6.

"Two cuts are noncrossing if one of the four intersections of their two shores is empty.
Equivalently, orienting both cuts away from one fixed vertex makes their selected shores nested or
disjoint." (`nested_or_disjoint_awayFrom`).

"Construct a hierarchy `H` with one universal root, one node per shore, and one leaf per original
vertex. The descendant vertex leaves of a shore node are exactly that shore. … For each original
edge, add its capacity at both endpoint leaves and subtract twice its capacity at their least common
ancestor. A postorder sum then gives each shore's boundary capacity."

**Formalized here (the mathematical content).** For any laminar family `L` of nonempty vertex sets:

* `hierarchy L`: the rooted tree on `Finset V ⊕ V` whose shore nodes are `inl A` (`A ∈ L`), whose
  root is `inl univ`, whose leaves are `inr v`; the parent of a shore is the smallest strictly
  larger shore (or the root), the parent of a leaf the smallest shore containing it
  (`parent_shore`, `parent_leaf`);
* `anc_leaf_iff`: the descendant leaves of `inl A` are exactly `A`;
* `lemma_5_7`: the subtree sum of the endpoint/LCA charges at `inl A` equals `c(δ_G(A))`, for every
  `A ∈ L` simultaneously.

The interval-sorting construction of `H` in `O(m + n + q)` time (preorder intervals, three stable
bucket-sort passes, the enclosing-record stack) is a machine-level obligation.
-/

namespace ExactMinCut.Section05

open Finset Classical ExactMinCut.Graph

noncomputable section

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-! ### Noncrossing cuts and laminarity -/

/-- Two cuts are noncrossing if one of the four intersections of their shores is empty. -/
def Noncrossing (S T : Finset V) : Prop :=
  (∀ x, ¬(x ∈ S ∧ x ∈ T)) ∨ (∀ x, ¬(x ∈ S ∧ x ∉ T)) ∨ (∀ x, ¬(x ∉ S ∧ x ∈ T)) ∨
    (∀ x, ¬(x ∉ S ∧ x ∉ T))

lemma Noncrossing.compl_left {S T : Finset V} (h : Noncrossing S T) : Noncrossing Sᶜ T := by
  unfold Noncrossing at *
  simp only [mem_compl, not_not]
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma Noncrossing.compl_right {S T : Finset V} (h : Noncrossing S T) : Noncrossing S Tᶜ := by
  unfold Noncrossing at *
  simp only [mem_compl, not_not]
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The shore avoiding `r`. -/
def awayFrom (r : V) (S : Finset V) : Finset V := if r ∈ S then Sᶜ else S

lemma notMem_awayFrom (r : V) (S : Finset V) : r ∉ awayFrom r S := by
  unfold awayFrom; split_ifs with h
  · simpa using h
  · exact h

lemma Noncrossing.awayFrom {S T : Finset V} (h : Noncrossing S T) (r : V) :
    Noncrossing (awayFrom r S) (awayFrom r T) := by
  unfold Section05.awayFrom
  split_ifs
  · exact h.compl_left.compl_right
  · exact h.compl_left
  · exact h.compl_right
  · exact h

/-- **Noncrossing shores avoiding one vertex are nested or disjoint.** -/
theorem nested_or_disjoint_awayFrom {S T : Finset V} (h : Noncrossing S T) (r : V) :
    awayFrom r S ⊆ awayFrom r T ∨ awayFrom r T ⊆ awayFrom r S ∨
      Disjoint (awayFrom r S) (awayFrom r T) := by
  have hA := notMem_awayFrom r S
  have hB := notMem_awayFrom r T
  rcases h.awayFrom r with h | h | h | h
  · exact Or.inr (Or.inr (disjoint_left.2 fun x hx hx' => h x ⟨hx, hx'⟩))
  · exact Or.inl fun x hx => by by_contra hx'; exact h x ⟨hx, hx'⟩
  · exact Or.inr (Or.inl fun x hx => by by_contra hx'; exact h x ⟨hx', hx⟩)
  · exact absurd ⟨hA, hB⟩ (h r)

/-- A laminar family. -/
def Laminar (L : Finset (Finset V)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- Pairwise noncrossing cuts give a laminar family of shores avoiding `r` (Lemma 5.6). -/
theorem laminar_awayFrom (C : Finset (Finset V)) (hC : ∀ S ∈ C, ∀ T ∈ C, Noncrossing S T)
    (r : V) : Laminar (C.image (awayFrom r)) := by
  intro A hA B hB
  obtain ⟨S, hS, rfl⟩ := mem_image.1 hA
  obtain ⟨T, hT, rfl⟩ := mem_image.1 hB
  exact nested_or_disjoint_awayFrom (hC S hS T hT) r

/-! ### The hierarchy of a laminar family -/

variable (L : Finset (Finset V))

/-- The family with the universal set added. -/
def fam : Finset (Finset V) := insert univ L

/-- Members strictly containing `A`. -/
def above (A : Finset V) : Finset (Finset V) := (fam L).filter (A ⊂ ·)

/-- Members containing `v`. -/
def containing (v : V) : Finset (Finset V) := (fam L).filter (v ∈ ·)

/-- A member of minimum cardinality (or `univ` for the empty family). -/
def pick (s : Finset (Finset V)) : Finset V :=
  if h : s.Nonempty then (s.exists_min_image card h).choose else univ

lemma pick_spec {s : Finset (Finset V)} (h : s.Nonempty) :
    pick s ∈ s ∧ ∀ C ∈ s, (pick s).card ≤ C.card := by
  unfold pick; rw [dite_eq_left h]
  exact (s.exists_min_image card h).choose_spec

variable {L}

lemma laminar_fam (hL : Laminar L) : Laminar (fam L) := by
  intro A hA B hB
  rcases mem_insert.1 hA with rfl | hA
  · exact Or.inr (Or.inl (subset_univ _))
  rcases mem_insert.1 hB with rfl | hB
  · exact Or.inl (subset_univ _)
  exact hL A hA B hB

/-- In a laminar family, the minimum-cardinality member of a set of members sharing a point is
contained in all of them. -/
lemma pick_subset (hL : Laminar L) {s : Finset (Finset V)} (hs : s ⊆ fam L) (x : V)
    (hx : ∀ C ∈ s, x ∈ C) (hne : s.Nonempty) : ∀ C ∈ s, pick s ⊆ C := by
  obtain ⟨hp, hmin⟩ := pick_spec hne
  intro C hC
  rcases laminar_fam hL _ (hs hp) _ (hs hC) with h | h | h
  · exact h
  · by_cases hEq : C = pick s
    · rw [hEq]
    · have := card_lt_card (ssubset_of_subset_of_ne h hEq)
      have := hmin C hC
      omega
  · exact absurd (hx C hC) (disjoint_left.1 h (hx _ hp))

lemma univ_mem_fam : (univ : Finset V) ∈ fam L := mem_insert_self _ _

lemma above_univ : above L (univ : Finset V) = ∅ := by
  ext C; simp [above, not_ssubset_of_subset (subset_univ C)]

lemma above_nonempty {A : Finset V} (hA : A ≠ univ) : (above L A).Nonempty :=
  ⟨univ, mem_filter.2 ⟨univ_mem_fam, ssubset_univ_iff.2 hA⟩⟩

lemma containing_nonempty (v : V) : (containing L v).Nonempty :=
  ⟨univ, mem_filter.2 ⟨univ_mem_fam, mem_univ v⟩⟩

lemma above_subset (A : Finset V) : above L A ⊆ fam L := filter_subset _ _
lemma containing_subset (v : V) : containing L v ⊆ fam L := filter_subset _ _

/-- Members above a nonempty member `A ≠ univ` are the smallest one and those above it. -/
lemma above_eq_insert (hL : Laminar L) {A : Finset V} (hAne : A.Nonempty) (hA : A ≠ univ) :
    above L A = insert (pick (above L A)) (above L (pick (above L A))) ∧
      pick (above L A) ∉ above L (pick (above L A)) := by
  set B := pick (above L A)
  obtain ⟨hB, -⟩ := pick_spec (above_nonempty (L := L) hA)
  obtain ⟨x, hx⟩ := hAne
  have hsub := pick_subset hL (above_subset A) x
    (fun C hC => (mem_filter.1 hC).2.subset hx) (above_nonempty hA)
  have hAB : A ⊂ B := (mem_filter.1 hB).2
  refine ⟨?_, fun h => (mem_filter.1 h).2.ne rfl⟩
  ext C
  constructor
  · intro hC
    by_cases hCB : C = B
    · rw [hCB]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.2 ⟨(mem_filter.1 hC).1,
        ssubset_of_subset_of_ne (hsub C hC) (Ne.symm hCB)⟩)
  · intro hC
    rcases mem_insert.1 hC with rfl | hC
    · exact hB
    · exact mem_filter.2 ⟨(mem_filter.1 hC).1, hAB.trans (mem_filter.1 hC).2⟩

/-- Members containing `v` are the smallest one and those above it. -/
lemma containing_eq_insert (hL : Laminar L) (v : V) :
    containing L v = insert (pick (containing L v)) (above L (pick (containing L v))) ∧
      pick (containing L v) ∉ above L (pick (containing L v)) := by
  set B := pick (containing L v)
  obtain ⟨hB, -⟩ := pick_spec (containing_nonempty (L := L) v)
  have hsub := pick_subset hL (containing_subset v) v
    (fun C hC => (mem_filter.1 hC).2) (containing_nonempty v)
  have hvB : v ∈ B := (mem_filter.1 hB).2
  refine ⟨?_, fun h => (mem_filter.1 h).2.ne rfl⟩
  ext C
  constructor
  · intro hC
    by_cases hCB : C = B
    · rw [hCB]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.2 ⟨(mem_filter.1 hC).1,
        ssubset_of_subset_of_ne (hsub C hC) (Ne.symm hCB)⟩)
  · intro hC
    rcases mem_insert.1 hC with rfl | hC
    · exact hB
    · exact mem_filter.2 ⟨(mem_filter.1 hC).1, (mem_filter.1 hC).2.subset hvB⟩

variable (L)

/-- Parent pointers of the hierarchy. -/
def hParent : Finset V ⊕ V → Finset V ⊕ V
  | .inl A => if A ∈ fam L ∧ A ≠ univ then .inl (pick (above L A)) else .inl univ
  | .inr v => .inl (pick (containing L v))

/-- Depths of the hierarchy. -/
def hDepth : Finset V ⊕ V → ℕ
  | .inl A => if A ∈ fam L then (above L A).card else 1
  | .inr v => (containing L v).card

/-- **The hierarchy `H`** of a laminar family of nonempty sets. -/
def hierarchy (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty) : RootedTree (Finset V ⊕ V) where
  root := .inl univ
  parent := hParent L
  depth := hDepth L
  parent_root := by simp [hParent]
  depth_parent := by
    rintro (A | v) hx
    · have hAu : A ≠ univ := fun h => hx (by rw [h])
      by_cases hA : A ∈ fam L
      · have hAL : A ∈ L := (mem_insert.1 hA).resolve_left hAu
        obtain ⟨h1, h2⟩ := above_eq_insert hL (hne A hAL) hAu
        have hB : pick (above L A) ∈ fam L :=
          above_subset A (pick_spec (above_nonempty (L := L) hAu)).1
        have hc := congrArg card h1
        rw [card_insert_of_notMem h2] at hc
        simp only [hParent, hDepth, hA, hB, ne_eq, hAu, not_false_eq_true, and_self,
          ite_true]
        omega
      · simp only [hParent, hDepth, hA, false_and, ite_false, univ_mem_fam, ite_true,
          above_univ, card_empty]
    · obtain ⟨h1, h2⟩ := containing_eq_insert hL v
      have hB : pick (containing L v) ∈ fam L :=
        containing_subset v (pick_spec (containing_nonempty (L := L) v)).1
      have hc := congrArg card h1
      rw [card_insert_of_notMem h2] at hc
      simp only [hParent, hDepth, hB, ite_true]
      omega

variable {L}

section
variable (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty)

/-- The parent of a shore node is the smallest strictly larger member. -/
theorem parent_shore {A : Finset V} (hA : A ∈ L) (hAu : A ≠ univ) :
    (hierarchy L hL hne).parent (.inl A) = .inl (pick (above L A)) := by
  have hA' : A ∈ fam L := mem_insert_of_mem hA
  simp [hierarchy, hParent, hA', hAu]

/-- The parent of a leaf is the smallest member containing it. -/
theorem parent_leaf (v : V) :
    (hierarchy L hL hne).parent (.inr v) = .inl (pick (containing L v)) := rfl

/-- Ancestors of a leaf are shore nodes of members containing it. -/
lemma iterate_leaf (v : V) (k : ℕ) :
    (hierarchy L hL hne).parent^[k] (.inr v) = .inr v ∨
      ∃ B ∈ fam L, v ∈ B ∧ (hierarchy L hL hne).parent^[k] (.inr v) = .inl B := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | ⟨B, hB, hvB, h⟩
    · rw [h]
      obtain ⟨hp, -⟩ := pick_spec (containing_nonempty (L := L) v)
      exact Or.inr ⟨_, containing_subset v hp, (mem_filter.1 hp).2, rfl⟩
    · rw [h]
      by_cases hBu : B = univ
      · subst hBu
        exact Or.inr ⟨univ, univ_mem_fam, mem_univ v,
          (hierarchy L hL hne).parent_root⟩
      · have hBL : B ∈ L := (mem_insert.1 hB).resolve_left hBu
        rw [parent_shore hL hne hBL hBu]
        obtain ⟨hp, -⟩ := pick_spec (above_nonempty (L := L) hBu)
        exact Or.inr ⟨_, above_subset B hp, (mem_filter.1 hp).2.subset hvB, rfl⟩

/-- A shore node reaches every larger member. -/
lemma anc_shore (n : ℕ) : ∀ B ∈ fam L, (above L B).card = n → ∀ A ∈ fam L, B ⊆ A →
    (hierarchy L hL hne).Anc (.inl B) (.inl A) := by
  induction n with
  | zero =>
    intro B _ hcard A _ hBA
    have hBu : B = univ := by
      by_contra h
      have := card_pos.2 (above_nonempty (L := L) h); omega
    have : A = univ := eq_univ_of_forall fun x => hBA (hBu ▸ mem_univ x)
    rw [hBu, this]; exact RootedTree.anc_refl _ _
  | succ n ih =>
    intro B hB hcard A hA hBA
    have hBu : B ≠ univ := by rintro rfl; rw [above_univ, card_empty] at hcard; omega
    have hBL : B ∈ L := (mem_insert.1 hB).resolve_left hBu
    by_cases hAB : A = B
    · rw [hAB]; exact RootedTree.anc_refl _ _
    obtain ⟨h1, h2⟩ := above_eq_insert hL (hne B hBL) hBu
    obtain ⟨hp, -⟩ := pick_spec (above_nonempty (L := L) hBu)
    obtain ⟨x, hx⟩ := hne B hBL
    have hAabove : A ∈ above L B :=
      mem_filter.2 ⟨hA, ssubset_of_subset_of_ne hBA (Ne.symm hAB)⟩
    have hsub := pick_subset hL (above_subset B) x
      (fun C hC => (mem_filter.1 hC).2.subset hx) (above_nonempty hBu) A hAabove
    have hcard' : (above L (pick (above L B))).card = n := by
      rw [h1, card_insert_of_notMem h2] at hcard; omega
    have := ih _ (above_subset B hp) hcard' A hA hsub
    refine RootedTree.anc_trans _ ?_ this
    rw [← parent_shore hL hne hBL hBu]
    exact RootedTree.anc_parent _ _

/-- **The descendant leaves of a shore node are exactly that shore.** -/
theorem anc_leaf_iff {A : Finset V} (hA : A ∈ fam L) (v : V) :
    (hierarchy L hL hne).Anc (.inr v) (.inl A) ↔ v ∈ A := by
  constructor
  · rintro ⟨k, hk⟩
    rcases iterate_leaf hL hne v k with h | ⟨B, -, hvB, h⟩
    · rw [h] at hk; cases hk
    · rw [h] at hk; cases hk; exact hvB
  · intro hv
    obtain ⟨hp, -⟩ := pick_spec (containing_nonempty (L := L) v)
    have hsub := pick_subset hL (containing_subset v) v (fun C hC => (mem_filter.1 hC).2)
      (containing_nonempty v) A (mem_filter.2 ⟨hA, hv⟩)
    have := anc_shore hL hne _ _ (containing_subset v hp) rfl A hA hsub
    exact RootedTree.anc_trans _ (RootedTree.anc_parent _ (Sum.inr v : Finset V ⊕ V)) this

end

/-- **Lemma 5.7 (evaluation identity).** For a laminar family `L` of nonempty shores, the
hierarchy `H` has, at every shore node, a subtree sum of endpoint/LCA charges equal to the shore's
boundary capacity in `G` (`G` is placed on the leaves of `H`). -/
theorem lemma_5_7 (G : Multigraph V α) (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty) :
    ∀ A ∈ L, ∑ y ∈ (hierarchy L hL hne).sub (.inl A),
        charge (G.quotient Sum.inr) (hierarchy L hL hne) y = G.cutCap A := by
  intro A hA
  rw [subtree_charge_eq, Multigraph.cutCap_quotient]
  congr 1
  ext v
  simp only [RootedTree.sub, mem_filter, mem_univ, true_and]
  exact anc_leaf_iff hL hne (mem_insert_of_mem hA) v

end

end ExactMinCut.Section05

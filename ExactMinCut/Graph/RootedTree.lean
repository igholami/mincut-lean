import Mathlib

/-!
# Rooted trees given by parent pointers

Paper reference: §5 ("Root `T` arbitrarily … `P(a)` is the endpoint path of `a` in `T`"), and the
preorder/subtree vocabulary of §5.4.

A rooted tree on `V` is a parent map with a depth function that strictly decreases towards the
root. Tree edges are the non-root vertices `v` (the edge `v — parent v`). The ancestor-or-self
relation `Anc x y` ("`y` lies on the root path of `x`") is a partial order whose up-sets are
chains; these are the only facts about trees used by the path system of §5.1.
-/

namespace ExactMinCut.Graph

/-- A rooted tree on `V` by parent pointers. -/
structure RootedTree (V : Type*) where
  root : V
  parent : V → V
  depth : V → ℕ
  parent_root : parent root = root
  depth_parent : ∀ v, v ≠ root → depth (parent v) + 1 = depth v

namespace RootedTree

variable {V : Type*} (T : RootedTree V)

/-- `T.Anc x y`: `y` is `x` or an ancestor of `x`. -/
def Anc (x y : V) : Prop := ∃ k, T.parent^[k] x = y

lemma anc_refl (x : V) : T.Anc x x := ⟨0, rfl⟩

lemma anc_parent (x : V) : T.Anc x (T.parent x) := ⟨1, rfl⟩

lemma anc_trans {x y z : V} : T.Anc x y → T.Anc y z → T.Anc x z := by
  rintro ⟨k, rfl⟩ ⟨l, rfl⟩
  exact ⟨l + k, by rw [Function.iterate_add_apply]⟩

lemma iterate_root (k : ℕ) : T.parent^[k] T.root = T.root :=
  Function.iterate_fixed T.parent_root k

lemma depth_parent_le (x : V) : T.depth (T.parent x) ≤ T.depth x := by
  by_cases h : x = T.root
  · subst h; rw [T.parent_root]
  · have := T.depth_parent x h; omega

lemma depth_iterate_le (k : ℕ) (x : V) : T.depth (T.parent^[k] x) ≤ T.depth x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (T.depth_parent_le x)

lemma eq_root_of_iterate {x : V} {k : ℕ} (hk : 0 < k) (h : T.parent^[k] x = x) : x = T.root := by
  by_contra hx
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := T.depth_parent x hx
  have h2 := T.depth_iterate_le j (T.parent x)
  rw [← Function.iterate_succ_apply, h] at h2
  omega

lemma anc_antisymm {x y : V} : T.Anc x y → T.Anc y x → x = y := by
  rintro ⟨k, rfl⟩ ⟨l, hl⟩
  rw [← Function.iterate_add_apply] at hl
  rcases Nat.eq_zero_or_pos (l + k) with h | h
  · have : k = 0 := by omega
    subst this; rfl
  · have hr := T.eq_root_of_iterate h hl
    rw [hr, T.iterate_root]

/-- The ancestors of a vertex form a chain. -/
lemma anc_chain {x y z : V} : T.Anc x y → T.Anc x z → T.Anc y z ∨ T.Anc z y := by
  rintro ⟨i, rfl⟩ ⟨j, rfl⟩
  rcases le_total i j with h | h
  · left; exact ⟨j - i, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
  · right; exact ⟨i - j, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩

lemma eq_root_of_depth_zero {x : V} (h : T.depth x = 0) : x = T.root := by
  by_contra hx
  have := T.depth_parent x hx
  omega

/-- Every vertex reaches the root after `depth` steps. -/
lemma iterate_depth (x : V) : T.parent^[T.depth x] x = T.root := by
  suffices ∀ n x, T.depth x = n → T.parent^[n] x = T.root from this _ x rfl
  intro n
  induction n with
  | zero => intro x hx; exact T.eq_root_of_depth_zero hx
  | succ n ih =>
    intro x hx
    by_cases hr : x = T.root
    · subst hr; exact T.iterate_root _
    · rw [Function.iterate_succ_apply]
      apply ih
      have := T.depth_parent x hr
      omega

lemma anc_root (x : V) : T.Anc x T.root := ⟨_, T.iterate_depth x⟩

lemma eq_root_of_anc_root {y : V} (h : T.Anc T.root y) : y = T.root := by
  obtain ⟨k, rfl⟩ := h; exact T.iterate_root k

/-- The ancestors of a non-root vertex are itself and the ancestors of its parent. -/
lemma anc_iff_of_ne_root {x : V} (y : V) : T.Anc x y ↔ y = x ∨ T.Anc (T.parent x) y := by
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => left; rfl
    | succ k => right; exact ⟨k, by rw [Function.iterate_succ_apply]⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact T.anc_refl _
    · exact ⟨k + 1, by rw [Function.iterate_succ_apply]⟩

lemma not_anc_parent_self {x : V} (hx : x ≠ T.root) : ¬ T.Anc (T.parent x) x := by
  intro h
  have := T.anc_antisymm (T.anc_parent x) h
  exact hx (T.eq_root_of_iterate (k := 1) one_pos this.symm)

end RootedTree

end ExactMinCut.Graph

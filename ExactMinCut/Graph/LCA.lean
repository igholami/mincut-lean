import Mathlib
import ExactMinCut.Graph.TreePathSystem

/-!
# Least common ancestors and the endpoint/ancestor charging identity

Paper reference: §5.1 ("For each original edge, add its capacity at both endpoints and subtract
twice its capacity at their least common ancestor. A postorder sum gives the capacity of each
one-respecting cut at the child endpoint of its tree edge.") and the same device in §5.4 for the
hierarchy `H`.

* `lca u w`: the deepest common ancestor (`lca_spec`: it is a common ancestor and every common
  ancestor is an ancestor of it).
* `charge`: the vertex weights `c(a)` at both endpoints and `-2c(a)` at the least common ancestor.
* `subtree_charge_eq`: the subtree sum of the weights below `x` is the capacity of the edges with
  exactly one endpoint below `x`, i.e. `c(δ_G(T_x))`. For a tree edge `e` this is `A(e)`
  (`subtree_charge_eq_A`).
-/

namespace ExactMinCut.Graph

open Finset Classical

noncomputable section

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

namespace RootedTree

variable (T : RootedTree V)

lemma depth_lt_of_anc {x y : V} (h : T.Anc x y) (hne : x ≠ y) : T.depth y < T.depth x := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => exact absurd rfl hne
  | succ k =>
    have hx : x ≠ T.root := by rintro rfl; exact hne (T.iterate_root _).symm
    have h1 := T.depth_parent x hx
    have h2 := T.depth_iterate_le k (T.parent x)
    rw [Function.iterate_succ_apply]
    omega

/-- Common ancestors of `u` and `w`. -/
def commonAnc (u w : V) : Finset V := univ.filter fun y => T.Anc u y ∧ T.Anc w y

lemma commonAnc_nonempty (u w : V) : (T.commonAnc u w).Nonempty :=
  ⟨T.root, by simp [commonAnc, T.anc_root]⟩

/-- The least common ancestor: a common ancestor of maximum depth. -/
def lca (u w : V) : V :=
  ((T.commonAnc u w).exists_max_image T.depth (T.commonAnc_nonempty u w)).choose

lemma lca_mem (u w : V) : T.lca u w ∈ T.commonAnc u w :=
  ((T.commonAnc u w).exists_max_image T.depth (T.commonAnc_nonempty u w)).choose_spec.1

/-- `lca u w` is a common ancestor, and every common ancestor is an ancestor of it. -/
theorem lca_spec (u w : V) :
    T.Anc u (T.lca u w) ∧ T.Anc w (T.lca u w) ∧
      ∀ y, T.Anc u y → T.Anc w y → T.Anc (T.lca u w) y := by
  have hm := T.lca_mem u w
  simp only [commonAnc, mem_filter, mem_univ, true_and] at hm
  refine ⟨hm.1, hm.2, fun y hu hw => ?_⟩
  have hmax := ((T.commonAnc u w).exists_max_image T.depth (T.commonAnc_nonempty u w)).choose_spec.2
  have hy : y ∈ T.commonAnc u w := by simp [commonAnc, hu, hw]
  have hdep : T.depth y ≤ T.depth (T.lca u w) := hmax y hy
  rcases T.anc_chain hm.1 hu with h | h
  · exact h
  · by_cases hne : y = T.lca u w
    · rw [hne]; exact T.anc_refl _
    · have := T.depth_lt_of_anc h hne; omega

/-- The least common ancestor lies below `x` iff both vertices do. -/
lemma lca_anc_iff (u w x : V) : T.Anc (T.lca u w) x ↔ T.Anc u x ∧ T.Anc w x := by
  obtain ⟨hu, hw, hle⟩ := T.lca_spec u w
  constructor
  · intro h; exact ⟨T.anc_trans hu h, T.anc_trans hw h⟩
  · rintro ⟨h1, h2⟩; exact hle x h1 h2

end RootedTree

variable (G : Multigraph V α) (T : RootedTree V)

/-- The vertex weights of §5.1: `c(a)` at each endpoint, `-2 c(a)` at the least common ancestor. -/
def charge (y : V) : ℝ :=
  ∑ a, G.cap a * ((if (G.ends a).1 = y then 1 else 0) + (if (G.ends a).2 = y then 1 else 0) -
    2 * (if T.lca (G.ends a).1 (G.ends a).2 = y then 1 else 0))

lemma sum_indicator_sub (S : Finset V) (z : V) :
    ∑ y ∈ S, (if z = y then (1 : ℝ) else 0) = if z ∈ S then 1 else 0 := by
  rw [Finset.sum_ite_eq]

/-- **Postorder-sum identity.** The sum of `charge` over the subtree below `x` is the capacity of
the edges with exactly one endpoint below `x`. -/
theorem subtree_charge_eq (x : V) :
    ∑ y ∈ T.sub x, charge G T y = G.cutCap (T.sub x) := by
  unfold charge
  rw [Finset.sum_comm]
  simp only [Multigraph.cutCap, Multigraph.capOf, Multigraph.boundary]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_indicator_sub]
  have hl := T.lca_anc_iff (G.ends a).1 (G.ends a).2 x
  simp only [RootedTree.sub, mem_filter, mem_univ, true_and, Multigraph.Crosses, ne_eq,
    eq_iff_iff]
  by_cases h1 : T.Anc (G.ends a).1 x <;> by_cases h2 : T.Anc (G.ends a).2 x <;>
    simp [h1, h2, hl]
  all_goals norm_num

/-- The one-respecting capacities are the subtree sums of `charge` (§5.1). -/
theorem subtree_charge_eq_A (e : T.TEdge) :
    ∑ y ∈ T.sub e, charge G T y = (treePathSystem G T).A e := by
  rw [subtree_charge_eq, A_eq_cutCap]

end

end ExactMinCut.Graph

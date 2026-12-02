import Mathlib

/-!
# One- and two-respecting capacities (Section 5.1, equation (1))

Paper reference: Section 5.1, definitions of `P(a)`, `F_e`, `A(e)`, `I(e,f)`, `D(e,f)`, `μ`, `λ₂`.

We work with an abstract *path system*: a finite set `orig` of original edges, a capacity
`c : α → ℝ` that is nonnegative, and for each original edge `a` the set `path a` of tree edges on
its endpoint path in `T`. The connecting-path structure of a tree enters only through the two
properties recorded in `PathSystem` (`between_sub` and `len_lt_*`); they are proved for concrete
rooted trees in `ExactMinCut/Graph/TreePathSystem.lean`.

* `F e = {a ∈ orig | e ∈ path a}` is the original boundary of the one-respecting cut of `e`.
* `A e = c(F e)`, `I e f = c(F e ∩ F f)`, `D e f = A e + A f - 2 I e f` (equation (1)).

The identity `D e f = c(F e ∆ F f)` (the paper's justification of (1)) is `D_eq_symmDiff`.
-/

namespace ExactMinCut.Section05

open Finset

variable {α E : Type*} [DecidableEq α] [DecidableEq E]

/-- An abstract system of tree paths of original edges, with the interior and length of the
connecting path of each pair of tree edges. -/
structure PathSystem (α E : Type*) [DecidableEq α] [DecidableEq E] where
  /-- the original edges -/
  orig : Finset α
  /-- capacities -/
  c : α → ℝ
  c_nonneg : ∀ a, 0 ≤ c a
  /-- the tree edges on the endpoint path of an original edge -/
  path : α → Finset E
  /-- the tree edges strictly between `e` and `f` on their connecting path -/
  between : E → E → Finset E
  /-- the number of tree edges of the connecting path of `e` and `f` -/
  len : E → E → ℕ
  /-- an original path containing both `e` and `f` contains every interior edge -/
  between_sub : ∀ e f g, g ∈ between e f → ∀ a, e ∈ path a → f ∈ path a → g ∈ path a
  /-- interior edges are distinct from the endpoints -/
  between_ne_left : ∀ e f g, g ∈ between e f → g ≠ e
  between_ne_right : ∀ e f g, g ∈ between e f → g ≠ f
  /-- replacing an endpoint by an interior edge shortens the connecting path -/
  len_lt_left : ∀ e f g, g ∈ between e f → len e g < len e f
  len_lt_right : ∀ e f g, g ∈ between e f → len g f < len e f

namespace PathSystem

variable (P : PathSystem α E)

/-- `F_e`: original edges whose tree path contains `e`. -/
def F (e : E) : Finset α := P.orig.filter fun a => e ∈ P.path a

/-- `A(e)`: the capacity of the one-respecting cut of `e`. -/
noncomputable def A (e : E) : ℝ := ∑ a ∈ P.F e, P.c a

/-- `I(e,f)`: the capacity of `F_e ∩ F_f`. -/
noncomputable def I (e f : E) : ℝ := ∑ a ∈ P.F e ∩ P.F f, P.c a

/-- `D(e,f) = A(e) + A(f) - 2 I(e,f)`, equation (1). -/
noncomputable def D (e f : E) : ℝ := P.A e + P.A f - 2 * P.I e f

lemma A_nonneg (e : E) : 0 ≤ P.A e := sum_nonneg fun a _ => P.c_nonneg a

lemma I_nonneg (e f : E) : 0 ≤ P.I e f := sum_nonneg fun a _ => P.c_nonneg a

lemma I_comm (e f : E) : P.I e f = P.I f e := by simp [I, inter_comm]

lemma D_comm (e f : E) : P.D e f = P.D f e := by simp only [D, I_comm]; ring

/-- Equation (1): `D(e,f)` is the capacity of the symmetric difference `F_e ∆ F_f`, which is the
original edge boundary of the cut whose tree boundary is `{e, f}`. -/
lemma D_eq_symmDiff (e f : E) :
    P.D e f = ∑ a ∈ (P.F e \ P.F f) ∪ (P.F f \ P.F e), P.c a := by
  have hdisj : Disjoint (P.F e \ P.F f) (P.F f \ P.F e) := by
    rw [Finset.disjoint_left]; intro a ha hb; simp_all
  rw [sum_union hdisj]
  have h1 : P.A e = ∑ a ∈ P.F e \ P.F f, P.c a + ∑ a ∈ P.F e ∩ P.F f, P.c a := by
    rw [A, ← sum_sdiff (inter_subset_left (s₁ := P.F e) (s₂ := P.F f))]
    rw [sdiff_inter_self_left]
  have h2 : P.A f = ∑ a ∈ P.F f \ P.F e, P.c a + ∑ a ∈ P.F e ∩ P.F f, P.c a := by
    rw [A, inter_comm, ← sum_sdiff (inter_subset_left (s₁ := P.F f) (s₂ := P.F e))]
    rw [sdiff_inter_self_left]
  simp only [D, I]; rw [h1, h2]; ring

/-- Monotonicity of `I` along interior edges: `F_e ∩ F_f ⊆ F_e ∩ F_g` for interior `g`. -/
lemma I_le_of_between_left {e f g : E} (hg : g ∈ P.between e f) : P.I e f ≤ P.I e g := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    simp only [F, mem_inter, mem_filter] at ha ⊢
    exact ⟨ha.1, ha.1.1, P.between_sub e f g hg a ha.1.2 ha.2.2⟩
  · intro a _ _; exact P.c_nonneg a

lemma I_le_of_between_right {e f g : E} (hg : g ∈ P.between e f) : P.I e f ≤ P.I g f := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    simp only [F, mem_inter, mem_filter] at ha ⊢
    exact ⟨⟨ha.1.1, P.between_sub e f g hg a ha.1.2 ha.2.2⟩, ha.2⟩
  · intro a _ _; exact P.c_nonneg a

end PathSystem

end ExactMinCut.Section05

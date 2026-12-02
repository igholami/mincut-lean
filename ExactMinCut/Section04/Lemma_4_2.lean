import Mathlib

/-!
# Lemma 4.2 (static weighted sampling) — the sampling law and the tree height

Paper reference: §4.1, Lemma 4.2: "Place the positive weights at the leaves of a balanced binary
tree, and store the sum below each node. Starting at the root, choose a child with probability
equal to its sum divided by the parent's sum, using Lemma 4.1. The product of these conditional
probabilities along a root-to-leaf path telescopes to the leaf weight divided by the total. The
height is logarithmic in the list length."

* `WTree`: binary trees with positively weighted leaves; `sample t` descends choosing each child
  with probability (child sum)/(node sum) — each such choice is one exact ratio coin (Lemma 4.1).
* `sample_apply` (**the law**): `P[sample t = a] = (weight of the leaves labelled a)/(total)`.
* `balanced`, `height_balanced`: a balanced tree over a nonempty list of `P` leaves has height at
  most `⌈log₂ P⌉`, so a choice uses at most `⌈log₂ P⌉` ratio coins (each with expected two
  iterations by Lemma 4.1).

The machine-level implementation (preprocessing in linear time, opaque sums) is outstanding.
-/

namespace ExactMinCut.Section04

open scoped NNReal ENNReal

/-- Binary trees with weighted leaves. -/
inductive WTree (α : Type*)
  | leaf (a : α) (w : ℝ≥0)
  | node (l r : WTree α)

namespace WTree

variable {α : Type*}

/-- Sum of the leaf weights. -/
def total : WTree α → ℝ≥0
  | leaf _ w => w
  | node l r => total l + total r

/-- Weight of the leaves labelled `a`. -/
def mass [DecidableEq α] (a : α) : WTree α → ℝ≥0
  | leaf b w => if b = a then w else 0
  | node l r => mass a l + mass a r

/-- All leaf weights are positive. -/
def Pos : WTree α → Prop
  | leaf _ w => 0 < w
  | node l r => Pos l ∧ Pos r

/-- Height. -/
def height : WTree α → ℕ
  | leaf _ _ => 0
  | node l r => max (height l) (height r) + 1

lemma total_pos : ∀ t : WTree α, t.Pos → 0 < t.total
  | leaf _ _, h => h
  | node l r, h => add_pos (total_pos l h.1) (total_pos r h.2)

lemma left_le (l r : WTree α) : l.total / (l.total + r.total) ≤ 1 :=
  div_le_one_of_le₀ le_self_add (by positivity)

/-- A biased coin. -/
noncomputable def coin (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => cond b (p : ℝ≥0∞) (1 - p)) (by
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    rw [add_tsub_cancel_of_le (by exact_mod_cast hp)])

/-- The descent sampler. -/
noncomputable def sample : WTree α → PMF α
  | leaf a _ => PMF.pure a
  | node l r =>
    (coin (l.total / (l.total + r.total)) (left_le l r)).bind
      fun b => cond b (sample l) (sample r)

/-- **Lemma 4.2, the law.** -/
theorem sample_apply [DecidableEq α] : ∀ t : WTree α, t.Pos → ∀ a,
    t.sample a = ((t.mass a / t.total : ℝ≥0) : ℝ≥0∞)
  | leaf b w, h, a => by
    simp only [sample, mass, total, PMF.pure_apply]
    by_cases hb : b = a
    · subst hb; simp [div_self h.ne']
    · simp [hb, Ne.symm hb]
  | node l r, h, a => by
    have hl := total_pos l h.1
    have hr := total_pos r h.2
    simp only [sample, PMF.bind_apply, tsum_bool, coin, PMF.ofFintype_apply, Bool.cond_true,
      Bool.cond_false, mass, total]
    rw [sample_apply l h.1 a, sample_apply r h.2 a]
    have hT : l.total + r.total ≠ 0 := (add_pos hl hr).ne'
    have h1 : (1 : ℝ≥0∞) - ((l.total / (l.total + r.total) : ℝ≥0) : ℝ≥0∞) =
        ((r.total / (l.total + r.total) : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
      congr 1
      rw [tsub_eq_iff_eq_add_of_le (left_le l r), ← add_div, add_comm, div_self hT]
    rw [h1, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1
    field_simp
    ring

lemma take_ne_nil {β : Type*} {l : List β} (hl : ¬l.length ≤ 1) : l.take (l.length / 2) ≠ [] := by
  apply List.ne_nil_of_length_pos
  simp only [List.length_take]; omega

lemma drop_ne_nil {β : Type*} {l : List β} (hl : ¬l.length ≤ 1) : l.drop (l.length / 2) ≠ [] := by
  apply List.ne_nil_of_length_pos
  simp only [List.length_drop]; omega

/-- A balanced tree over a nonempty list of leaves. -/
noncomputable def balanced (l : List (α × ℝ≥0)) (h : l ≠ []) : WTree α :=
  if hl : l.length ≤ 1 then leaf (l.head h).1 (l.head h).2
  else
    have : (l.take (l.length / 2)).length < l.length := by simp only [List.length_take]; omega
    have : (l.drop (l.length / 2)).length < l.length := by simp only [List.length_drop]; omega
    node (balanced (l.take (l.length / 2)) (take_ne_nil hl))
      (balanced (l.drop (l.length / 2)) (drop_ne_nil hl))
termination_by l.length

/-- The balanced tree has height at most `⌈log₂ P⌉`. -/
theorem height_balanced (l : List (α × ℝ≥0)) (h : l ≠ []) :
    (balanced l h).height ≤ Nat.clog 2 l.length := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    unfold balanced
    split_ifs with hl
    · simp [height]
    · simp only [height]
      have hn : 2 ≤ n := by omega
      have hc : ∀ m, m ≤ (n + 1) / 2 → Nat.clog 2 m + 1 ≤ Nat.clog 2 n := by
        intro m hm
        have h1 : Nat.clog 2 m ≤ Nat.clog 2 ((n + 1) / 2) := Nat.clog_mono_right 2 hm
        have h2 : Nat.clog 2 n = Nat.clog 2 ((n + 2 - 1) / 2) + 1 :=
          Nat.clog_of_two_le (by norm_num) hn
        have h3 : (n + 2 - 1) / 2 = (n + 1) / 2 := by omega
        rw [h3] at h2
        omega
      have lt1 : (l.take (l.length / 2)).length < n := by simp only [List.length_take]; omega
      have lt2 : (l.drop (l.length / 2)).length < n := by simp only [List.length_drop]; omega
      have ht := ih _ lt1 (l.take (l.length / 2)) (take_ne_nil hl) rfl
      have hd := ih _ lt2 (l.drop (l.length / 2)) (drop_ne_nil hl) rfl
      have ht' := hc (l.take (l.length / 2)).length (by simp only [List.length_take]; omega)
      have hd' := hc (l.drop (l.length / 2)).length (by simp only [List.length_drop]; omega)
      omega

end WTree

end ExactMinCut.Section04

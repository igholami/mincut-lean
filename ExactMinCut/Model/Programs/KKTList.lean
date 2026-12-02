import Mathlib
import ExactMinCut.Graph.KKTCost

/-!
# KKT on compacted per-node edge lists: the cost model

The flag-array machine recursion (`KKTMachine3`) charges every node for all `m` edge slots. The
paper's linear bound needs each node to work on a compacted contracted graph: its `n'` touched
components and its `m'` non-loop edges. This file proves the **cost-accounting half** of that
redesign.

**List cost model.** A node `(B, Y)` of the recursion is charged
`a·(nt B Y + nl B Y) + b`, where
* `nl B Y` = number of non-loop edges of `Y` after contracting `B` (the list length `m'`),
* `nt B Y` = number of `B`-components touched by those edges (the vertex count `n'` of the
  compacted graph).
Here `a` absorbs the per-element cost of the list stages, including any `log n` factor of the
filter, so `a = C·(log n + 1)` covers `kktVerifyFast`'s `O((n'+m') log n')`. `b` is a constant
per call. A node with no non-loop edge stops: it costs `b` and makes no recursive call. A budget-0
leaf with edges pays its own work plus `b`, for the direct fallback.

**Results.**
* `nt_le_two_nl`: `nt ≤ 2·nl`, since each touched component contains an end of a listed edge.
* `listCost_le`: **pointwise** for every coin tree, `listCost ≤ b + (3a + 2b)·workT₁`, where
  `workT₁` is `KKTCost.workT` with `c = 1`.
* `Ex_listCost`: **`E[listCost] ≤ b + 2(3a + 2b)·(|X| + n)`** from the top call, via
  `kkt_expected_work`.
* `Ex_listCost_log`: with `a = C·(log₂ n + 1)`, `E[listCost] = O((log n + 1)(m + n))`.

**Not covered.** No machine program on compacted lists is verified here. The costs `a`, `b` per
list element are the interface such a program must meet; the existing machine recursion
(`KKTMachine3`) uses full flag arrays and does not.
-/

universe u

namespace ExactMinCut.Model.Programs.KKTList

open Finset Classical ExactMinCut.Section08 ExactMinCut.Graph ExactMinCut.Graph.KKTRec
  ExactMinCut.Graph.KKTCost

noncomputable section

variable {V : Type*} {E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E) (w : E → ℝ)

/-- The non-loop edges of `Y` after contracting `B` (the node's compacted edge list). -/
def nlSet (B Y : Finset E) : Finset E :=
  Y.filter fun e => ¬G.Joined B (G.ends e).1 (G.ends e).2

/-- The `B`-components touched by the node's non-loop edges (the compacted vertex set). -/
def ntSet (B Y : Finset E) : Finset (Finset V) :=
  (nlSet G B Y).biUnion fun e => {comp G B (G.ends e).1, comp G B (G.ends e).2}

/-- Number of touched components. -/
def nt (B Y : Finset E) : ℝ := ((ntSet G B Y).card : ℝ)

lemma nl_eq_card (B Y : Finset E) : nl G B Y = ((nlSet G B Y).card : ℝ) := rfl

/-- Each touched component contains an end of a listed edge, so `nt ≤ 2·nl`. -/
theorem nt_le_two_nl (B Y : Finset E) : nt G B Y ≤ 2 * nl G B Y := by
  unfold nt
  rw [nl_eq_card]
  have h : (ntSet G B Y).card ≤ 2 * (nlSet G B Y).card := by
    unfold ntSet
    refine (card_biUnion_le).trans ?_
    calc ∑ e ∈ nlSet G B Y, ({comp G B (G.ends e).1, comp G B (G.ends e).2} : Finset _).card
        ≤ ∑ _e ∈ nlSet G B Y, 2 := sum_le_sum fun e _ => card_le_two
      _ = 2 * (nlSet G B Y).card := by rw [sum_const, smul_eq_mul, mul_comm]
  exact_mod_cast h

lemma nt_nonneg (B Y : Finset E) : 0 ≤ nt G B Y := Nat.cast_nonneg _

/-- **List cost model** of the KKT recursion on a coin tree: `a·(nt + nl) + b` per node; a node
with no non-loop edge costs `b` and stops. -/
def listCost (a b : ℝ) : (d : ℕ) → CT E d → Finset E → Finset E → ℝ
  | 0, _, B, Y => if nl G B Y = 0 then b else a * (nt G B Y + nl G B Y) + b
  | d + 1, .node r tl tr, B, Y =>
    if nl G B Y = 0 then b else
      a * (nt G B Y + nl G B Y) + b + listCost a b d tl (B1 G w B Y) (Sm G w B Y r) +
        listCost a b d tr (B1 G w B Y) (Lt G w B Y r)

lemma workT_nonneg : ∀ (d : ℕ) (t : CT E d) (B Y : Finset E), 0 ≤ workT G w 1 d t B Y
  | 0, _, B, Y => by simp only [workT, one_mul]; exact nl_nonneg (G := G) B Y
  | d + 1, .node r tl tr, B, Y => by
    simp only [workT, one_mul]
    have := nl_nonneg (G := G) B Y
    have := workT_nonneg d tl (B1 G w B Y) (Sm G w B Y r)
    have := workT_nonneg d tr (B1 G w B Y) (Lt G w B Y r)
    linarith

/-- A positive `nl` is at least one. -/
lemma one_le_nl {B Y : Finset E} (h : nl G B Y ≠ 0) : 1 ≤ nl G B Y := by
  rw [nl_eq_card] at h ⊢
  have : (nlSet G B Y).card ≠ 0 := by exact_mod_cast h
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

/-- **Pointwise list cost bound:** for every coin tree, the list cost is at most
`b + (3a + 2b)·workT₁`. -/
theorem listCost_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ (d : ℕ) (t : CT E d) (B Y : Finset E),
      listCost G w a b d t B Y ≤ b + (3 * a + 2 * b) * workT G w 1 d t B Y
  | 0, _, B, Y => by
    simp only [listCost, workT, one_mul]
    split_ifs with h
    · have := nl_nonneg (G := G) B Y
      nlinarith
    · have h1 := one_le_nl G h
      have h2 := nt_le_two_nl G B Y
      nlinarith
  | d + 1, .node r tl tr, B, Y => by
    simp only [listCost, workT, one_mul]
    have hW1 := workT_nonneg G w d tl (B1 G w B Y) (Sm G w B Y r)
    have hW2 := workT_nonneg G w d tr (B1 G w B Y) (Lt G w B Y r)
    split_ifs with h
    · have := nl_nonneg (G := G) B Y
      nlinarith
    · have h1 := one_le_nl G h
      have h2 := nt_le_two_nl G B Y
      have c1 := listCost_le ha hb d tl (B1 G w B Y) (Sm G w B Y r)
      have c2 := listCost_le ha hb d tr (B1 G w B Y) (Lt G w B Y r)
      nlinarith

lemma Ex_smul' (p k : ℝ) (f : (E → Bool) → ℝ) :
    Ex p (fun r => k * f r) = k * Ex p f := by
  unfold Ex; rw [mul_sum]; exact sum_congr rfl fun r _ => by ring

lemma ExT_smul : ∀ (d : ℕ) (k : ℝ) (f : CT E d → ℝ),
    ExT d (fun t => k * f t) = k * ExT d f
  | 0, _, _ => rfl
  | d + 1, k, f => by
    simp only [ExT]
    have h1 : ∀ r tl, ExT d (fun tr => k * f (.node r tl tr)) =
        k * ExT d (fun tr => f (.node r tl tr)) := fun r tl => ExT_smul d k _
    have h2 : ∀ r, ExT d (fun tl => k * ExT d (fun tr => f (.node r tl tr))) =
        k * ExT d (fun tl => ExT d (fun tr => f (.node r tl tr))) := fun r => ExT_smul d k _
    simp only [h1, h2]
    exact Ex_smul' _ _ _

/-- **Expected list cost from the top call:** `E[listCost] ≤ b + 2(3a + 2b)(|X| + n)` for every
budget, under independent fair coins. -/
theorem Ex_listCost (hw : Function.Injective w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ)
    (X : Finset E) :
    ExT d (fun t => listCost G w a b d t ∅ X) ≤
      b + 2 * (3 * a + 2 * b) * (X.card + Fintype.card V) := by
  have hpt := fun t => listCost_le G w ha hb d t ∅ X
  have h1 := ExT_mono d hpt
  have hM : 0 ≤ 3 * a + 2 * b := by linarith
  have hlin : ExT d (fun t => b + (3 * a + 2 * b) * workT G w 1 d t ∅ X) =
      b + (3 * a + 2 * b) * ExT d (fun t => workT G w 1 d t ∅ X) := by
    rw [ExT_const_add]
    congr 1
    exact ExT_smul d _ _
  rw [hlin] at h1
  have h2 := kkt_expected_work (G := G) hw (c := 1) (by norm_num) d X
  have h3 := mul_le_mul_of_nonneg_left h2 hM
  nlinarith

/-- **With the logarithmic filter factor:** taking `a = C·(log₂ n + 1)` for the per-element cost
of the list stages (Borůvka, contraction, sampling: linear; filter: `O(log n)` per element),
`E[listCost] ≤ b + 2(3C(log₂ n + 1) + 2b)(|X| + n)`. -/
theorem Ex_listCost_log (hw : Function.Injective w) {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (d : ℕ) (X : Finset E) :
    ExT d (fun t => listCost G w (C * (Real.logb 2 (Fintype.card V) + 1)) b d t ∅ X) ≤
      b + 2 * (3 * (C * (Real.logb 2 (Fintype.card V) + 1)) + 2 * b) *
        (X.card + Fintype.card V) := by
  have hl : 0 ≤ Real.logb 2 (Fintype.card V) + 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · rw [h]; simp
    · have : 0 ≤ Real.logb 2 (Fintype.card V) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
      linarith
  exact Ex_listCost G w hw (mul_nonneg hC hl) hb d X

end

end ExactMinCut.Model.Programs.KKTList

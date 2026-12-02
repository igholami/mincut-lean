import Mathlib
import ExactMinCut.Section05.Algorithm1Program
import ExactMinCut.Model.ProbLogic2

/-!
# Algorithm 1's inputs on the machine (preparation program)

Paper reference: §5.5, Algorithm 1 (step 1 and the inputs of steps 2–5).

`Section05/Algorithm1Program.lean` proves that the program `alg1` computes Algorithm 1's output,
from a start state that already holds the depths of the tree, the one-respecting values
`A(g) = c(δ(sub g))`, the retained value `μ = min_g A(g)`, the ratio-coin parameters
`(min{c(a), 2μ}, 2μ)` of (2), and a table of chosen endpoints. This file computes all of these
with a verified program `prep`, from just

* the tree's parent array (word memory at `PB`),
* the edge ends (word memory at `EB`),
* the capacities (real memory at `RB`),

and chains `prep` with `alg1`.

**The program `prep`** (parameters in registers `20–32`, scratch `1–3, 6, 7, 9, 16, 17, 45`, real
register `77`):
1. `initLoop`: zero the depth table `DB`, the endpoint table `UB` and the real table `AB`.
2. `depLoop`: for every pair `(v, u)` (a flat loop over `t < n²`), climb from `v` towards `u`
   (`Pipeline.climb`) and count the strict ancestors; `card_strictAnc` shows the count is
   `depth v − depth root`.
3. `aLoop`: for every pair `(v, a)` (`t < n·m`), climb from both ends of `a` towards `v`; if exactly
   one end lies below `v`, add `c(a)` to `AB + v`. `cutCap_sub_eq` shows the total is
   `c(δ(sub v)) = A(v)`.
4. `muLoop`: the minimum of `A` over the non-root vertices, in real register `77`.
5. `coinLoop`: for every edge `a`, `D = μ + μ` at real address `2a + 1` and `min{c(a), 2μ}` (one
   real comparison) at `2a`.
6. `finRegs`: the capped pass's start registers.

**Main results.**
* `prep_triple`: `prep` halts in a state satisfying `Alg1.Pre` (and the hypotheses of
  `alg1_correct` / `alg1_theorem_5_1` on its real memory). Cost `≤ prepCost n m = O(n³ + n²m)`.
* `alg1Full_correct`: for every bit stream, `prep; alg1` halts with Algorithm 1's output on the
  shared stream in real register `78`, within `prepCost n m + alg1Cost n m + 1` operations.
* `alg1Full_theorem_5_1`: if `λ > 0` and some minimum cut crosses at most two tree edges, the result
  is `λ` with probability `> 1/10`.

**Inputs still assumed.** The tree itself (its parent array) — computing a tree to run Algorithm 1
on is the job of §6–§10 — and the layout inequalities (`PLay`, `Alg1.Layout`). Running time is
polynomial, not linear.
-/

namespace ExactMinCut.Section05.Alg1Full

open Finset Classical ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Section05 ExactMinCut.Section05.Pipeline ExactMinCut.Section05.Selection

noncomputable section

/-! ### (A) Mathematics -/

section Math

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (T : RootedTree (Fin n))

/-- The strict ancestors of `v` are exactly `depth v − depth root` many. -/
lemma card_strictAnc (v : Fin n) :
    (univ.filter fun u => T.Anc v u ∧ u ≠ v).card = T.depth v - T.depth T.root := by
  set r := T.depth v - T.depth T.root with hr
  have hroot := LCA.depth_root_le T v
  let f : Fin r → Fin n := fun j => T.parent^[(j : ℕ) + 1] v
  have hdep : ∀ j : Fin r, T.depth (f j) = T.depth v - ((j : ℕ) + 1) := fun j =>
    LCA.depth_iterate T (by have := j.2; omega)
  have hinj : Function.Injective f := by
    intro i j hij
    have hi := hdep i; have hj := hdep j
    rw [hij] at hi
    ext; have := i.2; have := j.2; omega
  have heq : (univ.filter fun u => T.Anc v u ∧ u ≠ v) = univ.image f := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨ha, hne⟩
      have hu := LCA.eq_iterate_of_anc T ha
      have hrl := LCA.depth_root_le T u
      have hle : T.depth u ≤ T.depth v := by
        rw [hu]; exact T.depth_iterate_le _ _
      have hk : T.depth v - T.depth u ≠ 0 := by
        intro h0; rw [h0, Function.iterate_zero_apply] at hu; exact hne hu
      refine ⟨⟨T.depth v - T.depth u - 1, by omega⟩, ?_⟩
      show T.parent^[T.depth v - T.depth u - 1 + 1] v = u
      rw [Nat.sub_add_cancel (by omega)]; exact hu.symm
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(j : ℕ) + 1, rfl⟩, fun h => ?_⟩
      have := hdep j; rw [h] at this; have := j.2; omega
  rw [heq, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- The crossing indicator of edge `a` for the subtree of `v`. -/
def cross (v : Fin n) (a : Fin m) : Prop :=
  ¬(T.Anc (G.ends a).1 v ↔ T.Anc (G.ends a).2 v)

/-- The one-respecting cut value as a sum over edges. -/
lemma cutCap_sub_eq (v : Fin n) :
    G.cutCap (T.sub v) = ∑ a, if cross G T v a then G.cap a else 0 := by
  unfold Multigraph.cutCap Multigraph.capOf Multigraph.boundary
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  apply if_congr _ rfl rfl
  simp only [Multigraph.Crosses, RootedTree.sub, mem_filter, mem_univ, true_and, cross, ne_eq,
    eq_iff_iff]

/-- Partial sums of the crossing capacities over the flat index `v·m + a < k`. -/
def psum (v : Fin n) (k : ℕ) : ℝ :=
  ∑ a : Fin m, if (v : ℕ) * m + a < k ∧ cross G T v a then G.cap a else 0

/-- Partial counts of the strict ancestors over the flat index `v·n + u < k`. -/
def cnt (v : Fin n) (k : ℕ) : ℕ :=
  ∑ u : Fin n, if (v : ℕ) * n + u < k ∧ T.Anc v u ∧ u ≠ v then 1 else 0

lemma flat_eq_iff {q : ℕ} {v v' : Fin n} {a a' : Fin q} :
    (v : ℕ) * q + a = (v' : ℕ) * q + a' ↔ v = v' ∧ a = a' := by
  constructor
  · intro h
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) a.2
    have h1 : ((v : ℕ) * q + a) / q = v := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt a.2, Nat.zero_add]
    have h2 : ((v' : ℕ) * q + a') / q = v' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt a'.2, Nat.zero_add]
    have h3 : ((v : ℕ) * q + a) % q = a := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
    have h4 : ((v' : ℕ) * q + a') % q = a' := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a'.2]
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · rw [← h1, ← h2, h]
    · rw [← h3, ← h4, h]
  · rintro ⟨rfl, rfl⟩; rfl

lemma psum_zero (v : Fin n) : psum G T v 0 = 0 := by
  simp [psum]

lemma psum_succ (v vF : Fin n) (aF : Fin m) :
    psum G T v ((vF : ℕ) * m + aF + 1) = psum G T v ((vF : ℕ) * m + aF) +
      (if v = vF ∧ cross G T vF aF then G.cap aF else 0) := by
  unfold psum
  have hsplit : ∀ a : Fin m,
      (if (v : ℕ) * m + a < (vF : ℕ) * m + aF + 1 ∧ cross G T v a then G.cap a else 0) =
      (if (v : ℕ) * m + a < (vF : ℕ) * m + aF ∧ cross G T v a then G.cap a else 0) +
      (if (v = vF ∧ a = aF) ∧ cross G T v a then G.cap a else 0) := by
    intro a
    have hk := (flat_eq_iff (v := v) (v' := vF) (a := a) (a' := aF))
    by_cases hc : cross G T v a
    · by_cases h1 : (v : ℕ) * m + a < (vF : ℕ) * m + aF
      · have h2 : ¬ (v = vF ∧ a = aF) := fun h => by rw [← hk] at h; omega
        simp [hc, h1, h2, show (v : ℕ) * m + a < (vF : ℕ) * m + aF + 1 by omega]
      · by_cases h3 : (v : ℕ) * m + a = (vF : ℕ) * m + aF
        · have h2 := hk.1 h3
          rw [iteT ⟨by omega, hc⟩, iteF (fun h => h1 h.1), iteT ⟨h2, hc⟩, zero_add]
        · have h2 : ¬ (v = vF ∧ a = aF) := fun h => h3 (hk.2 h)
          simp [hc, h1, h2, show ¬ ((v : ℕ) * m + a < (vF : ℕ) * m + aF + 1) by omega]
    · simp [hc]
  rw [sum_congr rfl fun a _ => hsplit a, sum_add_distrib]
  congr 1
  rw [sum_eq_single aF (fun b _ hb => by simp [hb]) (by simp)]
  by_cases hv : v = vF
  · subst hv; simp
  · simp [hv]

lemma psum_full (v : Fin n) : psum G T v (n * m) = G.cutCap (T.sub v) := by
  rw [cutCap_sub_eq]
  unfold psum
  refine sum_congr rfl fun a _ => ?_
  have : (v : ℕ) * m + a < n * m := by
    have := v.2; have := a.2
    calc (v : ℕ) * m + a < (v : ℕ) * m + m := by omega
      _ = ((v : ℕ) + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right _ (by omega)
  simp [this]

lemma cnt_zero (v : Fin n) : cnt T v 0 = 0 := by
  simp [cnt]

lemma cnt_succ (v vF uF : Fin n) :
    cnt T v ((vF : ℕ) * n + uF + 1) = cnt T v ((vF : ℕ) * n + uF) +
      (if v = vF ∧ T.Anc vF uF ∧ uF ≠ vF then 1 else 0) := by
  unfold cnt
  have hsplit : ∀ u : Fin n,
      (if (v : ℕ) * n + u < (vF : ℕ) * n + uF + 1 ∧ T.Anc v u ∧ u ≠ v then 1 else 0) =
      (if (v : ℕ) * n + u < (vF : ℕ) * n + uF ∧ T.Anc v u ∧ u ≠ v then 1 else 0) +
      (if (v = vF ∧ u = uF) ∧ T.Anc v u ∧ u ≠ v then 1 else 0) := by
    intro u
    have hk := (flat_eq_iff (v := v) (v' := vF) (a := u) (a' := uF))
    by_cases hc : T.Anc v u ∧ u ≠ v
    · by_cases h1 : (v : ℕ) * n + u < (vF : ℕ) * n + uF
      · have h2 : ¬ (v = vF ∧ u = uF) := fun h => by rw [← hk] at h; omega
        simp [hc, h1, h2, show (v : ℕ) * n + u < (vF : ℕ) * n + uF + 1 by omega]
      · by_cases h3 : (v : ℕ) * n + u = (vF : ℕ) * n + uF
        · have h2 := hk.1 h3
          rw [iteT ⟨by omega, hc⟩, iteF (fun h => h1 h.1), iteT ⟨h2, hc⟩, zero_add]
        · have h2 : ¬ (v = vF ∧ u = uF) := fun h => h3 (hk.2 h)
          simp [hc, h1, h2, show ¬ ((v : ℕ) * n + u < (vF : ℕ) * n + uF + 1) by omega]
    · simp only [hc, and_false, ↓reduceIte, add_zero]
  rw [sum_congr rfl fun u _ => hsplit u, sum_add_distrib]
  congr 1
  rw [sum_eq_single uF (fun b _ hb => by simp [hb]) (by simp)]
  by_cases hv : v = vF
  · subst hv; simp
  · simp [hv]

lemma cnt_full (v : Fin n) : cnt T v (n * n) = T.depth v - T.depth T.root := by
  rw [← card_strictAnc T v, card_filter]
  unfold cnt
  refine sum_congr rfl fun u _ => ?_
  have : (v : ℕ) * n + u < n * n := by
    have := v.2; have := u.2
    calc (v : ℕ) * n + u < (v : ℕ) * n + n := by omega
      _ = ((v : ℕ) + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ (by omega)
  simp [this]

lemma cnt_le (v : Fin n) (k : ℕ) : cnt T v k ≤ n := by
  unfold cnt
  calc (∑ u : Fin n, if (v : ℕ) * n + u < k ∧ T.Anc v u ∧ u ≠ v then 1 else 0)
      ≤ ∑ _u : Fin n, 1 := sum_le_sum fun u _ => by split_ifs <;> omega
    _ = n := by simp

end Math

/-! ### (B) The program -/

section Program

/-- Phase 1 body (`v` in register `1`): zero the tables. -/
def initBody : Stmt :=
  .seq (.store (.bin .add (.reg 26) (.reg 1)) (.const 0))
  (.seq (.store (.bin .add (.reg 27) (.reg 1)) (.const 0))
  (.seq (.rstore (.bin .add (.reg 29) (.reg 1)) .zero)
  (.assign 1 (.bin .add (.reg 1) (.const 1)))))

def initLoop : Stmt := .loop (.bin .lt (.reg 1) (.reg 20)) initBody

/-- Phase 2 body (`t = v·n + u` in register `1`): count `u` if it is a strict ancestor of `v`. -/
def depBody : Stmt :=
  .seq (.assign 2 (.bin .div (.reg 1) (.reg 20))) (.seq (.assign 3 (.bin .mod (.reg 1) (.reg 20)))
  (.seq (.assign 16 (.reg 2)) (.seq (.assign 17 (.reg 20)) (.seq (Pipeline.climb 3)
  (.seq (.assign 9 (.bin .mul (.bin .eq (.reg 16) (.reg 3)) (notZ (.bin .eq (.reg 3) (.reg 2)))))
  (.seq (.store (.bin .add (.reg 26) (.reg 2)) (.bin .add (ld (.reg 26) (.reg 2)) (.reg 9)))
  (.assign 1 (.bin .add (.reg 1) (.const 1)))))))))

def depLoop : Stmt := .loop (.bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 20))) depBody

/-- The capacity of the edge in the expression `x` (real memory at `RB + x`, register `32`). -/
def capR (x : Expr) : RExpr := .load (.bin .add (.reg 32) x)

/-- Phase 3 body (`t = v·m + a` in register `1`): add `c(a)` to `A(v)` if `a` crosses the subtree
of `v`. -/
def aBody : Stmt :=
  .seq (.assign 2 (.bin .div (.reg 1) (.reg 21))) (.seq (.assign 3 (.bin .mod (.reg 1) (.reg 21)))
  (.seq (.assign 16 (ld (.reg 24) (.bin .add (.reg 3) (.reg 3)))) (.seq (.assign 17 (.reg 20))
  (.seq (Pipeline.climb 2) (.seq (.assign 6 (.bin .eq (.reg 16) (.reg 2)))
  (.seq (.assign 16 (ld (.reg 24) (.bin .add (.bin .add (.reg 3) (.reg 3)) (.const 1))))
  (.seq (.assign 17 (.reg 20)) (.seq (Pipeline.climb 2)
  (.seq (.assign 7 (.bin .eq (.reg 16) (.reg 2)))
  (.seq (.cond (.bin .xor (.reg 6) (.reg 7))
      (.rstore (.bin .add (.reg 29) (.reg 2)) (.add (rA (.reg 2)) (capR (.reg 3)))) .nop)
  (.assign 1 (.bin .add (.reg 1) (.const 1)))))))))))))

def aLoop : Stmt := .loop (.bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 21))) aBody

/-- The minimum test: `v` is not the root and (no value yet, or `A(v) <` the current value). -/
def muTest : Expr :=
  .bin .mul (nr (.reg 1)) (.bin .or (notZ (.reg 45)) (.rlt (rA (.reg 1)) (.reg 77)))

/-- Phase 4 body (`v` in register `1`): the running minimum of `A` in real register `77`. -/
def muBody : Stmt :=
  .seq (.cond muTest (.seq (.rassign 77 (rA (.reg 1))) (.assign 45 (.const 1))) .nop)
    (.assign 1 (.bin .add (.reg 1) (.const 1)))

def muLoop : Stmt := .loop (.bin .lt (.reg 1) (.reg 20)) muBody

/-- `2μ = μ + μ`. -/
def twoMu : RExpr := .add (.reg 77) (.reg 77)

/-- Phase 5 body (`a` in register `1`): the coin parameters of (2). -/
def coinBody : Stmt :=
  .seq (.rstore (.bin .add (.bin .add (.reg 1) (.reg 1)) (.const 1)) twoMu)
  (.seq (.cond (.rle (capR (.reg 1)) twoMu)
      (.rstore (.bin .add (.reg 1) (.reg 1)) (capR (.reg 1)))
      (.rstore (.bin .add (.reg 1) (.reg 1)) twoMu))
  (.assign 1 (.bin .add (.reg 1) (.const 1))))

def coinLoop : Stmt := .loop (.bin .lt (.reg 1) (.reg 21)) coinBody

/-- A list of constant register assignments. -/
def asgList : List (ℕ × ℕ) → Stmt
  | [] => .nop
  | x :: l => .seq (.assign x.1 (.const x.2)) (asgList l)

/-- The registers after a list of constant assignments. -/
def applyRegs (l : List (ℕ × ℕ)) (f : ℕ → ℕ) : ℕ → ℕ :=
  l.foldl (fun g x => Function.update g x.1 x.2) f

/-- The parameter registers (and register `1 := 0`). -/
def regList (n m : ℕ) (L : Addr) (RB : ℕ) : List (ℕ × ℕ) :=
  [(20, n), (21, m), (22, L.S0), (23, L.PB), (24, L.EB), (25, L.SB), (26, L.DB), (27, L.UB),
    (28, L.AN0), (29, L.AB), (30, L.OB), (31, L.E0), (32, RB), (1, 0)]

def setRegs (n m : ℕ) (L : Addr) (RB : ℕ) : Stmt := asgList (regList n m L RB)

/-- The capped pass's start registers. -/
def finRegs (n m : ℕ) : Stmt :=
  .seq (.assign 4 (.const 0)) (.seq (.assign 5 (.const m)) (.seq (.assign 6 (.const 0))
  (.seq (.assign 7 (.const (200 * (m + n)))) (.assign 8 (.const 0)))))

/-- **The preparation program.** -/
def prep (n m : ℕ) (L : Addr) (RB : ℕ) : Stmt :=
  .seq (setRegs n m L RB)
    (.seq initLoop (.seq (.assign 1 (.const 0)) (.seq depLoop (.seq (.assign 1 (.const 0))
    (.seq aLoop (.seq (.seq (.assign 1 (.const 0)) (.assign 45 (.const 0))) (.seq muLoop
    (.seq (.assign 1 (.const 0)) (.seq coinLoop (finRegs n m))))))))))

/-- **Algorithm 1 from the graph and the tree.** -/
def alg1Full (n m : ℕ) (L : Addr) (F0 CB RB : ℕ) : Stmt :=
  .seq (prep n m L RB) (Alg1.alg1 n m L.PB L.OB F0 CB L.EB RB)

end Program

/-! ### (C) Layout and the preserved input -/

/-- The layout of `prep`'s tables: the tables `DB`, `UB` are disjoint from the parent array and the
edge ends; the coin parameters `[0, 2m)` lie below `AB` and `RB`; `AB` and `RB` are disjoint. -/
structure PLay (n m : ℕ) (L : Addr) (RB w : ℕ) : Prop where
  sel : Selection.Lay n m L w
  hn : 0 < n
  dDP : L.DB + n ≤ L.PB ∨ L.PB + n ≤ L.DB
  dDE : L.DB + n ≤ L.EB ∨ L.EB + 2 * m ≤ L.DB
  dUP : L.UB + n ≤ L.PB ∨ L.PB + n ≤ L.UB
  dUE : L.UB + n ≤ L.EB ∨ L.EB + 2 * m ≤ L.UB
  dDU : L.DB + n ≤ L.UB ∨ L.UB + n ≤ L.DB
  ab2 : 2 * m ≤ L.AB
  rb2 : 2 * m ≤ RB
  dAR : L.AB + n ≤ RB ∨ RB + m ≤ L.AB
  rb : RB + m < 2 ^ w
  hC : 200 * (m + n) < 2 ^ w

section Base

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (T : RootedTree (Fin n)) (L : Addr)
variable (RB a₀ : ℕ)

/-- The parameter registers and the input (parent array, edge ends, capacities, stream position). -/
def Base (s : State) : Prop :=
  (s.regs 20 = n ∧ s.regs 21 = m ∧ s.regs 22 = L.S0 ∧ s.regs 23 = L.PB ∧ s.regs 24 = L.EB ∧
    s.regs 25 = L.SB ∧ s.regs 26 = L.DB ∧ s.regs 27 = L.UB ∧ s.regs 28 = L.AN0 ∧
    s.regs 29 = L.AB ∧ s.regs 30 = L.OB ∧ s.regs 31 = L.E0 ∧ s.regs 32 = RB) ∧
  (∀ v : Fin n, s.mem (L.PB + v) = T.parent v) ∧
  (∀ a : Fin m, s.mem (L.EB + 2 * a) = (G.ends a).1 ∧ s.mem (L.EB + 2 * a + 1) = (G.ends a).2) ∧
  (∀ a : Fin m, s.rmem (RB + a) = G.cap a) ∧ s.pos = a₀

variable {G T L RB a₀}

lemma Base.frame {s s' : State} (h : Base G T L RB a₀ s)
    (hr : ∀ i, 20 ≤ i → i ≤ 32 → s'.regs i = s.regs i)
    (hmP : ∀ v : Fin n, s'.mem (L.PB + v) = s.mem (L.PB + v))
    (hmE : ∀ x, L.EB ≤ x → x < L.EB + 2 * m → s'.mem x = s.mem x)
    (hrm : ∀ a : Fin m, s'.rmem (RB + a) = s.rmem (RB + a)) (hpos : s'.pos = s.pos) :
    Base G T L RB a₀ s' := by
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩, hP, hE, hC, hp⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun v => ?_, fun a => ⟨?_, ?_⟩,
    fun a => ?_, ?_⟩
  all_goals first
    | rwa [hr _ (by norm_num) (by norm_num)]
    | (rw [hmP]; exact hP v)
    | (rw [hmE _ (by omega) (by have := a.2; omega)]; first | exact (hE a).1 | exact (hE a).2)
    | (rw [hrm]; exact hC a)
    | (rw [hpos]; exact hp)

end Base

/-! ### (D) Phase 1: zeroing the tables -/

section Phase1

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {L : Addr}
variable {RB a₀ : ℕ} {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (G T L RB a₀) in
/-- Phase 1's invariant with `r` vertices remaining. -/
def I1 (r : ℕ) (s : State) : Prop :=
  r ≤ n ∧ s.regs 1 = n - r ∧ Base G T L RB a₀ s ∧
    ∀ v : Fin n, (v : ℕ) < n - r →
      s.mem (L.DB + v) = 0 ∧ s.mem (L.UB + v) = 0 ∧ s.rmem (L.AB + v) = 0

/-- Evaluation at any state with the same registers. -/
lemma evR {e : Expr} {s : State} {v : ℕ} (h : ∀ st : State, st.regs = s.regs → e.eval w st = some v)
    {st : State} (hst : st.regs = s.regs) : e.eval w st = some v := h st hst

theorem initBody_triple (pl : PLay n m L RB w) (r : ℕ) :
    Triple w p ω (I1 G T L RB a₀ (r + 1)) initBody
      (fun o s => o = .normal ∧ I1 G T L RB a₀ r s) 30 := by
  have hw := pl.sel.hw; have pb := pl.sel.pb; have db := pl.sel.db; have ubb := pl.sel.ub
  have eb := pl.sel.eb; have ab := pl.sel.ab; have s0 := pl.sel.s0; have an := pl.sel.an
  have e0 := pl.sel.e0; have dDP := pl.dDP; have dDE := pl.dDE; have dUP := pl.dUP
  have dUE := pl.dUE; have dAR := pl.dAR; have dDU := pl.dDU
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  apply X_of
  rintro s ⟨hr, h1, hB, hT⟩
  have hB' := hB
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩, -, -, -, -⟩ := hB'
  set t := n - (r + 1) with ht
  have htn : t < n := by omega
  have eD : ∀ st : State, st.regs = s.regs →
      (Expr.bin .add (.reg 26) (.reg 1)).eval w st = some (L.DB + t) := by
    intro st hst
    rw [ev_add (ev_reg 26) (ev_reg 1) (by rw [hst, h26, h1]; omega), hst, h26, h1]
  have eU : ∀ st : State, st.regs = s.regs →
      (Expr.bin .add (.reg 27) (.reg 1)).eval w st = some (L.UB + t) := by
    intro st hst
    rw [ev_add (ev_reg 27) (ev_reg 1) (by rw [hst, h27, h1]; omega), hst, h27, h1]
  have eA : ∀ st : State, st.regs = s.regs →
      (Expr.bin .add (.reg 29) (.reg 1)).eval w st = some (L.AB + t) := by
    intro st hst
    rw [ev_add (ev_reg 29) (ev_reg 1) (by rw [hst, h29, h1]; omega), hst, h29, h1]
  have eI : ∀ st : State, st.regs = s.regs →
      (Expr.bin .add (.reg 1) (.const 1)).eval w st = some (t + 1) := by
    intro st hst
    rw [ev_add (ev_reg 1) (ev_const hw1) (by rw [hst, h1]; omega), hst, h1]
  refine X_fin (X_seq (X_store (eD _ rfl) (ev_const (c := 0) (by omega)))
    (X_seq (X_store (eU _ rfl) (ev_const (by omega)))
    (X_seq (X_rstore (eA _ rfl) (rfl : RExpr.zero.eval w _ = some 0))
    (X_assign (eI _ rfl))))) ?_ (by simp [Expr.size, RExpr.size])
  refine ⟨rfl, by omega, by simp; omega, Base.frame hB (fun i hi _ => ?_) (fun v => ?_)
    (fun x hx1 hx2 => ?_) (fun a => ?_) rfl, fun v hv => ?_⟩
  · simp [show i ≠ 1 by omega]
  · have := v.2
    simp only
    rw [Function.update_of_ne (by rcases dUP with h | h <;> omega),
      Function.update_of_ne (by rcases dDP with h | h <;> omega)]
  · simp only
    rw [Function.update_of_ne (by rcases dUE with h | h <;> omega),
      Function.update_of_ne (by rcases dDE with h | h <;> omega)]
  · have := a.2
    simp only
    rw [Function.update_of_ne (by rcases dAR with h | h <;> omega)]
  · have hvn := v.2
    simp only
    by_cases hvt : (v : ℕ) = t
    · rw [hvt]
      refine ⟨?_, by simp, by simp⟩
      rw [Function.update_of_ne (by rcases dDU with h | h <;> omega)]; simp
    · have ⟨a1, a2, a3⟩ := hT v (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by rcases dDU with h | h <;> omega),
          Function.update_of_ne (by omega)]; exact a1
      · rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by rcases dDU with h | h <;> omega)]; exact a2
      · rw [Function.update_of_ne (by omega)]; exact a3

theorem initLoop_triple (pl : PLay n m L RB w) :
    Triple w p ω (I1 G T L RB a₀ n) initLoop (fun o s => o = .normal ∧ I1 G T L RB a₀ 0 s)
      (n * 34 + 4) := by
  have hw := pl.sel.hw
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), I1 G T L RB a₀ k s →
      (Expr.bin .lt (.reg 1) (.reg 20)).eval w s = some (ind (n - k < n)) := by
    intro k s hs
    rw [ev_ltI (ev_reg 1) (ev_reg 20) hw1, hs.2.1, hs.2.2.1.1.1]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I1 G T L RB a₀)
    (e := .bin .lt (.reg 1) (.reg 20)) (b := 30)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; have := pl.hn; omega)],
      one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (initBody_triple pl) n
  exact triple_conseq hloop (fun s hs => hs) (fun o s h => h)
    (by simp only [Expr.size]; omega)

end Phase1

/-- A real store. -/
def addR (s : State) (x : ℕ) (v : ℝ) : State :=
  { s with rmem := Function.update s.rmem x v, touched := s.touch x }

/-! ### (E) Phase 2: the depths -/

section Phase2

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {L : Addr}
variable {RB a₀ : ℕ} {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (G T L RB a₀) in
/-- Phase 2's invariant with `r` pairs remaining. -/
def I2 (r : ℕ) (s : State) : Prop :=
  r ≤ n * n ∧ s.regs 1 = n * n - r ∧ Base G T L RB a₀ s ∧
    ∀ v : Fin n, s.mem (L.DB + v) = cnt T v (n * n - r) ∧ s.mem (L.UB + v) = 0 ∧
      s.rmem (L.AB + v) = 0

lemma ind_strict (x u v : Fin n) :
    ind ((x : ℕ) = u ∧ ¬ (u : ℕ) = v) = ind (x = u ∧ u ≠ v) := by
  apply ind_congr; rw [Fin.val_inj, Fin.val_inj]

theorem depBody_triple (pl : PLay n m L RB w) (r : ℕ) :
    Triple w p ω (I2 G T L RB a₀ (r + 1)) depBody
      (fun o s => o = .normal ∧ I2 G T L RB a₀ r s) (n * 26 + 60) := by
  have hw := pl.sel.hw; have pb := pl.sel.pb; have db := pl.sel.db; have ubb := pl.sel.ub
  have eb := pl.sel.eb; have ab := pl.sel.ab; have s0 := pl.sel.s0; have an := pl.sel.an
  have e0 := pl.sel.e0; have dDP := pl.dDP; have dDE := pl.dDE; have dDU := pl.dDU
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  apply X_of
  rintro s ⟨hr, h1, hB, hT⟩
  have hB' := hB
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩, hP, -, -, -⟩ := hB'
  set t := n * n - (r + 1) with ht
  have htl : t < n * n := by omega
  obtain ⟨hvn, hun⟩ := divmod_fin (n := n) (m := n) htl
  have hn0 : 0 < n := pl.hn
  set vF : Fin n := ⟨t / n, hvn⟩ with hvF
  set uF : Fin n := ⟨t % n, hun⟩ with huF
  have htv : (vF : ℕ) * n + uF = t := by
    simp only [hvF, huF]; rw [Nat.mul_comm]; exact Nat.div_add_mod t n
  set s4 : State := { { { { s with regs := Function.update s.regs 2 (t / n) } with
      regs := Function.update (Function.update s.regs 2 (t / n)) 3 (t % n) } with
      regs := Function.update (Function.update (Function.update s.regs 2 (t / n)) 3 (t % n))
        16 (t / n) } with
      regs := Function.update (Function.update (Function.update (Function.update s.regs 2
        (t / n)) 3 (t % n)) 16 (t / n)) 17 n } with hs4
  have c1 := climb_triple (w := w) (p := p) (ω := ω) T (PB := L.PB) (E := 3) (by omega) (by omega)
    vF uF s4 (by omega) (by simp [hs4, h23]) (by simp [hs4, huF]) (by simp [hs4, hvF])
    (by simp [hs4]) (fun u => by simp only [hs4]; exact hP u)
  set s5 := climbSt n T s4 vF uF 0 with hs5
  set b : ℕ := ind (T.Anc vF uF ∧ uF ≠ vF) with hb
  set s6 : State := { s5 with regs := Function.update s5.regs 9 b } with hs6
  have r6_2 : s6.regs 2 = vF := by simp [hs6, hs5, climbSt, hs4, hvF]
  have r6_9 : s6.regs 9 = b := by simp [hs6]
  have r6_26 : s6.regs 26 = L.DB := by simp [hs6, hs5, climbSt, hs4, h26]
  have r6_1 : s6.regs 1 = t := by simp [hs6, hs5, climbSt, hs4, h1]
  have m6 : s6.mem = s.mem := by simp [hs6, hs5, climbSt, hs4]
  have hcnt : cnt T vF t ≤ n := cnt_le T vF t
  have hDv : s.mem (L.DB + vF) = cnt T vF t := by rw [(hT vF).1]
  have eAddr : (Expr.bin .add (.reg 26) (.reg 2)).eval w s6 = some (L.DB + vF) := by
    rw [ev_add (ev_reg 26) (ev_reg 2) (by rw [r6_26, r6_2]; have := vF.2; omega), r6_26, r6_2]
  have eVal : (Expr.bin .add (ld (.reg 26) (.reg 2)) (.reg 9)).eval w s6 =
      some (cnt T vF t + b) := by
    have hbl : b ≤ 1 := ind_le _
    rw [ev_add (ev_ld (ev_reg 26) (ev_reg 2) (by rw [r6_26, r6_2]; have := vF.2; omega))
      (ev_reg 9) (by rw [r6_26, r6_2, m6, hDv, r6_9]; omega), r6_26, r6_2, m6, hDv, r6_9]
  refine X_fin (X_seq (X_assign (r := 2) (v := t / n) ?_)
    (X_seq (X_assign (r := 3) (v := t % n) ?_)
    (X_seq (X_assign (r := 16) (v := t / n) ?_)
    (X_seq (X_assign (r := 17) (v := n) ?_)
    (X_seq c1
    (X_seq (X_assign (r := 9) (v := b) ?_)
    (X_seq (X_store eAddr eVal)
    (X_assign (r := 1) (v := t + 1) ?_)))))))) ?_ ?_
  · rw [ev_div (ev_reg 1) (ev_reg 20) (by rw [h1]; omega), h1, h20]
  · rw [ev_mod (ev_reg 1) (ev_reg 20) (by simp [h20]; omega) (by simp [h20]; omega)]
    simp [h1, h20]
  · simp [ev_reg]
  · simp [ev_reg, h20]
  · show (Expr.bin .mul (.bin .eq (.reg 16) (.reg 3)) (notZ (.bin .eq (.reg 3) (.reg 2)))).eval w
      s5 = some b
    have r16 : s5.regs 16 = ((gstep T uF)^[n - 0] vF : Fin n) := by simp [hs5, climbSt]
    have r2 : s5.regs 2 = vF := by simp [hs5, climbSt, hs4, hvF]
    have r3 : s5.regs 3 = uF := by simp [hs5, climbSt, hs4, huF]
    rw [ev_andI (ev_eqI (ev_reg 16) (ev_reg 3) hw1) (ev_notZ (ev_eqI (ev_reg 3) (ev_reg 2) hw1) hw1)
      hw1, r16, r2, r3, hb]
    congr 1; apply ind_congr
    rw [Fin.val_inj, Fin.val_inj]
    have := gstep_iter_eq_iff T vF uF
    rw [Fintype.card_fin] at this
    rw [Nat.sub_zero, this]
  · have q : ∀ st : State, st.regs = s6.regs →
        (Expr.bin .add (.reg 1) (.const 1)).eval w st = some (t + 1) := by
      intro st hst
      rw [ev_add (ev_reg 1) (ev_const hw1) (by rw [hst, r6_1]; omega), hst, r6_1]
    exact q _ rfl
  · refine ⟨rfl, by omega, by simp; omega, Base.frame hB (fun i hi hi' => ?_) (fun v => ?_)
      (fun x hx1 hx2 => ?_) (fun a => rfl) ?_, fun v => ?_⟩
    · have : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 9 ∧ i ≠ 16 ∧ i ≠ 17 := by omega
      simp [hs5, climbSt, hs4, this]
    · have := v.2; have := vF.2
      show Function.update s6.mem (L.DB + vF) (cnt T vF t + b) (L.PB + v) = s.mem (L.PB + v)
      rw [Function.update_of_ne (by rcases dDP with h | h <;> omega), m6]
    · have := vF.2
      show Function.update s6.mem (L.DB + vF) (cnt T vF t + b) x = s.mem x
      rw [Function.update_of_ne (by rcases dDE with h | h <;> omega), m6]
    · simp [hs5, climbSt, hs4]
    · have hv2 := v.2; have := vF.2
      have hU := (hT v).2.1; have hA := (hT v).2.2
      refine ⟨?_, ?_, ?_⟩
      · show Function.update s6.mem (L.DB + vF) (cnt T vF t + b) (L.DB + v) =
          cnt T v (n * n - r)
        have hsucc : n * n - r = (vF : ℕ) * n + uF + 1 := by omega
        rw [hsucc, cnt_succ, htv]
        by_cases hv : v = vF
        · subst hv
          rw [Function.update_self, hb]
          unfold ind; simp
        · rw [Function.update_of_ne (by intro h; exact hv (Fin.ext (by omega))), m6, (hT v).1]
          simp [hv]
      · show Function.update s6.mem (L.DB + vF) (cnt T vF t + b) (L.UB + v) = 0
        rw [Function.update_of_ne (by rcases dDU with h | h <;> omega), m6, hU]
      · show s6.rmem (L.AB + v) = 0
        rw [show s6.rmem = s.rmem by simp [hs6, hs5, climbSt, hs4]]; exact hA
  · simp [Expr.size, ld, notZ]; omega

theorem depLoop_triple (pl : PLay n m L RB w) :
    Triple w p ω (I2 G T L RB a₀ (n * n)) depLoop
      (fun o s => o = .normal ∧ I2 G T L RB a₀ 0 s) (n * n * (n * 26 + 66) + 6) := by
  have hw := pl.sel.hw; have e0 := pl.sel.e0
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hnn : n * n < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), I2 G T L RB a₀ k s →
      (Expr.bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 20))).eval w s =
        some (ind (n * n - k < n * n)) := by
    intro k s hs
    have h20 : s.regs 20 = n := hs.2.2.1.1.1
    rw [ev_ltI (ev_reg 1) (ev_mul (ev_reg 20) (ev_reg 20) (by rw [h20]; exact hnn)) hw1,
      hs.2.1, h20]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I2 G T L RB a₀)
    (e := .bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 20))) (b := n * 26 + 60)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; omega)], one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (depBody_triple pl) (n * n)
  exact triple_conseq hloop (fun s hs => hs) (fun o s h => h)
    (by simp only [Expr.size]; exact Nat.le_of_eq (by ring))

end Phase2

/-! ### (F) Phase 3: the one-respecting values -/

section Phase3

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {L : Addr}
variable {RB a₀ : ℕ} {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (G T L RB a₀) in
/-- Phase 3's invariant with `r` pairs remaining. -/
def I3 (r : ℕ) (s : State) : Prop :=
  r ≤ n * m ∧ s.regs 1 = n * m - r ∧ Base G T L RB a₀ s ∧
    ∀ v : Fin n, s.mem (L.DB + v) = T.depth v - T.depth T.root ∧ s.mem (L.UB + v) = 0 ∧
      s.rmem (L.AB + v) = psum G T v (n * m - r)

theorem aBody_triple (pl : PLay n m L RB w) (r : ℕ) :
    Triple w p ω (I3 G T L RB a₀ (r + 1)) aBody
      (fun o s => o = .normal ∧ I3 G T L RB a₀ r s) (n * 52 + 120) := by
  have hw := pl.sel.hw; have pb := pl.sel.pb; have db := pl.sel.db; have ubb := pl.sel.ub
  have eb := pl.sel.eb; have ab := pl.sel.ab; have s0 := pl.sel.s0; have an := pl.sel.an
  have e0 := pl.sel.e0; have dAR := pl.dAR; have rb := pl.rb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hw1
    · exact h
  apply X_of
  rintro s ⟨hr, h1, hB, hT⟩
  have hB' := hB
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩, hP, hE, hC, -⟩ :=
    hB'
  set t := n * m - (r + 1) with ht
  have htl : t < n * m := by omega
  obtain ⟨hvn, ham⟩ := divmod_fin htl
  have hm0 : 0 < m := by omega
  set vF : Fin n := ⟨t / m, hvn⟩ with hvF
  set aF : Fin m := ⟨t % m, ham⟩ with haF
  have htv : (vF : ℕ) * m + aF = t := by
    simp only [hvF, haF]; rw [Nat.mul_comm]; exact Nat.div_add_mod t m
  set x1 : Fin n := (G.ends aF).1 with hx1
  set x2 : Fin n := (G.ends aF).2 with hx2
  set s4 : State := { { { { s with regs := Function.update s.regs 2 (t / m) } with
      regs := Function.update (Function.update s.regs 2 (t / m)) 3 (t % m) } with
      regs := Function.update (Function.update (Function.update s.regs 2 (t / m)) 3 (t % m))
        16 x1 } with
      regs := Function.update (Function.update (Function.update (Function.update s.regs 2
        (t / m)) 3 (t % m)) 16 x1) 17 n } with hs4
  have c1 := climb_triple (w := w) (p := p) (ω := ω) T (PB := L.PB) (E := 2) (by omega) (by omega)
    x1 vF s4 (by omega) (by simp [hs4, h23]) (by simp [hs4, hvF]) (by simp [hs4]) (by simp [hs4])
    (fun u => by simp only [hs4]; exact hP u)
  set s5 := climbSt n T s4 x1 vF 0 with hs5
  set b1 : ℕ := ind (T.Anc x1 vF) with hb1
  set s6 : State := { s5 with regs := Function.update s5.regs 6 b1 } with hs6
  set s8 : State := { { s6 with regs := Function.update s6.regs 16 x2 } with
      regs := Function.update (Function.update s6.regs 16 x2) 17 n } with hs8
  have c2 := climb_triple (w := w) (p := p) (ω := ω) T (PB := L.PB) (E := 2) (by omega) (by omega)
    x2 vF s8 (by omega) (by simp [hs8, hs6, hs5, climbSt, hs4, h23])
    (by simp [hs8, hs6, hs5, climbSt, hs4, hvF]) (by simp [hs8]) (by simp [hs8])
    (fun u => by simp only [hs8, hs6, hs5, climbSt, hs4]; exact hP u)
  set s9 := climbSt n T s8 x2 vF 0 with hs9
  set b2 : ℕ := ind (T.Anc x2 vF) with hb2
  set s10 : State := { s9 with regs := Function.update s9.regs 7 b2 } with hs10
  have m10 : s10.mem = s.mem := by simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4]
  have rm10 : s10.rmem = s.rmem := by simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4]
  have pos10 : s10.pos = s.pos := by simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4]
  have r10 : ∀ i, 20 ≤ i → s10.regs i = s.regs i := by
    intro i hi
    have : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 16 ∧ i ≠ 17 := by omega
    simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4, this]
  have r10_1 : s10.regs 1 = t := by simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4, h1]
  have r10_2 : s10.regs 2 = vF := by simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4, hvF]
  have r10_3 : s10.regs 3 = aF := by simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4, haF]
  have r10_6 : s10.regs 6 = b1 := by simp [hs10, hs9, climbSt, hs8, hs6]
  have r10_7 : s10.regs 7 = b2 := by simp [hs10]
  have r10_29 : s10.regs 29 = L.AB := by rw [r10 29 (by norm_num), h29]
  have r10_32 : s10.regs 32 = RB := by rw [r10 32 (by norm_num), h32]
  have eX : (Expr.bin .xor (.reg 6) (.reg 7)).eval w s10 = some (ind (cross G T vF aF)) := by
    rw [ev_xorI (by rw [ev_reg, r10_6]) (by rw [ev_reg, r10_7]) hw1]; rfl
  have eAddr : (Expr.bin .add (.reg 29) (.reg 2)).eval w s10 = some (L.AB + vF) := by
    rw [ev_add (ev_reg 29) (ev_reg 2) (by rw [r10_29, r10_2]; have := vF.2; omega), r10_29,
      r10_2]
  have eNew : (RExpr.add (rA (.reg 2)) (capR (.reg 3))).eval w s10 =
      some (psum G T vF t + G.cap aF) := by
    have e1 : (rA (.reg 2)).eval w s10 = some (psum G T vF t) := by
      rw [rev_rA r10_29 (ev_reg 2) (by rw [r10_2]; have := vF.2; omega), r10_2, rm10,
        (hT vF).2.2]
    have e2 : (capR (.reg 3)).eval w s10 = some (G.cap aF) := by
      unfold capR
      rw [rev_load (ev_add (ev_reg 32) (ev_reg 3) (by rw [r10_32, r10_3]; have := aF.2; omega)),
        r10_32, r10_3, rm10, hC aF]
    exact rev_add e1 e2
  have eInc : ∀ st : State, st.regs = s10.regs →
      (Expr.bin .add (.reg 1) (.const 1)).eval w st = some (t + 1) := by
    intro st hst
    rw [ev_add (ev_reg 1) (ev_const hw1) (by rw [hst, r10_1]; omega), hst, r10_1]
  -- the final state, by the branch
  set s11 : State := if cross G T vF aF then
      addR s10 (L.AB + vF) (psum G T vF t + G.cap aF) else s10 with hs11
  have hbr : Triple w p ω (· = s10)
      (.cond (.bin .xor (.reg 6) (.reg 7))
        (.rstore (.bin .add (.reg 29) (.reg 2)) (.add (rA (.reg 2)) (capR (.reg 3)))) .nop)
      (fun o x => o = .normal ∧ x = s11) 20 := by
    by_cases hc : cross G T vF aF
    · have hs : s11 = _ := iteT hc
      refine triple_conseq (X_condT eX (by rw [ind_one.2 hc]; exact one_ne_zero)
        (X_rstore eAddr eNew)) (fun _ h => h) (fun o x ⟨ho, hx⟩ => ⟨ho, by rw [hx, hs]; rfl⟩)
        (by simp [Expr.size, RExpr.size, rA, capR])
    · have hs : s11 = s10 := iteF hc
      refine triple_conseq (X_condF (by rw [eX]; unfold ind; simp [hc]) X_nop) (fun _ h => h)
        (fun o x ⟨ho, hx⟩ => ⟨ho, by rw [hx, hs]⟩) (by simp [Expr.size])
  have m11 : s11.mem = s.mem := by
    rw [hs11]; split_ifs <;> simp [addR, m10]
  have r11 : s11.regs = s10.regs := by rw [hs11]; split_ifs <;> rfl
  have pos11 : s11.pos = s.pos := by rw [hs11]; split_ifs <;> simp [addR, pos10]
  have rm11 : ∀ x, x ≠ L.AB + vF → s11.rmem x = s.rmem x := by
    intro x hx; rw [hs11]; split_ifs
    · simp only [addR]; rw [Function.update_of_ne hx, rm10]
    · rw [rm10]
  have rm11v : s11.rmem (L.AB + vF) = psum G T vF t +
      (if cross G T vF aF then G.cap aF else 0) := by
    rw [hs11]; split_ifs with hc
    · simp [addR, rm10]
    · rw [rm10, (hT vF).2.2]; simp
  refine X_fin (X_seq (X_assign (r := 2) (v := t / m) ?_)
    (X_seq (X_assign (r := 3) (v := t % m) ?_)
    (X_seq (X_assign (r := 16) (v := x1) ?_)
    (X_seq (X_assign (r := 17) (v := n) ?_)
    (X_seq c1
    (X_seq (X_assign (r := 6) (v := b1) ?_)
    (X_seq (X_assign (r := 16) (v := x2) ?_)
    (X_seq (X_assign (r := 17) (v := n) ?_)
    (X_seq c2
    (X_seq (X_assign (r := 7) (v := b2) ?_)
    (X_seq hbr
    (X_assign (r := 1) (v := t + 1) (eInc s11 r11))))))))))))) ?_ ?_
  · rw [ev_div (ev_reg 1) (ev_reg 21) (by rw [h1]; omega), h1, h21]
  · rw [ev_mod (ev_reg 1) (ev_reg 21) (by simp [h21]; omega) (by simp [h21]; omega)]
    simp [h1, h21]
  · dsimp only
    have : L.EB + (t % m + t % m) = L.EB + 2 * (aF : ℕ) := by simp only [haF]; ring
    rw [ev_ld (ev_reg 24) (ev_add (ev_reg 3) (ev_reg 3) (by simp; omega)) (by simp [h24]; omega)]
    simp only [Function.update_apply, show (24 : ℕ) ≠ 3 by norm_num, show (24 : ℕ) ≠ 2 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, ite_true, ite_false, h24]
    rw [this, (hE aF).1]
  · simp [ev_reg, h20]
  · show (Expr.bin .eq (.reg 16) (.reg 2)).eval w s5 = some b1
    rw [ev_eqI (ev_reg 16) (ev_reg 2) hw1]
    have r16 : s5.regs 16 = ((gstep T vF)^[n - 0] x1 : Fin n) := by simp [hs5, climbSt]
    have r2 : s5.regs 2 = vF := by simp [hs5, climbSt, hs4, hvF]
    rw [r16, r2, climb_bit]
  · show (ld (.reg 24) (.bin .add (.bin .add (.reg 3) (.reg 3)) (.const 1))).eval w s6 =
      some (x2 : ℕ)
    have r3 : s6.regs 3 = t % m := by simp [hs6, hs5, climbSt, hs4]
    have r24 : s6.regs 24 = L.EB := by simp [hs6, hs5, climbSt, hs4, h24]
    have mm : s6.mem = s.mem := by simp [hs6, hs5, climbSt, hs4]
    rw [ev_ld (ev_reg 24) (ev_add (ev_add (ev_reg 3) (ev_reg 3) (by rw [r3]; omega))
      (ev_const hw1) (by rw [r3]; omega)) (by rw [r24, r3]; omega), r24, r3, mm]
    have : L.EB + (t % m + t % m + 1) = L.EB + 2 * (aF : ℕ) + 1 := by simp only [haF]; ring
    rw [this, (hE aF).2]
  · simp [ev_reg, hs5, climbSt, hs4, h20]
  · show (Expr.bin .eq (.reg 16) (.reg 2)).eval w s9 = some b2
    rw [ev_eqI (ev_reg 16) (ev_reg 2) hw1]
    have r16 : s9.regs 16 = ((gstep T vF)^[n - 0] x2 : Fin n) := by simp [hs9, climbSt]
    have r2 : s9.regs 2 = vF := by simp [hs9, climbSt, hs8, hs6, hs5, hs4, hvF]
    rw [r16, r2, climb_bit]
  · -- the invariant after the body
    refine ⟨rfl, by omega, by simp [r11]; omega, Base.frame hB (fun i hi _ => ?_)
      (fun v => ?_) (fun x hx1 hx2 => ?_) (fun a => ?_) (by simp [pos11]), fun v => ?_⟩
    · show Function.update s11.regs 1 (t + 1) i = s.regs i
      rw [Function.update_of_ne (by omega), r11]; exact r10 i hi
    · show s11.mem (L.PB + v) = s.mem (L.PB + v); rw [m11]
    · show s11.mem x = s.mem x; rw [m11]
    · have := a.2; have := vF.2
      show s11.rmem (RB + a) = s.rmem (RB + a)
      exact rm11 _ (by rcases dAR with h | h <;> omega)
    · have hv2 := v.2; have := vF.2
      refine ⟨?_, ?_, ?_⟩
      · show s11.mem (L.DB + v) = _; rw [m11]; exact (hT v).1
      · show s11.mem (L.UB + v) = _; rw [m11]; exact (hT v).2.1
      · show s11.rmem (L.AB + v) = psum G T v (n * m - r)
        have hsucc : n * m - r = (vF : ℕ) * m + aF + 1 := by omega
        rw [hsucc, psum_succ, htv]
        by_cases hv : v = vF
        · subst hv; rw [rm11v]; simp
        · rw [rm11 _ (by intro h; exact hv (Fin.ext (by omega))), (hT v).2.2]
          simp [hv]
  · simp [Expr.size, ld]; omega

theorem aLoop_triple (pl : PLay n m L RB w) :
    Triple w p ω (I3 G T L RB a₀ (n * m)) aLoop
      (fun o s => o = .normal ∧ I3 G T L RB a₀ 0 s) (n * m * (n * 52 + 126) + 6) := by
  have hw := pl.sel.hw; have s0 := pl.sel.s0; have an := pl.sel.an; have e0 := pl.sel.e0
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hnm : n * m < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), I3 G T L RB a₀ k s →
      (Expr.bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 21))).eval w s =
        some (ind (n * m - k < n * m)) := by
    intro k s hs
    have h20 : s.regs 20 = n := hs.2.2.1.1.1
    have h21 : s.regs 21 = m := hs.2.2.1.1.2.1
    rw [ev_ltI (ev_reg 1) (ev_mul (ev_reg 20) (ev_reg 21) (by rw [h20, h21]; exact hnm)) hw1,
      hs.2.1, h20, h21]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I3 G T L RB a₀)
    (e := .bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 21))) (b := n * 52 + 120)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; omega)], one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (aBody_triple pl) (n * m)
  exact triple_conseq hloop (fun s hs => hs) (fun o s h => h)
    (by simp only [Expr.size]; exact Nat.le_of_eq (by ring))

end Phase3

/-! ### (G) Phase 4: the retained value `μ` -/

section Phase4

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {L : Addr}
variable {RB a₀ : ℕ} {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem XR_rassign {st : State} {r : ℕ} {e : RExpr} {v : ℝ} (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.rassign r e)
      (fun o st' => o = .normal ∧ st' = { st with rregs := Function.update st.rregs r v })
      (e.size + 1) :=
  triple_conseq (triple_rassign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

variable (G T L) in
/-- The tables after phase 3: depths, zero endpoints, one-respecting values. -/
def Tabs (s : State) : Prop :=
  ∀ v : Fin n, s.mem (L.DB + v) = T.depth v - T.depth T.root ∧ s.mem (L.UB + v) = 0 ∧
    s.rmem (L.AB + v) = G.cutCap (T.sub v)

variable (T) in
/-- Some non-root vertex below `t`. -/
def Ex45 (t : ℕ) : Prop := ∃ v : Fin n, (v : ℕ) < t ∧ v ≠ T.root

variable (G T) in
/-- `x` is the minimum of the one-respecting values over the non-root vertices below `t`. -/
def MinOK (t : ℕ) (x : ℝ) : Prop :=
  (∃ v : Fin n, (v : ℕ) < t ∧ v ≠ T.root ∧ x = G.cutCap (T.sub v)) ∧
    ∀ v : Fin n, (v : ℕ) < t → v ≠ T.root → x ≤ G.cutCap (T.sub v)

lemma Tabs.frame {s s' : State} (h : Tabs G T L s)
    (hm : ∀ v : Fin n, s'.mem (L.DB + v) = s.mem (L.DB + v) ∧ s'.mem (L.UB + v) = s.mem (L.UB + v))
    (hrm : ∀ v : Fin n, s'.rmem (L.AB + v) = s.rmem (L.AB + v)) : Tabs G T L s' := fun v =>
  ⟨by rw [(hm v).1]; exact (h v).1, by rw [(hm v).2]; exact (h v).2.1, by rw [hrm]; exact (h v).2.2⟩

variable (G T L RB a₀) in
/-- Phase 4's invariant with `r` vertices remaining. -/
def I4 (r : ℕ) (s : State) : Prop :=
  r ≤ n ∧ s.regs 1 = n - r ∧ Base G T L RB a₀ s ∧ Tabs G T L s ∧
    s.regs 45 = ind (Ex45 T (n - r)) ∧ (Ex45 T (n - r) → MinOK G T (n - r) (s.rregs 77))

def muCost (n : ℕ) : ℕ := n * 44 + 4

theorem muBody_triple (pl : PLay n m L RB w) (r : ℕ) :
    Triple w p ω (I4 G T L RB a₀ (r + 1)) muBody
      (fun o s => o = .normal ∧ I4 G T L RB a₀ r s) 40 := by
  have hw := pl.sel.hw; have pb := pl.sel.pb; have s0 := pl.sel.s0; have an := pl.sel.an
  have e0 := pl.sel.e0; have ab := pl.sel.ab
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hw1
    · exact h
  apply X_of
  rintro s ⟨hr, h1, hB, hT, h45, hmin⟩
  have hB' := hB
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩, hP, -, -, -⟩ := hB'
  set t := n - (r + 1) with ht
  have htn : t < n := by omega
  set vF : Fin n := ⟨t, htn⟩ with hvF
  have hnr : n - r = t + 1 := by omega
  set μ0 := s.rregs 77 with hμ0
  set Av := G.cutCap (T.sub vF) with hAv
  set C : Prop := vF ≠ T.root ∧ (¬ Ex45 T t ∨ Av < μ0) with hCdef
  have eTest : muTest.eval w s = some (ind C) := by
    unfold muTest
    have e1 := ev_nr (L := L) (T := T) (v := vF) (x := .reg 1) h23 (by rw [ev_reg, h1]) (hP vF)
      (by omega) hw1
    have e2 : (notZ (.reg 45)).eval w s = some (ind ¬ Ex45 T t) := by
      have : (Expr.reg 45).eval w s = some (ind (Ex45 T t)) := by
        rw [ev_reg, h45]
      exact ev_notZ this hw1
    have e3 : (Expr.rlt (rA (.reg 1)) (.reg 77)).eval w s = some (ind (Av < μ0)) := by
      have ea : (rA (.reg 1)).eval w s = some Av := by
        rw [rev_rA h29 (ev_reg 1) (by rw [h1]; omega), h1, (hT vF).2.2]
      exact ev_rlt ea (by rfl) hw0
    exact ev_andI e1 (ev_orI e2 e3 hw1) hw1
  have eInc : ∀ st : State, st.regs 1 = t →
      (Expr.bin .add (.reg 1) (.const 1)).eval w st = some (t + 1) := by
    intro st hst
    rw [ev_add (ev_reg 1) (ev_const hw1) (by rw [hst]; omega), hst]
  by_cases hc : C
  · -- a new minimum
    set s1 : State := { s with rregs := Function.update s.rregs 77 Av } with hs1
    set s2 : State := { s1 with regs := Function.update s1.regs 45 1 } with hs2
    have ea : (rA (.reg 1)).eval w s = some Av := by
      rw [rev_rA h29 (ev_reg 1) (by rw [h1]; omega), h1, (hT vF).2.2]
    have hin : Triple w p ω (· = s) (.seq (.rassign 77 (rA (.reg 1))) (.assign 45 (.const 1)))
        (fun o x => o = .normal ∧ x = s2) 9 :=
      triple_cost_mono (X_seq (XR_rassign ea) (X_assign (r := 45) (ev_const hw1)))
        (by simp [RExpr.size, Expr.size, rA])
    refine X_fin (X_seq (X_condT eTest (by rw [ind_one.2 hc]; exact one_ne_zero) hin)
      (X_assign (eInc s2 (by simp [hs2, hs1, h1])))) ?_ (by simp [Expr.size, RExpr.size, muTest, nr, notZ, ld, rA])
    refine ⟨rfl, by omega, by simp; omega, Base.frame hB (fun i hi hi' => ?_) (fun v => rfl)
      (fun x _ _ => rfl) (fun a => rfl) rfl, Tabs.frame hT (fun v => ⟨rfl, rfl⟩) (fun v => rfl),
      ?_, ?_⟩
    · simp [hs2, hs1, show i ≠ 1 by omega, show i ≠ 45 by omega]
    · have hE : Ex45 T (n - r) := ⟨vF, by simp [hvF]; omega, hc.1⟩
      simp [hs2, hs1, ind_one.2 hE]
    · intro _
      refine ⟨⟨vF, by simp [hvF]; omega, hc.1, by simp [hs2, hs1, hAv]⟩, fun v hv hvr => ?_⟩
      show (Function.update s.rregs 77 Av) 77 ≤ _
      rw [Function.update_self]
      by_cases hvt : (v : ℕ) = t
      · have : v = vF := Fin.ext hvt
        rw [this]
      · rcases hc.2 with hne | hlt
        · exact absurd ⟨v, by omega, hvr⟩ hne
        · have hE : Ex45 T t := ⟨v, by omega, hvr⟩
          exact hlt.le.trans ((hmin hE).2 v (by omega) hvr)
  · -- no change
    have e0' : muTest.eval w s = some 0 := by rw [eTest]; unfold ind; simp [hc]
    refine X_fin (X_seq (X_condF e0' X_nop) (X_assign (eInc s h1))) ?_
      (by simp [Expr.size, RExpr.size, muTest, nr, notZ, ld, rA])
    have hiff : Ex45 T t ↔ Ex45 T (t + 1) := by
      constructor
      · rintro ⟨v, hv, hvr⟩; exact ⟨v, by omega, hvr⟩
      · rintro ⟨v, hv, hvr⟩
        by_cases hvt : (v : ℕ) = t
        · have hv' : v = vF := Fin.ext hvt
          by_contra hne
          exact hc ⟨hv' ▸ hvr, Or.inl hne⟩
        · exact ⟨v, by omega, hvr⟩
    refine ⟨rfl, by omega, by simp; omega, Base.frame hB (fun i hi hi' => ?_) (fun v => rfl)
      (fun x _ _ => rfl) (fun a => rfl) rfl, Tabs.frame hT (fun v => ⟨rfl, rfl⟩) (fun v => rfl),
      ?_, ?_⟩
    · simp [show i ≠ 1 by omega]
    · simp only [Function.update_of_ne (show (45 : ℕ) ≠ 1 by norm_num)]
      rw [h45, hnr]; exact ind_congr hiff
    · intro hE
      rw [hnr] at hE
      have hE0 : Ex45 T t := hiff.2 hE
      obtain ⟨⟨u, hu, hur, hμu⟩, hall⟩ := hmin hE0
      rw [hnr]
      refine ⟨⟨u, by omega, hur, hμu⟩, fun v hv hvr => ?_⟩
      by_cases hvt : (v : ℕ) = t
      · have hv' : v = vF := Fin.ext hvt
        subst hv'
        have : ¬ Av < μ0 := fun hlt => hc ⟨hvr, Or.inr hlt⟩
        exact le_of_not_gt this
      · exact hall v (by omega) hvr

theorem muLoop_triple (pl : PLay n m L RB w) :
    Triple w p ω (I4 G T L RB a₀ n) muLoop (fun o s => o = .normal ∧ I4 G T L RB a₀ 0 s)
      (muCost n) := by
  have hw := pl.sel.hw
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), I4 G T L RB a₀ k s →
      (Expr.bin .lt (.reg 1) (.reg 20)).eval w s = some (ind (n - k < n)) := by
    intro k s hs
    rw [ev_ltI (ev_reg 1) (ev_reg 20) hw1, hs.2.1, hs.2.2.1.1.1]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I4 G T L RB a₀)
    (e := .bin .lt (.reg 1) (.reg 20)) (b := 40)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; have := pl.hn; omega)],
      one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (muBody_triple pl) n
  exact triple_conseq hloop (fun s hs => hs) (fun o s h => h)
    (by simp only [Expr.size, muCost]; omega)

end Phase4

/-! ### (H) Phase 5: the coin parameters -/

section Phase5

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {L : Addr}
variable {RB a₀ : ℕ} {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (G T L RB a₀) in
/-- Phase 5's invariant with `r` edges remaining, for the retained value `μ`. -/
def I5 (μ : ℝ) (r : ℕ) (s : State) : Prop :=
  r ≤ m ∧ s.regs 1 = m - r ∧ Base G T L RB a₀ s ∧ Tabs G T L s ∧ s.rregs 77 = μ ∧
    ∀ a : Fin m, (a : ℕ) < m - r →
      s.rmem ((a : ℕ) + a) = min (G.cap a) (μ + μ) ∧ s.rmem ((a : ℕ) + a + 1) = μ + μ

def coinCost (m : ℕ) : ℕ := m * 44 + 4

theorem coinBody_triple (pl : PLay n m L RB w) (μ : ℝ) (r : ℕ) :
    Triple w p ω (I5 G T L RB a₀ μ (r + 1)) coinBody
      (fun o s => o = .normal ∧ I5 G T L RB a₀ μ r s) 40 := by
  have hw := pl.sel.hw; have ab := pl.sel.ab; have ab2 := pl.ab2; have rb2 := pl.rb2
  have rb := pl.rb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hw1
    · exact h
  apply X_of
  rintro s ⟨hr, h1, hB, hT, h77, hcoin⟩
  have hB' := hB
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩, -, -, hC, -⟩ := hB'
  set t := m - (r + 1) with ht
  have htm : t < m := by omega
  set aF : Fin m := ⟨t, htm⟩ with haF
  set s1 := addR s (t + t + 1) (μ + μ) with hs1
  set s2 := addR s1 (t + t) (min (G.cap aF) (μ + μ)) with hs2
  have e2μ : ∀ st : State, st.rregs = s.rregs → twoMu.eval w st = some (μ + μ) := by
    intro st hst
    unfold twoMu
    exact rev_add (by simp [RExpr.eval, hst, h77]) (by simp [RExpr.eval, hst, h77])
  have eA1 : (Expr.bin .add (.bin .add (.reg 1) (.reg 1)) (.const 1)).eval w s =
      some (t + t + 1) := by
    rw [ev_add (ev_add (ev_reg 1) (ev_reg 1) (by rw [h1]; omega)) (ev_const hw1)
      (by rw [h1]; omega), h1]
  have eA0 : (Expr.bin .add (.reg 1) (.reg 1)).eval w s1 = some (t + t) := by
    rw [ev_add (ev_reg 1) (ev_reg 1) (by simp [hs1, addR, h1]; omega)]
    simp [hs1, addR, h1]
  have hcap1 : s1.rmem (RB + t) = G.cap aF := by
    simp only [hs1, addR]
    rw [Function.update_of_ne (by omega)]; exact hC aF
  have eCap : (capR (.reg 1)).eval w s1 = some (G.cap aF) := by
    unfold capR
    rw [rev_load (ev_add (ev_reg 32) (ev_reg 1) (by simp [hs1, addR, h32, h1]; omega))]
    simp only [hs1, addR] at hcap1 ⊢
    rw [h32, h1, hcap1]
  have eTest : (Expr.rle (capR (.reg 1)) twoMu).eval w s1 = some (ind (G.cap aF ≤ μ + μ)) :=
    ev_rle eCap (e2μ s1 rfl) hw0
  have hbr : Triple w p ω (· = s1)
      (.cond (.rle (capR (.reg 1)) twoMu)
        (.rstore (.bin .add (.reg 1) (.reg 1)) (capR (.reg 1)))
        (.rstore (.bin .add (.reg 1) (.reg 1)) twoMu))
      (fun o x => o = .normal ∧ x = s2) 20 := by
    by_cases hle : G.cap aF ≤ μ + μ
    · refine triple_conseq (X_condT eTest (by rw [ind_one.2 hle]; exact one_ne_zero)
        (X_rstore eA0 eCap)) (fun _ h => h)
        (fun o x ⟨ho, hx⟩ => ⟨ho, by rw [hx, hs2, min_eq_left hle]; rfl⟩)
        (by simp [Expr.size, RExpr.size, capR, twoMu])
    · refine triple_conseq (X_condF (by rw [eTest]; unfold ind; simp [hle])
        (X_rstore eA0 (e2μ s1 rfl))) (fun _ h => h)
        (fun o x ⟨ho, hx⟩ => ⟨ho, by rw [hx, hs2, min_eq_right (le_of_not_ge hle)]; rfl⟩)
        (by simp [Expr.size, RExpr.size, capR, twoMu])
  have eInc : (Expr.bin .add (.reg 1) (.const 1)).eval w s2 = some (t + 1) := by
    rw [ev_add (ev_reg 1) (ev_const hw1) (by simp [hs2, hs1, addR, h1]; omega)]
    simp [hs2, hs1, addR, h1]
  refine X_fin (X_seq (X_rstore eA1 (e2μ s rfl)) (X_seq hbr (X_assign eInc))) ?_
    (by simp [Expr.size, RExpr.size, twoMu])
  have rmF : ∀ x, x ≠ t + t → x ≠ t + t + 1 → s2.rmem x = s.rmem x := by
    intro x h0 h1'
    simp only [hs2, hs1, addR]
    rw [Function.update_of_ne h0, Function.update_of_ne h1']
  refine ⟨rfl, by omega, by simp; omega, Base.frame hB (fun i hi hi' => ?_) (fun v => rfl)
    (fun x _ _ => rfl) (fun a => ?_) rfl, Tabs.frame hT (fun v => ⟨rfl, rfl⟩) (fun v => ?_),
    by simp [hs2, hs1, addR, h77], fun a ha => ?_⟩
  · simp [hs2, hs1, addR, show i ≠ 1 by omega]
  · have := a.2; exact rmF _ (by omega) (by omega)
  · have := v.2; exact rmF _ (by omega) (by omega)
  · show s2.rmem ((a : ℕ) + a) = _ ∧ s2.rmem ((a : ℕ) + a + 1) = _
    by_cases hat : (a : ℕ) = t
    · have : a = aF := Fin.ext hat
      subst this
      have hat' : (aF : ℕ) = t := rfl
      refine ⟨?_, ?_⟩
      · simp only [hs2, addR]
        rw [hat', Function.update_self]
      · simp only [hs2, hs1, addR]
        rw [hat', Function.update_of_ne (by omega), Function.update_self]
    · have := hcoin a (by omega)
      rw [rmF _ (by omega) (by omega), rmF _ (by omega) (by omega)]; exact this

theorem coinLoop_triple (pl : PLay n m L RB w) (μ : ℝ) :
    Triple w p ω (I5 G T L RB a₀ μ m) coinLoop
      (fun o s => o = .normal ∧ I5 G T L RB a₀ μ 0 s) (coinCost m) := by
  have hw := pl.sel.hw
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), I5 G T L RB a₀ μ k s →
      (Expr.bin .lt (.reg 1) (.reg 21)).eval w s = some (ind (m - k < m)) := by
    intro k s hs
    rw [ev_ltI (ev_reg 1) (ev_reg 21) hw1, hs.2.1, hs.2.2.1.1.2.1]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I5 G T L RB a₀ μ)
    (e := .bin .lt (.reg 1) (.reg 21)) (b := 40)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; omega)], one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (coinBody_triple pl μ) m
  exact triple_conseq hloop (fun s hs => hs) (fun o s h => h)
    (by simp only [Expr.size, coinCost]; omega)

end Phase5

/-! ### (I) The whole preparation -/

section Prep

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {L : Addr}
variable {RB a₀ : ℕ} {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (G T L RB a₀) in
/-- `prep`'s input: the parent array, the edge ends, the capacities, the stream position. -/
def PIn (S : State) : Prop :=
  (∀ v : Fin n, S.mem (L.PB + v) = T.parent v) ∧
  (∀ a : Fin m, S.mem (L.EB + 2 * a) = (G.ends a).1 ∧ S.mem (L.EB + 2 * a + 1) = (G.ends a).2) ∧
  (∀ a : Fin m, S.rmem (RB + a) = G.cap a) ∧ S.pos = a₀

variable (G T L RB a₀) in
/-- `prep`'s result for the retained value `μ`. -/
def PostP (μ : ℝ) (S : State) : Prop :=
  Base G T L RB a₀ S ∧ Tabs G T L S ∧ S.rregs 77 = μ ∧
    (∀ a : Fin m, S.rmem ((a : ℕ) + a) = min (G.cap a) (μ + μ) ∧
      S.rmem ((a : ℕ) + a + 1) = μ + μ) ∧
    S.regs 4 = 0 ∧ S.regs 5 = m ∧ S.regs 6 = 0 ∧ S.regs 7 = 200 * (m + n) ∧ S.regs 8 = 0

def depCost (n : ℕ) : ℕ := n * n * (n * 26 + 66) + 6
def aCost (n m : ℕ) : ℕ := n * m * (n * 52 + 126) + 6

/-- The cost bound of `prep`: `O(n³ + n²m)`. -/
def prepCost (n m : ℕ) : ℕ := depCost n + aCost n m + muCost n + coinCost m + n * 34 + 100

/-- An assignment of a constant. -/
lemma asg {P Q : State → Prop} {r c : ℕ} (hc : c < 2 ^ w)
    (h : ∀ s, P s → Q { s with regs := Function.update s.regs r c }) :
    Triple w p ω P (.assign r (.const c)) (fun o s => o = .normal ∧ Q s) 2 :=
  X_of fun s hs => X_fin (X_assign (ev_const hc)) ⟨rfl, h s hs⟩ (by simp [Expr.size])

lemma Base.upd {s : State} (h : Base G T L RB a₀ s) {r : ℕ} (hr : r < 20 ∨ 32 < r) (c : ℕ) :
    Base G T L RB a₀ { s with regs := Function.update s.regs r c } :=
  Base.frame h (fun i hi hi' => by simp [show i ≠ r by omega]) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) rfl

theorem asgList_triple : ∀ (l : List (ℕ × ℕ)) (S : State), (∀ x ∈ l, x.2 < 2 ^ w) →
    Triple w p ω (· = S) (asgList l)
      (fun o s => o = .normal ∧ s = { S with regs := applyRegs l S.regs }) (3 * l.length + 1)
  | [], S, _ => triple_conseq X_nop (fun _ h => h) (fun o x ⟨ho, hx⟩ => ⟨ho, by rw [hx]; rfl⟩)
      (by simp)
  | x :: l, S, h => by
    have ih := asgList_triple l { S with regs := Function.update S.regs x.1 x.2 }
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine triple_conseq (X_seq (X_assign (r := x.1) (ev_const (h x (by simp)))) ih)
      (fun _ h => h) (fun o y ⟨ho, hy⟩ => ⟨ho, by rw [hy]; rfl⟩)
      (by simp [Expr.size]; omega)

theorem setRegs_triple (pl : PLay n m L RB w) :
    Triple w p ω (PIn G T L RB a₀) (setRegs n m L RB)
      (fun o s => o = .normal ∧ I1 G T L RB a₀ n s) 43 := by
  have hw := pl.sel.hw; have pb := pl.sel.pb; have eb := pl.sel.eb; have sb := pl.sel.sb
  have db := pl.sel.db; have ubb := pl.sel.ub; have s0 := pl.sel.s0; have an := pl.sel.an
  have e0 := pl.sel.e0; have ab := pl.sel.ab; have rb := pl.rb
  apply X_of
  rintro S ⟨hP, hE, hC, hpos⟩
  have hc : ∀ x ∈ regList n m L RB, x.2 < 2 ^ w := by
    intro x hx
    simp only [regList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only; omega
  refine triple_conseq (asgList_triple _ S hc) (fun _ h => h) (fun o x ⟨ho, hx⟩ => ?_)
    (by simp [regList])
  subst hx
  refine ⟨ho, le_rfl, by simp [regList, applyRegs], ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, hP, hE, hC, hpos⟩, fun v hv => absurd hv (by omega)⟩
  all_goals simp [regList, applyRegs]

theorem prep_triple (pl : PLay n m L RB w) (hT : (univ : Finset T.TEdge).Nonempty) :
    Triple w p ω (PIn G T L RB a₀) (prep n m L RB)
      (fun o s => o = .normal ∧ PostP G T L RB a₀ (retained G T hT) s) (prepCost n m) := by
  have hw := pl.sel.hw; have e0 := pl.sel.e0; have hC := pl.hC
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hm : m < 2 ^ w := by have := pl.sel.eb; omega
  set μ := retained G T hT with hμ
  -- the bridges between the loops
  have b12 : Triple w p ω (I1 G T L RB a₀ 0) (.assign 1 (.const 0))
      (fun o s => o = .normal ∧ I2 G T L RB a₀ (n * n) s) 2 :=
    asg (by omega) fun s ⟨_, _, hB, hT1⟩ =>
      ⟨le_rfl, by simp, hB.upd (by omega) 0, fun v => by
        have := hT1 v (by have := v.2; omega)
        exact ⟨by simpa [cnt_zero] using this.1, this.2.1, this.2.2⟩⟩
  have b23 : Triple w p ω (I2 G T L RB a₀ 0) (.assign 1 (.const 0))
      (fun o s => o = .normal ∧ I3 G T L RB a₀ (n * m) s) 2 :=
    asg (by omega) fun s ⟨_, _, hB, hT2⟩ =>
      ⟨le_rfl, by simp, hB.upd (by omega) 0, fun v => by
        have := hT2 v
        refine ⟨?_, this.2.1, ?_⟩
        · show s.mem _ = _; rw [this.1, Nat.sub_zero, cnt_full]
        · show s.rmem _ = _; rw [this.2.2, Nat.sub_self, psum_zero]⟩
  have b34 : Triple w p ω (I3 G T L RB a₀ 0) (.seq (.assign 1 (.const 0)) (.assign 45 (.const 0)))
      (fun o s => o = .normal ∧ I4 G T L RB a₀ n s) 5 := by
    have h1 := asg (w := w) (p := p) (ω := ω) (P := I3 G T L RB a₀ 0)
      (Q := fun s => Base G T L RB a₀ s ∧ Tabs G T L s ∧ s.regs 1 = 0) (r := 1) (c := 0)
      (by omega) fun s ⟨_, _, hB, hT3⟩ =>
        ⟨hB.upd (by omega) 0, fun v => by
          have := hT3 v
          refine ⟨this.1, this.2.1, ?_⟩
          show s.rmem _ = _; rw [this.2.2, Nat.sub_zero, psum_full], by simp⟩
    have h2 := asg (w := w) (p := p) (ω := ω)
      (P := fun s => Base G T L RB a₀ s ∧ Tabs G T L s ∧ s.regs 1 = 0)
      (Q := I4 G T L RB a₀ n) (r := 45) (c := 0) (by omega) fun s ⟨hB, hT4, h1⟩ =>
        ⟨le_rfl, by simp [h1], hB.upd (by omega) 0, hT4, by
          have : ¬ Ex45 T 0 := fun ⟨v, hv, _⟩ => by omega
          simp [ind, this], fun ⟨v, hv, _⟩ => absurd hv (by omega)⟩
    exact triple_seq h1 h2
  have b45 : Triple w p ω (I4 G T L RB a₀ 0) (.assign 1 (.const 0))
      (fun o s => o = .normal ∧ I5 G T L RB a₀ μ m s) 2 :=
    asg (by omega) fun s ⟨_, _, hB, hT4, _, hmin⟩ => by
      have hE : Ex45 T (n - 0) := by
        obtain ⟨e, _⟩ := hT
        exact ⟨e.1, by have := e.1.2; omega, e.2⟩
      have hmu : s.rregs 77 = μ := by
        obtain ⟨⟨v, _, hvr, hx⟩, hall⟩ := hmin hE
        rw [hμ, retained]
        apply le_antisymm
        · exact Finset.le_inf' _ _ fun e _ => by
            rw [A_eq_cutCap G T e]; exact hall e.1 (by have := e.1.2; omega) e.2
        · calc univ.inf' hT (treePathSystem G T).A ≤ (treePathSystem G T).A ⟨v, hvr⟩ :=
                Finset.inf'_le _ (mem_univ _)
            _ = s.rregs 77 := by rw [A_eq_cutCap G T, hx]
      exact ⟨le_rfl, by simp, hB.upd (by omega) 0, hT4, hmu, fun a ha => absurd ha (by omega)⟩
  have bfin : Triple w p ω (I5 G T L RB a₀ μ 0) (finRegs n m)
      (fun o s => o = .normal ∧ PostP G T L RB a₀ μ s) 14 := by
    apply X_of
    rintro s ⟨_, _, hB, hT5, h77, hcoin⟩
    refine X_fin (X_seq (X_assign (r := 4) (ev_const (c := 0) (by omega)))
      (X_seq (X_assign (r := 5) (ev_const (c := m) hm))
      (X_seq (X_assign (r := 6) (ev_const (c := 0) (by omega)))
      (X_seq (X_assign (r := 7) (ev_const (c := 200 * (m + n)) hC))
      (X_assign (r := 8) (ev_const (c := 0) (by omega))))))) ?_ (by simp [Expr.size])
    refine ⟨rfl, Base.frame hB (fun i hi hi' => ?_) (fun _ => rfl) (fun _ _ _ => rfl)
      (fun _ => rfl) rfl, hT5, h77, fun a => hcoin a (by have := a.2; omega), by simp, by simp,
      by simp, by simp, by simp⟩
    simp [show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega,
      show i ≠ 8 by omega]
  -- the chain
  have hcoin := triple_seq (coinLoop_triple (w := w) (p := p) (ω := ω) (G := G) (T := T)
    (a₀ := a₀) pl μ) bfin
  have hmu := triple_seq (muLoop_triple (w := w) (p := p) (ω := ω) (G := G) (T := T) (a₀ := a₀) pl)
    (triple_seq b45 hcoin)
  have hA : Triple w p ω (I3 G T L RB a₀ (n * m)) aLoop
      (fun o s => o = .normal ∧ I3 G T L RB a₀ 0 s) (aCost n m) :=
    aLoop_triple (w := w) (p := p) (ω := ω) (G := G) (T := T) (a₀ := a₀) pl
  have hD : Triple w p ω (I2 G T L RB a₀ (n * n)) depLoop
      (fun o s => o = .normal ∧ I2 G T L RB a₀ 0 s) (depCost n) :=
    depLoop_triple (w := w) (p := p) (ω := ω) (G := G) (T := T) (a₀ := a₀) pl
  have ha := triple_seq hA (triple_seq b34 hmu)
  have hd := triple_seq hD (triple_seq b23 ha)
  have hi := triple_seq (initLoop_triple (w := w) (p := p) (ω := ω) (G := G) (T := T) (a₀ := a₀) pl)
    (triple_seq b12 hd)
  have hall := triple_seq (setRegs_triple (w := w) (p := p) (ω := ω) (G := G) (T := T)
    (a₀ := a₀) pl) hi
  exact triple_conseq hall (fun s hs => hs) (fun o s h => h)
    (by unfold prepCost; omega)

end Prep

end

end ExactMinCut.Section05.Alg1Full

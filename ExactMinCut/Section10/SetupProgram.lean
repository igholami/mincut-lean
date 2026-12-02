import Mathlib
import ExactMinCut.Model.Programs.ConnectedComponents
import ExactMinCut.Section10.RunningTime

/-!
# The setup phase on the machine, in linear time (discharging `hSetup`)

Paper reference: §2.5 ("Work caps": before randomized work, store a nontrivial cut and its exact
capacity at the top level), §10.3 ("A table of ceiling binary logarithms for all integers through
`n` can be built in linear time by doubling interval endpoints … the table is reused by all
trials"), §10.4 ("First compute a nontrivial original cut and its exact value"), (26) (the depth
`s(n)`).

`Section10/RunningTime.lean` takes the setup cost as the hypothesis `hSetup : setup ≤ c_S(m+n)`.
This file gives a verified machine program for the deterministic setup and proves its cost is
linear, so the running-time compositions can be instantiated with the program's actual cost in
place of that hypothesis.

**Input layout** (the convention of `Model/Programs/ConnectedComponents.lean` and
`Model/Programs/MAOrder.lean`). A multigraph `G` on `Fin n` with edges `Fin m`; edge `j` has its
endpoints at word addresses `2j`, `2j+1` (`EdgesIn G`) and its capacity at real address `j`.
Registers `0 = n`, `1 = m`, `2 = T` with `2m ≤ T` (the table base).

**Program** `setupProg` (three phases, constant work per loop iteration):
1. `cutProg`: scan the edges and add up (with real additions only) the capacities of the edges
   with exactly one endpoint equal to vertex `0`; store the sum at real address `m`. This is the
   exact capacity of the nontrivial cut `{0}` (`n ≥ 2`).
2. `tabProg`: the table `mem[T + x] = ⌈log₂ x⌉` for all `x ≤ n`, built by
   `⌈log₂ x⌉ = ⌈log₂ ⌈x/2⌉⌉ + 1` (`x ≥ 2`): one table access per entry.
3. `depProg`: iterate `v ↦ max 2 (mem[T + v])` from `v = n` until `v = 2` (after at least one
   step), counting the steps in register `5`: this is the depth `s(n)` of (26), using only table
   accesses.

## Main results

* `setupProg_triple`: from any state holding the input, with `n ≥ 2`, `2m ≤ T` and
  `T + n + 2 < 2^w`, the program halts normally with
  * `rmem m = G.cutCap S0` where `S0 = {0}` is a cut (`isCut_S0`),
  * `mem (T + x) = Nat.clog 2 x` for every `x ≤ n`,
  * register `5` equal to `depth n`,
  * the input (edges and capacities) unchanged,

  at cost at most `100 (m + n)`.
* `depth_le_self`: `s(n) ≤ n` for `n ≥ 2` (used in the cost bound).
* `theorem_1_1_work_setupProg`, `theorem_1_2_work_setupProg`: `theorem_1_1_work` and
  `theorem_1_2_work` with the hypothesis `hSetup` discharged: the setup term is the cost of an
  actual run of `setupProg` (whose outputs are as above), and the constant `c_S` is `100`.

Not covered here: the paper's cap fallback additionally stores a spanning tree of each connected
input; the component-labelling part is verified separately in linear time
(`Model/Programs/ComponentsLinear.lean`, `CCLin.componentsLin_triple`), but is not composed into
`setupProg`.
-/

namespace ExactMinCut.Section10.SetupProg

open Finset ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs

/-! ### Concrete-state helpers -/

section X

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem X_of {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : ∀ st, P st → Triple w p ω (· = st) s Q B) : Triple w p ω P s Q B :=
  fun st hP => h st hP st rfl

theorem X_assign {st : State} {r : ℕ} {e : Expr} {v : ℕ} (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.assign r e)
      (fun o st' => o = .normal ∧ st' = { st with regs := Function.update st.regs r v })
      (e.size + 1) :=
  triple_conseq (triple_assign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_rassign {st : State} {r : ℕ} {e : RExpr} {v : ℝ} (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.rassign r e)
      (fun o st' => o = .normal ∧ st' = { st with rregs := Function.update st.rregs r v })
      (e.size + 1) :=
  triple_conseq (triple_rassign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_store {st : State} {a e : Expr} {x v : ℕ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.store a e)
      (fun o st' => o = .normal ∧
        st' = { st with mem := Function.update st.mem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_store a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_rstore {st : State} {a : Expr} {e : RExpr} {x : ℕ} {v : ℝ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.rstore a e)
      (fun o st' => o = .normal ∧
        st' = { st with rmem := Function.update st.rmem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_rstore a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_seq {st st₁ : State} {s t : Stmt} {Q : Outcome → State → Prop} {B₁ B₂ : ℕ}
    (h₁ : Triple w p ω (· = st) s (fun o x => o = .normal ∧ x = st₁) B₁)
    (h₂ : Triple w p ω (· = st₁) t Q B₂) : Triple w p ω (· = st) (.seq s t) Q (B₁ + B₂ + 1) :=
  triple_seq h₁ h₂

theorem X_condT {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B v : ℕ}
    (he : e.eval w st = some v) (hv : v ≠ 0) (hs : Triple w p ω (· = st) s Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have ht : Triple w p ω (fun x => x = st ∧ e.eval w x = some 0) t Q 0 := by
    rintro x ⟨rfl, h0⟩; rw [he] at h0; exact absurd (Option.some_injective _ h0) hv
  have := triple_cond (Q := Q) (triple_conseq hs (fun x hx => hx.1) (fun _ _ h => h) le_rfl) ht
    (fun x hx => ⟨v, hx ▸ he⟩)
  simpa using this

theorem X_condF {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (he : e.eval w st = some 0) (ht : Triple w p ω (· = st) t Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have hs : Triple w p ω (fun x => x = st ∧ ∃ v, e.eval w x = some v ∧ v ≠ 0) s Q 0 := by
    rintro x ⟨rfl, v, hv, hv0⟩; rw [he] at hv; exact absurd (Option.some_injective _ hv).symm hv0
  have := triple_cond (Q := Q) hs (triple_conseq ht (fun x hx => hx.1) (fun _ _ h => h) le_rfl)
    (fun x hx => ⟨0, hx ▸ he⟩)
  simpa using this

theorem X_nop {st : State} :
    Triple w p ω (· = st) .nop (fun o x => o = .normal ∧ x = st) 1 :=
  triple_conseq (triple_nop _) (fun _ hx => ⟨rfl, hx⟩) (fun _ _ h => h) le_rfl

theorem X_fin {st st' : State} {s : Stmt} {Q : Outcome → State → Prop} {B B' : ℕ}
    (h : Triple w p ω (· = st) s (fun o x => o = .normal ∧ x = st') B) (hQ : Q .normal st')
    (hB : B ≤ B') : Triple w p ω (· = st) s Q B' :=
  triple_conseq h (fun _ h => h) (fun _ _ ⟨ho, hx⟩ => ho ▸ hx ▸ hQ) hB

end X

/-! ### The program -/

/-- `1` iff exactly one endpoint of edge `reg 10` is vertex `0`. -/
def crossE : Expr :=
  .bin .xor (.bin .eq (.load (.bin .add (.reg 10) (.reg 10))) (.const 0))
    (.bin .eq (.load (.bin .add (.bin .add (.reg 10) (.reg 10)) (.const 1))) (.const 0))

/-- One edge of the cut scan. -/
def cutBody : Stmt :=
  .seq (.cond crossE (.rassign 0 (.add (.reg 0) (.load (.reg 10)))) .nop)
    (.assign 10 (.bin .add (.reg 10) (.const 1)))

/-- The cut scan loop. -/
def cutLoop : Stmt := .loop (.bin .lt (.reg 10) (.reg 1)) cutBody

/-- Phase 1: the exact capacity of the cut `{0}`, stored at real address `m`. -/
def cutProg : Stmt :=
  .seq (.seq (.rassign 0 .zero) (.assign 10 (.const 0)))
    (.seq cutLoop (.rstore (.reg 1) (.reg 0)))

/-- The table address `T + x` of the current entry. -/
def addrX : Expr := .bin .add (.reg 2) (.reg 3)

/-- One table entry: `0` for `x < 2`, else `mem[T + ⌈x/2⌉] + 1`. -/
def tabBody : Stmt :=
  .seq (.cond (.bin .lt (.reg 3) (.const 2)) (.store addrX (.const 0))
      (.store addrX (.bin .add (.load (.bin .add (.reg 2)
        (.bin .div (.bin .add (.reg 3) (.const 1)) (.const 2)))) (.const 1))))
    (.assign 3 (.bin .add (.reg 3) (.const 1)))

/-- The table loop over `x = 0, …, n`. -/
def tabLoop : Stmt := .loop (.bin .lt (.reg 3) (.bin .add (.reg 0) (.const 1))) tabBody

/-- Phase 2: the ceiling-logarithm table. -/
def tabProg : Stmt := .seq (.assign 3 (.const 0)) tabLoop

/-- Continue while no step was made yet or the current iterate is not `2`. -/
def depGuard : Expr :=
  .bin .or (.bin .eq (.reg 5) (.const 0)) (.bin .eq (.bin .eq (.reg 4) (.const 2)) (.const 0))

/-- One iterate: `v := max 2 (mem[T + v])`, `j := j + 1`. -/
def depBody : Stmt :=
  .seq (.assign 4 (.load (.bin .add (.reg 2) (.reg 4))))
    (.seq (.cond (.bin .lt (.reg 4) (.const 2)) (.assign 4 (.const 2)) .nop)
      (.assign 5 (.bin .add (.reg 5) (.const 1))))

/-- Phase 3: the depth `s(n)` in register `5`. -/
def depProg : Stmt := .seq (.seq (.assign 4 (.reg 0)) (.assign 5 (.const 0))) (.loop depGuard depBody)

/-- The whole setup. -/
def setupProg : Stmt := .seq cutProg (.seq tabProg depProg)

/-! ### Mathematical facts -/

/-- The singleton cut `{0}`. -/
def S0 (n : ℕ) : Finset (Fin n) := univ.filter fun v => (v : ℕ) = 0

/-- `{0}` is a nontrivial cut when `n ≥ 2`. -/
theorem isCut_S0 {n : ℕ} (hn : 2 ≤ n) : Multigraph.IsCut (S0 n) := by
  refine ⟨⟨⟨0, by omega⟩, by simp [S0]⟩, fun h => ?_⟩
  have : (⟨1, by omega⟩ : Fin n) ∈ S0 n := h ▸ mem_univ _
  simp [S0] at this

/-- All iterates `L_j(n)` are at most `n` (for `n ≥ 2`). -/
lemma iterLog_le_self {n : ℕ} (hn : 2 ≤ n) : ∀ j, iterLog j n ≤ n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterLog_succ]
    rcases Nat.eq_zero_or_pos (iterLog j n) with h0 | hpos
    · rw [h0]; simp; omega
    · have := clog_two_le_sub_one hpos
      exact max_le hn (by omega)

lemma not_two_of_lt_depth {n j : ℕ} (hj : 1 ≤ j) (hjd : j < depth n) : iterLog j n ≠ 2 := by
  intro h
  classical
  have := Nat.find_min (exists_iterLog_eq_two n) (m := j) (by unfold depth at hjd; convert hjd)
  exact this ⟨hj, h⟩

/-- **`s(n) ≤ n`** for `n ≥ 2`: every iterate before the depth is `> 2` and they strictly
decrease. -/
theorem depth_le_self {n : ℕ} (hn : 2 ≤ n) : depth n ≤ n := by
  have key : ∀ j, 1 ≤ j → j ≤ depth n → iterLog j n + j ≤ n + 1 := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjd
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        have h1 := iterLog_le_self hn 1
        have := clog_two_le_sub_one (y := n) (by omega)
        simp only [iterLog_succ, iterLog_zero] at h1 ⊢
        exact by
          have : max 2 (Nat.clog 2 n) ≤ n := max_le hn (by omega)
          omega
      · have hprev := ih hpos (by omega)
        have hne := not_two_of_lt_depth hpos (by omega : j < depth n)
        have hgt : 2 < iterLog j n := lt_of_le_of_ne (iterLog_two_le hpos n) (Ne.symm hne)
        have := iterLog_succ_lt hpos hgt
        omega
  have := key (depth n) (one_le_depth n) le_rfl
  rw [iterLog_depth] at this
  omega

/-! ### Phase 1: the cut scan -/

section Cut

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- Capacity of the crossing edges among the first `k`. -/
noncomputable def psum (k : ℕ) : ℝ :=
  ∑ e : Fin m, if (e : ℕ) < k ∧ G.Crosses (S0 n) e then G.cap e else 0

lemma psum_zero : psum G 0 = 0 := by simp [psum]

lemma psum_succ {k : ℕ} (hk : k < m) :
    psum G (k + 1) = psum G k + if G.Crosses (S0 n) ⟨k, hk⟩ then G.cap ⟨k, hk⟩ else 0 := by
  have h2 : (if G.Crosses (S0 n) ⟨k, hk⟩ then G.cap ⟨k, hk⟩ else 0) =
      ∑ e : Fin m, if e = ⟨k, hk⟩ then (if G.Crosses (S0 n) e then G.cap e else 0) else 0 := by
    rw [Finset.sum_ite_eq']; simp
  rw [h2, psum, psum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e = ⟨k, hk⟩
  · subst he; simp
  · have hne : (e : ℕ) ≠ k := fun h => he (Fin.ext h)
    have : (e : ℕ) < k + 1 ↔ (e : ℕ) < k := by omega
    simp [he, this]

lemma psum_all : psum G m = G.cutCap (S0 n) := by
  simp only [psum, Multigraph.cutCap, Multigraph.capOf, Multigraph.boundary, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp [e.isLt]

/-- Crossing `{0}` in terms of the endpoint values. -/
lemma crosses_S0 (e : Fin m) :
    G.Crosses (S0 n) e ↔ (((G.ends e).1 : ℕ) = 0 ↔ ¬ ((G.ends e).2 : ℕ) = 0) := by
  simp only [Multigraph.Crosses, S0, mem_filter, mem_univ, true_and]
  tauto

/-- Loop invariant of the cut scan with `k` edges left. -/
def CI (T : ℕ) (k : ℕ) (st : State) : Prop :=
  k ≤ m ∧ st.regs 10 + k = m ∧ st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 2 = T ∧
    EdgesIn G st.mem ∧ (∀ j : Fin m, st.rmem j = G.cap j) ∧ st.rregs 0 = psum G (st.regs 10)

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {T : ℕ}

lemma crossE_eval {st : State} {k : ℕ} (hI : CI G T (k + 1) st) (hTm : 2 * m ≤ T)
    (hW : T + n + 2 < 2 ^ w) :
    crossE.eval w st = some (if G.Crosses (S0 n) ⟨st.regs 10, by have := hI.2.1; omega⟩
      then 1 else 0) := by
  obtain ⟨-, h10, -, -, -, hE, -, -⟩ := hI
  have hj : st.regs 10 < m := by omega
  obtain ⟨e1, e2⟩ := hE ⟨st.regs 10, hj⟩
  have hjj : st.regs 10 + st.regs 10 = 2 * st.regs 10 := by ring
  have b1 : st.regs 10 + st.regs 10 < 2 ^ w := by omega
  have b2 : st.regs 10 + st.regs 10 + 1 < 2 ^ w := by omega
  have b3 : (1 : ℕ) < 2 ^ w := by omega
  have b4 : (0 : ℕ) < 2 ^ w := by omega
  have e1' : st.mem (st.regs 10 + st.regs 10) = ((G.ends ⟨st.regs 10, hj⟩).1 : ℕ) := by
    rw [hjj]; exact e1
  have e2' : st.mem (st.regs 10 + st.regs 10 + 1) = ((G.ends ⟨st.regs 10, hj⟩).2 : ℕ) := by
    rw [hjj]; exact e2
  by_cases c1 : ((G.ends ⟨st.regs 10, hj⟩).1 : ℕ) = 0 <;>
    by_cases c2 : ((G.ends ⟨st.regs 10, hj⟩).2 : ℕ) = 0 <;>
    simp [crosses_S0, crossE, Expr.eval, BinOp.eval, b1, b2, b3, b4, e1', e2', c1, c2]

theorem cutBody_triple (hTm : 2 * m ≤ T) (hW : T + n + 2 < 2 ^ w) (k : ℕ) :
    Triple w p ω (CI G T (k + 1)) cutBody (fun o st => o = .normal ∧ CI G T k st) 26 := by
  refine X_of fun st hI => ?_
  have hce := crossE_eval G hI hTm hW
  obtain ⟨hk, h10, h0, h1, h2, hE, hR, hS⟩ := hI
  have hj : st.regs 10 < m := by omega
  have hinc : ∀ s : State, s.regs = st.regs →
      (Expr.bin .add (.reg 10) (.const 1)).eval w s = some (st.regs 10 + 1) := by
    intro s hs
    have : st.regs 10 + 1 < 2 ^ w := by omega
    have b : (1 : ℕ) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs, this, b]
  have hcap : st.rmem (st.regs 10) = G.cap ⟨st.regs 10, hj⟩ := hR ⟨st.regs 10, hj⟩
  by_cases hc : G.Crosses (S0 n) ⟨st.regs 10, hj⟩
  · simp only [hc, ↓reduceIte] at hce
    have hre : (RExpr.add (.reg 0) (.load (.reg 10))).eval w st =
        some (st.rregs 0 + st.rmem (st.regs 10)) := by simp [RExpr.eval, Expr.eval]
    refine X_fin (X_seq (X_condT hce one_ne_zero (X_rassign hre))
      (X_assign (r := 10) (v := st.regs 10 + 1) (hinc _ rfl))) ?_ (by simp [crossE, Expr.size, RExpr.size])
    refine ⟨rfl, by omega, ?_, ?_, ?_, ?_, hE, hR, ?_⟩
    · show Function.update st.regs 10 (st.regs 10 + 1) 10 + k = m
      rw [Function.update_self]; omega
    · show Function.update st.regs 10 (st.regs 10 + 1) 0 = n
      rw [Function.update_of_ne (by decide)]; exact h0
    · show Function.update st.regs 10 (st.regs 10 + 1) 1 = m
      rw [Function.update_of_ne (by decide)]; exact h1
    · show Function.update st.regs 10 (st.regs 10 + 1) 2 = T
      rw [Function.update_of_ne (by decide)]; exact h2
    · show Function.update st.rregs 0 (st.rregs 0 + st.rmem (st.regs 10)) 0 =
        psum G (Function.update st.regs 10 (st.regs 10 + 1) 10)
      rw [Function.update_self, Function.update_self, psum_succ G hj, ← hS, hcap]
      simp [hc]
  · simp only [hc, ↓reduceIte] at hce
    refine X_fin (X_seq (X_condF hce X_nop)
      (X_assign (r := 10) (v := st.regs 10 + 1) (hinc _ rfl))) ?_ (by simp [crossE, Expr.size])
    refine ⟨rfl, by omega, ?_, ?_, ?_, ?_, hE, hR, ?_⟩
    · show Function.update st.regs 10 (st.regs 10 + 1) 10 + k = m
      rw [Function.update_self]; omega
    · show Function.update st.regs 10 (st.regs 10 + 1) 0 = n
      rw [Function.update_of_ne (by decide)]; exact h0
    · show Function.update st.regs 10 (st.regs 10 + 1) 1 = m
      rw [Function.update_of_ne (by decide)]; exact h1
    · show Function.update st.regs 10 (st.regs 10 + 1) 2 = T
      rw [Function.update_of_ne (by decide)]; exact h2
    · show st.rregs 0 = psum G (Function.update st.regs 10 (st.regs 10 + 1) 10)
      rw [Function.update_self, psum_succ G hj, hS]
      simp [hc]

/-- Output of phase 1. -/
def CO (T : ℕ) (st : State) : Prop :=
  st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 2 = T ∧ EdgesIn G st.mem ∧
    (∀ j : Fin m, st.rmem j = G.cap j) ∧ st.rmem m = G.cutCap (S0 n)

/-- The input. -/
def Pre (T : ℕ) (st : State) : Prop :=
  st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 2 = T ∧ EdgesIn G st.mem ∧
    (∀ j : Fin m, st.rmem j = G.cap j)

theorem cutProg_triple (hTm : 2 * m ≤ T) (hW : T + n + 2 < 2 ^ w) :
    Triple w p ω (Pre G T) cutProg (fun o st => o = .normal ∧ CO G T st) (30 * m + 14) := by
  have hb : (0 : ℕ) < 2 ^ w := by omega
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have hinit : Triple w p ω (Pre G T) (.seq (.rassign 0 .zero) (.assign 10 (.const 0)))
      (fun o st => o = .normal ∧ CI G T m st) 5 := by
    refine X_of fun st hP => ?_
    obtain ⟨h0, h1, h2, hE, hR⟩ := hP
    refine triple_conseq (X_seq (X_rassign (st := st) (r := 0) (e := .zero) (v := 0) rfl)
      (X_assign (r := 10) (e := .const 0) (v := 0) (by simp [Expr.eval, hb]))) (fun _ h => h)
      (fun o x ⟨ho, hx⟩ => ⟨ho, ?_⟩) (by simp [Expr.size, RExpr.size])
    subst hx
    refine ⟨le_rfl, by simp, ?_, ?_, ?_, hE, hR, by simp [psum_zero]⟩ <;>
      simp [Function.update, h0, h1, h2]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := CI G T)
    (e := .bin .lt (.reg 10) (.reg 1)) (body := cutBody) (b := 26)
    (fun k st hI => by
      obtain ⟨-, h10, -, h1, -⟩ := hI
      have hlt : st.regs 10 < st.regs 1 := by omega
      exact ⟨1, by simp [Expr.eval, BinOp.eval, hlt, b1], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨-, h10, -, h1, -⟩ := hI
      have hlt : ¬ st.regs 10 < st.regs 1 := by omega
      simp [Expr.eval, BinOp.eval, hlt, hb])
    (cutBody_triple G hTm hW) m
  have hst : Triple w p ω (CI G T 0) (.rstore (.reg 1) (.reg 0))
      (fun o st => o = .normal ∧ CO G T st) 3 := by
    refine X_of fun st hI => ?_
    obtain ⟨-, h10, h0, h1, h2, hE, hR, hS⟩ := hI
    refine X_fin (X_rstore (x := m) (v := st.rregs 0) (by simp [Expr.eval, h1])
      (by simp [RExpr.eval])) ?_ (by simp [Expr.size, RExpr.size])
    refine ⟨rfl, h0, h1, h2, hE, fun j => ?_, ?_⟩
    · simp [Function.update, (Fin.isLt j).ne, hR]
    · simp [hS, psum_all, show st.regs 10 = m by omega]
  refine triple_cost_mono (triple_seq hinit (triple_seq hloop hst)) ?_
  simp [Expr.size]
  omega

end Cut

/-! ### Phase 2: the ceiling-logarithm table -/

section Tab

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- Output of phase 2. -/
def TO (T : ℕ) (st : State) : Prop := CO G T st ∧ ∀ y ≤ n, st.mem (T + y) = Nat.clog 2 y

/-- Table invariant with `k` entries left. -/
def TI (T : ℕ) (k : ℕ) (st : State) : Prop :=
  k ≤ n + 1 ∧ st.regs 3 + k = n + 1 ∧ CO G T st ∧ ∀ y < st.regs 3, st.mem (T + y) = Nat.clog 2 y

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {T : ℕ}

lemma CO_store {st : State} (hC : CO G T st) (hTm : 2 * m ≤ T) {x v : ℕ} (hx : T ≤ x) :
    CO G T { st with mem := Function.update st.mem x v, touched := st.touch x } := by
  obtain ⟨h0, h1, h2, hE, hR, hc⟩ := hC
  refine ⟨h0, h1, h2, fun j => ?_, hR, hc⟩
  have hj := j.isLt
  obtain ⟨e1, e2⟩ := hE j
  refine ⟨?_, ?_⟩
  · show Function.update st.mem x v _ = _
    rw [Function.update_of_ne (by omega)]; exact e1
  · show Function.update st.mem x v _ = _
    rw [Function.update_of_ne (by omega)]; exact e2

lemma CO_regs {st : State} (hC : CO G T st) {r v : ℕ} (hr : 2 < r) :
    CO G T { st with regs := Function.update st.regs r v } := by
  obtain ⟨h0, h1, h2, hE, hR, hc⟩ := hC
  refine ⟨?_, ?_, ?_, hE, hR, hc⟩
  · show Function.update st.regs r v 0 = n
    rw [Function.update_of_ne (by omega)]; exact h0
  · show Function.update st.regs r v 1 = m
    rw [Function.update_of_ne (by omega)]; exact h1
  · show Function.update st.regs r v 2 = T
    rw [Function.update_of_ne (by omega)]; exact h2

theorem tabBody_triple (hTm : 2 * m ≤ T) (hW : T + n + 2 < 2 ^ w) (k : ℕ) :
    Triple w p ω (TI G T (k + 1)) tabBody (fun o st => o = .normal ∧ TI G T k st) 23 := by
  refine X_of fun st hI => ?_
  obtain ⟨hk, h3, hC, hTab⟩ := hI
  have hC' := hC
  obtain ⟨h0, h1, h2, -, -, -⟩ := hC'
  set x := st.regs 3 with hx
  have hxn : x ≤ n := by omega
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have b0 : (0 : ℕ) < 2 ^ w := by omega
  have b2 : (2 : ℕ) < 2 ^ w := by omega
  have hadr : addrX.eval w st = some (T + x) := by
    have : T + x < 2 ^ w := by omega
    simp [addrX, Expr.eval, BinOp.eval, h2, ← hx, this]
  have hinc : ∀ s : State, s.regs = st.regs →
      (Expr.bin .add (.reg 3) (.const 1)).eval w s = some (x + 1) := by
    intro s hs
    have : x + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs, ← hx, this, b1]
  -- the state after the store and the increment
  have post : ∀ v, v = Nat.clog 2 x →
      TI G T k { { st with mem := Function.update st.mem (T + x) v, touched := st.touch (T + x) }
        with regs := Function.update st.regs 3 (x + 1) } := by
    intro v hv
    refine ⟨by omega, by simp [Function.update]; omega, CO_regs G (CO_store G hC hTm
      (by omega)) (by omega), fun y hy => ?_⟩
    simp only [Function.update_self] at hy
    show Function.update st.mem (T + x) v (T + y) = _
    by_cases hyx : y = x
    · subst hyx; simp [hv]
    · rw [Function.update_of_ne (by omega)]; exact hTab y (by omega)
  by_cases hsmall : x < 2
  · have hg : (Expr.bin .lt (.reg 3) (.const 2)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, ← hx, hsmall, b1, b2]
    refine X_fin (X_seq (X_condT hg one_ne_zero (X_store hadr (v := 0) (by simp [Expr.eval, b0])))
      (X_assign (r := 3) (v := x + 1) (hinc _ rfl))) ⟨rfl, post 0 ?_⟩ (by simp [Expr.size, addrX])
    interval_cases x <;> simp
  · have hg : (Expr.bin .lt (.reg 3) (.const 2)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, ← hx, hsmall, b0, b2]
    have hy : (x + 1) / 2 < x := by omega
    have hcl : Nat.clog 2 ((x + 1) / 2) ≤ n := by
      have := clog_two_le_sub_one (y := (x + 1) / 2) (by omega)
      omega
    have hval : (Expr.bin .add (.load (.bin .add (.reg 2)
        (.bin .div (.bin .add (.reg 3) (.const 1)) (.const 2)))) (.const 1)).eval w st =
        some (Nat.clog 2 x) := by
      have e1 : x + 1 < 2 ^ w := by omega
      have e2 : (x + 1) / 2 < 2 ^ w := by omega
      have e3 : T + (x + 1) / 2 < 2 ^ w := by omega
      have e4 : Nat.clog 2 ((x + 1) / 2) + 1 < 2 ^ w := by omega
      have hcx : Nat.clog 2 x = Nat.clog 2 ((x + 1) / 2) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by omega)]
        congr 2
      simp [Expr.eval, BinOp.eval, ← hx, h2, e1, e2, e3, b1, b2, hTab _ hy, e4, hcx]
    refine X_fin (X_seq (X_condF hg (X_store hadr hval))
      (X_assign (r := 3) (v := x + 1) (hinc _ rfl))) ⟨rfl, post _ rfl⟩
      (by simp [Expr.size, addrX])

theorem tabProg_triple (hTm : 2 * m ≤ T) (hW : T + n + 2 < 2 ^ w) :
    Triple w p ω (CO G T) tabProg (fun o st => o = .normal ∧ TO G T st) (29 * n + 38) := by
  have b0 : (0 : ℕ) < 2 ^ w := by omega
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have bn : n + 1 < 2 ^ w := by omega
  have hinit : Triple w p ω (CO G T) (.assign 3 (.const 0))
      (fun o st => o = .normal ∧ TI G T (n + 1) st) 2 := by
    refine X_of fun st hC => ?_
    refine triple_conseq (X_assign (st := st) (r := 3) (e := .const 0) (v := 0)
      (by simp [Expr.eval, b0])) (fun _ h => h) (fun o x ⟨ho, hx⟩ => ⟨ho, ?_⟩)
      (by simp [Expr.size])
    subst hx
    exact ⟨le_rfl, by simp, CO_regs G hC (by omega), fun y hy => by simp at hy⟩
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := TI G T)
    (e := .bin .lt (.reg 3) (.bin .add (.reg 0) (.const 1))) (body := tabBody) (b := 23)
    (fun k st hI => by
      obtain ⟨-, h3, ⟨h0, -⟩, -⟩ := hI
      have hlt : st.regs 3 < n + 1 := by omega
      exact ⟨1, by simp [Expr.eval, BinOp.eval, h0, bn, b1, hlt], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨-, h3, ⟨h0, -⟩, -⟩ := hI
      have hlt : ¬ st.regs 3 < n + 1 := by omega
      simp [Expr.eval, BinOp.eval, h0, bn, b1, b0, hlt])
    (tabBody_triple G hTm hW) (n + 1)
  have h2 : Triple w p ω (TI G T (n + 1)) tabLoop (fun o st => o = .normal ∧ TO G T st)
      ((n + 1) * 29 + 6) := triple_conseq hloop (fun _ h => h)
    (fun o st' (h : o = .normal ∧ TI G T 0 st') => by
      obtain ⟨ho, hk, h3, hC', hT⟩ := h
      exact ⟨ho, hC', fun y hy => hT y (by omega)⟩) (by simp [Expr.size])
  exact triple_cost_mono (triple_seq hinit h2) (by omega)

end Tab

/-! ### Phase 3: the depth -/

section Dep

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- Depth invariant with `k` iterates left. -/
def DI (T : ℕ) (k : ℕ) (st : State) : Prop :=
  st.regs 5 + k = depth n ∧ st.regs 4 = iterLog (st.regs 5) n ∧ TO G T st

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {T : ℕ}

lemma TO_congr {st st' : State} (h : TO G T st) (hm : st'.mem = st.mem) (hr : st'.rmem = st.rmem)
    (h0 : st'.regs 0 = st.regs 0) (h1 : st'.regs 1 = st.regs 1) (h2 : st'.regs 2 = st.regs 2) :
    TO G T st' := by
  obtain ⟨⟨e0, e1, e2, hE, hR, hc⟩, hT⟩ := h
  refine ⟨⟨h0.trans e0, h1.trans e1, h2.trans e2, hm ▸ hE, hr ▸ hR, hr ▸ hc⟩, hm ▸ hT⟩

lemma TO_regs {st : State} (hC : TO G T st) {r v : ℕ} (hr : 2 < r) :
    TO G T { st with regs := Function.update st.regs r v } :=
  ⟨CO_regs G hC.1 hr, hC.2⟩

theorem depBody_triple (hn : 2 ≤ n) (hW : T + n + 2 < 2 ^ w) (k : ℕ) :
    Triple w p ω (DI G T (k + 1)) depBody (fun o st => o = .normal ∧ DI G T k st) 17 := by
  refine X_of fun st hI => ?_
  obtain ⟨h5, h4, hTO⟩ := hI
  have h2 := hTO.1.2.2.1
  set j := st.regs 5 with hj
  have hvn : st.regs 4 ≤ n := h4 ▸ iterLog_le_self hn j
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have b2 : (2 : ℕ) < 2 ^ w := by omega
  have hld : (Expr.load (.bin .add (.reg 2) (.reg 4))).eval w st =
      some (Nat.clog 2 (st.regs 4)) := by
    have : T + st.regs 4 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h2, this, hTO.2 _ hvn]
  set st1 : State := { st with regs := Function.update st.regs 4 (Nat.clog 2 (st.regs 4)) }
  have hinc : ∀ s : State, s.regs 5 = j →
      (Expr.bin .add (.reg 5) (.const 1)).eval w s = some (j + 1) := by
    intro s hs
    have : j + 1 < 2 ^ w := by have := depth_le_self hn; omega
    simp [Expr.eval, BinOp.eval, hs, this, b1]
  have hnext : iterLog (j + 1) n = max 2 (Nat.clog 2 (st.regs 4)) := by
    rw [iterLog_succ, h4]
  by_cases hs : Nat.clog 2 (st.regs 4) < 2
  · have hg : (Expr.bin .lt (.reg 4) (.const 2)).eval w st1 = some 1 := by
      simp [st1, Expr.eval, BinOp.eval, hs, b1, b2]
    refine X_fin (X_seq (X_assign hld) (X_seq (X_condT hg one_ne_zero
      (X_assign (r := 4) (e := .const 2) (v := 2) (by simp [Expr.eval, b2])))
      (X_assign (r := 5) (v := j + 1) (hinc _ (by simp [j]))))) ?_ (by simp [Expr.size])
    refine ⟨rfl, ?_, ?_, TO_congr G hTO rfl rfl (by simp) (by simp) (by simp)⟩
    · simp; omega
    · simp [hnext]; omega
  · have hg : (Expr.bin .lt (.reg 4) (.const 2)).eval w st1 = some 0 := by
      have b0 : (0 : ℕ) < 2 ^ w := by omega
      simp [st1, Expr.eval, BinOp.eval, hs, b0, b2]
    refine X_fin (X_seq (X_assign hld) (X_seq (X_condF hg X_nop)
      (X_assign (r := 5) (v := j + 1) (hinc _ (by simp [j]))))) ?_ (by simp [Expr.size])
    refine ⟨rfl, ?_, ?_, TO_congr G hTO rfl rfl (by simp) (by simp) (by simp)⟩
    · simp; omega
    · simp [hnext]; omega

theorem depProg_triple (hn : 2 ≤ n) (hW : T + n + 2 < 2 ^ w) :
    Triple w p ω (TO G T) depProg
      (fun o st => o = .normal ∧ TO G T st ∧ st.regs 5 = depth n) (27 * n + 16) := by
  have b0 : (0 : ℕ) < 2 ^ w := by omega
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have b2 : (2 : ℕ) < 2 ^ w := by omega
  have hinit : Triple w p ω (TO G T) (.seq (.assign 4 (.reg 0)) (.assign 5 (.const 0)))
      (fun o st => o = .normal ∧ DI G T (depth n) st) 5 := by
    refine X_of fun st hC => ?_
    have h0 := hC.1.1
    refine triple_conseq (X_seq (X_assign (st := st) (r := 4) (e := .reg 0) (v := n)
      (by simp [Expr.eval, h0])) (X_assign (r := 5) (e := .const 0) (v := 0)
      (by simp [Expr.eval, b0]))) (fun _ h => h) (fun o x ⟨ho, hx⟩ => ⟨ho, ?_⟩)
      (by simp [Expr.size])
    subst hx
    exact ⟨by simp, by simp, TO_regs G (TO_regs G hC (by omega)) (by omega)⟩
  have hd := depth_le_self hn
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := DI G T) (e := depGuard)
    (body := depBody) (b := 17)
    (fun k st hI => by
      obtain ⟨h5, h4, -⟩ := hI
      rcases Nat.eq_zero_or_pos (st.regs 5) with hz | hpos
      · refine ⟨1, ?_, one_ne_zero⟩
        by_cases h42 : st.regs 4 = 2 <;> simp [depGuard, Expr.eval, BinOp.eval, hz, b0, b1, b2, h42]
      · have hne := not_two_of_lt_depth hpos (n := n) (by omega)
        rw [← h4] at hne
        refine ⟨1, ?_, one_ne_zero⟩
        simp [depGuard, Expr.eval, BinOp.eval, hne, b0, b1, b2, hpos.ne'])
    (fun st hI => by
      obtain ⟨h5, h4, -⟩ := hI
      have hz : st.regs 5 = depth n := by omega
      have h42 : st.regs 4 = 2 := by rw [h4, hz, iterLog_depth]
      have hd0 : depth n ≠ 0 := by have := one_le_depth n; omega
      simp [depGuard, Expr.eval, BinOp.eval, hz, h42, b0, b1, b2, hd0])
    (depBody_triple G hn hW) (depth n)
  have h2 : Triple w p ω (DI G T (depth n)) (.loop depGuard depBody)
      (fun o st => o = .normal ∧ TO G T st ∧ st.regs 5 = depth n) (depth n * 27 + 10) :=
    triple_conseq hloop (fun _ h => h)
    (fun o st' (h : o = .normal ∧ DI G T 0 st') => by
      obtain ⟨ho, h5, -, hT⟩ := h
      exact ⟨ho, hT, by omega⟩) (by simp [Expr.size, depGuard])
  exact triple_cost_mono (triple_seq hinit h2) (by omega)

end Dep

/-! ### The whole setup -/

section Setup

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- The outputs of the setup: the exact capacity of the nontrivial cut `{0}` at real address `m`,
the ceiling-logarithm table at `T, …, T + n`, the depth `s(n)` in register `5`, and the input
unchanged. -/
def SetupPost (T : ℕ) (st : State) : Prop :=
  EdgesIn G st.mem ∧ (∀ j : Fin m, st.rmem j = G.cap j) ∧ st.rmem m = G.cutCap (S0 n) ∧
    (∀ x ≤ n, st.mem (T + x) = Nat.clog 2 x) ∧ st.regs 5 = depth n

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {T : ℕ}

/-- **The setup in linear time.** -/
theorem setupProg_triple (hn : 2 ≤ n) (hTm : 2 * m ≤ T) (hW : T + n + 2 < 2 ^ w) :
    Triple w p ω (Pre G T) setupProg (fun o st => o = .normal ∧ SetupPost G T st)
      (100 * (m + n)) := by
  have h := triple_seq (cutProg_triple G (p := p) (ω := ω) hTm hW)
    (triple_seq (tabProg_triple G (p := p) (ω := ω) hTm hW) (depProg_triple G (p := p) (ω := ω) hn hW))
  refine triple_conseq h (fun _ h => h) ?_ (by omega)
  rintro o st ⟨ho, ⟨⟨-, -, -, hE, hR, hc⟩, hT⟩, h5⟩
  exact ⟨ho, hE, hR, hc, hT, h5⟩

/-- An actual run of the setup with its cost. -/
theorem setupProg_run (hn : 2 ≤ n) (hTm : 2 * m ≤ T) (hW : T + n + 2 < 2 ^ w) {st : State}
    (hP : Pre G T st) :
    ∃ fuel st' c, exec w p ω fuel setupProg st = some (.normal, st', c) ∧ SetupPost G T st' ∧
      c ≤ 100 * (m + n) := by
  obtain ⟨fuel, o, st', c, he, ⟨rfl, hQ⟩, hc⟩ := setupProg_triple G (p := p) (ω := ω) hn hTm hW st hP
  exact ⟨fuel, st', c, he, hQ, hc⟩

/-- **Theorem 1.1's composition with `hSetup` discharged.** All hypotheses of
`theorem_1_1_work` except `hSetup`; the setup term is the cost `c` of an actual run of `setupProg`
(which computes a nontrivial cut with its exact capacity, the ceiling-logarithm table and the
depth), and `c_S = 100`. -/
theorem theorem_1_1_work_setupProg {h C : ℕ} (hn : 2 ≤ n) (hTm : 2 * m ≤ T)
    (hW : T + n + 2 < 2 ^ w) {st : State} (hP : Pre G T st) (hh : 1 ≤ h) (ch : Chain n h)
    {cL cO : ℝ} (hcL : 0 ≤ cL) (outer : ℕ → ℝ) (base oracle trial : ℝ) {Tr : ℕ}
    (hRounded : ∀ j < ch.J,
      outer j ≤ cL * ((m : ℝ) + ((ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2 : ℕ) : ℝ)))
    (hBase : base ≤ cL * ((m : ℝ) + ((ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 : ℕ) : ℝ)))
    (hOracle : oracle ≤ cO * ((m : ℝ) + n))
    (hTrial : trial ≤ ∑ j ∈ range ch.J, outer j + base + oracle) :
    ∃ fuel st' c, exec w p ω fuel setupProg st = some (.normal, st', c) ∧ SetupPost G T st' ∧
      ∀ total : ℝ, total ≤ Tr * trial + c →
        total ≤ Tr * (cL * (((h + 1) * m + (3 * C ^ 2 + 1) * (n * iterLog h n) +
          8 * h * C ^ 2 + 16 : ℕ) : ℝ) + cO * ((m : ℝ) + n)) + 100 * ((m : ℝ) + n) := by
  obtain ⟨fuel, st', c, he, hQ, hc⟩ := setupProg_run G (p := p) (ω := ω) hn hTm hW hP
  refine ⟨fuel, st', c, he, hQ, fun total hTot => ?_⟩
  have hcR : (c : ℝ) ≤ 100 * ((m : ℝ) + n) := by exact_mod_cast hc
  exact theorem_1_1_work hh ch hcL outer base oracle trial c total hRounded hBase hOracle hTrial
    hcR hTot

/-- **Theorem 1.2's composition with `hSetup` discharged.** As `theorem_1_2_work` with the setup
term the cost of an actual run of `setupProg` and `c_S = 100`. -/
theorem theorem_1_2_work_setupProg {C₁ : ℝ} (hn : 2 ≤ n) (hTm : 2 * m ≤ T)
    (hW : T + n + 2 < 2 ^ w) {st : State} (hP : Pre G T st) (hC₁ : 0 ≤ C₁) (trial : ℝ)
    (hTrial : trial ≤ C₁ * (((depth n : ℝ) + 1) * m + n * ((depth n : ℝ) + 1) ^ 2)) :
    ∃ fuel st' c, exec w p ω fuel setupProg st = some (.normal, st', c) ∧ SetupPost G T st' ∧
      ∀ total : ℝ, total ≤ (4000 * 1000 ^ depth n : ℕ) * trial + c →
        total ≤ 100 * ((m : ℝ) + n) + (4000 * 1000 ^ depth n : ℕ) *
            (C₁ * (((depth n : ℝ) + 1) * m + n * ((depth n : ℝ) + 1) ^ 2)) ∧
          6 * (100 * ((m : ℝ) + n) + (4000 * 1000 ^ depth n : ℕ) *
            (C₁ * (((depth n : ℝ) + 1) * m + n * ((depth n : ℝ) + 1) ^ 2))) ≤
          (6 * 100 + 24000 * 2 ^ 12 * C₁) * ((m : ℝ) + n) * 2 ^ (12 * logStar n) := by
  obtain ⟨fuel, st', c, he, hQ, hc⟩ := setupProg_run G (p := p) (ω := ω) hn hTm hW hP
  refine ⟨fuel, st', c, he, hQ, fun total hTot => ?_⟩
  have hcR : (c : ℝ) ≤ 100 * ((m : ℝ) + n) := by exact_mod_cast hc
  exact theorem_1_2_work (by omega) hC₁ (by norm_num) trial c total hTrial hcR hTot

end Setup

end ExactMinCut.Section10.SetupProg

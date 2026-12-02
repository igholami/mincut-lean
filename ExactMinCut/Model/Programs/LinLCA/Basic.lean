import Mathlib
import ExactMinCut.Model.Logic

/-!
# Proof infrastructure for the linear-time offline LCA program

Paper reference: §5.1 (the least common ancestors of the charging identity are computed with a
linear-time preprocessing, [10, §5]). This file contains no algorithm; it gives a small
symbolic-execution layer on top of `Model.exec` that the program files use.

* `den`, `Fits`: the value of a word expression ignoring overflow, and the side condition that no
  sub-expression overflows; `eval_of_fits`: then `Expr.eval` is `some (den …)`.
* `wp`, `scost`: weakest preconditions and a static cost bound for loop-free, call-free
  statements; `wp_run`: a `wp` proof gives a halting run with cost `≤ scost`.
* `Run`: a halting run with normal outcome; `Run.seq`.
* `loop_run`: the loop rule with a decreasing measure (the number of iterations need not be known
  exactly); cost `≤ μ₀ (B + |e| + 1) + |e| + 1`.
* `triple_of_run`: back to `Triple`.
-/

namespace ExactMinCut.Model.Programs.LinLCA

open ExactMinCut.Model

/-! ### Values of expressions -/

/-- The value of a word expression, ignoring the word-size check. -/
def den (st : State) : Expr → ℕ
  | .const k => k
  | .reg r => st.regs r
  | .load a => st.mem (den st a)
  | .bin op a b => op.eval (den st a) (den st b)
  | .rlt _ _ => 0
  | .rle _ _ => 0

/-- No sub-expression overflows (and no real comparisons occur). -/
def Fits (w : ℕ) (st : State) : Expr → Prop
  | .const k => k < 2 ^ w
  | .reg _ => True
  | .load a => Fits w st a
  | .bin op a b => Fits w st a ∧ Fits w st b ∧ op.eval (den st a) (den st b) < 2 ^ w
  | .rlt _ _ => False
  | .rle _ _ => False

theorem eval_of_fits {w : ℕ} {st : State} : ∀ (e : Expr), Fits w st e →
    e.eval w st = some (den st e)
  | .const k, h => by simp only [Fits] at h; simp [Expr.eval, den, h]
  | .reg r, _ => rfl
  | .load a, h => by
    simp only [Fits] at h
    simp [Expr.eval, den, eval_of_fits a h]
  | .bin op a b, h => by
    simp only [Fits] at h
    obtain ⟨ha, hb, hv⟩ := h
    simp [Expr.eval, den, eval_of_fits a ha, eval_of_fits b hb, hv]
  | .rlt _ _, h => by simp [Fits] at h
  | .rle _ _, h => by simp [Fits] at h

/-! ### Runs -/

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (w p ω) in
/-- A halting run with normal outcome, final state `st'` and cost `c`. -/
def Run (s : Stmt) (st st' : State) (c : ℕ) : Prop :=
  ∃ n, exec w p ω n s st = some (.normal, st', c)

lemma Run.seq {s t : Stmt} {st st1 st2 : State} {c1 c2 : ℕ}
    (h1 : Run w p ω s st st1 c1) (h2 : Run w p ω t st1 st2 c2) :
    Run w p ω (.seq s t) st st2 (c1 + c2 + 1) := by
  obtain ⟨n1, e1⟩ := h1; obtain ⟨n2, e2⟩ := h2
  exact ⟨max n1 n2 + 1, exec_seq_normal (exec_mono (le_max_left _ _) e1)
    (exec_mono (le_max_right _ _) e2)⟩

lemma Run.loop_exit {e : Expr} {b : Stmt} {st : State}
    (he : e.eval w st = some 0) : Run w p ω (.loop e b) st st (e.size + 1) :=
  ⟨1, exec_loop_exit (n := 0) he⟩

lemma Run.loop_iter {e : Expr} {b : Stmt} {st st1 st2 : State} {v c1 c2 : ℕ}
    (he : e.eval w st = some v) (hv : v ≠ 0) (h1 : Run w p ω b st st1 c1)
    (h2 : Run w p ω (.loop e b) st1 st2 c2) :
    Run w p ω (.loop e b) st st2 (e.size + c1 + c2 + 1) := by
  obtain ⟨n1, e1⟩ := h1; obtain ⟨n2, e2⟩ := h2
  exact ⟨max n1 n2 + 1, exec_loop_iter he hv (exec_mono (le_max_left _ _) e1)
    (exec_mono (le_max_right _ _) e2)⟩

/-- A run that reaches some state satisfying `Q` gives a triple. -/
theorem triple_of_run {P : State → Prop} {s : Stmt} {Q : State → Prop} {B : ℕ}
    (h : ∀ st, P st → ∃ st' c, Run w p ω s st st' c ∧ Q st' ∧ c ≤ B) :
    Triple w p ω P s (fun o st => o = .normal ∧ Q st) B := by
  intro st hP
  obtain ⟨st', c, ⟨n, he⟩, hQ, hc⟩ := h st hP
  exact ⟨n, .normal, st', c, he, ⟨rfl, hQ⟩, hc⟩

/-- A triple gives a run. -/
theorem run_of_triple {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω P s Q B) (hQ : ∀ o st, Q o st → o = .normal) {st : State} (hP : P st) :
    ∃ st' c, Run w p ω s st st' c ∧ Q .normal st' ∧ c ≤ B := by
  obtain ⟨n, o, st', c, he, hq, hc⟩ := h st hP
  obtain rfl := hQ o st' hq
  exact ⟨st', c, ⟨n, he⟩, hq, hc⟩

/-! ### Weakest preconditions of straight-line code -/

variable (w) in
/-- Weakest precondition of a loop-free, call-free statement for a normal halt in `Q`. -/
def wp : Stmt → (State → Prop) → State → Prop
  | .nop, Q, st => Q st
  | .assign r e, Q, st => Fits w st e ∧ Q { st with regs := Function.update st.regs r (den st e) }
  | .store a e, Q, st => Fits w st a ∧ Fits w st e ∧
      Q { st with mem := Function.update st.mem (den st a) (den st e), touched := st.touch (den st a) }
  | .seq s t, Q, st => wp s (wp t Q) st
  | .cond e s t, Q, st => Fits w st e ∧ (den st e ≠ 0 → wp s Q st) ∧ (den st e = 0 → wp t Q st)
  | _, _, _ => False

/-- Static cost bound of a loop-free statement. -/
def scost : Stmt → ℕ
  | .nop => 1
  | .assign _ e => e.size + 1
  | .store a e => a.size + e.size + 1
  | .seq s t => scost s + scost t + 1
  | .cond e s t => e.size + max (scost s) (scost t) + 1
  | _ => 0

theorem wp_run : ∀ (s : Stmt) (Q : State → Prop) (st : State), wp w s Q st →
    ∃ st' c, Run w p ω s st st' c ∧ Q st' ∧ c ≤ scost s
  | .nop, Q, st, h => ⟨st, 1, ⟨1, rfl⟩, h, le_rfl⟩
  | .assign r e, Q, st, h => by
    obtain ⟨hf, hq⟩ := h
    exact ⟨_, e.size + 1, ⟨1, by simp [exec, eval_of_fits e hf]⟩, hq, by simp [scost]⟩
  | .store a e, Q, st, h => by
    obtain ⟨ha, he, hq⟩ := h
    exact ⟨_, a.size + e.size + 1, ⟨1, by simp [exec, eval_of_fits a ha, eval_of_fits e he]⟩, hq,
      by simp [scost]⟩
  | .seq s t, Q, st, h => by
    obtain ⟨st1, c1, r1, h1, hc1⟩ := wp_run s _ st h
    obtain ⟨st2, c2, r2, h2, hc2⟩ := wp_run t Q st1 h1
    exact ⟨st2, _, r1.seq r2, h2, by simp only [scost]; omega⟩
  | .cond e s t, Q, st, h => by
    obtain ⟨hf, hs, ht⟩ := h
    by_cases h0 : den st e = 0
    · obtain ⟨st', c, ⟨n, r⟩, hq, hc⟩ := wp_run t Q st (ht h0)
      refine ⟨st', _, ⟨n + 1, exec_cond (eval_of_fits e hf) (by simpa [h0] using r)⟩, hq, ?_⟩
      have := le_max_right (scost s) (scost t)
      simp only [scost]; omega
    · obtain ⟨st', c, ⟨n, r⟩, hq, hc⟩ := wp_run s Q st (hs h0)
      refine ⟨st', _, ⟨n + 1, exec_cond (eval_of_fits e hf) (by simpa [h0] using r)⟩, hq, ?_⟩
      have := le_max_left (scost s) (scost t)
      simp only [scost]; omega
  | .rassign _ _, _, _, h => by simp [wp] at h
  | .rstore _ _, _, _, h => by simp [wp] at h
  | .flip _, _, _, h => by simp [wp] at h
  | .loop _ _, _, _, h => by simp [wp] at h
  | .call _ _ _, _, _, h => by simp [wp] at h
  | .ret _, _, _, h => by simp [wp] at h

lemma wp_mono {s : Stmt} {Q Q' : State → Prop} (hQ : ∀ st, Q st → Q' st) :
    ∀ {st}, wp w s Q st → wp w s Q' st := by
  induction s generalizing Q Q' with
  | nop => exact fun h => hQ _ h
  | assign r e => exact fun h => ⟨h.1, hQ _ h.2⟩
  | store a e => exact fun h => ⟨h.1, h.2.1, hQ _ h.2.2⟩
  | seq s t ihs iht => exact fun h => ihs (fun st h' => iht hQ h') h
  | cond e s t ihs iht => exact fun h => ⟨h.1, fun h0 => ihs hQ (h.2.1 h0), fun h0 => iht hQ (h.2.2 h0)⟩
  | _ => exact fun h => by simp [wp] at h

/-! ### The loop rule with a measure -/

/-- **Loop rule with a decreasing measure.** If from every state satisfying `I` the guard
evaluates, and when it is nonzero one run of the body (cost `≤ B`) reaches `I` again with a
smaller measure `μ`, then the loop halts in `I` with guard `0`, at cost
`≤ μ st (B + |e| + 1) + |e| + 1`. -/
theorem loop_run {I : State → Prop} {μ : State → ℕ} {e : Expr} {body : Stmt} {B : ℕ}
    (h : ∀ st, I st → ∃ v, e.eval w st = some v ∧
      (v ≠ 0 → ∃ st' c, Run w p ω body st st' c ∧ I st' ∧ μ st' < μ st ∧ c ≤ B)) :
    ∀ st, I st → ∃ st' c, Run w p ω (.loop e body) st st' c ∧ I st' ∧
      e.eval w st' = some 0 ∧ c ≤ μ st * (B + e.size + 1) + e.size + 1 := by
  intro st
  induction hm : μ st using Nat.strong_induction_on generalizing st with
  | _ M ih =>
    intro hI
    obtain ⟨v, hv, hb⟩ := h st hI
    by_cases h0 : v = 0
    · subst h0
      exact ⟨st, _, Run.loop_exit hv, hI, hv, by omega⟩
    · obtain ⟨st1, c1, r1, hI1, hμ, hc1⟩ := hb h0
      obtain ⟨st2, c2, r2, hI2, he2, hc2⟩ := ih (μ st1) (by omega) st1 rfl hI1
      refine ⟨st2, _, Run.loop_iter hv h0 r1 r2, hI2, he2, ?_⟩
      have : μ st1 * (B + e.size + 1) + (B + e.size + 1) ≤ M * (B + e.size + 1) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega

/-! ### Simp lemmas for evaluation -/

@[simp] lemma den_const (st : State) (k : ℕ) : den st (.const k) = k := rfl
@[simp] lemma den_reg (st : State) (r : ℕ) : den st (.reg r) = st.regs r := rfl
@[simp] lemma den_load (st : State) (a : Expr) : den st (.load a) = st.mem (den st a) := rfl
@[simp] lemma den_bin (st : State) (op : BinOp) (a b : Expr) :
    den st (.bin op a b) = op.eval (den st a) (den st b) := rfl

@[simp] lemma fits_const (st : State) (k : ℕ) : Fits w st (.const k) ↔ k < 2 ^ w := Iff.rfl
@[simp] lemma fits_reg (st : State) (r : ℕ) : Fits w st (.reg r) ↔ True := Iff.rfl
@[simp] lemma fits_load (st : State) (a : Expr) : Fits w st (.load a) ↔ Fits w st a := Iff.rfl
@[simp] lemma fits_bin (st : State) (op : BinOp) (a b : Expr) :
    Fits w st (.bin op a b) ↔
      Fits w st a ∧ Fits w st b ∧ op.eval (den st a) (den st b) < 2 ^ w := Iff.rfl

end ExactMinCut.Model.Programs.LinLCA

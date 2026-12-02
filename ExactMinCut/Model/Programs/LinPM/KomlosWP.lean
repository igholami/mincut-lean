import Mathlib
import ExactMinCut.Model.Programs.LinLCA.Basic

/-!
# Weakest preconditions with real registers, and a potential-based loop rule

Paper reference: §4 (computational model). Proof infrastructure for the Komlós programs
(`LinPM/KomlosProg*.lean`), extending `LinLCA/Basic.lean` (word-only straight-line code) to the
real memory and real comparisons:

* `dn`, `dr`, `Ok`, `OkR`: values of word and real expressions ignoring the word-size check, and
  the side condition that no word sub-expression overflows; `eval_of_ok`, `evalR_of_ok`.
* `wpx`, `scx`: weakest preconditions and static costs of loop-free, call-free, flip-free
  statements with real stores and real comparisons; `wpx_run`.
* `loop_pot`: the loop rule with a potential `Φ` that pays for every iteration; the cost is
  `≤ Φ st + |e| + 1`. A uniform bound is the special case `Φ = (iterations left)·(B + |e| + 1)`;
  a non-uniform one (an outer loop whose iterations cost differently) needs the general form.
-/

namespace ExactMinCut.Model.Programs.LinPM

noncomputable section

open ExactMinCut.Model ExactMinCut.Model.Programs.LinLCA

/-! ### Values of expressions -/

mutual
/-- The value of a word expression, ignoring the word-size check. -/
def dn (st : State) : Expr → ℕ
  | .const k => k
  | .reg r => st.regs r
  | .load a => st.mem (dn st a)
  | .bin op a b => op.eval (dn st a) (dn st b)
  | .rlt a b => if dr st a < dr st b then 1 else 0
  | .rle a b => if dr st a ≤ dr st b then 1 else 0

/-- The value of a real expression. -/
def dr (st : State) : RExpr → ℝ
  | .zero => 0
  | .reg r => st.rregs r
  | .load a => st.rmem (dn st a)
  | .add a b => dr st a + dr st b
  | .sub a b => dr st a - dr st b
end

mutual
/-- No word sub-expression overflows. -/
def Ok (w : ℕ) (st : State) : Expr → Prop
  | .const k => k < 2 ^ w
  | .reg _ => True
  | .load a => Ok w st a
  | .bin op a b => Ok w st a ∧ Ok w st b ∧ op.eval (dn st a) (dn st b) < 2 ^ w
  | .rlt a b => OkR w st a ∧ OkR w st b ∧ 0 < w
  | .rle a b => OkR w st a ∧ OkR w st b ∧ 0 < w

/-- No word sub-expression of a real expression overflows. -/
def OkR (w : ℕ) (st : State) : RExpr → Prop
  | .zero => True
  | .reg _ => True
  | .load a => Ok w st a
  | .add a b => OkR w st a ∧ OkR w st b
  | .sub a b => OkR w st a ∧ OkR w st b
end

mutual
theorem eval_of_ok {w : ℕ} {st : State} : ∀ (e : Expr), Ok w st e → e.eval w st = some (dn st e)
  | .const k, h => by simp only [Ok] at h; simp [Expr.eval, dn, h]
  | .reg r, _ => rfl
  | .load a, h => by
    simp only [Ok] at h
    simp [Expr.eval, dn, eval_of_ok a h]
  | .bin op a b, h => by
    simp only [Ok] at h
    obtain ⟨ha, hb, hv⟩ := h
    simp [Expr.eval, dn, eval_of_ok a ha, eval_of_ok b hb, hv]
  | .rlt a b, h => by
    simp only [Ok] at h
    obtain ⟨ha, hb, hw⟩ := h
    simp [Expr.eval, dn, evalR_of_ok a ha, evalR_of_ok b hb, hw]
  | .rle a b, h => by
    simp only [Ok] at h
    obtain ⟨ha, hb, hw⟩ := h
    simp [Expr.eval, dn, evalR_of_ok a ha, evalR_of_ok b hb, hw]

theorem evalR_of_ok {w : ℕ} {st : State} : ∀ (e : RExpr), OkR w st e →
    e.eval w st = some (dr st e)
  | .zero, _ => rfl
  | .reg r, _ => rfl
  | .load a, h => by
    simp only [OkR] at h
    simp [RExpr.eval, dr, eval_of_ok a h]
  | .add a b, h => by
    simp only [OkR] at h
    simp [RExpr.eval, dr, evalR_of_ok a h.1, evalR_of_ok b h.2]
  | .sub a b, h => by
    simp only [OkR] at h
    simp [RExpr.eval, dr, evalR_of_ok a h.1, evalR_of_ok b h.2]
end

@[simp] lemma dn_const (st : State) (k : ℕ) : dn st (.const k) = k := by simp [dn]
@[simp] lemma dn_reg (st : State) (r : ℕ) : dn st (.reg r) = st.regs r := by simp [dn]
@[simp] lemma dn_load (st : State) (a : Expr) : dn st (.load a) = st.mem (dn st a) := by simp [dn]
@[simp] lemma dn_bin (st : State) (op : BinOp) (a b : Expr) :
    dn st (.bin op a b) = op.eval (dn st a) (dn st b) := by simp [dn]
@[simp] lemma dn_rlt (st : State) (a b : RExpr) :
    dn st (.rlt a b) = if dr st a < dr st b then 1 else 0 := by simp [dn]
@[simp] lemma dr_load (st : State) (a : Expr) : dr st (.load a) = st.rmem (dn st a) := by
  simp [dr]

@[simp] lemma ok_const (w : ℕ) (st : State) (k : ℕ) : Ok w st (.const k) ↔ k < 2 ^ w := by
  simp [Ok]
@[simp] lemma ok_reg (w : ℕ) (st : State) (r : ℕ) : Ok w st (.reg r) ↔ True := by simp [Ok]
@[simp] lemma ok_load (w : ℕ) (st : State) (a : Expr) : Ok w st (.load a) ↔ Ok w st a := by
  simp [Ok]
@[simp] lemma ok_bin (w : ℕ) (st : State) (op : BinOp) (a b : Expr) :
    Ok w st (.bin op a b) ↔ Ok w st a ∧ Ok w st b ∧ op.eval (dn st a) (dn st b) < 2 ^ w := by
  simp [Ok]
@[simp] lemma ok_rlt (w : ℕ) (st : State) (a b : RExpr) :
    Ok w st (.rlt a b) ↔ OkR w st a ∧ OkR w st b ∧ 0 < w := by simp [Ok]
@[simp] lemma okR_load (w : ℕ) (st : State) (a : Expr) : OkR w st (.load a) ↔ Ok w st a := by
  simp [OkR]

/-! ### Weakest preconditions -/

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (w) in
/-- Weakest precondition of a loop-free, call-free, flip-free statement for a normal halt in `Q`. -/
def wpx : Stmt → (State → Prop) → State → Prop
  | .nop, Q, st => Q st
  | .assign r e, Q, st => Ok w st e ∧ Q { st with regs := Function.update st.regs r (dn st e) }
  | .store a e, Q, st => Ok w st a ∧ Ok w st e ∧
      Q { st with mem := Function.update st.mem (dn st a) (dn st e), touched := st.touch (dn st a) }
  | .rstore a e, Q, st => Ok w st a ∧ OkR w st e ∧
      Q { st with rmem := Function.update st.rmem (dn st a) (dr st e),
                  touched := st.touch (dn st a) }
  | .seq s t, Q, st => wpx s (wpx t Q) st
  | .cond e s t, Q, st => Ok w st e ∧ (dn st e ≠ 0 → wpx s Q st) ∧ (dn st e = 0 → wpx t Q st)
  | _, _, _ => False

/-- Static cost bound of a loop-free statement. -/
def scx : Stmt → ℕ
  | .nop => 1
  | .assign _ e => e.size + 1
  | .store a e => a.size + e.size + 1
  | .rstore a e => a.size + e.size + 1
  | .seq s t => scx s + scx t + 1
  | .cond e s t => e.size + max (scx s) (scx t) + 1
  | _ => 0

theorem wpx_run : ∀ (s : Stmt) (Q : State → Prop) (st : State), wpx w s Q st →
    ∃ st' c, Run w p ω s st st' c ∧ Q st' ∧ c ≤ scx s
  | .nop, Q, st, h => ⟨st, 1, ⟨1, rfl⟩, h, le_rfl⟩
  | .assign r e, Q, st, h => by
    obtain ⟨hf, hq⟩ := h
    exact ⟨_, e.size + 1, ⟨1, by simp [exec, eval_of_ok e hf]⟩, hq, by simp [scx]⟩
  | .store a e, Q, st, h => by
    obtain ⟨ha, he, hq⟩ := h
    exact ⟨_, a.size + e.size + 1, ⟨1, by simp [exec, eval_of_ok a ha, eval_of_ok e he]⟩, hq,
      by simp [scx]⟩
  | .rstore a e, Q, st, h => by
    obtain ⟨ha, he, hq⟩ := h
    exact ⟨_, a.size + e.size + 1, ⟨1, by simp [exec, eval_of_ok a ha, evalR_of_ok e he]⟩, hq,
      by simp [scx]⟩
  | .seq s t, Q, st, h => by
    obtain ⟨st1, c1, r1, h1, hc1⟩ := wpx_run s _ st h
    obtain ⟨st2, c2, r2, h2, hc2⟩ := wpx_run t Q st1 h1
    exact ⟨st2, _, r1.seq r2, h2, by simp only [scx]; omega⟩
  | .cond e s t, Q, st, h => by
    obtain ⟨hf, hs, ht⟩ := h
    by_cases h0 : dn st e = 0
    · obtain ⟨st', c, ⟨n, r⟩, hq, hc⟩ := wpx_run t Q st (ht h0)
      refine ⟨st', _, ⟨n + 1, exec_cond (eval_of_ok e hf) (by simpa [h0] using r)⟩, hq, ?_⟩
      have := le_max_right (scx s) (scx t)
      simp only [scx]; omega
    · obtain ⟨st', c, ⟨n, r⟩, hq, hc⟩ := wpx_run s Q st (hs h0)
      refine ⟨st', _, ⟨n + 1, exec_cond (eval_of_ok e hf) (by simpa [h0] using r)⟩, hq, ?_⟩
      have := le_max_left (scx s) (scx t)
      simp only [scx]; omega
  | .rassign _ _, _, _, h => by simp [wpx] at h
  | .flip _, _, _, h => by simp [wpx] at h
  | .loop _ _, _, _, h => by simp [wpx] at h
  | .call _ _ _, _, _, h => by simp [wpx] at h
  | .ret _, _, _, h => by simp [wpx] at h

/-! ### The loop rule with a potential -/

/-- **Loop rule with a potential.** If from every state satisfying `I` the guard evaluates, and
when it is nonzero one run of the body (cost `c`) reaches `I` again with
`Φ st' + c + |e| + 1 ≤ Φ st`, then the loop halts in `I` with guard `0`, at cost
`≤ Φ st + |e| + 1`. -/
theorem loop_pot {I : State → Prop} {Φ : State → ℕ} {e : Expr} {body : Stmt}
    (h : ∀ st, I st → ∃ v, e.eval w st = some v ∧
      (v ≠ 0 → ∃ st' c, Run w p ω body st st' c ∧ I st' ∧ Φ st' + c + e.size + 1 ≤ Φ st)) :
    ∀ st, I st → ∃ st' c, Run w p ω (.loop e body) st st' c ∧ I st' ∧
      e.eval w st' = some 0 ∧ c ≤ Φ st + e.size + 1 := by
  intro st
  induction hm : Φ st using Nat.strong_induction_on generalizing st with
  | _ M ih =>
    intro hI
    obtain ⟨v, hv, hb⟩ := h st hI
    by_cases h0 : v = 0
    · subst h0
      exact ⟨st, _, Run.loop_exit hv, hI, hv, by omega⟩
    · obtain ⟨st1, c1, r1, hI1, hc1⟩ := hb h0
      obtain ⟨st2, c2, r2, hI2, he2, hc2⟩ := ih (Φ st1) (by omega) st1 rfl hI1
      exact ⟨st2, _, Run.loop_iter hv h0 r1 r2, hI2, he2, by omega⟩

end

end ExactMinCut.Model.Programs.LinPM

import Mathlib
import ExactMinCut.Model.Machine

/-!
# Basic execution lemmas for the machine

* `exec_succ`: more fuel never changes a result that is not `none` (fuel only bounds depth).
* `exec_mono`: the same for any larger fuel.
* Unfolding lemmas for each statement form.

These are theorems about `Model.exec`; they add nothing to the trusted base.
-/

namespace ExactMinCut.Model

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-! ### One-level equation lemmas -/

theorem exec_seq_eq (n : ℕ) (s t : Stmt) (st : State) :
    exec w p ω (n + 1) (.seq s t) st =
      match exec w p ω n s st with
      | none => none
      | some (.returned v, st', c) => some (.returned v, st', c + 1)
      | some (.normal, st', c) =>
        match exec w p ω n t st' with
        | none => none
        | some (o, st'', c') => some (o, st'', c + c' + 1) := rfl

theorem exec_cond_eq (n : ℕ) (e : Expr) (s t : Stmt) (st : State) :
    exec w p ω (n + 1) (.cond e s t) st =
      match e.eval w st with
      | none => none
      | some v =>
        match exec w p ω n (if v = 0 then t else s) st with
        | none => none
        | some (o, st', c) => some (o, st', e.size + c + 1) := rfl

theorem exec_loop_eq (n : ℕ) (e : Expr) (body : Stmt) (st : State) :
    exec w p ω (n + 1) (.loop e body) st =
      match e.eval w st with
      | none => none
      | some v =>
        if v = 0 then some (.normal, st, e.size + 1) else
        match exec w p ω n body st with
        | none => none
        | some (.returned u, st', c) => some (.returned u, st', e.size + c + 1)
        | some (.normal, st', c) =>
          match exec w p ω n (.loop e body) st' with
          | none => none
          | some (o, st'', c') => some (o, st'', e.size + c + c' + 1) := rfl

theorem exec_call_eq (n : ℕ) (r f : ℕ) (args : List Expr) (st : State) :
    exec w p ω (n + 1) (.call r f args) st =
      match evalArgs w st args, p.procs[f]? with
      | some vs, some body =>
        match exec w p ω n body
            { st with regs := fun i => vs.getD i 0, rregs := fun _ => 0 } with
        | none => none
        | some (o, st', c) =>
          let u := match o with
            | .returned u => u
            | .normal => 0
          some (.normal,
            { st' with regs := Function.update st.regs r u, rregs := st.rregs },
            argsSize args + c + 1)
      | _, _ => none := rfl

/-- One more unit of fuel preserves any successful result. -/
theorem exec_succ : ∀ (n : ℕ) (s : Stmt) (st : State) (r : Outcome × State × ℕ),
    exec w p ω n s st = some r → exec w p ω (n + 1) s st = some r := by
  intro n
  induction n with
  | zero => intro s st r h; simp [exec] at h
  | succ n ih =>
    intro s st r h
    cases s with
    | nop => simpa [exec] using h
    | assign r e => simpa [exec] using h
    | rassign r e => simpa [exec] using h
    | store a e => simpa [exec] using h
    | rstore a e => simpa [exec] using h
    | flip r => simpa [exec] using h
    | ret e => simpa [exec] using h
    | seq s t =>
      rw [exec_seq_eq] at h ⊢
      split at h
      next => simp at h
      next v st' c h1 => rw [ih _ _ _ h1]; exact h
      next st' c h1 =>
        rw [ih _ _ _ h1]
        dsimp only
        split at h
        next => simp at h
        next o st'' c' h2 => rw [ih _ _ _ h2]; exact h
    | cond e s t =>
      rw [exec_cond_eq] at h ⊢
      split at h
      next => simp at h
      next v he =>
        try rw [he]
        try dsimp only
        split at h
        next => simp at h
        next o st' c h1 => rw [ih _ _ _ h1]; exact h
    | loop e body =>
      rw [exec_loop_eq] at h ⊢
      split at h
      next => simp at h
      next v he =>
        try rw [he]
        try dsimp only
        split_ifs at h ⊢ with hv
        · exact h
        · split at h
          next => simp at h
          next u st' c h1 => rw [ih _ _ _ h1]; exact h
          next st' c h1 =>
            rw [ih _ _ _ h1]
            dsimp only
            split at h
            next => simp at h
            next o st'' c' h2 => rw [ih _ _ _ h2]; exact h
    | call r f args =>
      rw [exec_call_eq] at h ⊢
      split at h
      next vs body ha hb =>
        try rw [ha, hb]
        try dsimp only
        split at h
        next => simp at h
        next o st' c h1 => rw [ih _ _ _ h1]; exact h
      next => simp at h

/-- Any larger fuel preserves a successful result. -/
theorem exec_mono {n m : ℕ} (hnm : n ≤ m) {s : Stmt} {st : State} {r : Outcome × State × ℕ}
    (h : exec w p ω n s st = some r) : exec w p ω m s st = some r := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact exec_succ m s st r ih

/-! ### Unfolding lemmas -/

theorem exec_seq_normal {n : ℕ} {s t : Stmt} {st st' st'' : State} {c c' : ℕ} {o : Outcome}
    (h1 : exec w p ω n s st = some (.normal, st', c))
    (h2 : exec w p ω n t st' = some (o, st'', c')) :
    exec w p ω (n + 1) (.seq s t) st = some (o, st'', c + c' + 1) := by
  rw [exec_seq_eq, h1]; simp only [h2]

theorem exec_cond {n : ℕ} {e : Expr} {s t : Stmt} {st st' : State} {v c : ℕ} {o : Outcome}
    (he : e.eval w st = some v) (h1 : exec w p ω n (if v = 0 then t else s) st = some (o, st', c)) :
    exec w p ω (n + 1) (.cond e s t) st = some (o, st', e.size + c + 1) := by
  rw [exec_cond_eq, he]; simp only [h1]

theorem exec_loop_exit {n : ℕ} {e : Expr} {body : Stmt} {st : State}
    (he : e.eval w st = some 0) :
    exec w p ω (n + 1) (.loop e body) st = some (.normal, st, e.size + 1) := by
  rw [exec_loop_eq, he]; simp

theorem exec_loop_iter {n : ℕ} {e : Expr} {body : Stmt} {st st' st'' : State} {v c c' : ℕ}
    {o : Outcome} (he : e.eval w st = some v) (hv : v ≠ 0)
    (h1 : exec w p ω n body st = some (.normal, st', c))
    (h2 : exec w p ω n (.loop e body) st' = some (o, st'', c')) :
    exec w p ω (n + 1) (.loop e body) st = some (o, st'', e.size + c + c' + 1) := by
  rw [exec_loop_eq, he]; simp only [hv, ite_false, h1, h2]

end ExactMinCut.Model

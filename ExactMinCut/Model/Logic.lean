import Mathlib
import ExactMinCut.Model.ExecLemmas

/-!
# A cost-annotated program logic for the machine

Total-correctness triples with an explicit cost bound for the deterministic part of the model
(`Model/Machine.lean`), with the random bits `ω` fixed.

`Triple w p ω P s Q B`: from every state satisfying `P`, the statement `s` halts (for some fuel)
with outcome `o` and final state `st'` satisfying `Q o st'`, at cost at most `B`.

* Basic rules: `triple_nop`, `triple_assign`, `triple_rassign`, `triple_store`, `triple_rstore`,
  `triple_flip`, `triple_ret`.
* Structural rules: `triple_seq` (cost `B₁ + B₂ + 1`), `triple_cond`, `triple_loop` (a loop with
  an invariant indexed by the number of remaining iterations; cost `k (b + |e| + 1) + |e| + 1`).
* Consequence, cost weakening, existential pre-condition (`triple_conseq`, `triple_cost_mono`,
  `triple_exists_pre`, `triple_frame`), and the bridge to `exec` with monotone fuel
  (`Triple.exec_le`).
* Example: `countdown_triple`, a loop decrementing a register `n` times costs `≤ 7n + 2`.
-/

namespace ExactMinCut.Model

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (w p ω) in
/-- Cost-annotated total-correctness triple. -/
def Triple (P : State → Prop) (s : Stmt) (Q : Outcome → State → Prop) (B : ℕ) : Prop :=
  ∀ st, P st → ∃ n o st' c, exec w p ω n s st = some (o, st', c) ∧ Q o st' ∧ c ≤ B

/-- A triple gives an execution for every larger fuel. -/
theorem Triple.exec_le {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω P s Q B) {st : State} (hP : P st) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ o st' c, exec w p ω n s st = some (o, st', c) ∧ Q o st' ∧ c ≤ B := by
  obtain ⟨n₀, o, st', c, he, hQ, hc⟩ := h st hP
  exact ⟨n₀, fun n hn => ⟨o, st', c, exec_mono hn he, hQ, hc⟩⟩

/-! ### Structural rules -/

theorem triple_conseq {P P' : State → Prop} {s : Stmt} {Q Q' : Outcome → State → Prop}
    {B B' : ℕ} (h : Triple w p ω P s Q B) (hP : ∀ st, P' st → P st)
    (hQ : ∀ o st, Q o st → Q' o st) (hB : B ≤ B') : Triple w p ω P' s Q' B' := by
  intro st hst
  obtain ⟨n, o, st', c, he, hq, hc⟩ := h st (hP st hst)
  exact ⟨n, o, st', c, he, hQ o st' hq, hc.trans hB⟩

theorem triple_cost_mono {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop}
    {B B' : ℕ} (h : Triple w p ω P s Q B) (hB : B ≤ B') : Triple w p ω P s Q B' :=
  triple_conseq h (fun _ h => h) (fun _ _ h => h) hB

theorem triple_exists_pre {ι : Type*} {P : ι → State → Prop} {s : Stmt}
    {Q : Outcome → State → Prop} {B : ℕ} (h : ∀ i, Triple w p ω (P i) s Q B) :
    Triple w p ω (fun st => ∃ i, P i st) s Q B := by
  rintro st ⟨i, hi⟩; exact h i st hi

/-- Frame rule for an invariant `F` preserved by the final state relation. -/
theorem triple_frame {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (F : Prop) (h : Triple w p ω P s Q B) :
    Triple w p ω (fun st => P st ∧ F) s (fun o st => Q o st ∧ F) B := by
  rintro st ⟨hP, hF⟩
  obtain ⟨n, o, st', c, he, hq, hc⟩ := h st hP
  exact ⟨n, o, st', c, he, ⟨hq, hF⟩, hc⟩

/-! ### Basic statements -/

theorem triple_nop (Q : Outcome → State → Prop) :
    Triple w p ω (fun st => Q .normal st) .nop Q 1 :=
  fun st hQ => ⟨1, .normal, st, 1, rfl, hQ, le_rfl⟩

theorem triple_assign (r : ℕ) (e : Expr) (Q : Outcome → State → Prop) :
    Triple w p ω (fun st => ∃ v, e.eval w st = some v ∧
      Q .normal { st with regs := Function.update st.regs r v }) (.assign r e) Q (e.size + 1) := by
  rintro st ⟨v, he, hQ⟩
  exact ⟨1, .normal, _, e.size + 1, by simp [exec, he], hQ, le_rfl⟩

theorem triple_rassign (r : ℕ) (e : RExpr) (Q : Outcome → State → Prop) :
    Triple w p ω (fun st => ∃ v, e.eval w st = some v ∧
      Q .normal { st with rregs := Function.update st.rregs r v }) (.rassign r e) Q
      (e.size + 1) := by
  rintro st ⟨v, he, hQ⟩
  exact ⟨1, .normal, _, e.size + 1, by simp [exec, he], hQ, le_rfl⟩

theorem triple_store (a e : Expr) (Q : Outcome → State → Prop) :
    Triple w p ω (fun st => ∃ x v, a.eval w st = some x ∧ e.eval w st = some v ∧
      Q .normal { st with mem := Function.update st.mem x v, touched := st.touch x })
      (.store a e) Q (a.size + e.size + 1) := by
  rintro st ⟨x, v, ha, he, hQ⟩
  exact ⟨1, .normal, _, a.size + e.size + 1, by simp [exec, ha, he], hQ, le_rfl⟩

theorem triple_rstore (a : Expr) (e : RExpr) (Q : Outcome → State → Prop) :
    Triple w p ω (fun st => ∃ x v, a.eval w st = some x ∧ e.eval w st = some v ∧
      Q .normal { st with rmem := Function.update st.rmem x v, touched := st.touch x })
      (.rstore a e) Q (a.size + e.size + 1) := by
  rintro st ⟨x, v, ha, he, hQ⟩
  exact ⟨1, .normal, _, a.size + e.size + 1, by simp [exec, ha, he], hQ, le_rfl⟩

theorem triple_flip (r : ℕ) (hw : 0 < w) (Q : Outcome → State → Prop) :
    Triple w p ω (fun st => Q .normal
      { st with regs := Function.update st.regs r (if ω st.pos then 1 else 0),
                pos := st.pos + 1 }) (.flip r) Q 1 := by
  intro st hQ
  exact ⟨1, .normal, _, 1, by simp [exec, hw], hQ, le_rfl⟩

theorem triple_ret (e : Expr) (Q : Outcome → State → Prop) :
    Triple w p ω (fun st => ∃ v, e.eval w st = some v ∧ Q (.returned v) st) (.ret e) Q
      (e.size + 1) := by
  rintro st ⟨v, he, hQ⟩
  exact ⟨1, .returned v, st, e.size + 1, by simp [exec, he], hQ, le_rfl⟩

/-! ### Sequencing, conditionals, loops -/

/-- **Sequencing** (normal completion of the first statement). -/
theorem triple_seq {P M : State → Prop} {s t : Stmt} {Q : Outcome → State → Prop} {B₁ B₂ : ℕ}
    (h₁ : Triple w p ω P s (fun o st => o = .normal ∧ M st) B₁)
    (h₂ : Triple w p ω M t Q B₂) : Triple w p ω P (.seq s t) Q (B₁ + B₂ + 1) := by
  intro st hP
  obtain ⟨n₁, o₁, st₁, c₁, he₁, ⟨rfl, hM⟩, hc₁⟩ := h₁ st hP
  obtain ⟨n₂, o₂, st₂, c₂, he₂, hQ, hc₂⟩ := h₂ st₁ hM
  refine ⟨max n₁ n₂ + 1, o₂, st₂, c₁ + c₂ + 1, ?_, hQ, by omega⟩
  exact exec_seq_normal (exec_mono (le_max_left _ _) he₁) (exec_mono (le_max_right _ _) he₂)

/-- **Conditional.** -/
theorem triple_cond {P : State → Prop} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop}
    {B₁ B₂ : ℕ}
    (hs : Triple w p ω (fun st => P st ∧ ∃ v, e.eval w st = some v ∧ v ≠ 0) s Q B₁)
    (ht : Triple w p ω (fun st => P st ∧ e.eval w st = some 0) t Q B₂)
    (he : ∀ st, P st → ∃ v, e.eval w st = some v) :
    Triple w p ω P (.cond e s t) Q (e.size + max B₁ B₂ + 1) := by
  intro st hP
  obtain ⟨v, hv⟩ := he st hP
  by_cases h0 : v = 0
  · subst h0
    obtain ⟨n, o, st', c, hx, hQ, hc⟩ := ht st ⟨hP, hv⟩
    refine ⟨n + 1, o, st', e.size + c + 1, exec_cond hv (by simpa using hx), hQ, ?_⟩
    have := le_max_right B₁ B₂; omega
  · obtain ⟨n, o, st', c, hx, hQ, hc⟩ := hs st ⟨hP, v, hv, h0⟩
    refine ⟨n + 1, o, st', e.size + c + 1, exec_cond hv (by simpa [h0] using hx), hQ, ?_⟩
    have := le_max_left B₁ B₂; omega

/-- **Loop rule.** `I k` is the invariant with `k` iterations remaining: with `k + 1` remaining the
guard is nonzero and one run of the body (cost `≤ b`) reaches `I k`; with `0` remaining the guard
is zero. -/
theorem triple_loop {I : ℕ → State → Prop} {e : Expr} {body : Stmt} {b : ℕ}
    (hgo : ∀ k st, I (k + 1) st → ∃ v, e.eval w st = some v ∧ v ≠ 0)
    (hstop : ∀ st, I 0 st → e.eval w st = some 0)
    (hbody : ∀ k, Triple w p ω (I (k + 1)) body (fun o st => o = .normal ∧ I k st) b) (k : ℕ) :
    Triple w p ω (I k) (.loop e body) (fun o st => o = .normal ∧ I 0 st)
      (k * (b + e.size + 1) + e.size + 1) := by
  induction k with
  | zero =>
    intro st hI
    exact ⟨1, .normal, st, e.size + 1, exec_loop_exit (hstop st hI), ⟨rfl, hI⟩, by omega⟩
  | succ k ih =>
    intro st hI
    obtain ⟨v, hv, hv0⟩ := hgo k st hI
    obtain ⟨n₁, o₁, st₁, c₁, he₁, ⟨rfl, hI₁⟩, hc₁⟩ := hbody k st hI
    obtain ⟨n₂, o₂, st₂, c₂, he₂, hQ, hc₂⟩ := ih st₁ hI₁
    refine ⟨max n₁ n₂ + 1, o₂, st₂, e.size + c₁ + c₂ + 1,
      exec_loop_iter hv hv0 (exec_mono (le_max_left _ _) he₁) (exec_mono (le_max_right _ _) he₂),
      hQ, ?_⟩
    have : (k + 1) * (b + e.size + 1) = k * (b + e.size + 1) + (b + e.size + 1) := by ring
    omega

/-! ### Example: a countdown loop -/

/-- `while r ≠ 0 do r := r - 1` (the guard is `r` itself). -/
def countdown (r : ℕ) : Stmt :=
  .loop (.reg r) (.assign r (.bin .sub (.reg r) (.const 1)))

/-- **Example.** If `n < 2^w`, counting register `r` down from `n` costs at most `7n + 2` and
ends with `r = 0`. -/
theorem countdown_triple (r n : ℕ) (hw : 1 < 2 ^ w) (hn : n < 2 ^ w) :
    Triple w p ω (fun st => st.regs r = n) (countdown r)
      (fun o st => o = .normal ∧ st.regs r = 0) (n * 7 + 2) := by
  have hbody : ∀ k, Triple w p ω (fun st => st.regs r = k + 1 ∧ k + 1 ≤ n)
      (.assign r (.bin .sub (.reg r) (.const 1)))
      (fun o st => o = .normal ∧ (st.regs r = k ∧ k ≤ n)) 5 := by
    intro k
    refine triple_conseq (triple_assign r _ _) (fun st hst => ?_) (fun _ _ h => h) (by
      simp [Expr.size])
    refine ⟨k, ?_, rfl, by simp, by omega⟩
    have hk : k < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hst.1, hw, hk]
  have h := triple_loop (I := fun k st => st.regs r = k ∧ k ≤ n) (e := .reg r) (b := 5)
    (fun k st hst => ⟨k + 1, by simp [Expr.eval, hst.1], by omega⟩)
    (fun st hst => by simp [Expr.eval, hst.1]) hbody n
  refine triple_conseq h (fun _ h => ⟨h, le_rfl⟩) (fun _ _ h => ⟨h.1, h.2.1⟩) ?_
  simp [Expr.size]

end ExactMinCut.Model

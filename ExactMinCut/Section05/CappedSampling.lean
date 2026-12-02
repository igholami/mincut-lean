import Mathlib
import ExactMinCut.Section05.SharedStream

/-!
# Algorithm 1, step 2 with the abort cap — a machine program with a worst-case bound

Paper reference: §5.5, Algorithm 1, step 2: "Sample every original edge according to (2) with the
ratio coin of Lemma 4.1. If the coins together run more than `200(m+n)` iterations, abort and
return the retained cut."

**Program.** `capPass` is the sampling pass of `SamplingProgram.lean` with a global iteration
counter. Register `6` counts the ratio-coin iterations started so far, register `7` holds the cap
`C`, register `8` is the abort flag. Every ratio-coin iteration first increments the counter; if
it now exceeds `C`, the flag is set and the coin loop exits (`capBody`); otherwise it runs one
iteration of the ratio coin (`ratioBody`). The outer loop runs while `i < m` **and** the flag is
`0`.

**Results.**
* `regs_frame`: a statement that does not syntactically write word register `r` leaves it
  unchanged (used for the counter registers across `ratioBody`).
* `capPass_runs` (deterministic, for **every** bit stream `ω`): the pass halts, with cost
  `≤ 45 (C − t) + 60 k + 8` (`t` the counter, `k` the edges left; from the start,
  `≤ 45 C + 60 m + 8`, `capPass_start`); the flag is `1` iff the total number of
  coin iterations `∑_{i<m} ratioIterations (x_i, D_i) (posSeq i) ω` exceeds `C`; if the flag is `0`,
  the output bits are exactly `outBit` of `SamplingProgram.lean`.
* `capPass_cost`: from the start state (`t₀ = 0`) with `C = 200(m + n)`, every run costs at most
  `9060 (m + n) + 8` operations, whatever the bits.
* `capResult_eq`: the value Algorithm 1 computes from the final state (the retained cut if the flag
  is set, else the minimum over the candidates of the sample written in memory) equals
  `outputVec (sharedVec e ω)` of `SharedStream.lean`, the abort test there being
  `200(m+n) < ∑_a iterations`.
* `theorem_5_1_capped`: hence Theorem 5.1 holds for the capped machine program: with probability
  `> 1/10` the run's result is `λ`.
-/

namespace ExactMinCut.Model

/-- `s` may write word register `r` (syntactic over-approximation). -/
def Stmt.Writes (r : ℕ) : Stmt → Prop
  | .assign r' _ => r' = r
  | .seq s t => s.Writes r ∨ t.Writes r
  | .cond _ s t => s.Writes r ∨ t.Writes r
  | .loop _ b => b.Writes r
  | .call r' _ _ => r' = r
  | .flip r' => r' = r
  | _ => False

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Register frame.** A statement that does not write word register `r` leaves it unchanged. -/
theorem regs_frame (r : ℕ) : ∀ (n : ℕ) (s : Stmt) (st : State) (o : Outcome) (st' : State)
    (c : ℕ), exec w p ω n s st = some (o, st', c) → ¬ s.Writes r → st'.regs r = st.regs r := by
  intro n
  induction n with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ n ih =>
    intro s st o st' c h hw
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | assign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        simp only [Stmt.Writes] at hw
        simp [Function.update_of_ne (Ne.symm hw)]
    | rassign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | flip r' =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        simp only [Stmt.Writes] at hw
        simp [Function.update_of_ne (Ne.symm hw)]
      · simp at h
    | seq s t =>
      simp only [Stmt.Writes, not_or] at hw
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hw.1
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          rw [ih t st1 _ _ _ h2 hw.2, ih s st _ _ _ h1 hw.1]
    | cond e s t =>
      simp only [Stmt.Writes, not_or] at hw
      rw [exec_cond_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split at h
        · simp at h
        · rename_i o1 st1 c1 h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hw.2
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hw.1
    | loop e b =>
      have hwb : ¬ b.Writes r := hw
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; rfl
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ h1 hwb
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              rw [ih (.loop e b) st1 _ _ _ h2 hw, ih b st _ _ _ h1 hwb]
    | call r' f args =>
      simp only [Stmt.Writes] at hw
      rw [exec_call_eq] at h
      split at h
      · split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          simp [Function.update_of_ne (Ne.symm hw)]
      · simp at h
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl

end ExactMinCut.Model

namespace ExactMinCut.Section05

open ExactMinCut.Model ExactMinCut.Section04 MeasureTheory ExactMinCut.Probability
open scoped ENNReal

noncomputable section

/-! ### The capped program -/

/-- One capped ratio-coin iteration: count it; past the cap, set the flag and stop the coin. -/
def capBody : Stmt :=
  .seq (.assign 6 (.bin .add (.reg 6) (.const 1)))
    (.cond (.bin .lt (.reg 7) (.reg 6)) (.seq (.assign 8 (.const 1)) (.assign 1 (.const 0)))
      ratioBody)

/-- The capped ratio-coin loop. -/
def capLoop : Stmt := .loop (.reg 1) capBody

/-- One capped edge: load `x_i, D_i`, run the capped coin, store the bit, advance `i`. -/
def capEdge : Stmt :=
  .seq (.rassign 0 (.load (.bin .add (.reg 4) (.reg 4))))
  (.seq (.rassign 1 (.load (.bin .add (.bin .add (.reg 4) (.reg 4)) (.const 1))))
  (.seq (.assign 1 (.const 1))
  (.seq capLoop
  (.seq (.store (.reg 4) (.reg 0)) (.assign 4 (.bin .add (.reg 4) (.const 1)))))))

/-- The guard `i < m ∧ flag = 0`. -/
def capGuard : Expr := .bin .and (.bin .lt (.reg 4) (.reg 5)) (.bin .eq (.reg 8) (.const 0))

/-- The capped sampling pass. -/
def capPass : Stmt := .loop capGuard capEdge

lemma ratioBody_not_writes {r : ℕ} (hr : 4 ≤ r) : ¬ ratioBody.Writes r := by
  simp only [ratioBody, Stmt.Writes, false_or]; omega

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {x D : ℝ}

/-! ### One capped iteration -/

lemma exec_assign_of {n r : ℕ} {e : Expr} {st : State} {v : ℕ} (he : e.eval w st = some v) :
    exec w p ω (n + 1) (.assign r e) st =
      some (.normal, { st with regs := Function.update st.regs r v }, e.size + 1) := by
  simp [exec, he]

/-- Invariant of the capped coin loop at the start of iteration `k`: the ratio-coin invariant,
counter `t₀ + k`, the cap unchanged, flag `0`. -/
structure CInv (x D : ℝ) (a : ℕ) (st₀ : State) (t₀ k : ℕ) (st : State) : Prop where
  off : OffInv x D a st₀ k st
  cnt : st.regs 6 = t₀ + k
  cap : st.regs 7 = st₀.regs 7
  flag8 : st.regs 8 = 0

/-- The state after incrementing the counter. -/
def bump (st : State) : State := { st with regs := Function.update st.regs 6 (st.regs 6 + 1) }

lemma offInv_bump {a k : ℕ} {st₀ st : State} (h : OffInv x D a st₀ k st) :
    OffInv x D a st₀ k (bump st) :=
  ⟨h.num, h.den, by simp [bump, h.flag], h.pos, h.mem, h.rmem, h.touched, by simp [bump, h.r4],
    by simp [bump, h.r5]⟩

lemma exec_bump (hw : 1 ≤ w) {st : State} (h : st.regs 6 + 1 < 2 ^ w) (n : ℕ) :
    exec w p ω (n + 1) (.assign 6 (.bin .add (.reg 6) (.const 1))) st =
      some (.normal, bump st, 4) := by
  have h1 := pow_pos_one hw
  rw [exec_assign_of (v := st.regs 6 + 1) (by simp [Expr.eval, BinOp.eval, h, h1])]
  rfl

lemma capTest_eval (hw : 1 ≤ w) (st : State) :
    (Expr.bin .lt (.reg 7) (.reg 6)).eval w st =
      some (if st.regs 7 < st.regs 6 then 1 else 0) := by
  have h1 := pow_pos_one hw
  have h0 : 0 < 2 ^ w := by positivity
  by_cases h : st.regs 7 < st.regs 6 <;> simp [Expr.eval, BinOp.eval, h, h1, h0]

lemma capBody_continue (hw : 1 ≤ w) {a t₀ k : ℕ} {st₀ st : State}
    (hC : st₀.regs 7 + 1 < 2 ^ w) (hI : CInv x D a st₀ t₀ k st) (hk : t₀ + k + 1 ≤ st₀.regs 7)
    (hb : ω (a + k) = ratioDigit x D k) :
    ∃ st' c, exec w p ω 10 capBody st = some (.normal, st', c) ∧
      CInv x D a st₀ t₀ (k + 1) st' ∧ c ≤ 40 := by
  have hb6 : st.regs 6 + 1 < 2 ^ w := by rw [hI.cnt]; omega
  obtain ⟨st', c, hex, hinv', hc⟩ := off_body_continue (p := p) hw (offInv_bump hI.off) hb
  have hg : (Expr.bin .lt (.reg 7) (.reg 6)).eval w (bump st) = some 0 := by
    rw [capTest_eval hw]
    have : ¬ (bump st).regs 7 < (bump st).regs 6 := by simp [bump, hI.cnt, hI.cap]; omega
    simp [this]
  have hcond := exec_cond (p := p) (ω := ω) (n := 8) (s := .seq (.assign 8 (.const 1))
    (.assign 1 (.const 0))) hg (by simp only [↓reduceIte]; exact hex)
  have hseq := exec_seq_normal (exec_bump (p := p) (ω := ω) hw hb6 8) hcond
  have f6 := regs_frame 6 8 ratioBody _ _ _ _ hex (ratioBody_not_writes (by norm_num))
  have f7 := regs_frame 7 8 ratioBody _ _ _ _ hex (ratioBody_not_writes (by norm_num))
  have f8 := regs_frame 8 8 ratioBody _ _ _ _ hex (ratioBody_not_writes (by norm_num))
  refine ⟨st', _, hseq, ⟨hinv', ?_, ?_, ?_⟩, ?_⟩
  · rw [f6]; simp [bump, hI.cnt]; omega
  · rw [f7]; simp [bump, hI.cap]
  · rw [f8]; simp [bump, hI.flag8]
  · simp [Expr.size]; omega

lemma capBody_stop (hw : 1 ≤ w) {a t₀ k : ℕ} {st₀ st : State}
    (hC : st₀.regs 7 + 1 < 2 ^ w) (hI : CInv x D a st₀ t₀ k st) (hk : t₀ + k + 1 ≤ st₀.regs 7)
    (hb : ω (a + k) ≠ ratioDigit x D k) :
    ∃ st' c, exec w p ω 10 capBody st = some (.normal, st', c) ∧
      st'.regs 0 = bitNat (ratioDigit x D k) ∧ st'.regs 1 = 0 ∧ st'.pos = a + k + 1 ∧
      Frame st₀ st' ∧ st'.regs 6 = t₀ + k + 1 ∧ st'.regs 7 = st₀.regs 7 ∧ st'.regs 8 = 0 ∧
      c ≤ 40 := by
  have hb6 : st.regs 6 + 1 < 2 ^ w := by rw [hI.cnt]; omega
  obtain ⟨st', c, hex, h0, h1, hp, hfr, hc⟩ := off_body_stop (p := p) hw (offInv_bump hI.off) hb
  have hg : (Expr.bin .lt (.reg 7) (.reg 6)).eval w (bump st) = some 0 := by
    rw [capTest_eval hw]
    have : ¬ (bump st).regs 7 < (bump st).regs 6 := by simp [bump, hI.cnt, hI.cap]; omega
    simp [this]
  have hcond := exec_cond (p := p) (ω := ω) (n := 8) (s := .seq (.assign 8 (.const 1))
    (.assign 1 (.const 0))) hg (by simp only [↓reduceIte]; exact hex)
  have hseq := exec_seq_normal (exec_bump (p := p) (ω := ω) hw hb6 8) hcond
  have f6 := regs_frame 6 8 ratioBody _ _ _ _ hex (ratioBody_not_writes (by norm_num))
  have f7 := regs_frame 7 8 ratioBody _ _ _ _ hex (ratioBody_not_writes (by norm_num))
  have f8 := regs_frame 8 8 ratioBody _ _ _ _ hex (ratioBody_not_writes (by norm_num))
  refine ⟨st', _, hseq, h0, h1, hp, hfr, ?_, ?_, ?_, ?_⟩
  · rw [f6]; simp [bump, hI.cnt]
  · rw [f7]; simp [bump, hI.cap]
  · rw [f8]; simp [bump, hI.flag8]
  · simp [Expr.size]; omega

/-- The state after the cap is hit. -/
def capped (st : State) : State :=
  { st with regs := Function.update (Function.update st.regs 8 1) 1 0 }

lemma capBody_abort (hw : 1 ≤ w) {a t₀ k : ℕ} {st₀ st : State}
    (hC : st₀.regs 7 + 1 < 2 ^ w) (hI : CInv x D a st₀ t₀ k st) (hk : t₀ + k = st₀.regs 7) :
    ∃ st' c, exec w p ω 10 capBody st = some (.normal, st', c) ∧
      st'.regs 1 = 0 ∧ st'.regs 8 = 1 ∧ Frame st₀ st' ∧ st'.regs 7 = st₀.regs 7 ∧ c ≤ 14 := by
  have h1 := pow_pos_one hw
  have hb6 : st.regs 6 + 1 < 2 ^ w := by rw [hI.cnt]; omega
  have hg : (Expr.bin .lt (.reg 7) (.reg 6)).eval w (bump st) = some 1 := by
    rw [capTest_eval hw]
    have : (bump st).regs 7 < (bump st).regs 6 := by simp [bump, hI.cnt, hI.cap]; omega
    simp [this]
  have ha8 : exec w p ω 7 (.assign 8 (.const 1)) (bump st) =
      some (.normal, { bump st with regs := Function.update (bump st).regs 8 1 }, 2) :=
    exec_assign_of (v := 1) (by simp [Expr.eval, h1])
  have ha1 : exec w p ω 7 (.assign 1 (.const 0))
      { bump st with regs := Function.update (bump st).regs 8 1 } =
      some (.normal, capped (bump st), 2) := by
    rw [exec_assign_of (v := 0) (by simp [Expr.eval, show 0 < 2 ^ w by positivity])]; rfl
  have hcond := exec_cond (p := p) (ω := ω) (n := 8) (t := ratioBody) hg
    (by simp only [one_ne_zero, ↓reduceIte]; exact exec_seq_normal ha8 ha1)
  have hseq := exec_seq_normal (exec_bump (p := p) (ω := ω) hw hb6 8) hcond
  have hoff := hI.off
  refine ⟨capped (bump st), _, hseq, by simp [capped], by simp [capped],
    ⟨hoff.mem, hoff.rmem, hoff.touched, by simp [capped, bump, hoff.r4],
      by simp [capped, bump, hoff.r5]⟩, by simp [capped, bump, hI.cap], ?_⟩
  simp [Expr.size]

/-! ### The capped coin loop -/

lemma reg1_eval' (st : State) : (Expr.reg 1).eval w st = some (st.regs 1) := rfl

/-- **The capped coin, finishing under the cap.** -/
lemma cap_loop_done (hw : 1 ≤ w) {a t₀ : ℕ} {st₀ : State} (hC : st₀.regs 7 + 1 < 2 ^ w) :
    ∀ M k (st : State), CInv x D a st₀ t₀ k st →
      (∀ j, k ≤ j → j < k + M → ω (a + j) = ratioDigit x D j) →
      ω (a + (k + M)) ≠ ratioDigit x D (k + M) → t₀ + (k + M) + 1 ≤ st₀.regs 7 →
      ∃ st' c, exec w p ω (M + 12) capLoop st = some (.normal, st', c) ∧
        st'.regs 0 = bitNat (ratioDigit x D (k + M)) ∧ st'.pos = a + (k + M) + 1 ∧
        Frame st₀ st' ∧ st'.regs 6 = t₀ + (k + M) + 1 ∧ st'.regs 7 = st₀.regs 7 ∧
        st'.regs 8 = 0 ∧ c ≤ 45 * (M + 1) + 2 := by
  intro M
  induction M with
  | zero =>
    intro k st hI _ hdiff hk
    obtain ⟨st1, c1, hex, h0, h1, hp, hfr, h6, h7, h8, hc⟩ :=
      capBody_stop (p := p) hw hC hI (by simpa using hk) (by simpa using hdiff)
    have hflag : (Expr.reg 1).eval w st = some 1 := by simp [Expr.eval, hI.off.flag]
    have hexit : exec w p ω 11 capLoop st1 = some (.normal, st1, (Expr.reg 1).size + 1) :=
      exec_loop_exit (n := 10) (by simp [Expr.eval, h1])
    refine ⟨st1, _, exec_loop_iter (n := 11) hflag one_ne_zero (exec_mono (by omega) hex) hexit,
      by simpa using h0, by simpa using hp, hfr, by simpa using h6, h7, h8, ?_⟩
    simp [Expr.size]; omega
  | succ M ih =>
    intro k st hI hmatch hdiff hk
    obtain ⟨st1, c1, hex, hI1, hc1⟩ := capBody_continue (p := p) hw hC hI (by omega)
      (hmatch k le_rfl (by omega))
    obtain ⟨st2, c2, hex2, h0, hp, hfr, h6, h7, h8, hc2⟩ := ih (k + 1) st1 hI1
      (fun j hj hj' => hmatch j (by omega) (by omega))
      (by rw [show k + 1 + M = k + (M + 1) by omega]; exact hdiff) (by omega)
    have hflag : (Expr.reg 1).eval w st = some 1 := by simp [Expr.eval, hI.off.flag]
    refine ⟨st2, _, exec_loop_iter (n := M + 12) hflag one_ne_zero
      (exec_mono (by omega) hex) hex2, ?_, ?_, hfr, ?_, h7, h8, ?_⟩
    · rw [show k + (M + 1) = k + 1 + M by omega]; exact h0
    · rw [hp]; omega
    · rw [h6]; omega
    · simp [Expr.size]; omega

/-- **The capped coin, hitting the cap.** -/
lemma cap_loop_abort (hw : 1 ≤ w) {a t₀ : ℕ} {st₀ : State} (hC : st₀.regs 7 + 1 < 2 ^ w) :
    ∀ M k (st : State), CInv x D a st₀ t₀ k st →
      (∀ j, k ≤ j → j < k + M → ω (a + j) = ratioDigit x D j) →
      t₀ + (k + M) = st₀.regs 7 →
      ∃ st' c, exec w p ω (M + 12) capLoop st = some (.normal, st', c) ∧
        st'.regs 8 = 1 ∧ Frame st₀ st' ∧ st'.regs 7 = st₀.regs 7 ∧ c ≤ 45 * M + 20 := by
  intro M
  induction M with
  | zero =>
    intro k st hI _ hk
    obtain ⟨st1, c1, hex, h1, h8, hfr, h7, hc⟩ := capBody_abort (p := p) hw hC hI (by simpa using hk)
    have hflag : (Expr.reg 1).eval w st = some 1 := by simp [Expr.eval, hI.off.flag]
    have hexit : exec w p ω 11 capLoop st1 = some (.normal, st1, (Expr.reg 1).size + 1) :=
      exec_loop_exit (n := 10) (by simp [Expr.eval, h1])
    refine ⟨st1, _, exec_loop_iter (n := 11) hflag one_ne_zero (exec_mono (by omega) hex) hexit,
      h8, hfr, h7, ?_⟩
    simp [Expr.size]; omega
  | succ M ih =>
    intro k st hI hmatch hk
    obtain ⟨st1, c1, hex, hI1, hc1⟩ := capBody_continue (p := p) hw hC hI (by omega)
      (hmatch k le_rfl (by omega))
    obtain ⟨st2, c2, hex2, h8, hfr, h7, hc2⟩ := ih (k + 1) st1 hI1
      (fun j hj hj' => hmatch j (by omega) (by omega)) (by omega)
    have hflag : (Expr.reg 1).eval w st = some 1 := by simp [Expr.eval, hI.off.flag]
    refine ⟨st2, _, exec_loop_iter (n := M + 12) hflag one_ne_zero
      (exec_mono (by omega) hex) hex2, h8, hfr, h7, ?_⟩
    simp [Expr.size]; omega


/-! ### One capped edge -/

lemma sigma_regs (st : State) (r : ℕ) (hr : r ≠ 1) : (σ3 (σ2 (σ1 st))).regs r = st.regs r := by
  simp [σ3, σ2, σ1, Function.update_of_ne hr]

/-- An edge whose coin finishes under the cap. -/
lemma capEdge_run (hw : 1 ≤ w) {m : ℕ} {R : ℕ → ℝ} {a₀ : ℕ} {mem₀ : ℕ → ℕ} {tm i t C : ℕ}
    {st : State} (hI : DInv (w := w) m R a₀ ω mem₀ tm i st) (h6 : st.regs 6 = t)
    (h7 : st.regs 7 = C) (h8 : st.regs 8 = 0) (hC : C + 1 < 2 ^ w) (him : i < m)
    (hT : CoinTerm R a₀ ω i)
    (hcap : t + firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 1 ≤ C) :
    ∃ st' c, exec w p ω (firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 16) capEdge st =
      some (.normal, st', c) ∧ DInv (w := w) m R a₀ ω mem₀ tm (i + 1) st' ∧
      st'.regs 6 = t + firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 1 ∧
      st'.regs 7 = C ∧ st'.regs 8 = 0 ∧
      c ≤ 45 * (firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 1) + 28 := by
  obtain ⟨h4, h5, hR, hpos, hout, hrest, ht, hm⟩ := hI
  set N := firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω with hN
  obtain ⟨hmatch, hdiff⟩ := firstDiff_spec (x := xOf R i) (D := DOf R i) hT
  rw [← hN] at hmatch hdiff
  have hinv := offInv_start st
  have hx : st.rmem (st.regs 4 + st.regs 4) = xOf R i := by rw [hR, h4]; rfl
  have hD : st.rmem (st.regs 4 + st.regs 4 + 1) = DOf R i := by rw [hR, h4]; rfl
  rw [hx, hD, hpos] at hinv
  have hCI : CInv (xOf R i) (DOf R i) (posSeq R a₀ ω i) (σ3 (σ2 (σ1 st))) t 0
      (σ3 (σ2 (σ1 st))) :=
    ⟨hinv, by rw [sigma_regs st 6 (by norm_num), h6]; omega, rfl,
      by rw [sigma_regs st 8 (by norm_num), h8]⟩
  have hC' : (σ3 (σ2 (σ1 st))).regs 7 + 1 < 2 ^ w := by
    rw [sigma_regs st 7 (by norm_num), h7]; exact hC
  obtain ⟨st4, cL, hL, h0, hp4, hfr, h46, h47, h48, hcL⟩ :=
    cap_loop_done (p := p) (ω := ω) hw hC' N 0 _ hCI (fun j _ hj => hmatch j (by omega))
      (by simpa using hdiff) (by rw [sigma_regs st 7 (by norm_num), h7]; omega)
  have h34 : st4.regs 4 = i := by rw [hfr.r4, sigma_regs st 4 (by norm_num), h4]
  have h35 : st4.regs 5 = m := by rw [hfr.r5, sigma_regs st 5 (by norm_num), h5]
  have hT' := exec_tail (p := p) (ω := ω) hw (st := st4) (by rw [h34]; omega) (N + 10)
  rw [show N + 10 + 2 = N + 12 by omega] at hT'
  have hRest := exec_seq_normal hL hT'
  have h3 := exec_seq_normal (exec_s3 (p := p) (ω := ω) hw (st := σ2 (σ1 st)) (N + 12)) hRest
  have h2 := exec_seq_normal (exec_s2 (p := p) (ω := ω) hw (st := σ1 st)
    (by simp [σ1, h4]; omega) (N + 13)) h3
  have h1 := exec_seq_normal (exec_s1 (p := p) (ω := ω) (st := st)
    (by rw [h4]; omega) (N + 14)) h2
  refine ⟨σT st4, _, h1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hm⟩, ?_, ?_, ?_, by omega⟩
  · simp [σT, h34]
  · simp [σT, h35]
  · simp only [σT]; rw [hfr.rmem]; simp [σ3, σ2, σ1, hR]
  · simp only [σT]; rw [hp4]; simp [posSeq, hN]
  · intro j hj
    simp only [σT, h34]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne (by omega), hfr.mem]
      simpa [σ3, σ2, σ1] using hout j hj
    · rw [Function.update_self, h0, outBit, bitNat_coin hmatch hdiff]
      simp
  · intro j hj
    simp only [σT, h34]
    rw [Function.update_of_ne (by omega), hfr.mem]
    simpa [σ3, σ2, σ1] using hrest j (by omega)
  · simp only [σT, State.touch, h34]
    rw [hfr.touched]; simp only [σ3, σ2, σ1]; rw [ht]; omega
  · simp [σT, h46]
  · simp [σT, h47, sigma_regs st 7 (by norm_num), h7]
  · simp [σT, h48]

/-- An edge whose coin hits the cap. -/
lemma capEdge_abort (hw : 1 ≤ w) {m : ℕ} {R : ℕ → ℝ} {a₀ : ℕ} {mem₀ : ℕ → ℕ} {tm i t C : ℕ}
    {st : State} (hI : DInv (w := w) m R a₀ ω mem₀ tm i st) (h6 : st.regs 6 = t)
    (h7 : st.regs 7 = C) (h8 : st.regs 8 = 0) (hC : C + 1 < 2 ^ w) (him : i < m) (htC : t ≤ C)
    (hmatch : ∀ j < C - t, ω (posSeq R a₀ ω i + j) = ratioDigit (xOf R i) (DOf R i) j) :
    ∃ st' c, exec w p ω (C - t + 16) capEdge st = some (.normal, st', c) ∧
      st'.regs 8 = 1 ∧ st'.regs 4 = i + 1 ∧ st'.regs 5 = m ∧ c ≤ 45 * (C - t) + 46 := by
  obtain ⟨h4, h5, hR, hpos, hout, hrest, ht, hm⟩ := hI
  have hinv := offInv_start st
  have hx : st.rmem (st.regs 4 + st.regs 4) = xOf R i := by rw [hR, h4]; rfl
  have hD : st.rmem (st.regs 4 + st.regs 4 + 1) = DOf R i := by rw [hR, h4]; rfl
  rw [hx, hD, hpos] at hinv
  have hCI : CInv (xOf R i) (DOf R i) (posSeq R a₀ ω i) (σ3 (σ2 (σ1 st))) t 0
      (σ3 (σ2 (σ1 st))) :=
    ⟨hinv, by rw [sigma_regs st 6 (by norm_num), h6]; omega, rfl,
      by rw [sigma_regs st 8 (by norm_num), h8]⟩
  have hC' : (σ3 (σ2 (σ1 st))).regs 7 + 1 < 2 ^ w := by
    rw [sigma_regs st 7 (by norm_num), h7]; exact hC
  set M := C - t with hM
  obtain ⟨st4, cL, hL, h48, hfr, h47, hcL⟩ :=
    cap_loop_abort (p := p) (ω := ω) hw hC' M 0 _ hCI (fun j _ hj => hmatch j (by omega))
      (by rw [sigma_regs st 7 (by norm_num), h7]; omega)
  have h34 : st4.regs 4 = i := by rw [hfr.r4, sigma_regs st 4 (by norm_num), h4]
  have h35 : st4.regs 5 = m := by rw [hfr.r5, sigma_regs st 5 (by norm_num), h5]
  have hT' := exec_tail (p := p) (ω := ω) hw (st := st4) (by rw [h34]; omega) (M + 10)
  rw [show M + 10 + 2 = M + 12 by omega] at hT'
  have hRest := exec_seq_normal hL hT'
  have h3 := exec_seq_normal (exec_s3 (p := p) (ω := ω) hw (st := σ2 (σ1 st)) (M + 12)) hRest
  have h2 := exec_seq_normal (exec_s2 (p := p) (ω := ω) hw (st := σ1 st)
    (by simp [σ1, h4]; omega) (M + 13)) h3
  have h1 := exec_seq_normal (exec_s1 (p := p) (ω := ω) (st := st)
    (by rw [h4]; omega) (M + 14)) h2
  refine ⟨σT st4, _, h1, by simp [σT, h48], by simp [σT, h34], by simp [σT, h35], by omega⟩

/-! ### The guard -/

lemma capGuard_go (hw : 1 ≤ w) {st : State} (h45 : st.regs 4 < st.regs 5) (h8 : st.regs 8 = 0) :
    capGuard.eval w st = some 1 := by
  have h1 := pow_pos_one hw
  have h0 : 0 < 2 ^ w := by positivity
  simp [capGuard, Expr.eval, BinOp.eval, h45, h8, h1, h0]

lemma capGuard_end (hw : 1 ≤ w) {st : State} (h45 : ¬ st.regs 4 < st.regs 5) :
    capGuard.eval w st = some 0 := by
  have h1 := pow_pos_one hw
  have h0 : 0 < 2 ^ w := by positivity
  by_cases h8 : st.regs 8 = 0 <;> simp [capGuard, Expr.eval, BinOp.eval, h45, h8, h1, h0]

lemma capGuard_flag (hw : 1 ≤ w) {st : State} (h8 : st.regs 8 = 1) :
    capGuard.eval w st = some 0 := by
  have h1 := pow_pos_one hw
  have h0 : 0 < 2 ^ w := by positivity
  by_cases h45 : st.regs 4 < st.regs 5 <;> simp [capGuard, Expr.eval, BinOp.eval, h45, h8, h1, h0]

/-! ### Iteration counts -/

/-- The number of iterations of coin `i` on the shared stream. -/
def iters (R : ℕ → ℝ) (a₀ : ℕ) (ω : ℕ → Bool) (i : ℕ) : ℝ≥0∞ :=
  ratioIterations (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω

lemma iters_eq {R : ℕ → ℝ} {a₀ i : ℕ} (hT : CoinTerm R a₀ ω i) :
    iters R a₀ ω i = ((firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 1 : ℕ) : ℝ≥0∞) := by
  unfold iters ratioIterations
  set N := firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω
  have hf : ∀ k, (prefixMatch (xOf R i) (DOf R i) (posSeq R a₀ ω i) k).indicator
      (1 : (ℕ → Bool) → ℝ≥0∞) ω = if k ∈ Finset.range (N + 1) then 1 else 0 := by
    intro k
    by_cases hk : k ∈ Finset.range (N + 1)
    · have : ω ∈ prefixMatch (xOf R i) (DOf R i) (posSeq R a₀ ω i) k :=
        (prefixMatch_iff hT k).2 (by simp at hk; omega)
      simp [Set.indicator_of_mem this, hk]
    · have : ω ∉ prefixMatch (xOf R i) (DOf R i) (posSeq R a₀ ω i) k := fun h =>
        hk (by have := (prefixMatch_iff hT k).1 h; simp; omega)
      simp [Set.indicator_of_notMem this, hk]
  simp_rw [hf]
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun k hk => by simp [hk])]
  simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

lemma iters_top {R : ℕ → ℝ} {a₀ i : ℕ} (hT : ¬ CoinTerm R a₀ ω i) : iters R a₀ ω i = ⊤ := by
  unfold iters ratioIterations
  simp only [CoinTerm, not_exists, not_not] at hT
  have hf : ∀ k, (prefixMatch (xOf R i) (DOf R i) (posSeq R a₀ ω i) k).indicator
      (1 : (ℕ → Bool) → ℝ≥0∞) ω = 1 := fun k =>
    Set.indicator_of_mem (show ω ∈ prefixMatch (xOf R i) (DOf R i) (posSeq R a₀ ω i) k from
      fun j _ => hT j) _
  simp_rw [hf]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-! ### The capped pass -/

/-- **The capped pass, deterministically.** From the state after `i` edges, with counter `t`
(the total number of coin iterations so far) under the cap `C`, for every bit stream the pass
halts with cost `≤ 45 (C − t) + 60 k + 8`; the flag is set iff the total number of iterations
exceeds `C`; if it is not set, the output bits are those of the uncapped pass. -/
theorem capPass_runs (hw : 1 ≤ w) {m : ℕ} {R : ℕ → ℝ} {a₀ : ℕ} {mem₀ : ℕ → ℕ} {tm C : ℕ}
    (hC : C + 1 < 2 ^ w) :
    ∀ k i t (st : State), i + k = m → DInv (w := w) m R a₀ ω mem₀ tm i st →
      st.regs 6 = t → st.regs 7 = C → st.regs 8 = 0 →
      (t : ℝ≥0∞) = ∑ j ∈ Finset.range i, iters R a₀ ω j → t ≤ C →
      ∃ n st' c, exec w p ω n capPass st = some (.normal, st', c) ∧
        c ≤ 45 * (C - t) + 60 * k + 8 ∧
        ((st'.regs 8 = 1 ∧ (C : ℝ≥0∞) < ∑ j ∈ Finset.range m, iters R a₀ ω j) ∨
         (st'.regs 8 = 0 ∧ ∑ j ∈ Finset.range m, iters R a₀ ω j ≤ C ∧
           ∀ j < m, st'.mem j = outBit R a₀ ω j)) := by
  intro k
  induction k with
  | zero =>
    intro i t st hik hI h6 h7 h8 hsum htC
    have him : i = m := by omega
    subst him
    have hg := capGuard_end (w := w) hw (st := st) (by rw [hI.r4, hI.r5]; omega)
    refine ⟨1, st, _, exec_loop_exit (n := 0) hg, by simp [capGuard, Expr.size], Or.inr
      ⟨h8, ?_, hI.out⟩⟩
    rw [← hsum]; exact_mod_cast htC
  | succ k ih =>
    intro i t st hik hI h6 h7 h8 hsum htC
    have him : i < m := by omega
    have hgo := capGuard_go (w := w) hw (st := st) (by rw [hI.r4, hI.r5]; exact him) h8
    set N := firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω with hN
    have hsub : ∑ j ∈ Finset.range (i + 1), iters R a₀ ω j ≤
        ∑ j ∈ Finset.range m, iters R a₀ ω j :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    by_cases hA : CoinTerm R a₀ ω i ∧ t + N + 1 ≤ C
    · obtain ⟨hT, hcap⟩ := hA
      obtain ⟨st1, c1, hex, hI1, h16, h17, h18, hc1⟩ :=
        capEdge_run (p := p) hw hI h6 h7 h8 hC him hT hcap
      obtain ⟨n2, st2, c2, hl, hc2, hres⟩ := ih (i + 1) (t + N + 1) st1 (by omega) hI1 h16 h17 h18
        (by rw [Finset.sum_range_succ, ← hsum, iters_eq hT]; push_cast; ring) hcap
      refine ⟨max (N + 16) n2 + 1, st2, _, exec_loop_iter hgo one_ne_zero
        (exec_mono (le_max_left _ _) hex) (exec_mono (le_max_right _ _) hl), ?_, hres⟩
      simp only [capGuard, Expr.size]
      have : 45 * (C - (t + N + 1)) + 45 * (N + 1) = 45 * (C - t) := by omega
      omega
    · have hmatch : ∀ j < C - t, ω (posSeq R a₀ ω i + j) = ratioDigit (xOf R i) (DOf R i) j := by
        intro j hj
        by_cases hT : CoinTerm R a₀ ω i
        · have hcap : ¬ t + N + 1 ≤ C := fun h => hA ⟨hT, h⟩
          exact (firstDiff_spec hT).1 j (by rw [← hN]; omega)
        · simp only [CoinTerm, not_exists, not_not] at hT
          exact hT j
      obtain ⟨st1, c1, hex, h18, h14, h15, hc1⟩ :=
        capEdge_abort (p := p) hw hI h6 h7 h8 hC him htC hmatch
      have hg1 := capGuard_flag (w := w) hw h18
      refine ⟨C - t + 16 + 2, st1, _, exec_loop_iter hgo one_ne_zero
        (exec_mono (by omega) hex) (exec_loop_exit (n := C - t + 16) hg1), ?_, Or.inl ⟨h18, ?_⟩⟩
      · simp only [capGuard, Expr.size]; omega
      · refine lt_of_lt_of_le ?_ hsub
        rw [Finset.sum_range_succ, ← hsum]
        by_cases hT : CoinTerm R a₀ ω i
        · have hcap : ¬ t + N + 1 ≤ C := fun h => hA ⟨hT, h⟩
          rw [iters_eq hT, ← hN]
          exact_mod_cast (by omega : C < t + (N + 1))
        · rw [iters_top hT]; simp

/-- The state the pass starts from: `i = 0`, `m` in register `5`, counter `0`, cap `C`, flag `0`,
coin parameters in real memory, the stream at position `a₀`. -/
structure CapStart (m C : ℕ) (R : ℕ → ℝ) (a₀ : ℕ) (st : State) : Prop where
  r4 : st.regs 4 = 0
  r5 : st.regs 5 = m
  r6 : st.regs 6 = 0
  r7 : st.regs 7 = C
  r8 : st.regs 8 = 0
  rmem : st.rmem = R
  pos : st.pos = a₀

lemma capStart_dinv {m C : ℕ} {R : ℕ → ℝ} {a₀ : ℕ} {st : State} (h : CapStart m C R a₀ st)
    (hm : 2 * m < 2 ^ w) : DInv (w := w) m R a₀ ω st.mem st.touched 0 st :=
  ⟨h.r4, h.r5, h.rmem, h.pos, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ => rfl,
    by simp, hm⟩

/-- **The capped pass from its start state.** For every bit stream: the pass halts with cost
`≤ 45 C + 60 m + 8`; the flag is set iff the coins together need more than `C` iterations;
otherwise the output bits are the coins' outputs. -/
theorem capPass_start (hw : 1 ≤ w) {m C : ℕ} {R : ℕ → ℝ} {a₀ : ℕ} {st : State}
    (h : CapStart m C R a₀ st) (hm : 2 * m < 2 ^ w) (hC : C + 1 < 2 ^ w) (ω : ℕ → Bool) :
    ∃ n st' c, exec w p ω n capPass st = some (.normal, st', c) ∧ c ≤ 45 * C + 60 * m + 8 ∧
      ((st'.regs 8 = 1 ∧ (C : ℝ≥0∞) < ∑ j ∈ Finset.range m, iters R a₀ ω j) ∨
       (st'.regs 8 = 0 ∧ ∑ j ∈ Finset.range m, iters R a₀ ω j ≤ C ∧
         ∀ j < m, st'.mem j = outBit R a₀ ω j)) := by
  obtain ⟨n, st', c, hex, hc, hres⟩ := capPass_runs (p := p) (ω := ω) (mem₀ := st.mem)
    (tm := st.touched) hw hC m 0 0 st (by omega) (capStart_dinv h hm) h.r6 h.r7 h.r8
    (by simp) (Nat.zero_le _)
  exact ⟨n, st', c, hex, by simpa using hc, hres⟩

/-- **Worst-case cost of the capped pass** with the paper's cap `C = 200(m + n)`: at most
`9060 (m + n) + 8` operations, for every bit stream. -/
theorem capPass_cost (hw : 1 ≤ w) {m nV : ℕ} {R : ℕ → ℝ} {a₀ : ℕ} {st : State}
    (h : CapStart m (200 * (m + nV)) R a₀ st) (hm : 2 * m < 2 ^ w)
    (hC : 200 * (m + nV) + 1 < 2 ^ w) (ω : ℕ → Bool) :
    ∃ n st' c, exec w p ω n capPass st = some (.normal, st', c) ∧ c ≤ 9060 * (m + nV) + 8 := by
  obtain ⟨n, st', c, hex, hc, -⟩ := capPass_start (p := p) hw h hm hC ω
  exact ⟨n, st', c, hex, by nlinarith⟩


/-! ### Theorem 5.1 for the capped machine program -/

section Theorem

open Finset ExactMinCut.Graph

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
variable {G : Multigraph V α} {T : RootedTree V}

/-- What Algorithm 1 computes from the final state of the capped pass: the retained cut if the
flag is set, otherwise the minimum of the retained value and the candidate values of the sample
written in memory (edge `a` is sampled iff the bit at address `e a` is `1`). -/
def capResult (G : Multigraph V α) (T : RootedTree V) (hT : (univ : Finset T.TEdge).Nonempty)
    {m : ℕ} (e : α ≃ Fin m) (st : State) : ℝ :=
  if st.regs 8 = 1 then retained G T hT
  else (candVals G T (retained G T hT) (univ.filter fun a => st.mem (e a) = 1)).min'
    (insert_nonempty _ _)

lemma sum_iters_eq {R : ℕ → ℝ} {a₀ m : ℕ} (e : α ≃ Fin m) (ω : ℕ → Bool) :
    ∑ a, (sharedVec (R := R) (a₀ := a₀) e ω a).2 = ∑ j ∈ range m, iters R a₀ ω j := by
  unfold sharedVec
  simp_rw [coinPair_split_snd]
  rw [Fintype.sum_equiv e (fun a => ratioIterations (xOf R (e a)) (DOf R (e a))
    (posSeq R a₀ ω (e a)) ω) (fun i : Fin m => iters R a₀ ω i) (fun a => rfl)]
  exact Fin.sum_univ_eq_sum_range (fun j => iters R a₀ ω j) m

lemma bitNat_eq_one (b : Bool) : bitNat b = 1 ↔ b = true := by cases b <;> simp [bitNat]

/-- **The capped program computes Algorithm 1's output.** If the final state satisfies the
conclusion of `capPass_start` with the paper's cap `C = 200(m + n)`, its result is
`outputVec (sharedVec e ω)`. -/
theorem capResult_eq (hT : (univ : Finset T.TEdge).Nonempty) {R : ℕ → ℝ} {a₀ m : ℕ}
    (e : α ≃ Fin m) (ω : ℕ → Bool) {st : State}
    (hres : (st.regs 8 = 1 ∧ (((200 * (Fintype.card α + Fintype.card V) : ℕ)) : ℝ≥0∞) <
        ∑ j ∈ range m, iters R a₀ ω j) ∨
      (st.regs 8 = 0 ∧ ∑ j ∈ range m, iters R a₀ ω j ≤
          (((200 * (Fintype.card α + Fintype.card V) : ℕ)) : ℝ≥0∞) ∧
        ∀ j < m, st.mem j = outBit R a₀ ω j)) :
    capResult G T hT e st = outputVec G T hT (sharedVec (R := R) (a₀ := a₀) e ω) := by
  unfold capResult outputVec outputSW
  rw [sum_iters_eq e ω]
  rcases hres with ⟨h8, hlt⟩ | ⟨h8, hle, hout⟩
  · simp only [h8, hlt, ↓reduceIte]
  · have h8' : ¬ st.regs 8 = 1 := by rw [h8]; norm_num
    have hlt' := not_lt.2 hle
    simp only [h8', hlt', ↓reduceIte]
    congr 2
    refine Finset.filter_congr fun a _ => ?_
    rw [hout (e a) (e a).2, outBit_eq, bitNat_eq_one]
    rfl

/-- **Theorem 5.1 for the capped machine program.** Run the capped pass from its start state with
the cap `C = 200(m + n)` and the coin parameters of (2) in memory (edge `a` processed `e a`-th).
If `λ > 0` and some minimum cut crosses at most two tree edges, then with probability `> 1/10`
the run halts and its result is `λ`. (Every run halts, with cost `≤ 9060(m + n) + 8`:
`capPass_cost`.) -/
theorem theorem_5_1_capped (hw : 1 ≤ w) (hT : (univ : Finset T.TEdge).Nonempty)
    (hpos : 0 < G.minCut) {S : Finset V} (hS : G.IsMinCut S) (hB : (treeBoundary T S).card ≤ 2)
    {m : ℕ} (e : α ≃ Fin m) {R : ℕ → ℝ} {a₀ : ℕ}
    (hR : ∀ a, xOf R (e a) = (treePathSystem G T).coinNum (retained G T hT) a ∧
      DOf R (e a) = 2 * retained G T hT)
    {st : State} (hst : CapStart m (200 * (Fintype.card α + Fintype.card V)) R a₀ st)
    (hm : 2 * m < 2 ^ w) (hC : 200 * (Fintype.card α + Fintype.card V) + 1 < 2 ^ w) :
    ENNReal.ofReal (1 / 10) < coins {ω | ∃ n st' c,
      exec w p ω n capPass st = some (.normal, st', c) ∧ capResult G T hT e st' = G.minCut} := by
  refine lt_of_lt_of_le (theorem_5_1_shared (R := R) (a₀ := a₀) hT hpos hS hB e hR)
    (measure_mono fun ω hω => ?_)
  obtain ⟨n, st', c, hex, -, hres⟩ := capPass_start (p := p) hw hst hm hC ω
  refine ⟨n, st', c, hex, ?_⟩
  rw [capResult_eq hT e ω (by exact_mod_cast hres)]
  exact hω

end Theorem

end

end ExactMinCut.Section05

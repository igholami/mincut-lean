import Mathlib
import ExactMinCut.Model.ProbLoop
import ExactMinCut.Section04.RatioCoinExpCost
import ExactMinCut.Section05.Abort

/-!
# Algorithm 1, step 2 — the sampling pass as a machine program

Paper reference: §5.5, Algorithm 1, step 2 ("Sample every original edge according to (2)") with
the ratio coin of Lemma 4.1.

**Program.** Real memory holds the coin parameters of the `m` original edges: `x_i` at real
address `2i` and `D_i` at real address `2i+1`. `sampLoop` runs over `i = 0, …, m−1` (register `4`
is `i`, register `5` is `m`); each iteration loads `x_i, D_i` into the real registers, runs the
ratio-coin loop `ratioLoop` of `Section04/RatioCoinProgram.lean` **inline, from the current
position of the shared bit stream**, and stores the output bit at word address `i`.

**Program-logic rule.** `expCost_for`: a loop whose invariant is indexed by the number of
remaining iterations, with a *randomized* body of expected cost `≤ b`, has expected cost
`≤ k (b + |e| + 1) + |e| + 1` (induction on `k`, through `expCost_seq`).

**Results.**
* `sampLoop_runs` (functional correctness, deterministic in `ω`): if the coin of every edge
  terminates, with the positions `posSeq` of the shared stream at which the coins start, the loop
  halts, the output bit of edge `i` is `1` iff `ω ∈ ratioCoinTrue x_i D_i (posSeq i)` (i.e. it is
  exactly the ratio coin of edge `i` on its own window of the stream), the final position is
  `posSeq m`, and the cost is `≤ ∑_i (33 (N_i + 1) + 32) + 4`, `N_i + 1` the number of bits read by
  coin `i`.
* `sampLoop_expCost`: the expected cost of the pass is `≤ 98 m + 4`.
* `sampLoop_bit_law` : for every edge `i`, the output bit is `1` with probability exactly
  `x_i / D_i` (the stopping position `posSeq i` depends only on earlier bits, the coin only on
  later bits, `lintegral_indicator_indep`).

**Relation to `Abort.lean`.** `Abort.lean` gives each edge its own independent stream
(`coinSpace`). Here the edges read consecutive windows of one shared stream, which is what the
program does. The per-edge marginal laws agree (`sampLoop_bit_law`); the *joint* law of the
output vector under the shared stream (independence across edges) is not proved here.
-/

namespace ExactMinCut.Model

open MeasureTheory
open scoped ENNReal

variable {w : ℕ} {p : Program}

/-! ### A for-loop rule for randomized bodies -/

lemma exec_loop_unfold (n : ℕ) {e : Expr} {body : Stmt} {st : State} {v : ℕ}
    (he : e.eval w st = some v) (hv : v ≠ 0) (ω : ℕ → Bool) :
    exec w p ω (n + 1) (.loop e body) st =
      (exec w p ω (n + 1) (.seq body (.loop e body)) st).map
        (fun r => (r.1, r.2.1, e.size + r.2.2)) := by
  rw [exec_loop_eq, exec_seq_eq, he]
  simp only [hv, ite_false]
  rcases h : exec w p ω n body st with _ | ⟨o, st', c⟩
  · simp
  · cases o with
    | returned u => simp; omega
    | normal =>
      rcases h2 : exec w p ω n (.loop e body) st' with _ | ⟨o2, st2, c2⟩
      · simp [h2]
      · simp [h2]; omega

lemma haltCost_loop_unfold {e : Expr} {body : Stmt} {st : State} {v : ℕ}
    (he : e.eval w st = some v) (hv : v ≠ 0) (ω : ℕ → Bool) :
    haltCost w p (.loop e body) st ω = e.size + haltCost w p (.seq body (.loop e body)) st ω := by
  by_cases hs : ∃ m, (exec w p ω m (.seq body (.loop e body)) st).isSome
  · obtain ⟨m, hm⟩ := hs
    obtain ⟨⟨o, st', c⟩, hr⟩ := Option.isSome_iff_exists.1 hm
    cases m with
    | zero => simp [exec] at hr
    | succ m =>
      have hl := exec_loop_unfold (p := p) m he hv ω (body := body)
      rw [hr] at hl
      simp only [Option.map_some] at hl
      rw [haltCost_eq hl, haltCost_eq hr]; push_cast; rfl
  · have h1 : haltCost w p (.seq body (.loop e body)) st ω = ⊤ := by
      unfold haltCost; rw [dite_eq_right hs]
    have h2 : ¬ ∃ m, (exec w p ω m (.loop e body) st).isSome := by
      rintro ⟨m, hm⟩
      cases m with
      | zero => simp [exec] at hm
      | succ m =>
        apply hs
        refine ⟨m + 1, ?_⟩
        rw [exec_loop_unfold m he hv ω] at hm
        simpa using hm
    have h3 : haltCost w p (.loop e body) st ω = ⊤ := by unfold haltCost; rw [dite_eq_right h2]
    rw [h1, h3]; simp

/-- **For-loop rule for randomized bodies.** The invariant `I k` holds with `k` iterations left;
the guard is `0` exactly at `k = 0`; each iteration has expected cost `≤ b` and ends normally in
`I k` from `I (k+1)`. Then the loop from `I k` has expected cost `≤ k (b + |e| + 1) + |e| + 1`. -/
theorem expCost_for {I : ℕ → State → Prop} {e : Expr} {body : Stmt} {b : ℝ≥0∞}
    (hexit : ∀ st, I 0 st → e.eval w st = some 0)
    (hgo : ∀ k st, I (k + 1) st → ∃ v, e.eval w st = some v ∧ v ≠ 0)
    (hbody : ∀ k, ExpCost w p (I (k + 1)) body b)
    (hpost : ∀ k st, I (k + 1) st → ∀ ω n o st' c, exec w p ω n body st = some (o, st', c) →
      o = .normal ∧ I k st') :
    ∀ k : ℕ, ExpCost w p (I k) (.loop e body)
      (k * (b + ((e.size + 1 : ℕ) : ℝ≥0∞)) + ((e.size + 1 : ℕ) : ℝ≥0∞)) := by
  intro k
  induction k with
  | zero =>
    intro st hI
    have hpt : ∀ ω, haltCost w p (.loop e body) st ω = ((e.size + 1 : ℕ) : ℝ≥0∞) := fun ω =>
      haltCost_eq (exec_loop_exit (n := 0) (hexit st hI))
    simp [hpt]
  | succ k ih =>
    intro st hI
    obtain ⟨v, hv, hv0⟩ := hgo k st hI
    have hseq := expCost_seq (hbody k) (hpost k) ih
    calc ∫⁻ ω, haltCost w p (.loop e body) st ω ∂coins
        = ∫⁻ ω, (e.size : ℝ≥0∞) + haltCost w p (.seq body (.loop e body)) st ω ∂coins := by
          congr 1; ext ω; exact haltCost_loop_unfold hv hv0 ω
      _ = e.size + ∫⁻ ω, haltCost w p (.seq body (.loop e body)) st ω ∂coins := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ e.size + (b + (k * (b + ((e.size + 1 : ℕ) : ℝ≥0∞)) + ((e.size + 1 : ℕ) : ℝ≥0∞)) + 1) :=
          by gcongr; exact hseq st hI
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * (b + ((e.size + 1 : ℕ) : ℝ≥0∞)) +
            ((e.size + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

end ExactMinCut.Model

namespace ExactMinCut.Section05

open ExactMinCut.Model ExactMinCut.Section04 MeasureTheory ExactMinCut.Probability
open scoped ENNReal

noncomputable section

/-! ### The program -/

/-- One iteration: load `x_i, D_i`, run the ratio-coin loop, store the bit, advance `i`. -/
def sampBody : Stmt :=
  .seq (.rassign 0 (.load (.bin .add (.reg 4) (.reg 4))))
  (.seq (.rassign 1 (.load (.bin .add (.bin .add (.reg 4) (.reg 4)) (.const 1))))
  (.seq (.assign 1 (.const 1))
  (.seq ratioLoop
  (.seq (.store (.reg 4) (.reg 0)) (.assign 4 (.bin .add (.reg 4) (.const 1)))))))

/-- The guard `i < m`. -/
def sampGuard : Expr := .bin .lt (.reg 4) (.reg 5)

/-- The sampling pass. -/
def sampLoop : Stmt := .loop sampGuard sampBody

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {x D : ℝ}

/-! ### The ratio-coin loop from an arbitrary stream position -/

/-- Invariant at the start of ratio-coin iteration `k`, the coin having started at position `a`;
registers `4, 5`, both memories and the space mark are those of `st₀`. -/
structure OffInv (x D : ℝ) (a : ℕ) (st₀ : State) (k : ℕ) (st : State) : Prop where
  num : st.rregs 0 = ratioNum x D k
  den : st.rregs 1 = D
  flag : st.regs 1 = 1
  pos : st.pos = a + k
  mem : st.mem = st₀.mem
  rmem : st.rmem = st₀.rmem
  touched : st.touched = st₀.touched
  r4 : st.regs 4 = st₀.regs 4
  r5 : st.regs 5 = st₀.regs 5

/-- The frame part of the invariant. -/
structure Frame (st₀ st : State) : Prop where
  mem : st.mem = st₀.mem
  rmem : st.rmem = st₀.rmem
  touched : st.touched = st₀.touched
  r4 : st.regs 4 = st₀.regs 4
  r5 : st.regs 5 = st₀.regs 5

lemma off_body_continue (hw : 1 ≤ w) {a : ℕ} {st₀ st : State} {k : ℕ}
    (hinv : OffInv x D a st₀ k st) (hb : ω (a + k) = ratioDigit x D k) :
    ∃ st' c, exec w p ω 8 ratioBody st = some (.normal, st', c) ∧
      OffInv x D a st₀ (k + 1) st' ∧ c ≤ 31 := by
  have h1 := pow_pos_one hw
  have hw0 : 0 < w := by omega
  obtain ⟨hnum, hden, hflag, hpos, hmem, hrmem, htouch, h4, h5⟩ := hinv
  by_cases hd : D ≤ ratioNum x D k + ratioNum x D k
  · have hdig : ratioDigit x D k = true := decide_eq_true hd
    rw [hdig] at hb
    simp [ratioBody, exec, Expr.eval, RExpr.eval, BinOp.eval, hnum, hden, hpos, hb, hd, h1,
        hw0, Expr.size, RExpr.size]
    exact ⟨by simp [ratioNum, hd], by simp [hden], by simp [hflag], (by simp only; omega), hmem, hrmem, htouch,
      by simp [h4], by simp [h5]⟩
  · have hdig : ratioDigit x D k = false := decide_eq_false hd
    rw [hdig] at hb
    simp [ratioBody, exec, Expr.eval, RExpr.eval, BinOp.eval, hnum, hden, hpos, hb, hd, h1,
        hw0, Expr.size, RExpr.size]
    exact ⟨by simp [ratioNum, hd], by simp [hden], by simp [hflag], (by simp only; omega), hmem, hrmem, htouch,
      by simp [h4], by simp [h5]⟩

lemma off_body_stop (hw : 1 ≤ w) {a : ℕ} {st₀ st : State} {k : ℕ}
    (hinv : OffInv x D a st₀ k st) (hb : ω (a + k) ≠ ratioDigit x D k) :
    ∃ st' c, exec w p ω 8 ratioBody st = some (.normal, st', c) ∧
      st'.regs 0 = bitNat (ratioDigit x D k) ∧ st'.regs 1 = 0 ∧ st'.pos = a + k + 1 ∧
      Frame st₀ st' ∧ c ≤ 31 := by
  have h1 := pow_pos_one hw
  have hw0 : 0 < w := by omega
  obtain ⟨hnum, hden, hflag, hpos, hmem, hrmem, htouch, h4, h5⟩ := hinv
  by_cases hd : D ≤ ratioNum x D k + ratioNum x D k
  · have hdig : ratioDigit x D k = true := decide_eq_true hd
    rw [hdig] at hb ⊢
    have hb' : ω (a + k) = false := by simpa using hb
    simp [ratioBody, exec, Expr.eval, RExpr.eval, BinOp.eval, hnum, hden, hpos, hb', hd,
        hw0, Expr.size, RExpr.size, bitNat]
    exact ⟨hmem, hrmem, htouch, by simp [h4],
      by simp [h5]⟩
  · have hdig : ratioDigit x D k = false := decide_eq_false hd
    rw [hdig] at hb ⊢
    have hb' : ω (a + k) = true := by simpa using hb
    simp [ratioBody, exec, Expr.eval, RExpr.eval, BinOp.eval, hnum, hden, hpos, hb', hd,
        hw0, Expr.size, RExpr.size, bitNat]
    exact ⟨hmem, hrmem, htouch, by simp [h4],
      by simp [h5]⟩


/-- The ratio-coin loop from position `a`, to the first difference. -/
lemma off_loop_spec (hw : 1 ≤ w) {a : ℕ} {st₀ : State} :
    ∀ m k (st : State), OffInv x D a st₀ k st →
      (∀ j, k ≤ j → j < k + m → ω (a + j) = ratioDigit x D j) →
      ω (a + (k + m)) ≠ ratioDigit x D (k + m) →
      ∃ st' c, exec w p ω (m + 9) ratioLoop st = some (.normal, st', c) ∧
        st'.regs 0 = bitNat (ratioDigit x D (k + m)) ∧ st'.pos = a + (k + m) + 1 ∧
        Frame st₀ st' ∧ c ≤ 33 * (m + 1) + 2 := by
  intro m
  induction m with
  | zero =>
    intro k st hinv _ hdiff
    obtain ⟨st1, c1, hex, h0, h1, hp, hfr, hc⟩ := off_body_stop (p := p) hw hinv (by simpa using hdiff)
    have hflag : (Expr.reg 1).eval w st = some 1 := by simp [Expr.eval, hinv.flag]
    have hexit : exec w p ω 8 ratioLoop st1 = some (.normal, st1, (Expr.reg 1).size + 1) :=
      exec_loop_exit (n := 7) (by simp [Expr.eval, h1])
    refine ⟨st1, _, exec_loop_iter (n := 8) hflag one_ne_zero hex hexit, by simpa using h0,
      by simpa using hp, hfr, ?_⟩
    simp [Expr.size]; omega
  | succ m ih =>
    intro k st hinv hmatch hdiff
    obtain ⟨st1, c1, hex, hinv1, hc1⟩ := off_body_continue (p := p) hw hinv
      (hmatch k le_rfl (by omega))
    obtain ⟨st2, c2, hex2, h0, hp, hfr, hc2⟩ := ih (k + 1) st1 hinv1
      (fun j hj hj' => hmatch j (by omega) (by omega))
      (by rw [show k + 1 + m = k + (m + 1) by omega]; exact hdiff)
    have hflag : (Expr.reg 1).eval w st = some 1 := by simp [Expr.eval, hinv.flag]
    have hex' := exec_mono (show 8 ≤ m + 1 + 8 by omega) hex
    refine ⟨st2, _, exec_loop_iter (n := m + 1 + 8) hflag one_ne_zero hex' (by
        rw [show m + 1 + 8 = m + 9 by omega]; exact hex2), ?_, ?_, hfr, ?_⟩
    · rw [show k + (m + 1) = k + 1 + m by omega]; exact h0
    · rw [hp]; omega
    · simp [Expr.size]; nlinarith

/-! ### Expected cost of the ratio-coin loop from any position -/

/-- Invariant of the ratio-coin loop started at position `a`: an iteration start, or the stopped
state with the frame intact. -/
def RInv (x D : ℝ) (a : ℕ) (st₀ st : State) : Prop :=
  (∃ k, OffInv x D a st₀ k st) ∨ (st.regs 1 = 0 ∧ Frame st₀ st)

lemma rInv_go {a : ℕ} {st₀ st : State} (hI : RInv x D a st₀ st)
    (hg : (Expr.reg 1).eval w st ≠ some 0) : ∃ k, OffInv x D a st₀ k st := by
  rcases hI with h | h
  · exact h
  · exact absurd (by rw [reg1_eval, h.1]) hg

lemma off_body_run (hw : 1 ≤ w) {a : ℕ} {st₀ st : State} {k : ℕ}
    (hinv : OffInv x D a st₀ k st) (ω : ℕ → Bool) :
    ∃ st' c, exec w p ω 8 ratioBody st = some (.normal, st', c) ∧
      RInv x D a st₀ st' ∧ c ≤ 31 ∧ (ω (a + k) ≠ ratioDigit x D k → st'.regs 1 = 0) := by
  by_cases hb : ω (a + k) = ratioDigit x D k
  · obtain ⟨st', c, he, hinv', hc⟩ := off_body_continue (p := p) hw hinv hb
    exact ⟨st', c, he, Or.inl ⟨k + 1, hinv'⟩, hc, fun h => absurd hb h⟩
  · obtain ⟨st', c, he, -, h1, -, hfr, hc⟩ := off_body_stop (p := p) hw hinv hb
    exact ⟨st', c, he, Or.inr ⟨h1, hfr⟩, hc, fun _ => h1⟩

lemma rPost (hw : 1 ≤ w) {a : ℕ} {st₀ : State} : ∀ st, RInv x D a st₀ st →
    (Expr.reg 1).eval w st ≠ some 0 → ∀ ω n o st' c,
      exec w p ω n ratioBody st = some (o, st', c) → o = .normal ∧ RInv x D a st₀ st' := by
  intro st hI hg ω n o st' c he
  obtain ⟨k, hinv⟩ := rInv_go hI hg
  obtain ⟨st1, c1, he1, hI1, -, -⟩ := off_body_run (p := p) hw hinv ω
  have := exec_unique he he1
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl, -⟩ := this
  exact ⟨rfl, hI1⟩

/-- **The ratio-coin loop from any stream position**: expected cost `≤ 68`. -/
theorem offLoop_expCost (hw : 1 ≤ w) (a : ℕ) (st₀ : State) :
    ExpCost w p (RInv x D a st₀) ratioLoop 68 := by
  have hrule := expCost_loop (w := w) (p := p) (e := .reg 1) (body := ratioBody)
    (I := RInv x D a st₀) (b := 31) (q := 2⁻¹)
    (fun st _ => ⟨_, reg1_eval st⟩) (rPost hw)
    (by
      rintro st ⟨hI, hg⟩
      obtain ⟨k, hinv⟩ := rInv_go hI hg
      have := expCost_of_triple (w := w) (p := p)
        (P := fun s => s = st) (s := ratioBody) (Q := fun _ _ => True) (B := 31)
        (fun ω s hs => by
          subst hs
          obtain ⟨st1, c1, he1, -, hc, -⟩ := off_body_run (p := p) hw hinv ω
          exact ⟨8, _, st1, c1, he1, trivial, hc⟩) st rfl
      simpa using this)
    (by
      intro st hI hg
      obtain ⟨k, hinv⟩ := rInv_go hI hg
      rw [← coins_bit_ne (a + k) (ratioDigit x D k)]
      refine measure_mono fun ω hω => ?_
      obtain ⟨st1, c1, he1, -, -, hstop⟩ := off_body_run (p := p) hw hinv ω
      exact ⟨8, st1, c1, he1, by rw [reg1_eval, hstop hω]⟩)
    (by simp)
  intro st hI
  refine (hrule st hI).trans (le_of_eq ?_)
  simp only [Expr.size]
  rw [ENNReal.div_eq_inv_mul, inv_inv]
  norm_num

/-- Halting runs of the ratio-coin loop end normally in the stopped state with the frame. -/
lemma offLoop_post (hw : 1 ≤ w) {a : ℕ} {st₀ st : State} (hI : RInv x D a st₀ st) {ω : ℕ → Bool}
    {n : ℕ} {o : Outcome} {st' : State} {c : ℕ}
    (he : exec w p ω n ratioLoop st = some (o, st', c)) : o = .normal ∧ Frame st₀ st' := by
  obtain ⟨ho, hI', hg⟩ := loop_post (I := RInv x D a st₀) (fun st _ => ⟨_, reg1_eval st⟩)
    (rPost (p := p) hw) n st o st' c hI he
  refine ⟨ho, ?_⟩
  rcases hI' with ⟨k, hk⟩ | h
  · rw [reg1_eval, hk.flag] at hg; simp at hg
  · exact h.2

/-! ### The straight-line pieces of an iteration -/

/-- After loading `x_i`. -/
def σ1 (st : State) : State :=
  { st with rregs := Function.update st.rregs 0 (st.rmem (st.regs 4 + st.regs 4)) }
/-- After loading `D_i`. -/
def σ2 (st : State) : State :=
  { st with rregs := Function.update st.rregs 1 (st.rmem (st.regs 4 + st.regs 4 + 1)) }
/-- After setting the flag. -/
def σ3 (st : State) : State := { st with regs := Function.update st.regs 1 1 }
/-- After storing the bit and advancing `i`. -/
def σT (st : State) : State :=
  { st with mem := Function.update st.mem (st.regs 4) (st.regs 0), touched := st.touch (st.regs 4),
            regs := Function.update st.regs 4 (st.regs 4 + 1) }

/-- The iteration after the two loads and the flag. -/
def sampRest : Stmt :=
  .seq ratioLoop (.seq (.store (.reg 4) (.reg 0)) (.assign 4 (.bin .add (.reg 4) (.const 1))))

lemma exec_s1 {st : State} (hi : st.regs 4 + st.regs 4 < 2 ^ w) (n : ℕ) :
    exec w p ω (n + 1) (.rassign 0 (.load (.bin .add (.reg 4) (.reg 4)))) st =
      some (.normal, σ1 st, 5) := by
  simp [exec, Expr.eval, RExpr.eval, BinOp.eval, hi, Expr.size, RExpr.size, σ1]

lemma exec_s2 (hw : 1 ≤ w) {st : State} (hi : st.regs 4 + st.regs 4 + 1 < 2 ^ w) (n : ℕ) :
    exec w p ω (n + 1) (.rassign 1 (.load (.bin .add (.bin .add (.reg 4) (.reg 4)) (.const 1))))
      st = some (.normal, σ2 st, 7) := by
  have h1 := pow_pos_one hw
  have hi' : st.regs 4 + st.regs 4 < 2 ^ w := by omega
  simp [exec, Expr.eval, RExpr.eval, BinOp.eval, hi, hi', h1, Expr.size, RExpr.size, σ2]

lemma exec_s3 (hw : 1 ≤ w) {st : State} (n : ℕ) :
    exec w p ω (n + 1) (.assign 1 (.const 1)) st = some (.normal, σ3 st, 2) := by
  have h1 := pow_pos_one hw
  simp [exec, Expr.eval, h1, Expr.size, σ3]

lemma exec_tail (hw : 1 ≤ w) {st : State} (hi : st.regs 4 + 1 < 2 ^ w) (n : ℕ) :
    exec w p ω (n + 2) (.seq (.store (.reg 4) (.reg 0)) (.assign 4 (.bin .add (.reg 4) (.const 1))))
      st = some (.normal, σT st, 8) := by
  have h1 := pow_pos_one hw
  simp [exec, Expr.eval, BinOp.eval, hi, h1, Expr.size, σT]

lemma offInv_start (st : State) :
    OffInv (st.rmem (st.regs 4 + st.regs 4)) (st.rmem (st.regs 4 + st.regs 4 + 1)) st.pos
      (σ3 (σ2 (σ1 st))) 0 (σ3 (σ2 (σ1 st))) where
  num := by simp [σ3, σ2, σ1, ratioNum]
  den := by simp [σ3, σ2, σ1]
  flag := by simp [σ3]
  pos := by simp [σ3, σ2, σ1]
  mem := rfl
  rmem := rfl
  touched := rfl
  r4 := rfl
  r5 := rfl

/-! ### Post-conditions through sequencing -/

lemma post_seq {P M Q : State → Prop} {s t : Stmt}
    (h1 : ∀ st, P st → ∀ ω n o st' c, exec w p ω n s st = some (o, st', c) → o = .normal ∧ M st')
    (h2 : ∀ st, M st → ∀ ω n o st' c, exec w p ω n t st = some (o, st', c) → o = .normal ∧ Q st') :
    ∀ st, P st → ∀ ω n o st' c, exec w p ω n (.seq s t) st = some (o, st', c) →
      o = .normal ∧ Q st' := by
  intro st hP ω n o st' c he
  cases n with
  | zero => simp [exec] at he
  | succ n =>
    rw [exec_seq_eq] at he
    split at he
    · simp at he
    · rename_i u st1 c1 hr
      exact absurd (h1 st hP ω n _ _ _ hr).1 (by simp)
    · rename_i st1 c1 hr
      split at he
      · simp at he
      · rename_i o2 st2 c2 hr2
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        exact h2 st1 (h1 st hP ω n _ _ _ hr).2 ω n _ _ _ hr2

lemma post_det {P Q : State → Prop} {s : Stmt} (σ : State → State) (c₀ : ℕ)
    (hrun : ∀ st, P st → ∀ ω, ∃ n, exec w p ω n s st = some (.normal, σ st, c₀))
    (hQ : ∀ st, P st → Q (σ st)) :
    ∀ st, P st → ∀ ω n o st' c, exec w p ω n s st = some (o, st', c) → o = .normal ∧ Q st' := by
  intro st hP ω n o st' c he
  obtain ⟨n', hn'⟩ := hrun st hP ω
  have := exec_unique he hn'
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl, -⟩ := this
  exact ⟨rfl, hQ st hP⟩

/-! ### Expected cost of the pass -/

/-- Outer invariant with `k` iterations left. -/
def OutI (m : ℕ) (k : ℕ) (st : State) : Prop :=
  st.regs 5 = m ∧ st.regs 4 + k = m ∧ 2 * m < 2 ^ w

lemma sampBody_expCost (hw : 1 ≤ w) (m k : ℕ) :
    ExpCost w p (OutI (w := w) m (k + 1)) sampBody 94 ∧
    (∀ st, OutI (w := w) m (k + 1) st → ∀ ω n o st' c,
      exec w p ω n sampBody st = some (o, st', c) → o = .normal ∧ OutI (w := w) m k st') := by
  -- states before the ratio-coin loop
  let P3 : State → Prop := fun st => ∃ st₀, OutI (w := w) m (k + 1) st₀ ∧ st = σ3 (σ2 (σ1 st₀))
  let ML : State → Prop := fun st => st.regs 5 = m ∧ st.regs 4 + (k + 1) = m ∧ 2 * m < 2 ^ w
  have hL : ExpCost w p P3 ratioLoop 68 := by
    rintro st ⟨st₀, -, rfl⟩
    exact offLoop_expCost hw _ _ _ (Or.inl ⟨0, offInv_start st₀⟩)
  have hLpost : ∀ st, P3 st → ∀ ω n o st' c, exec w p ω n ratioLoop st = some (o, st', c) →
      o = .normal ∧ ML st' := by
    rintro st ⟨st₀, ⟨h5, h4, hm⟩, rfl⟩ ω n o st' c he
    obtain ⟨ho, hfr⟩ := offLoop_post hw (Or.inl ⟨0, offInv_start st₀⟩) he
    refine ⟨ho, ?_, ?_, hm⟩
    · rw [hfr.r5]; simpa [σ3, σ2, σ1] using h5
    · rw [hfr.r4]; simpa [σ3, σ2, σ1] using h4
  have htail : ∀ ω, Triple w p ω ML (.seq (.store (.reg 4) (.reg 0))
      (.assign 4 (.bin .add (.reg 4) (.const 1)))) (fun _ _ => True) 8 := by
    intro ω st ⟨h5, h4, hm⟩
    exact ⟨2, _, _, 8, exec_tail hw (by omega) 0, trivial, le_rfl⟩
  have hR := expCost_seq_det_right hL hLpost htail
  have hRpost : ∀ st, P3 st → ∀ ω n o st' c, exec w p ω n sampRest st = some (o, st', c) →
      o = .normal ∧ OutI (w := w) m k st' :=
    post_seq hLpost (post_det σT 8 (fun st h ω => ⟨2, exec_tail hw (by
      obtain ⟨h5, h4, hm⟩ := h; omega) 0⟩)
      (fun st ⟨h5, h4, hm⟩ => ⟨by simp [σT, h5], by simp [σT]; omega, hm⟩))
  -- the three straight-line statements
  let P2 : State → Prop := fun st => ∃ st₀, OutI (w := w) m (k + 1) st₀ ∧ st = σ2 (σ1 st₀)
  let P1 : State → Prop := fun st => ∃ st₀, OutI (w := w) m (k + 1) st₀ ∧ st = σ1 st₀
  have hC := expCost_seq_det_left (w := w) (p := p) (P := P2) (M := P3) (B₁ := 2)
    (s := .assign 1 (.const 1)) σ3
    (fun st _ => ⟨2, le_rfl, fun ω => ⟨1, exec_s3 hw 0⟩⟩)
    (by rintro st ⟨st₀, h, rfl⟩; exact ⟨st₀, h, rfl⟩) hR
  have hB := expCost_seq_det_left (w := w) (p := p) (P := P1) (M := P2) (B₁ := 7)
    (s := .rassign 1 (.load (.bin .add (.bin .add (.reg 4) (.reg 4)) (.const 1)))) σ2
    (by
      rintro st ⟨st₀, ⟨h5, h4, hm⟩, rfl⟩
      exact ⟨7, le_rfl, fun ω => ⟨1, exec_s2 hw (by simp [σ1]; omega) 0⟩⟩)
    (by rintro st ⟨st₀, h, rfl⟩; exact ⟨st₀, h, rfl⟩) hC
  have hA := expCost_seq_det_left (w := w) (p := p) (P := OutI (w := w) m (k + 1)) (M := P1)
    (B₁ := 5) (s := .rassign 0 (.load (.bin .add (.reg 4) (.reg 4)))) σ1
    (by
      rintro st ⟨h5, h4, hm⟩
      exact ⟨5, le_rfl, fun ω => ⟨1, exec_s1 (by omega) 0⟩⟩)
    (fun st h => ⟨st, h, rfl⟩) hB
  refine ⟨fun st hst => (hA st hst).trans (le_of_eq (by norm_num)), ?_⟩
  refine post_det σ1 5 (fun st ⟨h5, h4, hm⟩ ω => ⟨1, exec_s1 (by omega) 0⟩)
    (Q := P1) (fun st h => ⟨st, h, rfl⟩) |> fun h1 => post_seq h1 ?_
  refine post_seq (M := P2) (post_det σ2 7 (by
      rintro st ⟨st₀, ⟨h5, h4, hm⟩, rfl⟩ ω
      exact ⟨1, exec_s2 hw (by simp [σ1]; omega) 0⟩)
    (by rintro st ⟨st₀, h, rfl⟩; exact ⟨st₀, h, rfl⟩)) ?_
  exact post_seq (M := P3) (post_det σ3 2 (fun st _ ω => ⟨1, exec_s3 hw 0⟩)
    (by rintro st ⟨st₀, h, rfl⟩; exact ⟨st₀, h, rfl⟩)) hRpost

/-- **Expected cost of the sampling pass**: `≤ 98 m + 4` operations, from any state with
`i = 0`, `m` in register `5` and `2m < 2^w`. -/
theorem sampLoop_expCost (hw : 1 ≤ w) (m : ℕ) :
    ExpCost w p (fun st => st.regs 4 = 0 ∧ st.regs 5 = m ∧ 2 * m < 2 ^ w) sampLoop (98 * m + 4) := by
  have h1 := pow_pos_one hw
  have hfor := expCost_for (w := w) (p := p) (I := OutI (w := w) m) (e := sampGuard)
    (body := sampBody) (b := 94)
    (by
      rintro st ⟨h5, h4, hm⟩
      have h4' : st.regs 4 = m := by omega
      simp [sampGuard, Expr.eval, BinOp.eval, h5, h4'])
    (by
      rintro k st ⟨h5, h4, hm⟩
      refine ⟨1, ?_, one_ne_zero⟩
      have hlt : st.regs 4 < m := by omega
      simp [sampGuard, Expr.eval, BinOp.eval, h5, hlt]; omega)
    (fun k => (sampBody_expCost hw m k).1) (fun k => (sampBody_expCost hw m k).2) m
  rintro st ⟨h4, h5, hm⟩
  refine (hfor st ⟨h5, by omega, hm⟩).trans (le_of_eq ?_)
  simp only [sampGuard, Expr.size]
  norm_num
  ring


/-! ### Functional correctness on the shared stream -/

open Classical in
/-- Position (relative to `a`) of the first difference between the bits and the digits of `x/D`
(`0` if there is none). -/
def firstDiff (x D : ℝ) (a : ℕ) (ω : ℕ → Bool) : ℕ :=
  if h : ∃ N, ω (a + N) ≠ ratioDigit x D N then Nat.find h else 0

/-- Coin numerator of edge `i` in real memory `R`. -/
def xOf (R : ℕ → ℝ) (i : ℕ) : ℝ := R (i + i)
/-- Coin denominator of edge `i` in real memory `R`. -/
def DOf (R : ℕ → ℝ) (i : ℕ) : ℝ := R (i + i + 1)

/-- Start positions of the coins on the shared stream (the pass starts at `a₀`). -/
def posSeq (R : ℕ → ℝ) (a₀ : ℕ) (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => a₀
  | i + 1 => posSeq R a₀ ω i + firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 1

/-- The coin of edge `i` terminates. -/
def CoinTerm (R : ℕ → ℝ) (a₀ : ℕ) (ω : ℕ → Bool) (i : ℕ) : Prop :=
  ∃ N, ω (posSeq R a₀ ω i + N) ≠ ratioDigit (xOf R i) (DOf R i) N

open Classical in
/-- The ratio coin of edge `i`, run on its window of the shared stream. -/
def outBit (R : ℕ → ℝ) (a₀ : ℕ) (ω : ℕ → Bool) (i : ℕ) : ℕ :=
  bitNat (decide (ω ∈ ratioCoinTrue (xOf R i) (DOf R i) (posSeq R a₀ ω i)))

lemma firstDiff_spec {a : ℕ} (h : ∃ N, ω (a + N) ≠ ratioDigit x D N) :
    (∀ j < firstDiff x D a ω, ω (a + j) = ratioDigit x D j) ∧
      ω (a + firstDiff x D a ω) ≠ ratioDigit x D (firstDiff x D a ω) := by
  classical
  have e : firstDiff x D a ω = Nat.find h := by
    unfold firstDiff; rw [dite_eq_left h]
  rw [e]
  exact ⟨fun j hj => by simpa using Nat.find_min h hj, Nat.find_spec h⟩

lemma mem_ratioCoinTrue_iff {a N : ℕ} (hmatch : ∀ j < N, ω (a + j) = ratioDigit x D j)
    (hdiff : ω (a + N) ≠ ratioDigit x D N) :
    ω ∈ ratioCoinTrue x D a ↔ ratioDigit x D N = true := by
  constructor
  · intro hω
    simp only [ratioCoinTrue, Set.mem_iUnion] at hω
    obtain ⟨i, h1, h2, h3⟩ := hω
    rcases lt_trichotomy i N with h | rfl | h
    · have := hmatch i h; rw [h2, h3] at this; simp at this
    · exact h3
    · exact absurd (h1 N h) hdiff
  · intro hd
    simp only [ratioCoinTrue, Set.mem_iUnion]
    refine ⟨N, hmatch, ?_, hd⟩
    rw [hd] at hdiff; simpa using hdiff

open Classical in
lemma bitNat_coin {a N : ℕ} (hmatch : ∀ j < N, ω (a + j) = ratioDigit x D j)
    (hdiff : ω (a + N) ≠ ratioDigit x D N) :
    bitNat (decide (ω ∈ ratioCoinTrue x D a)) = bitNat (ratioDigit x D N) := by
  have := mem_ratioCoinTrue_iff hmatch hdiff
  cases hd : ratioDigit x D N
  · rw [hd] at this; simp [bitNat, this]
  · rw [hd] at this; simp [bitNat, this]

/-- Invariant of the pass after `i` edges. -/
structure DInv (m : ℕ) (R : ℕ → ℝ) (a₀ : ℕ) (ω : ℕ → Bool) (mem₀ : ℕ → ℕ) (t₀ i : ℕ)
    (st : State) : Prop where
  r4 : st.regs 4 = i
  r5 : st.regs 5 = m
  rmem : st.rmem = R
  pos : st.pos = posSeq R a₀ ω i
  out : ∀ j < i, st.mem j = outBit R a₀ ω j
  rest : ∀ j, i ≤ j → st.mem j = mem₀ j
  touched : st.touched = max t₀ i
  hm : 2 * m < 2 ^ w

/-- One iteration of the pass on the shared stream. -/
lemma sampBody_run (hw : 1 ≤ w) {m : ℕ} {R : ℕ → ℝ} {a₀ : ℕ} {mem₀ : ℕ → ℕ} {t₀ i : ℕ}
    {st : State} (hI : DInv (w := w) m R a₀ ω mem₀ t₀ i st) (him : i < m)
    (hT : CoinTerm R a₀ ω i) :
    ∃ st' c, exec w p ω (firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 13) sampBody st =
      some (.normal, st', c) ∧ DInv (w := w) m R a₀ ω mem₀ t₀ (i + 1) st' ∧
      c ≤ 33 * (firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 1) + 28 := by
  obtain ⟨h4, h5, hR, hpos, hout, hrest, ht, hm⟩ := hI
  set N := firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω with hN
  obtain ⟨hmatch, hdiff⟩ := firstDiff_spec (x := xOf R i) (D := DOf R i) hT
  rw [← hN] at hmatch hdiff
  have hinv := offInv_start st
  have hx : st.rmem (st.regs 4 + st.regs 4) = xOf R i := by rw [hR, h4]; rfl
  have hD : st.rmem (st.regs 4 + st.regs 4 + 1) = DOf R i := by rw [hR, h4]; rfl
  rw [hx, hD, hpos] at hinv
  obtain ⟨st4, cL, hL, h0, hp4, hfr, hcL⟩ := off_loop_spec (p := p) (ω := ω) hw N 0 _ hinv
    (fun j _ hj => hmatch j (by omega)) (by simpa using hdiff)
  have h34 : st4.regs 4 = i := by rw [hfr.r4]; simp [σ3, σ2, σ1, h4]
  have h35 : st4.regs 5 = m := by rw [hfr.r5]; simp [σ3, σ2, σ1, h5]
  have hT' := exec_tail (p := p) (ω := ω) hw (st := st4) (by rw [h34]; omega) (N + 7)
  rw [show N + 7 + 2 = N + 9 by omega] at hT'
  have hRest := exec_seq_normal hL hT'
  have h3 := exec_seq_normal (exec_s3 (p := p) (ω := ω) hw (st := σ2 (σ1 st)) (N + 9)) hRest
  have h2 := exec_seq_normal (exec_s2 (p := p) (ω := ω) hw (st := σ1 st)
    (by simp [σ1, h4]; omega) (N + 10)) h3
  have h1 := exec_seq_normal (exec_s1 (p := p) (ω := ω) (st := st)
    (by rw [h4]; omega) (N + 11)) h2
  refine ⟨σT st4, _, h1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hm⟩, by omega⟩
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

/-- **Functional correctness of the pass.** If every coin terminates, the pass halts; the bit of
edge `j` is the ratio coin of edge `j` on its window `posSeq j` of the shared stream; the final
position is `posSeq m`; the cost is at most `∑_j (33 (N_j + 1) + 32) + 4`, `N_j + 1` the number of
bits read by coin `j`. -/
theorem sampLoop_runs (hw : 1 ≤ w) {m : ℕ} {R : ℕ → ℝ} {a₀ : ℕ} {mem₀ : ℕ → ℕ} {t₀ : ℕ} :
    ∀ k i (st : State), i + k = m → DInv (w := w) m R a₀ ω mem₀ t₀ i st →
      (∀ j, i ≤ j → j < m → CoinTerm R a₀ ω j) →
      ∃ n st' c, exec w p ω n sampLoop st = some (.normal, st', c) ∧
        DInv (w := w) m R a₀ ω mem₀ t₀ m st' ∧
        c ≤ ∑ j ∈ Finset.Ico i m,
          (33 * (firstDiff (xOf R j) (DOf R j) (posSeq R a₀ ω j) ω + 1) + 32) + 4 := by
  have h1 := pow_pos_one hw
  intro k
  induction k with
  | zero =>
    intro i st hik hI _
    have him : i = m := by omega
    subst him
    have hg : sampGuard.eval w st = some 0 := by
      simp [sampGuard, Expr.eval, BinOp.eval, hI.r4, hI.r5]
    refine ⟨1, st, _, exec_loop_exit (n := 0) hg, hI, ?_⟩
    simp [sampGuard, Expr.size]
  | succ k ih =>
    intro i st hik hI hT
    have him : i < m := by omega
    obtain ⟨st1, c1, hb, hI1, hc1⟩ := sampBody_run (p := p) hw hI him (hT i le_rfl him)
    obtain ⟨n2, st2, c2, hl, hI2, hc2⟩ := ih (i + 1) st1 (by omega) hI1
      (fun j hj hj' => hT j (by omega) hj')
    have hg : sampGuard.eval w st = some 1 := by
      have hm := hI.hm
      simp [sampGuard, Expr.eval, BinOp.eval, hI.r4, hI.r5, him]; omega
    set n1 := firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 13
    refine ⟨max n1 n2 + 1, st2, _, exec_loop_iter hg one_ne_zero
      (exec_mono (le_max_left _ _) hb) (exec_mono (le_max_right _ _) hl), hI2, ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot him]
    simp only [sampGuard, Expr.size]
    omega

/-! ### The law of each output bit -/

lemma firstDiff_congr {a : ℕ} {ω ω' : ℕ → Bool} (h : ∃ N, ω (a + N) ≠ ratioDigit x D N)
    (hag : ∀ j ≤ firstDiff x D a ω, ω' (a + j) = ω (a + j)) :
    (∃ N, ω' (a + N) ≠ ratioDigit x D N) ∧ firstDiff x D a ω' = firstDiff x D a ω := by
  obtain ⟨hmatch, hdiff⟩ := firstDiff_spec h
  have h' : ∃ N, ω' (a + N) ≠ ratioDigit x D N :=
    ⟨firstDiff x D a ω, by rw [hag _ le_rfl]; exact hdiff⟩
  refine ⟨h', ?_⟩
  obtain ⟨hmatch', hdiff'⟩ := firstDiff_spec h'
  rcases lt_trichotomy (firstDiff x D a ω') (firstDiff x D a ω) with hl | he | hl
  · exact absurd ((hag _ hl.le).trans (hmatch _ hl)) hdiff'
  · exact he
  · exact absurd ((hag _ le_rfl).symm.trans (hmatch' _ hl)) hdiff

/-- The event that the first `i` coins terminate and coin `i` starts at `q`. -/
def StartAt (R : ℕ → ℝ) (a₀ i q : ℕ) : Set (ℕ → Bool) :=
  {ω | (∀ j < i, CoinTerm R a₀ ω j) ∧ posSeq R a₀ ω i = q}

lemma posSeq_mono (R : ℕ → ℝ) (a₀ : ℕ) (ω : ℕ → Bool) {i j : ℕ} (h : i ≤ j) :
    posSeq R a₀ ω i ≤ posSeq R a₀ ω j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => simp only [posSeq]; omega

/-- `StartAt` depends only on the bits below `q`. -/
lemma startAt_dep (R : ℕ → ℝ) (a₀ : ℕ) :
    ∀ i (ω ω' : ℕ → Bool), (∀ j < i, CoinTerm R a₀ ω j) →
      (∀ k < posSeq R a₀ ω i, ω' k = ω k) →
      (∀ j < i, CoinTerm R a₀ ω' j) ∧ ∀ j ≤ i, posSeq R a₀ ω' j = posSeq R a₀ ω j := by
  intro i
  induction i with
  | zero => intro ω ω' _ _; exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => by
      rw [Nat.le_zero.1 hj]; rfl⟩
  | succ i ih =>
    intro ω ω' hT hag
    have hmon := posSeq_mono R a₀ ω (show i ≤ i + 1 by omega)
    obtain ⟨hT', hpos'⟩ := ih ω ω' (fun j hj => hT j (by omega)) (fun k hk => hag k (by omega))
    have hTi := hT i (by omega)
    have hpi := hpos' i le_rfl
    have hc := firstDiff_congr (x := xOf R i) (D := DOf R i) (ω' := ω') hTi (fun j hj => by
      apply hag
      show posSeq R a₀ ω i + j <
        posSeq R a₀ ω i + firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 1
      omega)
    have hpi1 : posSeq R a₀ ω' (i + 1) = posSeq R a₀ ω (i + 1) := by
      simp only [posSeq]; rw [hpi, hc.2]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hT' j hj
      · unfold CoinTerm; rw [hpi]; exact hc.1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_iff.2 hj) with hj | rfl
      · exact hpos' j (by omega)
      · exact hpi1

lemma measurableSet_startAt (R : ℕ → ℝ) (a₀ i q : ℕ) : MeasurableSet (StartAt R a₀ i q) := by
  classical
  have : StartAt R a₀ i q = ⋃ l ∈ {l : List Bool | l.length = q ∧ (cylL 0 l ∩ StartAt R a₀ i q).Nonempty},
      cylL 0 l := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hω
      refine ⟨window ω 0 q, ⟨by simp [window], ω, mem_cylL_window ω 0 q, hω⟩,
        mem_cylL_window ω 0 q⟩
    · rintro ⟨l, ⟨hl, ω₀, h0, hS⟩, hω⟩
      obtain ⟨hT, hp⟩ := hS
      have hag : ∀ k < posSeq R a₀ ω₀ i, ω k = ω₀ k := by
        intro k hk
        have e1 := h0 k (by omega)
        have e2 := hω k (by omega)
        simp only [zero_add] at e1 e2
        rw [e1, e2]
      obtain ⟨hT', hp'⟩ := startAt_dep R a₀ i ω₀ ω hT hag
      exact ⟨hT', by rw [hp' i le_rfl, hp]⟩
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun l _ => measurableSet_cylL 0 l

/-- Coins that never stop form a null event, at every coin. -/
lemma coins_not_coinTerm (R : ℕ → ℝ) (a₀ i : ℕ) :
    coins {ω | ¬ CoinTerm R a₀ ω i} = 0 := by
  have hsub : {ω | ¬ CoinTerm R a₀ ω i} ⊆
      ⋃ q, ⋂ k, prefixMatch (xOf R i) (DOf R i) q k := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, CoinTerm, not_exists, not_not] at hω
    simp only [Set.mem_iUnion, Set.mem_iInter]
    exact ⟨posSeq R a₀ ω i, fun k j _ => hω j⟩
  exact measure_mono_null hsub (measure_iUnion_null fun q => lemma_4_1_terminates q)

/-- **Law of each output bit.** For `0 < D_i` and `0 ≤ x_i ≤ D_i`, the bit of edge `i` (the ratio
coin of edge `i` on its window of the shared stream) is `1` with probability exactly `x_i/D_i`. -/
theorem sampLoop_bit_law (R : ℕ → ℝ) (a₀ i : ℕ) (hD : 0 < DOf R i) (hx0 : 0 ≤ xOf R i)
    (hxD : xOf R i ≤ DOf R i) :
    coins {ω | outBit R a₀ ω i = 1} = ENNReal.ofReal (xOf R i / DOf R i) := by
  classical
  set B : ℕ → Set (ℕ → Bool) := fun q => ratioCoinTrue (xOf R i) (DOf R i) q
  set A : ℕ → Set (ℕ → Bool) := fun q => StartAt R a₀ i q
  have hNull : coins {ω | ∃ j < i, ¬ CoinTerm R a₀ ω j} = 0 := by
    have : {ω | ∃ j < i, ¬ CoinTerm R a₀ ω j} ⊆ ⋃ j, {ω | ¬ CoinTerm R a₀ ω j} := by
      intro ω ⟨j, _, hj⟩; exact Set.mem_iUnion.2 ⟨j, hj⟩
    exact measure_mono_null this (measure_iUnion_null fun j => coins_not_coinTerm R a₀ j)
  have hAdisj : Pairwise (Function.onFun Disjoint A) := by
    intro q q' hqq'
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, h1⟩ ⟨-, h2⟩
    exact hqq' (h1.symm.trans h2)
  have hAB : ∀ q, coins (A q ∩ B q) = coins (A q) * ENNReal.ofReal (xOf R i / DOf R i) := by
    intro q
    have := lintegral_indicator_indep q (measurableSet_startAt R a₀ i q)
      (fun ω ω' hag => by
        constructor
        · rintro ⟨hT, hp⟩
          obtain ⟨hT', hp'⟩ := startAt_dep R a₀ i ω ω' hT (fun k hk => (hag k (by omega)).symm)
          exact ⟨hT', by rw [hp' i le_rfl, hp]⟩
        · rintro ⟨hT, hp⟩
          obtain ⟨hT', hp'⟩ := startAt_dep R a₀ i ω' ω hT (fun k hk => hag k (by omega))
          exact ⟨hT', by rw [hp' i le_rfl, hp]⟩)
      (g := (B q).indicator 1)
      (measurable_one.indicator (measurableSet_ratioCoinTrue _ _ q))
      (fun ω ω' hag => by
        have : ω ∈ B q ↔ ω' ∈ B q := by
          simp only [B, ratioCoinTrue, stopTrueAt, Set.mem_iUnion, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨k, h1, h2, h3⟩
            exact ⟨k, fun j hj => by rw [← hag _ (by omega)]; exact h1 j hj,
              by rw [← hag _ (by omega)]; exact h2, h3⟩
          · rintro ⟨k, h1, h2, h3⟩
            exact ⟨k, fun j hj => by rw [hag _ (by omega)]; exact h1 j hj,
              by rw [hag _ (by omega)]; exact h2, h3⟩
        by_cases h : ω ∈ B q
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.1 h)]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (this.2 h'))])
    rw [lintegral_indicator_one (measurableSet_ratioCoinTrue _ _ q),
      lemma_4_1_law hD hx0 hxD q] at this
    rw [← this, ← lintegral_indicator_one ((measurableSet_startAt R a₀ i q).inter
      (measurableSet_ratioCoinTrue _ _ q))]
    congr 1; ext ω
    by_cases h1 : ω ∈ A q <;> by_cases h2 : ω ∈ B q <;> simp [h1, h2, Set.indicator, B, A]
  have hUnion : coins (⋃ q, A q) = 1 := by
    have hc : (⋃ q, A q)ᶜ ⊆ {ω | ∃ j < i, ¬ CoinTerm R a₀ ω j} := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hcon
      exact hω (Set.mem_iUnion.2 ⟨posSeq R a₀ ω i, hcon, rfl⟩)
    have h0 := measure_mono_null hc hNull
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion fun q => measurableSet_startAt R a₀ i q)]
    exact h0
  have hsumA : ∑' q, coins (A q) = 1 := by
    rw [← measure_iUnion hAdisj (fun q => measurableSet_startAt R a₀ i q), hUnion]
  have hmeasAB : coins (⋃ q, A q ∩ B q) = ENNReal.ofReal (xOf R i / DOf R i) := by
    calc coins (⋃ q, A q ∩ B q) = ∑' q, coins (A q ∩ B q) :=
          measure_iUnion (fun q q' h => (hAdisj h).mono Set.inter_subset_left
            Set.inter_subset_left)
            (fun q => (measurableSet_startAt R a₀ i q).inter (measurableSet_ratioCoinTrue _ _ q))
      _ = ∑' q, coins (A q) * ENNReal.ofReal (xOf R i / DOf R i) := tsum_congr hAB
      _ = _ := by rw [ENNReal.tsum_mul_right, hsumA, one_mul]
  apply le_antisymm
  · calc coins {ω | outBit R a₀ ω i = 1}
        ≤ coins ((⋃ q, A q ∩ B q) ∪ {ω | ∃ j < i, ¬ CoinTerm R a₀ ω j}) := by
          refine measure_mono fun ω hω => ?_
          by_cases hT : ∀ j < i, CoinTerm R a₀ ω j
          · left
            refine Set.mem_iUnion.2 ⟨posSeq R a₀ ω i, ⟨hT, rfl⟩, ?_⟩
            show ω ∈ ratioCoinTrue (xOf R i) (DOf R i) (posSeq R a₀ ω i)
            by_contra h
            have h1 : outBit R a₀ ω i = 1 := hω
            have h0 : outBit R a₀ ω i = 0 := by simp [outBit, bitNat, h]
            omega
          · right; push Not at hT; exact hT
      _ ≤ coins (⋃ q, A q ∩ B q) + coins {ω | ∃ j < i, ¬ CoinTerm R a₀ ω j} :=
          measure_union_le _ _
      _ = _ := by rw [hNull, add_zero, hmeasAB]
  · rw [← hmeasAB]
    refine measure_mono fun ω hω => ?_
    obtain ⟨q, ⟨-, hp⟩, hB⟩ := Set.mem_iUnion.1 hω
    have hB' : ω ∈ ratioCoinTrue (xOf R i) (DOf R i) (posSeq R a₀ ω i) := by rw [hp]; exact hB
    show outBit R a₀ ω i = 1
    simp [outBit, bitNat, hB']

end

end ExactMinCut.Section05

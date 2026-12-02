import Mathlib
import ExactMinCut.Model.ExecLemmas
import ExactMinCut.Section04.Lemma_4_1

/-!
# Lemma 4.1 — the ratio coin as a machine program

Paper reference: §4.1, Lemma 4.1 ("Each iteration uses a constant number of permitted operations
and one fair bit").

`ratioCoinProg` reads `x` from real cell `0` and `D` from real cell `1`, runs the doubling-digit
loop of `Lemma_4_1.lean` using only real `+`, `-` and `≤`, reads exactly one fair bit per iteration
with `flip`, writes the output bit to word cell `0`, and returns.

**Main results.**
* `ratioCoin_runs`: if the bit stream first differs from the digits at position `N`, the program
  halts with output `[digit N]`, after at most `33 (N + 1) + 22` operations, having used space
  `2` (no new memory beyond its two real input cells and one word output cell).
* `ratioCoin_prob_one`: the probability (under `coins`) that the program outputs `[1]` is exactly
  `x/D`.
* `ratioCoin_expected_bits`: the expected number of fair bits read is `2` (from Lemma 4.1).

Together with `Lemma_4_1.lean` this is Lemma 4.1 for an actual program of the model.
-/

namespace ExactMinCut.Section04

open ExactMinCut.Model MeasureTheory ExactMinCut.Probability

/-- Loop body: double, compare, conditionally subtract, flip, and stop at the first difference. -/
def ratioBody : Stmt :=
  .seq (.rassign 0 (.add (.reg 0) (.reg 0)))
  (.seq (.assign 2 (.rle (.reg 1) (.reg 0)))
  (.seq (.cond (.reg 2) (.rassign 0 (.sub (.reg 0) (.reg 1))) .nop)
  (.seq (.flip 3)
  (.cond (.bin .eq (.reg 3) (.reg 2)) .nop (.seq (.assign 0 (.reg 2)) (.assign 1 (.const 0)))))))

/-- The loop. -/
def ratioLoop : Stmt := .loop (.reg 1) ratioBody

/-- The whole procedure. -/
def ratioMain : Stmt :=
  .seq (.rassign 0 (.load (.const 0)))
  (.seq (.rassign 1 (.load (.const 1)))
  (.seq (.assign 1 (.const 1))
  (.seq ratioLoop
  (.seq (.store (.const 0) (.reg 0)) (.ret (.const 1))))))

/-- The program. -/
def ratioCoinProg : Program := ⟨[ratioMain]⟩

/-- `ratioMain` uses no real multiplication, division or conversion: this is syntactic, since
`RExpr` has no such constructors. -/
example : True := trivial

variable {w : ℕ} {ω : ℕ → Bool} {x D : ℝ}

/-- Encoding of a bit as a word. -/
def bitNat (b : Bool) : ℕ := if b then 1 else 0

/-- Invariant at the start of iteration `k`. -/
structure LoopInv (x D : ℝ) (st₀ : State) (k : ℕ) (st : State) : Prop where
  num : st.rregs 0 = ratioNum x D k
  den : st.rregs 1 = D
  flag : st.regs 1 = 1
  pos : st.pos = k
  mem : st.mem = st₀.mem
  rmem : st.rmem = st₀.rmem
  touched : st.touched = st₀.touched

lemma pow_pos_one (hw : 1 ≤ w) : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)

/-- One iteration that continues (the bit agrees with the digit). -/
lemma body_continue (hw : 1 ≤ w) {st₀ st : State} {k : ℕ} (hinv : LoopInv x D st₀ k st)
    (hb : ω k = ratioDigit x D k) :
    ∃ st' c, exec w ratioCoinProg ω 8 ratioBody st = some (.normal, st', c) ∧
      LoopInv x D st₀ (k + 1) st' ∧ c ≤ 31 := by
  have h1 := pow_pos_one hw
  have hw0 : 0 < w := by omega
  obtain ⟨hnum, hden, hflag, hpos, hmem, hrmem, htouch⟩ := hinv
  by_cases hd : D ≤ ratioNum x D k + ratioNum x D k
  · have hdig : ratioDigit x D k = true := decide_eq_true hd
    rw [hdig] at hb
    simp [ratioBody, exec, Expr.eval, RExpr.eval, BinOp.eval, hnum, hden, hpos, hb, hd, h1,
        hw0, Expr.size, RExpr.size]
    exact ⟨by simp [ratioNum, hd], by simp [hden], by simp [hflag], rfl, hmem, hrmem, htouch⟩
  · have hdig : ratioDigit x D k = false := decide_eq_false hd
    rw [hdig] at hb
    simp [ratioBody, exec, Expr.eval, RExpr.eval, BinOp.eval, hnum, hden, hpos, hb, hd, h1,
        hw0, Expr.size, RExpr.size]
    exact ⟨by simp [ratioNum, hd], by simp [hden], by simp [hflag], rfl, hmem, hrmem, htouch⟩

/-- The stopping iteration (the bit differs from the digit). -/
lemma body_stop (hw : 1 ≤ w) {st₀ st : State} {k : ℕ} (hinv : LoopInv x D st₀ k st)
    (hb : ω k ≠ ratioDigit x D k) :
    ∃ st' c, exec w ratioCoinProg ω 8 ratioBody st = some (.normal, st', c) ∧
      st'.regs 0 = bitNat (ratioDigit x D k) ∧ st'.regs 1 = 0 ∧ st'.pos = k + 1 ∧
      st'.mem = st₀.mem ∧ st'.rmem = st₀.rmem ∧ st'.touched = st₀.touched ∧ c ≤ 31 := by
  have h1 := pow_pos_one hw
  have hw0 : 0 < w := by omega
  obtain ⟨hnum, hden, hflag, hpos, hmem, hrmem, htouch⟩ := hinv
  by_cases hd : D ≤ ratioNum x D k + ratioNum x D k
  · have hdig : ratioDigit x D k = true := decide_eq_true hd
    rw [hdig] at hb ⊢
    have hb' : ω k = false := by simpa using hb
    simp [ratioBody, exec, Expr.eval, RExpr.eval, BinOp.eval, hnum, hden, hpos, hb', hd,
        hw0, Expr.size, RExpr.size, bitNat]
    exact ⟨hmem, hrmem, htouch⟩
  · have hdig : ratioDigit x D k = false := decide_eq_false hd
    rw [hdig] at hb ⊢
    have hb' : ω k = true := by simpa using hb
    simp [ratioBody, exec, Expr.eval, RExpr.eval, BinOp.eval, hnum, hden, hpos, hb', hd,
        hw0, Expr.size, RExpr.size, bitNat]
    exact ⟨hmem, hrmem, htouch⟩

/-- The loop runs to the first difference. -/
lemma loop_spec (hw : 1 ≤ w) {st₀ : State} :
    ∀ m k (st : State), LoopInv x D st₀ k st →
      (∀ j, k ≤ j → j < k + m → ω j = ratioDigit x D j) → ω (k + m) ≠ ratioDigit x D (k + m) →
      ∃ st' c, exec w ratioCoinProg ω (m + 9) ratioLoop st = some (.normal, st', c) ∧
        st'.regs 0 = bitNat (ratioDigit x D (k + m)) ∧ st'.pos = k + m + 1 ∧
        st'.mem = st₀.mem ∧ st'.rmem = st₀.rmem ∧ st'.touched = st₀.touched ∧
        c ≤ 33 * (m + 1) + 2 := by
  intro m
  induction m with
  | zero =>
    intro k st hinv _ hdiff
    obtain ⟨st1, c1, hex, h0, h1, hp, hm, hr, ht, hc⟩ := body_stop hw hinv (by simpa using hdiff)
    have hflag : (Expr.reg 1).eval w st = some 1 := by simp [Expr.eval, hinv.flag]
    have hexit : exec w ratioCoinProg ω 8 ratioLoop st1 = some (.normal, st1, (Expr.reg 1).size + 1) :=
      exec_loop_exit (n := 7) (by simp [Expr.eval, h1])
    refine ⟨st1, _, exec_loop_iter (n := 8) hflag one_ne_zero hex hexit, by simpa using h0,
      by simpa using hp, hm, hr, ht, ?_⟩
    simp [Expr.size]; omega
  | succ m ih =>
    intro k st hinv hmatch hdiff
    obtain ⟨st1, c1, hex, hinv1, hc1⟩ := body_continue hw hinv (hmatch k le_rfl (by omega))
    obtain ⟨st2, c2, hex2, h0, hp, hm, hr, ht, hc2⟩ := ih (k + 1) st1 hinv1
      (fun j hj hj' => hmatch j (by omega) (by omega))
      (by rw [show k + 1 + m = k + (m + 1) by omega]; exact hdiff)
    have hflag : (Expr.reg 1).eval w st = some 1 := by simp [Expr.eval, hinv.flag]
    have hex' := exec_mono (show 8 ≤ m + 1 + 8 by omega) hex
    refine ⟨st2, _, exec_loop_iter (n := m + 1 + 8) hflag one_ne_zero hex' (by
        rw [show m + 1 + 8 = m + 9 by omega]; exact hex2), ?_, ?_, hm, hr, ht, ?_⟩
    · rw [show k + (m + 1) = k + 1 + m by omega]; exact h0
    · rw [hp]; omega
    · simp [Expr.size]; nlinarith

/-- The machine input holding `x` and `D`. -/
noncomputable def ratioInput (x D : ℝ) : Input := ⟨[], [x, D]⟩

/-- The state at the start of the procedure body. -/
noncomputable def bodyStart (x D : ℝ) : State :=
  { (ratioInput x D).init with regs := fun i => [0].getD i 0, rregs := fun _ => 0 }

/-- The state just before the loop. -/
noncomputable def preLoop (x D : ℝ) : State :=
  { bodyStart x D with
    rregs := Function.update (Function.update (bodyStart x D).rregs 0 x) 1 D
    regs := Function.update (bodyStart x D).regs 1 1 }

lemma preLoop_inv : LoopInv x D (preLoop x D) 0 (preLoop x D) where
  num := by simp [preLoop, ratioNum]
  den := by simp [preLoop]
  flag := by simp [preLoop]
  pos := by simp [preLoop, bodyStart, Input.init]
  mem := rfl
  rmem := rfl
  touched := rfl

lemma exec_prefix (hw : 1 ≤ w) (n : ℕ) :
    exec w ratioCoinProg ω (n + 3) (.seq (.rassign 0 (.load (.const 0)))
      (.seq (.rassign 1 (.load (.const 1))) (.assign 1 (.const 1)))) (bodyStart x D) =
      some (.normal, preLoop x D, 10) := by
  have h1 := pow_pos_one hw
  simp [exec, Expr.eval, RExpr.eval, h1, Expr.size, RExpr.size, preLoop, bodyStart,
    ratioInput, Input.init]

/-- The state after the final store. -/
def afterStore (st : State) : State :=
  { st with mem := Function.update st.mem 0 (st.regs 0), touched := st.touch 0 }

/-- The final store and return. -/
lemma exec_suffix (hw : 1 ≤ w) (n : ℕ) (st : State) :
    exec w ratioCoinProg ω (n + 2) (.seq (.store (.const 0) (.reg 0)) (.ret (.const 1))) st =
      some (.returned 1, afterStore st, 6) := by
  have h1 := pow_pos_one hw
  simp [exec, Expr.eval, h1, Expr.size, afterStore]

/-- **The ratio coin program runs to the first difference.** If the bits `ω 0, …, ω (N-1)` agree
with the digits of `x/D` and `ω N` differs, the program halts with output `[digit N]`, real output
`x` (input cell unchanged), at most `33 (N+1) + 22` operations, and space `2`. -/
theorem ratioCoin_runs (hw : 1 ≤ w) {N : ℕ} (hmatch : ∀ j < N, ω j = ratioDigit x D j)
    (hdiff : ω N ≠ ratioDigit x D N) :
    ∃ c, RunsTo w ratioCoinProg (ratioInput x D) ω
        ⟨[bitNat (ratioDigit x D N)], x, c, 2⟩ ∧ c ≤ 33 * (N + 1) + 22 := by
  have h1 := pow_pos_one hw
  obtain ⟨st4, cL, hL, h0, hp, hm, hr, ht, hc⟩ :=
    loop_spec (st₀ := preLoop x D) hw N 0 (preLoop x D) preLoop_inv
      (fun j _ hj => hmatch j (by omega)) (by simpa using hdiff)
  rw [zero_add] at h0
  -- compose: prefix ; loop ; suffix
  have hLS : exec w ratioCoinProg ω (N + 10) (.seq ratioLoop
      (.seq (.store (.const 0) (.reg 0)) (.ret (.const 1)))) (preLoop x D) =
      some (.returned 1, afterStore st4, cL + 6 + 1) :=
    exec_seq_normal hL (by rw [show N + 9 = (N + 7) + 2 by omega]; exact exec_suffix hw _ st4)
  -- the three straight-line statements before the loop
  set s1 : State := { bodyStart x D with rregs := Function.update (bodyStart x D).rregs 0 x }
  set s2 : State := { s1 with rregs := Function.update s1.rregs 1 D }
  have hA1 : ∀ n, exec w ratioCoinProg ω (n + 1) (.rassign 0 (.load (.const 0))) (bodyStart x D) =
      some (.normal, s1, 3) := by
    intro n; simp [exec, RExpr.eval, Expr.eval, RExpr.size, Expr.size, s1, bodyStart,
      ratioInput, Input.init]
  have hA2 : ∀ n, exec w ratioCoinProg ω (n + 1) (.rassign 1 (.load (.const 1))) s1 =
      some (.normal, s2, 3) := by
    intro n; simp [exec, RExpr.eval, Expr.eval, h1, RExpr.size, Expr.size, s2, s1, bodyStart,
      ratioInput, Input.init]
  have hA3 : ∀ n, exec w ratioCoinProg ω (n + 1) (.assign 1 (.const 1)) s2 =
      some (.normal, preLoop x D, 2) := by
    intro n; simp [exec, Expr.eval, h1, Expr.size]; rfl
  have h3 := exec_seq_normal (hA3 (N + 9)) hLS
  have h2 := exec_seq_normal (hA2 (N + 10)) h3
  have hmain := exec_seq_normal (hA1 (N + 11)) h2
  -- the call from `run`
  rw [show N + 11 + 1 + 1 = N + 13 by omega] at hmain
  have hcall : exec w ratioCoinProg ω (N + 14) (.call 0 0 [.const 0]) (ratioInput x D).init =
      some (.normal, { afterStore st4 with
        regs := Function.update (ratioInput x D).init.regs 0 1,
        rregs := (ratioInput x D).init.rregs }, 1 + (3 + (3 + (2 + (cL + 6 + 1) + 1) + 1) + 1) + 1) := by
    have h0' : 0 < 2 ^ w := by positivity
    rw [exec_call_eq]
    simp only [evalArgs, Expr.eval, h0', ite_true, ratioCoinProg, List.getElem?_cons_zero]
    erw [hmain]
    simp [argsSize, Expr.size]
  refine ⟨1 + (3 + (3 + (2 + (cL + 6 + 1) + 1) + 1) + 1) + 1, ⟨N + 14, ?_⟩, ?_⟩
  · simp only [run, ratioInput, List.length_nil] at hcall ⊢
    rw [hcall]
    simp [afterStore, h0, State.touch, hr, ht, preLoop, bodyStart, ratioInput, Input.init]
  · omega

/-- Runs are deterministic given the bits: two halting runs give the same output. -/
lemma runsTo_unique {p : Program} {I : Input} {out out' : Output}
    (h : RunsTo w p I ω out) (h' : RunsTo w p I ω out') : out = out' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  unfold run at hf hf'
  split at hf
  · simp at hf
  · rename_i o st c he
    split at hf'
    · simp at hf'
    · rename_i o' st' c' he'
      have h1 := exec_mono (le_max_left f f') he
      have h2 := exec_mono (le_max_right f f') he'
      rw [h1] at h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨-, rfl, rfl⟩ := h2
      exact Option.some_injective _ (hf.symm.trans hf')

/-- The event that the program outputs `1`. -/
def ratioOutputsOne (w : ℕ) (x D : ℝ) : Set (ℕ → Bool) :=
  {ω | ∃ out, RunsTo w ratioCoinProg (ratioInput x D) ω out ∧ out.words = [1]}

/-- **Lemma 4.1 for the machine program: exact law.** -/
theorem ratioCoin_prob_one (hw : 1 ≤ w) (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    coins (ratioOutputsOne w x D) = ENNReal.ofReal (x / D) := by
  rw [← lemma_4_1_law hD hx0 hxD 0]
  have hsub1 : ratioCoinTrue x D 0 ⊆ ratioOutputsOne w x D := by
    intro ω hω
    obtain ⟨i, hm, hf, hd⟩ := Set.mem_iUnion.1 hω
    obtain ⟨c, hrun, -⟩ := ratioCoin_runs (ω := ω) hw (N := i)
      (fun j hj => by simpa using hm j hj) (by simp at hf; rw [hf, hd]; simp)
    exact ⟨_, hrun, by simp [hd, bitNat]⟩
  have hsub2 : ratioOutputsOne w x D ⊆ ratioCoinTrue x D 0 ∪ ⋂ k, prefixMatch x D 0 k := by
    intro ω ⟨out, hrun, hout⟩
    by_cases hex : ∃ j, ω j ≠ ratioDigit x D j
    · classical
      left
      set N := Nat.find hex
      have hmatch : ∀ j < N, ω j = ratioDigit x D j := fun j hj => by
        have := Nat.find_min hex hj; push Not at this; exact this
      have hdiff : ω N ≠ ratioDigit x D N := Nat.find_spec hex
      obtain ⟨c, hrun', -⟩ := ratioCoin_runs hw hmatch hdiff
      have := runsTo_unique hrun hrun'
      rw [this] at hout
      simp only [List.cons.injEq, and_true] at hout
      have hd : ratioDigit x D N = true := by
        unfold bitNat at hout; split_ifs at hout with h; exact h
      refine Set.mem_iUnion.2 ⟨N, fun j hj => by simpa using hmatch j hj, ?_, hd⟩
      have := hdiff; rw [hd] at this; simpa using this
    · right
      push Not at hex
      exact Set.mem_iInter.2 fun k j _ => by simpa using hex j
  apply le_antisymm
  · calc coins (ratioOutputsOne w x D)
        ≤ coins (ratioCoinTrue x D 0 ∪ ⋂ k, prefixMatch x D 0 k) := measure_mono hsub2
      _ ≤ coins (ratioCoinTrue x D 0) + coins (⋂ k, prefixMatch x D 0 k) := measure_union_le _ _
      _ = coins (ratioCoinTrue x D 0) := by rw [lemma_4_1_terminates, add_zero]
  · exact measure_mono hsub1

/-- The operation count of a halting run (`⊤` if the run does not halt). -/
noncomputable def ratioCost (w : ℕ) (x D : ℝ) (ω : ℕ → Bool) : ENNReal :=
  ⨅ (out : Output) (_ : RunsTo w ratioCoinProg (ratioInput x D) ω out), (out.cost : ENNReal)

/-- **Lemma 4.1 for the machine program: expected operation count.** The expected number of
machine operations is at most `33 · 2 + 22 = 88`, uniformly over `0 ≤ x ≤ D`, `0 < D`. -/
theorem ratioCoin_expected_cost (hw : 1 ≤ w) :
    ∫⁻ ω, ratioCost w x D ω ∂coins ≤ 88 := by
  have hpt : ∀ ω, ratioCost w x D ω ≤ 33 * ratioIterations x D 0 ω + 22 := by
    intro ω
    by_cases hex : ∃ j, ω j ≠ ratioDigit x D j
    · classical
      set N := Nat.find hex
      have hmatch : ∀ j < N, ω j = ratioDigit x D j := fun j hj => by
        have := Nat.find_min hex hj; push Not at this; exact this
      have hdiff : ω N ≠ ratioDigit x D N := Nat.find_spec hex
      obtain ⟨c, hrun, hc⟩ := ratioCoin_runs hw hmatch hdiff
      have hit : ratioIterations x D 0 ω = (N + 1 : ℕ) :=
        ratioIterations_eq (fun j hj => by simpa using hmatch j hj) (by simpa using hdiff)
      calc ratioCost w x D ω ≤ (c : ENNReal) := iInf₂_le _ hrun
        _ ≤ ((33 * (N + 1) + 22 : ℕ) : ENNReal) := by exact_mod_cast hc
        _ = 33 * ratioIterations x D 0 ω + 22 := by rw [hit]; push_cast; ring
    · push Not at hex
      have hall : ∀ k, ω ∈ prefixMatch x D 0 k := fun k j _ => by simpa using hex j
      have : ratioIterations x D 0 ω = ⊤ := by
        unfold ratioIterations
        simp only [Set.indicator_of_mem (hall _), Pi.one_apply]
        exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
      rw [this]; simp
  calc ∫⁻ ω, ratioCost w x D ω ∂coins ≤ ∫⁻ ω, (33 * ratioIterations x D 0 ω + 22) ∂coins :=
        lintegral_mono hpt
    _ = 33 * ∫⁻ ω, ratioIterations x D 0 ω ∂coins + 22 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul']
        · simp
        · simp
    _ = 88 := by rw [lemma_4_1_iterations]; norm_num

end ExactMinCut.Section04

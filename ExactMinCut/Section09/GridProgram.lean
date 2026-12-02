import Mathlib
import ExactMinCut.Section06.ForestProgram
import ExactMinCut.Section09.Lemma_9_1

/-!
# Which schedule inputs the machine can compute

Paper reference: §8.2: "Set `L = 1024K`, `D = 1024K` … For each occurrence, independently choose
a nonnegative integer `r` and an integer `k` … Assign the occurrence physical time
`t = L k/(2D 2^r κ_f)`. … the quotient is analytical and is not evaluated." Lemma 8.3: the cells of
an original edge end at `L k/(τ_e 2D 2^r)`, `D < k ≤ 2D`, and each cell mean is its length times the
capacity.

`Section09/ScheduleProgram.lean` writes the slot means and the tree tables of the truncated grid
schedule, but takes as inputs (i) the cell left ends `lp` as reals, (ii) the reciprocal capacities
`1/c_a`, and (iii) the batch index of every tree edge. This file analyses which of these the
machine (reals: `0`, copy, `+`, `−`, comparisons; words: full arithmetic) can compute, and verifies
the computable core.

## Analysis

**The grid used by the formalization.** The faithful tower (`Section10/AlgStepFinal.lean`,
`Section10/Theorem_10_1_Final.lean`) instantiates every edge's grid as `gridSet 1 D` with
`D = 1024K`: the points `gridPt 1 D r k = k/(2^r · 2D)`, `r ∈ ℤ`, `D < k ≤ 2D`. (The paper's grid of
Lemma 8.3 is the scaled set `A·gridSet` with `A = L/τ_e` per edge; the formal analysis only uses the
mesh and envelope properties, which both satisfy. The machine-faithfulness results compare the
machine with the formal process on `gridSet 1 D`.)

* **Grid points are word data.** Every grid point is a dyadic rational. Fix an exponent bound
  `E0` with `r ≤ E0` for every level used up to the horizon; then
  `gridPt 1 D r k = (k · 2^{E0 − r}) / (2^{E0} · 2D)` (`gridPt_shift`). So a grid point is the word
  `N = k · 2^{E0−r}` over the common denominator `2^{E0}·2D`, and **grid points compare as words**
  (`gridPt_le_iff`). Sorting/merging the grid up to the horizon is a word computation.
* **Cell lengths and means are word ratios of capacities.** Consecutive grid points differ by exactly
  `1/(2^r · 2D)` (`gridPt_succ_sub`, and across a dyadic boundary `gridPt_boundary_sub`). Hence a cell
  mean `c_a · (cell length)` is the ratio `y/d` with `y = c_a · 2^{E0−r}` and `d = 2^{E0} · 2D · 1`
  (`cell_mean_ratio`); both are word multiples of reals already in memory (`c_a` and the real `1`),
  computable by repeated addition (`ForestProgram.mul_loop`) and doubling (`dbl_loop` below).
  **No reciprocal capacity is needed:** the Poisson sampler of `CountSamplerProgram` takes the mean
  as a ratio `y/d`, so input (ii) of `ScheduleProgram` is avoidable. (`ScheduleProgram` writes the
  different but equal ratio `(lp_b − lp_{b−1})/(1/c_a)`; switching its mean writer to this form is
  not done here.)
* **Cell left ends `lp` as reals are not needed and not computable in general.** `lp` is a real
  `k/(2^r 2D)`; the model has no real constants besides `0` and no real division, so it can only be
  produced as a word multiple of a real unit present in memory. The machine never needs it: means
  are ratios as above, and comparisons are done on the word numerators.
* **Tree batch indices are computable.** An initial-tree edge's time is `1024K/(2^R c_f)` (`timesU`).
  It compares with a grid point `N/(2^{E0}·2D)` by cross-multiplication:
  `1024K/(2^R c) ≤ N/(2^{E0}·2D) ↔ (1024K·2D)·2^{E0} ≤ N·2^R·c` (`treeTime_le_iff`) — both sides are
  word multiples of the reals `1` and `c`, so the test is **one real comparison after repeated
  additions and doublings** (`treeCmp_run` below verifies exactly this test on the machine). A tree
  edge's batch is the first batch time at or after its time; with the grid points sorted as words
  this is a scan of such tests.
* **What is not computable as stated:** `batchT` is defined in `SlotCoupling` by `Classical.choose`
  over an infinite set; the machine works with the explicit word representation instead. The
  horizon `x = 2.004K/λ` and `t₀` of the analysis involve `λ`, which the algorithm does not know; the
  algorithm itself (§8.2) processes the finitely many sampled occurrences, so no horizon is needed
  at run time (only the analysis truncates).

## Verified here
* `gridPt_shift`, `gridPt_le_iff`, `gridPt_succ_sub`, `gridPt_boundary_sub`, `cell_mean_ratio`,
  `treeTime_le_iff`: the arithmetic above.
* `dbl_loop`: the doubling loop `y := y + y` (`s` times) computes `2^s · x` with real additions
  only, cost `≤ 13 s + 4`, full register/memory frame.
* `treeCmp_run`: the program `treeCmp` (repeated addition, doubling, one `rle`) halts with the word
  `[2^{E0}·B ≤ 2^R·(N·c)]` in register `42` for every bit stream, leaving the stream position and
  both memories unchanged, at cost `≤ 13(N + B + R + E0) + 80`; `treeCmp_correct` turns this into
  `[1024K/(2^R c) ≤ N/(2^{E0}·2D)]` (the tree time is at most the grid point).

## Not done
The sorted merge of grid points and tree times up to a horizon, the batch-index scan for all tree
edges, and a mean writer in the ratio form `c_a 2^{E0−r} / (2^{E0} 2D)` replacing
`ScheduleProgram.meanProg`, are not written as machine programs here.
-/

namespace ExactMinCut.Section09.GridProgram

open ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram
open ExactMinCut.Section06.ForestProgram

/-! ### Arithmetic of the uniform dyadic grid -/

lemma two_zpow_mul (r : ℤ) (s E0 : ℕ) (h : r + s = E0) :
    (2 : ℝ) ^ r * 2 ^ s = 2 ^ E0 := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, h]

/-- A grid point as a word over the common denominator `2^{E0}·2D`. -/
theorem gridPt_shift {D : ℕ} (hD : 0 < D) (r : ℤ) (k s E0 : ℕ) (h : r + s = E0) :
    gridPt 1 D r k = ((k * 2 ^ s : ℕ) : ℝ) / (2 ^ E0 * (2 * D)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have e := two_zpow_mul r s E0 h
  unfold gridPt
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [← e]; ring

/-- **Grid points compare as words.** -/
theorem gridPt_le_iff {D E0 : ℕ} (hD : 0 < D) (N₁ N₂ : ℕ) :
    ((N₁ : ℕ) : ℝ) / (2 ^ E0 * (2 * D)) ≤ ((N₂ : ℕ) : ℝ) / (2 ^ E0 * (2 * D)) ↔ N₁ ≤ N₂ := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le

/-- Consecutive grid points inside a dyadic interval differ by `1/(2^r · 2D)`. -/
theorem gridPt_succ_sub {D : ℕ} (hD : 0 < D) (r : ℤ) (k : ℕ) :
    gridPt 1 D r (k + 1) - gridPt 1 D r k = 1 / (2 ^ r * (2 * D)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold gridPt; push_cast
  field_simp
  ring

/-- Across a dyadic boundary: the point after `2D/(2^{r+1}·2D)` is `(D+1)/(2^r·2D)`, again at
distance `1/(2^r · 2D)`. -/
theorem gridPt_boundary_sub {D : ℕ} (hD : 0 < D) (r : ℤ) :
    gridPt 1 D r (D + 1) - gridPt 1 D (r + 1) (2 * D) = 1 / (2 ^ r * (2 * D)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold gridPt; push_cast
  rw [zpow_add₀ two_ne_zero, zpow_one]
  field_simp
  ring

/-- **Cell means as word ratios.** A cell of length `1/(2^r·2D)` with capacity `c` has mean
`(c · 2^s) / (2^{E0} · 2D · 1)` when `r + s = E0`. -/
theorem cell_mean_ratio {D : ℕ} (hD : 0 < D) (c : ℝ) (r : ℤ) (s E0 : ℕ) (h : r + s = E0) :
    c * (1 / (2 ^ r * (2 * D))) = (c * 2 ^ s) / (((2 ^ E0 * (2 * D) : ℕ) : ℝ) * 1) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have e := two_zpow_mul r s E0 h
  push_cast
  rw [← e]
  field_simp

/-- **Tree time versus grid point, by cross-multiplication.** -/
theorem treeTime_le_iff {D K E0 R N : ℕ} (hD : 0 < D) {c : ℝ} (hc : 0 < c) :
    1024 * (K : ℝ) / (2 ^ R * c) ≤ (N : ℝ) / (2 ^ E0 * (2 * D)) ↔
      (((1024 * K * (2 * D) : ℕ) : ℝ) * 1) * 2 ^ E0 ≤ ((N : ℝ) * c) * 2 ^ R := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  constructor <;> intro h <;> nlinarith [h]

/-! ### The doubling loop -/

section Machine

variable {w : ℕ} {p : Program}

/-- `y := y + y` (real register `ra`), counter `rc := rc + 1`. -/
def dblBody (ra rc : ℕ) : Stmt :=
  .seq (.rassign ra (.add (.reg ra) (.reg ra))) (.assign rc (.bin .add (.reg rc) (.const 1)))

/-- Repeat while `rc < rt`. -/
def dblLoop (ra rc rt : ℕ) : Stmt := .loop (.bin .lt (.reg rc) (.reg rt)) (dblBody ra rc)

/-- **Doubling loop.** From counter `j` with `y = 2^j x`, it ends with `y = 2^S x`. -/
theorem dbl_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {ra rc rt S : ℕ} {x : ℝ} (hrt : rc ≠ rt)
    (hS : S < 2 ^ w) :
    ∀ (r : ℕ) (st : State), st.regs rt = S → st.regs rc + r = S →
      st.rregs ra = 2 ^ (st.regs rc) * x →
      ∃ st' c, Run w p (dblLoop ra rc rt) st ω st' c ∧ st'.rregs ra = 2 ^ S * x ∧
        st'.pos = st.pos ∧ st'.mem = st.mem ∧ st'.rmem = st.rmem ∧
        (∀ r', r' ≠ rc → st'.regs r' = st.regs r') ∧
        (∀ r', r' ≠ ra → st'.rregs r' = st.rregs r') ∧ c ≤ 13 * r + 4
  | 0, st, hrt', hr, hy => by
    have h1 := pow_pos_one hw
    have hc : st.regs rc = S := by omega
    have hg : (Expr.bin .lt (.reg rc) (.reg rt)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, hrt', hc]
    refine ⟨st, _, Run.loop_exit hg, by rw [hy, hc], rfl, rfl, rfl, fun _ _ => rfl,
      fun _ _ => rfl, by simp [Expr.size]⟩
  | r + 1, st, hrt', hr, hy => by
    have h1 := pow_pos_one hw
    set j := st.regs rc with hj
    have hjS : j < S := by omega
    have hj1 : j + 1 < 2 ^ w := by omega
    have hg : (Expr.bin .lt (.reg rc) (.reg rt)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, hrt', ← hj, hjS, h1]
    set u1 : State := { st with rregs := Function.update st.rregs ra (2 ^ j * x + 2 ^ j * x) }
      with hu1
    set u2 : State := { u1 with regs := Function.update u1.regs rc (j + 1) } with hu2
    have q1 : Run w p (.rassign ra (.add (.reg ra) (.reg ra))) st ω u1 4 := by
      simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := ra) (ω := ω) (st := st)
        (e := .add (.reg ra) (.reg ra)) (v := 2 ^ j * x + 2 ^ j * x)
        (by simp [RExpr.eval, hy])
    have q2 : Run w p (.assign rc (.bin .add (.reg rc) (.const 1))) u1 ω u2 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := rc) (ω := ω) (st := u1)
        (e := .bin .add (.reg rc) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, u1, ← hj, h1, hj1])
    obtain ⟨st', c', hr', hy', hpos', hmem', hrmem', hregs', hrregs', hc'⟩ :=
      dbl_loop (ra := ra) (rc := rc) (rt := rt) (S := S) (x := x) hw hrt hS r u2
        (by simp [u2, u1, Function.update_of_ne (Ne.symm hrt), hrt'])
        (by simp [u2]; omega) (by simp [u2, u1]; ring)
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', hy', by rw [hpos'],
      by rw [hmem'], by rw [hrmem'], fun r' h => ?_, fun r' h => ?_, ?_⟩
    · rw [hregs' r' h]; simp [u2, u1, Function.update_of_ne h]
    · rw [hrregs' r' h]; simp [u2, u1, Function.update_of_ne h]
    · simp only [Expr.size] at hc' ⊢
      omega

/-! ### The tree-time test -/

/-- `rreg 15 := reg 36 · rreg 10` by repeated addition (counter `35`). -/
def mulP : Stmt := .seq (.rassign 15 .zero) (.seq (.assign 35 (.const 0)) mulLoop)

theorem mulP_run (hw : 1 ≤ w) {ω : ℕ → Bool} {K : ℕ} {U : ℝ} (hK : K < 2 ^ w) (st : State)
    (h36 : st.regs 36 = K) (h10 : st.rregs 10 = U) :
    ∃ st' c, Run w p mulP st ω st' c ∧ st'.rregs 15 = K * U ∧ st'.pos = st.pos ∧
      st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ (∀ r', r' ≠ 35 → st'.regs r' = st.regs r') ∧
      (∀ r', r' ≠ 15 → st'.rregs r' = st.rregs r') ∧ c ≤ 13 * K + 10 := by
  have h1 := pow_pos_one hw
  set a1 : State := { st with rregs := Function.update st.rregs 15 0 } with ha1
  set a2 : State := { a1 with regs := Function.update a1.regs 35 0 } with ha2
  have q1 : Run w p (.rassign 15 .zero) st ω a1 2 := by
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 15) (ω := ω) (st := st)
      (e := .zero) (v := 0) (by simp [RExpr.eval])
  have q2 : Run w p (.assign 35 (.const 0)) a1 ω a2 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 35) (ω := ω) (st := a1)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  obtain ⟨st', c, hr, h15, hpos, hmem, hrmem, hregs, hrregs, hc⟩ :=
    mul_loop (p := p) (ω := ω) (K := K) (U := U) hw hK K a2 (by simp [a2, a1, h36])
      (by simp [a2, a1, h10]) (by simp [a2]) (by simp [a2, a1])
  refine ⟨st', _, q1.seq (q2.seq hr), h15, by rw [hpos], by rw [hmem], by rw [hrmem],
    fun r' h => ?_, fun r' h => ?_, by omega⟩
  · rw [hregs r' h]; simp [a2, a1, Function.update_of_ne h]
  · rw [hrregs r' h]; simp [a2, a1, Function.update_of_ne h]

/-- `rreg ra := 2^{reg rt} · rreg ra` (counter `rc`). -/
def dblP (ra rc rt : ℕ) : Stmt := .seq (.assign rc (.const 0)) (dblLoop ra rc rt)

theorem dblP_run (hw : 1 ≤ w) {ω : ℕ → Bool} {ra rc rt S : ℕ} {x : ℝ} (hrt : rc ≠ rt)
    (hS : S < 2 ^ w) (st : State) (h1 : st.regs rt = S) (hx : st.rregs ra = x) :
    ∃ st' c, Run w p (dblP ra rc rt) st ω st' c ∧ st'.rregs ra = 2 ^ S * x ∧
      st'.pos = st.pos ∧ st'.mem = st.mem ∧ st'.rmem = st.rmem ∧
      (∀ r', r' ≠ rc → st'.regs r' = st.regs r') ∧
      (∀ r', r' ≠ ra → st'.rregs r' = st.rregs r') ∧ c ≤ 13 * S + 8 := by
  have hp := pow_pos_one hw
  set a1 : State := { st with regs := Function.update st.regs rc 0 } with ha1
  have q1 : Run w p (.assign rc (.const 0)) st ω a1 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := rc) (ω := ω) (st := st)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  obtain ⟨st', c, hr, hy, hpos, hmem, hrmem, hregs, hrregs, hc⟩ :=
    dbl_loop (p := p) (ω := ω) (ra := ra) (rc := rc) (rt := rt) (S := S) (x := x) hw hrt hS S a1
      (by simp [a1, Function.update_of_ne (Ne.symm hrt), h1]) (by simp [a1])
      (by simp [a1, hx])
  refine ⟨st', _, q1.seq hr, hy, by rw [hpos], by rw [hmem], by rw [hrmem],
    fun r' h => ?_, fun r' h => ?_, by omega⟩
  · rw [hregs r' h]; simp [a1, Function.update_of_ne h]
  · rw [hrregs r' h]

/-- **The tree-time test.** With `N` (grid numerator) in register `36`, the capacity `c` in real
register `10`, `R` in `38`, the real `1` in real register `11`, `B = 1024K·2D` in `39` and `E0` in
`41`, it leaves `[2^{E0}·(B·1) ≤ 2^R·(N·c)]` in register `42`. -/
def treeCmp : Stmt :=
  .seq mulP <| .seq (.rassign 16 (.reg 15)) <| .seq (dblP 16 37 38) <|
  .seq (.rassign 10 (.reg 11)) <| .seq (.assign 36 (.reg 39)) <| .seq mulP <|
  .seq (.rassign 17 (.reg 15)) <| .seq (dblP 17 40 41) <|
  .assign 42 (.rle (.reg 17) (.reg 16))

theorem treeCmp_run (hw : 1 ≤ w) {ω : ℕ → Bool} {N B R E0 : ℕ} {c : ℝ}
    (hN : N < 2 ^ w) (hB : B < 2 ^ w) (hR : R < 2 ^ w) (hE : E0 < 2 ^ w) (st : State)
    (h36 : st.regs 36 = N) (h10 : st.rregs 10 = c) (h38 : st.regs 38 = R)
    (h11 : st.rregs 11 = 1) (h39 : st.regs 39 = B) (h41 : st.regs 41 = E0) :
    ∃ st' cost, Run w p treeCmp st ω st' cost ∧
      st'.regs 42 = (if 2 ^ E0 * (B : ℝ) ≤ 2 ^ R * ((N : ℝ) * c) then 1 else 0) ∧
      st'.pos = st.pos ∧ st'.mem = st.mem ∧ st'.rmem = st.rmem ∧
      cost ≤ 13 * N + 13 * B + 13 * R + 13 * E0 + 80 := by
  have hp := pow_pos_one hw
  -- stage 1: N·c
  obtain ⟨b1, c1, r1, e15, p1, m1, rm1, g1, rg1, k1⟩ := mulP_run (p := p) (ω := ω) hw hN st h36 h10
  -- stage 2: copy to 16
  set b2 : State := { b1 with rregs := Function.update b1.rregs 16 (N * c) } with hb2
  have r2 : Run w p (.rassign 16 (.reg 15)) b1 ω b2 2 := by
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 16) (ω := ω) (st := b1)
      (e := .reg 15) (v := N * c) (by simp [RExpr.eval, e15])
  -- stage 3: double R times
  obtain ⟨b3, c3, r3, e16, p3, m3, rm3, g3, rg3, k3⟩ :=
    dblP_run (p := p) (ω := ω) (ra := 16) (rc := 37) (rt := 38) (S := R) (x := N * c) hw
      (by norm_num) hR b2 (by simp [b2, g1 38 (by norm_num), h38]) (by simp [b2])
  -- stage 4: rreg 10 := 1
  set b4 : State := { b3 with rregs := Function.update b3.rregs 10 1 } with hb4
  have r4 : Run w p (.rassign 10 (.reg 11)) b3 ω b4 2 := by
    have : b3.rregs 11 = 1 := by
      rw [rg3 11 (by norm_num)]; simp [b2, rg1 11 (by norm_num), h11]
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 10) (ω := ω) (st := b3)
      (e := .reg 11) (v := 1) (by simp [RExpr.eval, this])
  -- stage 5: reg 36 := B
  set b5 : State := { b4 with regs := Function.update b4.regs 36 B } with hb5
  have r5 : Run w p (.assign 36 (.reg 39)) b4 ω b5 2 := by
    have : b4.regs 39 = B := by
      simp only [b4]; rw [g3 39 (by norm_num)]; simp [b2, g1 39 (by norm_num), h39]
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 36) (ω := ω) (st := b4)
      (e := .reg 39) (v := B) (by simp [Expr.eval, this])
  -- stage 6: B·1
  obtain ⟨b6, c6, r6, f15, p6, m6, rm6, g6, rg6, k6⟩ :=
    mulP_run (p := p) (ω := ω) (K := B) (U := 1) hw hB b5 (by simp [b5])
      (by simp [b5, b4])
  -- stage 7: copy to 17
  set b7 : State := { b6 with rregs := Function.update b6.rregs 17 (B : ℝ) } with hb7
  have r7 : Run w p (.rassign 17 (.reg 15)) b6 ω b7 2 := by
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 17) (ω := ω) (st := b6)
      (e := .reg 15) (v := (B : ℝ)) (by simp [RExpr.eval, f15])
  -- stage 8: double E0 times
  have h41' : b7.regs 41 = E0 := by
    simp only [b7]; rw [g6 41 (by norm_num)]
    simp only [b5, b4]; rw [Function.update_of_ne (by norm_num), g3 41 (by norm_num)]
    simp [b2, g1 41 (by norm_num), h41]
  obtain ⟨b8, c8, r8, e17, p8, m8, rm8, g8, rg8, k8⟩ :=
    dblP_run (p := p) (ω := ω) (ra := 17) (rc := 40) (rt := 41) (S := E0) (x := (B : ℝ)) hw
      (by norm_num) hE b7 h41' (by simp [b7])
  -- the value in 16 survives
  have v16 : b8.rregs 16 = 2 ^ R * (N * c) := by
    rw [rg8 16 (by norm_num)]; simp only [b7]
    rw [Function.update_of_ne (by norm_num), rg6 16 (by norm_num)]
    simp [b5, b4, e16]
  -- stage 9: compare
  set v9 : ℕ := if 2 ^ E0 * (B : ℝ) ≤ 2 ^ R * ((N : ℝ) * c) then 1 else 0 with hv9
  set b9 : State := { b8 with regs := Function.update b8.regs 42 v9 } with hb9
  have r9 : Run w p (.assign 42 (.rle (.reg 17) (.reg 16))) b8 ω b9 4 := by
    simpa [Expr.size, RExpr.size] using Run.assign (w := w) (p := p) (r := 42) (ω := ω) (st := b8)
      (e := .rle (.reg 17) (.reg 16))
      (v := v9)
      (by simp [Expr.eval, RExpr.eval, e17, v16, v9]; omega)
  refine ⟨b9, _, r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq r9))))))),
    by simp [b9], ?_, ?_, ?_, by omega⟩
  · simp only [b9]; rw [p8]; simp only [b7]; rw [p6]; simp only [b5, b4]; rw [p3]
    simp only [b2]; rw [p1]
  · simp only [b9]; rw [m8]; simp only [b7]; rw [m6]; simp only [b5, b4]; rw [m3]
    simp only [b2]; rw [m1]
  · simp only [b9]; rw [rm8]; simp only [b7]; rw [rm6]; simp only [b5, b4]; rw [rm3]
    simp only [b2]; rw [rm1]

/-- **Tree batch test on the machine.** With `B = 1024K·2D` and the grid point `N/(2^{E0}·2D)`,
`treeCmp` outputs `1` exactly when the tree time `1024K/(2^R c)` is at most the grid point. -/
theorem treeCmp_correct (hw : 1 ≤ w) {ω : ℕ → Bool} {D K N R E0 : ℕ} {c : ℝ} (hD : 0 < D)
    (hc : 0 < c) (hN : N < 2 ^ w) (hB : 1024 * K * (2 * D) < 2 ^ w) (hR : R < 2 ^ w)
    (hE : E0 < 2 ^ w) (st : State)
    (h36 : st.regs 36 = N) (h10 : st.rregs 10 = c) (h38 : st.regs 38 = R)
    (h11 : st.rregs 11 = 1) (h39 : st.regs 39 = 1024 * K * (2 * D)) (h41 : st.regs 41 = E0) :
    ∃ st' cost, Run w p treeCmp st ω st' cost ∧
      (st'.regs 42 = 1 ↔ 1024 * (K : ℝ) / (2 ^ R * c) ≤ (N : ℝ) / (2 ^ E0 * (2 * D))) ∧
      st'.pos = st.pos ∧ st'.mem = st.mem ∧ st'.rmem = st.rmem := by
  obtain ⟨st', cost, hr, h42, hpos, hmem, hrmem, -⟩ :=
    treeCmp_run (p := p) (ω := ω) hw hN hB hR hE st h36 h10 h38 h11 h39 h41
  refine ⟨st', cost, hr, ?_, hpos, hmem, hrmem⟩
  rw [h42, treeTime_le_iff hD hc]
  constructor
  · intro h; by_contra hn; rw [ite_eq_right_iff.mpr (fun h' => absurd (by push_cast at h' ⊢; nlinarith) hn)] at h; exact absurd h (by norm_num)
  · intro h; rw [ite_eq_left_iff.mpr (fun h' => absurd (by push_cast at h ⊢; nlinarith) h')]

end Machine

end ExactMinCut.Section09.GridProgram

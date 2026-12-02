import Mathlib
import ExactMinCut.Section06.ScaleProgram
import ExactMinCut.Model.Programs.KKTVerify

/-!
# Scale selection (§6.2) on the machine: all tests, the binary search, and inequality (4)

Paper reference: §6.2, scale selection: "Construct consecutive dyadic thresholds beginning at `w`
… For each threshold `k`, sample the certificate graph … run Matula's approximation; the test is
true iff the approximation is below `L_s/2` … binary-search between an observed false lower
endpoint and a true upper endpoint … Let `U` be the final upper threshold. Adjacency gives
`λ < U < 32λ` (4)."

`Section06/ScaleProgram.lean` verifies **one** scale test on the machine (`test_run`). This file
chains the `T + 1` tests, runs the binary search over their bits and computes `U = 2^{b+1} w`, all
on the machine, and proves inequality (4) for the machine's output.

**Frames of `matulaFull`** (it states none). Two new syntactic frames:
* `NoFlip` / `pos_frame`: a statement without `flip` (and calls) leaves the stream position
  unchanged;
* `RSafe` / `rbelow_frame`: if every real-store address is checked to fit a word (or is a register
  of `Rs`, kept below `2^w` by `Below Rs`), no real-memory cell at an address `≥ 2^w` changes.
`matulaFull_frames`: `matulaFull` satisfies `Below (9, 45)`, `RSafe (9, 45)` and `NoFlip`
(checked by `simp`/`norm_num`). Running `matulaFull` at a smaller word size `w₀` (its triple
holds for any word size) and widening (`exec_widen`), `below_frame` / `rbelow_frame` show that
**word and real memory at addresses `≥ 2^{w₀}` survive Matula**; the data that must survive all
tests (a master copy of `G`'s pair ends, the `lo`/`hi` values, the real constant `1`, the test
bits) is placed there.

**One test with frames** (`testP_run`). `testP = sampProg; setM; zr; matulaFull; cmpS` is the test
program of `ScaleProgram` with `zr` (zero registers `9`, `45`, the address registers of
`matulaFull`) inserted before Matula, so that its run at word size `w₀` is defined. For every
bit stream on which the test reader stops with draws `s` after `n` bits, it halts with
`BitOK` (the bit is `[a < h]` for some `a` within Matula's guarantee on `testGraph G s`), position
`pos + n`, registers `≥ 64`, real registers `≥ 12`, and word/real memory `≥ 2^{w₀}` unchanged.

**The chain** (`chProg`). `i := 0`; while `i ≤ T`: reload the sampler's parameter registers
(`setC`), copy the master pair ends into the sampler's working area (`cpS`, `cp_run`), set the
threshold and denominator from real registers `21, 22`, run `testP`, store its bit at `TB + i`,
double real registers `21, 22` (`k_{i+1} = 2 k_i`, `D_{i+1} = 2 D_i`), `i := i + 1`. Then the
binary search (`bsP`, `bs_loop`: exactly `bsearch` of the stored bits) and the doubling
`U := 2^{b+1} w` (`dblP`, `dbl_loop`).
* `chain_run`: for every bit stream on which the reader of all tests (`allTestsR`) stops with
  `s` after `n` bits, `chProg` halts after reading exactly those bits, every stored bit is
  `BitOK` for its test graph, and real register `24` holds `2^{bsearch t 0 T + 1} w` for the
  machine's bits `t`.
* **`chain_law` (inequality (4) on the machine)**: the machine halts with `U` outside `(λ, 32λ)`
  with probability at most `∑_{i ≤ T} testBound i`. The machine's bits are sandwiched between the
  tests of the two extreme approximations `λ(H)` and `3λ(H)` (`err_transfer`), each of which has
  the law `testPMF` through `hasLaw_allTestsR`; `testErr_le` bounds each test's error.

**Inputs assumed in memory.** The `lo`/`hi` values (computed by `MAOrder.maProg_correct`, not
chained here), the master copy of `G`'s pair ends, the real constant `1`, `L_s/2`, `w` and the
first denominator `w M / L_s` in real registers. Cost is not bounded here (each test is
polynomial by `test_run`'s bound).
-/

namespace ExactMinCut.Section06.ScaleChain

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section06
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Probability ExactMinCut.Section06.ScaleProg
open ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section04 ExactMinCut.Section05
open scoped ENNReal

noncomputable section

/-! ### Two syntactic frames -/

/-- Every real-store address is `SafeA Rs` (checked to fit a word, or a register of `Rs`), and
there are no calls. -/
def RSafe (Rs : ℕ → Prop) : Stmt → Prop
  | .rstore a _ => SafeA Rs a
  | .seq s t => RSafe Rs s ∧ RSafe Rs t
  | .cond _ s t => RSafe Rs s ∧ RSafe Rs t
  | .loop _ b => RSafe Rs b
  | .call _ _ _ => False
  | _ => True

/-- No random bit is read (no `flip`, no call). -/
def NoFlip : Stmt → Prop
  | .flip _ => False
  | .seq s t => NoFlip s ∧ NoFlip t
  | .cond _ s t => NoFlip s ∧ NoFlip t
  | .loop _ b => NoFlip b
  | .call _ _ _ => False
  | _ => True

section Frames

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Position frame.** A statement without `flip` leaves the stream position unchanged. -/
theorem pos_frame : ∀ (N : ℕ) (s : Stmt) (st : State) (o : ExactMinCut.Model.Outcome) (st' : State) (c : ℕ),
    exec w p ω N s st = some (o, st', c) → NoFlip s → st'.pos = st.pos := by
  intro N
  induction N with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ N ih =>
    intro s st o st' c h hs
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | assign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | rassign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | flip r => exact absurd hs (by simp [NoFlip])
    | seq s t =>
      obtain ⟨hs1, hs2⟩ := hs
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hs1
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          rw [ih t st1 _ _ _ h2 hs2, ih s st _ _ _ h1 hs1]
    | cond e s t =>
      obtain ⟨hs1, hs2⟩ := hs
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
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hs2
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hs1
    | loop e b =>
      have hsb : NoFlip b := hs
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
            exact ih b st _ _ _ h1 hsb
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              rw [ih (.loop e b) st1 _ _ _ h2 hs, ih b st _ _ _ h1 hsb]
    | call r f args => exact absurd hs (by simp [NoFlip])
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl

/-- **Real-memory frame above `2^w`.** If every real-store address is `SafeA Rs` and the
registers of `Rs` stay below `2^w` (`Below Rs`), no real-memory cell at an address `≥ 2^w`
changes. -/
theorem rbelow_frame (Rs : ℕ → Prop) : ∀ (N : ℕ) (s : Stmt) (st : State) (o : ExactMinCut.Model.Outcome)
    (st' : State) (c : ℕ), exec w p ω N s st = some (o, st', c) → Below Rs s → RSafe Rs s →
    (∀ r, Rs r → st.regs r < 2 ^ w) → ∀ x, 2 ^ w ≤ x → st'.rmem x = st.rmem x := by
  intro N
  induction N with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ N ih =>
    intro s st o st' c h hs hr hR
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; exact fun _ _ => rfl
    | assign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact fun _ _ => rfl
    | rassign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact fun _ _ => rfl
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact fun _ _ => rfl
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · rename_i x v ha hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        have hx := safeA_lt (w := w) hr hR ha
        intro y hy
        have : y ≠ x := by omega
        simp [Function.update_of_ne this]
      · simp at h
    | flip r =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact fun _ _ => rfl
      · simp at h
    | seq s t =>
      obtain ⟨hs1, hs2⟩ := hs
      obtain ⟨hr1, hr2⟩ := hr
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hs1 hr1 hR
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          have hR1 := (below_frame Rs N s st _ _ _ h1 hs1 hR).1
          intro x hx
          rw [ih t st1 _ _ _ h2 hs2 hr2 hR1 x hx, ih s st _ _ _ h1 hs1 hr1 hR x hx]
    | cond e s t =>
      obtain ⟨hs1, hs2⟩ := hs
      obtain ⟨hr1, hr2⟩ := hr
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
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hs2 hr2 hR
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hs1 hr1 hR
    | loop e b =>
      have hsb : Below Rs b := hs
      have hrb : RSafe Rs b := hr
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; exact fun _ _ => rfl
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ h1 hsb hrb hR
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              have hR1 := (below_frame Rs N b st _ _ _ h1 hsb hR).1
              intro x hx
              rw [ih (.loop e b) st1 _ _ _ h2 hs hr hR1 x hx, ih b st _ _ _ h1 hsb hrb hR x hx]
    | call r f args => exact absurd hr (by simp [RSafe])
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact fun _ _ => rfl

end Frames

open ExactMinCut.Model.Programs ExactMinCut.Model.Programs.MatulaFull
  ExactMinCut.Model.Programs.MatulaStep in
/-- **The frames of `matulaFull`:** its word-store addresses are checked or registers `9, 45`
(which it keeps below `2^w`), so are its real-store addresses, and it reads no random bit. -/
lemma matulaFull_frames :
    Below (fun r => r = 9 ∨ r = 45) MatulaFull.matulaFull ∧
      RSafe (fun r => r = 9 ∨ r = 45) MatulaFull.matulaFull ∧ NoFlip MatulaFull.matulaFull := by
  simp only [MatulaFull.matulaFull, finalS, bodyF, postS, updR, zeroRes, setupM, aggProg,
    aggSetup, p0, p0Body, p1, p1Body, p1Edge, ExactMinCut.Model.Programs.MatulaFull.keyS, p2,
    p2Body, Below, SafeA, RSafe, NoFlip, ExactMinCut.Model.Programs.MAOrd.incr, matulaStep,
    restProg, MAOrd.maProg, MAOrd.initLoop, MAOrd.initBody, MAOrd.roundLoop,
    MAOrd.roundBody, MAOrd.scanInit, MAOrd.scanLoop, MAOrd.scanBody,
    MAOrd.scanTest, MAOrd.setB, MAOrd.mark, MAOrd.edgeLoop, MAOrd.edgeBody, MAOrd.updEnd,
    MAOrd.degProg, MAOrd.dInit, MAOrd.dInitBody, MAOrd.dEdge, MAOrd.dEdgeBody,
    MAOrd.dMin, MAOrd.dMinBody, Boruvka.zeroJ, cpLoop, cpBody, Boruvka.incJ, hLoopM, hBodyM,
    Boruvka.callCC, Boruvka.cLoop, Boruvka.cBody, CCLin.componentsLin, CCLin.setup,
    CCLin.initLoopL, CCLin.initBody, CCLin.buildLoop,
    CCLin.buildBody, CCLin.dfsLoop, CCLin.dfsBody, CCLin.busyS, CCLin.idleS, CCLin.scanS,
    CCLin.popS, CCLin.pushS, CCLin.openS, addR, mulU, MAOrd.at_, Boruvka.eA, Boruvka.e4,
    Boruvka.eC, MatulaStep.e2, coA]
  norm_num

/-! ### One test, with frames -/

section Test

variable {w : ℕ} {p : Program}
variable {nv m : ℕ} (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)

/-- Zero the two address registers of `matulaFull` (so that its run at a smaller word size is
defined). -/
def zr : Stmt := .seq (.assign 9 (.const 0)) (.assign 45 (.const 0))

/-- **One scale test:** `ScaleProg.testProg` with `zr` before Matula. -/
def testP : Stmt :=
  .seq sampProg (.seq setM (.seq zr (.seq ExactMinCut.Model.Programs.MatulaFull.matulaFull cmpS)))

/-- The test bit `b` is `[a < h]` for some `a` within Matula's guarantee on the test graph. -/
def BitOK (h : ℝ) {M : ℕ} (s : Fin m × Fin M → Draw (Fin m)) (b : ℕ) : Prop :=
  ∃ a, (testGraph G s).minCut ≤ a ∧ a ≤ 3 * (testGraph G s).minCut ∧ b = if a < h then 1 else 0

open ExactMinCut.Model.Programs.MatulaFull in
/-- **One test with frames.** For every bit stream on which the test reader stops with draws `s`
after `n` bits, `testP` halts; its bit (register `63`) is `BitOK`; the position advances by `n`;
registers `≥ 64`, real registers `≥ 12`, and word and real memory at addresses `≥ 2^{w₀}` are
unchanged. Matula runs at word size `w₀ ≤ w` (`8U < 2^{w₀}`). -/
theorem testP_run (hw : 1 ≤ w) {w₀ : ℕ} (hle : w₀ ≤ w) {P : SPar} (hL : SLay (m := m) w P)
    {U : ℕ} (hU5 : P.U5 = 5 * U) (hn : 1 < nv) (hUb : nv * nv + 3 * nv + 4 * (m * P.M) + 2 ≤ U)
    (hW : 8 * U < 2 ^ w₀) {kk D h : ℝ} {st : State} (hpre : SPre G ord P kk D st)
    (h61 : st.regs 61 = nv) (h62 : st.regs 62 = U) (h20 : st.rregs 20 = h) {ω : ℕ → Bool}
    {s : Fin m × Fin P.M → Draw (Fin m)} {n : ℕ}
    (hs : piR (drawsR G ord kk D) (fun _ => dNone) (keys P.M) (shift st.pos ω) = some (s, n)) :
    ∃ Z cst, Run w p testP st ω Z cst ∧ BitOK G h s (Z.regs 63) ∧ Z.pos = st.pos + n ∧
      (∀ r, 64 ≤ r → Z.regs r = st.regs r) ∧ (∀ r, 12 ≤ r → Z.rregs r = st.rregs r) ∧
      (∀ x, 2 ^ w₀ ≤ x → Z.mem x = st.mem x) ∧ (∀ x, 2 ^ w₀ ≤ x → Z.rmem x = st.rmem x) := by
  have h1 := pow_pos_one hw
  have hw₀ : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hle
  obtain ⟨Y, c1, r1, hpos, h53, hD, -, hmY, hrmY, hregY, hrregY, -⟩ :=
    sampler_run (p := p) G ord hw hL hU5 hpre hs
  set len := (succList s).length with hlen
  have hlenle : len ≤ m * P.M := by
    rw [hlen, succList, ← keys_length (m := m) P.M]; exact List.length_filter_le _ _
  have hY61 : Y.regs 61 = nv := by rw [hregY 61 (by norm_num), h61]
  have hY62 : Y.regs 62 = U := by rw [hregY 62 (by norm_num), h62]
  -- setM
  set y1 : State := { Y with regs := Function.update Y.regs 40 nv } with hy1
  have q1 := Run.assign (w := w) (p := p) (ω := ω) (st := Y) (r := 40) (e := .reg 61) (v := nv)
    (by simp [Expr.eval, hY61])
  set y2 : State := { y1 with regs := Function.update y1.regs 41 len } with hy2
  have q2 := Run.assign (w := w) (p := p) (ω := ω) (st := y1) (r := 41) (e := .reg 53) (v := len)
    (by simp [Expr.eval, y1, h53])
  set y3 : State := { y2 with regs := Function.update y2.regs 42 0 } with hy3
  have q3 := Run.assign (w := w) (p := p) (ω := ω) (st := y2) (r := 42) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  set y4 : State := { y3 with regs := Function.update y3.regs 43 0 } with hy4
  have q4 := Run.assign (w := w) (p := p) (ω := ω) (st := y3) (r := 43) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  set y5 : State := { y4 with regs := Function.update y4.regs 44 U } with hy5
  have q5 := Run.assign (w := w) (p := p) (ω := ω) (st := y4) (r := 44) (e := .reg 62) (v := U)
    (by simp [Expr.eval, y4, y3, y2, y1, hY62])
  have rset : Run w p setM Y ω y5 _ := q1.seq (q2.seq (q3.seq (q4.seq q5)))
  -- zr
  set y6 : State := { y5 with regs := Function.update y5.regs 9 0 } with hy6
  have q6 := Run.assign (w := w) (p := p) (ω := ω) (st := y5) (r := 9) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  set y7 : State := { y6 with regs := Function.update y6.regs 45 0 } with hy7
  have q7 := Run.assign (w := w) (p := p) (ω := ω) (st := y6) (r := 45) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  have rz : Run w p zr y5 ω y7 _ := q6.seq q7
  -- Matula at word size `w₀`
  have hpreM : y7.regs 40 = nv ∧ y7.regs 41 = len ∧ y7.regs 42 = 0 ∧ y7.regs 43 = 0 ∧
      y7.regs 44 = U ∧ HData (testGraph G s) U y7 := by
    refine ⟨by simp [y7, y6, y5, y4, y3, y2, y1], by simp [y7, y6, y5, y4, y3, y2],
      by simp [y7, y6, y5, y4, y3], by simp [y7, y6, y5, y4], by simp [y7, y6, y5], ?_⟩
    exact hD
  obtain ⟨N, o, Z1, c3, hex, ⟨rfl, hlo, hhi⟩, -⟩ :=
    matulaFull_triple (w := w₀) (p := p) (ω := ω) (testGraph G s) hn (by omega) hW y7 hpreM
  have r3 : Run w p matulaFull y7 ω Z1 c3 := ⟨N, exec_widen hle N _ _ _ hex⟩
  have hRs : ∀ r, (r = 9 ∨ r = 45) → y7.regs r < 2 ^ w₀ := by
    rintro r (rfl | rfl) <;> simp [y7, y6]
  have hF := matulaFull_frames
  have hZpos : Z1.pos = y7.pos := pos_frame N _ _ _ _ _ hex hF.2.2
  have hZmem : ∀ x, 2 ^ w₀ ≤ x → Z1.mem x = y7.mem x :=
    (below_frame _ N _ _ _ _ _ hex hF.1 hRs).2
  have hZrmem : ∀ x, 2 ^ w₀ ≤ x → Z1.rmem x = y7.rmem x :=
    rbelow_frame _ N _ _ _ _ _ hex hF.1 hF.2.1 hRs
  have hZreg : ∀ r, 60 ≤ r → Z1.regs r = y7.regs r := fun r hr =>
    regs_frame r N _ _ _ _ _ hex (matulaFull_not_writes r hr)
  have hZrreg : ∀ r, 12 ≤ r → Z1.rregs r = y7.rregs r := fun r hr =>
    ExactMinCut.Model.Programs.MatulaStep.rregs_frame r N _ _ _ _ _ hex (matulaFull_no_rassign r hr)
  have hZ20 : Z1.rregs 20 = h := by
    rw [hZrreg 20 (by norm_num)]
    simp [y7, y6, y5, y4, y3, y2, y1, hrregY 20 (by norm_num), h20]
  -- compare
  have hw0 : 0 < w := by omega
  have ec : (Expr.rlt (.reg 11) (.reg 20)).eval w Z1 =
      some (if Z1.rregs 11 < h then 1 else 0) := by
    simp [Expr.eval, RExpr.eval, hZ20, hw0]
  have r4 := Run.assign (w := w) (p := p) (ω := ω) (st := Z1) (r := 63) ec
  refine ⟨_, _, r1.seq (rset.seq (rz.seq (r3.seq r4))), ⟨Z1.rregs 11, hlo, hhi, by simp⟩, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only
    rw [hZpos]
    simp [y7, y6, y5, y4, y3, y2, y1, hpos]
  · intro r hr
    simp only
    rw [Function.update_of_ne (by omega), hZreg r (by omega)]
    simp [y7, y6, y5, y4, y3, y2, y1, Function.update_of_ne (show r ≠ 40 by omega),
      Function.update_of_ne (show r ≠ 41 by omega), Function.update_of_ne (show r ≠ 42 by omega),
      Function.update_of_ne (show r ≠ 43 by omega), Function.update_of_ne (show r ≠ 44 by omega),
      Function.update_of_ne (show r ≠ 9 by omega), Function.update_of_ne (show r ≠ 45 by omega),
      hregY r (by omega)]
  · intro r hr
    simp only
    rw [hZrreg r hr]
    simp [y7, y6, y5, y4, y3, y2, y1, hrregY r (by omega)]
  · intro x hx
    simp only
    rw [hZmem x hx]
    simp only [y7, y6, y5, y4, y3, y2, y1]
    refine hmY x (Or.inr ?_)
    rw [hU5]
    have : 4 * (m * P.M) ≤ U := by omega
    omega
  · intro x hx
    simp only
    rw [hZrmem x hx]
    simp only [y7, y6, y5, y4, y3, y2, y1]
    refine hrmY x ?_
    have : 4 * (m * P.M) ≤ U := by omega
    have : 2 ^ w₀ > 8 * U := hW
    nlinarith

end Test

/-! ### Small programs: constant registers, the copy loop, the search, the doubling -/

section Small

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Assign constants to registers. -/
def setC : List (ℕ × ℕ) → Stmt
  | [] => .nop
  | (r, c) :: l => .seq (.assign r (.const c)) (setC l)

/-- The registers after `setC l`. -/
def setV (R : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [] => R
  | (r, c) :: l => setV (Function.update R r c) l

lemma setC_run : ∀ (l : List (ℕ × ℕ)) (st : State), (∀ x ∈ l, x.2 < 2 ^ w) →
    ∃ c, Run w p (setC l) st ω { st with regs := setV st.regs l } c
  | [], st, _ => ⟨1, run_to run_nop (by cases st; rfl)⟩
  | (r, c) :: l, st, hl => by
    have hc : c < 2 ^ w := hl (r, c) (by simp)
    have r1 := Run.assign (w := w) (p := p) (ω := ω) (st := st) (r := r) (e := .const c) (v := c)
      (by simp [Expr.eval, hc])
    obtain ⟨c2, r2⟩ := setC_run l { st with regs := Function.update st.regs r c }
      (fun x hx => hl x (by simp [hx]))
    exact ⟨_, r1.seq r2⟩

/-- The copy loop body: `mem[GE + j] := mem[ZE + j]; j := j + 1` (`j` in register `82`). -/
def cpBodyS (GE ZE : ℕ) : Stmt :=
  .seq (.store (.bin .add (.const GE) (.reg 82)) (.load (.bin .add (.const ZE) (.reg 82))))
    (.assign 82 (.bin .add (.reg 82) (.const 1)))

/-- The copy loop over `j < L`. -/
def cpLoopS (GE ZE L : ℕ) : Stmt := .loop (.bin .lt (.reg 82) (.const L)) (cpBodyS GE ZE)

/-- Copy `L` words from `ZE` to `GE`. -/
def cpS (GE ZE L : ℕ) : Stmt := .seq (.assign 82 (.const 0)) (cpLoopS GE ZE L)

lemma cp_loop (hw : 1 ≤ w) {GE ZE L : ℕ} (hGZ : GE + L ≤ ZE) (hZ : ZE + L < 2 ^ w) :
    ∀ r j (X : State), j + r = L → X.regs 82 = j →
    ∃ Y c, Run w p (cpLoopS GE ZE L) X ω Y c ∧
      (∀ k, k < L → j ≤ k → Y.mem (GE + k) = X.mem (ZE + k)) ∧
      (∀ x, (x < GE + j ∨ GE + L ≤ x) → Y.mem x = X.mem x) ∧
      (∀ r, r ≠ 82 → Y.regs r = X.regs r) ∧ Y.rregs = X.rregs ∧ Y.rmem = X.rmem ∧
      Y.pos = X.pos := by
  have h1 := pow_pos_one hw
  intro r
  induction r with
  | zero =>
    intro j X hj h82
    have he : (Expr.bin .lt (.reg 82) (.const L)).eval w X = some 0 := by
      simp [Expr.eval, BinOp.eval, h82, show L < 2 ^ w by omega, show ¬ j < L by omega]
    exact ⟨X, _, Run.loop_exit he, fun k hk hjk => by omega, fun _ _ => rfl, fun _ _ => rfl, rfl,
      rfl, rfl⟩
  | succ r ih =>
    intro j X hj h82
    have hjL : j < L := by omega
    have he : (Expr.bin .lt (.reg 82) (.const L)).eval w X = some 1 := by
      simp [Expr.eval, BinOp.eval, h82, show L < 2 ^ w by omega, hjL, show ¬ w = 0 by omega]
    have ea : (Expr.bin .add (.const GE) (.reg 82)).eval w X = some (GE + j) := by
      simp [Expr.eval, BinOp.eval, h82, show GE < 2 ^ w by omega, show GE + j < 2 ^ w by omega]
    have ev : (Expr.load (.bin .add (.const ZE) (.reg 82))).eval w X = some (X.mem (ZE + j)) := by
      simp [Expr.eval, BinOp.eval, h82, show ZE < 2 ^ w by omega, show ZE + j < 2 ^ w by omega]
    set X1 : State := { X with mem := Function.update X.mem (GE + j) (X.mem (ZE + j))
                               touched := X.touch (GE + j) } with hX1
    have r1 : Run w p _ X ω X1 _ := Run.store ea ev
    have ei : (Expr.bin .add (.reg 82) (.const 1)).eval w X1 = some (j + 1) := by
      simp [Expr.eval, BinOp.eval, X1, h82, h1, show j + 1 < 2 ^ w by omega]
    set X2 : State := { X1 with regs := Function.update X1.regs 82 (j + 1) } with hX2
    have r2 := Run.assign (w := w) (p := p) (ω := ω) (st := X1) (r := 82) ei
    obtain ⟨Y, c, rl, hcp, hfr, hreg, hrr, hrm, hpos⟩ :=
      ih (j + 1) X2 (by omega) (by simp [X2])
    refine ⟨Y, _, Run.loop_iter he one_ne_zero (r1.seq r2) rl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk hjk
      by_cases hkj : k = j
      · rw [hkj, hfr (GE + j) (Or.inl (by omega))]
        simp [X2, X1]
      · have hlt : j + 1 ≤ k := by omega
        rw [hcp k hk hlt]
        simp only [X2, X1]
        rw [Function.update_of_ne (by omega)]
    · intro x hx
      rw [hfr x (by omega)]
      simp only [X2, X1]
      rw [Function.update_of_ne (by omega)]
    · intro r' hr'
      rw [hreg r' hr']
      simp [X2, X1, Function.update_of_ne hr']
    · rw [hrr]
    · rw [hrm]
    · rw [hpos]

lemma cp_run (hw : 1 ≤ w) {GE ZE L : ℕ} (hGZ : GE + L ≤ ZE) (hZ : ZE + L < 2 ^ w) (X : State) :
    ∃ Y c, Run w p (cpS GE ZE L) X ω Y c ∧
      (∀ k, k < L → Y.mem (GE + k) = X.mem (ZE + k)) ∧
      (∀ x, (x < GE ∨ GE + L ≤ x) → Y.mem x = X.mem x) ∧
      (∀ r, r ≠ 82 → Y.regs r = X.regs r) ∧ Y.rregs = X.rregs ∧ Y.rmem = X.rmem ∧
      Y.pos = X.pos := by
  set X1 : State := { X with regs := Function.update X.regs 82 0 } with hX1
  have r1 := Run.assign (w := w) (p := p) (ω := ω) (st := X) (r := 82) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  obtain ⟨Y, c, rl, hcp, hfr, hreg, hrr, hrm, hpos⟩ :=
    cp_loop (p := p) (ω := ω) hw hGZ hZ L 0 X1 (by omega) (by simp [X1])
  refine ⟨Y, _, r1.seq rl, fun k hk => hcp k hk (Nat.zero_le _), fun x hx => ?_, fun r hr => ?_,
    hrr, hrm, hpos⟩
  · rw [hfr x (by omega)]
  · rw [hreg r hr]; simp [X1, Function.update_of_ne hr]

/-- The binary-search loop (registers `83 = lo`, `84 = hi`, `85 = mid`; the bits at `TB + i`). -/
def bsLoop (TB : ℕ) : Stmt :=
  .loop (.bin .lt (.bin .add (.reg 83) (.const 1)) (.reg 84))
    (.seq (.assign 85 (.bin .div (.bin .add (.reg 83) (.reg 84)) (.const 2)))
      (.cond (.load (.bin .add (.const TB) (.reg 85))) (.assign 84 (.reg 85))
        (.assign 83 (.reg 85))))

/-- The binary search over `[0, T]`. -/
def bsP (TB T : ℕ) : Stmt := .seq (.assign 83 (.const 0)) (.seq (.assign 84 (.const T)) (bsLoop TB))

lemma bsearch_le (t : ℕ → Bool) : ∀ d lo hi, hi - lo = d → lo ≤ hi → bsearch t lo hi ≤ hi := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi hd hle
    rw [bsearch]
    split_ifs with h1 h2
    · have := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl (by omega); omega
    · exact ih (hi - (lo + hi) / 2) (by omega) ((lo + hi) / 2) hi rfl (by omega)
    · exact hle

/-- **The binary search computes `bsearch` of the stored bits.** -/
lemma bs_loop (hw : 1 ≤ w) {TB T : ℕ} (h2 : 2 < 2 ^ w) (hTT : T + T + 1 < 2 ^ w)
    (hTB : TB + T < 2 ^ w) (t : ℕ → Bool) :
    ∀ d lo hi (X : State), hi - lo = d → X.regs 83 = lo → X.regs 84 = hi → lo ≤ hi → hi ≤ T →
      (∀ j, t j = decide (X.mem (TB + j) ≠ 0)) →
      ∃ Y c, Run w p (bsLoop TB) X ω Y c ∧ Y.regs 83 = bsearch t lo hi ∧ Y.mem = X.mem ∧
        Y.rregs = X.rregs ∧ Y.rmem = X.rmem ∧ Y.pos = X.pos := by
  have h1 := pow_pos_one hw
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi X hd h83 h84 hlh hhT ht
    have hbs : bsearch t lo hi = if lo + 1 < hi then
        (if t ((lo + hi) / 2) then bsearch t lo ((lo + hi) / 2)
          else bsearch t ((lo + hi) / 2) hi) else lo := by rw [bsearch]
    by_cases hlt : lo + 1 < hi
    · have he : (Expr.bin .lt (.bin .add (.reg 83) (.const 1)) (.reg 84)).eval w X = some 1 := by
        simp [Expr.eval, BinOp.eval, h83, h84, h1, show lo + 1 < 2 ^ w by omega, hlt]
      set mid := (lo + hi) / 2 with hmid
      have em : (Expr.bin .div (.bin .add (.reg 83) (.reg 84)) (.const 2)).eval w X = some mid := by
        simp [Expr.eval, BinOp.eval, h83, h84, h2, show lo + hi < 2 ^ w by omega,
          show (lo + hi) / 2 < 2 ^ w by omega, mid]
      set X1 : State := { X with regs := Function.update X.regs 85 mid } with hX1
      have r1 := Run.assign (w := w) (p := p) (ω := ω) (st := X) (r := 85) em
      have el : (Expr.load (.bin .add (.const TB) (.reg 85))).eval w X1 = some (X.mem (TB + mid)) := by
        simp [Expr.eval, BinOp.eval, X1, show TB < 2 ^ w by omega,
          show TB + mid < 2 ^ w by omega]
      by_cases htm : t mid = true
      · have hv : X.mem (TB + mid) ≠ 0 := by simpa [ht mid] using htm
        set X2 : State := { X1 with regs := Function.update X1.regs 84 mid } with hX2
        have r2 := Run.assign (w := w) (p := p) (ω := ω) (st := X1) (r := 84) (e := .reg 85)
          (v := mid) (by simp [Expr.eval, X1])
        obtain ⟨Y, c, rl, hY, hm, hrr, hrm, hp⟩ := ih (mid - lo) (by omega) lo mid X2 rfl
          (by simp [X2, X1, h83]) (by simp [X2]) (by omega) (by omega) (fun j => by
            rw [ht j])
        refine ⟨Y, _, Run.loop_iter he one_ne_zero (r1.seq (Run.cond el (by
          rw [ite_eq_right hv]; exact r2))) rl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hY, hbs, ite_eq_left hlt, ite_eq_left htm]
        · rw [hm]
        · rw [hrr]
        · rw [hrm]
        · rw [hp]
      · have hv : X.mem (TB + mid) = 0 := by simpa [ht mid] using htm
        set X2 : State := { X1 with regs := Function.update X1.regs 83 mid } with hX2
        have r2 := Run.assign (w := w) (p := p) (ω := ω) (st := X1) (r := 83) (e := .reg 85)
          (v := mid) (by simp [Expr.eval, X1])
        obtain ⟨Y, c, rl, hY, hm, hrr, hrm, hp⟩ := ih (hi - mid) (by omega) mid hi X2 rfl
          (by simp [X2]) (by simp [X2, X1, h84]) (by omega) hhT (fun j => by rw [ht j])
        refine ⟨Y, _, Run.loop_iter he one_ne_zero (r1.seq (Run.cond el (by
          rw [ite_eq_left hv]; exact r2))) rl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hY, hbs, ite_eq_left hlt, ite_eq_right htm]
        · rw [hm]
        · rw [hrr]
        · rw [hrm]
        · rw [hp]
    · have he : (Expr.bin .lt (.bin .add (.reg 83) (.const 1)) (.reg 84)).eval w X = some 0 := by
        simp [Expr.eval, BinOp.eval, h83, h84, h1, show lo + 1 < 2 ^ w by omega, hlt]
      exact ⟨X, _, Run.loop_exit he, by rw [h83, hbs, ite_eq_right hlt], rfl, rfl, rfl, rfl⟩

/-- The doubling loop: `while c > 0: U := U + U; c := c - 1` (`c` in register `87`, `U` in real
register `24`). -/
def dblLoop : Stmt :=
  .loop (.bin .lt (.const 0) (.reg 87))
    (.seq (.rassign 24 (.add (.reg 24) (.reg 24))) (.assign 87 (.bin .sub (.reg 87) (.const 1))))

/-- `U := 2^{b+1} w` (`b` in register `83`, `w` in real register `23`). -/
def dblP : Stmt :=
  .seq (.assign 87 (.bin .add (.reg 83) (.const 1))) (.seq (.rassign 24 (.reg 23)) dblLoop)

lemma dbl_loop (hw : 1 ≤ w) : ∀ c (X : State) (v : ℝ), X.regs 87 = c → c < 2 ^ w →
    X.rregs 24 = v → ∃ Y cst, Run w p dblLoop X ω Y cst ∧ Y.rregs 24 = 2 ^ c * v ∧
      Y.mem = X.mem ∧ Y.pos = X.pos := by
  have h1 := pow_pos_one hw
  intro c
  induction c with
  | zero =>
    intro X v h87 _ h24
    have he : (Expr.bin .lt (.const 0) (.reg 87)).eval w X = some 0 := by
      simp [Expr.eval, BinOp.eval, h87]
    exact ⟨X, _, Run.loop_exit he, by rw [h24]; ring, rfl, rfl⟩
  | succ c ih =>
    intro X v h87 hc h24
    have he : (Expr.bin .lt (.const 0) (.reg 87)).eval w X = some 1 := by
      simp [Expr.eval, BinOp.eval, h87, h1]
    set X1 : State := { X with rregs := Function.update X.rregs 24 (v + v) } with hX1
    have r1 := Run.rassign (w := w) (p := p) (ω := ω) (st := X) (r := 24)
      (e := .add (.reg 24) (.reg 24)) (v := v + v) (by simp [RExpr.eval, h24])
    set X2 : State := { X1 with regs := Function.update X1.regs 87 c } with hX2
    have r2 := Run.assign (w := w) (p := p) (ω := ω) (st := X1) (r := 87)
      (e := .bin .sub (.reg 87) (.const 1)) (v := c)
      (by simp [Expr.eval, BinOp.eval, X1, h87, h1, show c < 2 ^ w by omega])
    obtain ⟨Y, cst, rl, hY, hm, hp⟩ := ih X2 (v + v) (by simp [X2]) (by omega)
      (by simp [X2, X1])
    refine ⟨Y, _, Run.loop_iter he one_ne_zero (r1.seq r2) rl, by rw [hY]; ring, by rw [hm],
      by rw [hp]⟩

end Small

/-! ### The chain of tests -/

/-- The layout of the chain. -/
structure CPar where
  /-- Matula's unit (`8U < 2^{w₀}`). -/
  U : ℕ
  /-- The sampler's working copy of `G`'s pair ends. -/
  GE : ℕ
  /-- `lo` values (real memory). -/
  LOB : ℕ
  /-- `hi` values (real memory). -/
  HIB : ℕ
  /-- The real constant `1`. -/
  ONEA : ℕ
  /-- The master copy of `G`'s pair ends. -/
  ZE : ℕ
  /-- The test bits. -/
  TB : ℕ
  /-- The last test index. -/
  T : ℕ

/-- The sampler's layout. -/
def spar (C : CPar) (M : ℕ) : SPar := ⟨M, 5 * C.U, C.GE, C.LOB, C.HIB, C.ONEA⟩

/-- The sampler's parameter registers. -/
def restL (C : CPar) (m nv M : ℕ) : List (ℕ × ℕ) :=
  [(51, m * M), (52, M), (54, 5 * C.U), (56, C.GE), (57, C.LOB), (58, C.HIB), (59, C.ONEA),
    (61, nv), (62, C.U)]

/-- **One iteration:** reload the parameters, copy the pair ends, set threshold and denominator,
run the test, store its bit at `TB + i`, double threshold and denominator, `i := i + 1`. -/
def bodyC (C : CPar) (m nv M : ℕ) : Stmt :=
  .seq (setC (restL C m nv M)) (.seq (cpS C.GE C.ZE (m + m)) (.seq (.rassign 5 (.reg 21))
    (.seq (.rassign 6 (.reg 22)) (.seq testP (.seq (.store (.bin .add (.const C.TB) (.reg 64))
      (.reg 63)) (.seq (.rassign 21 (.add (.reg 21) (.reg 21)))
        (.seq (.rassign 22 (.add (.reg 22) (.reg 22)))
          (.assign 64 (.bin .add (.reg 64) (.const 1))))))))))

/-- The guard `i ≤ T`. -/
def guardC (C : CPar) : Expr := .bin .lt (.reg 64) (.const (C.T + 1))

/-- **The scale selection on the machine:** all tests, the binary search, `U := 2^{b+1} w`
(real register `24`). -/
def chProg (C : CPar) (m nv M : ℕ) : Stmt :=
  .seq (.assign 64 (.const 0)) (.seq (.loop (guardC C) (bodyC C m nv M)) (.seq (bsP C.TB C.T) dblP))

/-- The layout assumptions. -/
structure CLay (w w₀ : ℕ) (C : CPar) (m nv M : ℕ) : Prop where
  hw : 1 ≤ w
  hle : w₀ ≤ w
  sl : SLay (m := m) w (spar C M)
  hn : 1 < nv
  hUb : nv * nv + 3 * nv + 4 * (m * M) + 2 ≤ C.U
  hW : 8 * C.U < 2 ^ w₀
  ze : 2 ^ w₀ ≤ C.ZE
  ze_tb : C.ZE + (m + m) ≤ C.TB
  tb : C.TB + C.T + 1 < 2 ^ w
  tt : C.T + C.T + 1 < 2 ^ w
  lo : 2 ^ w₀ ≤ C.LOB
  hi : 2 ^ w₀ ≤ C.HIB
  one : 2 ^ w₀ ≤ C.ONEA
  one_w : C.ONEA < 2 ^ w
  M_w : M < 2 ^ w

section Chain

variable {w w₀ : ℕ} {p : Program} {ω : ℕ → Bool}
variable {nv m : ℕ} (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)

/-- The data the iterations keep (besides `i` in register `64`): `L_s/2`, the current threshold
and denominator, `w`, the master pair ends, `lo`, `hi`, the real `1`. -/
structure CData (C : CPar) (Ls wr : ℝ) (i : ℕ) (X : State) : Prop where
  r20 : X.rregs 20 = Ls / 2
  r21 : X.rregs 21 = thr wr i
  r22 : X.rregs 22 = denom (thr wr i) Ls
  r23 : X.rregs 23 = wr
  ends : ∀ e : Fin m, X.mem (C.ZE + (e + e)) = (G.ends e).1 ∧
    X.mem (C.ZE + (e + e) + 1) = (G.ends e).2
  lo : ∀ e : Fin m, X.rmem (C.LOB + e) = lo G ord e
  hi : ∀ e : Fin m, X.rmem (C.HIB + e) = hi G ord e
  one : X.rmem C.ONEA = 1

lemma thr_succ (wr : ℝ) (i : ℕ) : thr wr (i + 1) = thr wr i + thr wr i := by
  unfold thr; ring

lemma denom_succ (wr Ls : ℝ) (i : ℕ) :
    denom (thr wr (i + 1)) Ls = denom (thr wr i) Ls + denom (thr wr i) Ls := by
  unfold denom thr; ring

/-- **One iteration of the chain.** -/
theorem iter_run {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {i : ℕ}
    (hi : i < C.T + 1) {X : State} (h64 : X.regs 64 = i) (hD : CData G ord C Ls wr i X)
    {y : Fin m × Fin (nDraw Ls) → Draw (Fin m)} {n1 : ℕ}
    (hs : testR G ord (thr wr i) Ls (shift X.pos ω) = some (y, n1)) :
    ∃ Y c, Run w p (bodyC C m nv (nDraw Ls)) X ω Y c ∧ Y.regs 64 = i + 1 ∧
      CData G ord C Ls wr (i + 1) Y ∧ Y.pos = X.pos + n1 ∧
      BitOK G (Ls / 2) y (Y.mem (C.TB + i)) ∧
      ∀ x, 2 ^ w₀ ≤ x → x ≠ C.TB + i → Y.mem x = X.mem x := by
  have hw := hC.hw
  have h1 := pow_pos_one hw
  have hw₀ : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hC.hle
  have hU : 5 * C.U < 2 ^ w₀ := by have := hC.hW; omega
  have hGE : C.GE + (m + m) ≤ 5 * C.U := hC.sl.ge_u
  have hnv : nv ≤ C.U := by have := hC.hUb; nlinarith
  have hb_lo : C.LOB + m < 2 ^ w := hC.sl.b_lo
  have hb_hi : C.HIB + m < 2 ^ w := hC.sl.b_hi
  have hb_l : m * nDraw Ls + 1 < 2 ^ w := hC.sl.b_l
  have hMw := hC.M_w
  have hOw := hC.one_w
  have htb := hC.tb
  have hze := hC.ze
  have hzt := hC.ze_tb
  -- reload the parameters
  obtain ⟨c1, r1⟩ := setC_run (w := w) (p := p) (ω := ω) (restL C m nv (nDraw Ls)) X (by
    intro x hx
    simp only [restL, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)
  set X1 : State := { X with regs := setV X.regs (restL C m nv (nDraw Ls)) } with hX1
  -- copy the pair ends
  obtain ⟨X2, c2, r2, hcp, hfr, hreg2, hrr2, hrm2, hpos2⟩ :=
    cp_run (p := p) (ω := ω) hw (GE := C.GE) (ZE := C.ZE) (L := m + m) (by omega) (by omega) X1
  set X3 : State := { X2 with rregs := Function.update X2.rregs 5 (X2.rregs 21) } with hX3
  have r3 := Run.rassign (w := w) (p := p) (ω := ω) (st := X2) (r := 5) (e := .reg 21)
    (v := X2.rregs 21) (by simp [RExpr.eval])
  set X4 : State := { X3 with rregs := Function.update X3.rregs 6 (X3.rregs 22) } with hX4
  have r4 := Run.rassign (w := w) (p := p) (ω := ω) (st := X3) (r := 6) (e := .reg 22)
    (v := X3.rregs 22) (by simp [RExpr.eval])
  have hX4reg : ∀ r, r ≠ 82 → X4.regs r = setV X.regs (restL C m nv (nDraw Ls)) r := by
    intro r hr; simp [X4, X3, hreg2 r hr, X1]
  have hX4rr : ∀ r, r ≠ 5 → r ≠ 6 → X4.rregs r = X.rregs r := by
    intro r h5 h6; simp [X4, X3, Function.update_of_ne h5, Function.update_of_ne h6, hrr2, X1]
  have hX4rm : X4.rmem = X.rmem := by simp [X4, X3, hrm2, X1]
  have hX4pos : X4.pos = X.pos := by simp [X4, X3, hpos2, X1]
  have hX4mem : ∀ x, (x < C.GE ∨ C.GE + (m + m) ≤ x) → X4.mem x = X.mem x := by
    intro x hx; simp [X4, X3, hfr x hx, X1]
  have hX4cp : ∀ k, k < m + m → X4.mem (C.GE + k) = X.mem (C.ZE + k) := by
    intro k hk; simp [X4, X3, hcp k hk, X1]
  have hpre : SPre G ord (spar C (nDraw Ls)) (thr wr i) (denom (thr wr i) Ls) X4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hX4reg 51 (by norm_num)]; simp [setV, restL, spar]
    · rw [hX4reg 52 (by norm_num)]; simp [setV, restL, spar]
    · rw [hX4reg 54 (by norm_num)]; simp [setV, restL, spar]
    · rw [hX4reg 56 (by norm_num)]; simp [setV, restL, spar]
    · rw [hX4reg 57 (by norm_num)]; simp [setV, restL, spar]
    · rw [hX4reg 58 (by norm_num)]; simp [setV, restL, spar]
    · rw [hX4reg 59 (by norm_num)]; simp [setV, restL, spar]
    · simp [X4, X3, hrr2, X1, hD.r21]
    · simp [X4, X3, hrr2, X1, hD.r22]
    · intro e
      have he2 := e.2
      have he : (e : ℕ) + e + 1 < m + m := by omega
      refine ⟨?_, ?_⟩
      · show X4.mem (C.GE + (e + e)) = _
        rw [hX4cp _ (by omega)]; exact (hD.ends e).1
      · show X4.mem (C.GE + (e + e) + 1) = _
        rw [show C.GE + (e + e) + 1 = C.GE + (e + e + 1) by ring, hX4cp _ he,
          show C.ZE + (e + e + 1) = C.ZE + (e + e) + 1 by ring]
        exact (hD.ends e).2
    · intro e; show X4.rmem (C.LOB + e) = _; rw [hX4rm]; exact hD.lo e
    · intro e; show X4.rmem (C.HIB + e) = _; rw [hX4rm]; exact hD.hi e
    · show X4.rmem C.ONEA = 1; rw [hX4rm]; exact hD.one
  have h61 : X4.regs 61 = nv := by rw [hX4reg 61 (by norm_num)]; simp [setV, restL]
  have h62 : X4.regs 62 = C.U := by rw [hX4reg 62 (by norm_num)]; simp [setV, restL]
  have h20 : X4.rregs 20 = Ls / 2 := by rw [hX4rr 20 (by norm_num) (by norm_num)]; exact hD.r20
  have hs' : piR (drawsR G ord (thr wr i) (denom (thr wr i) Ls)) (fun _ => dNone)
      (keys (spar C (nDraw Ls)).M) (shift X4.pos ω) = some (y, n1) := by
    rw [hX4pos]; exact hs
  obtain ⟨Z5, c5, r5, hbit, hpos5, hreg5, hrreg5, hmem5, hrmem5⟩ :=
    testP_run (p := p) G ord hw hC.hle hC.sl (U := C.U) rfl hC.hn hC.hUb hC.hW hpre h61 h62 h20 hs'
  have h64' : Z5.regs 64 = i := by
    rw [hreg5 64 le_rfl, hX4reg 64 (by norm_num)]; simp [setV, restL, h64]
  -- store the bit
  have ea : (Expr.bin .add (.const C.TB) (.reg 64)).eval w Z5 = some (C.TB + i) := by
    simp [Expr.eval, BinOp.eval, h64', show C.TB < 2 ^ w by omega,
      show C.TB + i < 2 ^ w by omega]
  set Z6 : State := { Z5 with mem := Function.update Z5.mem (C.TB + i) (Z5.regs 63)
                              touched := Z5.touch (C.TB + i) } with hZ6
  have r6 : Run w p _ Z5 ω Z6 _ := Run.store (e := .reg 63) ea (by simp [Expr.eval])
  set Z7 : State := { Z6 with rregs := Function.update Z6.rregs 21 (Z6.rregs 21 + Z6.rregs 21) }
    with hZ7
  have r7 := Run.rassign (w := w) (p := p) (ω := ω) (st := Z6) (r := 21)
    (e := .add (.reg 21) (.reg 21)) (v := Z6.rregs 21 + Z6.rregs 21) (by simp [RExpr.eval])
  set Z8 : State := { Z7 with rregs := Function.update Z7.rregs 22 (Z7.rregs 22 + Z7.rregs 22) }
    with hZ8
  have r8 := Run.rassign (w := w) (p := p) (ω := ω) (st := Z7) (r := 22)
    (e := .add (.reg 22) (.reg 22)) (v := Z7.rregs 22 + Z7.rregs 22) (by simp [RExpr.eval])
  set Z9 : State := { Z8 with regs := Function.update Z8.regs 64 (i + 1) } with hZ9
  have r9 := Run.assign (w := w) (p := p) (ω := ω) (st := Z8) (r := 64)
    (e := .bin .add (.reg 64) (.const 1)) (v := i + 1)
    (by simp [Expr.eval, BinOp.eval, Z8, Z7, Z6, h64', h1, show i + 1 < 2 ^ w by omega])
  have hZrr : ∀ r, 12 ≤ r → Z5.rregs r = X.rregs r := by
    intro r hr; rw [hrreg5 r hr, hX4rr r (by omega) (by omega)]
  have hZmem : ∀ x, 2 ^ w₀ ≤ x → Z5.mem x = X.mem x := by
    intro x hx; rw [hmem5 x hx, hX4mem x (Or.inr (by omega))]
  have hZrm : ∀ x, 2 ^ w₀ ≤ x → Z5.rmem x = X.rmem x := by
    intro x hx; rw [hrmem5 x hx, hX4rm]
  refine ⟨Z9, _, r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq r9))))))),
    by simp [Z9], ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Z9, Z8, Z7, Z6, hZrr 20 (by norm_num), hD.r20]
    · simp [Z9, Z8, Z7, Z6, hZrr 21 (by norm_num), hD.r21, thr_succ]
    · simp [Z9, Z8, Z7, Z6, hZrr 22 (by norm_num), hD.r22, denom_succ]
    · simp [Z9, Z8, Z7, Z6, hZrr 23 (by norm_num), hD.r23]
    · intro e
      have he2 := e.2
      have he : (e : ℕ) + e + 1 < m + m := by omega
      refine ⟨?_, ?_⟩
      · simp only [Z9, Z8, Z7, Z6]
        rw [Function.update_of_ne (by omega), hZmem _ (by omega)]; exact (hD.ends e).1
      · simp only [Z9, Z8, Z7, Z6]
        rw [Function.update_of_ne (by omega), hZmem _ (by omega)]; exact (hD.ends e).2
    · intro e; simp only [Z9, Z8, Z7, Z6]; rw [hZrm _ (by have := hC.lo; omega)]; exact hD.lo e
    · intro e; simp only [Z9, Z8, Z7, Z6]; rw [hZrm _ (by have := hC.hi; omega)]; exact hD.hi e
    · simp only [Z9, Z8, Z7, Z6]; rw [hZrm _ hC.one]; exact hD.one
  · simp [Z9, Z8, Z7, Z6, hpos5, hX4pos]
  · show BitOK G (Ls / 2) y (Function.update Z5.mem (C.TB + i) (Z5.regs 63) (C.TB + i))
    rw [Function.update_self]; exact hbit
  · intro x hx hne
    simp only [Z9, Z8, Z7, Z6]
    rw [Function.update_of_ne hne, hZmem x hx]

lemma drop_finRange {N i : ℕ} (hi : i < N) :
    (List.finRange N).drop i = ⟨i, hi⟩ :: (List.finRange N).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  simp

/-- **The loop of the chain**, from test `i` on. -/
theorem loopC_run {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) :
    ∀ r i (X : State), i + r = C.T + 1 → X.regs 64 = i → CData G ord C Ls wr i X →
    ∀ g q, piR (fun j : Fin (C.T + 1) => testR G ord (thr wr j) Ls) (fun _ _ => dNone)
        ((List.finRange (C.T + 1)).drop i) (shift X.pos ω) = some (g, q) →
    ∃ Y c, Run w p (.loop (guardC C) (bodyC C m nv (nDraw Ls))) X ω Y c ∧ Y.pos = X.pos + q ∧
      CData G ord C Ls wr (C.T + 1) Y ∧
      (∀ j (hj : j < C.T + 1), i ≤ j → BitOK G (Ls / 2) (g ⟨j, hj⟩) (Y.mem (C.TB + j))) ∧
      (∀ x, 2 ^ w₀ ≤ x → (x < C.TB + i ∨ C.TB + (C.T + 1) ≤ x) → Y.mem x = X.mem x) := by
  have hw := hC.hw
  have h1 := pow_pos_one hw
  intro r
  induction r with
  | zero =>
    intro i X hi h64 hD g q hg
    have hiT : i = C.T + 1 := by omega
    subst hiT
    have hdrop : (List.finRange (C.T + 1)).drop (C.T + 1) = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [hdrop] at hg
    simp only [piR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    have he : (guardC C).eval w X = some 0 := by
      simp [guardC, Expr.eval, BinOp.eval, h64, show C.T + 1 < 2 ^ w by have := hC.tb; omega]
    exact ⟨X, _, Run.loop_exit he, by simp, hD, fun j hj hij => by omega, fun _ _ _ => rfl⟩
  | succ r ih =>
    intro i X hi h64 hD g q hg
    have hiT : i < C.T + 1 := by omega
    rw [drop_finRange hiT] at hg
    obtain ⟨y, n1, g', n2, hy, hg', rfl, rfl⟩ := piR_cons_eq_some hg
    obtain ⟨Y1, c1, r1, h64', hD', hpos1, hbit1, hfr1⟩ :=
      iter_run (p := p) G ord hC hiT h64 hD hy
    rw [shift_shift, ← hpos1] at hg'
    obtain ⟨Y, c, rl, hpos, hDY, hbits, hfr⟩ := ih (i + 1) Y1 (by omega) h64' hD' g' n2 hg'
    have he : (guardC C).eval w X = some 1 := by
      simp [guardC, Expr.eval, BinOp.eval, h64, show C.T + 1 < 2 ^ w by have := hC.tb; omega,
        hiT, show ¬ w = 0 by omega]
    have hze := hC.ze
    have hzt := hC.ze_tb
    refine ⟨Y, _, Run.loop_iter he one_ne_zero r1 rl, by rw [hpos, hpos1]; ring, hDY, ?_, ?_⟩
    · intro j hj hij
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · rw [hfr (C.TB + i) (by omega) (Or.inl (by omega)), Function.update_self]
        exact hbit1
      · have hne : (⟨j, hj⟩ : Fin (C.T + 1)) ≠ ⟨i, hiT⟩ := by
          intro h; simp only [Fin.mk.injEq] at h; omega
        rw [Function.update_of_ne hne]
        exact hbits j hj hlt
    · intro x hx hx'
      rw [hfr x hx (by omega), hfr1 x hx (by omega)]

/-- **The scale selection on the machine, for every bit stream.** If the reader of all tests
stops with draws `s` after `n` bits, `chProg` halts after reading exactly those bits; every stored
bit is `BitOK` for its test graph; real register `24` holds `2^{bsearch t 0 T + 1} w` for the
machine's bits `t j = [mem (TB + j) ≠ 0]`. -/
theorem chain_run {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {st : State}
    (hD : CData G ord C Ls wr 0 st) {s : TestΩ (Fin m) Ls C.T} {n : ℕ}
    (hs : allTestsR G ord wr Ls C.T (shift st.pos ω) = some (s, n)) :
    ∃ Z c, Run w p (chProg C m nv (nDraw Ls)) st ω Z c ∧ Z.pos = st.pos + n ∧
      (∀ i (hi : i < C.T + 1), BitOK G (Ls / 2) (s ⟨i, hi⟩) (Z.mem (C.TB + i))) ∧
      Z.rregs 24 = 2 ^ (bsearch (fun j => decide (Z.mem (C.TB + j) ≠ 0)) 0 C.T + 1) * wr := by
  have hw := hC.hw
  have h1 := pow_pos_one hw
  have hw₀ : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hC.hle
  have htb := hC.tb
  have htt := hC.tt
  have h2 : 2 < 2 ^ w := by have := hC.hW; have := hC.hUb; nlinarith
  set X0 : State := { st with regs := Function.update st.regs 64 0 } with hX0
  have r0 := Run.assign (w := w) (p := p) (ω := ω) (st := st) (r := 64) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  have hs0 : piR (fun j : Fin (C.T + 1) => testR G ord (thr wr j) Ls) (fun _ _ => dNone)
      ((List.finRange (C.T + 1)).drop 0) (shift X0.pos ω) = some (s, n) := by
    rw [List.drop_zero]; exact hs
  obtain ⟨Y1, c1, rl, hpos1, hD1, hbits, -⟩ :=
    loopC_run (p := p) G ord hC (C.T + 1) 0 X0 (by omega) (by simp [X0])
      ⟨hD.r20, hD.r21, hD.r22, hD.r23, hD.ends, hD.lo, hD.hi, hD.one⟩ s n hs0
  -- binary search
  set B1 : State := { Y1 with regs := Function.update Y1.regs 83 0 } with hB1
  have q1 := Run.assign (w := w) (p := p) (ω := ω) (st := Y1) (r := 83) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  set B2 : State := { B1 with regs := Function.update B1.regs 84 C.T } with hB2
  have q2 := Run.assign (w := w) (p := p) (ω := ω) (st := B1) (r := 84) (e := .const C.T)
    (v := C.T) (by simp [Expr.eval, show C.T < 2 ^ w by omega])
  set t : ℕ → Bool := fun j => decide (Y1.mem (C.TB + j) ≠ 0) with ht
  obtain ⟨Y2, c2, rb, hY2, hm2, hrr2, -, hp2⟩ :=
    bs_loop (p := p) (ω := ω) hw (TB := C.TB) (T := C.T) h2 (by omega) (by omega) t
      (C.T - 0) 0 C.T B2 rfl (by simp [B2, B1]) (by simp [B2]) (Nat.zero_le _) le_rfl
      (fun j => by simp [t, B2, B1])
  have hble : bsearch t 0 C.T ≤ C.T := bsearch_le t (C.T - 0) 0 C.T rfl (Nat.zero_le _)
  -- doubling
  set b := bsearch t 0 C.T with hb
  set D1 : State := { Y2 with regs := Function.update Y2.regs 87 (b + 1) } with hD1'
  have q3 := Run.assign (w := w) (p := p) (ω := ω) (st := Y2) (r := 87)
    (e := .bin .add (.reg 83) (.const 1)) (v := b + 1)
    (by simp [Expr.eval, BinOp.eval, hY2, h1, show b + 1 < 2 ^ w by omega])
  set D2 : State := { D1 with rregs := Function.update D1.rregs 24 (D1.rregs 23) } with hD2
  have q4 := Run.rassign (w := w) (p := p) (ω := ω) (st := D1) (r := 24) (e := .reg 23)
    (v := D1.rregs 23) (by simp [RExpr.eval])
  have h23 : D1.rregs 23 = wr := by simp [D1, hrr2, B2, B1, hD1.r23]
  obtain ⟨Z, c3, rd, hZ, hmZ, hpZ⟩ :=
    dbl_loop (p := p) (ω := ω) hw (b + 1) D2 wr (by simp [D2, D1]) (by omega)
      (by simp [D2, h23])
  have hZmem : Z.mem = Y1.mem := by rw [hmZ]; simp [D2, D1, hm2, B2, B1]
  refine ⟨Z, _, r0.seq (rl.seq ((q1.seq (q2.seq rb)).seq (q3.seq (q4.seq rd)))), ?_, ?_, ?_⟩
  · rw [hpZ]; simp [D2, D1, hp2, B2, B1, hpos1, X0]
  · intro i hi
    rw [hZmem]; exact hbits i hi (Nat.zero_le _)
  · rw [hZ, hZmem]

end Chain

/-! ### Inequality (4) for the machine -/

section Law

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)
  (hV : 1 < Fintype.card (Fin nv))

/-- The lower extreme approximation: the sampled minimum cut. -/
def aLo (wr Ls : ℝ) : ℕ → (Fin m × Fin (nDraw Ls) → Draw (Fin m)) → ℝ :=
  fun i s => sampMin G ord hV (2 ^ i * wr) Ls s

/-- The upper extreme approximation: three times the sampled minimum cut. -/
def aHi (wr Ls : ℝ) : ℕ → (Fin m × Fin (nDraw Ls) → Draw (Fin m)) → ℝ :=
  fun i s => 3 * sampMin G ord hV (2 ^ i * wr) Ls s

/-- The test outcomes that dominate the machine's errors: the lower extreme approximation at the
thresholds `≤ λ`, the upper one above. -/
def tstar (lam wr Ls : ℝ) (T : ℕ) (s : TestΩ (Fin m) Ls T) (i : ℕ) : Bool :=
  if 2 ^ i * wr ≤ lam then testOut (aLo G ord hV wr Ls) s i else testOut (aHi G ord hV wr Ls) s i

/-- **The machine's errors are errors of `tstar`.** A bit within Matula's guarantee lies between
the tests of the two extreme approximations. -/
lemma err_transfer {Ls wr lam : ℝ} {T : ℕ} {s : TestΩ (Fin m) Ls T} {i : ℕ} (hi : i < T + 1)
    (hg : GoodDraws (s ⟨i, hi⟩)) {b : ℕ} (hb : BitOK G (Ls / 2) (s ⟨i, hi⟩) b) (hlam : 0 < lam)
    {t : ℕ → Bool} (ht : t i = decide (b ≠ 0)) (he : TestErr lam t wr i) :
    TestErr lam (tstar G ord hV lam wr Ls T s) wr i := by
  obtain ⟨a, ha1, ha2, rfl⟩ := hb
  have hmc : (testGraph G (s ⟨i, hi⟩)).minCut = sampMin G ord hV (2 ^ i * wr) Ls (s ⟨i, hi⟩) :=
    testGraph_minCut G ord hV hg _
  have hti : t i = decide (a < Ls / 2) := by rw [ht]; split_ifs <;> simp_all
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, h2⟩
    have ha : a < Ls / 2 := by simpa [hti] using h1
    unfold tstar testOut aLo
    rw [ite_eq_left h2, dite_eq_left hi]
    simp only [decide_eq_true_eq]
    linarith
  · right
    refine ⟨?_, h2⟩
    have ha : ¬ a < Ls / 2 := by simpa [hti] using h1
    have hk : ¬ 2 ^ i * wr ≤ lam := by
      intro hk; nlinarith
    unfold tstar testOut aHi
    rw [ite_eq_right hk, dite_eq_left hi]
    simp only [decide_eq_false_iff_not, not_lt]
    linarith

/-- **No test error gives a good scale** (the argument of `scale_bad_le`). -/
lemma good_of_noErr (t : ℕ → Bool) {lam wr : ℝ} {T : ℕ} (hT : 0 < T) (hwl : wr ≤ lam)
    (hTl : 16 * lam ≤ 2 ^ T * wr) (h : ∀ i ≤ T, ¬ TestErr lam t wr i) :
    lam < 2 ^ (bsearch t 0 T + 1) * wr ∧ 2 ^ (bsearch t 0 T + 1) * wr < 32 * lam := by
  have htrue : ∀ i ≤ T, t i = true → lam < 2 ^ i * wr := by
    intro i hi ht; by_contra hc; push Not at hc; exact h i hi (Or.inl ⟨ht, hc⟩)
  have hfalse : ∀ i ≤ T, t i = false → 2 ^ i * wr < 16 * lam := by
    intro i hi ht; by_contra hc; push Not at hc; exact h i hi (Or.inr ⟨ht, hc⟩)
  have h0 : t 0 = false := by
    by_contra h'
    have := htrue 0 (Nat.zero_le _) (by simpa using h')
    simp at this; linarith
  have hTt : t T = true := by
    by_contra h'
    have := hfalse T le_rfl (by simpa using h')
    linarith
  exact scale_bound t hT h0 hTt htrue hfalse

/-- The reader of all tests stops almost surely. -/
lemma coins_none {wr Ls : ℝ} (hwr : 0 < wr) (hLs : 0 < Ls) (T : ℕ) :
    coins {ω | allTestsR G ord wr Ls T ω = none} = 0 := by
  classical
  have hlaw := hasLaw_allTestsR G ord hwr hLs T
  set R := allTestsR G ord wr Ls T
  have hset : {ω | R ω = none} = (⋃ s, R.Out s)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Reader.Out, not_exists]
    constructor
    · intro h s n h'; rw [h] at h'; simp at h'
    · intro h
      rcases hω : R ω with _ | ⟨s, n⟩
      · rfl
      · exact absurd hω (h s n)
  have hmeas : ∀ s, MeasurableSet (R.Out s) := fun s => measurableSet_Out hlaw.1 s
  have hdisj : Pairwise (Function.onFun Disjoint fun s => R.Out s) := by
    intro s s' hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    obtain ⟨n, h1⟩ := h1
    obtain ⟨n', h2⟩ := h2
    rw [h1] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    exact h2.1
  have hU : coins (⋃ s, R.Out s) = 1 := by
    rw [measure_iUnion hdisj hmeas]
    simp_rw [hlaw.2]
    exact PMF.tsum_coe _
  rw [hset, prob_compl_eq_one_sub (MeasurableSet.iUnion hmeas), hU, tsub_self]

/-- **Inequality (4) on the machine.** The scale selection program halts with a scale `U` outside
`(λ, 32 λ)` with probability at most `∑_{i ≤ T} testBound i`. -/
theorem chain_law {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {st : State}
    (hD : CData G ord C Ls wr 0 st) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hMA : MAOrder G ord)
    (hlam : 0 < G.minCut) (hwr : 0 < wr) (hLs : 0 < Ls) (hT : 0 < C.T)
    (hwl : wr ≤ G.minCut) (hTl : 16 * G.minCut ≤ 2 ^ C.T * wr) :
    coins {ω | ∃ Z c, Run w p (chProg C m nv (nDraw Ls)) st ω Z c ∧
        ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)} ≤
      ENNReal.ofReal (∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr Ls i) := by
  classical
  have hV : 1 < Fintype.card (Fin nv) := by simpa using hC.hn
  have hlaw := hasLaw_allTestsR G ord hwr hLs C.T
  set R := allTestsR G ord wr Ls C.T with hR
  set Bad : Finset (TestΩ (Fin m) Ls C.T) := univ.filter fun s =>
    ∃ i ∈ range (C.T + 1), TestErr G.minCut (tstar G ord hV G.minCut wr Ls C.T s) wr i with hBad
  set N : Set (ℕ → Bool) := {ω | R ω = none} with hN
  set A : Set (ℕ → Bool) := ⋃ s ∈ Bad, R.Out s with hA
  have hsub : {ω | ∃ Z c, Run w p (chProg C m nv (nDraw Ls)) st ω Z c ∧
      ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)} ⊆ shift st.pos ⁻¹' (A ∪ N) := by
    rintro ω ⟨Z, c, hrun, hbad⟩
    simp only [Set.mem_preimage, Set.mem_union]
    rcases hRω : R (shift st.pos ω) with _ | ⟨s, n⟩
    · exact Or.inr hRω
    · left
      obtain ⟨Z', c', hrun', -, hbits, hU⟩ := chain_run (p := p) G ord hC hD hRω
      obtain ⟨rfl, -⟩ := Run.unique hrun hrun'
      refine Set.mem_biUnion (x := s) ?_ ⟨n, hRω⟩
      simp only [hBad, Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      by_contra hno
      apply hbad
      rw [hU]
      refine good_of_noErr _ hT hwl hTl fun i hi he => hno ⟨i, mem_range.2 (by omega), ?_⟩
      exact err_transfer G ord hV (by omega) (goodDraws_of_allTestsR G ord hRω _) (hbits i _) hlam
        rfl he
  have hmeasA : MeasurableSet A :=
    Finset.measurableSet_biUnion Bad fun s _ => measurableSet_Out hlaw.1 s
  have hmeasN : MeasurableSet N := by
    have : N = (⋃ s, R.Out s)ᶜ := by
      ext ω
      simp only [hN, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Reader.Out, not_exists]
      constructor
      · intro h s n h'; rw [h] at h'; simp at h'
      · intro h
        rcases hω : R ω with _ | ⟨s, n⟩
        · rfl
        · exact absurd hω (h s n)
    rw [this]
    exact (MeasurableSet.iUnion fun s => measurableSet_Out hlaw.1 s).compl
  have hN0 : coins N = 0 := coins_none G ord hwr hLs C.T
  have herr : ∀ i ∈ range (C.T + 1),
      Ex (testPMF G ord wr Ls C.T)
        (fun s => if TestErr G.minCut (tstar G ord hV G.minCut wr Ls C.T s) wr i then 1 else 0) ≤
      ENNReal.ofReal (testBound G ord G.minCut wr Ls i) := by
    intro i hi
    have hiT : i ≤ C.T := Nat.lt_succ_iff.1 (mem_range.1 hi)
    by_cases hk : 2 ^ i * wr ≤ G.minCut
    · have hfun : (fun s => if TestErr G.minCut (tstar G ord hV G.minCut wr Ls C.T s) wr i
            then (1 : ℝ≥0∞) else 0) =
          fun s => if TestErr G.minCut (testOut (aLo G ord hV wr Ls) s) wr i then 1 else 0 := by
        funext s
        have h' : tstar G ord hV G.minCut wr Ls C.T s i = testOut (aLo G ord hV wr Ls) s i := by
          unfold tstar; rw [ite_eq_left hk]
        simp only [TestErr, h']
        congr
      rw [hfun]
      exact testErr_le hV (hinj := hinj) hloop hsimple hMA hlam hwr hLs.le (aLo G ord hV wr Ls)
        (fun _ _ => le_rfl)
        (fun j s => by simp only [aLo]; linarith [sampMin_nonneg G ord hV (2 ^ j * wr) Ls s]) i hiT
    · have hfun : (fun s => if TestErr G.minCut (tstar G ord hV G.minCut wr Ls C.T s) wr i
            then (1 : ℝ≥0∞) else 0) =
          fun s => if TestErr G.minCut (testOut (aHi G ord hV wr Ls) s) wr i then 1 else 0 := by
        funext s
        have h' : tstar G ord hV G.minCut wr Ls C.T s i = testOut (aHi G ord hV wr Ls) s i := by
          unfold tstar; rw [ite_eq_right hk]
        simp only [TestErr, h']
        congr
      rw [hfun]
      exact testErr_le hV (hinj := hinj) hloop hsimple hMA hlam hwr hLs.le (aHi G ord hV wr Ls)
        (fun j s => by simp only [aHi]; linarith [sampMin_nonneg G ord hV (2 ^ j * wr) Ls s])
        (fun _ _ => le_rfl) i hiT
  calc coins {ω | ∃ Z c, Run w p (chProg C m nv (nDraw Ls)) st ω Z c ∧
        ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)}
      ≤ coins (shift st.pos ⁻¹' (A ∪ N)) := measure_mono hsub
    _ = coins (A ∪ N) := coins_shift st.pos (hmeasA.union hmeasN)
    _ ≤ coins A + coins N := measure_union_le _ _
    _ = coins A := by rw [hN0, add_zero]
    _ ≤ ∑ s ∈ Bad, coins (R.Out s) := measure_biUnion_finset_le _ _
    _ = Ex (testPMF G ord wr Ls C.T) (fun s => if s ∈ Bad then 1 else 0) := by
        rw [ExactMinCut.Probability.Ex, tsum_fintype]
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun s _ => hlaw.2 s
    _ ≤ Ex (testPMF G ord wr Ls C.T) (fun s => ∑ i ∈ range (C.T + 1),
          if TestErr G.minCut (tstar G ord hV G.minCut wr Ls C.T s) wr i then 1 else 0) := by
        refine Ex_mono _ fun s => ?_
        split_ifs with hs
        · simp only [hBad, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          obtain ⟨i, hi, he⟩ := hs
          calc (1 : ℝ≥0∞) = if TestErr G.minCut (tstar G ord hV G.minCut wr Ls C.T s) wr i
                then 1 else 0 := by simp [he]
            _ ≤ _ := single_le_sum (f := fun i => if TestErr G.minCut
                (tstar G ord hV G.minCut wr Ls C.T s) wr i then (1 : ℝ≥0∞) else 0)
                (fun _ _ => zero_le) hi
        · exact zero_le
    _ = ∑ i ∈ range (C.T + 1), Ex (testPMF G ord wr Ls C.T)
          (fun s => if TestErr G.minCut (tstar G ord hV G.minCut wr Ls C.T s) wr i then 1 else 0) :=
        Ex_finsum _ _ _
    _ ≤ ∑ i ∈ range (C.T + 1), ENNReal.ofReal (testBound G ord G.minCut wr Ls i) :=
        sum_le_sum herr
    _ = ENNReal.ofReal (∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr Ls i) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => testBound_nonneg G ord _ _ _ i).symm

end Law

end

end ExactMinCut.Section06.ScaleChain

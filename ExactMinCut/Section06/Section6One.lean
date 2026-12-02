import Mathlib
import ExactMinCut.Section06.Section6Full
import ExactMinCut.Model.Programs.Frames

/-!
# Section 6 as one machine program: scale selection, then the forest stage

`Section6Full.scale_then_law` composes the scale selection `ScaleChain.chProg` with a tail, under a
hypothesis `htail` on *every* normal run of `chProg`. This file discharges that composition for the
concrete tail and proves one exact law.

* **Frames of the chain** (`iterF`, `loopF`, `chainF`): strengthened copies of `ScaleChain`'s
  `iter_run` / `loopC_run` / `chain_run` that also state that word memory at addresses `≥ 2^{w₀}`
  outside the test-bit block `[TB, TB+T+1)` and **all real memory at addresses `≥ 2^{w₀}`** are
  unchanged (the binary search and doubling stages are syntactically real-store free,
  `rmem_frame`).
* **Almost-sure strong Markov** (`seq_law_ae`): the hypothesis of `DepthRun.seq_law` is only
  needed off a null set of bit streams. (Normal runs of `chProg` on which the test reader does not
  stop are not analysed; they form a null set by `coins_none`.)
* **The tail** (`tailP`, `tail_law`): copy the master pair ends back to the low edge array
  (`copyStage`), load the forest stage's registers (`setL`), copy the scale from real register 24
  to real register 10, run `Section6Program.sec6Prog`. Its output law from any state holding the
  inputs is exactly the forest-stage law at that scale (`sec6_law`). Real-register frames via
  `MatulaStep.rregs_frame`.
* **`sec6One_law`**: `oneProg = chProg ; tailP` returns each tree with **exactly** the probability of
  `fullAlg`'s returned tree with the machine's scale law `μ0` (no error term). Combined with
  `Section6Full.fullAlg_cor_6_2_machine`, Corollary 6.2 holds for this program's output law.

**Not chained (inputs of `sec6One_law`).** The MA ordering (`maProg`): the `lo`/`hi` values in
`CData` and the certificate inputs `loF`/`capF` at `LO`/`CP` are inputs, as are the master pair ends,
the real constants of `CData` (`L_s/2`, `w`, the first denominator, the real `1`), the pair table,
the original pairs/capacities and the stored tree `T₀` (e.g. the output of `BoruvkaMSF.msfB`). The
bracket value `w` (least edge of the maximum spanning tree) is not computed on the machine here.
-/

namespace ExactMinCut.Section06.Section6One

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section06
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Probability ExactMinCut.Section06.ScaleProg ExactMinCut.Section06.ScaleChain
open ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section04 ExactMinCut.Section05
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The chain with memory frames -/

section ChainF

variable {w w₀ : ℕ} {p : Program} {ω : ℕ → Bool}
variable {nv m : ℕ} (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)

theorem iterF {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {i : ℕ}
    (hi : i < C.T + 1) {X : State} (h64 : X.regs 64 = i) (hD : CData G ord C Ls wr i X)
    {y : Fin m × Fin (nDraw Ls) → Draw (Fin m)} {n1 : ℕ}
    (hs : testR G ord (thr wr i) Ls (shift X.pos ω) = some (y, n1)) :
    ∃ Y c, Run w p (bodyC C m nv (nDraw Ls)) X ω Y c ∧ Y.regs 64 = i + 1 ∧
      CData G ord C Ls wr (i + 1) Y ∧ Y.pos = X.pos + n1 ∧
      BitOK G (Ls / 2) y (Y.mem (C.TB + i)) ∧
      (∀ x, 2 ^ w₀ ≤ x → x ≠ C.TB + i → Y.mem x = X.mem x) ∧
      (∀ x, 2 ^ w₀ ≤ x → Y.rmem x = X.rmem x) := by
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
    by simp [Z9], ?_, ?_, ?_, ?_, ?_⟩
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

  · intro x hx
    simp only [Z9, Z8, Z7, Z6]
    exact hZrm x hx

/-- **The loop of the chain**, from test `i` on. -/
theorem loopF {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) :
    ∀ r i (X : State), i + r = C.T + 1 → X.regs 64 = i → CData G ord C Ls wr i X →
    ∀ g q, piR (fun j : Fin (C.T + 1) => testR G ord (thr wr j) Ls) (fun _ _ => dNone)
        ((List.finRange (C.T + 1)).drop i) (shift X.pos ω) = some (g, q) →
    ∃ Y c, Run w p (.loop (guardC C) (bodyC C m nv (nDraw Ls))) X ω Y c ∧ Y.pos = X.pos + q ∧
      CData G ord C Ls wr (C.T + 1) Y ∧
      (∀ j (hj : j < C.T + 1), i ≤ j → BitOK G (Ls / 2) (g ⟨j, hj⟩) (Y.mem (C.TB + j))) ∧
      (∀ x, 2 ^ w₀ ≤ x → (x < C.TB + i ∨ C.TB + (C.T + 1) ≤ x) → Y.mem x = X.mem x) ∧
      (∀ x, 2 ^ w₀ ≤ x → Y.rmem x = X.rmem x) := by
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
    exact ⟨X, _, Run.loop_exit he, by simp, hD, fun j hj hij => by omega, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | succ r ih =>
    intro i X hi h64 hD g q hg
    have hiT : i < C.T + 1 := by omega
    rw [drop_finRange hiT] at hg
    obtain ⟨y, n1, g', n2, hy, hg', rfl, rfl⟩ := piR_cons_eq_some hg
    obtain ⟨Y1, c1, r1, h64', hD', hpos1, hbit1, hfr1, hrm1⟩ :=
      iterF (p := p) G ord hC hiT h64 hD hy
    rw [shift_shift, ← hpos1] at hg'
    obtain ⟨Y, c, rl, hpos, hDY, hbits, hfr, hrm⟩ := ih (i + 1) Y1 (by omega) h64' hD' g' n2 hg'
    have he : (guardC C).eval w X = some 1 := by
      simp [guardC, Expr.eval, BinOp.eval, h64, show C.T + 1 < 2 ^ w by have := hC.tb; omega,
        hiT, show ¬ w = 0 by omega]
    have hze := hC.ze
    have hzt := hC.ze_tb
    refine ⟨Y, _, Run.loop_iter he one_ne_zero r1 rl, by rw [hpos, hpos1]; ring, hDY, ?_, ?_, ?_⟩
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
    · intro x hx
      rw [hrm x hx, hrm1 x hx]

theorem chainF {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {st : State}
    (hD : CData G ord C Ls wr 0 st) {s : TestΩ (Fin m) Ls C.T} {n : ℕ}
    (hs : allTestsR G ord wr Ls C.T (shift st.pos ω) = some (s, n)) :
    ∃ Z c, Run w p (chProg C m nv (nDraw Ls)) st ω Z c ∧ Z.pos = st.pos + n ∧
      (∀ i (hi : i < C.T + 1), BitOK G (Ls / 2) (s ⟨i, hi⟩) (Z.mem (C.TB + i))) ∧
      Z.rregs 24 = 2 ^ (bsearch (fun j => decide (Z.mem (C.TB + j) ≠ 0)) 0 C.T + 1) * wr ∧
      (∀ x, 2 ^ w₀ ≤ x → (x < C.TB ∨ C.TB + (C.T + 1) ≤ x) → Z.mem x = st.mem x) ∧
      (∀ x, 2 ^ w₀ ≤ x → Z.rmem x = st.rmem x) := by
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
  obtain ⟨Y1, c1, rl, hpos1, hD1, hbits, hfrY, hrmY⟩ :=
    loopF (p := p) G ord hC (C.T + 1) 0 X0 (by omega) (by simp [X0])
      ⟨hD.r20, hD.r21, hD.r22, hD.r23, hD.ends, hD.lo, hD.hi, hD.one⟩ s n hs0
  -- binary search
  set B1 : State := { Y1 with regs := Function.update Y1.regs 83 0 } with hB1
  have q1 := Run.assign (w := w) (p := p) (ω := ω) (st := Y1) (r := 83) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  set B2 : State := { B1 with regs := Function.update B1.regs 84 C.T } with hB2
  have q2 := Run.assign (w := w) (p := p) (ω := ω) (st := B1) (r := 84) (e := .const C.T)
    (v := C.T) (by simp [Expr.eval, show C.T < 2 ^ w by omega])
  set t : ℕ → Bool := fun j => decide (Y1.mem (C.TB + j) ≠ 0) with ht
  obtain ⟨Y2, c2, rb, hY2, hm2, hrr2, hrm2, hp2⟩ :=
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
  have hZrm : Z.rmem = Y1.rmem := by
    obtain ⟨N, hN⟩ := rd
    rw [rmem_frame N _ _ _ _ _ hN (by simp [dblLoop, Stmt.RStores])]
    simp [D2, D1, hrm2, B2, B1]
  refine ⟨Z, _, r0.seq (rl.seq ((q1.seq (q2.seq rb)).seq (q3.seq (q4.seq rd)))), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpZ]; simp [D2, D1, hp2, B2, B1, hpos1, X0]
  · intro i hi
    rw [hZmem]; exact hbits i hi (Nat.zero_le _)
  · rw [hZ, hZmem]

  · intro x hx hx'
    rw [hZmem, hfrY x hx (by simpa using hx')]
  · intro x hx
    rw [hZrm, hrmY x hx]

end ChainF

/-! ### Strong Markov with an almost-sure hypothesis -/

section AE

open ExactMinCut.Section10.DepthRun

variable {w : ℕ} {p : Program} {β γ : Type}

/-- **Sequential composition, almost surely.** If off a null set of bit streams every normal run of
`s` ends in a state from which `t`'s output law is `κ' (d ·)`, the output law of `s; t` is the law of
`d` bound with `κ'`. -/
theorem seq_law_ae (s t : Stmt) (st : State) (f : State → β) (d : State → γ)
    (κ' : γ → Measure (Option β)) (N : Set (ℕ → Bool)) (hN : coins N = 0)
    (h : ∀ ω, ω ∉ N → ∀ Z c, runS w p s st ω = some (.normal, Z, c) →
      coins.map (outMap w p t Z f) = κ' (d Z)) :
    coins.map (outMap w p (.seq s t) st f) =
      (coins.map (outMap w p s st d)).bind (fun o => o.elim (Measure.dirac none) κ') := by
  rw [seq_law (w := w) (p := p) s t st f id (fun Z => coins.map (outMap w p t Z f))
    (fun _ _ _ _ => rfl)]
  ext B hB
  rw [Measure.bind_apply hB Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hB Measurable.of_discrete.aemeasurable,
    lintegral_map Measurable.of_discrete (measurable_outMap _ _ _),
    lintegral_map Measurable.of_discrete (measurable_outMap _ _ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
  rcases hr : runS w p s st ω with _ | ⟨_ | v, Z, c⟩
  · simp [outMap, hr]
  · rw [outMap_of_normal hr, outMap_of_normal hr]
    simp only [Option.elim_some, id]
    rw [h ω hω Z c hr]
  · simp [outMap, hr]

end AE

/-! ### The tail: restore the graph, load the registers and the scale, run the forest stage -/

section Tail

open ExactMinCut.Section10.DepthRun
open Section09.ProcessProgram (setL setRegs)

variable {w : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] {G : Multigraph (Fin nv) (Fin m)} {ord : Fin nv → ℕ}
variable {mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

/-- The forest stage's parameter registers. -/
def regsP (m nv LO CP CU OUT t : ℕ) : List (ℕ × ℕ) :=
  [(31, m), (32, LO), (33, CP), (34, CU), (36, nv - 1), (41, OUT), (42, t)]

/-- **The tail.** Copy the master pair ends back to the low edge array, load the forest stage's
registers, copy the scale (real register `24`) into real register `10`, run `sec6Prog`. -/
def tailP (ZE m nv LO CP CU OUT t K P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP : ℕ) : Stmt :=
  .seq (Section10.DepthInterface.copyStage (m + m) ZE 0)
    (.seq (setL (regsP m nv LO CP CU OUT t))
      (.seq (.rassign 10 (.reg 24))
        (Section6Program.sec6Prog nv m K P ZU A T PT OUT Ev t mo a0 Q TR B RO WS PR CAP)))

lemma copyStage_noRA (N Q D : ℕ) :
    ¬ Model.Programs.MatulaStep.RAssigns 24 (Section10.DepthInterface.copyStage N Q D) := by
  simp [Section10.DepthInterface.copyStage, Section10.DepthProgram.copyProg,
    Section10.DepthProgram.copyBody, Model.Programs.MatulaStep.RAssigns]

lemma setL_noRA (r : ℕ) : ∀ l : List (ℕ × ℕ), ¬ Model.Programs.MatulaStep.RAssigns r (setL l)
  | [] => by simp [setL, Model.Programs.MatulaStep.RAssigns]
  | x :: l => by
    simp only [setL, Model.Programs.MatulaStep.RAssigns, false_or]
    exact setL_noRA r l

/-- **The tail's exact law.** From any state holding the master pair ends, the certificate inputs,
the pair table, the original pairs and capacities, the stored tree and the scale `U` in real
register `24`, the tail returns each tree with the forest-stage probability at scale `U`. -/
theorem tail_law (hw : 2 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    (hV : 1 < Fintype.card (Fin nv)) (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    {ZE LO CP CU OUT t K P ZU A T PT Ev Q TR B RO WS PR CAP : ℕ} {U : ℝ} (hU : 0 < U)
    (a0 : Fin mo) (T₀ : Finset (Fin mo)) {Zs : State}
    (hends : ∀ e : Fin m, Zs.mem (ZE + (e + e)) = (G.ends e).1 ∧
      Zs.mem (ZE + (e + e) + 1) = (G.ends e).2)
    (hZE : m + m ≤ ZE) (hZEw : ZE + (m + m) < 2 ^ w)
    (hlos : ∀ k < m, Zs.rmem (LO + k) = ForestProgram.loF G ord k)
    (hcps : ∀ k < m, Zs.rmem (CP + k) = ForestProgram.capF G k)
    (h24 : Zs.rregs 24 = U)
    (htab : BaseProgram.Tab PT m Zs.mem)
    (hprs : ∀ k (h : k < mo), Zs.mem (PR + k) = (pair ⟨k, h⟩ : ℕ))
    (hcaps : ∀ k (h : k < mo), Zs.rmem (CAP + k) = c ⟨k, h⟩)
    (hT0 : ∀ a : Fin mo, Zs.mem (Q + a) = 1 ↔ a ∈ T₀)
    (hPR2 : m + m ≤ PR) (hQ2 : m + m ≤ Q)
    (hb : CU + Fintype.card (Fin m) + 1 < 2 ^ w) (hLO : LO + Fintype.card (Fin m) ≤ CU)
    (hCP : CP + Fintype.card (Fin m) ≤ CU) (hVw : Fintype.card (Fin nv) < 2 ^ w)
    (hO : OUT + t < 2 ^ w) (hLay : Section08.UnionFind.LayoutU w nv m K P ZU A T) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + t ≤ Ev) (hET : Ev + 2 * t ≤ T)
    (hbE : Ev + 2 * t + 2 < 2 ^ w)
    (hPRo : PR + mo ≤ OUT) (hQo : Q + mo ≤ OUT) (hCAPo : CAP + mo ≤ CU)
    (hQT : Q + mo ≤ TR) (hnw : nv < 2 ^ w)
    (hbA : A + K * m + m + 1 < 2 ^ w) (hLw : K + 1 < 2 ^ w)
    (hLB : K ≤ 2 ^ B) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A + K * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w) :
    coins.map (outMap w p (tailP ZE m nv LO CP CU OUT t K P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP)
        Zs (BaseTreeProgram.outTree mo TR)) =
      Section6Program.optLaw ((lawAt G K (certPMF hinj hloop hsimple hV hU) t).bind
        (BaseFull.condTree G K hc hsurj T₀)) := by
  have hw4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hw1 : 1 < 2 ^ w := by omega
  have hcm : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hcv : Fintype.card (Fin nv) = nv := Fintype.card_fin nv
  obtain ⟨S1, c1, hr1, hcp1, hfr1, -, hrm1, -⟩ :=
    Section10.DepthInterface.copyStage_run (p := p) (N := m + m) (Q := ZE) (D := 0) hw1
      (Or.inr (by omega)) (by omega) hZEw Zs
  have hsmall : ∀ x ∈ regsP m nv LO CP CU OUT t, x.2 < 2 ^ w := by
    intro x hx
    simp only [regsP, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  obtain ⟨S2, c2, hr2, hm2, hreg2, hrm2, -⟩ := Section6Program.setL_run (p := p) _ S1 hsmall
  have h24a : S1.rregs 24 = Zs.rregs 24 := by
    obtain ⟨n, hn⟩ := exec_of_runS (hr1 (fun _ => false))
    exact Model.Programs.MatulaStep.rregs_frame 24 n _ _ _ _ _ hn (copyStage_noRA _ _ _)
  have h24b : S2.rregs 24 = S1.rregs 24 := by
    obtain ⟨n, hn⟩ := exec_of_runS (hr2 (fun _ => false))
    exact Model.Programs.MatulaStep.rregs_frame 24 n _ _ _ _ _ hn (setL_noRA 24 _)
  set S3 : State := { S2 with rregs := Function.update S2.rregs 10 (S2.rregs 24) } with hS3
  have hr3 : ∀ ω, runS w p (.rassign 10 (.reg 24)) S2 ω =
      some (.normal, S3, (RExpr.reg 24).size + 1) := fun ω =>
    runS_of_exec (Run.rassign (w := w) (p := p) (ω := ω) (st := S2) (r := 10) (e := .reg 24)
      (v := S2.rregs 24) (by simp [RExpr.eval])).choose_spec
  have hmem : S3.mem = S1.mem := hm2
  have hrmem : S3.rmem = Zs.rmem := by rw [show S3.rmem = S2.rmem from rfl, hrm2, hrm1]
  have hreg : ∀ r v, (r, v) ∈ regsP m nv LO CP CU OUT t → S3.regs r = v := by
    intro r v hrv
    rw [show S3.regs = S2.regs from rfl, hreg2]
    simp only [regsP, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hrv
    rcases hrv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> simp [setRegs, regsP]
  have hU10 : S3.rregs 10 = U := by simp [S3, h24b, h24a, h24]
  have hin : ForestProgram.ProcIn G ord LO CP CU OUT t U S3 := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, hU10, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [hcm]; exact hreg 31 m (by simp [regsP])
    · exact hreg 32 LO (by simp [regsP])
    · exact hreg 33 CP (by simp [regsP])
    · exact hreg 34 CU (by simp [regsP])
    · intro k hk; rw [hrmem]; exact hlos k (by omega)
    · intro k hk; rw [hrmem]; exact hcps k (by omega)
    · rw [hcv]; exact hreg 36 (nv - 1) (by simp [regsP])
    · exact hreg 41 OUT (by simp [regsP])
    · exact hreg 42 t (by simp [regsP])
  have hlow : ∀ a, m + m ≤ a → S3.mem a = Zs.mem a := by
    intro a ha; rw [hmem]; exact hfr1 a (Or.inr (by omega))
  have hE : Model.Programs.EdgesIn G S3.mem := by
    intro j
    have hj := j.isLt
    rw [hmem]
    refine ⟨?_, ?_⟩
    · have := hcp1 (2 * j) (by omega)
      rw [zero_add] at this
      rw [this, two_mul]; exact (hends j).1
    · have := hcp1 (2 * j + 1) (by omega)
      rw [zero_add] at this
      rw [this, show ZE + (2 * (j : ℕ) + 1) = ZE + (j + j) + 1 by ring]; exact (hends j).2
  have htab3 : BaseProgram.Tab PT m S3.mem := by
    intro j h; rw [hlow _ (by omega)]; exact htab j h
  have hprs3 : ∀ k (h : k < mo), S3.mem (PR + k) = (pair ⟨k, h⟩ : ℕ) := by
    intro k h; rw [hlow _ (by omega)]; exact hprs k h
  have hcaps3 : ∀ k (h : k < mo), S3.rmem (CAP + k) = c ⟨k, h⟩ := by
    intro k h; rw [hrmem]; exact hcaps k h
  have hT03 : ∀ a : Fin mo, S3.mem (Q + a) = 1 ↔ a ∈ T₀ := by
    intro a; rw [hlow _ (by omega)]; exact hT0 a
  rw [tailP, outMap_seq_det hr1, outMap_seq_det hr2, outMap_seq_det hr3]
  refine Section6Program.outMap_law_eq _ _ _ _ fun Tt => ?_
  exact Section6Program.sec6_law (p := p) hw hinj hloop hsimple hV hc hsurj hU a0 T₀ hin hb hLO
    hCP hVw hO hLay h2m hPO hOE hET hbE hE htab3 hprs3 hcaps3 hT03 hPRo hQo hCAPo hQT hnw hbA hLw
    hLB hB1 hBw hWS hPR hCAP hA hRO hTR Tt

end Tail

/-! ### Scale selection, then the forest stage: one program, one exact law -/

section Main

open ExactMinCut.Section10.DepthRun ExactMinCut.Section06.Section6Full

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)
variable {mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

/-- **The program**: scale selection (`chProg`), then the tail (restore, load, `sec6Prog`). -/
def oneProg (C : CPar) (m nv M LO CP CU OUT t K P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP : ℕ) :
    Stmt :=
  .seq (chProg C m nv M) (tailP C.ZE m nv LO CP CU OUT t K P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP)

/-- **Section 6 from the scale selection on: one program, one exact law.** From a state holding
the scale-selection data (`CData`) and, at addresses `≥ 2^{w₀}` above the test bits, the
certificate inputs, the pair table, the original pairs and capacities and the stored tree `T₀`,
the program `oneProg` returns each tree with **exactly** the probability of `fullAlg`'s returned
tree, with the machine's own scale law `μ0`. No error term. -/
theorem sec6One_law {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {st : State}
    (hD : CData G ord C Ls wr 0 st) (hwr : 0 < wr) (hLs : 0 < Ls) (hw : 2 ≤ w)
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) (hV : 1 < Fintype.card (Fin nv)) (L : ℕ)
    (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    {LO CP CU OUT P ZU A T PT Ev Q TR B RO WS PR CAP : ℕ} (a0 : Fin mo) (T₀ : Finset (Fin mo))
    (hlos : ∀ k < m, st.rmem (LO + k) = ForestProgram.loF G ord k) (hLOh : 2 ^ w₀ ≤ LO)
    (hcps : ∀ k < m, st.rmem (CP + k) = ForestProgram.capF G k) (hCPh : 2 ^ w₀ ≤ CP)
    (htab : BaseProgram.Tab PT m st.mem) (hPTh : C.TB + (C.T + 1) ≤ PT)
    (hprs : ∀ k (h : k < mo), st.mem (PR + k) = (pair ⟨k, h⟩ : ℕ)) (hPRh : C.TB + (C.T + 1) ≤ PR)
    (hcaps : ∀ k (h : k < mo), st.rmem (CAP + k) = c ⟨k, h⟩) (hCAPh : 2 ^ w₀ ≤ CAP)
    (hT0 : ∀ a : Fin mo, st.mem (Q + a) = 1 ↔ a ∈ T₀) (hQh : C.TB + (C.T + 1) ≤ Q)
    (hZE : m + m ≤ C.ZE)
    (hb : CU + Fintype.card (Fin m) + 1 < 2 ^ w) (hLO : LO + Fintype.card (Fin m) ≤ CU)
    (hCP : CP + Fintype.card (Fin m) ≤ CU) (hVw : Fintype.card (Fin nv) < 2 ^ w)
    (hO : OUT + (Fintype.card (Fin nv) - 1) * L < 2 ^ w)
    (hLay : Section08.UnionFind.LayoutU w nv m L P ZU A T) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + (Fintype.card (Fin nv) - 1) * L ≤ Ev)
    (hET : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) ≤ T)
    (hbE : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) + 2 < 2 ^ w)
    (hPRo : PR + mo ≤ OUT) (hQo : Q + mo ≤ OUT) (hCAPo : CAP + mo ≤ CU)
    (hQT : Q + mo ≤ TR) (hnw : nv < 2 ^ w)
    (hbA : A + L * m + m + 1 < 2 ^ w) (hLw : L + 1 < 2 ^ w)
    (hLB : L ≤ 2 ^ B) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A + L * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w) :
    coins.map (outMap w p (oneProg C m nv (nDraw Ls) LO CP CU OUT
        ((Fintype.card (Fin nv) - 1) * L) L P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP) st
        (BaseTreeProgram.outTree mo TR)) =
      Section6Program.optLaw
        ((fullAlg G L hinj hloop hsimple hV (μ0 (m := m) (nv := nv) w p C Ls st) (UofM wr)
          (UofM_pos hwr) hc hsurj).map (treeAlg G L T₀)) := by
  have := Section6Program.coins_prob
  have hze := hC.ze
  have hzt := hC.ze_tb
  have htb := hC.tb
  set t := (Fintype.card (Fin nv) - 1) * L with ht
  set κ : ℕ → PMF (Finset (Fin mo)) := fun b =>
    (lawAt G L (certPMF hinj hloop hsimple hV (UofM_pos hwr b)) t).bind
      (BaseFull.condTree G L hc hsurj T₀) with hκ
  have hseq := seq_law_ae (w := w) (p := p) (chProg C m nv (nDraw Ls))
    (tailP C.ZE m nv LO CP CU OUT t L P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP) st
    (BaseTreeProgram.outTree mo TR) (decB C) (fun b => Section6Program.optLaw (κ b))
    (shift st.pos ⁻¹' {ω | allTestsR G ord wr Ls C.T ω = none})
    (by rw [coins_shift st.pos (measurableSet_readerNone G ord hwr hLs C.T)]
        exact coins_none G ord hwr hLs C.T) (by
      intro ω hω Z c' hr
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
      obtain ⟨⟨s, n⟩, hs⟩ := Option.ne_none_iff_exists'.1 hω
      obtain ⟨Z', c'', ⟨N, hN⟩, -, -, hU24, hfrm, hfrr⟩ :=
        chainF (p := p) (ω := ω) G ord hC hD hs
      have hr' := runS_of_exec hN
      rw [hr] at hr'
      simp only [Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨-, rfl, -⟩ := hr'
      have h24 : Z.rregs 24 = UofM wr (decB C Z) := by rw [hU24]; rfl
      refine tail_law (p := p) hw hinj hloop hsimple hV hc hsurj (UofM_pos hwr (decB C Z)) a0 T₀
        ?_ hZE (by omega) ?_ ?_ h24 ?_ ?_ ?_ ?_ (by omega) (by omega) hb hLO hCP hVw hO hLay h2m
        hPO hOE hET hbE hPRo hQo hCAPo hQT hnw hbA hLw hLB hB1 hBw hWS hPR hCAP hA hRO hTR
      · intro e
        have he := e.isLt
        rw [hfrm _ (by omega) (Or.inl (by omega)), hfrm _ (by omega) (Or.inl (by omega))]
        exact hD.ends e
      · intro k hk; rw [hfrr _ (by omega)]; exact hlos k hk
      · intro k hk; rw [hfrr _ (by omega)]; exact hcps k hk
      · intro j h; rw [hfrm _ (by omega) (Or.inr (by omega))]; exact htab j h
      · intro k h; rw [hfrm _ (by omega) (Or.inr (by omega))]; exact hprs k h
      · intro k h; rw [hfrr _ (by omega)]; exact hcaps k h
      · intro a; rw [hfrm _ (by omega) (Or.inr (by omega))]; exact hT0 a)
  have hνS : coins.map (outMap w p (chProg C m nv (nDraw Ls)) st (decB C)) =
      Section6Program.optLaw (μ0 (m := m) (nv := nv) w p C Ls st) :=
    νS_eq (p := p) G ord hC hD hwr hLs
  have hfull : (fullAlg G L hinj hloop hsimple hV (μ0 (m := m) (nv := nv) w p C Ls st) (UofM wr)
      (UofM_pos hwr) hc hsurj).map (treeAlg G L T₀) = (μ0 (m := m) (nv := nv) w p C Ls st).bind κ := by
    rw [BaseFull.fullAlg_tree]
    unfold joint
    rw [PMF.bind_bind]
    congr 1
    funext b
    rw [PMF.bind_map]
    rfl
  refine Section6Program.option_measure_eq fun Tt => ?_
  rw [Section6Program.optLaw_some, hfull]
  simp only [oneProg]
  rw [hseq, hνS, Section6Program.bind_optLaw_some]

end Main

end

end ExactMinCut.Section06.Section6One

import Mathlib
import ExactMinCut.Section06.Section6One

/-!
# The scale selection without real division

`ScaleChain.chProg` reads two real constants that the machine cannot produce: `L_s/2` (real
register `20`) and the first denominator `denom (thr w 0) L_s = w·M/L_s` (real register `22`).
The model has only `0`, copy, `+`, `−` and comparisons on reals.

**The fix (no change to the verified chain).** Take `L_s = 2h` for a word `h ≥ 1` (so
`M = nDraw L_s = 2h + 1`) and run the *unchanged* chain on the scaled multigraph `G' = L_s·G`
(capacities multiplied by `L_s`) with bracket `w' = L_s·w`:

* `L_s/2 = h·1` — `h` repeated additions of the real `1`;
* `w' = (2h)·w` — repeated additions of `w`;
* the first denominator of `G'` is `w'·M/L_s = M·w` — repeated additions of `w`;
* `ℓ(G') = L_s·ℓ(G)` and `h(G') = L_s·h(G)` (`lo_scale`, `hi_scale`) — repeated additions in place.

Scaling is invisible to the tests: the per-draw probability `L_s c'_{k'}(e)/(k'M)` of `G'` at
`k' = L_s k` equals that of `G` at `k` (`sampler_scale`), so the test law is **exactly**
`testPMF G ord w L_s` (`testPMF_scale`); test graphs depend only on the ends, so the bits are the
same (`BitOK` is literally the same predicate); `λ(G') = L_s·λ(G)` (`minCut_scale`) and the error
bounds agree (`testBound_scale`). A final pass recomputes `U = 2^{b+1}·w` from the stored bits.

**Statements** (namespace `ExactMinCut.Section06.ScaleChainW`):
* `testPMF_scale`, `sampler_scale` — the draw law is unchanged (goal 2);
* `chainW_run` — the program `chProgW` (preparation, the chain on `G'`, the final doubling) halts
  after exactly the test reader's bits, its stored bits are `BitOK` for `G`, and real register
  `24` holds `2^{bsearch t 0 T + 1}·w`;
* `chainW_law` — **inequality (4) on the machine**:
  `P[U ∉ (λ, 32λ)] ≤ ∑_{i ≤ T} testBound G ord λ w L_s i`.

Real inputs: the real `1` (`ONEA`), the bracket `w` (real memory `WA`), and `ℓ(G)`, `h(G)` (as
produced by the MA-ordering program, which computes them from the capacities).
-/

namespace ExactMinCut.Section06.ScaleChainW

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section06
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Probability ExactMinCut.Section06.ScaleProg ExactMinCut.Section06.ScaleChain
open ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section04 ExactMinCut.Section05
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The scaled multigraph -/

section Scale

variable {nv m : ℕ}

/-- `G` with every capacity multiplied by `s ≥ 0`. -/
def scaleG (s : ℝ) (hs : 0 ≤ s) (G : Multigraph (Fin nv) (Fin m)) : Multigraph (Fin nv) (Fin m) where
  ends := G.ends
  cap e := s * G.cap e
  cap_nonneg e := mul_nonneg hs (G.cap_nonneg e)

variable {s : ℝ} (hs : 0 ≤ s) (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)

lemma key_scale (i : ℕ) (v : Fin nv) : key (scaleG s hs G) ord i v = s * key G ord i v := by
  unfold key
  rw [mul_sum]
  rfl

lemma lo_scale (e : Fin m) : lo (scaleG s hs G) ord e = s * lo G ord e := by
  unfold lo
  exact key_scale hs G ord _ _

lemma hi_scale (e : Fin m) : hi (scaleG s hs G) ord e = s * hi G ord e := by
  unfold hi
  rw [lo_scale]
  show s * lo G ord e + s * G.cap e = _
  ring

lemma clipped_scale (k : ℝ) (e : Fin m) :
    clipped (scaleG s hs G) ord (s * k) e = s * clipped G ord k e := by
  unfold clipped
  rw [lo_scale, hi_scale, ← mul_min_of_nonneg _ _ hs, ← mul_sub, mul_max_of_nonneg _ _ hs,
    mul_zero]

lemma maOrder_scale (hMA : MAOrder G ord) : MAOrder (scaleG s hs G) ord := by
  intro i v w h1 h2
  rw [key_scale, key_scale]
  exact mul_le_mul_of_nonneg_left (hMA i v w h1 h2) hs

lemma simple_scale (h : Simple G) : Simple (scaleG s hs G) := h

lemma cutCap_scale (S : Finset (Fin nv)) : (scaleG s hs G).cutCap S = s * G.cutCap S := by
  unfold Multigraph.cutCap Multigraph.capOf
  rw [mul_sum]
  rfl

lemma minCut_scale (hV : 1 < Fintype.card (Fin nv)) (hs' : 0 < s) :
    (scaleG s hs G).minCut = s * G.minCut := by
  apply le_antisymm
  · have h1 : (scaleG s hs G).minCut / s ≤ G.minCut := by
      refine G.le_minCut hV fun S hS => ?_
      rw [div_le_iff₀ hs']
      calc (scaleG s hs G).minCut ≤ (scaleG s hs G).cutCap S := (scaleG s hs G).minCut_le hS
        _ = G.cutCap S * s := by rw [cutCap_scale]; ring
    rw [div_le_iff₀ hs'] at h1
    linarith
  · refine (scaleG s hs G).le_minCut hV fun S hS => ?_
    rw [cutCap_scale]
    exact mul_le_mul_of_nonneg_left (G.minCut_le hS) hs

lemma certCap_scale (k : ℝ) :
    (certGraph (scaleG s hs G) ord (s * k)).capOf univ = s * (certGraph G ord k).capOf univ := by
  unfold Multigraph.capOf
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  exact clipped_scale hs G ord k e

lemma lowSum_scale (hs' : 0 < s) (k Ls : ℝ) :
    lowSum (scaleG s hs G) ord (s * k) Ls = lowSum G ord k Ls := by
  unfold lowSum
  rw [certCap_scale, mul_div_mul_left _ _ hs'.ne']

lemma testBound_scale (hs' : 0 < s) (lam w Ls : ℝ) (i : ℕ) :
    testBound (scaleG s hs G) ord (s * lam) (s * w) Ls i = testBound G ord lam w Ls i := by
  unfold testBound
  have e1 : (2 : ℝ) ^ i * (s * w) = s * (2 ^ i * w) := by ring
  have e2 : (16 : ℝ) * (s * lam) = s * (16 * lam) := by ring
  rw [e1, e2, lowSum_scale hs G ord hs']
  simp only [mul_le_mul_iff_of_pos_left hs']

/-- **The draw law is unchanged by scaling** (`L_s c'_{s k}(e)/(s k M) = L_s c_k(e)/(k M)`). -/
lemma sampler_scale (hs' : 0 < s) (k Ls : ℝ) :
    sampler (scaleG s hs G) ord (s * k) Ls = sampler G ord k Ls := by
  funext x
  unfold sampler
  rw [clipped_scale]
  congr 2
  rw [show Ls * (s * clipped G ord k x.1) = s * (Ls * clipped G ord k x.1) by ring,
    show s * k * (nDraw Ls : ℝ) = s * (k * nDraw Ls) by ring, mul_div_mul_left _ _ hs'.ne']

/-- **The test law of `G'` at bracket `s w` is exactly that of `G` at `w`.** -/
theorem testPMF_scale (hs' : 0 < s) (w Ls : ℝ) (T : ℕ) :
    testPMF (scaleG s hs G) ord (s * w) Ls T = testPMF G ord w Ls T := by
  unfold testPMF testMeasure
  congr 2
  funext i
  rw [show (2 : ℝ) ^ (i : ℕ) * (s * w) = s * (2 ^ (i : ℕ) * w) by ring, sampler_scale hs G ord hs']

/-- Test graphs only use the ends, so the bit predicates coincide. -/
lemma bitOK_scale {M : ℕ} (h : ℝ) (sd : Fin m × Fin M → Draw (Fin m)) (b : ℕ) :
    BitOK (scaleG s hs G) h sd b ↔ BitOK G h sd b := Iff.rfl

end Scale

/-! ### Repeated addition on the machine -/

section Mul

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma run_rstore {a : Expr} {e : RExpr} {st : State} {x : ℕ} {v : ℝ}
    (ha : a.eval w st = some x) (he : e.eval w st = some v) :
    Run w p (.rstore a e) st ω
      { st with rmem := Function.update st.rmem x v, touched := st.touch x } (a.size + e.size + 1) :=
  ⟨1, by simp [exec, ha, he]⟩

/-- `while c < N: a := a + x; c := c + 1` (counter in register `103`). -/
def mulLoop (ra rs N : ℕ) : Stmt :=
  .loop (.bin .lt (.reg 103) (.const N))
    (.seq (.rassign ra (.add (.reg ra) (.reg rs))) (.assign 103 (.bin .add (.reg 103) (.const 1))))

lemma mul_loop (hw : 1 ≤ w) {ra rs N : ℕ} (hN : N < 2 ^ w) (hne : ra ≠ rs) (x : ℝ) :
    ∀ d j (X : State) (v : ℝ), N - j = d → j ≤ N → X.regs 103 = j → X.rregs ra = v →
      X.rregs rs = x →
      ∃ Y c, Run w p (mulLoop ra rs N) X ω Y c ∧ Y.rregs ra = v + ((N - j : ℕ) : ℝ) * x ∧
        (∀ r, r ≠ ra → Y.rregs r = X.rregs r) ∧ (∀ r, r ≠ 103 → Y.regs r = X.regs r) ∧
        Y.mem = X.mem ∧ Y.rmem = X.rmem ∧ Y.pos = X.pos := by
  have h1 := pow_pos_one hw
  intro d
  induction d with
  | zero =>
    intro j X v hd hj h103 hra _
    have hjN : j = N := by omega
    have he : (Expr.bin .lt (.reg 103) (.const N)).eval w X = some 0 := by
      simp [Expr.eval, BinOp.eval, h103, hN, hjN]
    refine ⟨X, _, Run.loop_exit he, ?_, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
    rw [hra, hjN, Nat.sub_self]; simp
  | succ d ih =>
    intro j X v hd hj h103 hra hrs
    have hjN : j < N := by omega
    have he : (Expr.bin .lt (.reg 103) (.const N)).eval w X = some 1 := by
      simp [Expr.eval, BinOp.eval, h103, hN, hjN]; all_goals omega
    set X1 : State := { X with rregs := Function.update X.rregs ra (v + x) } with hX1
    have r1 := Run.rassign (w := w) (p := p) (ω := ω) (st := X) (r := ra)
      (e := .add (.reg ra) (.reg rs)) (v := v + x) (by simp [RExpr.eval, hra, hrs])
    set X2 : State := { X1 with regs := Function.update X1.regs 103 (j + 1) } with hX2
    have r2 := Run.assign (w := w) (p := p) (ω := ω) (st := X1) (r := 103)
      (e := .bin .add (.reg 103) (.const 1)) (v := j + 1)
      (by simp [Expr.eval, BinOp.eval, X1, h103, h1, show j + 1 < 2 ^ w by omega])
    obtain ⟨Y, c, rl, hY, hrr, hrg, hm, hrm, hp⟩ := ih (j + 1) X2 (v + x) (by omega) (by omega)
      (by simp [X2]) (by simp [X2, X1])
      (by simp [X2, X1, Function.update_of_ne (Ne.symm hne), hrs])
    refine ⟨Y, _, Run.loop_iter he one_ne_zero (r1.seq r2) rl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hY, show N - j = (N - (j + 1)) + 1 by omega]; push_cast; ring
    · intro r hr; rw [hrr r hr]; simp [X2, X1, Function.update_of_ne hr]
    · intro r hr; rw [hrg r hr]; simp [X2, X1, Function.update_of_ne hr]
    · rw [hm]
    · rw [hrm]
    · rw [hp]

/-- `a := N · x` by repeated addition. -/
def mulP (ra rs N : ℕ) : Stmt :=
  .seq (.rassign ra .zero) (.seq (.assign 103 (.const 0)) (mulLoop ra rs N))

lemma mulP_run (hw : 1 ≤ w) {ra rs N : ℕ} (hN : N < 2 ^ w) (hne : ra ≠ rs) (X : State) :
    ∃ Y c, Run w p (mulP ra rs N) X ω Y c ∧ Y.rregs ra = (N : ℝ) * X.rregs rs ∧
      (∀ r, r ≠ ra → Y.rregs r = X.rregs r) ∧ (∀ r, r ≠ 103 → Y.regs r = X.regs r) ∧
      Y.mem = X.mem ∧ Y.rmem = X.rmem ∧ Y.pos = X.pos := by
  have h1 := pow_pos_one hw
  set X1 : State := { X with rregs := Function.update X.rregs ra 0 } with hX1
  have r1 := Run.rassign (w := w) (p := p) (ω := ω) (st := X) (r := ra) (e := .zero) (v := 0)
    (by simp [RExpr.eval])
  set X2 : State := { X1 with regs := Function.update X1.regs 103 0 } with hX2
  have r2 := Run.assign (w := w) (p := p) (ω := ω) (st := X1) (r := 103) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  obtain ⟨Y, c, rl, hY, hrr, hrg, hm, hrm, hp⟩ := mul_loop (p := p) (ω := ω) hw hN hne
    (X.rregs rs) (N - 0) 0 X2 0 rfl (Nat.zero_le _) (by simp [X2]) (by simp [X2, X1])
    (by simp [X2, X1, Function.update_of_ne (Ne.symm hne)])
  refine ⟨Y, _, r1.seq (r2.seq rl), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hY]; simp
  · intro r hr; rw [hrr r hr]; simp [X2, X1, Function.update_of_ne hr]
  · intro r hr; rw [hrg r hr]; simp [X2, X1, Function.update_of_ne hr]
  · rw [hm]
  · rw [hrm]
  · rw [hp]

/-- One entry of the in-place scaling: `rmem (B+e) := S · rmem (B+e)`, `e := e + 1`. -/
def arrBody (B S : ℕ) : Stmt :=
  .seq (.rassign 101 (.load (.bin .add (.const B) (.reg 100))))
    (.seq (mulP 102 101 S)
      (.seq (.rstore (.bin .add (.const B) (.reg 100)) (.reg 102))
        (.assign 100 (.bin .add (.reg 100) (.const 1)))))

/-- The in-place scaling loop over `e < m` (index in register `100`). -/
def arrLoop (B S m : ℕ) : Stmt := .loop (.bin .lt (.reg 100) (.const m)) (arrBody B S)

/-- Scale the real array `[B, B + m)` in place by the word `S`. -/
def arrP (B S m : ℕ) : Stmt := .seq (.assign 100 (.const 0)) (arrLoop B S m)

lemma arr_loop (hw : 1 ≤ w) {B S m : ℕ} (hB : B + m < 2 ^ w) (hS : S < 2 ^ w) :
    ∀ d e (X : State), m - e = d → e ≤ m → X.regs 100 = e →
      ∃ Y c, Run w p (arrLoop B S m) X ω Y c ∧
        (∀ a, Y.rmem a = if B + e ≤ a ∧ a < B + m then (S : ℝ) * X.rmem a else X.rmem a) ∧
        Y.mem = X.mem ∧ Y.pos = X.pos ∧ (∀ r, r ≠ 100 → r ≠ 103 → Y.regs r = X.regs r) ∧
        (∀ r, r ≠ 101 → r ≠ 102 → Y.rregs r = X.rregs r) := by
  have h1 := pow_pos_one hw
  intro d
  induction d with
  | zero =>
    intro e X hd he h100
    have hem : e = m := by omega
    have hg : (Expr.bin .lt (.reg 100) (.const m)).eval w X = some 0 := by
      simp [Expr.eval, BinOp.eval, h100, show m < 2 ^ w by omega, hem]
    refine ⟨X, _, Run.loop_exit hg, fun a => ?_, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    rw [hem]; split_ifs with h
    · omega
    · rfl
  | succ d ih =>
    intro e X hd he h100
    have hem : e < m := by omega
    have hg : (Expr.bin .lt (.reg 100) (.const m)).eval w X = some 1 := by
      simp [Expr.eval, BinOp.eval, h100, show m < 2 ^ w by omega, hem]; all_goals omega
    set X1 : State := { X with rregs := Function.update X.rregs 101 (X.rmem (B + e)) } with hX1
    have r1 := Run.rassign (w := w) (p := p) (ω := ω) (st := X) (r := 101)
      (e := .load (.bin .add (.const B) (.reg 100))) (v := X.rmem (B + e))
      (by simp [RExpr.eval, Expr.eval, BinOp.eval, h100, show B < 2 ^ w by omega,
        show B + e < 2 ^ w by omega])
    obtain ⟨Y1, c1, rm, hY1, hrr1, hrg1, hm1, hrm1, hp1⟩ :=
      mulP_run (p := p) (ω := ω) hw (ra := 102) (rs := 101) hS (by norm_num) X1
    have h100' : Y1.regs 100 = e := by rw [hrg1 100 (by norm_num)]; simp [X1, h100]
    set X3 : State :=
      { Y1 with
        rmem := Function.update Y1.rmem (B + e) ((S : ℝ) * X.rmem (B + e))
        touched := Y1.touch (B + e) } with hX3
    have r3 := run_rstore (w := w) (p := p) (ω := ω) (st := Y1)
      (a := .bin .add (.const B) (.reg 100)) (e := .reg 102) (x := B + e)
      (v := (S : ℝ) * X.rmem (B + e))
      (by simp [Expr.eval, BinOp.eval, h100', show B < 2 ^ w by omega,
        show B + e < 2 ^ w by omega])
      (by simp [RExpr.eval, hY1, X1])
    set X4 : State := { X3 with regs := Function.update X3.regs 100 (e + 1) } with hX4
    have r4 := Run.assign (w := w) (p := p) (ω := ω) (st := X3) (r := 100)
      (e := .bin .add (.reg 100) (.const 1)) (v := e + 1)
      (by simp [Expr.eval, BinOp.eval, X3, h100', h1, show e + 1 < 2 ^ w by omega])
    obtain ⟨Y, c, rl, hY, hm, hp, hrg, hrr⟩ := ih (e + 1) X4 (by omega) (by omega) (by simp [X4])
    refine ⟨Y, _, Run.loop_iter hg one_ne_zero (r1.seq (rm.seq (r3.seq r4))) rl, fun a => ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [hY a]
      have hX4r : X4.rmem = Function.update X.rmem (B + e) ((S : ℝ) * X.rmem (B + e)) := by
        simp [X4, X3, hrm1, X1]
      rw [hX4r]
      by_cases ha : a = B + e
      · subst ha
        simp only [Function.update_self]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [Function.update_of_ne ha]
        by_cases hc : B + e ≤ a ∧ a < B + m
        · rw [ite_eq_left (by omega), ite_eq_left hc]
        · rw [ite_eq_right (by omega), ite_eq_right hc]
    · rw [hm]; simp [X4, X3, hm1, X1]
    · rw [hp]; simp [X4, X3, hp1, X1]
    · intro r hr1 hr2
      rw [hrg r hr1 hr2]
      simp only [X4, X3, Function.update_of_ne hr1]
      rw [hrg1 r hr2]
    · intro r hr1 hr2
      rw [hrr r hr1 hr2]
      simp only [X4, X3]
      rw [hrr1 r hr2]; simp [X1, Function.update_of_ne hr1]

lemma arrP_run (hw : 1 ≤ w) {B S m : ℕ} (hB : B + m < 2 ^ w) (hS : S < 2 ^ w) (X : State) :
    ∃ Y c, Run w p (arrP B S m) X ω Y c ∧
      (∀ a, Y.rmem a = if B ≤ a ∧ a < B + m then (S : ℝ) * X.rmem a else X.rmem a) ∧
      Y.mem = X.mem ∧ Y.pos = X.pos ∧ (∀ r, r ≠ 101 → r ≠ 102 → Y.rregs r = X.rregs r) := by
  have h1 := pow_pos_one hw
  set X1 : State := { X with regs := Function.update X.regs 100 0 } with hX1
  have r1 := Run.assign (w := w) (p := p) (ω := ω) (st := X) (r := 100) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  obtain ⟨Y, c, rl, hY, hm, hp, -, hrr⟩ :=
    arr_loop (p := p) (ω := ω) hw hB hS (m - 0) 0 X1 rfl (Nat.zero_le _) (by simp [X1])
  refine ⟨Y, _, r1.seq rl, fun a => ?_, by rw [hm], by rw [hp], fun r h1 h2 => by
    rw [hrr r h1 h2]⟩
  rw [hY a]; simp [X1]

end Mul

/-! ### The preparation and the final doubling -/

section Prep

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Preparation:** scale `ℓ` and `h` in place by `2h`; `r20 := h·1`; `r23, r21 := (2h)·w`;
`r22 := (2h+1)·w`. Only additions of reals already in memory. -/
def prepW (C : CPar) (m h WA : ℕ) : Stmt :=
  .seq (arrP C.LOB (2 * h) m) (.seq (arrP C.HIB (2 * h) m)
    (.seq (.rassign 104 (.load (.const C.ONEA))) (.seq (mulP 20 104 h)
      (.seq (.rassign 105 (.load (.const WA))) (.seq (mulP 23 105 (2 * h))
        (.seq (.rassign 21 (.reg 23)) (mulP 22 105 (2 * h + 1))))))))

/-- The preparation's layout. -/
structure WLay (w : ℕ) (C : CPar) (m h WA : ℕ) : Prop where
  hw : 1 ≤ w
  hlo : C.LOB + m < 2 ^ w
  hhi : C.HIB + m < 2 ^ w
  hh : 2 * h + 1 < 2 ^ w
  disj : C.LOB + m ≤ C.HIB ∨ C.HIB + m ≤ C.LOB
  one_lo : C.ONEA < C.LOB ∨ C.LOB + m ≤ C.ONEA
  one_hi : C.ONEA < C.HIB ∨ C.HIB + m ≤ C.ONEA
  wa_lo : WA < C.LOB ∨ C.LOB + m ≤ WA
  wa_hi : WA < C.HIB ∨ C.HIB + m ≤ WA
  one_w : C.ONEA < 2 ^ w
  wa_w : WA < 2 ^ w

lemma noFlip_mulP (ra rs N : ℕ) : NoFlip (mulP ra rs N) := by
  simp [NoFlip, mulP, mulLoop]

lemma noFlip_prepW (C : CPar) (m h WA : ℕ) : NoFlip (prepW C m h WA) := by
  simp [NoFlip, prepW, arrP, arrLoop, arrBody, mulP, mulLoop]

theorem prep_run {C : CPar} {m h WA : ℕ} (hL : WLay w C m h WA) (st : State) :
    ∃ S c, Run w p (prepW C m h WA) st ω S c ∧ S.mem = st.mem ∧ S.pos = st.pos ∧
      S.rregs 20 = (h : ℝ) * st.rmem C.ONEA ∧
      S.rregs 21 = ((2 * h : ℕ) : ℝ) * st.rmem WA ∧
      S.rregs 22 = ((2 * h + 1 : ℕ) : ℝ) * st.rmem WA ∧
      S.rregs 23 = ((2 * h : ℕ) : ℝ) * st.rmem WA ∧
      (∀ e, e < m → S.rmem (C.LOB + e) = ((2 * h : ℕ) : ℝ) * st.rmem (C.LOB + e)) ∧
      (∀ e, e < m → S.rmem (C.HIB + e) = ((2 * h : ℕ) : ℝ) * st.rmem (C.HIB + e)) ∧
      S.rmem C.ONEA = st.rmem C.ONEA ∧ S.rmem WA = st.rmem WA := by
  have hw := hL.hw
  have hdisj := hL.disj
  have h1lo := hL.one_lo
  have h1hi := hL.one_hi
  have hwlo := hL.wa_lo
  have hwhi := hL.wa_hi
  obtain ⟨A1, c1, r1, hA1, hm1, hp1, -⟩ :=
    arrP_run (p := p) (ω := ω) hw (B := C.LOB) (S := 2 * h) (m := m) hL.hlo (by have := hL.hh; omega) st
  obtain ⟨A2, c2, r2, hA2, hm2, hp2, -⟩ :=
    arrP_run (p := p) (ω := ω) hw (B := C.HIB) (S := 2 * h) (m := m) hL.hhi (by have := hL.hh; omega) A1
  have hA : ∀ a, (a < C.LOB ∨ C.LOB + m ≤ a) → (a < C.HIB ∨ C.HIB + m ≤ a) →
      A2.rmem a = st.rmem a := by
    intro a ha hb
    rw [hA2, ite_eq_right (by omega), hA1, ite_eq_right (by omega)]
  have hone : A2.rmem C.ONEA = st.rmem C.ONEA := hA _ h1lo h1hi
  have hwa : A2.rmem WA = st.rmem WA := hA _ hwlo hwhi
  set X3 : State := { A2 with rregs := Function.update A2.rregs 104 (st.rmem C.ONEA) } with hX3
  have r3 := Run.rassign (w := w) (p := p) (ω := ω) (st := A2) (r := 104)
    (e := .load (.const C.ONEA)) (v := st.rmem C.ONEA)
    (by simp [RExpr.eval, Expr.eval, hL.one_w, hone])
  obtain ⟨Y4, c4, r4, hY4, hrr4, -, hm4, hrm4, hp4⟩ :=
    mulP_run (p := p) (ω := ω) hw (ra := 20) (rs := 104) (N := h) (by have := hL.hh; omega)
      (by norm_num) X3
  set X5 : State := { Y4 with rregs := Function.update Y4.rregs 105 (st.rmem WA) } with hX5
  have r5 := Run.rassign (w := w) (p := p) (ω := ω) (st := Y4) (r := 105)
    (e := .load (.const WA)) (v := st.rmem WA)
    (by simp [RExpr.eval, Expr.eval, hL.wa_w, hrm4, X3, hwa])
  obtain ⟨Y6, c6, r6, hY6, hrr6, -, hm6, hrm6, hp6⟩ :=
    mulP_run (p := p) (ω := ω) hw (ra := 23) (rs := 105) (N := 2 * h) (by have := hL.hh; omega)
      (by norm_num) X5
  set X7 : State := { Y6 with rregs := Function.update Y6.rregs 21 (Y6.rregs 23) } with hX7
  have r7 := Run.rassign (w := w) (p := p) (ω := ω) (st := Y6) (r := 21) (e := .reg 23)
    (v := Y6.rregs 23) (by simp [RExpr.eval])
  obtain ⟨Y8, c8, r8, hY8, hrr8, -, hm8, hrm8, hp8⟩ :=
    mulP_run (p := p) (ω := ω) hw (ra := 22) (rs := 105) (N := 2 * h + 1) hL.hh (by norm_num) X7
  have v105 : X7.rregs 105 = st.rmem WA := by
    simp only [X7, Function.update_of_ne (show (105 : ℕ) ≠ 21 by norm_num)]
    rw [hrr6 105 (by norm_num)]; simp [X5]
  have v23 : Y6.rregs 23 = ((2 * h : ℕ) : ℝ) * st.rmem WA := by rw [hY6]; simp [X5]
  have v20 : Y4.rregs 20 = (h : ℝ) * st.rmem C.ONEA := by rw [hY4]; simp [X3]
  have hrm : Y8.rmem = A2.rmem := by
    rw [hrm8]; simp only [X7]; rw [hrm6]; simp only [X5]; rw [hrm4]
  refine ⟨Y8, _, r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq r8)))))), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm8]; simp only [X7]; rw [hm6]; simp only [X5]; rw [hm4]; simp [X3, hm2, hm1]
  · rw [hp8]; simp only [X7]; rw [hp6]; simp only [X5]; rw [hp4]; simp [X3, hp2, hp1]
  · rw [hrr8 20 (by norm_num)]
    simp only [X7, Function.update_of_ne (show (20 : ℕ) ≠ 21 by norm_num)]
    rw [hrr6 20 (by norm_num)]
    simp only [X5, Function.update_of_ne (show (20 : ℕ) ≠ 105 by norm_num)]
    exact v20
  · rw [hrr8 21 (by norm_num)]; simp [X7, v23]
  · rw [hY8, v105]
  · rw [hrr8 23 (by norm_num)]
    simp only [X7, Function.update_of_ne (show (23 : ℕ) ≠ 21 by norm_num)]
    exact v23
  · intro e he
    rw [hrm, hA2, ite_eq_right (by omega), hA1, ite_eq_left (by omega)]
  · intro e he
    rw [hrm, hA2, ite_eq_left (by omega), hA1, ite_eq_right (by omega)]
  · rw [hrm, hone]
  · rw [hrm, hwa]

/-- **The final doubling:** `r23 := w` (from real memory `WA`), the binary search over the stored
bits, `U := 2^{b+1}·w`. -/
def postW (C : CPar) (WA : ℕ) : Stmt := .seq (.rassign 23 (.load (.const WA))) (.seq (bsP C.TB C.T) dblP)

theorem post_run (hw : 1 ≤ w) {C : CPar} {WA : ℕ} (h2 : 2 < 2 ^ w) (hTT : C.T + C.T + 1 < 2 ^ w)
    (hTB : C.TB + C.T + 1 < 2 ^ w) (hWA : WA < 2 ^ w) (Y : State) :
    ∃ Z c, Run w p (postW C WA) Y ω Z c ∧
      Z.rregs 24 = 2 ^ (bsearch (fun j => decide (Y.mem (C.TB + j) ≠ 0)) 0 C.T + 1) * Y.rmem WA ∧
      Z.mem = Y.mem ∧ Z.pos = Y.pos := by
  have h1 := pow_pos_one hw
  set Y0 : State := { Y with rregs := Function.update Y.rregs 23 (Y.rmem WA) } with hY0
  have q0 := Run.rassign (w := w) (p := p) (ω := ω) (st := Y) (r := 23)
    (e := .load (.const WA)) (v := Y.rmem WA) (by simp [RExpr.eval, Expr.eval, hWA])
  set B1 : State := { Y0 with regs := Function.update Y0.regs 83 0 } with hB1
  have q1 := Run.assign (w := w) (p := p) (ω := ω) (st := Y0) (r := 83) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  set B2 : State := { B1 with regs := Function.update B1.regs 84 C.T } with hB2
  have q2 := Run.assign (w := w) (p := p) (ω := ω) (st := B1) (r := 84) (e := .const C.T)
    (v := C.T) (by simp [Expr.eval, show C.T < 2 ^ w by omega])
  set t : ℕ → Bool := fun j => decide (Y.mem (C.TB + j) ≠ 0) with ht
  obtain ⟨Y2, c2, rb, hY2, hm2, hrr2, -, hp2⟩ :=
    bs_loop (p := p) (ω := ω) hw (TB := C.TB) (T := C.T) h2 hTT (by omega) t
      (C.T - 0) 0 C.T B2 rfl (by simp [B2, B1]) (by simp [B2]) (Nat.zero_le _) le_rfl
      (fun j => by simp [t, B2, B1, Y0])
  have hble : bsearch t 0 C.T ≤ C.T := bsearch_le t (C.T - 0) 0 C.T rfl (Nat.zero_le _)
  set b := bsearch t 0 C.T with hb
  set D1 : State := { Y2 with regs := Function.update Y2.regs 87 (b + 1) } with hD1'
  have q3 := Run.assign (w := w) (p := p) (ω := ω) (st := Y2) (r := 87)
    (e := .bin .add (.reg 83) (.const 1)) (v := b + 1)
    (by simp [Expr.eval, BinOp.eval, hY2, h1, show b + 1 < 2 ^ w by omega])
  set D2 : State := { D1 with rregs := Function.update D1.rregs 24 (D1.rregs 23) } with hD2
  have q4 := Run.rassign (w := w) (p := p) (ω := ω) (st := D1) (r := 24) (e := .reg 23)
    (v := D1.rregs 23) (by simp [RExpr.eval])
  have h23 : D1.rregs 23 = Y.rmem WA := by simp [D1, hrr2, B2, B1, Y0]
  obtain ⟨Z, c3, rd, hZ, hmZ, hpZ⟩ :=
    dbl_loop (p := p) (ω := ω) hw (b + 1) D2 (Y.rmem WA) (by simp [D2, D1]) (by omega)
      (by simp [D2, h23])
  refine ⟨Z, _, q0.seq ((q1.seq (q2.seq rb)).seq (q3.seq (q4.seq rd))), ?_, ?_, ?_⟩
  · rw [hZ]
  · rw [hmZ]; simp [D2, D1, hm2, B2, B1, Y0]
  · rw [hpZ]; simp [D2, D1, hp2, B2, B1, Y0]

end Prep

/-! ### The chain without real division -/

section ChainW

variable {w w₀ : ℕ} {p : Program} {ω : ℕ → Bool}
variable {nv m : ℕ} (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)

/-- `L_s = 2h` as a real. -/
abbrev LsOf (h : ℕ) : ℝ := ((2 * h : ℕ) : ℝ)

lemma LsOf_nonneg (h : ℕ) : 0 ≤ LsOf h := Nat.cast_nonneg _

lemma LsOf_pos {h : ℕ} (hh : 1 ≤ h) : 0 < LsOf h := by
  unfold LsOf; exact_mod_cast (by omega : 0 < 2 * h)

lemma nDraw_LsOf (h : ℕ) : nDraw (LsOf h) = 2 * h + 1 := by
  unfold nDraw LsOf
  rw [Nat.ceil_natCast]

/-- **The scale selection without real division:** preparation, the verified chain on the scaled
multigraph `L_s·G` with bracket `L_s·w`, and the final doubling from `w`. -/
def chProgW (C : CPar) (m nv h WA : ℕ) : Stmt :=
  .seq (prepW C m h WA) (.seq (chProg C m nv (nDraw (LsOf h))) (postW C WA))

/-- The inputs of `chProgW`: `G`'s pair ends, `ℓ(G)`, `h(G)`, the real `1` and the bracket `w`. -/
structure WIn (C : CPar) (WA : ℕ) (wr : ℝ) (st : State) : Prop where
  ends : ∀ e : Fin m, st.mem (C.ZE + (e + e)) = (G.ends e).1 ∧
    st.mem (C.ZE + (e + e) + 1) = (G.ends e).2
  lo : ∀ e : Fin m, st.rmem (C.LOB + e) = lo G ord e
  hi : ∀ e : Fin m, st.rmem (C.HIB + e) = hi G ord e
  one : st.rmem C.ONEA = 1
  wa : st.rmem WA = wr

/-- The scaled graph `L_s·G`. -/
abbrev Gs (h : ℕ) : Multigraph (Fin nv) (Fin m) := scaleG (LsOf h) (LsOf_nonneg h) G

/-- After the preparation the chain's data hold for `L_s·G`, `L_s`, `L_s·w`. -/
lemma cdata_prep {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h) {st S : State}
    (hin : WIn G ord C WA wr st) (hmem : S.mem = st.mem)
    (h20 : S.rregs 20 = (h : ℝ) * st.rmem C.ONEA)
    (h21 : S.rregs 21 = ((2 * h : ℕ) : ℝ) * st.rmem WA)
    (h22 : S.rregs 22 = ((2 * h + 1 : ℕ) : ℝ) * st.rmem WA)
    (h23 : S.rregs 23 = ((2 * h : ℕ) : ℝ) * st.rmem WA)
    (hlo : ∀ e, e < m → S.rmem (C.LOB + e) = ((2 * h : ℕ) : ℝ) * st.rmem (C.LOB + e))
    (hhi : ∀ e, e < m → S.rmem (C.HIB + e) = ((2 * h : ℕ) : ℝ) * st.rmem (C.HIB + e))
    (hone : S.rmem C.ONEA = st.rmem C.ONEA) :
    CData (Gs G h) ord C (LsOf h) (LsOf h * wr) 0 S := by
  have hpos := LsOf_pos hh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h20, hin.one]; unfold LsOf; push_cast; ring
  · rw [h21, hin.wa]; simp [thr, LsOf]
  · rw [h22, hin.wa]; unfold denom thr
    rw [nDraw_LsOf]
    field_simp
  · rw [h23, hin.wa]
  · intro e; rw [hmem]; exact hin.ends e
  · intro e; rw [hlo e e.isLt, hin.lo e, lo_scale]
  · intro e; rw [hhi e e.isLt, hin.hi e, hi_scale]
  · rw [hone, hin.one]

/-- **The chain without real division, per bit stream.** If the test reader of `L_s·G` (whose law
is exactly `testPMF G ord w L_s`, `testPMF_scale`) stops with draws `s` after `n` bits, then
`chProgW` halts after reading exactly those bits, every stored bit is `BitOK` for `G`, and real
register `24` holds `2^{bsearch t 0 T + 1}·w`. -/
theorem chainW_run {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) {s : TestΩ (Fin m) (LsOf h) C.T} {n : ℕ}
    (hs : allTestsR (Gs G h) ord (LsOf h * wr) (LsOf h) C.T (shift st.pos ω) = some (s, n)) :
    ∃ Z c, Run w p (chProgW C m nv h WA) st ω Z c ∧ Z.pos = st.pos + n ∧
      (∀ i (hi : i < C.T + 1), BitOK G (LsOf h / 2) (s ⟨i, hi⟩) (Z.mem (C.TB + i))) ∧
      Z.rregs 24 = 2 ^ (bsearch (fun j => decide (Z.mem (C.TB + j) ≠ 0)) 0 C.T + 1) * wr := by
  have hw := hC.hw
  have hw₀ : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hC.hle
  have h2 : 2 < 2 ^ w := by have := hC.hW; have := hC.hUb; nlinarith
  obtain ⟨S, c0, rp, hmS, hpS, h20, h21, h22, h23, hlo, hhi, hone, hwaS⟩ :=
    prep_run (p := p) (ω := ω) hL st
  have hD := cdata_prep G ord hh hin hmS h20 h21 h22 h23 hlo hhi hone
  rw [← hpS] at hs
  obtain ⟨Y, c1, rY, hpY, hbits, hU, -, hrmY⟩ := ExactMinCut.Section06.Section6One.chainF (p := p) (Gs G h) ord hC hD hs
  obtain ⟨Z, c2, rZ, hZ24, hmZ, hpZ⟩ :=
    post_run (p := p) (ω := ω) hw (C := C) (WA := WA) h2 hC.tt hC.tb hL.wa_w Y
  have hYwa : Y.rmem WA = wr := by rw [hrmY WA hWA, hwaS, hin.wa]
  refine ⟨Z, _, rp.seq (rY.seq rZ), by rw [hpZ, hpY, hpS], fun i hi => ?_, ?_⟩
  · rw [hmZ]; exact hbits i hi
  · rw [hZ24, hmZ, hYwa]

/-- **Inequality (4) on the machine, without real division.** With `L_s = 2h`, the program
`chProgW` (whose real inputs are only `1`, `w`, `ℓ(G)` and `h(G)`) halts with a scale `U` outside
`(λ, 32 λ)` with probability at most `∑_{i ≤ T} testBound G ord λ w L_s i`. -/
theorem chainW_law {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hMA : MAOrder G ord)
    (hlam : 0 < G.minCut) (hwr : 0 < wr) (hT : 0 < C.T)
    (hwl : wr ≤ G.minCut) (hTl : 16 * G.minCut ≤ 2 ^ C.T * wr) :
    coins {ω | ∃ Z c, Run w p (chProgW C m nv h WA) st ω Z c ∧
        ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)} ≤
      ENNReal.ofReal (∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr (LsOf h) i) := by
  classical
  have hw := hC.hw
  have hw₀ : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hC.hle
  have h2 : 2 < 2 ^ w := by have := hC.hW; have := hC.hUb; nlinarith
  have hV : 1 < Fintype.card (Fin nv) := by simpa using hC.hn
  set Ls := LsOf h with hLsdef
  have hLs : 0 < Ls := LsOf_pos hh
  set G' := Gs G h with hG'
  have hmin : G'.minCut = Ls * G.minCut := minCut_scale (LsOf_nonneg h) G hV hLs
  -- the deterministic preparation
  obtain ⟨S, c0, rp0, hmS, hpS, h20, h21, h22, h23, hlo, hhi, hone, hwaS⟩ :=
    prep_run (p := p) (ω := fun _ => false) hL st
  have rp : ∀ ω, Run w p (prepW C m h WA) st ω S c0 := fun ω =>
    ExactMinCut.Section06.BaseFull.run_bits_indep (noFlip_prepW C m h WA) rp0
  have hD := cdata_prep G ord hh hin hmS h20 h21 h22 h23 hlo hhi hone
  set R := allTestsR G' ord (Ls * wr) Ls C.T with hR
  set N : Set (ℕ → Bool) := {ω | R ω = none} with hN
  set A : Set (ℕ → Bool) := {ω | ∃ Z c, Run w p (chProg C m nv (nDraw Ls)) S ω Z c ∧
      ¬ (G'.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G'.minCut)} with hA
  have hsub : {ω | ∃ Z c, Run w p (chProgW C m nv h WA) st ω Z c ∧
      ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)} ⊆ A ∪ shift S.pos ⁻¹' N := by
    rintro ω ⟨Z, c, hrun, hbad⟩
    rcases hRω : R (shift S.pos ω) with _ | ⟨s, n⟩
    · exact Or.inr hRω
    · left
      obtain ⟨Y, c1, rY, -, -, hU, -, hrmY⟩ := ExactMinCut.Section06.Section6One.chainF (p := p) G' ord hC hD hRω
      obtain ⟨Z2, c2, rZ, hZ24, hmZ, -⟩ :=
        post_run (p := p) (ω := ω) hw (C := C) (WA := WA) h2 hC.tt hC.tb hL.wa_w Y
      obtain ⟨rfl, -⟩ := Run.unique hrun ((rp ω).seq (rY.seq rZ))
      have hYwa : Y.rmem WA = wr := by rw [hrmY WA hWA, hwaS, hin.wa]
      refine ⟨Y, c1, rY, fun ⟨hlt1, hlt2⟩ => hbad ⟨?_, ?_⟩⟩
      · rw [hmin, hU, show (2 : ℝ) ^ (bsearch (fun j => decide (Y.mem (C.TB + j) ≠ 0)) 0 C.T + 1)
          * (Ls * wr) = Ls * (2 ^ (bsearch (fun j => decide (Y.mem (C.TB + j) ≠ 0)) 0 C.T + 1)
          * wr) by ring] at hlt1
        rw [hZ24, hYwa]
        exact lt_of_mul_lt_mul_left hlt1 hLs.le
      · rw [hmin, hU, show (2 : ℝ) ^ (bsearch (fun j => decide (Y.mem (C.TB + j) ≠ 0)) 0 C.T + 1)
          * (Ls * wr) = Ls * (2 ^ (bsearch (fun j => decide (Y.mem (C.TB + j) ≠ 0)) 0 C.T + 1)
          * wr) by ring, show 32 * (Ls * G.minCut) = Ls * (32 * G.minCut) by ring] at hlt2
        rw [hZ24, hYwa]
        exact lt_of_mul_lt_mul_left hlt2 hLs.le
  have hwr' : 0 < Ls * wr := mul_pos hLs hwr
  have hlaw := hasLaw_allTestsR G' ord hwr' hLs C.T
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
  have hN0 : coins (shift S.pos ⁻¹' N) = 0 := by
    rw [coins_shift S.pos hmeasN]; exact coins_none G' ord hwr' hLs C.T
  have hlawA : coins A ≤
      ENNReal.ofReal (∑ i ∈ range (C.T + 1), testBound G' ord G'.minCut (Ls * wr) Ls i) :=
    chain_law (p := p) G' ord hC hD hinj hloop (simple_scale _ G hsimple)
      (maOrder_scale _ G ord hMA) (by rw [hmin]; positivity) hwr' hLs hT
      (by rw [hmin]; exact mul_le_mul_of_nonneg_left hwl hLs.le)
      (by rw [hmin, show 16 * (Ls * G.minCut) = Ls * (16 * G.minCut) by ring,
          show (2 : ℝ) ^ C.T * (Ls * wr) = Ls * (2 ^ C.T * wr) by ring]
          exact mul_le_mul_of_nonneg_left hTl hLs.le)
  have hsum : ∑ i ∈ range (C.T + 1), testBound G' ord G'.minCut (Ls * wr) Ls i =
      ∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr Ls i := by
    refine sum_congr rfl fun i _ => ?_
    rw [hmin]; exact testBound_scale (LsOf_nonneg h) G ord hLs _ _ _ i
  calc coins {ω | ∃ Z c, Run w p (chProgW C m nv h WA) st ω Z c ∧
        ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)}
      ≤ coins (A ∪ shift S.pos ⁻¹' N) := measure_mono hsub
    _ ≤ coins A + coins (shift S.pos ⁻¹' N) := measure_union_le _ _
    _ = coins A := by rw [hN0, add_zero]
    _ ≤ _ := by rw [← hsum]; exact hlawA

end ChainW

end

end ExactMinCut.Section06.ScaleChainW

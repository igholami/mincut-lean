import Mathlib
import ExactMinCut.Section08.RecoverPass

/-!
# §8.3 forest recovery on the machine, part 3: the selected time

Paper reference: §8.3: "If the initial partition meets the threshold, select the empty prefix.
Otherwise, use linear selection to find the `(n − q_cap)`-th key in `B_K` and take its complete
physical time."

The machine scans the selection flags of the last pass (`AC + (K−1)N + r`) in sorted order,
counting, until the count reaches `t = n − qcap`; then it extends to the end of that physical time
(`extLoop`: while the next position has the same time, compared with the multiple tables as
`k_x A_y = k_y A_x`). Since the flags are already in key order this scan is the selection.

* `scan_run`: the counting scan (cost `≤ 19 N + 6`).
* `eqS_run`: one time-equality test of consecutive positions.
* `ext_run`: the extension to the end of the time group.
* **`selProg_run`**: register `160` ends with `selP G K qcap evS tm N` (`RecoverMath.selP`), the
  first complete time boundary at which the last pass forest has at most `qcap` components (`N` if
  none); memory unchanged; cost `≤ 60 N + 100`.
-/

namespace ExactMinCut.Section08.RecoverSelect

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame ExactMinCut.Section08.RecoverSort
  ExactMinCut.Section08.RecoverPass Classical

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-! ## The counting scan -/

def scanBody : Stmt :=
  .seq (.assign 163 (.bin .add (.reg 163) (.load (.bin .add (.reg 164) (.reg 162)))))
    (.assign 162 (.bin .add (.reg 162) (.const 1)))

def scanGuard : Expr := .bin .mul (.bin .lt (.reg 162) (.reg 100)) (.bin .lt (.reg 163) (.reg 161))

def scanLoop : Stmt := .loop scanGuard scanBody

lemma scanGuard_eval (hw : 1 < 2 ^ w) (st : State) :
    scanGuard.eval w st =
      some (ind (st.regs 162 < st.regs 100) * ind (st.regs 163 < st.regs 161)) := by
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  by_cases h1 : st.regs 162 < st.regs 100 <;> by_cases h2 : st.regs 163 < st.regs 161 <;>
    simp [scanGuard, Expr.eval, BinOp.eval, h1, h2, hw, hw0, ind]

/-- The scan, generically: `fl r ∈ {0,1}` are the flags at `B + r`, `cnt r = Σ_{r' < r} fl r'`. -/
theorem scan_run (hw : 1 < 2 ^ w) {N B t : ℕ} {fl : ℕ → ℕ} (hfl : ∀ r, fl r ≤ 1)
    (hB : B + N < 2 ^ w) :
    ∀ (k r : ℕ) (st : State), r + k = N → st.regs 100 = N → st.regs 161 = t → st.regs 164 = B →
      st.regs 162 = r → st.regs 163 = ∑ r' ∈ Finset.range r, fl r' →
      (∀ r' < r, ∑ r'' ∈ Finset.range r', fl r'' < t) →
      (∀ r' < N, st.mem (B + r') = fl r') →
      ∃ st' c rf, Run w p scanLoop st ω st' c ∧ c ≤ 20 * k + 8 ∧ rf ≤ N ∧
        st'.regs 162 = rf ∧ st'.regs 163 = ∑ r' ∈ Finset.range rf, fl r' ∧
        (∀ r' < rf, ∑ r'' ∈ Finset.range r', fl r'' < t) ∧
        (rf = N ∨ t ≤ ∑ r' ∈ Finset.range rf, fl r') ∧ st'.mem = st.mem ∧
        (∀ x, x ≠ 162 → x ≠ 163 → st'.regs x = st.regs x) := by
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  have hsum : ∀ r, ∑ r' ∈ Finset.range r, fl r' ≤ r := fun r => by
    calc ∑ r' ∈ Finset.range r, fl r' ≤ ∑ _r' ∈ Finset.range r, 1 := Finset.sum_le_sum (fun i _ => hfl i)
      _ = r := by simp
  intro k
  induction k with
  | zero =>
    intro r st hrk h100 h161 _ h162 h163 hlt _
    refine ⟨st, _, r, Run.loop_exit (by rw [scanGuard_eval hw, h162, h100,
      ind_eq_zero (show ¬ r < N by omega), zero_mul]), by simp [scanGuard, Expr.size], by omega,
      h162, h163, hlt, Or.inl (by omega), rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro r st hrk h100 h161 h164 h162 h163 hlt hm
    have hr : r < N := by omega
    have hsr := hsum r
    by_cases hc : ∑ r' ∈ Finset.range r, fl r' < t
    · -- one more step
      have hfr := hfl r
      have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 163) (st := st)
        (e := .bin .add (.reg 163) (.load (.bin .add (.reg 164) (.reg 162))))
        (v := ∑ r' ∈ Finset.range (r + 1), fl r')
        (by
          rw [Finset.sum_range_succ]
          simp [Expr.eval, BinOp.eval, h163, h164, h162, hm r hr, show B + r < 2 ^ w by omega,
            show ∑ r' ∈ Finset.range r, fl r' + fl r < 2 ^ w by omega])
      set s1 := setR st 163 (∑ r' ∈ Finset.range (r + 1), fl r')
      have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 162) (st := s1)
        (e := .bin .add (.reg 162) (.const 1)) (v := r + 1)
        (by simp [s1, setR, Expr.eval, BinOp.eval, h162, hw, show r + 1 < 2 ^ w by omega])
      set s2 := setR s1 162 (r + 1)
      obtain ⟨st', c', rf, hr', hc', hrf, h162', h163', hlt', hend, hm', hrg'⟩ :=
        ih (r + 1) s2 (by omega) (by simp [s2, s1, setR, h100]) (by simp [s2, s1, setR, h161])
          (by simp [s2, s1, setR, h164]) (by simp [s2, setR]) (by simp [s2, s1, setR])
          (fun r' hr' => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | rfl
            · exact hlt r' h
            · exact hc) (fun r' hr' => by simp [s2, s1, setR, hm r' hr'])
      have hg : scanGuard.eval w st = some 1 := by
        rw [scanGuard_eval hw, h162, h100, h163, h161, ind_eq_one hr, ind_eq_one hc]
      refine ⟨st', _, rf, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', ?_, hrf, h162', h163',
        hlt', hend, by rw [hm']; rfl, fun x a b => by
          rw [hrg' x a b]; simp [s2, s1, setR, Function.update_of_ne a, Function.update_of_ne b]⟩
      simp only [scanGuard, Expr.size] at hc' ⊢; omega
    · -- stop
      refine ⟨st, _, r, Run.loop_exit (by rw [scanGuard_eval hw, h163, h161, ind_eq_zero hc,
        mul_zero]), by simp [scanGuard, Expr.size], by omega, h162, h163, hlt,
        Or.inr (by omega), rfl, fun _ _ _ => rfl⟩

/-! ## The time-equality test -/

/-- `[time(pos(r−1)) = time(pos r)]` via the tables, into register `165`. -/
def eqS : Stmt :=
  .seq (.assign 166 (.load (.bin .add (.reg 106) (.bin .sub (.reg 162) (.const 1))))) <|
  .seq (.assign 167 (.load (.bin .add (.reg 106) (.reg 162)))) <|
  .seq (.assign 168 (fld 2 166)) <| .seq (.assign 169 (fld 2 167)) <|
  .seq (.assign 170 (adr 167 168)) <| .seq (.assign 171 (adr 166 169)) <|
  .assign 165 (.bin .mul (.rle (ldR 170) (ldR 171)) (.rle (ldR 171) (ldR 170)))

/-- The scratch registers of the selection. -/
def ScrS (x : ℕ) : Prop := 160 ≤ x ∧ x ≤ 171

set_option maxHeartbeats 800000 in
theorem eqS_run (hw : 3 ≤ w) {st : State} {N D R TB OA : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ}
    {ps : ℕ → ℕ} {r : ℕ} (hR : CmpRegs st N D R TB) (hin : SortIn st N D R TB kd ed kk cp A)
    (h106 : st.regs 106 = OA) (h162 : st.regs 162 = r) (hr1 : 1 ≤ r) (hr : r < N)
    (hps : ∀ r < N, st.mem (OA + r) = ps r) (hpsN : ∀ r < N, ps r < N)
    (hO : OA + N < 2 ^ w) (hRw : R + 4 * N < 2 ^ w) (hTw : TB + N * D < 2 ^ w) :
    ∃ st' c, Run w p eqS st ω st' c ∧ c ≤ 80 ∧
      st'.regs 165 = ind (qOf kk A (ps (r - 1)) = qOf kk A (ps r)) ∧
      st'.mem = st.mem ∧ (∀ x, (x < 165 ∨ 171 < x) → st'.regs x = st.regs x) := by
  have h4 : 4 < 2 ^ w := by
    calc 4 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hw0 : 0 < w := by omega
  have hw1 : 1 < 2 ^ w := by omega
  set x := ps (r - 1)
  set y := ps r
  have hx : x < N := hpsN _ (by omega)
  have hy : y < N := hpsN _ hr
  obtain ⟨-, -, kkx, -⟩ := hin.recs x hx
  obtain ⟨-, -, kky, -⟩ := hin.recs y hy
  have hxlo := hin.kk_lo x hx; have hxhi := hin.kk_hi x hx
  have hylo := hin.kk_lo y hy; have hyhi := hin.kk_hi y hy
  have hND : ∀ j < N, j * D + D ≤ N * D := fun j hj => by
    have : (j + 1) * D ≤ N * D := Nat.mul_le_mul_right D hj
    have : (j + 1) * D = j * D + D := by ring
    omega
  have hxD := hND x hx
  have hyD := hND y hy
  have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 166) (st := st)
    (e := .load (.bin .add (.reg 106) (.bin .sub (.reg 162) (.const 1)))) (v := x)
    (by simp [Expr.eval, BinOp.eval, h106, h162, hw1, show r - 1 < 2 ^ w by omega,
      show OA + (r - 1) < 2 ^ w by omega, hps (r - 1) (by omega), x])
  set s1 := setR st 166 x
  have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 167) (st := s1)
    (e := .load (.bin .add (.reg 106) (.reg 162))) (v := y)
    (by simp [s1, setR, Expr.eval, BinOp.eval, h106, h162, show OA + r < 2 ^ w by omega,
      hps r hr, y])
  set s2 := setR s1 167 y
  have q3 := run_assign (w := w) (p := p) (ω := ω) (r := 168) (st := s2) (e := fld 2 166)
    (v := kk x) (by
      rw [fld_eval h4 (by simp [s2, s1, setR, hR.r103]) (by simp [s2, s1, setR]) (by omega)
        (show R + (4 * x + 2) < 2 ^ w by omega)]
      simp [s2, s1, setR, kkx])
  set s3 := setR s2 168 (kk x)
  have q4 := run_assign (w := w) (p := p) (ω := ω) (r := 169) (st := s3) (e := fld 2 167)
    (v := kk y) (by
      rw [fld_eval h4 (by simp [s3, s2, s1, setR, hR.r103]) (by simp [s3, s2, setR]) (by omega)
        (show R + (4 * y + 2) < 2 ^ w by omega)]
      simp [s3, s2, s1, setR, kky])
  set s4 := setR s3 169 (kk y)
  set a1 := TB + y * D + (kk x - (D + 1))
  set a2 := TB + x * D + (kk y - (D + 1))
  have q5 := run_assign (w := w) (p := p) (ω := ω) (r := 170) (st := s4) (e := adr 167 168)
    (v := a1) (by simp [s4, s3, s2, s1, setR, adr, Expr.eval, BinOp.eval, hR.r105, hR.r102,
      hR.r111, show y * D < 2 ^ w by omega, show TB + y * D < 2 ^ w by omega,
      show kk x - (D + 1) < 2 ^ w by omega, show a1 < 2 ^ w by omega, a1])
  set s5 := setR s4 170 a1
  have q6 := run_assign (w := w) (p := p) (ω := ω) (r := 171) (st := s5) (e := adr 166 169)
    (v := a2) (by simp [s5, s4, s3, s2, s1, setR, adr, Expr.eval, BinOp.eval, hR.r105, hR.r102,
      hR.r111, show x * D < 2 ^ w by omega, show TB + x * D < 2 ^ w by omega,
      show kk y - (D + 1) < 2 ^ w by omega, show a2 < 2 ^ w by omega, a2])
  set s6 := setR s5 171 a2
  have hv1 : st.rmem a1 = (kk x : ℝ) * A y := by
    rw [hin.tab y hy _ (by omega), show D + 1 + (kk x - (D + 1)) = kk x by omega]
  have hv2 : st.rmem a2 = (kk y : ℝ) * A x := by
    rw [hin.tab x hx _ (by omega), show D + 1 + (kk y - (D + 1)) = kk y by omega]
  have hrm6 : s6.rmem = st.rmem := rfl
  have g170 : s6.regs 170 = a1 := by simp [s6, s5, setR]
  have g171 : s6.regs 171 = a2 := by simp [s6, setR]
  have l1 : (ldR 170).eval w s6 = some ((kk x : ℝ) * A y) := by
    simp only [ldR, RExpr.eval, Expr.eval, g170, Option.map_some, hrm6, hv1]
  have l2 : (ldR 171).eval w s6 = some ((kk y : ℝ) * A x) := by
    simp only [ldR, RExpr.eval, Expr.eval, g171, Option.map_some, hrm6, hv2]
  have q7 := run_assign (w := w) (p := p) (ω := ω) (r := 165) (st := s6)
    (e := .bin .mul (.rle (ldR 170) (ldR 171)) (.rle (ldR 171) (ldR 170)))
    (v := ind ((kk x : ℝ) * A y = kk y * A x)) (rleE_eval hw1 hw0 l1 l2)
  have hrun := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7)))))
  refine ⟨_, _, hrun, ?_, ?_, rfl, fun z hz => ?_⟩
  · simp only [fld, adr, ldR, Expr.size, RExpr.size]; norm_num
  · simp only [setR, Function.update_self]
    unfold ind; simp only [q_eq_iff hin.A_pos]
  · simp only [s6, s5, s4, s3, s2, s1, setR]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

/-! ## The extension to the end of the time group -/

/-- `flag := [r < N ∧ time(r−1) = time(r)]`. -/
def flagS : Stmt := .seq (.assign 165 (.bin .lt (.reg 162) (.reg 100))) (.cond (.reg 165) eqS .nop)

/-- While the flag is set: next position, recompute the flag. -/
def extLoop : Stmt := .loop (.reg 165) (.seq (.assign 162 (.bin .add (.reg 162) (.const 1))) flagS)

/-- The sorting and table facts the selection reads. -/
structure SelIn (st : State) (N D R TB OA : ℕ) (kd ed kk cp : ℕ → ℕ) (A : ℕ → ℝ) (ps : ℕ → ℕ) :
    Prop where
  regs : CmpRegs st N D R TB
  r106 : st.regs 106 = OA
  sin : SortIn st N D R TB kd ed kk cp A
  hps : ∀ r < N, st.mem (OA + r) = ps r
  hpsN : ∀ r < N, ps r < N
  hO : OA + N < 2 ^ w
  hRw : R + 4 * N < 2 ^ w
  hTw : TB + N * D < 2 ^ w

lemma selIn_of {st st' : State} {N D R TB OA : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ}
    {ps : ℕ → ℕ} (h : SelIn (w := w) st N D R TB OA kd ed kk cp A ps) (hm : st'.mem = st.mem)
    (hrm : st'.rmem = st.rmem) (hr : ∀ x, ¬ ScrS x → st'.regs x = st.regs x) :
    SelIn (w := w) st' N D R TB OA kd ed kk cp A ps :=
  ⟨⟨by rw [hr 100 (by unfold ScrS; omega)]; exact h.regs.r100,
    by rw [hr 102 (by unfold ScrS; omega)]; exact h.regs.r102,
    by rw [hr 103 (by unfold ScrS; omega)]; exact h.regs.r103,
    by rw [hr 105 (by unfold ScrS; omega)]; exact h.regs.r105,
    by rw [hr 111 (by unfold ScrS; omega)]; exact h.regs.r111⟩,
   by rw [hr 106 (by unfold ScrS; omega)]; exact h.r106, sortIn_of h.sin hm hrm,
   fun r hr' => by rw [hm]; exact h.hps r hr', h.hpsN, h.hO, h.hRw, h.hTw⟩

theorem flagS_run (hw : 3 ≤ w) {st : State} {N D R TB OA : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ}
    {ps : ℕ → ℕ} {r : ℕ} (hin : SelIn (w := w) st N D R TB OA kd ed kk cp A ps)
    (h162 : st.regs 162 = r) (hr1 : 1 ≤ r) :
    ∃ st' c, Run w p flagS st ω st' c ∧ c ≤ 90 ∧
      st'.regs 165 = ind (r < N ∧ qOf kk A (ps (r - 1)) = qOf kk A (ps r)) ∧
      st'.mem = st.mem ∧ st'.rmem = st.rmem ∧
      (∀ x, (x < 165 ∨ 171 < x) → st'.regs x = st.regs x) := by
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 165) (st := st)
    (e := .bin .lt (.reg 162) (.reg 100)) (v := ind (r < N))
    (by rw [ltE_eval (a := 162) (b := 100) hw1, h162, hin.regs.r100])
  set s1 := setR st 165 (ind (r < N))
  have hs1' : ∀ x, (x < 165 ∨ 171 < x) → s1.regs x = st.regs x := fun x hx => by
    simp only [s1, setR]; rw [Function.update_of_ne (by omega)]
  have hs1 : ∀ x, ¬ ScrS x → s1.regs x = st.regs x := fun x hx =>
    hs1' x (by unfold ScrS at hx; omega)
  have hin1 : SelIn (w := w) s1 N D R TB OA kd ed kk cp A ps := selIn_of (st' := s1) hin rfl rfl hs1
  by_cases hrN : r < N
  · obtain ⟨s2, c2, q2, hc2, h165, hm2, hr2⟩ := eqS_run (p := p) (ω := ω) hw hin1.regs hin1.sin
      hin1.r106 (by simp [s1, setR, h162]) hr1 hrN hin1.hps hin1.hpsN hin.hO hin.hRw hin.hTw
    have q := q1.seq (Run.cond (p := p) (ω := ω) (e := .reg 165) (s := eqS) (t := .nop) (v := ind (r < N))
      (by simp [Expr.eval, s1, setR]) (by rw [ind_eq_one hrN]; exact q2))
    refine ⟨s2, _, q, ?_, ?_, by rw [hm2]; rfl,
      (RecoverFrame.Run.rmem_eq q2 (by simp [NoRs, eqS])).trans rfl,
      fun x hx => by rw [hr2 x hx, hs1' x hx]⟩
    · simp only [Expr.size] at hc2 ⊢; omega
    · rw [h165]; unfold ind; simp [hrN]
  · have q := q1.seq (Run.cond (p := p) (ω := ω) (e := .reg 165) (s := eqS) (t := .nop) (v := ind (r < N))
      (by simp [Expr.eval, s1, setR]) (by rw [ind_eq_zero hrN]; exact nop_run))
    refine ⟨s1, _, q, by simp [Expr.size], ?_, rfl, rfl, hs1'⟩
    simp [s1, setR, ind, hrN]

theorem ext_run (hw : 3 ≤ w) {N D R TB OA : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ} {ps : ℕ → ℕ}
    {rs : ℕ} (hN : N < 2 ^ w) :
    ∀ (k r : ℕ) (st : State), r + k = N → rs < r →
      SelIn (w := w) st N D R TB OA kd ed kk cp A ps → st.regs 162 = r →
      st.regs 165 = ind (r < N ∧ qOf kk A (ps (r - 1)) = qOf kk A (ps r)) →
      (∀ p', rs < p' → p' < r → qOf kk A (ps (p' - 1)) = qOf kk A (ps p')) →
      ∃ st' c pf, Run w p extLoop st ω st' c ∧ c ≤ 100 * k + 2 ∧ rs < pf ∧ pf ≤ N ∧
        st'.regs 162 = pf ∧ (pf = N ∨ qOf kk A (ps (pf - 1)) ≠ qOf kk A (ps pf)) ∧
        (∀ p', rs < p' → p' < pf → qOf kk A (ps (p' - 1)) = qOf kk A (ps p')) ∧
        st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ (∀ x, ¬ ScrS x → st'.regs x = st.regs x) := by
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  intro k
  induction k with
  | zero =>
    intro r st hrk hrs hin h162 h165 hmin
    have h0 : st.regs 165 = 0 := by rw [h165, ind_eq_zero (fun h => by omega)]
    exact ⟨st, _, r, Run.loop_exit (by simp [Expr.eval, h0]), by simp [Expr.size], hrs,
      by omega, h162, Or.inl (by omega), hmin, rfl, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro r st hrk hrs hin h162 h165 hmin
    by_cases hf : r < N ∧ qOf kk A (ps (r - 1)) = qOf kk A (ps r)
    · have hrN := hf.1
      have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 162) (st := st)
        (e := .bin .add (.reg 162) (.const 1)) (v := r + 1)
        (by simp [Expr.eval, BinOp.eval, h162, hw1, show r + 1 < 2 ^ w by omega])
      set s1 := setR st 162 (r + 1)
      have hs1 : ∀ x, ¬ ScrS x → s1.regs x = st.regs x := fun x hx => by
        simp only [s1, setR]; rw [Function.update_of_ne (by unfold ScrS at hx; omega)]
      obtain ⟨s2, c2, q2, hc2, h165', hm2, hrm2, hr2⟩ := flagS_run (p := p) (ω := ω) (r := r + 1) hw
        (selIn_of (st' := s1) hin rfl rfl hs1) (by simp [s1, setR]) (by omega)
      have hr2' : ∀ x, ¬ ScrS x → s2.regs x = st.regs x := fun x hx => by
        rw [hr2 x (by unfold ScrS at hx; omega), hs1 x hx]
      obtain ⟨st', c', pf, hr', hc', hpf1, hpf2, h162', hend, hmin', hm', hrm', hrg'⟩ :=
        ih (r + 1) s2 (by omega) (by omega)
          (selIn_of (st' := s2) hin (by rw [hm2]; rfl) (by rw [hrm2]; rfl) hr2')
          (by rw [hr2 162 (by omega)]; simp [s1, setR])
          (by rw [h165'])
          (fun p' h1 h2 => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | rfl
            · exact hmin p' h1 h
            · exact hf.2)
      have hg : (Expr.reg 165).eval w st = some 1 := by
        simp [Expr.eval, h165, ind_eq_one hf]
      refine ⟨st', _, pf, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', ?_, hpf1, hpf2, h162',
        hend, hmin', by rw [hm', hm2]; rfl, by rw [hrm', hrm2]; rfl,
        fun x hx => by rw [hrg' x hx, hr2' x hx]⟩
      simp only [Expr.size] at hc2 hc' ⊢; omega
    · have h0 : st.regs 165 = 0 := by rw [h165, ind_eq_zero hf]
      refine ⟨st, _, r, Run.loop_exit (by simp [Expr.eval, h0]), by simp [Expr.size], hrs,
        by omega, h162, ?_, hmin, rfl, rfl, fun _ _ => rfl⟩
      by_cases hrN : r < N
      · exact Or.inr (fun h => hf ⟨hrN, h⟩)
      · exact Or.inl (by omega)

/-! ## The selection program -/

def selScan : Stmt :=
  .seq (.assign 161 (.bin .sub (.reg 0) (.reg 110))) <| .seq (.assign 162 (.const 0)) <|
  .seq (.assign 163 (.const 0)) <|
  .seq (.assign 164 (.bin .add (.reg 108) (.bin .mul (.bin .sub (.reg 101) (.const 1)) (.reg 100))))
    <| .seq scanLoop <|
  .cond (.bin .lt (.reg 163) (.reg 161)) (.assign 160 (.reg 100))
    (.seq flagS (.seq extLoop (.assign 160 (.reg 162))))

/-- **The selection.** The result goes to register `160`. -/
def selProg : Stmt := .cond (.bin .lt (.reg 110) (.reg 0)) selScan (.assign 160 (.const 0))

lemma card_filter_eq_sum {P : ℕ → Prop} [DecidablePred P] (r : ℕ) :
    ((Finset.range r).filter P).card = ∑ r' ∈ Finset.range r, ind (P r') := by
  rw [Finset.card_filter]; rfl

set_option maxHeartbeats 1600000 in
/-- **The selection, run.** -/
theorem selProg_run (hw : 3 ≤ w) (G : Multigraph (Fin n) (Fin m)) {N K D R TB OA AC qcap : ℕ}
    {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ} {ps : ℕ → ℕ} {E : ℕ → Event (Fin m)}
    (st : State) (hin : SelIn (w := w) st N D R TB OA kd ed kk cp A ps)
    (h0 : st.regs 0 = n) (h101 : st.regs 101 = K) (h108 : st.regs 108 = AC)
    (h110 : st.regs 110 = qcap) (hK : 1 ≤ K) (hKw : K < 2 ^ w) (hnw : n < 2 ^ w)
    (hACw : AC + K * N < 2 ^ w)
    (hfl : ∀ r < N, st.mem (AC + ((K - 1) * N + r)) = ind (accP G (K - 1) E r))
    (hmono : ∀ r, 1 ≤ r → r < N → qOf kk A (ps (r - 1)) ≤ qOf kk A (ps r)) :
    ∃ st' c, Run w p selProg st ω st' c ∧ c ≤ 120 * N + 200 ∧
      st'.regs 160 = selP G K qcap E (fun r => qOf kk A (ps r)) N ∧
      st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ (∀ x, ¬ ScrS x → st'.regs x = st.regs x) := by
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  have h100 := hin.regs.r100
  have hNw : N < 2 ^ w := by have := hin.hO; omega
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  set tm : ℕ → ℝ := fun r => qOf kk A (ps r)
  have hfin : ∀ x, ¬ ScrS x → ∀ s : State, ∀ v, (setR s x v).regs = Function.update s.regs x v :=
    fun _ _ _ _ => rfl
  by_cases hq : qcap < n
  swap
  · -- the empty prefix
    have q := Run.cond (p := p) (ω := ω) (s := selScan) (t := .assign 160 (.const 0)) (v := 0)
      (by rw [ltE_eval (a := 110) (b := 0) hw1, h110, h0, ind_eq_zero hq])
      (run_assign (w := w) (p := p) (ω := ω) (r := 160) (st := st) (e := .const 0) (v := 0)
        (by simp [Expr.eval, hw0]))
    refine ⟨_, _, q, by simp [Expr.size], ?_, rfl, rfl, fun x hx => ?_⟩
    · simp only [setR, Function.update_self]
      rw [selP_of_le G K qcap E tm N (by rw [hcard]; omega)]
    · simp only [setR]; rw [Function.update_of_ne (by unfold ScrS at hx; omega)]
  -- the scan
  set t := n - qcap
  have hKN : (K - 1) * N + N ≤ K * N := by
    have : (K - 1 + 1) * N = (K - 1) * N + N := by ring
    rw [← this, Nat.sub_add_cancel hK]
  have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 161) (st := st)
    (e := .bin .sub (.reg 0) (.reg 110)) (v := t)
    (by simp [Expr.eval, BinOp.eval, h0, h110, t, show n - qcap < 2 ^ w by omega])
  set s1 := setR st 161 t
  have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 162) (st := s1) (e := .const 0) (v := 0)
    (by simp [Expr.eval, hw0])
  set s2 := setR s1 162 0
  have q3 := run_assign (w := w) (p := p) (ω := ω) (r := 163) (st := s2) (e := .const 0) (v := 0)
    (by simp [Expr.eval, hw0])
  set s3 := setR s2 163 0
  set B := AC + (K - 1) * N
  have q4 := run_assign (w := w) (p := p) (ω := ω) (r := 164) (st := s3)
    (e := .bin .add (.reg 108) (.bin .mul (.bin .sub (.reg 101) (.const 1)) (.reg 100))) (v := B)
    (by simp [s3, s2, s1, setR, Expr.eval, BinOp.eval, h108, h101, h100, hw1,
      show K - 1 < 2 ^ w by omega, show (K - 1) * N < 2 ^ w by omega,
      show AC + (K - 1) * N < 2 ^ w by omega, B])
  set s4 := setR s3 164 B
  have hs4 : ∀ x, ¬ ScrS x → s4.regs x = st.regs x := fun x hx => by
    unfold ScrS at hx
    simp only [s4, s3, s2, s1, setR]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  set fl : ℕ → ℕ := fun r => ind (accP G (K - 1) E r)
  have hcnt : ∀ r, ∑ r' ∈ Finset.range r, fl r' = cntA G K E r := fun r => by
    rw [cntA, card_filter_eq_sum]
  obtain ⟨s5, c5, rf, q5, hc5, hrf, h162, h163, hlt, hend, hm5, hr5⟩ :=
    scan_run (p := p) (ω := ω) (t := t) hw1 (fl := fl) (fun r => ind_le _)
      (show B + N < 2 ^ w by omega) N 0 s4 (by omega)
      (by rw [hs4 100 (by unfold ScrS; omega), h100]) (by simp [s4, s3, s2, s1, setR])
      (by simp [s4, setR]) (by simp [s4, s3, s2, setR]) (by simp [s4, s3, setR])
      (fun r' hr' => absurd hr' (by omega))
      (fun r' hr' => by
        show st.mem (AC + (K - 1) * N + r') = _
        rw [add_assoc]; exact hfl r' hr')
  simp only [hcnt] at h163 hlt hend
  have hrm5 : s5.rmem = st.rmem :=
    (RecoverFrame.Run.rmem_eq q5 (by simp [NoRs, scanLoop, scanBody])).trans rfl
  have hs5 : ∀ x, ¬ ScrS x → s5.regs x = st.regs x := fun x hx => by
    rw [hr5 x (by unfold ScrS at hx; omega) (by unfold ScrS at hx; omega), hs4 x hx]
  have hin5 : SelIn (w := w) s5 N D R TB OA kd ed kk cp A ps := selIn_of (st' := s5) hin hm5 hrm5 hs5
  have hqc : (Expr.bin .lt (.reg 110) (.reg 0)).eval w st = some 1 := by
    rw [ltE_eval (a := 110) (b := 0) hw1, h110, h0, ind_eq_one hq]
  by_cases hlow : cntA G K E rf < t
  · -- fewer than `t` selected positions in all: the whole list
    have hrfN : rf = N := by rcases hend with h | h; exact h; omega
    have q6 := Run.cond (p := p) (ω := ω) (s := .assign 160 (.reg 100))
      (t := .seq flagS (.seq extLoop (.assign 160 (.reg 162)))) (v := 1)
      (by rw [ltE_eval (a := 163) (b := 161) hw1, h163, hr5 161 (by omega) (by omega)]
          simp [s4, s3, s2, s1, setR, ind, hlow])
      (run_assign (w := w) (p := p) (ω := ω) (r := 160) (st := s5) (e := .reg 100) (v := N)
        (by simp [Expr.eval, hs5 100 (by unfold ScrS; omega), h100]))
    have hrun := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q6))))
    refine ⟨setR s5 160 N, _, Run.cond (p := p) (ω := ω) hqc (by exact hrun), ?_, ?_, by
      simp only [setR]; rw [hm5]; rfl, by simp [setR, hrm5], fun x hx => ?_⟩
    · simp only [Expr.size] at hc5 ⊢; omega
    · simp only [setR, Function.update_self]
      rw [selP_of_lt G K qcap E tm N (by rw [hcard, ← hrfN]; exact hlow)]
    · simp only [setR]; rw [Function.update_of_ne (by unfold ScrS at hx; omega), hs5 x hx]
  -- the `t`-th selected position is `rf − 1`
  have ht1 : 1 ≤ t := by omega
  have hrf1 : 1 ≤ rf := by
    by_contra h0'
    have : rf = 0 := by omega
    rw [this] at hlow; simp [cntA] at hlow; omega
  have hlt' := hlt (rf - 1) (by omega)
  have hsucc := cntA_succ G K E (rf - 1)
  rw [Nat.sub_add_cancel hrf1] at hsucc
  have hind := ind_le (accP G (K - 1) E (rf - 1))
  unfold ind at hind
  have hc : cntA G K E rf = t := by split_ifs at hsucc <;> omega
  have hc' : cntA G K E (rf - 1) + 1 = t := by split_ifs at hsucc <;> omega
  -- the extension
  obtain ⟨s6, c6, q6, hc6, h165, hm6, hrm6, hr6⟩ := flagS_run (p := p) (ω := ω) hw hin5 h162
    hrf1
  obtain ⟨s7, c7, pf, q7, hc7, hpf1, hpfN, h162', hend', hmin, hm7, hrm7, hr7⟩ :=
    ext_run (p := p) (ω := ω) (rs := rf - 1) hw hNw (N - rf) rf s6 (by omega) (by omega)
      (selIn_of (st' := s6) hin5 hm6 hrm6 (fun x hx => hr6 x (by unfold ScrS at hx; omega)))
      (by rw [hr6 162 (by omega)]; exact h162)
      (by rw [h165]) (fun p' h1 h2 => absurd h2 (by omega))
  have q8 := run_assign (w := w) (p := p) (ω := ω) (r := 160) (st := s7) (e := .reg 162) (v := pf)
    (by simp [Expr.eval, h162'])
  have q9 := Run.cond (p := p) (ω := ω) (s := .assign 160 (.reg 100))
    (t := .seq flagS (.seq extLoop (.assign 160 (.reg 162)))) (v := 0)
    (by rw [ltE_eval (a := 163) (b := 161) hw1, h163, hr5 161 (by omega) (by omega)]
        simp [s4, s3, s2, s1, setR, ind, hlow])
    (by simp only [ite_true]; exact q6.seq (q7.seq q8))
  have hrun := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q9))))
  refine ⟨setR s7 160 pf, _, Run.cond (p := p) (ω := ω) hqc (by exact hrun), ?_, ?_, by
    simp only [setR]; rw [hm7, hm6, hm5]; rfl, by simp [setR, hrm7, hrm6, hrm5], fun x hx => ?_⟩
  · simp only [Expr.size] at hc5 hc6 hc7 ⊢; omega
  · simp only [setR, Function.update_self]
    symm
    refine selP_eq_scan G K qcap E tm N (by rw [hcard]; exact hq) (rs := rf - 1)
      (by rw [Nat.sub_add_cancel hrf1, hc, hcard]) (by rw [hc', hcard]) hpf1 hpfN ?_ ?_
    · by_cases hpN : pf = N
      · exact Or.inl hpN
      · rcases hend' with h | h
        · exact absurd h hpN
        · exact Or.inr (lt_of_le_of_ne (hmono pf (by omega) (by omega)) h)
    · intro p' h1 h2 hlt2
      exact (hmin p' h1 h2).not_lt hlt2 |>.elim
  · simp only [setR]; rw [Function.update_of_ne (by unfold ScrS at hx; omega), hr7 x hx,
      hr6 x (by unfold ScrS at hx; omega), hs5 x hx]

end

end ExactMinCut.Section08.RecoverSelect

import Mathlib
import ExactMinCut.Section08.RecoverMath
import ExactMinCut.Section08.RecoverFrame

/-!
# §8.3 forest recovery on the machine, part 1: multiple tables and the key order

Paper reference: §8.3: "An ordinary occurrence stores a doubled priority register `A` … An
initial-tree edge uses the pair `(κ_f, 2D)`. For each register `A`, precompute the multiples `uA` for
integers `u` from `D + 1` through `2D`, using `O(D)` additions. Two physical times are compared by
comparing the stored registers `k₁A₂` and `k₂A₁`. Initial-tree edges precede ordinary occurrences at
the same time, and the identifiers resolve the remaining ties."

**Records.** `N` event records; record `j` has the words `kind, edge, k, copy` at
`R + 4j, …, R + 4j + 3` (`kind = 0` initial-tree, `1` ordinary; `D + 1 ≤ k ≤ 2D`, `k = 2D` for an
initial-tree edge) and the opaque positive real register `A_j` at real address `RA + j`.

**Tables (`tabProg`, `tab_run`).** For every record, `D` real additions give `D·A_j`, then `D` more
write `(D + 1 + u)·A_j` at real address `TB + jD + u` (`u < D`). Cost `≤ N (24 D + 30) + 4`; only
real memory in `[TB, TB + ND)` is written.

**Comparison and ranking sort (`sortProg`, `sort_run`).** The word value of `cmpE` (registers
`131 = x`, `130 = i`) is `[key x < key i]` for the paper's total key `keyR` (`cmp_correct`): two
table loads give `k_x A_i` and `k_i A_x`, compared by `rlt`/`rle`; kind, edge, copy and index break
ties. The ranking sort stores record `i` at `OA + rank i`; cost `≤ (C N + 30) N + 4`.
-/

namespace ExactMinCut.Section08.RecoverSort

open ExactMinCut.Model ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Word-register update. -/
def setR (st : State) (r v : ℕ) : State := { st with regs := Function.update st.regs r v }

/-- Real-register update. -/
def setRR (st : State) (r : ℕ) (v : ℝ) : State := { st with rregs := Function.update st.rregs r v }

lemma run_assign {r : ℕ} {e : Expr} {st : State} {v : ℕ} (he : e.eval w st = some v) :
    Run w p (.assign r e) st ω (setR st r v) (e.size + 1) := Run.assign he

lemma run_rassign {r : ℕ} {e : RExpr} {st : State} {v : ℝ} (he : e.eval w st = some v) :
    Run w p (.rassign r e) st ω (setRR st r v) (e.size + 1) := Run.rassign he

lemma run_rstore {a : Expr} {e : RExpr} {st : State} {x : ℕ} {v : ℝ}
    (ha : a.eval w st = some x) (he : e.eval w st = some v) :
    Run w p (.rstore a e) st ω
      { st with rmem := Function.update st.rmem x v, touched := st.touch x } (a.size + e.size + 1) :=
  ⟨1, by simp [exec, ha, he]⟩

/-! ## The multiple tables -/

/-- Real register `0` plus `A_j` (`j` in register `120`, `RA` in register `104`). -/
def addA : Stmt := .rassign 0 (.add (.reg 0) (.load (.bin .add (.reg 104) (.reg 120))))

/-- `D` additions (counter in register `121`). -/
def tab1 : Stmt := .loop (.reg 121) (.seq addA (.assign 121 (.bin .sub (.reg 121) (.const 1))))

/-- The table address `TB + jD + u` (`TB` in `105`, `D` in `102`, `u` in `122`). -/
def tabAddr : Expr := .bin .add (.bin .add (.reg 105) (.bin .mul (.reg 120) (.reg 102))) (.reg 122)

/-- `D` more additions, each stored. -/
def tab2 : Stmt := .loop (.bin .lt (.reg 122) (.reg 102))
  (.seq addA (.seq (.rstore tabAddr (.reg 0)) (.assign 122 (.bin .add (.reg 122) (.const 1)))))

def tabBody : Stmt :=
  .seq (.rassign 0 .zero) <| .seq (.assign 121 (.reg 102)) <| .seq tab1 <|
  .seq (.assign 122 (.const 0)) <| .seq tab2 (.assign 120 (.bin .add (.reg 120) (.const 1)))

/-- **The multiple tables.** -/
def tabProg : Stmt := .seq (.assign 120 (.const 0)) (.loop (.bin .lt (.reg 120) (.reg 100)) tabBody)

/-- The table value at offset `c` from `TB`: `(D + 1 + c mod D)·A_{c / D}`. -/
def tabVal (D : ℕ) (A : ℕ → ℝ) (c : ℕ) : ℝ := ((D + 1 + c % D : ℕ) : ℝ) * A (c / D)

/-- Real memory with `[TB, TB + c)` filled with the table values. -/
def tabMem (rm : ℕ → ℝ) (TB D : ℕ) (A : ℕ → ℝ) (c : ℕ) : ℕ → ℝ :=
  fun a => if TB ≤ a ∧ a < TB + c then tabVal D A (a - TB) else rm a

lemma tabMem_succ (rm : ℕ → ℝ) (TB D : ℕ) (A : ℕ → ℝ) (c : ℕ) :
    Function.update (tabMem rm TB D A c) (TB + c) (tabVal D A c) = tabMem rm TB D A (c + 1) := by
  funext a
  simp only [Function.update_apply, tabMem]
  by_cases ha : a = TB + c
  · subst ha; simp
  · rw [ite_eq_right ha]; split_ifs <;> first | rfl | omega

/-- The tables' parameter registers. -/
structure TabRegs (st : State) (N D RA TB : ℕ) : Prop where
  r100 : st.regs 100 = N
  r102 : st.regs 102 = D
  r104 : st.regs 104 = RA
  r105 : st.regs 105 = TB

lemma tabRegs_of {st st' : State} {N D RA TB : ℕ} (h : TabRegs st N D RA TB)
    (hr : ∀ r, r ≠ 120 → r ≠ 121 → r ≠ 122 → st'.regs r = st.regs r) : TabRegs st' N D RA TB :=
  ⟨by rw [hr 100 (by omega) (by omega) (by omega), h.r100],
   by rw [hr 102 (by omega) (by omega) (by omega), h.r102],
   by rw [hr 104 (by omega) (by omega) (by omega), h.r104],
   by rw [hr 105 (by omega) (by omega) (by omega), h.r105]⟩

lemma addA_run {st : State} {RA j : ℕ} (h104 : st.regs 104 = RA) (h120 : st.regs 120 = j)
    (hb : RA + j < 2 ^ w) :
    Run w p addA st ω (setRR st 0 (st.rregs 0 + st.rmem (RA + j))) 7 := by
  have := run_rassign (w := w) (p := p) (ω := ω) (r := 0) (st := st)
    (e := .add (.reg 0) (.load (.bin .add (.reg 104) (.reg 120))))
    (v := st.rregs 0 + st.rmem (RA + j))
    (by simp [RExpr.eval, Expr.eval, BinOp.eval, h104, h120, hb])
  simpa [addA, Expr.size, RExpr.size] using this

/-- The first table loop: `k` more additions of `A_j`. -/
lemma tab1_run {RA j : ℕ} (hb : RA + j < 2 ^ w) (hw : 1 < 2 ^ w) :
    ∀ (k : ℕ) (st : State), st.regs 104 = RA → st.regs 120 = j → st.regs 121 = k →
      k < 2 ^ w →
      ∃ st' c, Run w p tab1 st ω st' c ∧
        st'.rregs 0 = st.rregs 0 + k * st.rmem (RA + j) ∧ st'.mem = st.mem ∧
        st'.rmem = st.rmem ∧ (∀ r, r ≠ 121 → st'.regs r = st.regs r) ∧ c ≤ 15 * k + 2 := by
  intro k
  induction k with
  | zero =>
    intro st _ _ h121 _
    refine ⟨st, _, Run.loop_exit (by simp [Expr.eval, h121]), by simp, rfl, rfl,
      fun _ _ => rfl, by simp [Expr.size]⟩
  | succ k ih =>
    intro st h104 h120 h121 hk
    have q1 := addA_run (p := p) (ω := ω) h104 h120 hb
    set s1 := setRR st 0 (st.rregs 0 + st.rmem (RA + j))
    have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 121) (st := s1)
      (e := .bin .sub (.reg 121) (.const 1)) (v := k)
      (by simp [s1, setRR, Expr.eval, BinOp.eval, h121, hw, show k < 2 ^ w by omega])
    set s2 := setR s1 121 k
    obtain ⟨st', c, hr, h0, hm, hrm, hrg, hc⟩ :=
      ih s2 (by simp [s2, s1, setR, setRR, h104]) (by simp [s2, s1, setR, setRR, h120])
        (by simp [s2, setR]) (by omega)
    refine ⟨st', _, Run.loop_iter (v := k + 1) (by simp [Expr.eval, h121]) (by omega)
      (q1.seq q2) hr, ?_, by rw [hm]; rfl, by rw [hrm]; rfl, fun r hr => ?_, ?_⟩
    · rw [h0]; simp [s2, s1, setR, setRR]; ring
    · rw [hrg r hr]; simp [s2, s1, setR, setRR, Function.update_of_ne hr]
    · simp only [Expr.size] at hc ⊢; omega

/-- The second table loop. -/
lemma tab2_run {RA TB D j : ℕ} {A : ℕ → ℝ} {rm0 : ℕ → ℝ} (hw : 1 < 2 ^ w)
    (hb : RA + j < 2 ^ w) (hT : TB + (j + 1) * D < 2 ^ w) (hRA : RA + j < TB)
    (hAj : rm0 (RA + j) = A j) :
    ∀ (k u : ℕ) (st : State), u + k = D → st.regs 104 = RA → st.regs 120 = j →
      st.regs 102 = D → st.regs 105 = TB → st.regs 122 = u →
      st.rregs 0 = ((D + u : ℕ) : ℝ) * A j → st.rmem = tabMem rm0 TB D A (j * D + u) →
      ∃ st' c, Run w p tab2 st ω st' c ∧ st'.rmem = tabMem rm0 TB D A (j * D + D) ∧
        st'.mem = st.mem ∧ (∀ r, r ≠ 122 → st'.regs r = st.regs r) ∧ c ≤ 26 * k + 4 := by
  have hD : D < 2 ^ w := by
    have : D ≤ (j + 1) * D := Nat.le_mul_of_pos_left D (Nat.succ_pos j)
    omega
  have hjD : j * D + D < 2 ^ w := by
    have : (j + 1) * D = j * D + D := by ring
    omega
  intro k
  induction k with
  | zero =>
    intro u st huk _ _ h102 _ h122 _ hrm
    refine ⟨st, _, Run.loop_exit (by simp [Expr.eval, BinOp.eval, h122, h102,
      show ¬ u < D by omega, show (0 : ℕ) < 2 ^ w by omega]), ?_, rfl, fun _ _ => rfl, ?_⟩
    · rw [hrm, show u = D by omega]
    · simp [Expr.size]
  | succ k ih =>
    intro u st huk h104 h120 h102 h105 h122 h0 hrm
    have hu : u < D := by omega
    have hRAm : st.rmem (RA + j) = A j := by
      rw [hrm]; simp only [tabMem]; rw [ite_eq_right (by omega)]; exact hAj
    have q1 := addA_run (p := p) (ω := ω) h104 h120 hb
    set s1 := setRR st 0 (st.rregs 0 + st.rmem (RA + j))
    have hv : st.rregs 0 + st.rmem (RA + j) = tabVal D A (j * D + u) := by
      rw [h0, hRAm, tabVal]
      have h1 : (j * D + u) % D = u := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      have h2 : (j * D + u) / D = j := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero]
      rw [h1, h2]; push_cast; ring
    have hT' : TB + j * D + D < 2 ^ w := by
      have : (j + 1) * D = j * D + D := by ring
      omega
    have ha : tabAddr.eval w s1 = some (TB + (j * D + u)) := by
      simp [tabAddr, s1, setRR, Expr.eval, BinOp.eval, h105, h120, h102, h122,
        show j * D < 2 ^ w by omega, show TB + j * D < 2 ^ w by omega,
        show TB + j * D + u < 2 ^ w by omega]
      omega
    have q2 := run_rstore (w := w) (p := p) (ω := ω) (a := tabAddr) (e := .reg 0) (st := s1) ha
      (v := tabVal D A (j * D + u)) (by simp [RExpr.eval, s1, setRR, hv])
    set s2 : State :=
      { s1 with rmem := Function.update s1.rmem (TB + (j * D + u)) (tabVal D A (j * D + u)),
                touched := s1.touch (TB + (j * D + u)) }
    have q3 := run_assign (w := w) (p := p) (ω := ω) (r := 122) (st := s2)
      (e := .bin .add (.reg 122) (.const 1)) (v := u + 1)
      (by simp [s2, s1, setRR, Expr.eval, BinOp.eval, h122, hw, show u + 1 < 2 ^ w by omega])
    set s3 := setR s2 122 (u + 1)
    obtain ⟨st', c, hr, hrm', hm, hrg, hc⟩ := ih (u + 1) s3 (by omega)
      (by simp [s3, s2, s1, setR, setRR, h104]) (by simp [s3, s2, s1, setR, setRR, h120])
      (by simp [s3, s2, s1, setR, setRR, h102]) (by simp [s3, s2, s1, setR, setRR, h105])
      (by simp [s3, setR])
      (by simp only [s3, s2, s1, setR, setRR, Function.update_self]; rw [hv, tabVal]
          have h1 : (j * D + u) % D = u := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
          have h2 : (j * D + u) / D = j := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero]
          rw [h1, h2]; push_cast; ring)
      (by simp only [s3, s2, s1, setR, setRR]
          rw [hrm]; exact tabMem_succ rm0 TB D A (j * D + u))
    have hg : (Expr.bin .lt (.reg 122) (.reg 102)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h122, h102, hu, hw]
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq (q2.seq q3)) hr, hrm', by rw [hm]; rfl,
      fun r hr => ?_, ?_⟩
    · rw [hrg r hr]; simp [s3, s2, s1, setR, setRR, Function.update_of_ne hr]
    · simp only [tabAddr, Expr.size, RExpr.size] at hc ⊢; omega

/-- **The multiple tables, run.** -/
theorem tab_run {N D RA TB : ℕ} {A : ℕ → ℝ} (hw : 1 < 2 ^ w) (hN : N < 2 ^ w)
    (hT : TB + N * D < 2 ^ w) (hRA : RA + N ≤ TB) :
    ∀ (k j : ℕ) (st : State), j + k = N → TabRegs st N D RA TB → st.regs 120 = j →
      (∀ x < N, st.rmem (RA + x) = A x) →
      st.rmem = tabMem (fun a => st.rmem a) TB D A (j * D) →
      ∃ st' c, Run w p (.loop (.bin .lt (.reg 120) (.reg 100)) tabBody) st ω st' c ∧
        st'.rmem = tabMem (fun a => st.rmem a) TB D A (N * D) ∧ st'.mem = st.mem ∧
        (∀ r, r ≠ 120 → r ≠ 121 → r ≠ 122 → st'.regs r = st.regs r) ∧
        c ≤ k * (41 * D + 30) + 4 := by
  intro k
  induction k with
  | zero =>
    intro j st hjk hR h120 _ hrm
    refine ⟨st, _, Run.loop_exit (by simp [Expr.eval, BinOp.eval, h120, hR.r100,
      show ¬ j < N by omega, show (0 : ℕ) < 2 ^ w by omega]), ?_, rfl, fun _ _ _ _ => rfl, ?_⟩
    · rw [show N = j by omega]; exact hrm
    · simp [Expr.size]
  | succ k ih =>
    intro j st hjk hR h120 hA hrm
    have hj : j < N := by omega
    have hjD : (j + 1) * D ≤ N * D := Nat.mul_le_mul_right D (by omega)
    have hD : D < 2 ^ w := by
      have : D ≤ (j + 1) * D := Nat.le_mul_of_pos_left D (Nat.succ_pos j)
      omega
    -- step 1, 2: reset the accumulator, set the counter
    have q1 := run_rassign (w := w) (p := p) (ω := ω) (r := 0) (st := st) (e := .zero) (v := 0)
      (by simp [RExpr.eval])
    set s1 := setRR st 0 0
    have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 121) (st := s1) (e := .reg 102) (v := D)
      (by simp [s1, setRR, Expr.eval, hR.r102])
    set s2 := setR s1 121 D
    obtain ⟨s3, c3, q3, h30, hm3, hrm3, hrg3, hc3⟩ := tab1_run (p := p) (ω := ω) (RA := RA) (j := j)
      (by omega) hw D s2 (by simp [s2, s1, setR, setRR, hR.r104])
      (by simp [s2, s1, setR, setRR, h120]) (by simp [s2, setR]) hD
    have q4 := run_assign (w := w) (p := p) (ω := ω) (r := 122) (st := s3) (e := .const 0) (v := 0)
      (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
    set s4 := setR s3 122 0
    have hrA : st.rmem (RA + j) = A j := hA j hj
    have hrg4 : ∀ r, r ≠ 121 → r ≠ 122 → s4.regs r = st.regs r := fun r a b => by
      simp only [s4, setR, Function.update_of_ne b]; rw [hrg3 r a]
      simp [s2, s1, setR, setRR, Function.update_of_ne a]
    obtain ⟨s5, c5, q5, hrm5, hm5, hrg5, hc5⟩ := tab2_run (p := p) (ω := ω) (RA := RA) (TB := TB)
      (D := D) (j := j) (A := A) (rm0 := fun a => st.rmem a) hw (by omega) (by omega) (by omega)
      hrA D 0 s4 (by omega) (by rw [hrg4 104 (by omega) (by omega), hR.r104])
      (by rw [hrg4 120 (by omega) (by omega), h120])
      (by rw [hrg4 102 (by omega) (by omega), hR.r102])
      (by rw [hrg4 105 (by omega) (by omega), hR.r105]) (by simp [s4, setR])
      (by simp only [s4, setR]; rw [h30]; simp [s2, s1, setR, setRR, hrA])
      (by simp only [s4, setR]; rw [hrm3]; simp only [s2, s1, setR, setRR, add_zero]; exact hrm)
    have q6 := run_assign (w := w) (p := p) (ω := ω) (r := 120) (st := s5)
      (e := .bin .add (.reg 120) (.const 1)) (v := j + 1)
      (by simp [Expr.eval, BinOp.eval, hw, show j + 1 < 2 ^ w by omega,
            hrg5 120 (by omega), hrg4 120 (by omega) (by omega), h120])
    set s6 := setR s5 120 (j + 1)
    have hrg6 : ∀ r, r ≠ 120 → r ≠ 121 → r ≠ 122 → s6.regs r = st.regs r := fun r a b c => by
      simp only [s6, setR, Function.update_of_ne a]; rw [hrg5 r c, hrg4 r b c]
    have hrm6 : s6.rmem = tabMem (fun a => st.rmem a) TB D A ((j + 1) * D) := by
      simp only [s6, setR]; rw [hrm5]; congr 1; ring
    obtain ⟨st', c, hr, hrm', hm', hrg', hc'⟩ := ih (j + 1) s6 (by omega) (tabRegs_of hR hrg6)
      (by simp [s6, setR]) (fun x hx => by
        rw [hrm6]; simp only [tabMem]; rw [ite_eq_right (by omega)]; exact hA x hx)
      (by
        rw [hrm6]; funext a; simp only [tabMem]
        by_cases ha : TB ≤ a ∧ a < TB + (j + 1) * D
        · rw [ite_eq_left ha, ite_eq_left ha]
        · rw [ite_eq_right ha, ite_eq_right ha])
    have hg : (Expr.bin .lt (.reg 120) (.reg 100)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h120, hR.r100, hj, hw]
    have hbody : Run w p tabBody st ω s6 _ := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q6))))
    refine ⟨st', _, Run.loop_iter hg one_ne_zero hbody hr, ?_, ?_, fun r a b c => ?_, ?_⟩
    · rw [hrm']
      funext a; simp only [tabMem]
      by_cases ha : TB ≤ a ∧ a < TB + N * D
      · rw [ite_eq_left ha, ite_eq_left ha]
      · rw [ite_eq_right ha, ite_eq_right ha, hrm6]; simp only [tabMem]
        rw [ite_eq_right (by omega)]
    · rw [hm']; simp only [s6, setR]; rw [hm5]; simp only [s4, setR]; rw [hm3]
      simp [s2, s1, setR, setRR]
    · rw [hrg' r a b c, hrg6 r a b c]
    · simp only [Expr.size, RExpr.size] at hc' hc3 hc5 ⊢
      nlinarith

/-- **The tables from `i = 0`.** -/
theorem tabProg_run {N D RA TB : ℕ} {A : ℕ → ℝ} (hw : 1 < 2 ^ w) (hN : N < 2 ^ w)
    (hT : TB + N * D < 2 ^ w) (hRA : RA + N ≤ TB) (st : State) (hR : TabRegs st N D RA TB)
    (hA : ∀ x < N, st.rmem (RA + x) = A x) :
    ∃ st' c, Run w p tabProg st ω st' c ∧
      (∀ j < N, ∀ u < D, st'.rmem (TB + j * D + u) = ((D + 1 + u : ℕ) : ℝ) * A j) ∧
      (∀ a, (a < TB ∨ TB + N * D ≤ a) → st'.rmem a = st.rmem a) ∧ st'.mem = st.mem ∧
      (∀ r, r ≠ 120 → r ≠ 121 → r ≠ 122 → st'.regs r = st.regs r) ∧
      c ≤ N * (41 * D + 30) + 7 := by
  have q0 := run_assign (w := w) (p := p) (ω := ω) (r := 120) (st := st) (e := .const 0) (v := 0)
    (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
  set s0 := setR st 120 0
  have hrg0 : ∀ r, r ≠ 120 → r ≠ 121 → r ≠ 122 → s0.regs r = st.regs r := fun r a _ _ => by
    simp [s0, setR, Function.update_of_ne a]
  obtain ⟨st', c, hr, hrm, hm, hrg, hc⟩ := tab_run (p := p) (ω := ω) (A := A) hw hN hT hRA N 0 s0
    (by omega) (tabRegs_of hR hrg0) (by simp [s0, setR]) hA (by
      funext a; simp [tabMem, s0, setR])
  refine ⟨st', _, q0.seq hr, fun j hj u hu => ?_, fun a ha => ?_, by rw [hm]; rfl,
    fun r a b c => by rw [hrg r a b c, hrg0 r a b c], ?_⟩
  · have hjD : j * D + u < N * D := by
      have : (j + 1) * D ≤ N * D := Nat.mul_le_mul_right D hj
      have : (j + 1) * D = j * D + D := by ring
      omega
    rw [hrm]; simp only [tabMem]
    rw [ite_eq_left (by omega), tabVal]
    have h1 : (TB + j * D + u - TB) % D = u := by
      rw [show TB + j * D + u - TB = j * D + u by omega, Nat.mul_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hu]
    have h2 : (TB + j * D + u - TB) / D = j := by
      rw [show TB + j * D + u - TB = j * D + u by omega, Nat.mul_comm,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero]
    rw [h1, h2]
  · rw [hrm]; simp only [tabMem]; rw [ite_eq_right (by omega)]; rfl
  · simp only [Expr.size] at hc ⊢; omega

/-! ## The key comparison -/

/-- Field `f` of the record in register `r` (`R` in register `103`). -/
def fld (f r : ℕ) : Expr :=
  .load (.bin .add (.reg 103) (.bin .add (.bin .mul (.const 4) (.reg r)) (.const f)))

/-- The table address `TB + aD + (k_b − (D+1))` (`k_b` in register `b`, `D + 1` in `111`). -/
def adr (a b : ℕ) : Expr :=
  .bin .add (.bin .add (.reg 105) (.bin .mul (.reg a) (.reg 102))) (.bin .sub (.reg b) (.reg 111))

/-- A real load from the address in register `r`. -/
def ldR (r : ℕ) : RExpr := .load (.reg r)

/-- `[x before i]` on (kind, edge, copy, index), `x` in register `131`, `i` in `130`. -/
def tieE : Expr :=
  .bin .add (.bin .lt (fld 0 131) (fld 0 130)) (.bin .mul (.bin .eq (fld 0 131) (fld 0 130))
    (.bin .add (.bin .lt (fld 1 131) (fld 1 130)) (.bin .mul (.bin .eq (fld 1 131) (fld 1 130))
      (.bin .add (.bin .lt (fld 3 131) (fld 3 130)) (.bin .mul (.bin .eq (fld 3 131) (fld 3 130))
        (.bin .lt (.reg 131) (.reg 130)))))))

/-- One comparison `cnt += [key x < key i]; x += 1`. -/
def cBody : Stmt :=
  .seq (.assign 136 (fld 2 131)) <| .seq (.assign 137 (fld 2 130)) <|
  .seq (.assign 138 (adr 130 136)) <| .seq (.assign 139 (adr 131 137)) <|
  .seq (.assign 133 (.rlt (ldR 138) (ldR 139))) <|
  .seq (.assign 134 (.bin .mul (.rle (ldR 138) (ldR 139)) (.rle (ldR 139) (ldR 138)))) <|
  .seq (.assign 135 tieE) <|
  .seq (.assign 132 (.bin .add (.reg 132) (.bin .add (.reg 133) (.bin .mul (.reg 134) (.reg 135)))))
    (.assign 131 (.bin .add (.reg 131) (.const 1)))

/-- Indicator. -/
def ind (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

lemma ind_le (P : Prop) [Decidable P] : ind P ≤ 1 := by unfold ind; split_ifs <;> omega

lemma lex_ind (P Q S : Prop) [Decidable P] [Decidable Q] [Decidable S] (h : ¬ (P ∧ Q)) :
    ind P + ind Q * ind S = ind (P ∨ (Q ∧ S)) := by
  unfold ind; by_cases hP : P <;> by_cases hQ : Q <;> by_cases hS : S <;> simp_all

lemma le_le_ind {a b : ℝ} : ind (a ≤ b) * ind (b ≤ a) = ind (a = b) := by
  unfold ind
  rcases lt_trichotomy a b with h | h | h
  · simp [h.le, not_le.2 h, h.ne]
  · simp [h]
  · simp [h.le, not_le.2 h, h.ne']

/-- The record words. -/
def RecIn (M : ℕ → ℕ) (R N : ℕ) (kd ed kk cp : ℕ → ℕ) : Prop :=
  ∀ j < N, M (R + 4 * j) = kd j ∧ M (R + (4 * j + 1)) = ed j ∧ M (R + (4 * j + 2)) = kk j ∧
    M (R + (4 * j + 3)) = cp j

/-- The comparison's parameter registers. -/
structure CmpRegs (st : State) (N D R TB : ℕ) : Prop where
  r100 : st.regs 100 = N
  r102 : st.regs 102 = D
  r103 : st.regs 103 = R
  r105 : st.regs 105 = TB
  r111 : st.regs 111 = D + 1

lemma cmpRegs_of {st st' : State} {N D R TB : ℕ} (h : CmpRegs st N D R TB)
    (hr : ∀ r, r ≠ 130 → r ≠ 131 → r ≠ 132 → r ≠ 133 → r ≠ 134 → r ≠ 135 → r ≠ 136 → r ≠ 137 →
      r ≠ 138 → r ≠ 139 → st'.regs r = st.regs r) : CmpRegs st' N D R TB :=
  ⟨by rw [hr 100 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), h.r100],
   by rw [hr 102 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), h.r102],
   by rw [hr 103 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), h.r103],
   by rw [hr 105 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), h.r105],
   by rw [hr 111 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), h.r111]⟩

/-- The input facts of the sort. -/
structure SortIn (st : State) (N D R TB : ℕ) (kd ed kk cp : ℕ → ℕ) (A : ℕ → ℝ) : Prop where
  recs : RecIn st.mem R N kd ed kk cp
  tab : ∀ j < N, ∀ u < D, st.rmem (TB + j * D + u) = ((D + 1 + u : ℕ) : ℝ) * A j
  kk_lo : ∀ j < N, D + 1 ≤ kk j
  kk_hi : ∀ j < N, kk j ≤ 2 * D
  A_pos : ∀ j, 0 < A j

lemma sortIn_of {st st' : State} {N D R TB : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ}
    (h : SortIn st N D R TB kd ed kk cp A) (hm : st'.mem = st.mem) (hrm : st'.rmem = st.rmem) :
    SortIn st' N D R TB kd ed kk cp A :=
  ⟨by rw [hm]; exact h.recs, by rw [hrm]; exact h.tab, h.kk_lo, h.kk_hi, h.A_pos⟩

/-- The comparison value is the key order. -/
lemma cmp_val {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ} (hA : ∀ j, 0 < A j) (x i : ℕ) :
    ind ((kk x : ℝ) * A i < kk i * A x) + ind ((kk x : ℝ) * A i = kk i * A x) *
      (ind (kd x < kd i) + ind (kd x = kd i) * (ind (ed x < ed i) + ind (ed x = ed i) *
        (ind (cp x < cp i) + ind (cp x = cp i) * ind (x < i)))) =
    ind (keyR (qOf kk A) kd ed cp x < keyR (qOf kk A) kd ed cp i) := by
  have h3 : ind (cp x < cp i) + ind (cp x = cp i) * ind (x < i) =
      ind (cp x < cp i ∨ (cp x = cp i ∧ x < i)) := lex_ind _ _ _ (fun h => by omega)
  rw [h3]
  have h2 : ind (ed x < ed i) + ind (ed x = ed i) * ind (cp x < cp i ∨ (cp x = cp i ∧ x < i)) =
      ind (ed x < ed i ∨ (ed x = ed i ∧ (cp x < cp i ∨ (cp x = cp i ∧ x < i)))) :=
    lex_ind _ _ _ (fun h => by omega)
  rw [h2]
  have h1 : ind (kd x < kd i) + ind (kd x = kd i) *
      ind (ed x < ed i ∨ (ed x = ed i ∧ (cp x < cp i ∨ (cp x = cp i ∧ x < i)))) =
      ind (kd x < kd i ∨ (kd x = kd i ∧
        (ed x < ed i ∨ (ed x = ed i ∧ (cp x < cp i ∨ (cp x = cp i ∧ x < i)))))) :=
    lex_ind _ _ _ (fun h => by omega)
  rw [h1, lex_ind _ _ _ (fun h => h.1.ne h.2)]
  simp only [ind, keyR_lt_iff, q_lt_iff hA, q_eq_iff hA]

/-! ### Evaluation helpers -/

lemma lexE_eval {st : State} {a b c : Expr} {x y : ℕ} {Q : Prop} [Decidable Q] (hw : 1 < 2 ^ w)
    (ha : a.eval w st = some x) (hb : b.eval w st = some y) (hc : c.eval w st = some (ind Q)) :
    (Expr.bin .add (.bin .lt a b) (.bin .mul (.bin .eq a b) c)).eval w st =
      some (ind (x < y ∨ (x = y ∧ Q))) := by
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  rcases lt_trichotomy x y with h | h | h
  · have hne : x ≠ y := h.ne
    by_cases hQ : Q <;> simp [Expr.eval, ha, hb, hc, BinOp.eval, h, hne, hw, h0, ind, hQ]
  · subst h; by_cases hQ : Q <;> simp [Expr.eval, ha, hb, hc, BinOp.eval, hw, h0, ind, hQ]
  · have hne : x ≠ y := h.ne'
    have hn : ¬ x < y := by omega
    by_cases hQ : Q <;> simp [Expr.eval, ha, hb, hc, BinOp.eval, hn, hne, h0, ind, hQ]

lemma ltE_eval {st : State} {a b : ℕ} (hw : 1 < 2 ^ w) :
    (Expr.bin .lt (.reg a) (.reg b)).eval w st = some (ind (st.regs a < st.regs b)) := by
  by_cases h : st.regs a < st.regs b <;>
    simp [Expr.eval, BinOp.eval, h, hw, ind, show (0 : ℕ) < 2 ^ w by omega]

lemma rltE_eval {st : State} {a b : RExpr} {x y : ℝ} (hw : 0 < w) (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) : (Expr.rlt a b).eval w st = some (ind (x < y)) := by
  simp [Expr.eval, ha, hb, hw, ind]

lemma rleE_eval {st : State} {a b : RExpr} {x y : ℝ} (hw : 1 < 2 ^ w) (hw0 : 0 < w)
    (ha : a.eval w st = some x) (hb : b.eval w st = some y) :
    (Expr.bin .mul (.rle a b) (.rle b a)).eval w st = some (ind (x = y)) := by
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  rcases lt_trichotomy x y with h | h | h
  · simp [Expr.eval, ha, hb, hw0, BinOp.eval, h.le, not_le.2 h, h.ne, h0, ind]
  · subst h; simp [Expr.eval, ha, hb, hw0, BinOp.eval, hw, ind]
  · simp [Expr.eval, ha, hb, hw0, BinOp.eval, h.le, not_le.2 h, h.ne', h0, ind]

lemma fld_eval {st : State} {R j f : ℕ} {r : ℕ} (hw : 4 < 2 ^ w) (h103 : st.regs 103 = R)
    (hr : st.regs r = j) (hf : f < 4) (hb : R + (4 * j + f) < 2 ^ w) :
    (fld f r).eval w st = some (st.mem (R + (4 * j + f))) := by
  simp [fld, Expr.eval, BinOp.eval, h103, hr, hw, show f < 2 ^ w by omega,
    show 4 * j < 2 ^ w by omega, show 4 * j + f < 2 ^ w by omega, hb]

/-- The tie key `(kind, edge, copy, index)`. -/
def tieP (kd ed cp : ℕ → ℕ) (x i : ℕ) : Prop :=
  kd x < kd i ∨ (kd x = kd i ∧ (ed x < ed i ∨ (ed x = ed i ∧ (cp x < cp i ∨ (cp x = cp i ∧ x < i)))))

instance (kd ed cp : ℕ → ℕ) (x i : ℕ) : Decidable (tieP kd ed cp x i) := by
  unfold tieP; infer_instance

lemma cmp_val' {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ} (hA : ∀ j, 0 < A j) (x i : ℕ) :
    ind ((kk x : ℝ) * A i < kk i * A x) + ind ((kk x : ℝ) * A i = kk i * A x) *
      ind (tieP kd ed cp x i) =
    ind (keyR (qOf kk A) kd ed cp x < keyR (qOf kk A) kd ed cp i) := by
  rw [lex_ind _ _ _ (fun h => h.1.ne h.2)]
  simp only [ind, keyR_lt_iff, q_lt_iff hA, q_eq_iff hA, tieP]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

set_option maxHeartbeats 1600000 in
theorem cBody_run (hw : 3 ≤ w) {st : State} {N D R TB : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ}
    {x i c : ℕ} (hR : CmpRegs st N D R TB) (hin : SortIn st N D R TB kd ed kk cp A)
    (h130 : st.regs 130 = i) (h131 : st.regs 131 = x) (h132 : st.regs 132 = c)
    (hx : x < N) (hi : i < N) (hc : c + 1 < 2 ^ w) (hRw : R + 4 * N < 2 ^ w)
    (hTw : TB + N * D < 2 ^ w) :
    ∃ st' cc, Run w p cBody st ω st' cc ∧ cc ≤ 200 ∧
      st'.regs 132 = c + ind (keyR (qOf kk A) kd ed cp x < keyR (qOf kk A) kd ed cp i) ∧
      st'.regs 131 = x + 1 ∧
      (∀ r, r ≠ 131 → r ≠ 132 → r ≠ 133 → r ≠ 134 → r ≠ 135 → r ≠ 136 → r ≠ 137 →
        r ≠ 138 → r ≠ 139 → st'.regs r = st.regs r) ∧
      st'.mem = st.mem ∧ st'.rmem = st.rmem := by
  have h4 : 4 < 2 ^ w := by
    calc 4 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hw0 : 0 < w := by omega
  have hw1 : 1 < 2 ^ w := by omega
  obtain ⟨kdx, edx, kkx, cpx⟩ := hin.recs x hx
  obtain ⟨kdi, edi, kki, cpi⟩ := hin.recs i hi
  have b0 : ∀ j < N, ∀ f < 4, R + (4 * j + f) < 2 ^ w := fun j hj f hf => by omega
  have hxlo := hin.kk_lo x hx; have hxhi := hin.kk_hi x hx
  have hilo := hin.kk_lo i hi; have hihi := hin.kk_hi i hi
  have hND : ∀ j < N, j * D + D ≤ N * D := fun j hj => by
    have : (j + 1) * D ≤ N * D := Nat.mul_le_mul_right D hj
    have : (j + 1) * D = j * D + D := by ring
    omega
  have hiD := hND i hi
  have hxD := hND x hx
  -- 1, 2: the two k's
  have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 136) (st := st) (e := fld 2 131)
    (v := kk x) (by rw [fld_eval h4 hR.r103 h131 (by omega) (b0 x hx 2 (by omega)), kkx])
  set s1 := setR st 136 (kk x)
  have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 137) (st := s1) (e := fld 2 130)
    (v := kk i) (by
      rw [fld_eval h4 (by simp [s1, setR, hR.r103]) (by simp [s1, setR, h130]) (by omega)
        (b0 i hi 2 (by omega))]
      simp [s1, setR, kki])
  set s2 := setR s1 137 (kk i)
  -- 3, 4: the two addresses
  set a1 := TB + i * D + (kk x - (D + 1))
  set a2 := TB + x * D + (kk i - (D + 1))
  have q3 := run_assign (w := w) (p := p) (ω := ω) (r := 138) (st := s2) (e := adr 130 136)
    (v := a1) (by simp [s2, s1, setR, adr, Expr.eval, BinOp.eval, hR.r105, hR.r102, hR.r111,
      h130, show i * D < 2 ^ w by omega, show TB + i * D < 2 ^ w by omega,
      show kk x - (D + 1) < 2 ^ w by omega, show a1 < 2 ^ w by omega, a1])
  set s3 := setR s2 138 a1
  have q4 := run_assign (w := w) (p := p) (ω := ω) (r := 139) (st := s3) (e := adr 131 137)
    (v := a2) (by simp [s3, s2, s1, setR, adr, Expr.eval, BinOp.eval, hR.r105, hR.r102, hR.r111,
      h131, show x * D < 2 ^ w by omega, show TB + x * D < 2 ^ w by omega,
      show kk i - (D + 1) < 2 ^ w by omega, show a2 < 2 ^ w by omega, a2])
  set s4 := setR s3 139 a2
  have hv1 : st.rmem a1 = (kk x : ℝ) * A i := by
    rw [hin.tab i hi _ (by omega), show D + 1 + (kk x - (D + 1)) = kk x by omega]
  have hv2 : st.rmem a2 = (kk i : ℝ) * A x := by
    rw [hin.tab x hx _ (by omega), show D + 1 + (kk i - (D + 1)) = kk i by omega]
  have l1 : ∀ s : State, s.regs 138 = a1 → s.rmem = st.rmem →
      (ldR 138).eval w s = some ((kk x : ℝ) * A i) := fun s h hm => by
    simp [ldR, RExpr.eval, Expr.eval, h, hm, hv1]
  have l2 : ∀ s : State, s.regs 139 = a2 → s.rmem = st.rmem →
      (ldR 139).eval w s = some ((kk i : ℝ) * A x) := fun s h hm => by
    simp [ldR, RExpr.eval, Expr.eval, h, hm, hv2]
  -- 5, 6: the time comparisons
  have q5 := run_assign (w := w) (p := p) (ω := ω) (r := 133) (st := s4)
    (e := .rlt (ldR 138) (ldR 139)) (v := ind ((kk x : ℝ) * A i < kk i * A x))
    (rltE_eval hw0 (l1 s4 (by simp [s4, s3, setR]) rfl) (l2 s4 (by simp [s4, setR]) rfl))
  set s5 := setR s4 133 (ind ((kk x : ℝ) * A i < kk i * A x))
  have q6 := run_assign (w := w) (p := p) (ω := ω) (r := 134) (st := s5)
    (e := .bin .mul (.rle (ldR 138) (ldR 139)) (.rle (ldR 139) (ldR 138)))
    (v := ind ((kk x : ℝ) * A i = kk i * A x))
    (rleE_eval hw1 hw0 (l1 s5 (by simp [s5, s4, s3, setR]) rfl)
      (l2 s5 (by simp [s5, s4, setR]) rfl))
  set s6 := setR s5 134 (ind ((kk x : ℝ) * A i = kk i * A x))
  -- 7: the tie
  have r131 : s6.regs 131 = x := by simp [s6, s5, s4, s3, s2, s1, setR, h131]
  have r130 : s6.regs 130 = i := by simp [s6, s5, s4, s3, s2, s1, setR, h130]
  have r103 : s6.regs 103 = R := by simp [s6, s5, s4, s3, s2, s1, setR, hR.r103]
  have hm6 : s6.mem = st.mem := rfl
  have F : ∀ f j r, f < 4 → j < N → s6.regs r = j →
      (fld f r).eval w s6 = some (st.mem (R + (4 * j + f))) := fun f j r hf hj hr =>
    fld_eval h4 r103 hr hf (b0 j hj f hf)
  have e3 := lexE_eval (Q := x < i) hw1 (F 3 x 131 (by omega) hx r131) (F 3 i 130 (by omega) hi r130)
    (by rw [ltE_eval (a := 131) (b := 130) hw1, r131, r130])
  have e2 := lexE_eval hw1 (F 1 x 131 (by omega) hx r131) (F 1 i 130 (by omega) hi r130) e3
  have e1 := lexE_eval hw1 (F 0 x 131 (by omega) hx r131) (F 0 i 130 (by omega) hi r130) e2
  simp only [add_zero] at e1
  rw [cpx, cpi, edx, edi, kdx, kdi] at e1
  have q7 := run_assign (w := w) (p := p) (ω := ω) (r := 135) (st := s6) (e := tieE)
    (v := ind (tieP kd ed cp x i)) (by
      have : (4 * x + 0) = 4 * x := rfl
      simp only [tieE]
      simpa [tieP] using e1)
  set s7 := setR s6 135 (ind (tieP kd ed cp x i))
  -- 8: the count
  have hcv := cmp_val' (kd := kd) (ed := ed) (kk := kk) (cp := cp) hin.A_pos x i
  have hcl := ind_le (keyR (qOf kk A) kd ed cp x < keyR (qOf kk A) kd ed cp i)
  have q8 := run_assign (w := w) (p := p) (ω := ω) (r := 132) (st := s7)
    (e := .bin .add (.reg 132) (.bin .add (.reg 133) (.bin .mul (.reg 134) (.reg 135))))
    (v := c + ind (keyR (qOf kk A) kd ed cp x < keyR (qOf kk A) kd ed cp i))
    (by
      have hb1 := ind_le ((kk x : ℝ) * A i = kk i * A x)
      have hb2 := ind_le (tieP kd ed cp x i)
      have hm : ind ((kk x : ℝ) * A i = kk i * A x) * ind (tieP kd ed cp x i) < 2 ^ w := by
        have : ind ((kk x : ℝ) * A i = kk i * A x) * ind (tieP kd ed cp x i) ≤ 1 * 1 :=
          Nat.mul_le_mul hb1 hb2
        omega
      have r132 : s7.regs 132 = c := by simp [s7, s6, s5, s4, s3, s2, s1, setR, h132]
      have r133 : s7.regs 133 = ind ((kk x : ℝ) * A i < kk i * A x) := by
        simp [s7, s6, s5, setR]
      have r134 : s7.regs 134 = ind ((kk x : ℝ) * A i = kk i * A x) := by simp [s7, s6, setR]
      have r135 : s7.regs 135 = ind (tieP kd ed cp x i) := by simp [s7, setR]
      simp only [Expr.eval, BinOp.eval, r132, r133, r134, r135, hm, ite_true, hcv]
      simp [show ind (keyR (qOf kk A) kd ed cp x < keyR (qOf kk A) kd ed cp i) < 2 ^ w by omega,
        show c + ind (keyR (qOf kk A) kd ed cp x < keyR (qOf kk A) kd ed cp i) < 2 ^ w by omega])
  set s8 := setR s7 132 (c + ind (keyR (qOf kk A) kd ed cp x < keyR (qOf kk A) kd ed cp i))
  have q9 := run_assign (w := w) (p := p) (ω := ω) (r := 131) (st := s8)
    (e := .bin .add (.reg 131) (.const 1)) (v := x + 1)
    (by
      have r : s8.regs 131 = x := by simp [s8, s7, setR, r131]
      simp [Expr.eval, BinOp.eval, r, hw1, show x + 1 < 2 ^ w by omega])
  set s9 := setR s8 131 (x + 1)
  have hrun := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq q9)))))))
  refine ⟨s9, _, hrun, ?_, by simp [s9, s8, setR], by simp [s9, setR],
    fun r a b c d e f g h k => ?_, rfl, rfl⟩
  · simp only [fld, adr, ldR, tieE, Expr.size, RExpr.size]; norm_num
  · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, setR, Function.update_of_ne, a, b, c, d, e, f, g,
      h, k]

/-! ## The ranking sort -/

/-- The inner counting loop. -/
def cLoop : Stmt := .loop (.bin .lt (.reg 131) (.reg 100)) cBody

/-- Outer body: count the records before `i`, store `i` at `OA + count`, next `i`. -/
def sBody : Stmt :=
  .seq (.assign 131 (.const 0)) <| .seq (.assign 132 (.const 0)) <| .seq cLoop <|
  .seq (.store (.bin .add (.reg 106) (.reg 132)) (.reg 130))
    (.assign 130 (.bin .add (.reg 130) (.const 1)))

/-- **The ranking sort** (`OA` in register `106`). -/
def sortProg : Stmt := .seq (.assign 130 (.const 0)) (.loop (.bin .lt (.reg 130) (.reg 100)) sBody)

/-- The total key of the records. -/
abbrev keyM (kd ed kk cp : ℕ → ℕ) (A : ℕ → ℝ) : ℕ → ℝ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))) :=
  keyR (qOf kk A) kd ed cp

lemma card_range_succ_filter (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    ((Finset.range (x + 1)).filter P).card = ((Finset.range x).filter P).card + ind (P x) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  unfold ind
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem cLoop_run (hw : 3 ≤ w) {N D R TB : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ} {i : ℕ}
    (hi : i < N) (hRw : R + 4 * N < 2 ^ w) (hTw : TB + N * D < 2 ^ w) :
    ∀ (k x : ℕ) (st : State), x + k = N → CmpRegs st N D R TB →
      SortIn st N D R TB kd ed kk cp A → st.regs 130 = i → st.regs 131 = x →
      st.regs 132 = ((Finset.range x).filter (fun y => keyM kd ed kk cp A y <
        keyM kd ed kk cp A i)).card →
      ∃ st' cc, Run w p cLoop st ω st' cc ∧ cc ≤ 204 * k + 4 ∧
        st'.regs 132 = rank (keyM kd ed kk cp A) N i ∧
        (∀ r, r ≠ 131 → r ≠ 132 → r ≠ 133 → r ≠ 134 → r ≠ 135 → r ≠ 136 → r ≠ 137 →
          r ≠ 138 → r ≠ 139 → st'.regs r = st.regs r) ∧
        st'.mem = st.mem ∧ st'.rmem = st.rmem := by
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  intro k
  induction k with
  | zero =>
    intro x st hxk hR _ _ h131 h132
    refine ⟨st, _, Run.loop_exit (by simp [Expr.eval, BinOp.eval, h131, hR.r100,
      show ¬ x < N by omega, show (0 : ℕ) < 2 ^ w by omega]), by simp [Expr.size], ?_,
      fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl⟩
    rw [h132, rank, show x = N by omega]
  | succ k ih =>
    intro x st hxk hR hin h130 h131 h132
    have hx : x < N := by omega
    have hcard : ((Finset.range x).filter (fun y => keyM kd ed kk cp A y <
        keyM kd ed kk cp A i)).card ≤ x :=
      (Finset.card_filter_le _ _).trans (by simp)
    obtain ⟨s1, c1, q1, hc1, h132', h131', hrg1, hm1, hrm1⟩ :=
      cBody_run (p := p) (ω := ω) hw hR hin h130 h131 h132 hx hi (by omega) hRw hTw
    have hrg1' : ∀ r, r ≠ 130 → r ≠ 131 → r ≠ 132 → r ≠ 133 → r ≠ 134 → r ≠ 135 → r ≠ 136 →
        r ≠ 137 → r ≠ 138 → r ≠ 139 → s1.regs r = st.regs r :=
      fun r _ b c d e f g h k l => hrg1 r b c d e f g h k l
    obtain ⟨st', c', hr, hc', h132'', hrg', hm', hrm'⟩ := ih (x + 1) s1 (by omega)
      (cmpRegs_of hR hrg1') ⟨by rw [hm1]; exact hin.recs, by rw [hrm1]; exact hin.tab,
        hin.kk_lo, hin.kk_hi, hin.A_pos⟩
      (by rw [hrg1 130 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), h130]) h131'
      (by rw [h132', card_range_succ_filter])
    have hg : (Expr.bin .lt (.reg 131) (.reg 100)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h131, hR.r100, hx, hw1]
    refine ⟨st', _, Run.loop_iter hg one_ne_zero q1 hr, ?_, h132'',
      fun r a b c d e f g h k => by rw [hrg' r a b c d e f g h k, hrg1 r a b c d e f g h k],
      by rw [hm', hm1], by rw [hrm', hrm1]⟩
    simp only [Expr.size] at hc' ⊢; omega

/-- The sort's layout. -/
structure SortLayout (w N D R TB OA : ℕ) : Prop where
  hN : N < 2 ^ w
  hR : R + 4 * N ≤ OA
  hO : OA + N < 2 ^ w
  hT : TB + N * D < 2 ^ w

theorem sort_loop_run (hw : 3 ≤ w) {N D R TB OA : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ}
    (hL : SortLayout w N D R TB OA) :
    ∀ (k j : ℕ) (st : State), j + k = N → CmpRegs st N D R TB → st.regs 106 = OA →
      SortIn st N D R TB kd ed kk cp A → st.regs 130 = j →
      ∃ st' cc, Run w p (.loop (.bin .lt (.reg 130) (.reg 100)) sBody) st ω st' cc ∧
        cc ≤ k * (204 * N + 30) + 4 ∧
        (∀ x, j ≤ x → x < N → st'.mem (OA + rank (keyM kd ed kk cp A) N x) = x) ∧
        (∀ a, (∀ x, j ≤ x → x < N → a ≠ OA + rank (keyM kd ed kk cp A) N x) →
          st'.mem a = st.mem a) ∧
        st'.rmem = st.rmem ∧
        (∀ r, r < 130 ∨ 139 < r → st'.regs r = st.regs r) := by
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hkey : Function.Injective (keyM kd ed kk cp A) := keyR_inj (qOf kk A) kd ed cp
  have hRw : R + 4 * N < 2 ^ w := by have := hL.hR; have := hL.hO; omega
  intro k
  induction k with
  | zero =>
    intro j st hjk hR _ _ h130
    refine ⟨st, _, Run.loop_exit (by simp [Expr.eval, BinOp.eval, h130, hR.r100,
      show ¬ j < N by omega, show (0 : ℕ) < 2 ^ w by omega]), by simp [Expr.size],
      fun x hx hxN => absurd hxN (by omega), fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro j st hjk hR h106 hin h130
    have hj : j < N := by omega
    have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 131) (st := st) (e := .const 0) (v := 0)
      (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
    set s1 := setR st 131 0
    have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 132) (st := s1) (e := .const 0) (v := 0)
      (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
    set s2 := setR s1 132 0
    have hrg2 : ∀ r, r ≠ 131 → r ≠ 132 → s2.regs r = st.regs r := fun r a b => by
      simp [s2, s1, setR, Function.update_of_ne a, Function.update_of_ne b]
    obtain ⟨s3, c3, q3, hc3, h132, hrg3, hm3, hrm3⟩ := cLoop_run (p := p) (ω := ω) (A := A)
      (kd := kd) (ed := ed) (kk := kk) (cp := cp) hw hj hRw hL.hT N 0 s2 (by omega)
      (cmpRegs_of hR (fun r _ b c _ _ _ _ _ _ _ => hrg2 r b c)) (sortIn_of hin rfl rfl)
      (by rw [hrg2 130 (by omega) (by omega), h130]) (by simp [s2, s1, setR])
      (by simp [s2, setR])
    have hrk := rank_lt (key := keyM kd ed kk cp A) hj
    set a0 := OA + rank (keyM kd ed kk cp A) N j
    have r3 : ∀ r, r < 130 ∨ 139 < r → s3.regs r = st.regs r := fun r hr => by
      rw [hrg3 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega), hrg2 r (by omega) (by omega)]
    have r130 : s3.regs 130 = j := by
      rw [hrg3 130 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega), hrg2 130 (by omega) (by omega), h130]
    have q4 : Run w p (.store (.bin .add (.reg 106) (.reg 132)) (.reg 130)) s3 ω
        { s3 with mem := Function.update s3.mem a0 j, touched := s3.touch a0 } 5 := by
      have := Run.store (w := w) (p := p) (ω := ω) (st := s3)
        (a := .bin .add (.reg 106) (.reg 132)) (e := .reg 130) (x := a0) (v := j)
        (by simp [Expr.eval, BinOp.eval, h132, r3 106 (by omega), h106, a0,
          show OA + rank (keyM kd ed kk cp A) N j < 2 ^ w by have := hL.hO; omega])
        (by simp [Expr.eval, r130])
      simpa [Expr.size] using this
    set s4 : State := { s3 with mem := Function.update s3.mem a0 j, touched := s3.touch a0 }
    have q5 := run_assign (w := w) (p := p) (ω := ω) (r := 130) (st := s4)
      (e := .bin .add (.reg 130) (.const 1)) (v := j + 1)
      (by simp [s4, Expr.eval, BinOp.eval, r130, hw1, show j + 1 < 2 ^ w by omega])
    set s5 := setR s4 130 (j + 1)
    have hm5 : ∀ a, a ≠ a0 → s5.mem a = st.mem a := fun a ha => by
      simp [s5, s4, setR, Function.update_of_ne ha, hm3, s2, s1]
    have r5 : ∀ r, r < 130 ∨ 139 < r → s5.regs r = st.regs r := fun r hr => by
      simp only [s5, s4, setR]; rw [Function.update_of_ne (by omega)]; exact r3 r hr
    obtain ⟨st', c', hr, hc', hout, hoth, hrm', hrg'⟩ := ih (j + 1) s5 (by omega)
      (cmpRegs_of hR (fun r a _ _ _ _ _ _ _ _ _ => r5 r (by
        rcases Nat.lt_or_ge r 130 with h | h
        · exact Or.inl h
        · right; omega)))
      (by rw [r5 106 (by omega), h106])
      ⟨fun x hx => by
          have hne : ∀ f, f < 4 → R + (4 * x + f) ≠ a0 := fun f hf => by
            have := hL.hR; omega
          rw [hm5 _ (by simpa using hne 0 (by omega)), hm5 _ (hne 1 (by omega)),
            hm5 _ (hne 2 (by omega)), hm5 _ (hne 3 (by omega))]
          exact hin.recs x hx,
        by simp only [s5, s4, setR]; rw [hrm3]; exact hin.tab, hin.kk_lo, hin.kk_hi, hin.A_pos⟩
      (by simp [s5, setR])
    have hg : (Expr.bin .lt (.reg 130) (.reg 100)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h130, hR.r100, hj, hw1]
    have hbody : Run w p sBody st ω s5 _ := q1.seq (q2.seq (q3.seq (q4.seq q5)))
    refine ⟨st', _, Run.loop_iter hg one_ne_zero hbody hr, ?_, fun x hx hxN => ?_,
      fun a ha => ?_, by rw [hrm']; simp [s5, s4, setR, hrm3, s2, s1], fun r hr => ?_⟩
    · simp only [Expr.size] at hc' hc3 ⊢
      have : (k + 1) * (204 * N + 30) = k * (204 * N + 30) + (204 * N + 30) := by ring
      nlinarith
    · rcases Nat.eq_or_lt_of_le hx with hjx | hjx
      · subst hjx
        rw [hoth _ (fun y hy hyN h => by
          have := rank_inj hkey hj hyN (by omega)
          omega)]
        simp [s5, s4, setR, a0]
      · exact hout x (by omega) hxN
    · rw [hoth a (fun y hy hyN => ha y (by omega) hyN), hm5 a (ha j le_rfl hj)]
    · rw [hrg' r hr, r5 r hr]

/-- **The ranking sort, run.** Afterwards `OA + r` holds the record of sorted position `r`
(`pos`), for every `r < N`; word memory outside `[OA, OA + N)`, real memory and the registers outside
`130–139` are unchanged; cost `≤ N (204 N + 30) + 7`. -/
theorem sortProg_run (hw : 3 ≤ w) {N D R TB OA : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ}
    (hL : SortLayout w N D R TB OA) (st : State) (hR : CmpRegs st N D R TB)
    (h106 : st.regs 106 = OA) (hin : SortIn st N D R TB kd ed kk cp A) :
    ∃ st' cc, Run w p sortProg st ω st' cc ∧ cc ≤ N * (204 * N + 30) + 7 ∧
      (∀ r < N, st'.mem (OA + r) = pos (keyM kd ed kk cp A) N r) ∧
      (∀ a, (a < OA ∨ OA + N ≤ a) → st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧
      (∀ r, r < 130 ∨ 139 < r → st'.regs r = st.regs r) := by
  have hkey : Function.Injective (keyM kd ed kk cp A) := keyR_inj (qOf kk A) kd ed cp
  have q0 := run_assign (w := w) (p := p) (ω := ω) (r := 130) (st := st) (e := .const 0) (v := 0)
    (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by have := hL.hO; omega])
  set s0 := setR st 130 0
  have r0 : ∀ r, r < 130 ∨ 139 < r → s0.regs r = st.regs r := fun r hr => by
    simp only [s0, setR]; rw [Function.update_of_ne (by omega)]
  obtain ⟨st', c, hr, hc, hout, hoth, hrm, hrg⟩ := sort_loop_run (p := p) (ω := ω) hw hL N 0 s0
    (by omega) (cmpRegs_of hR (fun r a _ _ _ _ _ _ _ _ _ => r0 r (by
        rcases Nat.lt_or_ge r 130 with h | h
        · exact Or.inl h
        · right; omega))) (by rw [r0 106 (by omega), h106]) (sortIn_of hin rfl rfl)
    (by simp [s0, setR])
  refine ⟨st', _, q0.seq hr, by simp only [Expr.size] at hc ⊢; omega, fun r hr' => ?_,
    fun a ha => ?_, hrm, fun r hr' => by rw [hrg r hr', r0 r hr']⟩
  · have hp := pos_spec hkey hr'
    have := hout _ (Nat.zero_le _) hp.1
    rw [hp.2] at this; exact this
  · rw [hoth a (fun x _ hx => by have := rank_lt (key := keyM kd ed kk cp A) hx; omega)]
    rfl

end

end ExactMinCut.Section08.RecoverSort

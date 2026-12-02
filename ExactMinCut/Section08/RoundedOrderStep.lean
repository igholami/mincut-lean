import Mathlib
import ExactMinCut.Section08.RoundedOrderMath
import ExactMinCut.Section08.RecoverSort

/-!
# §8.3 ordering of the events by a bottom-up merge sort: program and merge step

Paper reference: §8.3 ("Two physical times are compared by comparing the stored registers
`k₁A₂` and `k₂A₁`. Initial-tree edges precede ordinary occurrences at the same time, and the
identifiers resolve the remaining ties.").

`msortProg` replaces the quadratic ranking sort `RecoverSort.sortProg` by a bottom-up merge sort
that uses the same verified key comparison (`RecoverSort.cBody`, two table loads and the tie
words). It leaves the same layout as the ranking sort: `OA + r` holds `pos key N r`, the record at
sorted position `r` (`msortProg_run`), so the passes of `RecoverPass` apply unchanged.

**Program.** Registers: `100 = N`, `106 = OA`, `107 = AL` (an `N`-word scratch buffer), the
comparison's `130–139`, and `170–177` (`170` counter, `171` width `W`, `172–174` the block
`lo, mid, hi`, `175, 176` the two heads, `177` the output position).

* `initLoop`: `OA + t ← t`.
* `passLoop`: while `W < N`: merge every aligned pair of `W`-blocks of `[OA, OA + N)` into
  `[AL, AL + N)` (`blkLoop`, `mLoop`, `mStep`), copy back (`copyLoop`), `W ← 2W`.

**Cost.** `msortCost N = ⌈log₂ N⌉ (370 N + 40) + 16 N + 20` (`msortProg_run`): `O(N log N)`,
against `N (204 N + 30) + 7` for the ranking sort. Only word memory in `[OA, OA + N)` and
`[AL, AL + N)` and the registers `130–139`, `170–177` are written; real memory is unchanged.

**Relation to the paper.** The paper's Lemma 8.4 does not sort at all (one KKT minimum-spanning-tree
computation per pass). The keys are real (`L k/(2D 2^r κ_f)` with real capacities in `κ_f`), so a
linear-time ordering in the comparison–addition model is not available in general; this file
gives the `O(N log N)` comparison ordering.
-/

namespace ExactMinCut.Section08.RoundedOrder

open ExactMinCut.Model ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame ExactMinCut.Section08.RecoverSort

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-! ## The program -/

/-- `mem[reg b + reg r]`. -/
def ldE (b r : ℕ) : Expr := .load (.bin .add (.reg b) (.reg r))

/-- `r ← r + 1`. -/
def incR (r : ℕ) : Stmt := .assign r (.bin .add (.reg r) (.const 1))

/-- Emit the head in register `q`: `mem[AL + t] ← mem[OA + q]; q += 1; t += 1`. -/
def takeQ (q : ℕ) : Stmt :=
  .seq (.store (.bin .add (.reg 107) (.reg 177)) (ldE 106 q)) (.seq (incR q) (incR 177))

/-- Compare the two heads and emit the smaller. -/
def cmpLR : Stmt :=
  .seq (.assign 131 (ldE 106 175)) <| .seq (.assign 130 (ldE 106 176)) <|
  .seq (.assign 132 (.const 0)) <| .seq cBody (.cond (.reg 132) (takeQ 175) (takeQ 176))

/-- One merge step. -/
def mStep : Stmt :=
  .cond (.bin .lt (.reg 175) (.reg 173)) (.cond (.bin .lt (.reg 176) (.reg 174)) cmpLR (takeQ 175))
    (takeQ 176)

/-- Merge `[lo, mid)` and `[mid, hi)`. -/
def mLoop : Stmt := .loop (.bin .lt (.reg 177) (.reg 174)) mStep

/-- `min a b` as `a − (a − b)`. -/
def minE (a b : Expr) : Expr := .bin .sub a (.bin .sub a b)

/-- One block: `mid = min(lo + W, N)`, `hi = min(lo + 2W, N)`, merge, `lo ← hi`. -/
def blkBody : Stmt :=
  .seq (.assign 173 (minE (.bin .add (.reg 172) (.reg 171)) (.reg 100))) <|
  .seq (.assign 174 (minE (.bin .add (.reg 172) (.bin .add (.reg 171) (.reg 171))) (.reg 100))) <|
  .seq (.assign 175 (.reg 172)) <| .seq (.assign 176 (.reg 173)) <| .seq (.assign 177 (.reg 172)) <|
  .seq mLoop (.assign 172 (.reg 174))

/-- All blocks of one pass. -/
def blkLoop : Stmt := .loop (.bin .lt (.reg 172) (.reg 100)) blkBody

/-- Copy the buffer back. -/
def copyLoop : Stmt := .loop (.bin .lt (.reg 170) (.reg 100))
  (.seq (.store (.bin .add (.reg 106) (.reg 170)) (ldE 107 170)) (incR 170))

/-- One pass. -/
def passBody : Stmt :=
  .seq (.assign 172 (.const 0)) <| .seq blkLoop <| .seq (.assign 170 (.const 0)) <|
  .seq copyLoop (.assign 171 (.bin .add (.reg 171) (.reg 171)))

/-- All passes. -/
def passLoop : Stmt := .loop (.bin .lt (.reg 171) (.reg 100)) passBody

/-- The identity layout. -/
def initLoop : Stmt := .loop (.bin .lt (.reg 170) (.reg 100))
  (.seq (.store (.bin .add (.reg 106) (.reg 170)) (.reg 170)) (incR 170))

/-- **The merge sort.** -/
def msortProg : Stmt :=
  .seq (.assign 170 (.const 0)) <| .seq initLoop <| .seq (.assign 171 (.const 1)) passLoop

/-- The cost bound. -/
def msortCost (N : ℕ) : ℕ := Nat.clog 2 N * (370 * N + 40) + 16 * N + 20

/-! ## Helpers -/

/-- Memory write. -/
def wM (st : State) (a v : ℕ) : State :=
  { st with mem := Function.update st.mem a v, touched := st.touch a }

lemma run_store {a e : Expr} {st : State} {x v : ℕ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) : Run w p (.store a e) st ω (wM st x v) (a.size + e.size + 1) :=
  Run.store ha he

lemma incR_run {st : State} {r x : ℕ} (h : st.regs r = x) (hx : x + 1 < 2 ^ w) :
    Run w p (incR r) st ω (setR st r (x + 1)) 4 :=
  run_assign (by simp [Expr.eval, BinOp.eval, h, hx, show 1 < 2 ^ w by omega])

lemma addE_eval {st : State} {a b x y : ℕ} (ha : st.regs a = x) (hb : st.regs b = y)
    (h : x + y < 2 ^ w) : (Expr.bin .add (.reg a) (.reg b)).eval w st = some (x + y) := by
  simp [Expr.eval, BinOp.eval, ha, hb, h]

lemma ldE_eval {st : State} {b r x y : ℕ} (hb : st.regs b = x) (hr : st.regs r = y)
    (h : x + y < 2 ^ w) : (ldE b r).eval w st = some (st.mem (x + y)) := by
  simp [ldE, Expr.eval, BinOp.eval, hb, hr, h]

lemma minE_eval {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (hx : x < 2 ^ w) : (minE a b).eval w st = some (min x y) := by
  simp [minE, Expr.eval, BinOp.eval, ha, hb, show x - y < 2 ^ w by omega,
    show x - (x - y) < 2 ^ w by omega]
  omega

lemma regE_eval {st : State} {r x : ℕ} (h : st.regs r = x) : (Expr.reg r).eval w st = some x := by
  simp [Expr.eval, h]

lemma constE_eval {st : State} {k : ℕ} (h : k < 2 ^ w) : (Expr.const k).eval w st = some k := by
  simp [Expr.eval, h]

lemma ltR_eval {st : State} {a b x y : ℕ} (hw : 1 < 2 ^ w) (ha : st.regs a = x)
    (hb : st.regs b = y) : (Expr.bin .lt (.reg a) (.reg b)).eval w st = some (ind (x < y)) := by
  rw [ltE_eval hw, ha, hb]

lemma ind_eq_zero {P : Prop} [Decidable P] (h : ¬ P) : ind P = 0 := by simp [ind, h]

lemma ind_ne_zero {P : Prop} [Decidable P] (h : P) : ind P ≠ 0 := by simp [ind, h]

lemma ite_ne0 {α : Type*} {v : ℕ} {a b : α} (h : v ≠ 0) : (if v = 0 then a else b) = b := by
  simp [h]

lemma ite_eq0 {α : Type*} {v : ℕ} {a b : α} (h : v = 0) : (if v = 0 then a else b) = a := by
  simp [h]

/-- The layout: records below `OA`, the sorted array `[OA, OA + N)`, the buffer
`[AL, AL + N)`. -/
structure MLay (w N D R TB OA AL : ℕ) : Prop where
  hR : R + 4 * N ≤ OA
  hO : OA + N ≤ AL
  hA : AL + N < 2 ^ w
  hT : TB + N * D < 2 ^ w

/-- The parameter registers. -/
structure MRegs (st : State) (N D R TB OA AL : ℕ) : Prop where
  cmp : CmpRegs st N D R TB
  r106 : st.regs 106 = OA
  r107 : st.regs 107 = AL

lemma mRegs_of {st st' : State} {N D R TB OA AL : ℕ} (h : MRegs st N D R TB OA AL)
    (hr : ∀ r, r < 130 → st'.regs r = st.regs r) : MRegs st' N D R TB OA AL :=
  ⟨⟨by rw [hr 100 (by omega)]; exact h.cmp.r100, by rw [hr 102 (by omega)]; exact h.cmp.r102,
    by rw [hr 103 (by omega)]; exact h.cmp.r103, by rw [hr 105 (by omega)]; exact h.cmp.r105,
    by rw [hr 111 (by omega)]; exact h.cmp.r111⟩,
   by rw [hr 106 (by omega)]; exact h.r106, by rw [hr 107 (by omega)]; exact h.r107⟩

lemma sortIn_low {st st' : State} {N D R TB OA : ℕ} {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ}
    (h : SortIn st N D R TB kd ed kk cp A) (hR : R + 4 * N ≤ OA)
    (hm : ∀ a, a < OA → st'.mem a = st.mem a) (hrm : st'.rmem = st.rmem) :
    SortIn st' N D R TB kd ed kk cp A :=
  ⟨fun j hj => by
      rw [hm _ (by omega), hm _ (by omega), hm _ (by omega), hm _ (by omega)]
      exact h.recs j hj,
   by rw [hrm]; exact h.tab, h.kk_lo, h.kk_hi, h.A_pos⟩

lemma upd_shift (M : ℕ → ℕ) (AL t v : ℕ) :
    (fun s => Function.update M (AL + t) v (AL + s)) = Function.update (fun s => M (AL + s)) t v := by
  funext s
  by_cases h : s = t
  · subst h; simp
  · rw [Function.update_of_ne (by omega), Function.update_of_ne h]

lemma six_N {w N D R TB OA AL : ℕ} (hL : MLay w N D R TB OA AL) : 6 * N < 2 ^ w := by
  have := hL.hR; have := hL.hO; have := hL.hA; omega

/-! ## Emitting a head -/

theorem takeQ_run {st : State} {q AL OA x t : ℕ} (hq : q ≠ 177) (h107 : st.regs 107 = AL)
    (h106 : st.regs 106 = OA) (hqx : st.regs q = x) (h177 : st.regs 177 = t)
    (b1 : AL + t < 2 ^ w) (b2 : OA + x < 2 ^ w) (b3 : x + 1 < 2 ^ w) (b4 : t + 1 < 2 ^ w) :
    ∃ st' c, Run w p (takeQ q) st ω st' c ∧ c ≤ 20 ∧
      st'.mem = Function.update st.mem (AL + t) (st.mem (OA + x)) ∧ st'.regs q = x + 1 ∧
      st'.regs 177 = t + 1 ∧ (∀ r, r ≠ q → r ≠ 177 → st'.regs r = st.regs r) ∧
      st'.rmem = st.rmem := by
  have q1 := run_store (p := p) (ω := ω) (a := .bin .add (.reg 107) (.reg 177)) (e := ldE 106 q)
    (st := st) (addE_eval (w := w) h107 h177 b1) (ldE_eval (w := w) h106 hqx b2)
  set s1 := wM st (AL + t) (st.mem (OA + x))
  have q2 := incR_run (p := p) (ω := ω) (st := s1) (r := q) (x := x) (by simp [s1, wM, hqx]) b3
  set s2 := setR s1 q (x + 1)
  have q3 := incR_run (p := p) (ω := ω) (st := s2) (r := 177) (x := t)
    (by simp [s2, s1, setR, wM, Function.update_of_ne (Ne.symm hq), h177]) b4
  refine ⟨_, _, q1.seq (q2.seq q3), by simp [ldE, Expr.size], by simp [setR, s2, s1, wM],
    by simp [setR, s2, Function.update_of_ne hq], by simp [setR],
    fun r h1 h2 => by simp [setR, s2, s1, wM, Function.update_of_ne h1, Function.update_of_ne h2],
    by simp [setR, s2, s1, wM]⟩

/-! ## One merge step -/

set_option maxHeartbeats 1600000 in
theorem mStep_run (hw : 3 ≤ w) {N D R TB OA AL : ℕ} (hL : MLay w N D R TB OA AL)
    {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ} {S : ℕ → ℕ} {mid hi i j : ℕ} {st : State}
    (hR : MRegs st N D R TB OA AL) (hin : SortIn st N D R TB kd ed kk cp A)
    (hS : ∀ s < N, st.mem (OA + s) = S s) (hSi : i < mid → S i < N) (hSj : j < hi → S j < N)
    (h173 : st.regs 173 = mid) (h174 : st.regs 174 = hi) (h175 : st.regs 175 = i)
    (h176 : st.regs 176 = j) (h177 : st.regs 177 = i + j - mid)
    (him : i ≤ mid) (hmj : mid ≤ j) (hjh : j ≤ hi) (hhN : hi ≤ N) (ht : i + j - mid < hi) :
    ∃ st' c, Run w p mStep st ω st' c ∧ c ≤ 262 ∧
      ((i < mid ∧ (hi ≤ j ∨ keyM kd ed kk cp A (S i) < keyM kd ed kk cp A (S j)) ∧
          st'.mem = Function.update st.mem (AL + (i + j - mid)) (S i) ∧
          st'.regs 175 = i + 1 ∧ st'.regs 176 = j) ∨
       (¬ (i < mid ∧ (hi ≤ j ∨ keyM kd ed kk cp A (S i) < keyM kd ed kk cp A (S j))) ∧ j < hi ∧
          st'.mem = Function.update st.mem (AL + (i + j - mid)) (S j) ∧
          st'.regs 175 = i ∧ st'.regs 176 = j + 1)) ∧
      st'.regs 177 = i + j - mid + 1 ∧
      (∀ r, (r < 130 ∨ 139 < r) → r ≠ 175 → r ≠ 176 → r ≠ 177 → st'.regs r = st.regs r) ∧
      st'.rmem = st.rmem := by
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h6 := six_N hL; have hO := hL.hO; have hA := hL.hA; have hRO := hL.hR
  have g1 := ltR_eval (w := w) hw1 h175 h173
  have g2 := ltR_eval (w := w) hw1 h176 h174
  by_cases hA' : i < mid
  · by_cases hB : j < hi
    · -- compare the two heads
      have hSi' : st.mem (OA + i) = S i := hS i (by omega)
      have hSj' : st.mem (OA + j) = S j := hS j (by omega)
      have e1 : (ldE 106 175).eval w st = some (S i) := by
        rw [ldE_eval (w := w) hR.r106 h175 (by omega), hSi']
      have q1 := run_assign (p := p) (ω := ω) (r := 131) e1
      set s1 := setR st 131 (S i)
      have r1a : s1.regs 106 = OA := by simp [s1, setR, hR.r106]
      have r1b : s1.regs 176 = j := by simp [s1, setR, h176]
      have e2 : (ldE 106 176).eval w s1 = some (S j) := by
        rw [ldE_eval (w := w) r1a r1b (by omega)]; simp [s1, setR, hSj']
      have q2 := run_assign (p := p) (ω := ω) (r := 130) e2
      set s2 := setR s1 130 (S j)
      have q3 := run_assign (p := p) (ω := ω) (r := 132) (st := s2)
        (constE_eval (w := w) (k := 0) (by omega))
      set s3 := setR s2 132 0
      have hr3 : ∀ r, r ≠ 130 → r ≠ 131 → r ≠ 132 → s3.regs r = st.regs r := fun r a b c => by
        simp [s3, s2, s1, setR, Function.update_of_ne a, Function.update_of_ne b,
          Function.update_of_ne c]
      have r130 : s3.regs 130 = S j := by simp [s3, s2, setR]
      have r131 : s3.regs 131 = S i := by simp [s3, s2, s1, setR]
      have r132 : s3.regs 132 = 0 := by simp [s3, setR]
      obtain ⟨s4, c4, q4, hc4, h132', -, hrg4, hm4, hrm4⟩ := cBody_run (p := p) (ω := ω) hw
        (cmpRegs_of hR.cmp (fun r a b c _ _ _ _ _ _ _ => hr3 r a b c)) (sortIn_of hin rfl rfl)
        r130 r131 r132 (hSi hA') (hSj hB) (by omega) (by omega) hL.hT
      have hr4 : ∀ r, (r < 130 ∨ 139 < r) → s4.regs r = st.regs r := fun r hr => by
        rw [hrg4 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega), hr3 r (by omega) (by omega) (by omega)]
      have hm4' : s4.mem = st.mem := hm4.trans rfl
      have hrm4' : s4.rmem = st.rmem := hrm4.trans rfl
      have e4 : (Expr.reg 132).eval w s4 =
          some (0 + ind (keyM kd ed kk cp A (S i) < keyM kd ed kk cp A (S j))) :=
        regE_eval (w := w) h132'
      have r4a : s4.regs 107 = AL := by rw [hr4 107 (by omega)]; exact hR.r107
      have r4b : s4.regs 106 = OA := by rw [hr4 106 (by omega)]; exact hR.r106
      have r4c : s4.regs 175 = i := by rw [hr4 175 (by omega)]; exact h175
      have r4d : s4.regs 176 = j := by rw [hr4 176 (by omega)]; exact h176
      have r4e : s4.regs 177 = i + j - mid := by rw [hr4 177 (by omega)]; exact h177
      by_cases hk : keyM kd ed kk cp A (S i) < keyM kd ed kk cp A (S j)
      · obtain ⟨s5, c5, q5, hc5, hm5, h175', h177', hrg5, hrm5⟩ := takeQ_run (w := w) (p := p) (ω := ω)
          (q := 175) (by omega) r4a r4b r4c r4e (by omega) (by omega) (by omega) (by omega)
        have hc' : Run w p (.cond (.reg 132) (takeQ 175) (takeQ 176)) s4 ω s5 _ :=
          Run.cond e4 (by rw [ite_ne0 (by simp [ind, hk])]; exact q5)
        have hrun : Run w p cmpLR st ω s5 _ := q1.seq (q2.seq (q3.seq (q4.seq hc')))
        have hin2 : Run w p (.cond (.bin .lt (.reg 176) (.reg 174)) cmpLR (takeQ 175)) st ω s5 _ :=
          Run.cond g2 (by rw [ite_ne0 (ind_ne_zero hB)]; exact hrun)
        have hall : Run w p mStep st ω s5 _ :=
          Run.cond g1 (by rw [ite_ne0 (ind_ne_zero hA')]; exact hin2)
        refine ⟨s5, _, hall, ?_,
          Or.inl ⟨hA', Or.inr hk, by rw [hm5, hm4', hSi'], h175',
            by rw [hrg5 176 (by omega) (by omega), r4d]⟩, h177',
          fun r a b c d => by rw [hrg5 r b d, hr4 r a], by rw [hrm5, hrm4']⟩
        simp only [Expr.size, ldE] at hc4 hc5 ⊢; omega
      · obtain ⟨s5, c5, q5, hc5, hm5, h176', h177', hrg5, hrm5⟩ := takeQ_run (w := w) (p := p) (ω := ω)
          (q := 176) (by omega) r4a r4b r4d r4e (by omega) (by omega) (by omega) (by omega)
        have hc' : Run w p (.cond (.reg 132) (takeQ 175) (takeQ 176)) s4 ω s5 _ :=
          Run.cond e4 (by rw [ite_eq0 (by simp [ind, hk])]; exact q5)
        have hrun : Run w p cmpLR st ω s5 _ := q1.seq (q2.seq (q3.seq (q4.seq hc')))
        have hin2 : Run w p (.cond (.bin .lt (.reg 176) (.reg 174)) cmpLR (takeQ 175)) st ω s5 _ :=
          Run.cond g2 (by rw [ite_ne0 (ind_ne_zero hB)]; exact hrun)
        have hall : Run w p mStep st ω s5 _ :=
          Run.cond g1 (by rw [ite_ne0 (ind_ne_zero hA')]; exact hin2)
        refine ⟨s5, _, hall, ?_,
          Or.inr ⟨fun h => ?_, hB, by rw [hm5, hm4', hSj'],
            by rw [hrg5 175 (by omega) (by omega), r4c], h176'⟩, h177',
          fun r a b c d => by rw [hrg5 r c d, hr4 r a], by rw [hrm5, hrm4']⟩
        · simp only [Expr.size, ldE] at hc4 hc5 ⊢; omega
        · rcases h.2 with h' | h'
          · omega
          · exact hk h'
    · obtain ⟨s5, c5, q5, hc5, hm5, h175', h177', hrg5, hrm5⟩ := takeQ_run (w := w) (p := p) (ω := ω)
        (q := 175) (by omega) hR.r107 hR.r106 h175 h177 (by omega) (by omega) (by omega) (by omega)
      have hin2 : Run w p (.cond (.bin .lt (.reg 176) (.reg 174)) cmpLR (takeQ 175)) st ω s5 _ :=
        Run.cond g2 (by rw [ite_eq0 (ind_eq_zero hB)]; exact q5)
      have hall : Run w p mStep st ω s5 _ :=
        Run.cond g1 (by rw [ite_ne0 (ind_ne_zero hA')]; exact hin2)
      refine ⟨s5, _, hall, ?_,
        Or.inl ⟨hA', Or.inl (by omega), by rw [hm5, hS i (by omega)], h175',
          by rw [hrg5 176 (by omega) (by omega), h176]⟩, h177',
        fun r _ b _ d => hrg5 r b d, hrm5⟩
      simp only [Expr.size] at hc5 ⊢; omega
  · have hB : j < hi := by omega
    obtain ⟨s5, c5, q5, hc5, hm5, h176', h177', hrg5, hrm5⟩ := takeQ_run (w := w) (p := p) (ω := ω)
      (q := 176) (by omega) hR.r107 hR.r106 h176 h177 (by omega) (by omega) (by omega) (by omega)
    have hall : Run w p mStep st ω s5 _ :=
      Run.cond g1 (by rw [ite_eq0 (ind_eq_zero hA')]; exact q5)
    refine ⟨s5, _, hall, ?_,
      Or.inr ⟨fun h => hA' h.1, hB, by rw [hm5, hS j (by omega)],
        by rw [hrg5 175 (by omega) (by omega), h175], h176'⟩, h177',
      fun r _ _ c d => hrg5 r c d, hrm5⟩
    simp only [Expr.size] at hc5 ⊢; omega

/-! ## The merge loop -/

set_option maxHeartbeats 1600000 in
theorem mLoop_run (hw : 3 ≤ w) {N D R TB OA AL : ℕ} (hL : MLay w N D R TB OA AL)
    {kd ed kk cp : ℕ → ℕ} {A : ℕ → ℝ} {S : ℕ → ℕ} {lo mid hi : ℕ} (hhN : hi ≤ N)
    (hbL : BSorted (keyM kd ed kk cp A) S lo mid) (hbR : BSorted (keyM kd ed kk cp A) S mid hi) :
    ∀ (k i j : ℕ) (st : State), i + j - mid + k = hi → MRegs st N D R TB OA AL →
      SortIn st N D R TB kd ed kk cp A → (∀ s < N, st.mem (OA + s) = S s) →
      st.regs 173 = mid → st.regs 174 = hi → st.regs 175 = i → st.regs 176 = j →
      st.regs 177 = i + j - mid →
      MInv (keyM kd ed kk cp A) S (fun s => st.mem (AL + s)) lo mid hi i j →
      ∃ st' c, Run w p mLoop st ω st' c ∧ c ≤ k * 266 + 4 ∧
        BSorted (keyM kd ed kk cp A) (fun s => st'.mem (AL + s)) lo hi ∧
        (∀ a, (a < AL + lo ∨ AL + hi ≤ a) → st'.mem a = st.mem a) ∧ st'.rmem = st.rmem ∧
        (∀ r, (r < 130 ∨ 139 < r) → r ≠ 175 → r ≠ 176 → r ≠ 177 → st'.regs r = st.regs r) := by
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hkey : Function.Injective (keyM kd ed kk cp A) := keyR_inj (qOf kk A) kd ed cp
  have h6 := six_N hL; have hO := hL.hO; have hRO := hL.hR
  intro k
  induction k with
  | zero =>
    intro i j st hk _ _ _ _ h174 _ _ h177 hm
    refine ⟨st, _, Run.loop_exit (by rw [ltR_eval (w := w) hw1 h177 h174, ind_eq_zero (by omega)]),
      by simp [Expr.size], minv_final hm (by omega), fun _ _ => rfl, rfl, fun _ _ _ _ _ => rfl⟩
  | succ k ih =>
    intro i j st hk hR hin hS h173 h174 h175 h176 h177 hm
    have him := hm.im; have hmj := hm.mj; have hjh := hm.jh; have hli := hm.li
    obtain ⟨s1, c1, q1, hc1, hout, h177', hrg1, hrm1⟩ := mStep_run (p := p) (ω := ω) hw hL hR hin hS
      (fun h => by have := (hbL i hli h).2.1; omega) (fun h => by have := (hbR j hmj h).2.1; omega)
      h173 h174 h175 h176 h177 him hmj hjh hhN (by omega)
    have hR1 : MRegs s1 N D R TB OA AL := mRegs_of hR (fun r hr => hrg1 r (Or.inl hr) (by omega)
      (by omega) (by omega))
    have g : (Expr.bin .lt (.reg 177) (.reg 174)).eval w st = some 1 := by
      rw [ltR_eval (w := w) hw1 h177 h174]; simp [ind, show i + j - mid < hi by omega]
    have r173 : s1.regs 173 = mid := by rw [hrg1 173 (by omega) (by omega) (by omega) (by omega), h173]
    have r174 : s1.regs 174 = hi := by rw [hrg1 174 (by omega) (by omega) (by omega) (by omega), h174]
    have hwr : ∀ v, s1.mem = Function.update st.mem (AL + (i + j - mid)) v →
        (∀ a, a < OA + N → s1.mem a = st.mem a) := fun v e a ha => by
      rw [e, Function.update_of_ne (by omega)]
    rcases hout with ⟨hTL, hc, hm1, h175', h176'⟩ | ⟨hTL, hB, hm1, h175', h176'⟩
    · have hlow := hwr _ hm1
      obtain ⟨st', c', hr, hc', hbs, hfr, hrm', hrg'⟩ := ih (i + 1) j s1 (by omega) hR1
        (sortIn_low hin hRO (fun a ha => hlow a (by omega)) hrm1)
        (fun s hs => by rw [hlow _ (by omega)]; exact hS s hs) r173 r174 h175' h176'
        (by rw [h177']; omega)
        (by rw [hm1, upd_shift]; exact minv_left hkey hbL hbR hm hTL hc)
      refine ⟨st', _, Run.loop_iter g one_ne_zero q1 hr, ?_, hbs, fun a ha => ?_,
        by rw [hrm', hrm1], fun r a b c d => by rw [hrg' r a b c d, hrg1 r a b c d]⟩
      · simp only [Expr.size] at hc' ⊢; nlinarith
      · rw [hfr a ha, hm1, Function.update_of_ne (by omega)]
    · have hlow := hwr _ hm1
      obtain ⟨st', c', hr, hc', hbs, hfr, hrm', hrg'⟩ := ih i (j + 1) s1 (by omega) hR1
        (sortIn_low hin hRO (fun a ha => hlow a (by omega)) hrm1)
        (fun s hs => by rw [hlow _ (by omega)]; exact hS s hs) r173 r174 h175' h176'
        (by rw [h177']; omega)
        (by rw [hm1, upd_shift]; exact minv_right hkey hbL hbR hm hB hTL)
      refine ⟨st', _, Run.loop_iter g one_ne_zero q1 hr, ?_, hbs, fun a ha => ?_,
        by rw [hrm', hrm1], fun r a b c d => by rw [hrg' r a b c d, hrg1 r a b c d]⟩
      · simp only [Expr.size] at hc' ⊢; nlinarith
      · rw [hfr a ha, hm1, Function.update_of_ne (by omega)]

end

end ExactMinCut.Section08.RoundedOrder

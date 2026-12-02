import Mathlib
import ExactMinCut.Section09.CountSamplerProgram
import ExactMinCut.Section08.GenSampler

/-!
# §8.2 occurrence generation as a machine program

Paper reference: §8.2 ("Generating rounded occurrences"), and the key registers `A = 2^r κ_f` of
§8.3.

This file gives the §8.2 sampler of `GenSampler.lean` as a program of the machine model
(`Model/Machine.lean`) and proves that it **refines** the bit reader, in the framework of
`Section09/CountSamplerProgram.lean` (`Run`, `Refines`, `refines_law`, `refines_cost`).

**Input** (`GenIn`): `M` original edges; edge `j` has two opaque reals `y_j, d_j` in real memory at
`Y + 2j, Y + 2j + 1` (in the paper `y_j = L c_a` and `d_j = κ_f` for the original edge `a` of the
group `E_f`, so that the count mean is `y_j/d_j = L c_a/κ_f`); `b` and `D` with
`D ≤ 2^b ≤ 2D` (registers `27, 28`); the real constant `1` at address `O`.

**Program** (`genProg`): for each edge `i < M` (`edgeBody`): load `y_i, d_i`, draw the count
`N_i ∼ Po(y_i/d_i)` with the Lemma 4.3 sampler `ratioPoisProg`, then for each occurrence
(`occBody`): `r` by `geomProg` (fair bits, `P[r = j] = 2^{−j−1}`), `u` uniform on `[0, D)` by
binary rejection (`unifProg`: `b` fair bits, retry if `≥ D`), the key register `A = 2^r d_i` by
`r` real doublings (`dblLoop`), and write the event `(i, r, k = D + 1 + u)` at word addresses
`E + 3t, E + 3t + 1, E + 3t + 2` and `A` at real address `AR + t`, `t := t + 1`.

**Results.**
* `genProg_run` / `genProg_halts` (**(a)**): outside the bad event `Bad` (the sampler would read
  `≥ N` bits; `N` bounds every word: `E + 3N + 2, AR + N < 2^w`), the program halts, having read
  exactly the reader's bits, with event list `outEv E = evts 0 L` (`L` the per-edge cells drawn by
  the reader) and `A`-registers `2^r d_{edge}`; input memory is unchanged; cost
  `≤ 190 n + 75 M + 10` for `n` bits.
* `genProg_law` (**(b)**): `P[outEv = ev]` equals `((genLaw m D 0 M).map (evts 0)) ev` up to
  `P[Bad] ≤ genBits/N`, where `m_j = y_j/d_j`; and `genLaw_map_evts`: the law of `evts 0 L` is
  `genLaw m D 0 M L = ∏_{j<M} Po_{m_j}(|L_j|) ∏_{(r,k) ∈ L_j} 2^{−r−1}/D` (`genLaw_apply`,
  `edgeLaw_apply`, `cellPMF_apply`): independent Poisson counts per edge, independent cells per
  occurrence; truncated at `r < R` the cell law is `cellProb R D` (`cellPMF_trunc`).
* `genProg_cost` (**(c)**): on the complement of `Bad`, expected operation count
  `≤ 190 · genBits + 75 M + 10`, with `genBits = 11 M + (11 + 2b) ∑_j m_j` (`genBits_eq`) and
  `∑_j m_j = E[N]` (total occurrence count, `edgeLaw_count`, `pois_mean`): `O(M + E[N] · log K)`
  when `b = ⌈log₂ D⌉`, `D = 1024K`.

**Not covered here.** The masses `y_j = L c_a` are taken as input: forming them costs
`O(log L)` doublings per edge (`O(m log K)`), whereas the paper forms `L b_g` once per group of the
Lemma 8.2 partition and thins (`O(p + L)` per group); the machine Lemma 8.2 grouping (selection of
the groups `1, 1, 2, 4, …`, the envelope `L b_g`, thinning by `x_i/b_g`) is not implemented. The
multiples `uA` (`u = D+1, …, 2D`) of §8.3 are not precomputed here. The identification
`E[N] ≤ 2L(n − 1)` (`lemma_8_3_count`) needs `m_j = L c_a/τ_e` for the random priorities, which is
the caller's instantiation.
-/

namespace ExactMinCut.Section08.GenProgram

open MeasureTheory ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section05
  ExactMinCut.Probability ExactMinCut.Section09.CountSampler
  ExactMinCut.Section09.CountSampler.Reader ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section08.GenSampler
open scoped ENNReal NNReal

noncomputable section

variable {w : ℕ} {p : Program}

lemma Run.rstore {a : Expr} {e : RExpr} {st : State} {ω : ℕ → Bool} {x : ℕ} {v : ℝ}
    (ha : a.eval w st = some x) (he : e.eval w st = some v) :
    Run w p (.rstore a e) st ω
      { st with rmem := Function.update st.rmem x v, touched := st.touch x } (a.size + e.size + 1) :=
  ⟨1, by simp [exec, ha, he]⟩

/-! ### The value of `b` bits -/

/-- The first `s` bits of `ω` as a binary number, most significant first. -/
def bitsVal (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | s + 1 => 2 * bitsVal ω s + bitNat (ω s)

lemma bitsR_eq (ω : ℕ → Bool) : ∀ b, bitsR b ω = some (bitsVal ω b, b)
  | 0 => rfl
  | b + 1 => by
    rw [bitsR]
    refine bind_eq_some.2 ⟨bitsVal ω b, b, 1, bitsR_eq ω b, map_eq_some.2 ⟨ω b, ?_, ?_⟩, rfl⟩
    · simp [bitR, shift]
    · rfl

lemma bitsVal_lt (ω : ℕ → Bool) : ∀ s, bitsVal ω s < 2 ^ s
  | 0 => by simp [bitsVal]
  | s + 1 => by
    have := bitsVal_lt ω s
    have hb : bitNat (ω s) ≤ 1 := by unfold bitNat; split_ifs <;> omega
    rw [bitsVal, pow_succ]; omega

/-! ### Binary rejection -/

/-- One bit: `u := 2u + bit`, `m := m − 1`. -/
def bitsBody : Stmt :=
  .seq (.flip 31) (.seq (.assign 29 (.bin .add (.bin .add (.reg 29) (.reg 29)) (.reg 31)))
    (.assign 30 (.bin .sub (.reg 30) (.const 1))))

/-- Read `m` bits (register `30`) into register `29`. -/
def bitsLoop : Stmt := .loop (.reg 30) bitsBody

/-- One round: `b` bits (register `27`), accepted (register `32`) if the value is `< D` (register
`28`). -/
def unifBody : Stmt :=
  .seq (.assign 29 (.const 0)) (.seq (.assign 30 (.reg 27))
    (.seq bitsLoop (.assign 32 (.bin .lt (.reg 29) (.reg 28)))))

/-- Rounds until one accepts. -/
def unifLoop : Stmt := .loop (.bin .eq (.reg 32) (.const 0)) unifBody

/-- **Binary rejection**: `u` uniform on `[0, D)` in register `29`. -/
def unifProg : Stmt := .seq (.assign 32 (.const 0)) unifLoop

/-- The word registers written by binary rejection. -/
def unifW (r : ℕ) : Prop := 29 ≤ r ∧ r ≤ 32

lemma ok_unifProg : OK unifW (fun _ => False) unifProg := by
  simp [OK, unifProg, unifLoop, unifBody, bitsLoop, bitsBody, unifW]

lemma ok_unifBody : OK unifW (fun _ => False) unifBody := by
  simp [OK, unifBody, bitsLoop, bitsBody, unifW]

lemma bitsLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} {a b : ℕ} (hb : 2 ^ b < 2 ^ w) :
    ∀ m s (st : State), s + m = b → st.regs 29 = bitsVal (shift a ω) s → st.regs 30 = m →
      st.pos = a + s →
      ∃ st' c, Run w p bitsLoop st ω st' c ∧ st'.regs 29 = bitsVal (shift a ω) b ∧
        st'.pos = a + b ∧ c ≤ 16 * m + 2 := by
  have h1 := pow_pos_one hw
  have hw0 : 0 < w := by omega
  intro m
  induction m with
  | zero =>
    intro s st hs h29 h30 hp
    obtain rfl : s = b := by omega
    exact ⟨st, _, Run.loop_exit (by simp [Expr.eval, h30]), h29, hp, by simp [Expr.size]⟩
  | succ m ih =>
    intro s st hs h29 h30 hp
    have hv := bitsVal_lt (shift a ω) (s + 1)
    have hsb : 2 ^ (s + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hval : bitsVal (shift a ω) (s + 1) =
        bitsVal (shift a ω) s + bitsVal (shift a ω) s + bitNat (ω st.pos) := by
      rw [bitsVal, hp]; simp [shift]; ring
    have hbit : bitNat (ω st.pos) ≤ 1 := by unfold bitNat; split_ifs <;> omega
    set x := bitsVal (shift a ω) s with hx
    have r1 := Run.flip (w := w) (p := p) (r := 31) (st := st) (ω := ω) hw0
    set s1 := flipSt 31 ω st with hs1
    set s2 : State := { s1 with regs := Function.update s1.regs 29 (x + x + bitNat (ω st.pos)) }
      with hs2
    have r2 : Run w p (.assign 29 (.bin .add (.bin .add (.reg 29) (.reg 29)) (.reg 31))) s1 ω s2 6 := by
      have := Run.assign (w := w) (p := p) (r := 29) (ω := ω) (st := s1)
        (e := .bin .add (.bin .add (.reg 29) (.reg 29)) (.reg 31)) (v := x + x + bitNat (ω st.pos))
        (by
          have e1 : x + x < 2 ^ w := by omega
          have e2 : x + x + bitNat (ω st.pos) < 2 ^ w := by omega
          have e3 : s1.regs 31 = bitNat (ω st.pos) := by simp [s1, flipSt, bitNat]
          have e4 : s1.regs 29 = x := by simp [s1, flipSt, h29]
          simp only [Expr.eval, BinOp.eval, e3, e4, e1, e2, ↓reduceIte])
      simpa [Expr.size] using this
    set s3 : State := { s2 with regs := Function.update s2.regs 30 m } with hs3
    have r3 : Run w p (.assign 30 (.bin .sub (.reg 30) (.const 1))) s2 ω s3 4 := by
      have := Run.assign (w := w) (p := p) (r := 30) (ω := ω) (st := s2)
        (e := .bin .sub (.reg 30) (.const 1)) (v := m)
        (by
          have e3 : s2.regs 30 = m + 1 := by simp [s2, s1, flipSt, h30]
          have hbw : b < 2 ^ w := lt_trans Nat.lt_two_pow_self hb
          have e4 : m < 2 ^ w := by omega
          simp [Expr.eval, BinOp.eval, e3, e4, h1])
      simpa [Expr.size] using this
    obtain ⟨st', c, hr, h29', hp', hc⟩ := ih (s + 1) s3 (by omega)
      (by simp [s3, s2, hval]) (by simp [s3]) (by simp [s3, s2, s1, flipSt, hp]; ring)
    refine ⟨st', _, Run.loop_iter (v := m + 1) (by simp [Expr.eval, h30]) (by omega)
      (r1.seq (r2.seq r3)) hr, h29', hp', ?_⟩
    simp only [Expr.size]; omega

/-- One round of binary rejection. -/
lemma unifBody_run (hw : 1 ≤ w) {ω : ℕ → Bool} {b D : ℕ} (hb : 2 ^ b < 2 ^ w) {st : State}
    (h27 : st.regs 27 = b) (h28 : st.regs 28 = D) :
    ∃ st' c, Run w p unifBody st ω st' c ∧
      st'.regs 29 = bitsVal (shift st.pos ω) b ∧
      st'.regs 32 = (if bitsVal (shift st.pos ω) b < D then 1 else 0) ∧
      st'.pos = st.pos + b ∧ c ≤ 16 * b + 13 ∧ Fr unifW (fun _ => False) st st' := by
  have h1 := pow_pos_one hw
  set s1 : State := { st with regs := Function.update st.regs 29 0 } with hs1
  have r1 : Run w p (.assign 29 (.const 0)) st ω s1 2 := by
    have := Run.assign (w := w) (p := p) (r := 29) (ω := ω) (st := st) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  set s2 : State := { s1 with regs := Function.update s1.regs 30 b } with hs2
  have r2 : Run w p (.assign 30 (.reg 27)) s1 ω s2 2 := by
    have := Run.assign (w := w) (p := p) (r := 30) (ω := ω) (st := s1) (e := .reg 27) (v := b)
      (by simp [Expr.eval, s1, h27])
    simpa [Expr.size] using this
  obtain ⟨s3, c3, r3, h29, hp3, hc3⟩ := bitsLoop_run (p := p) (ω := ω) (a := st.pos) hw hb b 0 s2
    (by omega) (by simp [s2, s1, bitsVal]) (by simp [s2]) (by simp [s2, s1])
  have hf3 := r3.frame (W := unifW) (RW := fun _ => False) (by simp [OK, bitsLoop, bitsBody, unifW])
  have h28' : s3.regs 28 = D := by rw [hf3.regs 28 (by simp [unifW])]; simp [s2, s1, h28]
  set u := bitsVal (shift st.pos ω) b
  set s4 : State := { s3 with regs := Function.update s3.regs 32 (if u < D then 1 else 0) }
    with hs4
  have r4 : Run w p (.assign 32 (.bin .lt (.reg 29) (.reg 28))) s3 ω s4 4 := by
    have := Run.assign (w := w) (p := p) (r := 32) (ω := ω) (st := s3)
      (e := .bin .lt (.reg 29) (.reg 28)) (v := if u < D then 1 else 0)
      (by
        have : (if u < D then 1 else 0) < 2 ^ w := by split_ifs <;> omega
        simp [Expr.eval, BinOp.eval, h29, h28', this])
    simpa [Expr.size] using this
  have hrun := r1.seq (r2.seq (r3.seq r4))
  refine ⟨s4, _, hrun, by simp [s4, h29], by simp [s4], by simp [s4, hp3], by omega,
    hrun.frame ok_unifBody⟩

lemma unifRound_eq (b D : ℕ) (ω : ℕ → Bool) :
    unifRound b D ω = some (if bitsVal ω b < D then some (bitsVal ω b) else none, b) :=
  map_eq_some.2 ⟨_, bitsR_eq ω b, rfl⟩

lemma unifLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} {b D : ℕ} (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) :
    ∀ t (st : State) (u n : ℕ), st.regs 32 = 0 → st.regs 27 = b → st.regs 28 = D →
      tryN (unifRound b D) t (shift st.pos ω) = some (some u, n) →
      ∃ st' c, Run w p unifLoop st ω st' c ∧ st'.regs 29 = u ∧ st'.pos = st.pos + n ∧
        u < D ∧ b ≤ n ∧ c ≤ 36 * n + 4 ∧ Fr unifW (fun _ => False) st st' := by
  have h1 := pow_pos_one hw
  have hgo : ∀ st : State, st.regs 32 = 0 →
      (Expr.bin .eq (.reg 32) (.const 0)).eval w st = some 1 := by
    intro st h; simp [Expr.eval, BinOp.eval, h, h1]
  have hstop : ∀ st : State, st.regs 32 = 1 →
      (Expr.bin .eq (.reg 32) (.const 0)).eval w st = some 0 := by
    intro st h; simp [Expr.eval, BinOp.eval, h]
  intro t
  induction t with
  | zero =>
    intro st u n h32 h27 h28 h
    simp only [tryN, unifRound_eq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hu, rfl⟩ := h
    obtain ⟨s1, c1, r1, h29, h32', hp, hc, hf⟩ := unifBody_run (p := p) (ω := ω) hw hb h27 h28
    split_ifs at hu with hlt
    simp only [Option.some.injEq] at hu
    subst hu
    refine ⟨s1, _, Run.loop_iter (hgo st h32) one_ne_zero r1
      (Run.loop_exit (hstop s1 (by simp [h32', hlt]))), h29, hp, hlt, le_rfl, ?_, hf⟩
    simp only [Expr.size]; omega
  | succ t ih =>
    intro st u n h32 h27 h28 h
    obtain ⟨o, n1, m2, hr, hc, rfl⟩ := bind_eq_some.1 h
    rw [unifRound_eq] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨ho, rfl⟩ := hr
    obtain ⟨s1, c1, r1, h29, h32', hp, hc1, hf⟩ := unifBody_run (p := p) (ω := ω) hw hb h27 h28
    by_cases hlt : bitsVal (shift st.pos ω) b < D
    · rw [ite_eq_left hlt] at ho
      subst ho
      simp only [cont, Reader.pure, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨⟨rfl⟩, rfl⟩ := hc
      refine ⟨s1, _, Run.loop_iter (hgo st h32) one_ne_zero r1
        (Run.loop_exit (hstop s1 (by simp [h32', hlt]))), h29, by rw [hp]; ring, hlt, by omega,
        ?_, hf⟩
      simp only [Expr.size]; omega
    · rw [ite_eq_right hlt] at ho
      subst ho
      simp only [cont] at hc
      rw [shift_shift, ← hp] at hc
      obtain ⟨s2, c2, r2, h292, hp2, hu, hbn, hc2, hf2⟩ := ih s1 u m2 (by simp [h32', hlt])
        (by rw [hf.regs 27 (by simp [unifW]), h27]) (by rw [hf.regs 28 (by simp [unifW]), h28]) hc
      refine ⟨s2, _, Run.loop_iter (hgo st h32) one_ne_zero r1 r2, h292,
        by rw [hp2, hp]; ring, hu, by omega, ?_, hf.trans hf2⟩
      simp only [Expr.size]; omega

/-- **Binary rejection refines `unifR`.** -/
lemma unif_run (hw : 1 ≤ w) {ω : ℕ → Bool} {b D : ℕ} (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b)
    {st : State} (h27 : st.regs 27 = b) (h28 : st.regs 28 = D) {u n : ℕ}
    (h : unifR b D (shift st.pos ω) = some (u, n)) :
    ∃ st' c, Run w p unifProg st ω st' c ∧ st'.regs 29 = u ∧ st'.pos = st.pos + n ∧
      u < D ∧ 1 ≤ n ∧ c ≤ 36 * n + 7 ∧ Fr unifW (fun _ => False) st st' := by
  obtain ⟨t, ht⟩ := untilSome_eq_some.1 h
  set s1 : State := { st with regs := Function.update st.regs 32 0 } with hs1
  have r1 : Run w p (.assign 32 (.const 0)) st ω s1 2 := by
    have := Run.assign (w := w) (p := p) (r := 32) (ω := ω) (st := st) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  obtain ⟨s2, c2, r2, h29, hp2, hu, hbn, hc2, -⟩ := unifLoop_run (p := p) (ω := ω) (b := b) (D := D) hw hb hb1 t s1
    u n (by simp [s1]) (by simp [s1, h27]) (by simp [s1, h28]) (by simpa [s1] using ht)
  have hrun := r1.seq r2
  exact ⟨s2, _, hrun, h29, by simpa [s1] using hp2, hu, by omega, by omega,
    hrun.frame ok_unifProg⟩

/-! ### The key register `A = 2^r κ` -/

/-- One doubling of the real register `7`; `m := m − 1`. -/
def dblBody : Stmt :=
  .seq (.rassign 7 (.add (.reg 7) (.reg 7))) (.assign 34 (.bin .sub (.reg 34) (.const 1)))

/-- `m` doublings (register `34`) of the real register `7`. -/
def dblLoop : Stmt := .loop (.reg 34) dblBody

lemma dblLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} :
    ∀ m (st : State) (x : ℝ), st.regs 34 = m → st.rregs 7 = x → m < 2 ^ w →
      ∃ st' c, Run w p dblLoop st ω st' c ∧ st'.rregs 7 = 2 ^ m * x ∧ st'.pos = st.pos ∧
        c ≤ 11 * m + 2 ∧ Fr (· = 34) (· = 7) st st' := by
  have h1 := pow_pos_one hw
  intro m
  induction m with
  | zero =>
    intro st x h34 h7 _
    exact ⟨st, _, Run.loop_exit (by simp [Expr.eval, h34]), by simp [h7], rfl,
      by simp [Expr.size], Fr.refl _⟩
  | succ m ih =>
    intro st x h34 h7 hm
    set s1 : State := { st with rregs := Function.update st.rregs 7 (x + x) } with hs1
    have r1 : Run w p (.rassign 7 (.add (.reg 7) (.reg 7))) st ω s1 4 := by
      have := Run.rassign (w := w) (p := p) (r := 7) (ω := ω) (st := st)
        (e := .add (.reg 7) (.reg 7)) (v := x + x) (by simp [RExpr.eval, h7])
      simpa [RExpr.size] using this
    set s2 : State := { s1 with regs := Function.update s1.regs 34 m } with hs2
    have r2 : Run w p (.assign 34 (.bin .sub (.reg 34) (.const 1))) s1 ω s2 4 := by
      have := Run.assign (w := w) (p := p) (r := 34) (ω := ω) (st := s1)
        (e := .bin .sub (.reg 34) (.const 1)) (v := m)
        (by
          have e4 : m < 2 ^ w := by omega
          simp [Expr.eval, BinOp.eval, s1, h34, e4, h1])
      simpa [Expr.size] using this
    obtain ⟨st', c, hr, h7', hp', hc, hf⟩ := ih s2 (x + x) (by simp [s2]) (by simp [s2, s1])
      (by omega)
    have hrun : Run w p dblLoop st ω st' _ :=
      Run.loop_iter (v := m + 1) (by simp [Expr.eval, h34]) (by omega) (r1.seq r2) hr
    refine ⟨st', _, hrun, by rw [h7', pow_succ]; ring, by rw [hp'], ?_,
      hrun.frame (by simp [OK, dblLoop, dblBody])⟩
    simp only [Expr.size]; omega

/-! ### One occurrence -/

/-- Draw the cell: `r` (register `33`), `u` (register `29`), and `A = 2^r d` in real register `7`
(`d` in real register `6`). -/
def occPre : Stmt :=
  .seq geomProg (.seq (.assign 33 (.reg 5)) (.seq unifProg (.seq (.rassign 7 (.reg 6))
    (.seq (.assign 34 (.reg 33)) dblLoop))))

/-- The word registers written by `occPre`. -/
def occPreW (r : ℕ) : Prop := r = 5 ∨ r = 6 ∨ (29 ≤ r ∧ r ≤ 34)

lemma ok_occPre : OK occPreW (· = 7) occPre := by
  simp [OK, occPre, geomProg, geomLoop, unifProg, unifLoop, unifBody, bitsLoop, bitsBody, dblLoop,
    dblBody, occPreW]

lemma occPre_run (hw : 1 ≤ w) {ω : ℕ → Bool} {b D : ℕ} (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b)
    {st : State} (h27 : st.regs 27 = b) (h28 : st.regs 28 = D) {r k n : ℕ}
    (h : cellR b D (shift st.pos ω) = some ((r, k), n)) (hn : n + 1 < 2 ^ w) :
    ∃ st' c u, Run w p occPre st ω st' c ∧ st'.regs 33 = r ∧ st'.regs 29 = u ∧ k = D + 1 + u ∧
      u < D ∧ st'.rregs 7 = 2 ^ r * st.rregs 6 ∧ st'.pos = st.pos + n ∧ r + 2 ≤ n ∧
      c ≤ 60 * n ∧ Fr occPreW (· = 7) st st' := by
  obtain ⟨r', n1, n2, hg, hm, rfl⟩ := bind_eq_some.1 h
  obtain ⟨u, hu, hrk⟩ := map_eq_some.1 hm
  simp only [Prod.mk.injEq] at hrk
  obtain ⟨rfl, rfl⟩ := hrk
  obtain ⟨s1, c1, r1, h5, hp1, hn1, hc1, hf1⟩ := geom_run (p := p) hw hg (by omega)
  set s2 : State := { s1 with regs := Function.update s1.regs 33 r } with hs2
  have r2 : Run w p (.assign 33 (.reg 5)) s1 ω s2 2 := by
    have := Run.assign (w := w) (p := p) (r := 33) (ω := ω) (st := s1) (e := .reg 5) (v := r)
      (by simp [Expr.eval, h5])
    simpa [Expr.size] using this
  have g27 : s2.regs 27 = b := by
    simp only [s2]; rw [Function.update_of_ne (by norm_num), hf1.regs 27 (by norm_num), h27]
  have g28 : s2.regs 28 = D := by
    simp only [s2]; rw [Function.update_of_ne (by norm_num), hf1.regs 28 (by norm_num), h28]
  rw [shift_shift, ← show s2.pos = st.pos + n1 by simp [s2, hp1]] at hu
  obtain ⟨s3, c3, r3, h29, hp3, hlt, hn2, hc3, hf3⟩ := unif_run (p := p) hw hb hb1 g27 g28 hu
  set s4 : State := { s3 with rregs := Function.update s3.rregs 7 (st.rregs 6) } with hs4
  have r4 : Run w p (.rassign 7 (.reg 6)) s3 ω s4 2 := by
    have := Run.rassign (w := w) (p := p) (r := 7) (ω := ω) (st := s3) (e := .reg 6)
      (v := st.rregs 6)
      (by simp [RExpr.eval, hf3.rregs 6 (by simp), s2, hf1.rregs 6 (by simp)])
    simpa [RExpr.size] using this
  have h33 : s3.regs 33 = r := by rw [hf3.regs 33 (by simp [unifW])]; simp [s2]
  set s5 : State := { s4 with regs := Function.update s4.regs 34 r } with hs5
  have r5 : Run w p (.assign 34 (.reg 33)) s4 ω s5 2 := by
    have := Run.assign (w := w) (p := p) (r := 34) (ω := ω) (st := s4) (e := .reg 33) (v := r)
      (by simp [Expr.eval, s4, h33])
    simpa [Expr.size] using this
  obtain ⟨s6, c6, r6, h7, hp6, hc6, hf6⟩ := dblLoop_run (p := p) (ω := ω) hw r s5 (st.rregs 6)
    (by simp [s5]) (by simp [s5, s4]) (by omega)
  have hrun := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))
  refine ⟨s6, _, u, hrun, ?_, ?_, rfl, hlt, h7, ?_, by omega, ?_, hrun.frame ok_occPre⟩
  · rw [hf6.regs 33 (by norm_num)]; simp [s5, s4, h33]
  · rw [hf6.regs 29 (by norm_num)]; simp [s5, s4, h29]
  · rw [hp6]; simp [s5, s4, hp3, s2, hp1]; ring
  · omega

/-- The address `E + 3t + c` of field `c` of event `t`. -/
def addrE (c : ℕ) : Expr :=
  .bin .add (.bin .add (.reg 23) (.bin .add (.bin .add (.reg 25) (.reg 25)) (.reg 25))) (.const c)

/-- The address `AR + t` of the key register of event `t`. -/
def addrA : Expr := .bin .add (.reg 24) (.reg 25)

/-- Write the event `(i, r, D + 1 + u)` and its register `A`; `t := t + 1`, `j := j − 1`. -/
def occPost : Stmt :=
  .seq (.store (addrE 0) (.reg 20)) (.seq (.store (addrE 1) (.reg 33))
  (.seq (.store (addrE 2) (.bin .add (.bin .add (.reg 28) (.const 1)) (.reg 29)))
  (.seq (.rstore addrA (.reg 7)) (.seq (.assign 25 (.bin .add (.reg 25) (.const 1)))
    (.assign 26 (.bin .sub (.reg 26) (.const 1)))))))

/-- One occurrence. -/
def occBody : Stmt := .seq occPre occPost

/-- The occurrences of one edge (count in register `26`). -/
def occLoop : Stmt := .loop (.reg 26) occBody

/-- The word registers written by one occurrence. -/
def occW (r : ℕ) : Prop := occPreW r ∨ r = 25 ∨ r = 26

/-- The registers an occurrence reads and keeps. -/
structure Ctx (i E AR b D : ℕ) (d : ℝ) (st : State) : Prop where
  r20 : st.regs 20 = i
  r23 : st.regs 23 = E
  r24 : st.regs 24 = AR
  r27 : st.regs 27 = b
  r28 : st.regs 28 = D
  d6 : st.rregs 6 = d

lemma Ctx.of_regs {i E AR b D : ℕ} {d : ℝ} {st st' : State} (h : Ctx i E AR b D d st)
    (hr : ∀ r, r = 20 ∨ r = 23 ∨ r = 24 ∨ r = 27 ∨ r = 28 → st'.regs r = st.regs r)
    (h6 : st'.rregs 6 = st.rregs 6) : Ctx i E AR b D d st' :=
  ⟨by rw [hr 20 (by simp), h.r20], by rw [hr 23 (by simp), h.r23], by rw [hr 24 (by simp), h.r24],
    by rw [hr 27 (by simp), h.r27], by rw [hr 28 (by simp), h.r28], by rw [h6, h.d6]⟩

lemma occBody_run (hw : 1 ≤ w) {ω : ℕ → Bool} {i E AR b D t j : ℕ} {d : ℝ}
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) {st : State}
    (hc : Ctx i E AR b D d st) (h25 : st.regs 25 = t) (h26 : st.regs 26 = j + 1)
    {r k n : ℕ} (h : cellR b D (shift st.pos ω) = some ((r, k), n)) (hn : n + 1 < 2 ^ w)
    (hE : E + 3 * t + 2 < 2 ^ w) (hA : AR + t < 2 ^ w) (ht : t + 1 < 2 ^ w) (hj : j < 2 ^ w) :
    ∃ st' c, Run w p occBody st ω st' c ∧ st'.regs 25 = t + 1 ∧ st'.regs 26 = j ∧
      st'.mem (E + 3 * t) = i ∧ st'.mem (E + 3 * t + 1) = r ∧ st'.mem (E + 3 * t + 2) = k ∧
      st'.rmem (AR + t) = 2 ^ r * d ∧
      (∀ a, a < E + 3 * t → st'.mem a = st.mem a) ∧
      (∀ a, a < AR + t → st'.rmem a = st.rmem a) ∧
      (∀ q, ¬ occW q → st'.regs q = st.regs q) ∧ (∀ q, q ≠ 7 → st'.rregs q = st.rregs q) ∧
      st'.pos = st.pos + n ∧ 2 ≤ n ∧ c ≤ 120 * n := by
  have h1 := pow_pos_one hw
  obtain ⟨s1, c1, u, r1, h33, h29, rfl, hu, h7, hp1, hrn, hc1, hf1⟩ :=
    occPre_run (p := p) hw hb hb1 hc.r27 hc.r28 h hn
  have k23 : s1.regs 23 = E := by rw [hf1.regs 23 (by simp [occPreW]), hc.r23]
  have k24 : s1.regs 24 = AR := by rw [hf1.regs 24 (by simp [occPreW]), hc.r24]
  have k25 : s1.regs 25 = t := by rw [hf1.regs 25 (by simp [occPreW]), h25]
  have k26 : s1.regs 26 = j + 1 := by rw [hf1.regs 26 (by simp [occPreW]), h26]
  have k20 : s1.regs 20 = i := by rw [hf1.regs 20 (by simp [occPreW]), hc.r20]
  have k28 : s1.regs 28 = D := by rw [hf1.regs 28 (by simp [occPreW]), hc.r28]
  have hev : ∀ c, c ≤ 2 → (addrE c).eval w s1 = some (E + 3 * t + c) := by
    intro c hc2
    have e1 : t + t < 2 ^ w := by omega
    have e2 : t + t + t < 2 ^ w := by omega
    have e3 : E + (t + t + t) < 2 ^ w := by omega
    have e4 : E + (t + t + t) + c < 2 ^ w := by omega
    have e5 : c < 2 ^ w := by omega
    simp [addrE, Expr.eval, BinOp.eval, k23, k25, e1, e2, e3, e4, e5]
    omega
  set s2 : State := { s1 with mem := Function.update s1.mem (E + 3 * t) i
                              touched := s1.touch (E + 3 * t) } with hs2
  have r2 : Run w p (.store (addrE 0) (.reg 20)) s1 ω s2 11 := by
    have := Run.store (w := w) (p := p) (ω := ω) (st := s1) (a := addrE 0) (e := .reg 20)
      (x := E + 3 * t) (v := i) (by simpa using hev 0 (by norm_num)) (by simp [Expr.eval, k20])
    simpa [Expr.size, addrE] using this
  have hev2 : ∀ c, c ≤ 2 → (addrE c).eval w s2 = some (E + 3 * t + c) := by
    intro c hc2; rw [← hev c hc2]; rfl
  set s3 : State := { s2 with mem := Function.update s2.mem (E + 3 * t + 1) r
                              touched := s2.touch (E + 3 * t + 1) } with hs3
  have r3 : Run w p (.store (addrE 1) (.reg 33)) s2 ω s3 11 := by
    have := Run.store (w := w) (p := p) (ω := ω) (st := s2) (a := addrE 1) (e := .reg 33)
      (x := E + 3 * t + 1) (v := r) (hev2 1 (by norm_num)) (by simp [Expr.eval, s2, h33])
    simpa [Expr.size, addrE] using this
  have hev3 : (addrE 2).eval w s3 = some (E + 3 * t + 2) := by rw [← hev 2 (by norm_num)]; rfl
  set s4 : State := { s3 with mem := Function.update s3.mem (E + 3 * t + 2) (D + 1 + u)
                              touched := s3.touch (E + 3 * t + 2) } with hs4
  have r4 : Run w p (.store (addrE 2) (.bin .add (.bin .add (.reg 28) (.const 1)) (.reg 29)))
      s3 ω s4 15 := by
    have := Run.store (w := w) (p := p) (ω := ω) (st := s3) (a := addrE 2)
      (e := .bin .add (.bin .add (.reg 28) (.const 1)) (.reg 29))
      (x := E + 3 * t + 2) (v := D + 1 + u) hev3
      (by
        have e1 : D + 1 < 2 ^ w := by omega
        have e2 : D + 1 + u < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, s3, s2, k28, h29, e1, e2, h1])
    simpa [Expr.size, addrE] using this
  set s5 : State := { s4 with rmem := Function.update s4.rmem (AR + t) (2 ^ r * d)
                              touched := s4.touch (AR + t) } with hs5
  have r5 : Run w p (.rstore addrA (.reg 7)) s4 ω s5 5 := by
    have := Run.rstore (w := w) (p := p) (ω := ω) (st := s4) (a := addrA) (e := .reg 7)
      (x := AR + t) (v := 2 ^ r * d)
      (by simp [addrA, Expr.eval, BinOp.eval, s4, s3, s2, k24, k25, hA])
      (by simp [RExpr.eval, s4, s3, s2, h7, hc.d6])
    simpa [Expr.size, RExpr.size, addrA] using this
  set s6 : State := { s5 with regs := Function.update s5.regs 25 (t + 1) } with hs6
  have r6 : Run w p (.assign 25 (.bin .add (.reg 25) (.const 1))) s5 ω s6 4 := by
    have := Run.assign (w := w) (p := p) (r := 25) (ω := ω) (st := s5)
      (e := .bin .add (.reg 25) (.const 1)) (v := t + 1)
      (by simp [Expr.eval, BinOp.eval, s5, s4, s3, s2, k25, ht, h1])
    simpa [Expr.size] using this
  set s7 : State := { s6 with regs := Function.update s6.regs 26 j } with hs7
  have r7 : Run w p (.assign 26 (.bin .sub (.reg 26) (.const 1))) s6 ω s7 4 := by
    have := Run.assign (w := w) (p := p) (r := 26) (ω := ω) (st := s6)
      (e := .bin .sub (.reg 26) (.const 1)) (v := j)
      (by
        simp [Expr.eval, BinOp.eval, s6, s5, s4, s3, s2, k26, h1, hj])
    simpa [Expr.size] using this
  have hrun : Run w p occBody st ω s7 _ := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))
  refine ⟨s7, _, hrun, by simp [s7, s6], by simp [s7], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega,
    ?_⟩
  · simp [s7, s6, s5, s4, s3, s2]
  · simp [s7, s6, s5, s4, s3, s2]
  · simp [s7, s6, s5, s4, s3]
  · simp [s7, s6, s5]
  · intro a ha
    simp only [s7, s6, s5, s4, s3, s2]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hf1.mem]
  · intro a ha
    simp only [s7, s6, s5]
    rw [Function.update_of_ne (by omega)]
    simp [s4, s3, s2, hf1.rmem]
  · intro q hq
    simp only [occW, not_or] at hq
    simp only [s7, s6, s5, s4, s3, s2]
    rw [Function.update_of_ne hq.2.2, Function.update_of_ne hq.2.1, hf1.regs q hq.1]
  · intro q hq
    simp only [s7, s6, s5, s4, s3, s2]
    exact hf1.rregs q hq
  · simp [s7, s6, s5, s4, s3, s2, hp1]
  · omega

lemma cellR_bits {b D : ℕ} (hb1 : 1 ≤ b) {ω : ℕ → Bool} {c : ℕ × ℕ} {n : ℕ}
    (h : cellR b D ω = some (c, n)) : 2 ≤ n := by
  obtain ⟨r, n1, n2, hg, hm, rfl⟩ := bind_eq_some.1 h
  obtain ⟨u, hu, -⟩ := map_eq_some.1 hm
  obtain ⟨rfl, -⟩ := geomR_eq_some.1 hg
  obtain ⟨t, ht⟩ := untilSome_eq_some.1 hu
  have : ∀ t (ω : ℕ → Bool) (o : Option ℕ) (n : ℕ), tryN (unifRound b D) t ω = some (o, n) →
      b ≤ n := by
    intro t
    induction t with
    | zero =>
      intro ω o n h
      simp only [tryN, unifRound_eq, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | succ t ih =>
      intro ω o n h
      obtain ⟨o1, n1, m2, hr, -, rfl⟩ := bind_eq_some.1 h
      rw [unifRound_eq] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      omega
  have := this t _ _ _ ht
  omega

lemma repR_cell_le {b D : ℕ} (hb1 : 1 ≤ b) :
    ∀ j (ω : ℕ → Bool) (cs : List (ℕ × ℕ)) (n : ℕ), repR (cellR b D) j ω = some (cs, n) →
      2 * j ≤ n
  | 0, _, _, _, _ => by omega
  | j + 1, ω, cs, n, h => by
    obtain ⟨c, n1, n2, h1, h2, rfl⟩ := bind_eq_some.1 h
    obtain ⟨cs', h3, -⟩ := map_eq_some.1 h2
    have := cellR_bits hb1 h1
    have := repR_cell_le hb1 j _ _ _ h3
    omega

/-- The occurrence loop of one edge. -/
lemma occLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} {i E AR b D N : ℕ} {d : ℝ}
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hEN : E + 3 * N + 2 < 2 ^ w)
    (hAN : AR + N < 2 ^ w) :
    ∀ j (st : State) (t : ℕ) (cs : List (ℕ × ℕ)) (n : ℕ), Ctx i E AR b D d st →
      st.regs 25 = t → st.regs 26 = j →
      repR (cellR b D) j (shift st.pos ω) = some (cs, n) → t + n ≤ N →
      ∃ st' c, Run w p occLoop st ω st' c ∧ st'.regs 25 = t + j ∧
        (∀ s < j, st'.mem (E + 3 * (t + s)) = i ∧
          st'.mem (E + 3 * (t + s) + 1) = (cs.getD s (0, 0)).1 ∧
          st'.mem (E + 3 * (t + s) + 2) = (cs.getD s (0, 0)).2 ∧
          st'.rmem (AR + (t + s)) = 2 ^ (cs.getD s (0, 0)).1 * d) ∧
        (∀ a, a < E + 3 * t → st'.mem a = st.mem a) ∧
        (∀ a, a < AR + t → st'.rmem a = st.rmem a) ∧
        (∀ q, ¬ occW q → st'.regs q = st.regs q) ∧ (∀ q, q ≠ 7 → st'.rregs q = st.rregs q) ∧
        st'.pos = st.pos + n ∧ cs.length = j ∧ c ≤ 121 * n + 2 := by
  intro j
  induction j with
  | zero =>
    intro st t cs n _ h25 h26 h _
    simp only [repR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨st, _, Run.loop_exit (by simp [Expr.eval, h26]), by simp [h25],
      fun s hs => absurd hs (by omega), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, by simp, rfl, by simp [Expr.size]⟩
  | succ j ih =>
    intro st t cs n hc h25 h26 h htn
    obtain ⟨⟨r, k⟩, n1, n2, hcell, hm, rfl⟩ := bind_eq_some.1 h
    obtain ⟨cs', hcs, rfl⟩ := map_eq_some.1 hm
    have hn1 := cellR_bits hb1 hcell
    have hjn := repR_cell_le hb1 j _ _ _ hcs
    obtain ⟨s1, c1, r1, h25', h26', m0, m1, m2, ra, fm, fr, freg, frr, hp1, -, hc1⟩ :=
      occBody_run (p := p) (ω := ω) (j := j) hw hb hb1 hD hc h25 h26 hcell (by omega) (by omega)
        (by omega) (by omega) (by omega)
    have hc' : Ctx i E AR b D d s1 :=
      hc.of_regs (fun q hq => freg q (by rcases hq with h | h | h | h | h <;> subst h <;>
        simp [occW, occPreW])) (frr 6 (by norm_num))
    rw [shift_shift, ← hp1] at hcs
    obtain ⟨s2, c2, r2, h252, hcont, fm2, fr2, freg2, frr2, hp2, hlen, hc2⟩ :=
      ih s1 (t + 1) cs' n2 hc' h25' h26' hcs (by omega)
    refine ⟨s2, _, Run.loop_iter (v := j + 1) (by simp [Expr.eval, h26]) (by omega) r1 r2,
      by rw [h252]; ring, ?_, ?_, ?_, ?_, ?_, by rw [hp2, hp1]; ring, by simp [hlen], ?_⟩
    · intro s hs
      rcases s with _ | s
      · simp only [add_zero, List.getD_cons_zero]
        refine ⟨by rw [fm2 _ (by omega), m0], by rw [fm2 _ (by omega), m1],
          by rw [fm2 _ (by omega), m2], by rw [fr2 _ (by omega), ra]⟩
      · obtain ⟨e0, e1, e2, e3⟩ := hcont s (by omega)
        simp only [List.getD_cons_succ]
        rw [show t + (s + 1) = t + 1 + s by ring]
        exact ⟨e0, e1, e2, e3⟩
    · intro a ha; rw [fm2 a (by omega), fm a ha]
    · intro a ha; rw [fr2 a (by omega), fr a ha]
    · intro q hq; rw [freg2 q hq, freg q hq]
    · intro q hq; rw [frr2 q hq, frr q hq]
    · simp only [Expr.size]; nlinarith

/-! ### One original edge -/

/-- The address `Y + 2i + c` of the mass registers of edge `i` (`Y` in register `22`). -/
def addrY (c : ℕ) : Expr :=
  .bin .add (.bin .add (.reg 22) (.bin .add (.reg 20) (.reg 20))) (.const c)

/-- Edge `i`: load `y_i, d_i`, draw the count `Po(y_i/d_i)` (Lemma 4.3), then its occurrences;
`i := i + 1`. -/
def edgeBody : Stmt :=
  .seq (.rassign 5 (.load (addrY 0))) (.seq (.rassign 6 (.load (addrY 1)))
  (.seq ratioPoisProg (.seq (.assign 26 (.reg 14))
  (.seq occLoop (.assign 20 (.bin .add (.reg 20) (.const 1)))))))

/-- All edges `i < M` (register `21`). -/
def edgeLoop : Stmt := .loop (.bin .lt (.reg 20) (.reg 21)) edgeBody

/-- **The §8.2 occurrence generator.** -/
def genProg : Stmt := .seq (.assign 20 (.const 0)) (.seq (.assign 25 (.const 0)) edgeLoop)

/-- The word registers written by one edge. -/
def edgeW (r : ℕ) : Prop := r ≤ 14 ∨ r = 20 ∨ r = 25 ∨ r = 26 ∨ (29 ≤ r ∧ r ≤ 34)

/-- The fixed input of the generator: `M, Y, E, AR, b, D` in registers `21, 22, 23, 24, 27, 28`,
the real `1` at the address `O` in register `19`, and the masses `y_j, d_j` of the edges `j < M` in
real memory at `Y + 2j`, `Y + 2j + 1`. -/
structure GenIn (M Y E AR b D O : ℕ) (y d : ℕ → ℝ) (st : State) : Prop where
  r19 : st.regs 19 = O
  r21 : st.regs 21 = M
  r22 : st.regs 22 = Y
  r23 : st.regs 23 = E
  r24 : st.regs 24 = AR
  r27 : st.regs 27 = b
  r28 : st.regs 28 = D
  one : st.rmem O = 1
  ys : ∀ j < M, st.rmem (Y + 2 * j) = y j
  ds : ∀ j < M, st.rmem (Y + 2 * j + 1) = d j

lemma GenIn.transfer {M Y E AR b D O : ℕ} {y d : ℕ → ℝ} {st st' : State}
    (h : GenIn M Y E AR b D O y d st) (hO : O < AR) (hY : Y + 2 * M ≤ AR)
    (hr : ∀ q, ¬ edgeW q → st'.regs q = st.regs q) (hm : ∀ a, a < AR → st'.rmem a = st.rmem a) :
    GenIn M Y E AR b D O y d st' :=
  ⟨by rw [hr 19 (by simp [edgeW]), h.r19], by rw [hr 21 (by simp [edgeW]), h.r21],
    by rw [hr 22 (by simp [edgeW]), h.r22], by rw [hr 23 (by simp [edgeW]), h.r23],
    by rw [hr 24 (by simp [edgeW]), h.r24], by rw [hr 27 (by simp [edgeW]), h.r27],
    by rw [hr 28 (by simp [edgeW]), h.r28], by rw [hm O hO, h.one],
    fun j hj => by rw [hm _ (by omega), h.ys j hj], fun j hj => by rw [hm _ (by omega), h.ds j hj]⟩

lemma getD_map_lt {α β : Type} {l : List α} {f : α → β} {s : ℕ} (h : s < l.length) (d : β)
    (d' : α) : (l.map f).getD s d = f (l.getD s d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getD_eq_getElem _ _ h]

/-- The word event `t` (fields at `E + 3t`, `E + 3t + 1`, `E + 3t + 2`). -/
def readEv (E : ℕ) (st : State) (t : ℕ) : ℕ × ℕ × ℕ :=
  (st.mem (E + 3 * t), st.mem (E + 3 * t + 1), st.mem (E + 3 * t + 2))

lemma edgeBody_run (hw : 1 ≤ w) {ω : ℕ → Bool} {M Y E AR b D O N : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hEN : E + 3 * N + 2 < 2 ^ w)
    (hAN : AR + N < 2 ^ w) (hY : Y + 2 * M ≤ AR)
    {st : State} (hin : GenIn M Y E AR b D O y d st) {i t : ℕ} (h20 : st.regs 20 = i) (hi : i < M)
    (h25 : st.regs 25 = t) {l : List (ℕ × ℕ)} {n : ℕ}
    (h : edgeR (y i) (d i) b D (shift st.pos ω) = some (l, n)) (htn : t + n ≤ N) :
    ∃ st' c, Run w p edgeBody st ω st' c ∧ st'.regs 20 = i + 1 ∧ st'.regs 25 = t + l.length ∧
      (∀ s < l.length, readEv E st' (t + s) = (i, (l.getD s (0, 0)).1, (l.getD s (0, 0)).2) ∧
        st'.rmem (AR + (t + s)) = 2 ^ (l.getD s (0, 0)).1 * d i) ∧
      (∀ a, a < E + 3 * t → st'.mem a = st.mem a) ∧
      (∀ a, a < AR + t → st'.rmem a = st.rmem a) ∧
      (∀ q, ¬ edgeW q → st'.regs q = st.regs q) ∧
      st'.pos = st.pos + n ∧ 2 * l.length ≤ n ∧ c ≤ 190 * n + 71 := by
  have h1 := pow_pos_one hw
  obtain ⟨cnt, n1, n2, hp, hl, rfl⟩ := bind_eq_some.1 h
  have hAw : AR < 2 ^ w := by omega
  have hev : ∀ c, c ≤ 1 → (addrY c).eval w st = some (Y + 2 * i + c) := by
    intro c hc
    have e1 : i + i < 2 ^ w := by omega
    have e3 : Y + (i + i) < 2 ^ w := by omega
    have e4 : Y + (i + i) + c < 2 ^ w := by omega
    have e5 : c < 2 ^ w := by omega
    simp [addrY, Expr.eval, BinOp.eval, hin.r22, h20, e1, e3, e4, e5]
    omega
  set s1 : State := { st with rregs := Function.update st.rregs 5 (y i) } with hs1
  have r1 : Run w p (.rassign 5 (.load (addrY 0))) st ω s1 9 := by
    have := Run.rassign (w := w) (p := p) (r := 5) (ω := ω) (st := st)
      (e := .load (addrY 0)) (v := y i)
      (by simp [RExpr.eval, hev 0 (by norm_num), hin.ys i hi])
    simpa [RExpr.size, Expr.size, addrY] using this
  set s2 : State := { s1 with rregs := Function.update s1.rregs 6 (d i) } with hs2
  have r2 : Run w p (.rassign 6 (.load (addrY 1))) s1 ω s2 9 := by
    have := Run.rassign (w := w) (p := p) (r := 6) (ω := ω) (st := s1)
      (e := .load (addrY 1)) (v := d i)
      (by
        have : (addrY 1).eval w s1 = some (Y + 2 * i + 1) := by rw [← hev 1 le_rfl]; rfl
        simp [RExpr.eval, this, s1, hin.ds i hi])
    simpa [RExpr.size, Expr.size, addrY] using this
  have g19 : s2.rmem (s2.regs 19) = 1 := by simp [s2, s1, hin.r19, hin.one]
  obtain ⟨s3, c3, r3, h14, hp3, hn1, hc3, hf3⟩ := ratioPois_run (p := p) hw (hy i) (hd i)
    (by simp [s2, s1]) (by simp [s2]) g19 (by simpa [s2, s1] using hp) (by omega)
  set s4 : State := { s3 with regs := Function.update s3.regs 26 cnt } with hs4
  have r4 : Run w p (.assign 26 (.reg 14)) s3 ω s4 2 := by
    have := Run.assign (w := w) (p := p) (r := 26) (ω := ω) (st := s3) (e := .reg 14) (v := cnt)
      (by simp [Expr.eval, h14])
    simpa [Expr.size] using this
  have hctx : Ctx i E AR b D (d i) s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s4]; rw [Function.update_of_ne (by norm_num), hf3.regs 20 (by simp [poisW])]
      simpa [s2, s1] using h20
    · simp only [s4]; rw [Function.update_of_ne (by norm_num), hf3.regs 23 (by simp [poisW])]
      simpa [s2, s1] using hin.r23
    · simp only [s4]; rw [Function.update_of_ne (by norm_num), hf3.regs 24 (by simp [poisW])]
      simpa [s2, s1] using hin.r24
    · simp only [s4]; rw [Function.update_of_ne (by norm_num), hf3.regs 27 (by simp [poisW])]
      simpa [s2, s1] using hin.r27
    · simp only [s4]; rw [Function.update_of_ne (by norm_num), hf3.regs 28 (by simp [poisW])]
      simpa [s2, s1] using hin.r28
    · simp only [s4]; rw [hf3.rregs 6 (by norm_num)]; simp [s2]
  have g25 : s4.regs 25 = t := by
    simp only [s4]; rw [Function.update_of_ne (by norm_num), hf3.regs 25 (by simp [poisW])]
    simpa [s2, s1] using h25
  rw [shift_shift, ← show s4.pos = st.pos + n1 by simp [s4, hp3, s2, s1]] at hl
  obtain ⟨s5, c5, r5, h255, hcont, fm5, fr5, freg5, -, hp5, hlen, hc5⟩ :=
    occLoop_run (p := p) (ω := ω) hw hb hb1 hD hEN hAN cnt s4 t l n2 hctx g25 (by simp [s4]) hl
      (by omega)
  have h20' : s5.regs 20 = i := by
    rw [freg5 20 (by simp [occW, occPreW])]; exact hctx.r20
  set s6 : State := { s5 with regs := Function.update s5.regs 20 (i + 1) } with hs6
  have r6 : Run w p (.assign 20 (.bin .add (.reg 20) (.const 1))) s5 ω s6 4 := by
    have := Run.assign (w := w) (p := p) (r := 20) (ω := ω) (st := s5)
      (e := .bin .add (.reg 20) (.const 1)) (v := i + 1)
      (by
        have : i + 1 < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, h20', this, h1])
    simpa [Expr.size] using this
  have hm4 : ∀ a, s4.mem a = st.mem a := fun a => by simp [s4, hf3.mem, s2, s1]
  have hr4 : ∀ a, s4.rmem a = st.rmem a := fun a => by simp [s4, hf3.rmem, s2, s1]
  have hrun : Run w p edgeBody st ω s6 _ := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))
  refine ⟨s6, _, hrun, by simp [s6], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s6]; rw [Function.update_of_ne (by norm_num), h255, hlen]
  · intro s hs
    obtain ⟨e0, e1, e2, e3⟩ := hcont s (by omega)
    exact ⟨by simp only [readEv, s6]; rw [e0, e1, e2], by simpa [s6] using e3⟩
  · intro a ha; simp only [s6]; rw [fm5 a ha, hm4]
  · intro a ha; simp only [s6]; rw [fr5 a ha, hr4]
  · intro q hq
    simp only [edgeW, not_or] at hq
    simp only [s6]
    rw [Function.update_of_ne hq.2.1, freg5 q (by simp only [occW, occPreW]; omega)]
    simp only [s4]
    rw [Function.update_of_ne hq.2.2.2.1, hf3.regs q (by simp only [poisW]; omega)]
  · simp only [s6]; rw [hp5]; simp [s4, hp3, s2, s1]; ring
  · have := repR_cell_le hb1 cnt _ _ _ hl
    omega

/-! ### All edges -/

lemma evts_length_cons (i : ℕ) (l : List (ℕ × ℕ)) (L : List (List (ℕ × ℕ))) :
    (evts i (l :: L)).length = l.length + (evts (i + 1) L).length := by
  simp [evts]

lemma edgeLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} {M Y E AR b D O N : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hEN : E + 3 * N + 2 < 2 ^ w)
    (hAN : AR + N < 2 ^ w) (hO : O < AR) (hY : Y + 2 * M ≤ AR) :
    ∀ k (st : State) (i t : ℕ) (L : List (List (ℕ × ℕ))) (n : ℕ), GenIn M Y E AR b D O y d st →
      st.regs 20 = i → i + k = M → st.regs 25 = t →
      genFrom y d b D i k (shift st.pos ω) = some (L, n) → t + n ≤ N →
      ∃ st' c, Run w p edgeLoop st ω st' c ∧ st'.regs 25 = t + (evts i L).length ∧
        (∀ s < (evts i L).length, readEv E st' (t + s) = (evts i L).getD s (0, 0, 0) ∧
          st'.rmem (AR + (t + s)) =
            2 ^ ((evts i L).getD s (0, 0, 0)).2.1 * d ((evts i L).getD s (0, 0, 0)).1) ∧
        (∀ a, a < E + 3 * t → st'.mem a = st.mem a) ∧
        (∀ a, a < AR + t → st'.rmem a = st.rmem a) ∧
        st'.pos = st.pos + n ∧ c ≤ 190 * n + 75 * k + 4 := by
  have h1 := pow_pos_one hw
  intro k
  induction k with
  | zero =>
    intro st i t L n hin h20 hik h25 h _
    simp only [genFrom, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hstop : (Expr.bin .lt (.reg 20) (.reg 21)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, h20, hin.r21, show M = i by omega]
    exact ⟨st, _, Run.loop_exit hstop, by simp [evts, h25], fun s hs => absurd hs (by simp [evts]),
      fun _ _ => rfl, fun _ _ => rfl, by simp, by simp [Expr.size]⟩
  | succ k ih =>
    intro st i t L n hin h20 hik h25 h htn
    obtain ⟨l, n1, n2, he, hm, rfl⟩ := bind_eq_some.1 h
    obtain ⟨L', hL', rfl⟩ := map_eq_some.1 hm
    obtain ⟨s1, c1, r1, h20', h25', hcont, fm1, fr1, freg1, hp1, hl1, hc1⟩ :=
      edgeBody_run (p := p) (ω := ω) (N := N) hw hy hd hb hb1 hD hEN hAN hY hin h20 (by omega) h25
        he (by omega)
    have hin1 : GenIn M Y E AR b D O y d s1 :=
      hin.transfer hO hY freg1 (fun a ha => fr1 a (by omega))
    rw [shift_shift, ← hp1] at hL'
    obtain ⟨s2, c2, r2, h252, hcont2, fm2, fr2, hp2, hc2⟩ :=
      ih s1 (i + 1) (t + l.length) L' n2 hin1 h20' (by omega) h25' hL' (by omega)
    have hgo : (Expr.bin .lt (.reg 20) (.reg 21)).eval w st = some 1 := by
      have : i < M := by omega
      simp [Expr.eval, BinOp.eval, h20, hin.r21, this, h1]
    refine ⟨s2, _, Run.loop_iter hgo one_ne_zero r1 r2, ?_, ?_, ?_, ?_, by rw [hp2, hp1]; ring,
      ?_⟩
    · rw [h252, evts_length_cons]; ring
    · intro s hs
      rw [evts_length_cons] at hs
      simp only [evts]
      by_cases hsl : s < l.length
      · have hlm : s < (l.map fun c => (i, c.1, c.2)).length := by simpa using hsl
        rw [List.getD_append _ _ _ _ hlm, getD_map_lt hsl _ (0, 0)]
        obtain ⟨e1, e2⟩ := hcont s hsl
        refine ⟨?_, ?_⟩
        · rw [← e1]; simp only [readEv]
          rw [fm2 _ (by omega), fm2 _ (by omega), fm2 _ (by omega)]
        · rw [fr2 _ (by omega), e2]
      · have hlm : (l.map fun c => (i, c.1, c.2)).length ≤ s := by simp; omega
        rw [List.getD_append_right _ _ _ _ hlm]
        simp only [List.length_map]
        obtain ⟨e1, e2⟩ := hcont2 (s - l.length) (by omega)
        rw [show t + s = t + l.length + (s - l.length) by omega]
        exact ⟨e1, e2⟩
    · intro a ha; rw [fm2 a (by omega), fm1 a ha]
    · intro a ha; rw [fr2 a (by omega), fr1 a ha]
    · simp only [Expr.size]; omega

/-- The event list written by the generator: events `t < T` (`T` in register `25`). -/
def outEv (E : ℕ) (st : State) : List (ℕ × ℕ × ℕ) := (List.range (st.regs 25)).map (readEv E st)

lemma outEv_eq {E : ℕ} {st : State} {l : List (ℕ × ℕ × ℕ)} (hlen : st.regs 25 = l.length)
    (hm : ∀ s < l.length, readEv E st s = l.getD s (0, 0, 0)) : outEv E st = l := by
  apply List.ext_getElem (by simp [outEv, hlen])
  intro j h1 h2
  simp only [outEv, List.getElem_map, List.getElem_range]
  rw [hm j h2, List.getD_eq_getElem _ _ h2]

/-- **Run theorem.** If the reader of the §8.2 law stops after `n ≤ N` bits with the per-edge
cells `L`, the generator halts, having read exactly these bits, with the event list `evts 0 L`
(edge id, `r`, `k`) at `E, E + 3, …` and the key registers `A = 2^r d_{edge}` at `AR, AR + 1, …`;
memory below `E` and real memory below `AR` (the input) are unchanged; cost
`≤ 190 n + 75 M + 10`. -/
theorem genProg_run (hw : 1 ≤ w) {ω : ℕ → Bool} {M Y E AR b D O N : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hEN : E + 3 * N + 2 < 2 ^ w)
    (hAN : AR + N < 2 ^ w) (hO : O < AR) (hY : Y + 2 * M ≤ AR)
    {st0 : State} (hin : GenIn M Y E AR b D O y d st0) {L : List (List (ℕ × ℕ))} {n : ℕ}
    (h : genFrom y d b D 0 M (shift st0.pos ω) = some (L, n)) (hn : n ≤ N) :
    ∃ st' c, Run w p genProg st0 ω st' c ∧ outEv E st' = evts 0 L ∧
      (∀ s < (evts 0 L).length,
        st'.rmem (AR + s) = 2 ^ ((evts 0 L).getD s (0, 0, 0)).2.1 * d ((evts 0 L).getD s (0, 0, 0)).1) ∧
      (∀ a, a < E → st'.mem a = st0.mem a) ∧ (∀ a, a < AR → st'.rmem a = st0.rmem a) ∧
      st'.pos = st0.pos + n ∧ c ≤ 190 * n + 75 * M + 10 := by
  set s1 : State := { st0 with regs := Function.update st0.regs 20 0 } with hs1
  have r1 : Run w p (.assign 20 (.const 0)) st0 ω s1 2 := by
    have := Run.assign (w := w) (p := p) (r := 20) (ω := ω) (st := st0) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  set s2 : State := { s1 with regs := Function.update s1.regs 25 0 } with hs2
  have r2 : Run w p (.assign 25 (.const 0)) s1 ω s2 2 := by
    have := Run.assign (w := w) (p := p) (r := 25) (ω := ω) (st := s1) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  have hin2 : GenIn M Y E AR b D O y d s2 := by
    refine hin.transfer hO hY (fun q hq => ?_) (fun a _ => rfl)
    simp only [edgeW, not_or] at hq
    simp only [s2, s1]
    rw [Function.update_of_ne hq.2.2.1, Function.update_of_ne hq.2.1]
  obtain ⟨s3, c3, r3, h25, hcont, fm, fr, hp3, hc3⟩ :=
    edgeLoop_run (p := p) (ω := ω) hw hy hd hb hb1 hD hEN hAN hO hY M s2 0 0 L n hin2
      (by simp [s2, s1]) (by omega) (by simp [s2]) (by simpa [s2, s1] using h) (by omega)
  have hrun := r1.seq (r2.seq r3)
  refine ⟨s3, _, hrun, outEv_eq (by rw [h25]; ring) (fun s hs => by simpa using (hcont s hs).1),
    fun s hs => by simpa using (hcont s hs).2, fun a ha => by rw [fm a (by omega)],
    fun a ha => by rw [fr a (by omega)], by rw [hp3], by omega⟩

/-- The reader of the generator's output: the flat event list of the §8.2 sampler. -/
def genReader (y d : ℕ → ℝ) (b D M : ℕ) : Reader (List (ℕ × ℕ × ℕ)) :=
  map (evts 0) (genFrom y d b D 0 M)

/-- **The generator refines the §8.2 reader** below `N` bits, at cost `≤ 190 n + 75 M + 10`. -/
theorem genProg_refines (hw : 1 ≤ w) {M Y E AR b D O N : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hEN : E + 3 * N + 2 < 2 ^ w)
    (hAN : AR + N < 2 ^ w) (hO : O < AR) (hY : Y + 2 * M ≤ AR)
    {st0 : State} (hin : GenIn M Y E AR b D O y d st0) :
    Refines w p genProg st0 (genReader y d b D M) (outEv E) N 190 (75 * M + 10) := by
  intro ω ev n h hn
  obtain ⟨L, hL, rfl⟩ := map_eq_some.1 h
  obtain ⟨st', c, hr, hout, -, -, -, -, hc⟩ :=
    genProg_run (p := p) hw hy hd hb hb1 hD hEN hAN hO hY hin hL hn.le
  exact ⟨st', c, hr, hout, hc⟩

/-- **(a) The generator halts outside the bad event.** For every stream outside
`Bad (genReader …) st0.pos N` (the sampler would read `≥ N` bits), the program halts, writing the
event list `evts 0 L` of the reader's per-edge output `L`, and the key registers. -/
theorem genProg_halts (hw : 1 ≤ w) {M Y E AR b D O N : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hEN : E + 3 * N + 2 < 2 ^ w)
    (hAN : AR + N < 2 ^ w) (hO : O < AR) (hY : Y + 2 * M ≤ AR)
    {st0 : State} (hin : GenIn M Y E AR b D O y d st0) {ω : ℕ → Bool}
    (hω : ω ∉ Bad (genReader y d b D M) st0.pos N) :
    ∃ L n st' c, genFrom y d b D 0 M (shift st0.pos ω) = some (L, n) ∧ n < N ∧
      Run w p genProg st0 ω st' c ∧ outEv E st' = evts 0 L ∧
      (∀ s < (evts 0 L).length,
        st'.rmem (AR + s) = 2 ^ ((evts 0 L).getD s (0, 0, 0)).2.1 * d ((evts 0 L).getD s (0, 0, 0)).1) ∧
      st'.pos = st0.pos + n ∧ c ≤ 190 * n + 75 * M + 10 := by
  obtain ⟨ev, n, h, hn⟩ := not_bad.1 hω
  obtain ⟨L, hL, rfl⟩ := map_eq_some.1 h
  obtain ⟨st', c, hr, hout, hA, -, -, hp, hc⟩ :=
    genProg_run (p := p) hw hy hd hb hb1 hD hEN hAN hO hY hin hL hn.le
  exact ⟨L, n, st', c, hL, hn, hr, hout, hA, hp, hc⟩

/-- The expected-bit bound of the generator: `∑_{j<M} (9 m_j + 11 + m_j (2 + 2b))`. -/
def genBits (y d : ℕ → ℝ) (b M : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range M, (9 * ENNReal.ofReal (y j / d j) + 11 +
    ENNReal.ofReal (y j / d j) * (2 + 2 * b))

theorem hasLaw_genReader {y d : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j) (m : ℕ → ℝ≥0)
    (hm : ∀ j, (m j : ℝ) = y j / d j) {b D : ℕ} [NeZero D] (hD1 : D ≤ 2 ^ b) (M : ℕ) :
    (genReader y d b D M).HasLaw ((genLaw m D 0 M).map (evts 0)) :=
  hasLaw_map _ (hasLaw_genFrom hy hd m hm hD1 M 0)

theorem EBits_genReader {y d : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j) {b D : ℕ}
    [NeZero D] (hD1 : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D) (M : ℕ) :
    EBits (genReader y d b D M) ≤ genBits y d b M := by
  set m : ℕ → ℝ≥0 := fun j => (y j / d j).toNNReal
  have hm : ∀ j, (m j : ℝ) = y j / d j := fun j => Real.coe_toNNReal _ (div_nonneg (hy j) (hd j).le)
  rw [genReader, EBits_map _ (hasLaw_genFrom hy hd m hm hD1 M 0)]
  simpa [genBits] using EBits_genFrom hy hd hD1 hD2 M 0

/-- **(b) Law of the generator's output.** With count means `m_j = y_j/d_j` (in the paper
`y_j = L c_a`, `d_j = κ_f` for the original edge `a` of group `E_f`), the event list written by
`genProg` has, up to the probability of the bad event, exactly the §8.2 law
`(genLaw m D 0 M).map (evts 0)`: independent `Po(m_j)` counts per edge, and for each occurrence an
independent cell `(r, k)` with `P = 2^{−r−1}/D` (`genLaw_apply`, `edgeLaw_apply`,
`cellPMF_apply`, `cellPMF_trunc`). The bad event has probability `≤ genBits/N`. -/
theorem genProg_law (hw : 1 ≤ w) {M Y E AR b D O N : ℕ} [NeZero D] {y d : ℕ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j) (m : ℕ → ℝ≥0) (hm : ∀ j, (m j : ℝ) = y j / d j)
    (hD1 : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D) (hN0 : N ≠ 0)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hEN : E + 3 * N + 2 < 2 ^ w)
    (hAN : AR + N < 2 ^ w) (hO : O < AR) (hY : Y + 2 * M ≤ AR)
    {st0 : State} (hin : GenIn M Y E AR b D O y d st0) (ev : List (ℕ × ℕ × ℕ)) :
    (genLaw m D 0 M).map (evts 0) ev ≤ coins (ProgOut w p genProg st0 (outEv E) ev) +
        coins (Bad (genReader y d b D M) st0.pos N) ∧
      coins (ProgOut w p genProg st0 (outEv E) ev) ≤ (genLaw m D 0 M).map (evts 0) ev +
        coins (Bad (genReader y d b D M) st0.pos N) ∧
      coins (Bad (genReader y d b D M) st0.pos N) ≤ genBits y d b M / N := by
  have hlaw := hasLaw_genReader hy hd m hm hD1 M
  obtain ⟨h1, h2⟩ := refines_law hlaw
    (genProg_refines (p := p) hw hy hd hb hb1 hD hEN hAN hO hY hin) ev
  exact ⟨h1, h2, (bad_le hlaw.1 st0.pos hN0).trans
    (ENNReal.div_le_div_right (EBits_genReader hy hd hD1 hD2 M) _)⟩

/-- **(c) Expected cost of the generator.** On the event that fewer than `N` bits are read, the
expected operation count is `≤ 190 · genBits + 75 M + 10`, where
`genBits = ∑_{j<M} (9 m_j + 11 + m_j (2 + 2b))`: with `b = O(log D) = O(log K)` and
`∑_j m_j = E[N_occ]` (`edgeLaw_count`, `pois_mean`), this is `O(M + E[N_occ] · log K)`. -/
theorem genProg_cost (hw : 1 ≤ w) {M Y E AR b D O N : ℕ} [NeZero D] {y d : ℕ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j) (hD1 : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hEN : E + 3 * N + 2 < 2 ^ w)
    (hAN : AR + N < 2 ^ w) (hO : O < AR) (hY : Y + 2 * M ≤ AR)
    {st0 : State} (hin : GenIn M Y E AR b D O y d st0) :
    ∫⁻ ω, (Bad (genReader y d b D M) st0.pos N)ᶜ.indicator (haltCost w p genProg st0) ω ∂coins ≤
      190 * genBits y d b M + ((75 * M + 10 : ℕ) : ℝ≥0∞) := by
  set m : ℕ → ℝ≥0 := fun j => (y j / d j).toNNReal
  have hm : ∀ j, (m j : ℝ) = y j / d j := fun j => Real.coe_toNNReal _ (div_nonneg (hy j) (hd j).le)
  have hlaw := hasLaw_genReader hy hd m hm hD1 M
  refine (refines_cost hlaw.1
    (genProg_refines (p := p) hw hy hd hb hb1 hD hEN hAN hO hY hin)).trans ?_
  gcongr
  · norm_num
  · exact EBits_genReader hy hd hD1 hD2 M

/-! ### The flat event list determines the per-edge cells -/

lemma evts_fst_ge : ∀ (L : List (List (ℕ × ℕ))) (i : ℕ), ∀ e ∈ evts i L, i ≤ e.1
  | [], _, e, he => by simp [evts] at he
  | l :: L, i, e, he => by
    simp only [evts, List.mem_append, List.mem_map] at he
    rcases he with ⟨c, -, rfl⟩ | he
    · exact le_rfl
    · have := evts_fst_ge L (i + 1) e he; omega

lemma evts_cons_inj {i : ℕ} {l l' : List (ℕ × ℕ)} {L L' : List (List (ℕ × ℕ))}
    (h : evts i (l :: L) = evts i (l' :: L')) : l = l' ∧ evts (i + 1) L = evts (i + 1) L' := by
  simp only [evts] at h
  set g : ℕ × ℕ → ℕ × ℕ × ℕ := fun c => (i, c.1, c.2)
  have key : ∀ (a b : List (ℕ × ℕ)) (A B : List (List (ℕ × ℕ))),
      a.map g ++ evts (i + 1) A = b.map g ++ evts (i + 1) B → ¬ a.length < b.length := by
    intro a b A B hab hlt
    have h1 : (a.map g ++ evts (i + 1) A)[a.length]? = (evts (i + 1) A)[0]? := by
      rw [List.getElem?_append_right (by simp)]; simp
    have h2 : (b.map g ++ evts (i + 1) B)[a.length]? = some (g (b[a.length])) := by
      rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map,
        List.getElem?_eq_getElem hlt]
      rfl
    rw [hab, h2] at h1
    obtain ⟨e, he⟩ : ∃ e, (evts (i + 1) A)[0]? = some e := ⟨_, h1.symm⟩
    have hmem : e ∈ evts (i + 1) A := List.mem_of_getElem? he
    rw [he, Option.some.injEq] at h1
    have := evts_fst_ge A (i + 1) e hmem
    rw [← h1] at this
    simp [g] at this
  have hlen : l.length = l'.length := by
    rcases lt_trichotomy l.length l'.length with hlt | heq | hgt
    · exact absurd hlt (key l l' L L' h)
    · exact heq
    · exact absurd hgt (key l' l L' L h.symm)
  obtain ⟨hm, hr⟩ := List.append_inj h (by simpa using hlen)
  refine ⟨?_, hr⟩
  have hinj : Function.Injective g := by
    intro x y hxy; simp only [g, Prod.mk.injEq] at hxy; exact Prod.ext hxy.2.1 hxy.2.2
  exact List.map_injective_iff.2 hinj hm

lemma evts_inj : ∀ (k i : ℕ) (L L' : List (List (ℕ × ℕ))), L.length = k → L'.length = k →
    evts i L = evts i L' → L = L'
  | 0, _, [], [], _, _, _ => rfl
  | k + 1, i, l :: L, l' :: L', hL, hL', h => by
    obtain ⟨rfl, h2⟩ := evts_cons_inj h
    rw [evts_inj k (i + 1) L L' (by simpa using hL) (by simpa using hL') h2]

lemma genLaw_length (m : ℕ → ℝ≥0) (D : ℕ) [NeZero D] {k i : ℕ} {L : List (List (ℕ × ℕ))}
    (hL : genLaw m D i k L ≠ 0) : L.length = k := by
  rw [genLaw_apply] at hL
  by_contra h; exact hL (by simp [h])

/-- **The output event list has exactly the §8.2 law:** for every per-edge cell assignment `L` of
the `M` edges, the flat list `evts 0 L` has probability
`genLaw m D 0 M L = ∏_{j<M} Po_{m_j}(|L_j|) ∏_{c ∈ L_j} 2^{−r_c−1}/D` (`genLaw_apply`,
`edgeLaw_apply`, `cellPMF_apply`); other lists have probability `0`. -/
theorem genLaw_map_evts (m : ℕ → ℝ≥0) (D : ℕ) [NeZero D] (M : ℕ) (L : List (List (ℕ × ℕ)))
    (hL : L.length = M) : (genLaw m D 0 M).map (evts 0) (evts 0 L) = genLaw m D 0 M L := by
  rw [PMF.map_apply, tsum_eq_single L]
  · simp
  · intro L' hne
    by_cases h0 : genLaw m D 0 M L' = 0
    · simp [h0]
    · rw [ite_eq_right]
      intro h
      exact hne (evts_inj M 0 L' L (genLaw_length m D h0) hL h.symm)

/-- **The expected-bit bound in terms of the total mean:**
`genBits = 11 M + (11 + 2b) ∑_{j<M} m_j`, i.e. `O(m + E[N] log K)`. -/
theorem genBits_eq (y d : ℕ → ℝ) (b M : ℕ) :
    genBits y d b M = 11 * M + (11 + 2 * b) * ∑ j ∈ Finset.range M, ENNReal.ofReal (y j / d j) := by
  rw [genBits, Finset.mul_sum]
  have : ∀ j ∈ Finset.range M, (9 * ENNReal.ofReal (y j / d j) + 11 +
      ENNReal.ofReal (y j / d j) * (2 + 2 * b)) =
      11 + (11 + 2 * b) * ENNReal.ofReal (y j / d j) := fun j _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  simp [mul_comm]

end

end ExactMinCut.Section08.GenProgram

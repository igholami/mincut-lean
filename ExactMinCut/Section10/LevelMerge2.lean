import Mathlib
import ExactMinCut.Section10.LevelMerge

/-!
# The merge loop of the level schedule on the machine

`LevelMerge.pointer_merge` reduces the merge of the shared grid with the tree-time groups to a
pointer iteration `pSt` whose every decision compares the grid point `gIdx 1 D z` with the group
time `L[g]`, and whose emitted values `pVal (pSt j)` are the merged batch times `mergeT (j+1)`. This
file runs that iteration on the machine.

## (1) The two-sided comparison

A group time is `T / d` with `T = 1024K` and the group's denominator `d = 2^R c > 0` in real memory
(`LevelTables.tau_run`); a grid point is `gW / (2^{E0}·2D)` with `gW = (D+1+j)·2^s`
(`LevelMerge.gIdx_word`). By cross-multiplication (`cmp_le_iff`, `cmp_ge_iff`)

* `T/d ≤ gIdx z  ⟺  Tb ≤ Y` and `gIdx z ≤ T/d  ⟺  Y ≤ Tb`,

where `Tb = 2^{E0}·(1024K·2D)` (a constant, kept in real register `22`) and
`Y = 2^s·((D+1+j)·d)`. `cmpProg` loads `d` through the tables (`SA + g + 1 → OA + · → TD + ·`),
computes `Y` with real additions only (`mulP`, then `dblP` by `s`), and leaves **both** bits:
register `166 = [Tb ≤ Y]` and `167 = [Y ≤ Tb]` (`cmp_run`). Together they decide `<`, `=`, `>`.

## (2) The merge loop

Registers: `152` the position `z mod D`, `153 = D`, `154` the exponent `s = E0 + ⌊z/D⌋`, `160` the
group pointer `g`, `161` the output index `j`, `162 = G` (number of groups), `163 = M` (number of
batches), `170 = SA`, `171 = OA`, `172 = TD`, `173 = BR`. Each iteration of `mergeLoop` follows
`pStep` exactly: if `g < G` it compares; on `gIdx z < L[g]` it emits the grid point and advances
`z`; on `L[g] < gIdx z` it emits the group and advances `g`; on equality it emits the group and
advances both; if `g = G` it emits the grid point. A record is two words at `BR + 2j`: the kind
(`0` grid, `1` tree group) and the payload (`(z mod D) + D·s` for a grid point, `g` for a group).

* `merge_run`: from the loop invariant at `j = 0` the loop halts after `M` iterations; record `j`
  is `(recK (pSt j), recP (pSt j))` for every `j < M`; word memory outside `[BR, BR+2M)`, real memory
  and the stream position are unchanged; cost `≤ M · (26D + 13·Smax + 204) + 4`.
* `rec_decode`: a record decodes (`recVal`) to `pVal (pSt j)`; with `pointer_merge`,
  `merge_records`: the records decode to `mergeT (j + 1)` — the merged batch times.
-/

namespace ExactMinCut.Section10.LevelMerge2

open ExactMinCut.Model ExactMinCut.Section09 ExactMinCut.Section09.CompSched
open ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section09.GridProgram
open ExactMinCut.Section10.LevelTables ExactMinCut.Section10.LevelMerge

noncomputable section

/-! ## (1) The comparison, mathematically -/

section Cmp

variable {D E0 K : ℕ}

/-- The constant side `2^{E0}·(1024K·2D)`. -/
def Tb (D E0 K : ℕ) : ℝ := 2 ^ E0 * ((1024 * K * (2 * D) : ℕ) : ℝ)

/-- The grid side `2^s·((D+1+j)·d)` of the comparison at grid index `z`. -/
def Yv (D E0 : ℕ) (z : ℤ) (d : ℝ) : ℝ :=
  2 ^ ((E0 : ℤ) + z / (D : ℤ)).toNat * (((D + 1 + (z % (D : ℤ)).toNat : ℕ) : ℝ) * d)

lemma cmp_le_iff (hD : 1 ≤ D) {z : ℤ} (hz : 0 ≤ (E0 : ℤ) + z / D) {d : ℝ} (hd : 0 < d) :
    1024 * (K : ℝ) / d ≤ gIdx 1 D z ↔ Tb D E0 K ≤ Yv D E0 z d := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [gIdx_word (E0 := E0) hD z hz, div_le_div_iff₀ hd (by positivity)]
  unfold Tb Yv gW
  push_cast
  constructor <;> intro h <;> nlinarith [h]

lemma cmp_ge_iff (hD : 1 ≤ D) {z : ℤ} (hz : 0 ≤ (E0 : ℤ) + z / D) {d : ℝ} (hd : 0 < d) :
    gIdx 1 D z ≤ 1024 * (K : ℝ) / d ↔ Yv D E0 z d ≤ Tb D E0 K := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [gIdx_word (E0 := E0) hD z hz, div_le_div_iff₀ (by positivity) hd]
  unfold Tb Yv gW
  push_cast
  constructor <;> intro h <;> nlinarith [h]

end Cmp

/-! ## (1) The comparison program -/

section CmpProg

variable {w : ℕ} {p : Program}

/-- The group denominator `rmem (TD + mem (OA + mem (SA + g + 1)))`. -/
def ldE : RExpr :=
  .load (.bin .add (.reg 172)
    (.load (.bin .add (.reg 171) (.load (.bin .add (.bin .add (.reg 170) (.reg 160)) (.const 1))))))

/-- **The two-sided comparison.** -/
def cmpProg : Stmt :=
  .seq (.rassign 20 ldE) <|
  .seq (.assign 36 (.bin .add (.bin .add (.reg 153) (.const 1)) (.reg 152))) <|
  .seq (.rassign 10 (.reg 20)) <|
  .seq mulP <|
  .seq (dblP 15 165 154) <|
  .seq (.assign 166 (.rle (.reg 22) (.reg 15))) (.assign 167 (.rle (.reg 15) (.reg 22)))

theorem cmp_run (hw : 1 ≤ w) {ω : ℕ → Bool} {SA OA TD g ps e D j s : ℕ} {d T₀ : ℝ}
    (st : State) (h170 : st.regs 170 = SA) (h171 : st.regs 171 = OA) (h172 : st.regs 172 = TD)
    (h160 : st.regs 160 = g) (h152 : st.regs 152 = j) (h153 : st.regs 153 = D)
    (h154 : st.regs 154 = s) (h22 : st.rregs 22 = T₀)
    (hSA : SA + g + 1 < 2 ^ w) (hps : st.mem (SA + g + 1) = ps) (hOA : OA + ps < 2 ^ w)
    (he : st.mem (OA + ps) = e) (hTD : TD + e < 2 ^ w) (hd : st.rmem (TD + e) = d)
    (hDj : D + 1 + j < 2 ^ w) (hs : s < 2 ^ w) :
    ∃ st' c, Run w p cmpProg st ω st' c ∧
      st'.regs 166 = (if T₀ ≤ 2 ^ s * (((D + 1 + j : ℕ) : ℝ) * d) then 1 else 0) ∧
      st'.regs 167 = (if 2 ^ s * (((D + 1 + j : ℕ) : ℝ) * d) ≤ T₀ then 1 else 0) ∧
      (∀ r, r ≠ 35 → r ≠ 36 → r ≠ 165 → r ≠ 166 → r ≠ 167 → st'.regs r = st.regs r) ∧
      (∀ r, r ≠ 10 → r ≠ 15 → r ≠ 20 → st'.rregs r = st.rregs r) ∧
      st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos ∧
      c ≤ 13 * (D + 1 + j) + 13 * s + 60 := by
  -- 1. load the denominator
  set a1 : State := { st with rregs := Function.update st.rregs 20 d } with ha1
  have q1 : Run w p (.rassign 20 ldE) st ω a1 (ldE.size + 1) := by
    refine Run.rassign (w := w) (p := p) (r := 20) (ω := ω) (st := st) (e := ldE) (v := d) ?_
    have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
    have hSg : SA + g < 2 ^ w := by omega
    simp [ldE, RExpr.eval, Expr.eval, BinOp.eval, h170, h160, h171, h172, hSg, hSA, h1, hps,
      hOA, he, hTD, hd]
  -- 2. reg 36 := D + 1 + j
  set a2 : State := { a1 with regs := Function.update a1.regs 36 (D + 1 + j) } with ha2
  have q2 : Run w p (.assign 36 (.bin .add (.bin .add (.reg 153) (.const 1)) (.reg 152))) a1 ω a2
      6 := by
    have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
    have hD1 : D + 1 < 2 ^ w := by omega
    have := Run.assign (w := w) (p := p) (r := 36) (ω := ω) (st := a1)
      (e := .bin .add (.bin .add (.reg 153) (.const 1)) (.reg 152)) (v := D + 1 + j)
      (by simp [Expr.eval, BinOp.eval, a1, h153, h152, h1, hD1, hDj])
    simpa [Expr.size] using this
  -- 3. rreg 10 := d
  set a3 : State := { a2 with rregs := Function.update a2.rregs 10 d } with ha3
  have q3 : Run w p (.rassign 10 (.reg 20)) a2 ω a3 2 := by
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 10) (ω := ω) (st := a2)
      (e := .reg 20) (v := d) (by simp [RExpr.eval, a2, a1])
  -- 4. mulP
  obtain ⟨a4, c4, q4, e15, p4, m4, rm4, g4, rg4, k4⟩ :=
    mulP_run (p := p) (ω := ω) (K := D + 1 + j) (U := d) hw hDj a3 (by simp [a3, a2])
      (by simp [a3])
  -- 5. dblP 15 by s
  have h154' : a4.regs 154 = s := by
    rw [g4 154 (by norm_num)]; simp [a3, a2, a1, h154]
  obtain ⟨a5, c5, q5, e15', p5, m5, rm5, g5, rg5, k5⟩ :=
    dblP_run (p := p) (ω := ω) (ra := 15) (rc := 165) (rt := 154) (S := s)
      (x := ((D + 1 + j : ℕ) : ℝ) * d) hw (by norm_num) hs a4 h154' e15
  have v22 : a5.rregs 22 = T₀ := by
    rw [rg5 22 (by norm_num), rg4 22 (by norm_num)]; simp [a3, a2, a1, h22]
  -- 6, 7. the two bits
  set Y : ℝ := 2 ^ s * (((D + 1 + j : ℕ) : ℝ) * d) with hY
  set b1 : ℕ := if T₀ ≤ Y then 1 else 0 with hb1
  set b2 : ℕ := if Y ≤ T₀ then 1 else 0 with hb2
  set a6 : State := { a5 with regs := Function.update a5.regs 166 b1 } with ha6
  have q6 : Run w p (.assign 166 (.rle (.reg 22) (.reg 15))) a5 ω a6 4 := by
    simpa [Expr.size, RExpr.size] using Run.assign (w := w) (p := p) (r := 166) (ω := ω)
      (st := a5) (e := .rle (.reg 22) (.reg 15)) (v := b1)
      (by simp [Expr.eval, RExpr.eval, v22, e15', hb1, hY]; omega)
  set a7 : State := { a6 with regs := Function.update a6.regs 167 b2 } with ha7
  have q7 : Run w p (.assign 167 (.rle (.reg 15) (.reg 22))) a6 ω a7 4 := by
    simpa [Expr.size, RExpr.size] using Run.assign (w := w) (p := p) (r := 167) (ω := ω)
      (st := a6) (e := .rle (.reg 15) (.reg 22)) (v := b2)
      (by simp [Expr.eval, RExpr.eval, a6, v22, e15', hb2, hY]; omega)
  refine ⟨a7, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7))))), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp [a7, a6]
  · simp [a7]
  · intro r r35 r36 r165 r166 r167
    simp only [a7, a6]
    rw [Function.update_of_ne r167, Function.update_of_ne r166, g5 r r165, g4 r r35]
    simp [a3, a2, a1, Function.update_of_ne r36]
  · intro r r10 r15 r20
    simp only [a7, a6]
    rw [rg5 r r15, rg4 r r15]
    simp [a3, a2, a1, Function.update_of_ne r10, Function.update_of_ne r20]
  · simp only [a7, a6]; rw [m5, m4]
  · simp only [a7, a6]; rw [rm5, rm4]
  · simp only [a7, a6]; rw [p5, p4]
  · simp [ldE, RExpr.size, Expr.size] at k4 k5 ⊢
    omega

end CmpProg

/-! ## (2) Records -/

section Records

open Classical

variable (D E0 : ℕ) (L : List ℝ)

/-- A pointer state emits a tree group (rather than a grid point). -/
def isTree (s : ℤ × ℕ) : Prop := ∃ h : s.2 < L.length, ¬ gIdx 1 D s.1 < L[s.2]

/-- The kind word of a record: `1` for a tree group, `0` for a grid point. -/
def recK (s : ℤ × ℕ) : ℕ := if isTree D L s then 1 else 0

/-- The word code of a grid index: position in the block plus `D` times the exponent. -/
def encZ (z : ℤ) : ℕ := (z % (D : ℤ)).toNat + D * ((E0 : ℤ) + z / (D : ℤ)).toNat

/-- The payload word of a record. -/
def recP (s : ℤ × ℕ) : ℕ := if isTree D L s then s.2 else encZ D E0 s.1

/-- Decoding a record to the batch time it stands for. -/
def recVal (k pay : ℕ) : ℝ :=
  if k = 1 then L.getD pay 0
  else (((D + 1 + pay % D : ℕ) : ℝ) * 2 ^ (pay / D)) / (2 ^ E0 * (2 * D))

variable {D E0 L}

/-- **Records decode to the emitted values.** -/
theorem rec_decode (hD : 1 ≤ D) {s : ℤ × ℕ} (hz : 0 ≤ (E0 : ℤ) + s.1 / D) :
    recVal D E0 L (recK D L s) (recP D E0 L s) = pVal 1 D L s := by
  obtain ⟨-, h2, h3⟩ := divmod hD s.1
  by_cases ht : isTree D L s
  · obtain ⟨hg, hn⟩ := ht
    have ht' : isTree D L s := ⟨hg, hn⟩
    have k1 : recK D L s = 1 := by simp [recK, ht']
    have p1 : recP D E0 L s = s.2 := by simp [recP, ht']
    rw [k1, p1]
    simp [recVal, pVal, hg, hn]
  · have hk : recK D L s = 0 := by simp [recK, ht]
    have hp : recP D E0 L s = encZ D E0 s.1 := by simp [recP, ht]
    rw [hk, hp]
    have hlt : (s.1 % (D : ℤ)).toNat < D := by omega
    have e1 : encZ D E0 s.1 % D = (s.1 % (D : ℤ)).toNat := by
      unfold encZ; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have e2 : encZ D E0 s.1 / D = ((E0 : ℤ) + s.1 / (D : ℤ)).toNat := by
      unfold encZ; rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
    have hv : recVal D E0 L 0 (encZ D E0 s.1) = gIdx 1 D s.1 := by
      simp only [recVal, show ¬ ((0 : ℕ) = 1) from by norm_num, ↓reduceIte, e1, e2]
      rw [gIdx_word (E0 := E0) hD s.1 hz]
      unfold gW; push_cast; ring
    rw [hv]
    unfold pVal
    split_ifs with hg h1
    · rfl
    · exact absurd ⟨hg, h1⟩ ht
    · rfl

end Records

/-! ## (2) The machine steps -/

section Steps

variable {w : ℕ} {p : Program}

/-- The record address `BR + 2j`. -/
def recA : Expr := .bin .add (.reg 173) (.bin .add (.reg 161) (.reg 161))

/-- Write a record: kind `k`, payload `pe`. -/
def emitP (k : ℕ) (pe : Expr) : Stmt :=
  .seq (.store recA (.const k)) (.store (.bin .add recA (.const 1)) pe)

theorem emitP_run (hw : 1 ≤ w) {ω : ℕ → Bool} {BR j k v : ℕ} {pe : Expr} (st : State)
    (h173 : st.regs 173 = BR) (h161 : st.regs 161 = j) (hA : BR + 2 * j + 1 < 2 ^ w)
    (hk : k < 2 ^ w) (hpe : ∀ s0 : State, s0.regs = st.regs → pe.eval w s0 = some v) :
    ∃ st' c, Run w p (emitP k pe) st ω st' c ∧
      st'.mem = Function.update (Function.update st.mem (BR + 2 * j) k) (BR + 2 * j + 1) v ∧
      st'.regs = st.regs ∧ st'.rregs = st.rregs ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos ∧
      c ≤ pe.size + 16 := by
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hjj : j + j < 2 ^ w := by omega
  have hB : BR + (j + j) < 2 ^ w := by omega
  have hB1 : BR + (j + j) + 1 < 2 ^ w := by omega
  have ea : recA.eval w st = some (BR + 2 * j) := by
    simp [recA, Expr.eval, BinOp.eval, h173, h161, hjj, hB]; ring
  set s1 : State :=
    { st with mem := Function.update st.mem (BR + 2 * j) k, touched := st.touch (BR + 2 * j) }
    with hs1
  have q1 : Run w p (.store recA (.const k)) st ω s1 (recA.size + (Expr.const k).size + 1) :=
    Run.store ea (by simp [Expr.eval, hk])
  have ea2 : (Expr.bin .add recA (.const 1)).eval w s1 = some (BR + 2 * j + 1) := by
    simp [recA, Expr.eval, BinOp.eval, s1, h173, h161, hjj, hB, hB1, h1]; ring_nf
  have hv : pe.eval w s1 = some v := hpe s1 rfl
  set s2 : State :=
    { s1 with mem := Function.update s1.mem (BR + 2 * j + 1) v,
               touched := s1.touch (BR + 2 * j + 1) }
    with hs2
  have q2 := Run.store (w := w) (p := p) (ω := ω) ea2 hv
  refine ⟨s2, _, q1.seq q2, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [recA, Expr.size]
  omega

/-- Move to the next grid point: `j := j + 1` inside a block, else `j := 0` and `s := s + 1`. -/
def advZ : Stmt :=
  .cond (.bin .lt (.bin .add (.reg 152) (.const 1)) (.reg 153))
    (.assign 152 (.bin .add (.reg 152) (.const 1)))
    (.seq (.assign 152 (.const 0)) (.assign 154 (.bin .add (.reg 154) (.const 1))))

theorem advZ_run (hw : 1 ≤ w) {ω : ℕ → Bool} {D E0 : ℕ} (hD : 1 ≤ D) (z : ℤ)
    (hz : 0 ≤ (E0 : ℤ) + z / D) (st : State) (h152 : st.regs 152 = (z % (D : ℤ)).toNat)
    (h153 : st.regs 153 = D) (h154 : st.regs 154 = ((E0 : ℤ) + z / (D : ℤ)).toNat)
    (hDw : D + 1 < 2 ^ w) (hs : ((E0 : ℤ) + z / (D : ℤ)).toNat + 1 < 2 ^ w) :
    ∃ st' c, Run w p advZ st ω st' c ∧ st'.regs 152 = ((z + 1) % (D : ℤ)).toNat ∧
      st'.regs 154 = ((E0 : ℤ) + (z + 1) / (D : ℤ)).toNat ∧
      (∀ r, r ≠ 152 → r ≠ 154 → st'.regs r = st.regs r) ∧ st'.mem = st.mem ∧
      st'.rmem = st.rmem ∧ st'.rregs = st.rregs ∧ st'.pos = st.pos ∧ c ≤ 16 := by
  obtain ⟨-, h2, h3⟩ := divmod hD z
  have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hj1 : (z % (D : ℤ)).toNat + 1 < 2 ^ w := by omega
  by_cases hj : (z % (D : ℤ)).toNat + 1 < D
  · obtain ⟨e1, e2⟩ := succ_in hD z hj
    have he : (Expr.bin .lt (.bin .add (.reg 152) (.const 1)) (.reg 153)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h152, h153, hj, hj1, hp1]
    set s1 : State := { st with regs := Function.update st.regs 152 ((z % (D : ℤ)).toNat + 1) }
      with hs1
    have r1 : Run w p (.assign 152 (.bin .add (.reg 152) (.const 1))) st ω s1 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 152) (ω := ω) (st := st)
        (e := .bin .add (.reg 152) (.const 1)) (v := (z % (D : ℤ)).toNat + 1)
        (by simp [Expr.eval, BinOp.eval, h152, hj1, hp1])
    refine ⟨s1, _, Run.cond he (by simpa using r1), ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · simp [s1, e2]
    · simp [s1, h154, e1]
    · intro r a _; simp [s1, Function.update_of_ne a]
    · simp [Expr.size]
  · have hj' : (z % (D : ℤ)).toNat + 1 = D := by omega
    obtain ⟨e1, e2⟩ := succ_out hD z hj'
    have he : (Expr.bin .lt (.bin .add (.reg 152) (.const 1)) (.reg 153)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, h152, h153, hj, hj1, hp1]
    set s1 : State := { st with regs := Function.update st.regs 152 0 } with hs1
    have r1 : Run w p (.assign 152 (.const 0)) st ω s1 2 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 152) (ω := ω) (st := st)
        (e := .const 0) (v := 0) (by simp [Expr.eval])
    set S := ((E0 : ℤ) + z / (D : ℤ)).toNat with hS
    set s2 : State := { s1 with regs := Function.update s1.regs 154 (S + 1) } with hs2
    have r2 : Run w p (.assign 154 (.bin .add (.reg 154) (.const 1))) s1 ω s2 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 154) (ω := ω) (st := s1)
        (e := .bin .add (.reg 154) (.const 1)) (v := S + 1)
        (by simp [Expr.eval, BinOp.eval, s1, h154, hp1, hs])
    refine ⟨s2, _, Run.cond he (by simpa using r1.seq r2), ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · simp [s2, s1, e2]
    · simp [s2, e1]; omega
    · intro r a b; simp [s2, s1, Function.update_of_ne a, Function.update_of_ne b]
    · simp [Expr.size]

end Steps

/-! ## (2) The loop -/

section Loop

variable {w : ℕ} {p : Program}

/-- The payload of a grid record: `(z mod D) + D·s`. -/
def grPay : Expr := .bin .add (.reg 152) (.bin .mul (.reg 153) (.reg 154))

def emitG : Stmt := emitP 0 grPay
def emitT : Stmt := emitP 1 (.reg 160)
def incG : Stmt := .assign 160 (.bin .add (.reg 160) (.const 1))
def incJ : Stmt := .assign 161 (.bin .add (.reg 161) (.const 1))

/-- One pointer step (`pStep`) on the machine. -/
def branch : Stmt :=
  .cond (.bin .lt (.reg 160) (.reg 162))
    (.seq cmpProg
      (.cond (.reg 166)
        (.cond (.reg 167) (.seq emitT (.seq advZ incG)) (.seq emitT incG))
        (.seq emitG advZ)))
    (.seq emitG advZ)

def body : Stmt := .seq branch incJ

/-- **The merge loop.** -/
def mergeLoop : Stmt := .loop (.bin .lt (.reg 161) (.reg 163)) body

/-- The hypotheses of the merge loop: the group tables, the address layout, word bounds. -/
structure Hyp (w D E0 K G M SA OA TD BR Smax : ℕ) (L : List ℝ) (z₀ : ℤ) (g₀ : ℕ)
    (posf ef : ℕ → ℕ) (dg : ℕ → ℝ) (mem0 : ℕ → ℕ) (rmem0 : ℕ → ℝ) : Prop where
  hw : 1 ≤ w
  hD : 1 ≤ D
  hlen : L.length = G
  hg₀ : g₀ ≤ G
  hL : ∀ g (h : g < L.length), L[g] = 1024 * (K : ℝ) / dg g
  hdg : ∀ g, g < G → 0 < dg g
  hps : ∀ g, g < G → mem0 (SA + g + 1) = posf g
  he : ∀ g, g < G → mem0 (OA + posf g) = ef g
  hd : ∀ g, g < G → rmem0 (TD + ef g) = dg g
  hSAB : SA + G + 1 ≤ BR
  hOAB : ∀ g, g < G → OA + posf g < BR
  hTDw : ∀ g, g < G → TD + ef g < 2 ^ w
  hBR : BR + 2 * M + 1 < 2 ^ w
  hD2 : 2 * D + 1 < 2 ^ w
  hz : ∀ j, j ≤ M → 0 ≤ (E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D
  hs : ∀ j, j ≤ M → D * (((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D).toNat + 1) + D < 2 ^ w
  hSm : ∀ j, j ≤ M → ((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D).toNat ≤ Smax

/-- The loop invariant after `j` iterations. -/
def Inv (D E0 K G M SA OA TD BR : ℕ) (L : List ℝ) (z₀ : ℤ) (g₀ : ℕ) (mem0 : ℕ → ℕ)
    (rmem0 : ℕ → ℝ) (pos0 : ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 152 = ((pSt 1 D L z₀ g₀ j).1 % (D : ℤ)).toNat ∧ st.regs 153 = D ∧
  st.regs 154 = ((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / (D : ℤ)).toNat ∧
  st.regs 160 = (pSt 1 D L z₀ g₀ j).2 ∧ st.regs 161 = j ∧ st.regs 162 = G ∧ st.regs 163 = M ∧
  st.regs 170 = SA ∧ st.regs 171 = OA ∧ st.regs 172 = TD ∧ st.regs 173 = BR ∧
  st.rregs 22 = Tb D E0 K ∧ st.rmem = rmem0 ∧ st.pos = pos0 ∧
  (∀ a, (a < BR ∨ BR + 2 * j ≤ a) → st.mem a = mem0 a) ∧
  (∀ i, i < j → st.mem (BR + 2 * i) = recK D L (pSt 1 D L z₀ g₀ i) ∧
    st.mem (BR + 2 * i + 1) = recP D E0 L (pSt 1 D L z₀ g₀ i))

lemma pSt_le {D : ℕ} {L : List ℝ} {z₀ : ℤ} {g₀ : ℕ} (hg : g₀ ≤ L.length) (j : ℕ) :
    (pSt 1 D L z₀ g₀ j).2 ≤ L.length := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    show (pStep 1 D L (pSt 1 D L z₀ g₀ j)).2 ≤ L.length
    unfold pStep
    split_ifs <;> simp <;> omega

/-- The common end of an iteration: `j := j + 1` re-establishes the invariant. -/
lemma inv_succ {ω : ℕ → Bool} {D E0 K G M SA OA TD BR : ℕ} {L : List ℝ} {z₀ : ℤ} {g₀ : ℕ}
    {mem0 : ℕ → ℕ} {rmem0 : ℕ → ℝ} {pos0 j : ℕ} {st st2 : State}
    (hj : j + 1 < 2 ^ w)
    (hI : Inv D E0 K G M SA OA TD BR L z₀ g₀ mem0 rmem0 pos0 j st)
    (h152 : st2.regs 152 = ((pSt 1 D L z₀ g₀ (j + 1)).1 % (D : ℤ)).toNat)
    (h154 : st2.regs 154 = ((E0 : ℤ) + (pSt 1 D L z₀ g₀ (j + 1)).1 / (D : ℤ)).toNat)
    (h160 : st2.regs 160 = (pSt 1 D L z₀ g₀ (j + 1)).2)
    (hr : ∀ r, r ≠ 35 → r ≠ 36 → r ≠ 152 → r ≠ 154 → r ≠ 160 → r ≠ 165 → r ≠ 166 → r ≠ 167 →
      st2.regs r = st.regs r)
    (h22 : st2.rregs 22 = st.rregs 22) (hrm : st2.rmem = st.rmem) (hpos : st2.pos = st.pos)
    (hmem : st2.mem = Function.update (Function.update st.mem (BR + 2 * j)
      (recK D L (pSt 1 D L z₀ g₀ j))) (BR + 2 * j + 1) (recP D E0 L (pSt 1 D L z₀ g₀ j))) :
    ∃ st3, Run w p incJ st2 ω st3 4 ∧
      Inv D E0 K G M SA OA TD BR L z₀ g₀ mem0 rmem0 pos0 (j + 1) st3 := by
  obtain ⟨i152, i153, i154, i160, i161, i162, i163, i170, i171, i172, i173, i22, irm, ipos,
    imem, irec⟩ := hI
  have e161 : st2.regs 161 = j := by rw [hr 161 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact i161
  set st3 : State := { st2 with regs := Function.update st2.regs 161 (j + 1) } with hst3
  have q : Run w p incJ st2 ω st3 4 := by
    simpa [incJ, Expr.size] using Run.assign (w := w) (p := p) (r := 161) (ω := ω) (st := st2)
      (e := .bin .add (.reg 161) (.const 1)) (v := j + 1)
      (by simp [Expr.eval, BinOp.eval, e161, hj, show (1 : ℕ) < 2 ^ w by omega])
  refine ⟨st3, q, ?_⟩
  have keep : ∀ r, r ≠ 35 → r ≠ 36 → r ≠ 152 → r ≠ 154 → r ≠ 160 → r ≠ 161 → r ≠ 165 →
      r ≠ 166 → r ≠ 167 → st3.regs r = st.regs r := by
    intro r a b c d e f g h i
    simp only [st3]; rw [Function.update_of_ne f]; exact hr r a b c d e g h i
  refine ⟨by simp [st3, h152], by rw [keep 153 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), i153],
    by simp [st3, h154], by simp [st3, h160], by simp [st3], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [keep 162 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), i162]
  · rw [keep 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), i163]
  · rw [keep 170 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), i170]
  · rw [keep 171 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), i171]
  · rw [keep 172 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), i172]
  · rw [keep 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), i173]
  · simp only [st3]; rw [h22, i22]
  · simp only [st3]; rw [hrm, irm]
  · simp only [st3]; rw [hpos, ipos]
  · intro a ha
    simp only [st3]; rw [hmem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact imem a (by omega)
  · intro i hi
    simp only [st3]; rw [hmem]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact irec i hi
    · simp

end Loop

/-! ### The three paths of a step -/

section Paths

variable {w : ℕ} {p : Program}

/-- Emit the grid point and advance `z`. -/
lemma gridPath (hw : 1 ≤ w) {ω : ℕ → Bool} {D E0 BR j : ℕ} (hD : 1 ≤ D) (z : ℤ)
    (hz : 0 ≤ (E0 : ℤ) + z / D) (stX : State) (h152 : stX.regs 152 = (z % (D : ℤ)).toNat)
    (h153 : stX.regs 153 = D) (h154 : stX.regs 154 = ((E0 : ℤ) + z / (D : ℤ)).toNat)
    (h161 : stX.regs 161 = j) (h173 : stX.regs 173 = BR) (hA : BR + 2 * j + 1 < 2 ^ w)
    (hDw : D + 1 < 2 ^ w) (hs : ((E0 : ℤ) + z / (D : ℤ)).toNat + 1 < 2 ^ w)
    (hpay : (z % (D : ℤ)).toNat + D * ((E0 : ℤ) + z / (D : ℤ)).toNat < 2 ^ w) :
    ∃ st' c, Run w p (.seq emitG advZ) stX ω st' c ∧
      st'.regs 152 = ((z + 1) % (D : ℤ)).toNat ∧
      st'.regs 154 = ((E0 : ℤ) + (z + 1) / (D : ℤ)).toNat ∧
      (∀ r, r ≠ 152 → r ≠ 154 → st'.regs r = stX.regs r) ∧
      st'.mem = Function.update (Function.update stX.mem (BR + 2 * j) 0) (BR + 2 * j + 1)
        (encZ D E0 z) ∧
      st'.rmem = stX.rmem ∧ st'.rregs = stX.rregs ∧ st'.pos = stX.pos ∧ c ≤ 40 := by
  have hmul : D * ((E0 : ℤ) + z / (D : ℤ)).toNat < 2 ^ w := by omega
  obtain ⟨s1, c1, q1, m1, g1, rg1, rm1, p1, k1⟩ :=
    emitP_run (p := p) (ω := ω) (k := 0) (v := encZ D E0 z) (pe := grPay) hw stX h173 h161 hA
      (by omega) (fun s0 hs0 => by
        simp [grPay, Expr.eval, BinOp.eval, hs0, h152, h153, h154, hmul, hpay, encZ])
  obtain ⟨s2, c2, q2, a152, a154, ar, am, arm, arr, ap, k2⟩ :=
    advZ_run (p := p) (ω := ω) hw hD z hz s1 (by rw [g1]; exact h152) (by rw [g1]; exact h153)
      (by rw [g1]; exact h154) hDw hs
  refine ⟨s2, _, q1.seq q2, a152, a154, fun r a b => by rw [ar r a b, g1], by rw [am, m1],
    by rw [arm, rm1], by rw [arr, rg1], by rw [ap, p1], ?_⟩
  simp [grPay, Expr.size] at k1
  omega

/-- Emit the tree group and advance `g`. -/
lemma treePath (hw : 1 ≤ w) {ω : ℕ → Bool} {BR j g : ℕ} (stX : State)
    (h160 : stX.regs 160 = g) (h161 : stX.regs 161 = j) (h173 : stX.regs 173 = BR)
    (hA : BR + 2 * j + 1 < 2 ^ w) (hg : g + 1 < 2 ^ w) :
    ∃ st' c, Run w p (.seq emitT incG) stX ω st' c ∧ st'.regs 160 = g + 1 ∧
      (∀ r, r ≠ 160 → st'.regs r = stX.regs r) ∧
      st'.mem = Function.update (Function.update stX.mem (BR + 2 * j) 1) (BR + 2 * j + 1) g ∧
      st'.rmem = stX.rmem ∧ st'.rregs = stX.rregs ∧ st'.pos = stX.pos ∧ c ≤ 25 := by
  have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨s1, c1, q1, m1, g1, rg1, rm1, p1, k1⟩ :=
    emitP_run (p := p) (ω := ω) (k := 1) (v := g) (pe := .reg 160) hw stX h173 h161 hA hp1
      (fun s0 hs0 => by simp [Expr.eval, hs0, h160])
  set s2 : State := { s1 with regs := Function.update s1.regs 160 (g + 1) } with hs2
  have q2 : Run w p incG s1 ω s2 4 := by
    simpa [incG, Expr.size] using Run.assign (w := w) (p := p) (r := 160) (ω := ω) (st := s1)
      (e := .bin .add (.reg 160) (.const 1)) (v := g + 1)
      (by simp [Expr.eval, BinOp.eval, g1, h160, hg, hp1])
  refine ⟨s2, _, q1.seq q2, by simp [s2], fun r a => by simp [s2, Function.update_of_ne a, g1],
    by simp [s2, m1], by simp [s2, rm1], by simp [s2, rg1], by simp [s2, p1], ?_⟩
  simp [Expr.size] at k1
  omega

/-- Emit the tree group and advance both `z` and `g` (equal times). -/
lemma bothPath (hw : 1 ≤ w) {ω : ℕ → Bool} {D E0 BR j g : ℕ} (hD : 1 ≤ D) (z : ℤ)
    (hz : 0 ≤ (E0 : ℤ) + z / D) (stX : State) (h152 : stX.regs 152 = (z % (D : ℤ)).toNat)
    (h153 : stX.regs 153 = D) (h154 : stX.regs 154 = ((E0 : ℤ) + z / (D : ℤ)).toNat)
    (h160 : stX.regs 160 = g) (h161 : stX.regs 161 = j) (h173 : stX.regs 173 = BR)
    (hA : BR + 2 * j + 1 < 2 ^ w) (hDw : D + 1 < 2 ^ w)
    (hs : ((E0 : ℤ) + z / (D : ℤ)).toNat + 1 < 2 ^ w) (hg : g + 1 < 2 ^ w) :
    ∃ st' c, Run w p (.seq emitT (.seq advZ incG)) stX ω st' c ∧
      st'.regs 152 = ((z + 1) % (D : ℤ)).toNat ∧
      st'.regs 154 = ((E0 : ℤ) + (z + 1) / (D : ℤ)).toNat ∧ st'.regs 160 = g + 1 ∧
      (∀ r, r ≠ 152 → r ≠ 154 → r ≠ 160 → st'.regs r = stX.regs r) ∧
      st'.mem = Function.update (Function.update stX.mem (BR + 2 * j) 1) (BR + 2 * j + 1) g ∧
      st'.rmem = stX.rmem ∧ st'.rregs = stX.rregs ∧ st'.pos = stX.pos ∧ c ≤ 45 := by
  have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨s1, c1, q1, m1, g1, rg1, rm1, p1, k1⟩ :=
    emitP_run (p := p) (ω := ω) (k := 1) (v := g) (pe := .reg 160) hw stX h173 h161 hA hp1
      (fun s0 hs0 => by simp [Expr.eval, hs0, h160])
  obtain ⟨s2, c2, q2, a152, a154, ar, am, arm, arr, ap, k2⟩ :=
    advZ_run (p := p) (ω := ω) hw hD z hz s1 (by rw [g1]; exact h152) (by rw [g1]; exact h153)
      (by rw [g1]; exact h154) hDw hs
  have e160 : s2.regs 160 = g := by
    rw [ar 160 (by norm_num) (by norm_num), g1, h160]
  set s3 : State := { s2 with regs := Function.update s2.regs 160 (g + 1) } with hs3
  have q3 : Run w p incG s2 ω s3 4 := by
    simpa [incG, Expr.size] using Run.assign (w := w) (p := p) (r := 160) (ω := ω) (st := s2)
      (e := .bin .add (.reg 160) (.const 1)) (v := g + 1)
      (by simp [Expr.eval, BinOp.eval, e160, hg, hp1])
  refine ⟨s3, _, q1.seq (q2.seq q3), by simp [s3, a152], by simp [s3, a154], by simp [s3],
    fun r a b c => by simp [s3, Function.update_of_ne c, ar r a b, g1],
    by simp [s3, am, m1], by simp [s3, arm, rm1], by simp [s3, arr, rg1], by simp [s3, ap, p1],
    ?_⟩
  simp [Expr.size] at k1
  omega

end Paths

/-! ### One iteration -/

section Body

open Classical

variable {w : ℕ} {p : Program}

/-- **One iteration of the merge loop performs one pointer step.** -/
theorem body_run {ω : ℕ → Bool} {D E0 K G M SA OA TD BR Smax : ℕ} {L : List ℝ} {z₀ : ℤ}
    {g₀ : ℕ} {posf ef : ℕ → ℕ} {dg : ℕ → ℝ} {mem0 : ℕ → ℕ} {rmem0 : ℕ → ℝ} {pos0 j : ℕ}
    {st : State} (H : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg mem0 rmem0)
    (hjM : j < M) (hI : Inv D E0 K G M SA OA TD BR L z₀ g₀ mem0 rmem0 pos0 j st) :
    ∃ st' c, Run w p body st ω st' c ∧
      Inv D E0 K G M SA OA TD BR L z₀ g₀ mem0 rmem0 pos0 (j + 1) st' ∧
      c ≤ 26 * D + 13 * Smax + 200 := by
  have hw := H.hw
  have hD := H.hD
  have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨i152, i153, i154, i160, i161, i162, i163, i170, i171, i172, i173, i22, irm, ipos,
    imem, irec⟩ := id hI
  set P := pSt 1 D L z₀ g₀ j with hP
  have hstep : pSt 1 D L z₀ g₀ (j + 1) = pStep 1 D L P := rfl
  have hzj := H.hz j hjM.le
  have hsj := H.hs j hjM.le
  have hSmj := H.hSm j hjM.le
  obtain ⟨-, h2, h3⟩ := divmod hD P.1
  set s := ((E0 : ℤ) + P.1 / (D : ℤ)).toNat with hsdef
  have hjp : (P.1 % (D : ℤ)).toNat < D := by omega
  have hsD : s + 1 ≤ D * (s + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hs1 : s + 1 < 2 ^ w := by omega
  have hpay : (P.1 % (D : ℤ)).toNat + D * s < 2 ^ w := by
    have : D * (s + 1) = D * s + D := by ring
    omega
  have hBR := H.hBR
  have hA : BR + 2 * j + 1 < 2 ^ w := by omega
  have hD2 := H.hD2
  have hDw : D + 1 < 2 ^ w := by omega
  have hgle : P.2 ≤ G := H.hlen ▸ pSt_le (H.hlen ▸ H.hg₀) j
  have hG : G + 1 < 2 ^ w := by have := H.hSAB; omega
  have hjw : j + 1 < 2 ^ w := by omega
  by_cases hgG : P.2 < G
  · -- compare
    have hgl : P.2 < L.length := H.hlen ▸ hgG
    have hguard : (Expr.bin .lt (.reg 160) (.reg 162)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, i160, i162, hgG, hp1]
    have hSAg : SA + P.2 + 1 < BR := by have := H.hSAB; omega
    obtain ⟨st1, c1, q1, c166, c167, cr, crr, cm, crm, cp, k1⟩ :=
      cmp_run (p := p) (ω := ω) (ps := posf P.2) (e := ef P.2) (d := dg P.2)
        (j := (P.1 % (D : ℤ)).toNat) (s := s) hw st i170 i171 i172 i160 i152 i153 i154 i22
        (by omega) (by rw [imem _ (Or.inl hSAg), H.hps _ hgG])
        (by have := H.hOAB _ hgG; omega)
        (by rw [imem _ (Or.inl (H.hOAB _ hgG)), H.he _ hgG]) (H.hTDw _ hgG)
        (by rw [irm, H.hd _ hgG]) (by omega) (by omega)
    have hdpos := H.hdg _ hgG
    have hLg := H.hL _ hgl
    have hle : L[P.2] ≤ gIdx 1 D P.1 ↔ Tb D E0 K ≤ Yv D E0 P.1 (dg P.2) := by
      rw [hLg]; exact cmp_le_iff hD hzj hdpos
    have hge : gIdx 1 D P.1 ≤ L[P.2] ↔ Yv D E0 P.1 (dg P.2) ≤ Tb D E0 K := by
      rw [hLg]; exact cmp_ge_iff hD hzj hdpos
    have eY : Yv D E0 P.1 (dg P.2) = 2 ^ s * (((D + 1 + (P.1 % (D : ℤ)).toNat : ℕ) : ℝ) *
        dg P.2) := rfl
    -- the registers the paths read are unchanged by the comparison
    have x152 : st1.regs 152 = (P.1 % (D : ℤ)).toNat := by
      rw [cr 152 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), i152]
    have x153 : st1.regs 153 = D := by
      rw [cr 153 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), i153]
    have x154 : st1.regs 154 = s := by
      rw [cr 154 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), i154]
    have x160 : st1.regs 160 = P.2 := by
      rw [cr 160 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), i160]
    have x161 : st1.regs 161 = j := by
      rw [cr 161 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), i161]
    have x173 : st1.regs 173 = BR := by
      rw [cr 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), i173]
    have x22 : st1.rregs 22 = st.rregs 22 := crr 22 (by norm_num) (by norm_num) (by norm_num)
    have xr : ∀ r, r ≠ 35 → r ≠ 36 → r ≠ 165 → r ≠ 166 → r ≠ 167 → st1.regs r = st.regs r :=
      cr
    by_cases hT : Tb D E0 K ≤ Yv D E0 P.1 (dg P.2)
    · have e166 : st1.regs 166 = 1 := by rw [c166, ← eY]; simp [hT]
      have hn : ¬ gIdx 1 D P.1 < L[P.2] := not_lt.2 (hle.2 hT)
      have htree : isTree D L P := ⟨hgl, hn⟩
      have hK : recK D L P = 1 := by simp [recK, htree]
      have hPy : recP D E0 L P = P.2 := by simp [recP, htree]
      by_cases hT2 : Yv D E0 P.1 (dg P.2) ≤ Tb D E0 K
      · -- equal: emit the group, advance both
        have e167 : st1.regs 167 = 1 := by rw [c167, ← eY]; simp [hT2]
        have hnn : ¬ L[P.2] < gIdx 1 D P.1 := not_lt.2 (hge.2 hT2)
        have hnext : pSt 1 D L z₀ g₀ (j + 1) = (P.1 + 1, P.2 + 1) := by
          rw [hstep]; simp [pStep, hgl, hn, hnn]
        obtain ⟨st2, c2, q2, b152, b154, b160, br, bm, brm, brr, bp, k2⟩ :=
          bothPath (p := p) (ω := ω) hw hD P.1 hzj st1 x152 x153 x154 x160 x161 x173 hA hDw
            hs1 (by omega)
        obtain ⟨st3, q3, hI3⟩ := inv_succ (p := p) (ω := ω) hjw hI
          (by rw [hnext, b152]) (by rw [hnext, b154]) (by rw [hnext, b160])
          (fun r a b c d e f g h => by rw [br r c d e, xr r a b f g h])
          (by rw [brr, x22]) (by rw [brm, crm]) (by rw [bp, cp])
          (by rw [bm, cm, hK, hPy])
        have r7 := Run.cond (w := w) (p := p) (st := st1) (e := .reg 167) (s := .seq emitT (.seq advZ incG))
          (t := .seq emitT incG) (v := 1) (by simp [Expr.eval, e167]) (by simpa using q2)
        have r6 := Run.cond (w := w) (p := p) (st := st1) (e := .reg 166)
          (s := .cond (.reg 167) (.seq emitT (.seq advZ incG)) (.seq emitT incG))
          (t := .seq emitG advZ) (v := 1) (by simp [Expr.eval, e166]) (by simpa using r7)
        have hb := Run.cond (w := w) (p := p) (s := .seq cmpProg
          (.cond (.reg 166) (.cond (.reg 167) (.seq emitT (.seq advZ incG)) (.seq emitT incG))
            (.seq emitG advZ))) (t := .seq emitG advZ) hguard (by simpa using q1.seq r6)
        refine ⟨st3, _, (by unfold body; exact hb.seq q3), hI3, ?_⟩
        simp [Expr.size] at k1 ⊢
        omega
      · -- the group is earlier: emit it, advance g
        have e167 : st1.regs 167 = 0 := by rw [c167, ← eY]; simp [hT2]
        have hlt : L[P.2] < gIdx 1 D P.1 := lt_of_not_ge (fun h => hT2 (hge.1 h))
        have hnext : pSt 1 D L z₀ g₀ (j + 1) = (P.1, P.2 + 1) := by
          rw [hstep]; simp [pStep, hgl, hn, hlt]
        obtain ⟨st2, c2, q2, b160, br, bm, brm, brr, bp, k2⟩ :=
          treePath (p := p) (ω := ω) hw st1 x160 x161 x173 hA (by omega)
        obtain ⟨st3, q3, hI3⟩ := inv_succ (p := p) (ω := ω) hjw hI
          (by rw [hnext, br 152 (by norm_num), x152])
          (by rw [hnext, br 154 (by norm_num), x154]) (by rw [hnext, b160])
          (fun r a b c d e f g h => by rw [br r e, xr r a b f g h])
          (by rw [brr, x22]) (by rw [brm, crm]) (by rw [bp, cp])
          (by rw [bm, cm, hK, hPy])
        have r7 := Run.cond (w := w) (p := p) (st := st1) (e := .reg 167) (s := .seq emitT (.seq advZ incG))
          (t := .seq emitT incG) (v := 0) (by simp [Expr.eval, e167]) (by simpa using q2)
        have r6 := Run.cond (w := w) (p := p) (st := st1) (e := .reg 166)
          (s := .cond (.reg 167) (.seq emitT (.seq advZ incG)) (.seq emitT incG))
          (t := .seq emitG advZ) (v := 1) (by simp [Expr.eval, e166]) (by simpa using r7)
        have hb := Run.cond (w := w) (p := p) (s := .seq cmpProg
          (.cond (.reg 166) (.cond (.reg 167) (.seq emitT (.seq advZ incG)) (.seq emitT incG))
            (.seq emitG advZ))) (t := .seq emitG advZ) hguard (by simpa using q1.seq r6)
        refine ⟨st3, _, (by unfold body; exact hb.seq q3), hI3, ?_⟩
        simp [Expr.size] at k1 ⊢
        omega
    · -- the grid point is earlier: emit it, advance z
      have e166 : st1.regs 166 = 0 := by rw [c166, ← eY]; simp [hT]
      have hlt : gIdx 1 D P.1 < L[P.2] := lt_of_not_ge (fun h => hT (hle.1 h))
      have hntree : ¬ isTree D L P := fun ⟨_, h⟩ => h hlt
      have hK : recK D L P = 0 := by simp [recK, hntree]
      have hPy : recP D E0 L P = encZ D E0 P.1 := by simp [recP, hntree]
      have hnext : pSt 1 D L z₀ g₀ (j + 1) = (P.1 + 1, P.2) := by
        rw [hstep]; simp [pStep, hgl, hlt]
      obtain ⟨st2, c2, q2, b152, b154, br, bm, brm, brr, bp, k2⟩ :=
        gridPath (p := p) (ω := ω) hw hD P.1 hzj st1 x152 x153 x154 x161 x173 hA hDw hs1 hpay
      obtain ⟨st3, q3, hI3⟩ := inv_succ (p := p) (ω := ω) hjw hI
        (by rw [hnext, b152]) (by rw [hnext, b154])
        (by rw [hnext, br 160 (by norm_num) (by norm_num), x160])
        (fun r a b c d e f g h => by rw [br r c d, xr r a b f g h])
        (by rw [brr, x22]) (by rw [brm, crm]) (by rw [bp, cp])
        (by rw [bm, cm, hK, hPy])
      have r6 := Run.cond (w := w) (p := p) (st := st1) (e := .reg 166)
        (s := .cond (.reg 167) (.seq emitT (.seq advZ incG)) (.seq emitT incG))
        (t := .seq emitG advZ) (v := 0) (by simp [Expr.eval, e166]) (by simpa using q2)
      have hb := Run.cond (w := w) (p := p) (s := .seq cmpProg
        (.cond (.reg 166) (.cond (.reg 167) (.seq emitT (.seq advZ incG)) (.seq emitT incG))
          (.seq emitG advZ))) (t := .seq emitG advZ) hguard (by simpa using q1.seq r6)
      refine ⟨st3, _, (by unfold body; exact hb.seq q3), hI3, ?_⟩
      simp [Expr.size] at k1 ⊢
      omega
  · -- no groups left: emit the grid point, advance z
    have hgl : ¬ P.2 < L.length := by rw [H.hlen]; exact hgG
    have hguard : (Expr.bin .lt (.reg 160) (.reg 162)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, i160, i162, hgG]
    have hntree : ¬ isTree D L P := fun ⟨h, _⟩ => hgl h
    have hK : recK D L P = 0 := by simp [recK, hntree]
    have hPy : recP D E0 L P = encZ D E0 P.1 := by simp [recP, hntree]
    have hnext : pSt 1 D L z₀ g₀ (j + 1) = (P.1 + 1, P.2) := by
      rw [hstep]; simp [pStep, hgl]
    obtain ⟨st2, c2, q2, b152, b154, br, bm, brm, brr, bp, k2⟩ :=
      gridPath (p := p) (ω := ω) hw hD P.1 hzj st i152 i153 i154 i161 i173 hA hDw hs1 hpay
    obtain ⟨st3, q3, hI3⟩ := inv_succ (p := p) (ω := ω) hjw hI
      (by rw [hnext, b152]) (by rw [hnext, b154])
      (by rw [hnext, br 160 (by norm_num) (by norm_num), i160])
      (fun r a b c d e f g h => br r c d)
      (by rw [brr]) brm bp (by rw [bm, hK, hPy])
    have hb := Run.cond (w := w) (p := p) (s := .seq cmpProg
      (.cond (.reg 166) (.cond (.reg 167) (.seq emitT (.seq advZ incG)) (.seq emitT incG))
        (.seq emitG advZ))) (t := .seq emitG advZ) hguard (by simpa using q2)
    refine ⟨st3, _, (by unfold body; exact hb.seq q3), hI3, ?_⟩
    simp [Expr.size]
    omega

end Body

/-! ### The loop and its output -/

section Run

variable {w : ℕ} {p : Program}

/-- The invariant at the start. -/
lemma inv_zero {D E0 K G M SA OA TD BR : ℕ} {L : List ℝ} {z₀ : ℤ} {g₀ : ℕ} (st : State)
    (h152 : st.regs 152 = (z₀ % (D : ℤ)).toNat) (h153 : st.regs 153 = D)
    (h154 : st.regs 154 = ((E0 : ℤ) + z₀ / (D : ℤ)).toNat) (h160 : st.regs 160 = g₀)
    (h161 : st.regs 161 = 0) (h162 : st.regs 162 = G) (h163 : st.regs 163 = M)
    (h170 : st.regs 170 = SA) (h171 : st.regs 171 = OA) (h172 : st.regs 172 = TD)
    (h173 : st.regs 173 = BR) (h22 : st.rregs 22 = Tb D E0 K) :
    Inv D E0 K G M SA OA TD BR L z₀ g₀ st.mem st.rmem st.pos 0 st :=
  ⟨h152, h153, h154, h160, h161, h162, h163, h170, h171, h172, h173, h22, rfl, rfl,
    fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- **The merge loop runs `M` pointer steps.** -/
theorem loop_run {ω : ℕ → Bool} {D E0 K G M SA OA TD BR Smax : ℕ} {L : List ℝ} {z₀ : ℤ}
    {g₀ : ℕ} {posf ef : ℕ → ℕ} {dg : ℕ → ℝ} {mem0 : ℕ → ℕ} {rmem0 : ℕ → ℝ} {pos0 : ℕ}
    (H : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg mem0 rmem0) :
    ∀ (r j : ℕ) (st : State), j + r = M →
      Inv D E0 K G M SA OA TD BR L z₀ g₀ mem0 rmem0 pos0 j st →
      ∃ st' c, Run w p mergeLoop st ω st' c ∧
        Inv D E0 K G M SA OA TD BR L z₀ g₀ mem0 rmem0 pos0 M st' ∧
        c ≤ r * (26 * D + 13 * Smax + 204) + 4
  | 0, j, st, hjr, hI => by
    have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by have := H.hw; omega)
    obtain ⟨-, -, -, -, i161, -, i163, -⟩ := id hI
    have hjM : j = M := by omega
    have hg : (Expr.bin .lt (.reg 161) (.reg 163)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, i161, i163, hjM]
    refine ⟨st, _, Run.loop_exit hg, ?_, by simp [Expr.size]⟩
    subst hjM; exact hI
  | r + 1, j, st, hjr, hI => by
    have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by have := H.hw; omega)
    have hjM : j < M := by omega
    obtain ⟨-, -, -, -, i161, -, i163, -⟩ := id hI
    have hg : (Expr.bin .lt (.reg 161) (.reg 163)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, i161, i163, hjM, hp1]
    obtain ⟨st1, c1, q1, hI1, k1⟩ := body_run (p := p) (ω := ω) H hjM hI
    obtain ⟨st2, c2, q2, hI2, k2⟩ := loop_run H r (j + 1) st1 (by omega) hI1
    refine ⟨st2, _, Run.loop_iter hg one_ne_zero q1 q2, hI2, ?_⟩
    simp only [Expr.size]
    have : (r + 1) * (26 * D + 13 * Smax + 204) = r * (26 * D + 13 * Smax + 204) +
      (26 * D + 13 * Smax + 204) := by ring
    omega

/-- **The merge loop writes the records.** From the starting invariant, the loop halts after `M`
iterations; record `j` is `(recK (pSt j), recP (pSt j))`; word memory outside `[BR, BR+2M)`, real
memory and the stream position are unchanged. -/
theorem merge_run {ω : ℕ → Bool} {D E0 K G M SA OA TD BR Smax : ℕ} {L : List ℝ} {z₀ : ℤ}
    {g₀ : ℕ} {posf ef : ℕ → ℕ} {dg : ℕ → ℝ} {st : State}
    (H : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg st.mem st.rmem)
    (hI : Inv D E0 K G M SA OA TD BR L z₀ g₀ st.mem st.rmem st.pos 0 st) :
    ∃ st' c, Run w p mergeLoop st ω st' c ∧
      (∀ j, j < M → st'.mem (BR + 2 * j) = recK D L (pSt 1 D L z₀ g₀ j) ∧
        st'.mem (BR + 2 * j + 1) = recP D E0 L (pSt 1 D L z₀ g₀ j)) ∧
      (∀ a, (a < BR ∨ BR + 2 * M ≤ a) → st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos ∧
      c ≤ M * (26 * D + 13 * Smax + 204) + 4 := by
  obtain ⟨st', c, q, hI', hc⟩ := loop_run (p := p) (ω := ω) (pos0 := st.pos) H M 0 st
    (by omega) hI
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, irm, ipos, imem, irec⟩ := hI'
  exact ⟨st', c, q, irec, imem, irm, ipos, hc⟩

/-- **The records are the merged batch times.** With the merge hypotheses of `pointer_merge`,
record `j` decodes to `mergeT (j + 1)`. -/
theorem merge_records {ω : ℕ → Bool} {D E0 K G M SA OA TD BR Smax : ℕ} {L : List ℝ} {z₀ : ℤ}
    {g₀ : ℕ} {posf ef : ℕ → ℕ} {dg : ℕ → ℝ} {st : State} {t₀ : ℝ}
    (H : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg st.mem st.rmem)
    (hI : Inv D E0 K G M SA OA TD BR L z₀ g₀ st.mem st.rmem st.pos 0 st)
    (hmono : StrictMono (gIdx 1 D)) (hL : L.Pairwise (· < ·))
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hg₀ : PInv L g₀ t₀) :
    ∃ st' c, Run w p mergeLoop st ω st' c ∧
      (∀ j, j < M → recVal D E0 L (st'.mem (BR + 2 * j)) (st'.mem (BR + 2 * j + 1)) =
        mergeT 1 D L t₀ z₀ (j + 1)) ∧
      (∀ a, (a < BR ∨ BR + 2 * M ≤ a) → st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos ∧
      c ≤ M * (26 * D + 13 * Smax + 204) + 4 := by
  obtain ⟨st', c, q, hrec, hmem, hrm, hpos, hc⟩ := merge_run (p := p) (ω := ω) H hI
  refine ⟨st', c, q, fun j hj => ?_, hmem, hrm, hpos, hc⟩
  obtain ⟨e1, e2⟩ := hrec j hj
  rw [e1, e2, rec_decode H.hD (H.hz j hj.le)]
  exact ((pointer_merge hmono hL hz₀ hz₀' hg₀ j).2.2).symm

end Run

end

end ExactMinCut.Section10.LevelMerge2

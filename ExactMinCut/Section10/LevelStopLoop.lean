import Mathlib
import ExactMinCut.Section10.LevelStop
import ExactMinCut.Section09.EventGenProgram
import ExactMinCut.Model.Programs.MatulaFull

/-!
# Per-batch event offsets and the batch-wise stopping loop

Paper reference: Algorithm 2, step 4 ("select the first complete physical time meeting the
component bound in the last MST").

**Part A — offsets.** After the event generator has written `evsOf S h` (`EventGen.genProg`), the
pass `offProg` walks the slots once and writes, at `OB + k`, the number of events of the first
`k + 1` slots, `evCnt (k + 1) = (evsOf S (h.take (k + 1))).length` (`offProg_triple`). The end
offset of batch `b` is the entry at `OB + ((b + 1) m − 1)`.

**Part B — the batch loop.** `stopLoop` runs, batch by batch, the verified union–find event loop
on the events of one batch (`UnionFind.runLoopUF` on the prefix `(evsOf S h).take O_{b+1}`), then
the root-count test `LevelStop.rcProg` on partition `K − 1`, and stops at the first boundary whose
flag is set. `stepB_T`: one batch preserves the invariant `SInv` and advances the counter.
`stopLoop_T`: from the invariant at batch `0`, the loop halts with the slot model's selected batch
`StopMain.bselS` in register `128` and a memory encoding `stOf G K S (h.take ((bselS + 1) m))`
(`EncU`), keeping the parameters, the event list and the offset table. Frames used: the event loop
writes no register `≥ 60` (`runLoopUF_not_writes`) and no memory below `T`
(`above_runLoopUF`); prefix facts `take_evCnt`, `evCnt_mono`.

**Not covered.** (i) The initial invariant `SInv … 0` (registers, `initProgUF`'s empty encoding,
the offset table) is a precondition; the glue `genProg; offProg; initProgUF; setup; stopLoop` is
not composed into one triple. (ii) The list-level identity between the slot model's selected
prefix and the faithful step's `StopExact.selListAll`, and hence (iii) the `Close` statement
against the stop-exact step, are not proved here.
-/

namespace ExactMinCut.Section10.LevelStopLoop

open Finset ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09 ExactMinCut.Model
  ExactMinCut.Model.Programs ExactMinCut.Section09.EventGen

noncomputable section

/-! ### Part A: the offsets pass -/

section Offsets

variable {m : ℕ} [Nonempty (Fin m)] (S : Schedule (Fin m)) (h : List ℕ)

/-- Number of events of the first `j` slots. -/
def evCnt (j : ℕ) : ℕ := (evsOf S (h.take j)).length

/-- Number of initial-tree insertions at slot `k`. -/
def trN (k : ℕ) : ℕ := if k % m = 0 then (S.trees (k / m)).length else 0

lemma cnt_succ {k : ℕ} (hk : k < h.length) :
    evCnt S h (k + 1) = evCnt S h k + (h[k] + trN S k) := by
  unfold evCnt trN
  rw [evsOf_take_succ S h hk, slotEvents_eq, List.length_append, List.length_append,
    List.length_replicate]
  unfold tl
  split_ifs <;> simp; omega

lemma cnt_le {j : ℕ} (hj : j ≤ h.length) : evCnt S h j ≤ (evsOf S h).length :=
  length_evsOf_take_le S h hj

/-- The memory after `j` iterations: entries `OB + i` (`i < j`) hold `evCnt (i + 1)`. -/
def offMem (M : ℕ → ℕ) (OB j : ℕ) : ℕ → ℕ :=
  fun x => if OB ≤ x ∧ x < OB + j then evCnt S h (x - OB + 1) else M x

/-- `h[k]` (`H` in register `31`, `k` in register `132`). -/
def hE : Expr := .load (.bin .add (.reg 31) (.reg 132))
/-- `k / m`. -/
def qE : Expr := .bin .div (.reg 132) (.reg 1)
/-- `[k mod m = 0] · (TO[k/m + 1] − TO[k/m])`. -/
def tE : Expr := .bin .mul (.bin .eq (.bin .mod (.reg 132) (.reg 1)) (.const 0))
  (.bin .sub (.load (.bin .add (.bin .add (.reg 32) qE) (.const 1))) (.load (.bin .add (.reg 32) qE)))

/-- One slot: `c += h[k] + trees(k)`; `OB[k] := c`; `k += 1`. -/
def offBody : Stmt :=
  .seq (.assign 130 (.bin .add (.reg 130) (.bin .add hE tE)))
    (.seq (.store (.bin .add (.reg 133) (.reg 132)) (.reg 130))
      (.assign 132 (.bin .add (.reg 132) (.const 1))))

/-- **The offsets pass.** -/
def offProg : Stmt :=
  .seq (.assign 130 (.const 0))
    (.seq (.assign 132 (.const 0)) (.loop (.bin .lt (.reg 132) (.reg 30)) offBody))

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The loop invariant. -/
def OffInv (st0 : State) (OB j : ℕ) (st : State) : Prop :=
  st.regs 130 = evCnt S h j ∧ st.regs 132 = j ∧
    (∀ r, r ≠ 130 → r ≠ 132 → st.regs r = st0.regs r) ∧ st.mem = offMem S h st0.mem OB j ∧
    st.pos = st0.pos ∧ st.rmem = st0.rmem ∧ st.rregs = st0.rregs

variable {Ev H TO TL OR OB : ℕ}

lemma ev_bin {st : State} {op : BinOp} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (hl : op.eval x y < 2 ^ w) :
    (Expr.bin op a b).eval w st = some (op.eval x y) := by
  simp [Expr.eval, ha, hb, hl]

lemma ev_load {st : State} {a : Expr} {x : ℕ} (ha : a.eval w st = some x) :
    (Expr.load a).eval w st = some (st.mem x) := by
  simp [Expr.eval, ha]

lemma ev_reg {st : State} {r : ℕ} : (Expr.reg r).eval w st = some (st.regs r) := rfl

lemma ev_const {st : State} {k : ℕ} (hk : k < 2 ^ w) : (Expr.const k).eval w st = some k := by
  simp [Expr.eval, hk]

/-- State after the first assignment of the body. -/
def oS1 (st : State) (v : ℕ) : State := { st with regs := Function.update st.regs 130 v }
/-- State after the store. -/
def oS2 (st : State) (x v : ℕ) : State :=
  { st with mem := Function.update st.mem x v, touched := st.touch x }

theorem offBody_T (st0 : State) (hR : GenRegs m Ev h.length H TO TL OR st0.regs)
    (h133 : st0.regs 133 = OB) (hin : GenIn S h Ev H TO TL OR st0.mem) (hEvOB : Ev ≤ OB)
    (hW : OB + h.length + (evsOf S h).length < 2 ^ w) {j : ℕ} (hj : j < h.length) :
    Triple w p ω (OffInv S h st0 OB j) offBody
      (fun o st => o = .normal ∧ OffInv S h st0 OB (j + 1) st) 40 := by
  intro st hI
  obtain ⟨h130, h132, hrest, hmem, hpos, hrm, hrr⟩ := hI
  obtain ⟨h1, h21, h30, h31, h32, h33, h34⟩ := hR
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr inferInstance
  have hw1 : 1 < 2 ^ w := by omega
  have r1 : st.regs 1 = m := by rw [hrest 1 (by omega) (by omega)]; exact h1
  have r31 : st.regs 31 = H := by rw [hrest 31 (by omega) (by omega)]; exact h31
  have r32 : st.regs 32 = TO := by rw [hrest 32 (by omega) (by omega)]; exact h32
  have r133 : st.regs 133 = OB := by rw [hrest 133 (by omega) (by omega)]; exact h133
  have hlow : ∀ x, x < OB → st.mem x = st0.mem x := by
    intro x hx; rw [hmem]; simp only [offMem]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  have hcj := cnt_le S h (le_of_lt hj)
  have hcj1 := cnt_le S h (show j + 1 ≤ h.length by omega)
  have hsucc := cnt_succ S h hj
  have hk0lt : j - j % m < h.length := by have := Nat.mod_le j m; omega
  have hk0mod : (j - j % m) % m = 0 :=
    Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod j m).symm
  have hk0div : (j - j % m) / m = j / m := by
    have h0 := Nat.div_add_mod j m
    have h2 : j - j % m = m * (j / m) := by omega
    rw [h2, Nat.mul_div_cancel_left _ hm]
  have hTO : TO + j / m + 1 < Ev := by
    have := hin.toLay _ hk0lt hk0mod; rwa [hk0div] at this
  have hHj : H + j < Ev := by have := hin.cntLay; omega
  -- the tree count at the base slot of `j`'s batch
  have hbase := hin.trLen _ hk0lt hk0mod
  rw [hk0div] at hbase
  have hsk := cnt_succ S h hk0lt
  have hck := cnt_le S h (show j - j % m + 1 ≤ h.length by omega)
  have htrk : trN S (j - j % m) = (S.trees (j / m)).length := by
    simp only [trN, hk0mod, hk0div, ite_true]
  have hdiffv : st.mem (TO + j / m + 1) - st.mem (TO + j / m) = (S.trees (j / m)).length := by
    rw [hlow _ (by omega), hlow _ (by omega)]; omega
  have hdiffw : (S.trees (j / m)).length < 2 ^ w := by omega
  -- evaluation
  have eh : hE.eval w st = some h[j] := by
    rw [hE, ev_load (ev_bin ev_reg ev_reg (by simp [BinOp.eval, r31, h132]; omega))]
    simp only [BinOp.eval, r31, h132]; rw [hlow _ (by omega)]; exact congrArg some (hin.cnt j hj)
  have eq : qE.eval w st = some (j / m) := by
    rw [qE]; have := ev_bin (w := w) (st := st) (op := .div) (ev_reg (r := 132)) (ev_reg (r := 1))
      (by simp [BinOp.eval, r1, h132]; have := Nat.div_le_self j m; omega)
    simpa [BinOp.eval, r1, h132] using this
  have eA : (Expr.bin .add (.bin .add (.reg 32) qE) (.const 1)).eval w st =
      some (TO + j / m + 1) := by
    have a := ev_bin (w := w) (op := .add) (ev_reg (r := 32) (st := st)) eq
      (by simp [BinOp.eval, r32]; omega)
    have b := ev_bin (w := w) (op := .add) a (ev_const (st := st) (k := 1) hw1)
      (by simp [BinOp.eval, r32]; omega)
    simpa [BinOp.eval, r32] using b
  have eB : (Expr.bin .add (.reg 32) qE).eval w st = some (TO + j / m) := by
    have a := ev_bin (w := w) (op := .add) (ev_reg (r := 32) (st := st)) eq
      (by simp [BinOp.eval, r32]; omega)
    simpa [BinOp.eval, r32] using a
  have eD : (Expr.bin .sub (.load (.bin .add (.bin .add (.reg 32) qE) (.const 1)))
      (.load (.bin .add (.reg 32) qE))).eval w st = some (S.trees (j / m)).length := by
    have := ev_bin (w := w) (op := .sub) (ev_load eA) (ev_load eB)
      (by simp only [BinOp.eval]; rw [hdiffv]; exact hdiffw)
    simpa [BinOp.eval, hdiffv] using this
  have eC : (Expr.bin .eq (.bin .mod (.reg 132) (.reg 1)) (.const 0)).eval w st =
      some (if j % m = 0 then 1 else 0) := by
    have a := ev_bin (w := w) (op := .mod) (ev_reg (r := 132) (st := st)) (ev_reg (r := 1))
      (by simp [BinOp.eval, r1, h132]; have := Nat.mod_le j m; omega)
    have b := ev_bin (w := w) (op := .eq) a (ev_const (st := st) (k := 0) (by omega))
      (by simp only [BinOp.eval, r1, h132]; split_ifs <;> omega)
    simpa [BinOp.eval, r1, h132] using b
  have et : tE.eval w st = some (trN S j) := by
    have := ev_bin (w := w) (op := .mul) eC eD (by
      simp only [BinOp.eval]; split_ifs <;> omega)
    rw [tE]; rw [this]; congr 1
    simp only [BinOp.eval, trN]; split_ifs <;> simp
  have e1 : (Expr.bin .add (.reg 130) (.bin .add hE tE)).eval w st = some (evCnt S h (j + 1)) := by
    have a := ev_bin (w := w) (op := .add) eh et (by simp only [BinOp.eval]; omega)
    have b := ev_bin (w := w) (op := .add) (ev_reg (r := 130) (st := st)) a
      (by simp only [BinOp.eval, h130]; omega)
    rw [b]; congr 1; simp only [BinOp.eval, h130]; omega
  have hOBj : OB + j < 2 ^ w := by omega
  have e2a : (Expr.bin .add (.reg 133) (.reg 132)).eval w (oS1 st (evCnt S h (j + 1))) =
      some (OB + j) := by
    have := ev_bin (w := w) (op := .add) (ev_reg (r := 133) (st := oS1 st (evCnt S h (j + 1))))
      (ev_reg (r := 132)) (by simp [BinOp.eval, oS1, r133, h132]; omega)
    simpa [BinOp.eval, oS1, r133, h132] using this
  have e2b : (Expr.reg 130).eval w (oS1 st (evCnt S h (j + 1))) = some (evCnt S h (j + 1)) := by
    simp [Expr.eval, oS1]
  have e3 : (Expr.bin .add (.reg 132) (.const 1)).eval w
      (oS2 (oS1 st (evCnt S h (j + 1))) (OB + j) (evCnt S h (j + 1))) = some (j + 1) := by
    have := ev_bin (w := w) (op := .add)
      (ev_reg (r := 132) (st := oS2 (oS1 st (evCnt S h (j + 1))) (OB + j) (evCnt S h (j + 1))))
      (ev_const (k := 1) hw1) (by simp [BinOp.eval, oS2, oS1, h132]; omega)
    simpa [BinOp.eval, oS2, oS1, h132] using this
  have t3 := CCLin.T_assign (p := p) (ω := ω) (r := 132) e3
  have t2 := CCLin.T_seq (CCLin.T_store (p := p) (ω := ω) e2a e2b) t3
  have t1 := CCLin.T_seq (CCLin.T_assign (p := p) (ω := ω) (r := 130) e1) t2
  obtain ⟨N, o, st', c, he, ⟨ho, rfl⟩, hc⟩ := t1 st rfl
  refine ⟨N, o, _, c, he, ⟨ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [oS2, oS1]
  · simp
  · intro r h130' h132'
    simp [oS2, oS1, Function.update_of_ne h130', Function.update_of_ne h132', hrest r h130' h132']
  · funext x
    simp only [oS2, oS1, hmem]
    by_cases hx : x = OB + j
    · subst hx; simp [offMem]
    · rw [Function.update_of_ne hx]
      simp only [offMem]
      by_cases h1' : OB ≤ x ∧ x < OB + j
      · simp only [h1', and_self, ite_true, show OB ≤ x ∧ x < OB + (j + 1) from ⟨h1'.1, by omega⟩]
      · simp only [h1', ite_false, show ¬(OB ≤ x ∧ x < OB + (j + 1)) by omega]
  · simp [oS2, oS1, hpos]
  · simp [oS2, oS1, hrm]
  · simp [oS2, oS1, hrr]
  · have : c ≤ _ := hc
    refine le_trans this ?_
    simp [hE, tE, qE, Expr.size]

/-- **The offsets pass is verified.** After `genProg`, from the generator's registers (and
`r133 = OB`), `offProg` writes `evCnt (k + 1)` at `OB + k` for every slot `k < L`, leaves the rest of
memory, the stream position and the real state unchanged, and changes only registers `130, 132`. -/
theorem offProg_triple (st0 : State) (hR : GenRegs m Ev h.length H TO TL OR st0.regs)
    (h133 : st0.regs 133 = OB) (hin : GenIn S h Ev H TO TL OR st0.mem) (hEvOB : Ev ≤ OB)
    (hW : OB + h.length + (evsOf S h).length < 2 ^ w) (hw1 : 1 < 2 ^ w) :
    Triple w p ω (· = st0) offProg
      (fun o st => o = .normal ∧ OffInv S h st0 OB h.length st) (h.length * 44 + 10) := by
  have h30 : st0.regs 30 = h.length := hR.2.2.1
  have a1 : (Expr.const 0).eval w st0 = some 0 := ev_const (by omega)
  set s1 : State := { st0 with regs := Function.update st0.regs 130 0 }
  have a2 : (Expr.const 0).eval w s1 = some 0 := ev_const (by omega)
  set s2 : State := { s1 with regs := Function.update s1.regs 132 0 }
  have hI0 : OffInv S h st0 OB 0 s2 := by
    refine ⟨by simp [s2, s1, evCnt, evsOf], by simp [s2], fun r h1 h2 => by
      simp [s2, s1, Function.update_of_ne h1, Function.update_of_ne h2], ?_, rfl, rfl, rfl⟩
    funext x; simp [s2, s1, offMem]
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := OffInv S h st0 OB)
    (r := 132) (rb := 30) (N := h.length) (body := offBody) (b := 40) hw1
    (fun j st hst => ⟨hst.2.1, by rw [hst.2.2.1 30 (by omega) (by omega)]; exact h30⟩)
    (fun j hj => offBody_T S h st0 hR h133 hin hEvOB hW hj)
  have t3 : Triple w p ω (· = s2) (.loop (.bin .lt (.reg 132) (.reg 30)) offBody)
      (fun o st => o = .normal ∧ OffInv S h st0 OB h.length st) (h.length * 44 + 4) := by
    refine triple_conseq hloop (fun st hst => ?_) (fun _ _ h => h) le_rfl
    subst hst; exact hI0
  have t := CCLin.T_seq (CCLin.T_assign (p := p) (ω := ω) (r := 130) a1)
    (CCLin.T_seq (CCLin.T_assign (p := p) (ω := ω) (r := 132) a2) t3)
  unfold offProg
  exact triple_cost_mono t (by simp [Expr.size]; omega)

end Offsets

/-! ### Part B: prefix facts -/

section Prefix

variable {m : ℕ} [Nonempty (Fin m)] (S : Schedule (Fin m)) (h : List ℕ)

lemma evsOf_prefix {i : ℕ} (k : ℕ) (hk : i + k ≤ h.length) :
    evsOf S (h.take i) <+: evsOf S (h.take (i + k)) := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    have ih' := ih (by omega)
    have hlt : i + k < h.length := by omega
    rw [show i + (k + 1) = i + k + 1 by omega, evsOf_take_succ S h hlt]
    exact ih'.trans (List.prefix_append _ _)

lemma take_evCnt {j : ℕ} (hj : j ≤ h.length) :
    (evsOf S h).take (evCnt S h j) = evsOf S (h.take j) := by
  have hp := evsOf_prefix S h (i := j) (h.length - j) (by omega)
  rw [show j + (h.length - j) = h.length by omega, List.take_of_length_le le_rfl] at hp
  exact (List.prefix_iff_eq_take.mp hp).symm

lemma evCnt_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h.length) : evCnt S h i ≤ evCnt S h j := by
  have hp := evsOf_prefix S h (i := i) (j - i) (by omega)
  rw [show i + (j - i) = j by omega] at hp
  exact hp.length_le

end Prefix

lemma firstB_eq {P : ℕ → Prop} {M b : ℕ} (hb : b ≤ M) (hP : P b) (hlt : ∀ b' < b, ¬ P b') :
    StopMain.firstB P M = b := by
  have hs := StopMain.firstB_spec (P := P) (M := M) ⟨b, hb, hP⟩
  refine le_antisymm (le_of_not_gt fun hgt => hs.2 b hgt hP) (le_of_not_gt fun hlt' => ?_)
  exact hlt _ hlt' hs.1

/-! ### Part B: frames of the union–find event loop -/

section Frames

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma runLoopUF_not_writes (r : ℕ) (hr : 60 ≤ r) : ¬ UnionFind.runLoopUF.Writes r := by
  simp only [Stmt.Writes,
    ExactMinCut.Section08.UnionFind.runLoopUF, ExactMinCut.Section08.UnionFind.runBodyUF,
    ExactMinCut.Section08.UnionFind.treeProgUF, ExactMinCut.Section08.UnionFind.treeLoopUF,
    ExactMinCut.Section08.UnionFind.treeBodyUF, ExactMinCut.Section08.UnionFind.occProgUF,
    ExactMinCut.Section08.UnionFind.occLoopUF, ExactMinCut.Section08.UnionFind.occBodyUF,
    ExactMinCut.Section08.UnionFind.occFinal, ExactMinCut.Section08.UnionFind.findP,
    ExactMinCut.Section08.UnionFind.attach, ExactMinCut.Section08.UnionFind.unionP,
    ExactMinCut.Section08.UnionFind.prep, ExactMinCut.Section08.UnionFind.incr,
    false_or, or_false, or_self]
  intro h
  omega

lemma above_runLoopUF : RunProgram.Above UnionFind.RsU UnionFind.runLoopUF := by
  simp [RunProgram.Above, UnionFind.runLoopUF, UnionFind.runBodyUF, UnionFind.RsU,
    UnionFind.above_occProgUF, UnionFind.above_treeProgUF]

lemma triple_hi {st0 : State} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω (· = st0) s Q B) (hs : ∀ r, 60 ≤ r → ¬ s.Writes r) :
    Triple w p ω (· = st0) s (fun o st => Q o st ∧ ∀ r, 60 ≤ r → st.regs r = st0.regs r) B := by
  rintro st rfl
  obtain ⟨N, o, st', c, he, hQ, hc⟩ := h st rfl
  exact ⟨N, o, st', c, he, ⟨hQ, fun r hr => regs_frame r N s st o st' c he (hs r hr)⟩, hc⟩

end Frames

/-! ### Part B: the batch loop -/

section Loop

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m)) (K P Z A T Ev OB M : ℕ)
  (qc : ℝ) (S : Schedule (Fin m)) (h : List ℕ)

/-- The end offset of batch `b`: `OB[(b + 1) m − 1]`. -/
def oE : Expr := .load (.bin .sub (.bin .add (.reg 133)
  (.bin .mul (.bin .add (.reg 126) (.const 1)) (.reg 1))) (.const 1))

/-- One batch: load its end offset, run its union–find steps, test the bound, stop or advance. -/
def stepB : Stmt :=
  .seq (.assign 20 oE) (.seq UnionFind.runLoopUF (.seq LevelStop.rcProg
    (.cond (.reg 124) (.seq (.assign 128 (.reg 126)) (.assign 126 (.reg 127)))
      (.assign 126 (.bin .add (.reg 126) (.const 1))))))

/-- **The batch loop.** -/
def stopLoop : Stmt := .loop (.bin .lt (.reg 126) (.reg 127)) stepB

/-- The parameters and data that every state of the loop carries. -/
def Com (st : State) : Prop :=
  st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 9 = Z ∧ st.regs 10 = P ∧ st.regs 11 = K ∧
    st.regs 12 = A ∧ st.regs 13 = T ∧ st.regs 21 = Ev ∧ T ≤ st.regs 2 ∧ T ≤ st.regs 3 ∧
    RunProgram.EvIn Ev (evsOf S h) st.mem ∧ st.regs 122 = P + (K - 1) * n ∧ st.regs 123 = n ∧
    st.regs 125 = Nat.ceil qc + 1 ∧ st.regs 127 = M + 1 ∧ st.regs 133 = OB ∧
    ∀ k < h.length, st.mem (OB + k) = evCnt S h (k + 1)

/-- The loop invariant at batch counter `b`: either still running (the state is the run through
the first `b` batches, none of which met the bound) or stopped at the selected batch. -/
def SInv (b : ℕ) (st : State) : Prop :=
  b ≤ M + 1 ∧ st.regs 126 = b ∧ Com (n := n) K P Z A T Ev OB M qc S h st ∧
    ((b ≤ M ∧ st.regs 19 = evCnt S h (b * m) ∧ st.regs 128 = M ∧
        UnionFind.EncU G K P Z A T
          (runEvents G K PState.empty ((evsOf S h).take (evCnt S h (b * m)))) st.mem ∧
        ∀ b' < b, ¬ StopMain.Meet G K qc (stOf G K S (h.take ((b' + 1) * m)))) ∨
      (b = M + 1 ∧ st.regs 128 = StopMain.bselS G K qc S M h ∧
        UnionFind.EncU G K P Z A T
          (stOf G K S (h.take ((StopMain.bselS G K qc S M h + 1) * m))) st.mem))

/-- The layout hypotheses of the loop. -/
def Lay : Prop :=
  UnionFind.RunLayoutU w n m K P Z A T (evsOf S h).length Ev ∧
    Ev + 2 * (evsOf S h).length ≤ OB ∧ OB + h.length ≤ T ∧ (M + 1) * m ≤ h.length ∧
    0 < K ∧ n + 1 < 2 ^ w ∧ M + 2 < 2 ^ w ∧ 2 < 2 ^ w ∧ 0 ≤ qc

/-- Cost of one batch. -/
def stepCost (q : ℕ) : ℕ := q * (UnionFind.evCostU n K + 26) + n * 18 + 70

lemma bselS_eq : StopMain.bselS G K qc S M h =
    StopMain.firstB (fun b => StopMain.Meet G K qc (stOf G K S (h.take ((b + 1) * m)))) M := by
  unfold StopMain.bselS; rw [Fintype.card_fin]

lemma run_take_eq {j : ℕ} (hj : j ≤ h.length) :
    runEvents G K PState.empty ((evsOf S h).take (evCnt S h j)) = stOf G K S (h.take j) := by
  rw [take_evCnt S h hj, stOf_eq_run]

/-- **One batch, verified.** From the running invariant at batch `b ≤ M`, `stepB` halts normally in
the invariant at some later counter. -/
theorem stepB_T (hL : Lay (w := w) (n := n) K P Z A T Ev OB M qc S h) {b : ℕ} (hb : b ≤ M)
    (st : State) (hI : SInv G K P Z A T Ev OB M qc S h b st) :
    Triple w p ω (· = st) stepB
      (fun o st' => o = .normal ∧ ∃ b', b < b' ∧ SInv G K P Z A T Ev OB M qc S h b' st')
      (stepCost (n := n) K (evsOf S h).length) := by
  obtain ⟨hbM1, h126, hC, hbr⟩ := hI
  rcases hbr with ⟨-, h19, h128, hEnc, hnot⟩ | ⟨hbe, -, -⟩
  swap
  · omega
  obtain ⟨c0, c1, c9, c10, c11, c12, c13, c21, c2, c3, cEv, c122, c123, c125, c127, c133, cOB⟩ :=
    hC
  obtain ⟨hRL, hEvOB, hOBT, hMm, hK, hn, hM2, hw2, hqc⟩ := hL
  have hRL' := hRL
  obtain ⟨hLU, h2m, hEvT⟩ := hRL
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLU
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr inferInstance
  have hw1 : 1 < 2 ^ w := by omega
  set q := (evsOf S h).length with hq
  set O0 := evCnt S h (b * m) with hO0
  set O1 := evCnt S h ((b + 1) * m) with hO1
  have hbm : (b + 1) * m ≤ h.length := le_trans (Nat.mul_le_mul_right m (by omega)) hMm
  have hbm1 : 1 ≤ (b + 1) * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hO01 : O0 ≤ O1 := evCnt_mono S h (Nat.mul_le_mul_right m (by omega)) hbm
  have hO1q : O1 ≤ q := cnt_le S h hbm
  have hTw : T < 2 ^ w := by
    have := Nat.zero_le (K * n); omega
  -- step 1: load the batch's end offset
  have e1 : oE.eval w st = some O1 := by
    have a := ev_bin (w := w) (op := .add) (ev_reg (r := 126) (st := st))
      (ev_const (k := 1) hw1) (by simp only [BinOp.eval, h126]; omega)
    have b' := ev_bin (w := w) (op := .mul) a (ev_reg (r := 1))
      (by simp only [BinOp.eval, h126, c1]; omega)
    have c' := ev_bin (w := w) (op := .add) (ev_reg (r := 133) (st := st)) b'
      (by simp only [BinOp.eval, h126, c1, c133]; omega)
    have d := ev_bin (w := w) (op := .sub) c' (ev_const (k := 1) hw1)
      (by simp only [BinOp.eval, h126, c1, c133]; omega)
    have e := ev_load d
    rw [oE, e]
    simp only [BinOp.eval, h126, c1, c133]
    have hidx : OB + (b + 1) * m - 1 = OB + ((b + 1) * m - 1) := by omega
    rw [hidx, cOB _ (by omega), show (b + 1) * m - 1 + 1 = (b + 1) * m by omega]
  let st1 : State := { st with regs := Function.update st.regs 20 O1 }
  have t1 := CCLin.T_assign (p := p) (ω := ω) (r := 20) e1
  -- step 2: the union–find steps of the batch
  set evs' := (evsOf S h).take O1 with hevs'
  have hlen' : evs'.length = O1 := by rw [hevs', List.length_take]; omega
  have hRI : UnionFind.RInvU G K P Z A T Ev PState.empty evs' (O1 - O0) st1 := by
    refine ⟨by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [st1] using c0
    · simpa [st1] using c1
    · simpa [st1] using c9
    · simpa [st1] using c10
    · simpa [st1] using c11
    · simpa [st1] using c12
    · simpa [st1] using c13
    · simp [st1, hlen']
    · simpa [st1] using c21
    · simp only [st1, Function.update_of_ne (show (19 : ℕ) ≠ 20 by omega), h19, hlen']; omega
    · simpa [st1] using c2
    · simpa [st1] using c3
    · intro i hi
      have hiq : i < q := by rw [hlen'] at hi; omega
      have := cEv i hiq
      simpa [st1, hevs', List.getElem_take] using this
    · have : evs'.take (evs'.length - (O1 - O0)) = (evsOf S h).take O0 := by
        rw [hlen', show O1 - (O1 - O0) = O0 by omega, hevs', List.take_take,
          Nat.min_eq_left hO01]
      rw [this]; simpa [st1] using hEnc
  have hRL1 : UnionFind.RunLayoutU w n m K P Z A T evs'.length Ev :=
    ⟨⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩, h2m, by rw [hlen']; omega⟩
  have t2a := UnionFind.runLoopUF_triple (p := p) (ω := ω) (G := G) (K := K) (P := P) (Z := Z)
    (A := A) (T := T) (Ev := Ev) (S := PState.empty) (evs := evs') hw2 hRL1 (O1 - O0)
  have t2b : Triple w p ω (· = st1) UnionFind.runLoopUF
      (fun o st => o = .normal ∧ UnionFind.RInvU G K P Z A T Ev PState.empty evs' 0 st)
      ((O1 - O0) * (UnionFind.evCostU n K + 26) + 4) :=
    triple_conseq t2a (fun s hs => hs ▸ hRI) (fun _ _ h => h) le_rfl
  have t2c := triple_hi t2b runLoopUF_not_writes
  have hRs1 : ∀ r, UnionFind.RsU r → T ≤ st1.regs r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [st1] using c2
    · simpa [st1] using c3
    · simp [st1, c9]; omega
    · simp [st1, c10]; omega
    · simp [st1, c12]; omega
    · simp [st1, c13]
  have t2 := RunProgram.triple_above (Rs := UnionFind.RsU) (L := T) st1 t2c above_runLoopUF hRs1
  -- step 3 and 4: the test and the decision
  let M2 : State → Prop := fun st2 =>
    UnionFind.RInvU G K P Z A T Ev PState.empty evs' 0 st2 ∧
      (∀ r, 60 ≤ r → st2.regs r = st1.regs r) ∧ ∀ x, x < T → st2.mem x = st1.mem x
  have t2' : Triple w p ω (· = st1) UnionFind.runLoopUF (fun o st => o = .normal ∧ M2 st)
      ((O1 - O0) * (UnionFind.evCostU n K + 26) + 4) :=
    triple_conseq t2 (fun _ h => h) (fun o st hh => ⟨hh.1.1.1, hh.1.1.2, hh.1.2, hh.2.2⟩)
      le_rfl
  have hKn : (K - 1) * n + n = K * n := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    simp [Nat.add_mul]
  have hwB : P + (K - 1) * n + n < 2 ^ w := by
    have := Nat.zero_le (K * n); omega
  have t34 : Triple w p ω M2 (.seq LevelStop.rcProg
      (.cond (.reg 124) (.seq (.assign 128 (.reg 126)) (.assign 126 (.reg 127)))
        (.assign 126 (.bin .add (.reg 126) (.const 1)))))
      (fun o st' => o = .normal ∧ ∃ b', b < b' ∧ SInv G K P Z A T Ev OB M qc S h b' st')
      (n * 18 + 38) := by
    intro st2 hM2
    obtain ⟨hRI2, hhi, hmem⟩ := hM2
    obtain ⟨-, ⟨r0, r1, r9, r10, r11, r12, r13, -, r21⟩, r19, r2, r3, -, rEnc⟩ := hRI2
    have hgr : ∀ r, 60 ≤ r → r ≠ 20 → st2.regs r = st.regs r := by
      intro r hr h20
      rw [hhi r hr]; simp [st1, Function.update_of_ne h20]
    have g122 : st2.regs 122 = P + (K - 1) * n := (hgr 122 (by omega) (by omega)).trans c122
    have g123 : st2.regs 123 = n := (hgr 123 (by omega) (by omega)).trans c123
    have g125 : st2.regs 125 = Nat.ceil qc + 1 := (hgr 125 (by omega) (by omega)).trans c125
    have g126 : st2.regs 126 = b := (hgr 126 (by omega) (by omega)).trans h126
    have g127 : st2.regs 127 = M + 1 := (hgr 127 (by omega) (by omega)).trans c127
    have g128 : st2.regs 128 = M := (hgr 128 (by omega) (by omega)).trans h128
    have g133 : st2.regs 133 = OB := (hgr 133 (by omega) (by omega)).trans c133
    have hstB : runEvents G K PState.empty (evs'.take (evs'.length - 0)) =
        stOf G K S (h.take ((b + 1) * m)) := by
      rw [Nat.sub_zero, List.take_of_length_le le_rfl, hevs']
      exact run_take_eq G K S h hbm
    have hEncB : UnionFind.EncU G K P Z A T (stOf G K S (h.take ((b + 1) * m))) st2.mem :=
      hstB ▸ rEnc
    have hEncR : UnionFind.EncU G K P Z A T
        (runEvents G K PState.empty ((evsOf S h).take (evCnt S h ((b + 1) * m)))) st2.mem := by
      rw [run_take_eq G K S h hbm]; exact hEncB
    have hmeet := LevelStop.rcProg_meet G hEncB.2.1 hK hqc
    have hO1' : st2.regs 19 = evCnt S h ((b + 1) * m) := by rw [r19, hlen', Nat.sub_zero]
    -- `Com` for any later state with the same memory and the same untouched registers
    have hCom : ∀ st4 : State, st4.mem = st2.mem →
        (∀ r, r ≠ 120 → r ≠ 121 → r ≠ 124 → r ≠ 126 → r ≠ 128 → st4.regs r = st2.regs r) →
        Com (n := n) K P Z A T Ev OB M qc S h st4 := by
      intro st4 hm4 hr4
      have hlow : ∀ x, x < T → st4.mem x = st.mem x := by
        intro x hx; rw [hm4, hmem x hx]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr4 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r0
      · rw [hr4 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r1
      · rw [hr4 9 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r9
      · rw [hr4 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r10
      · rw [hr4 11 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r11
      · rw [hr4 12 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r12
      · rw [hr4 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r13
      · rw [hr4 21 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r21
      · rw [hr4 2 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r2
      · rw [hr4 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r3
      · intro i hi
        rw [hlow _ (by omega), hlow _ (by omega)]
        exact cEv i hi
      · rw [hr4 122 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g122
      · rw [hr4 123 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g123
      · rw [hr4 125 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g125
      · rw [hr4 127 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g127
      · rw [hr4 133 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g133
      · intro k hk
        rw [hlow _ (by omega)]; exact cOB k hk
    have trc := LevelStop.rcProg_triple (p := p) (ω := ω) st2 hwB hn g122 g123 g125
    set cB := LevelStop.cntL st2.mem (P + (K - 1) * n) n with hcB
    let fv : ℕ := if cB < Nat.ceil qc + 1 then 1 else 0
    let rg : ℕ → ℕ := Function.update (Function.update st2.regs 120 n) 121 cB
    let st3 : State := { st2 with regs := Function.update rg 124 fv }
    have s3r : ∀ r, r ≠ 120 → r ≠ 121 → r ≠ 124 → st3.regs r = st2.regs r := by
      intro r h0 h1 h4
      simp [st3, rg, Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h4]
    by_cases hM : StopMain.Meet G K qc (stOf G K S (h.take ((b + 1) * m)))
    · have hf : cB < Nat.ceil qc + 1 := hmeet.2 hM
      have he : (Expr.reg 124).eval w st3 = some 1 := by simp [Expr.eval, st3, fv, hf]
      have ea : (Expr.reg 126).eval w st3 = some b := by
        simp only [ev_reg]; rw [s3r 126 (by omega) (by omega) (by omega), g126]
      let st4a : State := { st3 with regs := Function.update st3.regs 128 b }
      have eb : (Expr.reg 127).eval w st4a = some (M + 1) := by
        simp only [ev_reg, st4a]
        rw [Function.update_of_ne (by omega), s3r 127 (by omega) (by omega) (by omega), g127]
      let st4 : State := { st4a with regs := Function.update st4a.regs 126 (M + 1) }
      have tc := CCLin.T_condT (p := p) (ω := ω) (s := .seq (.assign 128 (.reg 126))
        (.assign 126 (.reg 127))) (t := .assign 126 (.bin .add (.reg 126) (.const 1))) he
        one_ne_zero (CCLin.T_seq (CCLin.T_assign (r := 128) ea) (CCLin.T_assign (r := 126) eb))
      have tall := CCLin.T_seq trc tc
      obtain ⟨N, o, st', c, hex, ⟨ho, rfl⟩, hc⟩ := tall st2 rfl
      refine ⟨N, o, _, c, hex, ⟨ho, M + 1, by omega, le_rfl, by simp, ?_, Or.inr ⟨rfl, ?_,
        ?_⟩⟩, ?_⟩
      · refine hCom _ (by simp [st3]) (fun r h0 h1 h4 h6 h8 => ?_)
        simp only
        rw [Function.update_of_ne h6, Function.update_of_ne h8, s3r r h0 h1 h4]
      · simp only [Function.update_of_ne (show (128 : ℕ) ≠ 126 by omega),
          Function.update_self]
        rw [bselS_eq]; exact (firstB_eq hb hM hnot).symm
      · rw [bselS_eq, firstB_eq hb hM hnot]
        simpa [st4, st4a, st3] using hEncB
      · simp [Expr.size] at hc ⊢; omega
    · have hf : ¬ cB < Nat.ceil qc + 1 := fun h' => hM (hmeet.1 h')
      have he : (Expr.reg 124).eval w st3 = some 0 := by simp [Expr.eval, st3, fv, hf]
      have ea : (Expr.bin .add (.reg 126) (.const 1)).eval w st3 = some (b + 1) := by
        have := ev_bin (w := w) (op := .add) (ev_reg (r := 126) (st := st3))
          (ev_const (k := 1) hw1) (by
            simp only [BinOp.eval]; rw [s3r 126 (by omega) (by omega) (by omega), g126]; omega)
        rw [this]; simp only [BinOp.eval]; rw [s3r 126 (by omega) (by omega) (by omega), g126]
      let st4 : State := { st3 with regs := Function.update st3.regs 126 (b + 1) }
      have tc := CCLin.T_condF (p := p) (ω := ω) (s := .seq (.assign 128 (.reg 126))
        (.assign 126 (.reg 127))) he (CCLin.T_assign (r := 126) ea)
      have tall := CCLin.T_seq trc tc
      obtain ⟨N, o, st', c, hex, ⟨ho, rfl⟩, hc⟩ := tall st2 rfl
      have hCom4 : Com (n := n) K P Z A T Ev OB M qc S h st4 := by
        refine hCom _ (by simp [st4, st3]) (fun r h0 h1 h4 h6 h8 => ?_)
        simp only [st4]
        rw [Function.update_of_ne h6, s3r r h0 h1 h4]
      have g4_128 : st4.regs 128 = M := by
        simp only [st4]
        rw [Function.update_of_ne (by omega), s3r 128 (by omega) (by omega) (by omega), g128]
      have hm4 : st4.mem = st2.mem := by simp [st4, st3]
      have hcost : c ≤ n * 18 + 38 := by simp [Expr.size] at hc ⊢; omega
      by_cases hbM : b + 1 ≤ M
      · refine ⟨N, o, _, c, hex, ⟨ho, b + 1, by omega, by omega, by simp, hCom4,
          Or.inl ⟨hbM, ?_, g4_128, ?_, ?_⟩⟩, hcost⟩
        · simp only
          rw [Function.update_of_ne (by omega), s3r 19 (by omega) (by omega) (by omega), hO1']
        · rw [hm4]; exact hEncR
        · intro b' hb'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | heq
          · exact hnot b' hlt
          · rw [heq]; exact hM
      · have hbeq : b = M := by omega
        have hnone : ¬ ∃ b', b' ≤ M ∧
            StopMain.Meet G K qc (stOf G K S (h.take ((b' + 1) * m))) := by
          rintro ⟨b', hb', hMb⟩
          rcases Nat.lt_or_eq_of_le hb' with hlt | heq
          · exact hnot b' (by omega) hMb
          · rw [heq, ← hbeq] at hMb; exact hM hMb
        have hsel : StopMain.bselS G K qc S M h = M := by
          rw [bselS_eq]; exact StopMain.firstB_none hnone
        refine ⟨N, o, _, c, hex, ⟨ho, b + 1, by omega, by omega, by simp, hCom4,
          Or.inr ⟨by omega, ?_, ?_⟩⟩, hcost⟩
        · rw [g4_128, hsel]
        · rw [hsel, hm4, ← hbeq]; exact hEncB
  have tall := triple_seq t1 (triple_seq t2' t34)
  refine triple_cost_mono tall ?_
  have hmul : (O1 - O0) * (UnionFind.evCostU n K + 26) ≤ q * (UnionFind.evCostU n K + 26) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [stepCost, oE, Expr.size]
  omega

lemma guard_eval {w : ℕ} {st : State} {b M : ℕ} (hw1 : 1 < 2 ^ w) (h126 : st.regs 126 = b)
    (h127 : st.regs 127 = M + 1) :
    (Expr.bin .lt (.reg 126) (.reg 127)).eval w st = some (if b < M + 1 then 1 else 0) := by
  have hl : (if b < M + 1 then 1 else 0) < 2 ^ w := by split_ifs <;> omega
  have := ev_bin (w := w) (op := .lt) (ev_reg (r := 126) (st := st)) (ev_reg (r := 127))
    (by simpa [BinOp.eval, h126, h127] using hl)
  simpa [BinOp.eval, h126, h127] using this

/-- **The batch loop, verified.** From the running invariant at batch `0`, `stopLoop` halts normally
with the slot model's selected batch `bselS` in register `128` and a memory encoding the state
through that batch, `stOf G K S (h.take ((bselS + 1) m))` — the first batch boundary at which the
last partition meets the component bound (or batch `M` if none does). The parameters, the event
list and the offset table are kept (`Com`). -/
theorem stopLoop_T (hL : Lay (w := w) (n := n) K P Z A T Ev OB M qc S h) :
    Triple w p ω (SInv G K P Z A T Ev OB M qc S h 0) stopLoop
      (fun o st => o = .normal ∧ st.regs 128 = StopMain.bselS G K qc S M h ∧
        UnionFind.EncU G K P Z A T
          (stOf G K S (h.take ((StopMain.bselS G K qc S M h + 1) * m))) st.mem ∧
        Com (n := n) K P Z A T Ev OB M qc S h st)
      ((M + 1) * (stepCost (n := n) K (evsOf S h).length + 4) + 4) := by
  have hw1 : 1 < 2 ^ w := by have := hL.2.2.2.2.2.2.2.1; omega
  have hWhile := MatulaFull.triple_while (w := w) (p := p) (ω := ω)
    (I := fun μ st => ∃ b, μ = M + 1 - b ∧ SInv G K P Z A T Ev OB M qc S h b st)
    (e := .bin .lt (.reg 126) (.reg 127)) (body := stepB)
    (b := stepCost (n := n) K (evsOf S h).length)
    (fun μ st ⟨b, _, hI⟩ => by
      refine ⟨if st.regs 126 < st.regs 127 then 1 else 0, ?_⟩
      have : (if st.regs 126 < st.regs 127 then 1 else 0) < 2 ^ w := by split_ifs <;> omega
      simp [Expr.eval, BinOp.eval, this])
    (fun μ st ⟨b, hμ, hI⟩ ⟨v, hv, hv0⟩ => by
      have h126 := hI.2.1
      have h127 := hI.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hblt : b < M + 1 := by
        rw [guard_eval hw1 h126 h127] at hv
        by_contra hge
        simp [hge] at hv; exact hv0 hv.symm
      refine triple_conseq (stepB_T G K P Z A T Ev OB M qc S h hL (by omega) st hI)
        (fun _ h => h) (fun o st' ⟨ho, b', hbb', hI'⟩ => ⟨ho, M + 1 - b', by omega, b', rfl, hI'⟩)
        le_rfl)
    (M + 1)
  refine triple_conseq hWhile (fun st hst => ⟨0, rfl, hst⟩) (fun o st ⟨ho, μ', ⟨b, _, hI⟩, h0⟩ =>
    ?_) (by simp [Expr.size])
  obtain ⟨hbM, h126, hC, hbr⟩ := hI
  have h127 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb : b = M + 1 := by
    rw [guard_eval hw1 h126 h127] at h0
    by_contra hne
    have hlt : b < M + 1 := by omega
    simp [hlt] at h0
  rcases hbr with ⟨hbM', -⟩ | ⟨-, h128, hEnc⟩
  · omega
  · exact ⟨ho, h128, hEnc, hC⟩

end Loop

end

end ExactMinCut.Section10.LevelStopLoop

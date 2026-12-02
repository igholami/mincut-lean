import Mathlib
import ExactMinCut.Model.Programs.LinPM.IterMath

/-!
# The bookkeeping passes between Borůvka phases, on the machine

Paper reference: §4 (linear-time tree path minima via King's reduction). Two linear passes used
by the iteration `LinPM/IterLoop.lean` after each machine phase (`phaseProg`):

* **Records** (`recLoop`, `recLoop_run`): for every node `c < k` of the current phase, write the
  Borůvka-tree record of node `off + c`: its parent `off + k + label[c]` at word address
  `TP + off + c`, and the weight of the edge it chose, `R (best[c] − 1)`, at real address
  `TW + off + c`. The result is described by `recM` / `recR`. Cost `≤ 44 k + 4`.
* **Copy back** (`cpLoop`, `cpLoop_run`): copy the contracted forest written by the phase
  (`NP + c`, real `NW + c`, `c < k'`) back to the phase's input arrays (`PA + c`, real `c`), so
  that the next phase runs on it. The result is `cpM` / `cpR`. Cost `≤ 26 k' + 4`.

Both passes write only register `26` (`∀ r ≠ 26, regs r` unchanged).
-/

namespace ExactMinCut.Model.Programs.LinPM

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Model.Programs.Boruvka Finset

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem T_rstoreL {st : State} {a : Expr} {e : RExpr} {x : ℕ} {v : ℝ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.rstore a e)
      (fun o st' => o = .normal ∧
        st' = { st with rmem := Function.update st.rmem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_rstore a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

/-! ### The record pass -/

/-- One record: `TP + off + j ↦ off + k + label[j]`, real `TW + off + j ↦ R (best[j] − 1)`. -/
def recBody : Stmt :=
  .seq (.store (.bin .add (.bin .add (.reg 41) (.reg 40)) (.reg 26))
      (.bin .add (.bin .add (.reg 40) (.reg 20)) (.load (.bin .add (.reg 31) (.reg 26)))))
    (.seq (.rstore (.bin .add (.bin .add (.reg 42) (.reg 40)) (.reg 26))
        (RExpr.load (.bin .sub (.load (.bin .add (.reg 23) (.reg 26))) (.const 1))))
      incJ)

/-- The record pass. -/
def recLoop : Stmt := .loop (.bin .lt (.reg 26) (.reg 20)) recBody

/-- Word memory after `j` records. -/
def recM (TP off k LB j : ℕ) (M0 : ℕ → ℕ) (a : ℕ) : ℕ :=
  if TP + off ≤ a ∧ a < TP + off + j then off + k + M0 (LB + (a - (TP + off))) else M0 a

/-- Real memory after `j` records. -/
def recR (TW off BB j : ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (a : ℕ) : ℝ :=
  if TW + off ≤ a ∧ a < TW + off + j then R0 (M0 (BB + (a - (TW + off))) - 1) else R0 a

/-- The side conditions of the record pass. -/
structure RecH (w k off TP TW LB BB : ℕ) (M0 : ℕ → ℕ) : Prop where
  hw : 1 < 2 ^ w
  hLB : LB + k ≤ TP + off
  hBB : BB + k ≤ TP + off
  hTP : TP + off + k < 2 ^ w
  hTW : TW + off + k < 2 ^ w
  hval : ∀ c < k, off + k + M0 (LB + c) < 2 ^ w
  hbest : ∀ c < k, M0 (BB + c) ≤ k
  hread : ∀ c < k, M0 (BB + c) - 1 < TW + off

/-- The registers of the record pass. -/
def RecG (k off TP TW LB BB : ℕ) (G : ℕ → ℕ) : Prop :=
  G 20 = k ∧ G 23 = BB ∧ G 31 = LB ∧ G 40 = off ∧ G 41 = TP ∧ G 42 = TW

/-- The record pass invariant. -/
def JR (k off TP TW LB BB : ℕ) (G : ℕ → ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (j : ℕ) (st : State) :
    Prop :=
  st.regs 26 = j ∧ j ≤ k ∧ (∀ r, r ≠ 26 → st.regs r = G r) ∧ st.mem = recM TP off k LB j M0 ∧
    st.rmem = recR TW off BB j M0 R0

theorem recB_T {k off TP TW LB BB : ℕ} {G : ℕ → ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ}
    (hH : RecH w k off TP TW LB BB M0) (hG : RecG k off TP TW LB BB G) (j : ℕ) (hj : j < k) :
    Triple w p ω (JR k off TP TW LB BB G M0 R0 j) recBody
      (fun o st => o = .normal ∧ JR k off TP TW LB BB G M0 R0 (j + 1) st) 40 := by
  refine lift fun st hst => ?_
  obtain ⟨h26, -, hr, hm, hrm⟩ := hst
  obtain ⟨g20, g23, g31, g40, g41, g42⟩ := hG
  have r20 : st.regs 20 = k := by rw [hr 20 (by omega), g20]
  have r23 : st.regs 23 = BB := by rw [hr 23 (by omega), g23]
  have r31 : st.regs 31 = LB := by rw [hr 31 (by omega), g31]
  have r40 : st.regs 40 = off := by rw [hr 40 (by omega), g40]
  have r41 : st.regs 41 = TP := by rw [hr 41 (by omega), g41]
  have r42 : st.regs 42 = TW := by rw [hr 42 (by omega), g42]
  have W1 := hH.hTP; have W2 := hH.hTW; have W3 := hH.hval j hj; have W4 := hH.hbest j hj
  have W5 := hH.hread j hj; have W6 := hH.hLB; have W7 := hH.hBB; have hw := hH.hw
  have mLB : st.mem (LB + j) = M0 (LB + j) := by
    rw [hm]; unfold recM; rw [ite_eq_right (by omega)]
  have mBB : (Function.update st.mem (TP + off + j) (off + k + M0 (LB + j))) (BB + j) =
      M0 (BB + j) := by
    rw [Function.update_of_ne (by omega), hm]; unfold recM; rw [ite_eq_right (by omega)]
  have rx : st.rmem (M0 (BB + j) - 1) = R0 (M0 (BB + j) - 1) := by
    rw [hrm]; unfold recR; rw [ite_eq_right (by omega)]
  have b1 : TP + off < 2 ^ w := by omega
  have b2 : TP + off + j < 2 ^ w := by omega
  have b3 : off + k < 2 ^ w := by omega
  have b4 : LB + j < 2 ^ w := by omega
  have b5 : TW + off < 2 ^ w := by omega
  have b6 : TW + off + j < 2 ^ w := by omega
  have b7 : BB + j < 2 ^ w := by omega
  have b8 : M0 (BB + j) - 1 < 2 ^ w := by omega
  have b9 : j + 1 < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := TP + off + j)
    (v := off + k + M0 (LB + j)) ?_ ?_)
    (CCLin.T_seq (T_rstoreL (x := TW + off + j) (v := R0 (M0 (BB + j) - 1)) ?_ ?_)
      (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_))) ?_
  · simp [Expr.eval, BinOp.eval, r41, r40, h26, b1, b2]
  · simp [Expr.eval, BinOp.eval, r40, r20, r31, h26, mLB, b3, b4, W3]
  · simp [Expr.eval, BinOp.eval, r42, r40, h26, b5, b6]
  · simp [RExpr.eval, Expr.eval, BinOp.eval, r23, h26, b7, mBB, hw, b8, rx]
  · simp [Expr.eval, BinOp.eval, h26, b9, hw]
  · refine ⟨rfl, by simp, by omega, fun r hr' => ?_, ?_, ?_⟩
    · simp only []; rw [Function.update_of_ne hr']; exact hr r hr'
    · simp only []
      funext a
      rw [hm]
      unfold recM
      by_cases ha : a = TP + off + j
      · subst ha; simp only [Function.update_self]
        rw [ite_eq_left (by omega), show TP + off + j - (TP + off) = j by omega]
      · rw [Function.update_of_ne ha]
        by_cases hin : TP + off ≤ a ∧ a < TP + off + j
        · rw [ite_eq_left hin, ite_eq_left (by omega)]
        · rw [ite_eq_right hin, ite_eq_right (by omega)]
    · simp only []
      funext a
      rw [hrm]
      unfold recR
      by_cases ha : a = TW + off + j
      · subst ha; simp only [Function.update_self]
        rw [ite_eq_left (by omega), show TW + off + j - (TW + off) = j by omega]
      · rw [Function.update_of_ne ha]
        by_cases hin : TW + off ≤ a ∧ a < TW + off + j
        · rw [ite_eq_left hin, ite_eq_left (by omega)]
        · rw [ite_eq_right hin, ite_eq_right (by omega)]
  · simp [Expr.size, RExpr.size]

/-- **The record pass.** -/
theorem recLoop_run {k off TP TW LB BB : ℕ} {G : ℕ → ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ}
    (hH : RecH w k off TP TW LB BB M0) (hG : RecG k off TP TW LB BB G) :
    Triple w p ω (fun st => st.regs 26 = 0 ∧ (∀ r, r ≠ 26 → st.regs r = G r) ∧ st.mem = M0 ∧
        st.rmem = R0) recLoop
      (fun o st => o = .normal ∧ (∀ r, r ≠ 26 → st.regs r = G r) ∧
        st.mem = recM TP off k LB k M0 ∧ st.rmem = recR TW off BB k M0 R0) (k * 44 + 4) := by
  have t := for_triple (w := w) (p := p) (ω := ω) (J := JR k off TP TW LB BB G M0 R0)
    (r := 26) (rb := 20) (N := k) (body := recBody) (b := 40) hH.hw
    (fun j st hx => ⟨hx.1, by rw [hx.2.2.1 20 (by omega), hG.1]⟩) (fun j hj => recB_T hH hG j hj)
  refine triple_conseq t (fun st ⟨h26, hr, hm, hrm⟩ => ⟨h26, Nat.zero_le _, hr, ?_, ?_⟩)
    (fun o st ⟨ho, _, _, hr, hm, hrm⟩ => ⟨ho, hr, hm, hrm⟩) (by omega)
  · rw [hm]; funext a; unfold recM; rw [ite_eq_right (by omega)]
  · rw [hrm]; funext a; unfold recR; rw [ite_eq_right (by omega)]

/-! ### The copy-back pass -/

/-- One copy: `PA + j ↦ mem[NP + j]`, real `j ↦ rmem[NW + j]`. -/
def cpBody : Stmt :=
  .seq (.store (.bin .add (.reg 30) (.reg 26)) (.load (.bin .add (.reg 32) (.reg 26))))
    (.seq (.rstore (.reg 26) (RExpr.load (.bin .add (.reg 33) (.reg 26)))) incJ)

/-- The copy-back pass (`k'` in register `34`). -/
def cpLoop : Stmt := .loop (.bin .lt (.reg 26) (.reg 34)) cpBody

/-- Word memory after `j` copies. -/
def cpM (PA NP j : ℕ) (M0 : ℕ → ℕ) (a : ℕ) : ℕ :=
  if PA ≤ a ∧ a < PA + j then M0 (NP + (a - PA)) else M0 a

/-- Real memory after `j` copies. -/
def cpR (NW j : ℕ) (R0 : ℕ → ℝ) (a : ℕ) : ℝ := if a < j then R0 (NW + a) else R0 a

/-- The side conditions of the copy pass. -/
structure CpH (w k PA NP NW : ℕ) : Prop where
  hw : 1 < 2 ^ w
  hPA : PA + k ≤ NP
  hNP : NP + k < 2 ^ w
  hNW0 : k ≤ NW
  hNW : NW + k < 2 ^ w

/-- The registers of the copy pass. -/
def CpG (k PA NP NW : ℕ) (G : ℕ → ℕ) : Prop := G 30 = PA ∧ G 32 = NP ∧ G 33 = NW ∧ G 34 = k

/-- The copy pass invariant. -/
def JC (k PA NP NW : ℕ) (G : ℕ → ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (j : ℕ) (st : State) : Prop :=
  st.regs 26 = j ∧ j ≤ k ∧ (∀ r, r ≠ 26 → st.regs r = G r) ∧ st.mem = cpM PA NP j M0 ∧
    st.rmem = cpR NW j R0

theorem cpB_T {k PA NP NW : ℕ} {G : ℕ → ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ}
    (hH : CpH w k PA NP NW) (hG : CpG k PA NP NW G) (j : ℕ) (hj : j < k) :
    Triple w p ω (JC k PA NP NW G M0 R0 j) cpBody
      (fun o st => o = .normal ∧ JC k PA NP NW G M0 R0 (j + 1) st) 22 := by
  refine lift fun st hst => ?_
  obtain ⟨h26, -, hr, hm, hrm⟩ := hst
  obtain ⟨g30, g32, g33, g34⟩ := hG
  have r30 : st.regs 30 = PA := by rw [hr 30 (by omega), g30]
  have r32 : st.regs 32 = NP := by rw [hr 32 (by omega), g32]
  have r33 : st.regs 33 = NW := by rw [hr 33 (by omega), g33]
  have W1 := hH.hPA; have W2 := hH.hNP; have W3 := hH.hNW0; have W4 := hH.hNW; have hw := hH.hw
  have mNP : st.mem (NP + j) = M0 (NP + j) := by
    rw [hm]; unfold cpM; rw [ite_eq_right (by omega)]
  have rNW : st.rmem (NW + j) = R0 (NW + j) := by
    rw [hrm]; unfold cpR; rw [ite_eq_right (by omega)]
  have b1 : PA + j < 2 ^ w := by omega
  have b2 : NP + j < 2 ^ w := by omega
  have b3 : NW + j < 2 ^ w := by omega
  have b4 : j + 1 < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := PA + j) (v := M0 (NP + j)) ?_ ?_)
    (CCLin.T_seq (T_rstoreL (x := j) (v := R0 (NW + j)) ?_ ?_)
      (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_))) ?_
  · simp [Expr.eval, BinOp.eval, r30, h26, b1]
  · simp [Expr.eval, BinOp.eval, r32, h26, mNP, b2]
  · simp [Expr.eval, h26]
  · simp [RExpr.eval, Expr.eval, BinOp.eval, r33, h26, b3, rNW]
  · simp [Expr.eval, BinOp.eval, h26, b4, hw]
  · refine ⟨rfl, by simp, by omega, fun r hr' => ?_, ?_, ?_⟩
    · simp only []; rw [Function.update_of_ne hr']; exact hr r hr'
    · simp only []
      funext a
      rw [hm]
      unfold cpM
      by_cases ha : a = PA + j
      · subst ha; simp only [Function.update_self]
        rw [ite_eq_left (by omega), show PA + j - PA = j by omega]
      · rw [Function.update_of_ne ha]
        by_cases hin : PA ≤ a ∧ a < PA + j
        · rw [ite_eq_left hin, ite_eq_left (by omega)]
        · rw [ite_eq_right hin, ite_eq_right (by omega)]
    · simp only []
      funext a
      rw [hrm]
      unfold cpR
      by_cases ha : a = j
      · subst ha; simp only [Function.update_self]
        rw [ite_eq_left (by omega)]
      · rw [Function.update_of_ne ha]
        by_cases hin : a < j
        · rw [ite_eq_left hin, ite_eq_left (by omega)]
        · rw [ite_eq_right hin, ite_eq_right (by omega)]
  · simp [Expr.size, RExpr.size]

/-- **The copy-back pass.** -/
theorem cpLoop_run {k PA NP NW : ℕ} {G : ℕ → ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ}
    (hH : CpH w k PA NP NW) (hG : CpG k PA NP NW G) :
    Triple w p ω (fun st => st.regs 26 = 0 ∧ (∀ r, r ≠ 26 → st.regs r = G r) ∧ st.mem = M0 ∧
        st.rmem = R0) cpLoop
      (fun o st => o = .normal ∧ (∀ r, r ≠ 26 → st.regs r = G r) ∧
        st.mem = cpM PA NP k M0 ∧ st.rmem = cpR NW k R0) (k * 26 + 4) := by
  have t := for_triple (w := w) (p := p) (ω := ω) (J := JC k PA NP NW G M0 R0)
    (r := 26) (rb := 34) (N := k) (body := cpBody) (b := 22) hH.hw
    (fun j st hx => ⟨hx.1, by rw [hx.2.2.1 34 (by omega), hG.2.2.2]⟩)
    (fun j hj => cpB_T hH hG j hj)
  refine triple_conseq t (fun st ⟨h26, hr, hm, hrm⟩ => ⟨h26, Nat.zero_le _, hr, ?_, ?_⟩)
    (fun o st ⟨ho, _, _, hr, hm, hrm⟩ => ⟨ho, hr, hm, hrm⟩) (by omega)
  · rw [hm]; funext a; unfold cpM; rw [ite_eq_right (by omega)]
  · rw [hrm]; funext a; unfold cpR; rw [ite_eq_right (by omega)]

end

end ExactMinCut.Model.Programs.LinPM

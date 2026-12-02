import Mathlib
import ExactMinCut.Section10.LevelStopLoop
import ExactMinCut.Section10.LevelStopE
import ExactMinCut.Section10.LevelForest

/-!
# The stopping level in the explicit edge order

`LevelStopLoop` verifies the batch-wise stopping loop for the standard event list `evsOf S h`,
whose slot-edge order is choice-defined. Here the loop is re-verified for an **arbitrary** event list
`evs` with an arbitrary monotone offset table `cnt` (`stepBG_T`, `stopLoopG_T`); the stopping batch is
the first batch boundary whose state `runEvents … (evs.take (cnt ((b+1) m)))` meets the bound
(`bselG`). The offsets pass is re-verified for the identity-order list `evsOfE e S h` written by the
generator with a computable table (`offProgE_triple`), and the two are instantiated:

* `take_cntE`: the offset prefixes of `evsOfE e S h` are `evsOfE e S (h.take j)`;
* `bselG_evsOfE`: the loop's stopping batch on the `e`-order list is `bselE`, which equals
  `StopMain.bselS` of the relabelled graph and schedule (`LevelStopE.bselE_eq`);
* `stopLoopE_T`: the loop on the `e`-order list halts with that batch in register `128` and a
  memory encoding `relabelSt σ` of the standard state of the relabelled data at that batch;
* `recordE_selF`: the recording pass on the selected `e`-order prefix flags exactly the
  `σ`-image of the standard `selF` of the relabelled data at its stopping batch
  (`LevelForest.recAll_triple` + `LevelStopE.selFE_at_bsel`).
-/

namespace ExactMinCut.Section10.LevelStopE2

open Finset ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09 ExactMinCut.Model
  ExactMinCut.Model.Programs ExactMinCut.Section09.EventGen ExactMinCut.Section09.CompSched
open ExactMinCut.Section10.LevelStopLoop (ev_bin ev_load ev_reg ev_const triple_hi
  runLoopUF_not_writes above_runLoopUF oE guard_eval oS1 oS2)

noncomputable section

/-! ### The batch loop for an arbitrary event list -/

section Generic

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m)) (K P Z A T Ev OB M : ℕ)
  (qc : ℝ) (evs : List (Event (Fin m))) (cnt : ℕ → ℕ) (L : ℕ)

/-- The state at the end of batch `b`. -/
def stG (b : ℕ) : PState (Fin m) := runEvents G K PState.empty (evs.take (cnt ((b + 1) * m)))

/-- The first batch `≤ M` whose end state meets the bound (`M` if none). -/
def bselG : ℕ := StopMain.firstB (fun b => StopMain.Meet G K qc (stG G K evs cnt b)) M

/-- The parameters and data every loop state carries. -/
def ComG (st : State) : Prop :=
  st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 9 = Z ∧ st.regs 10 = P ∧ st.regs 11 = K ∧
    st.regs 12 = A ∧ st.regs 13 = T ∧ st.regs 21 = Ev ∧ T ≤ st.regs 2 ∧ T ≤ st.regs 3 ∧
    RunProgram.EvIn Ev evs st.mem ∧ st.regs 122 = P + (K - 1) * n ∧ st.regs 123 = n ∧
    st.regs 125 = Nat.ceil qc + 1 ∧ st.regs 127 = M + 1 ∧ st.regs 133 = OB ∧
    ∀ k < L, st.mem (OB + k) = cnt (k + 1)

/-- The loop invariant at batch counter `b`. -/
def SInvG (b : ℕ) (st : State) : Prop :=
  b ≤ M + 1 ∧ st.regs 126 = b ∧ ComG (n := n) K P Z A T Ev OB M qc evs cnt L st ∧
    ((b ≤ M ∧ st.regs 19 = cnt (b * m) ∧ st.regs 128 = M ∧
        UnionFind.EncU G K P Z A T
          (runEvents G K PState.empty (evs.take (cnt (b * m)))) st.mem ∧
        ∀ b' < b, ¬ StopMain.Meet G K qc (stG G K evs cnt b')) ∨
      (b = M + 1 ∧ st.regs 128 = bselG G K M qc evs cnt ∧
        UnionFind.EncU G K P Z A T (stG G K evs cnt (bselG G K M qc evs cnt)) st.mem))

/-- The layout hypotheses, with a monotone offset table bounded by the list length. -/
def LayG : Prop :=
  UnionFind.RunLayoutU w n m K P Z A T evs.length Ev ∧
    Ev + 2 * evs.length ≤ OB ∧ OB + L ≤ T ∧ (M + 1) * m ≤ L ∧
    0 < K ∧ n + 1 < 2 ^ w ∧ M + 2 < 2 ^ w ∧ 2 < 2 ^ w ∧ 0 ≤ qc ∧
    (∀ i j, i ≤ j → j ≤ L → cnt i ≤ cnt j) ∧ (∀ j, j ≤ L → cnt j ≤ evs.length)

theorem stepBG_T (hL : LayG (w := w) (n := n) K P Z A T Ev OB M qc evs cnt L) {b : ℕ} (hb : b ≤ M)
    (st : State) (hI : SInvG G K P Z A T Ev OB M qc evs cnt L b st) :
    Triple w p ω (· = st) LevelStopLoop.stepB
      (fun o st' => o = .normal ∧ ∃ b', b < b' ∧ SInvG G K P Z A T Ev OB M qc evs cnt L b' st')
      (LevelStopLoop.stepCost (n := n) K evs.length) := by
  obtain ⟨hbM1, h126, hC, hbr⟩ := hI
  rcases hbr with ⟨-, h19, h128, hEnc, hnot⟩ | ⟨hbe, -, -⟩
  swap
  · omega
  obtain ⟨c0, c1, c9, c10, c11, c12, c13, c21, c2, c3, cEv, c122, c123, c125, c127, c133, cOB⟩ :=
    hC
  obtain ⟨hRL, hEvOB, hOBT, hMm, hK, hn, hM2, hw2, hqc, hmono, hcle⟩ := hL
  have hRL' := hRL
  obtain ⟨hLU, h2m, hEvT⟩ := hRL
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLU
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr inferInstance
  have hw1 : 1 < 2 ^ w := by omega
  set q := evs.length with hq
  set O0 := cnt (b * m) with hO0
  set O1 := cnt ((b + 1) * m) with hO1
  have hbm : (b + 1) * m ≤ L := le_trans (Nat.mul_le_mul_right m (by omega)) hMm
  have hbm1 : 1 ≤ (b + 1) * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hO01 : O0 ≤ O1 := hmono _ _ (Nat.mul_le_mul_right m (by omega)) hbm
  have hO1q : O1 ≤ q := hcle _ hbm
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
  set evs' := evs.take O1 with hevs'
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
    · have : evs'.take (evs'.length - (O1 - O0)) = evs.take O0 := by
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
      (fun o st' => o = .normal ∧ ∃ b', b < b' ∧ SInvG G K P Z A T Ev OB M qc evs cnt L b' st')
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
        stG G K evs cnt b := by
      rw [Nat.sub_zero, List.take_of_length_le le_rfl, hevs']; rfl
    have hEncB : UnionFind.EncU G K P Z A T (stG G K evs cnt b) st2.mem :=
      hstB ▸ rEnc
    have hEncR : UnionFind.EncU G K P Z A T
        (runEvents G K PState.empty (evs.take (cnt ((b + 1) * m)))) st2.mem := hEncB
    have hmeet := LevelStop.rcProg_meet G hEncB.2.1 hK hqc
    have hO1' : st2.regs 19 = cnt ((b + 1) * m) := by rw [r19, hlen', Nat.sub_zero]
    -- `Com` for any later state with the same memory and the same untouched registers
    have hCom : ∀ st4 : State, st4.mem = st2.mem →
        (∀ r, r ≠ 120 → r ≠ 121 → r ≠ 124 → r ≠ 126 → r ≠ 128 → st4.regs r = st2.regs r) →
        ComG (n := n) K P Z A T Ev OB M qc evs cnt L st4 := by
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
    by_cases hM : StopMain.Meet G K qc (stG G K evs cnt b)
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
        unfold bselG; exact (LevelStopLoop.firstB_eq hb hM hnot).symm
      · rw [show bselG G K M qc evs cnt = b from LevelStopLoop.firstB_eq hb hM hnot]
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
      have hCom4 : ComG (n := n) K P Z A T Ev OB M qc evs cnt L st4 := by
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
            StopMain.Meet G K qc (stG G K evs cnt b') := by
          rintro ⟨b', hb', hMb⟩
          rcases Nat.lt_or_eq_of_le hb' with hlt | heq
          · exact hnot b' (by omega) hMb
          · rw [heq, ← hbeq] at hMb; exact hM hMb
        have hsel : bselG G K M qc evs cnt = M := StopMain.firstB_none hnone
        refine ⟨N, o, _, c, hex, ⟨ho, b + 1, by omega, by omega, by simp, hCom4,
          Or.inr ⟨by omega, ?_, ?_⟩⟩, hcost⟩
        · rw [g4_128, hsel]
        · rw [hsel, hm4, ← hbeq]; exact hEncB
  have tall := triple_seq t1 (triple_seq t2' t34)
  refine triple_cost_mono tall ?_
  have hmul : (O1 - O0) * (UnionFind.evCostU n K + 26) ≤ q * (UnionFind.evCostU n K + 26) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [LevelStopLoop.stepCost, LevelStopLoop.oE, Expr.size]
  omega


/-- **The batch loop for an arbitrary event list.** -/
theorem stopLoopG_T (hL : LayG (w := w) (n := n) K P Z A T Ev OB M qc evs cnt L) :
    Triple w p ω (SInvG G K P Z A T Ev OB M qc evs cnt L 0) LevelStopLoop.stopLoop
      (fun o st => o = .normal ∧ st.regs 128 = bselG G K M qc evs cnt ∧
        UnionFind.EncU G K P Z A T (stG G K evs cnt (bselG G K M qc evs cnt)) st.mem ∧
        ComG (n := n) K P Z A T Ev OB M qc evs cnt L st)
      ((M + 1) * (LevelStopLoop.stepCost (n := n) K evs.length + 4) + 4) := by
  have hw1 : 1 < 2 ^ w := by have := hL.2.2.2.2.2.2.2.1; omega
  have hWhile := MatulaFull.triple_while (w := w) (p := p) (ω := ω)
    (I := fun μ st => ∃ b, μ = M + 1 - b ∧ SInvG G K P Z A T Ev OB M qc evs cnt L b st)
    (e := .bin .lt (.reg 126) (.reg 127)) (body := LevelStopLoop.stepB)
    (b := LevelStopLoop.stepCost (n := n) K evs.length)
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
      refine triple_conseq (stepBG_T G K P Z A T Ev OB M qc evs cnt L hL (by omega) st hI)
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

end Generic

/-! ### The offsets pass for the explicit-order list -/

section OffsetsE

variable {m : ℕ} [Nonempty (Fin m)] (e : Fin m ≃ Fin (Fintype.card (Fin m))) (S : Schedule (Fin m))
  (h : List ℕ)

/-- Number of events of the first `j` slots. -/
def evCntE (j : ℕ) : ℕ := (evsOfE e S (h.take j)).length

lemma cntE_succ {k : ℕ} (hk : k < h.length) :
    evCntE e S h (k + 1) = evCntE e S h k + (h[k] + LevelStopLoop.trN S k) := by
  unfold evCntE LevelStopLoop.trN
  rw [LevelStopE.evsOfE_take_succ e S h hk, LevelStopE.slotEventsE_eq, List.length_append, List.length_append,
    List.length_replicate]
  unfold tl
  split_ifs <;> simp; omega

lemma cntE_le {j : ℕ} (hj : j ≤ h.length) : evCntE e S h j ≤ (evsOfE e S h).length :=
  LevelStopE.length_evsOfE_take_le e S h hj

/-- The memory after `j` iterations: entries `OB + i` (`i < j`) hold `evCnt (i + 1)`. -/
def offMemE (M : ℕ → ℕ) (OB j : ℕ) : ℕ → ℕ :=
  fun x => if OB ≤ x ∧ x < OB + j then evCntE e S h (x - OB + 1) else M x

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The loop invariant. -/
def OffInvE (st0 : State) (OB j : ℕ) (st : State) : Prop :=
  st.regs 130 = evCntE e S h j ∧ st.regs 132 = j ∧
    (∀ r, r ≠ 130 → r ≠ 132 → st.regs r = st0.regs r) ∧ st.mem = offMemE e S h st0.mem OB j ∧
    st.pos = st0.pos ∧ st.rmem = st0.rmem ∧ st.rregs = st0.rregs

variable {Ev H TO TL OR OB : ℕ}

theorem offBodyE_T (st0 : State) (hR : GenRegs m Ev h.length H TO TL OR st0.regs)
    (h133 : st0.regs 133 = OB) (hin : LevelStopE.GenInE e S h Ev H TO TL OR st0.mem) (hEvOB : Ev ≤ OB)
    (hW : OB + h.length + (evsOfE e S h).length < 2 ^ w) {j : ℕ} (hj : j < h.length) :
    Triple w p ω (OffInvE e S h st0 OB j) LevelStopLoop.offBody
      (fun o st => o = .normal ∧ OffInvE e S h st0 OB (j + 1) st) 40 := by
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
    intro x hx; rw [hmem]; simp only [offMemE]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  have hcj := cntE_le e S h (le_of_lt hj)
  have hcj1 := cntE_le e S h (show j + 1 ≤ h.length by omega)
  have hsucc := cntE_succ e S h hj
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
  have hsk := cntE_succ e S h hk0lt
  have hck := cntE_le e S h (show j - j % m + 1 ≤ h.length by omega)
  have htrk : LevelStopLoop.trN S (j - j % m) = (S.trees (j / m)).length := by
    simp only [LevelStopLoop.trN, hk0mod, hk0div, ite_true]
  have hdiffv : st.mem (TO + j / m + 1) - st.mem (TO + j / m) = (S.trees (j / m)).length := by
    rw [hlow _ (by omega), hlow _ (by omega)]; omega
  have hdiffw : (S.trees (j / m)).length < 2 ^ w := by omega
  -- evaluation
  have eh : LevelStopLoop.hE.eval w st = some h[j] := by
    rw [LevelStopLoop.hE, ev_load (ev_bin ev_reg ev_reg (by simp [BinOp.eval, r31, h132]; omega))]
    simp only [BinOp.eval, r31, h132]; rw [hlow _ (by omega)]; exact congrArg some (hin.cnt j hj)
  have eq : LevelStopLoop.qE.eval w st = some (j / m) := by
    rw [LevelStopLoop.qE]; have := ev_bin (w := w) (st := st) (op := .div) (ev_reg (r := 132)) (ev_reg (r := 1))
      (by simp [BinOp.eval, r1, h132]; have := Nat.div_le_self j m; omega)
    simpa [BinOp.eval, r1, h132] using this
  have eA : (Expr.bin .add (.bin .add (.reg 32) LevelStopLoop.qE) (.const 1)).eval w st =
      some (TO + j / m + 1) := by
    have a := ev_bin (w := w) (op := .add) (ev_reg (r := 32) (st := st)) eq
      (by simp [BinOp.eval, r32]; omega)
    have b := ev_bin (w := w) (op := .add) a (ev_const (st := st) (k := 1) hw1)
      (by simp [BinOp.eval, r32]; omega)
    simpa [BinOp.eval, r32] using b
  have eB : (Expr.bin .add (.reg 32) LevelStopLoop.qE).eval w st = some (TO + j / m) := by
    have a := ev_bin (w := w) (op := .add) (ev_reg (r := 32) (st := st)) eq
      (by simp [BinOp.eval, r32]; omega)
    simpa [BinOp.eval, r32] using a
  have eD : (Expr.bin .sub (.load (.bin .add (.bin .add (.reg 32) LevelStopLoop.qE) (.const 1)))
      (.load (.bin .add (.reg 32) LevelStopLoop.qE))).eval w st = some (S.trees (j / m)).length := by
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
  have et : LevelStopLoop.tE.eval w st = some (LevelStopLoop.trN S j) := by
    have := ev_bin (w := w) (op := .mul) eC eD (by
      simp only [BinOp.eval]; split_ifs <;> omega)
    rw [LevelStopLoop.tE]; rw [this]; congr 1
    simp only [BinOp.eval, LevelStopLoop.trN]; split_ifs <;> simp
  have e1 : (Expr.bin .add (.reg 130) (.bin .add LevelStopLoop.hE LevelStopLoop.tE)).eval w st = some (evCntE e S h (j + 1)) := by
    have a := ev_bin (w := w) (op := .add) eh et (by simp only [BinOp.eval]; omega)
    have b := ev_bin (w := w) (op := .add) (ev_reg (r := 130) (st := st)) a
      (by simp only [BinOp.eval, h130]; omega)
    rw [b]; congr 1; simp only [BinOp.eval, h130]; omega
  have hOBj : OB + j < 2 ^ w := by omega
  have e2a : (Expr.bin .add (.reg 133) (.reg 132)).eval w (LevelStopLoop.oS1 st (evCntE e S h (j + 1))) =
      some (OB + j) := by
    have := ev_bin (w := w) (op := .add) (ev_reg (r := 133) (st := oS1 st (evCntE e S h (j + 1))))
      (ev_reg (r := 132)) (by simp [BinOp.eval, oS1, r133, h132]; omega)
    simpa [BinOp.eval, oS1, r133, h132] using this
  have e2b : (Expr.reg 130).eval w (LevelStopLoop.oS1 st (evCntE e S h (j + 1))) = some (evCntE e S h (j + 1)) := by
    simp [Expr.eval, oS1]
  have e3 : (Expr.bin .add (.reg 132) (.const 1)).eval w
      (LevelStopLoop.oS2 (LevelStopLoop.oS1 st (evCntE e S h (j + 1))) (OB + j) (evCntE e S h (j + 1))) = some (j + 1) := by
    have := ev_bin (w := w) (op := .add)
      (ev_reg (r := 132) (st := oS2 (LevelStopLoop.oS1 st (evCntE e S h (j + 1))) (OB + j) (evCntE e S h (j + 1))))
      (ev_const (k := 1) hw1) (by simp [BinOp.eval, oS2, oS1, h132]; omega)
    simpa [BinOp.eval, oS2, oS1, h132] using this
  have t3 := CCLin.T_assign (p := p) (ω := ω) (r := 132) e3
  have t2 := CCLin.T_seq (CCLin.T_store (p := p) (ω := ω) e2a e2b) t3
  have t1 := CCLin.T_seq (CCLin.T_assign (p := p) (ω := ω) (r := 130) e1) t2
  obtain ⟨N, o, st', c, he, ⟨ho, rfl⟩, hc⟩ := t1 st rfl
  refine ⟨N, o, _, c, he, ⟨ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [LevelStopLoop.oS2, LevelStopLoop.oS1]
  · simp
  · intro r h130' h132'
    simp [LevelStopLoop.oS2, LevelStopLoop.oS1, Function.update_of_ne h130', Function.update_of_ne h132', hrest r h130' h132']
  · funext x
    simp only [LevelStopLoop.oS2, LevelStopLoop.oS1, hmem]
    by_cases hx : x = OB + j
    · subst hx; simp [offMemE]
    · rw [Function.update_of_ne hx]
      simp only [offMemE]
      by_cases h1' : OB ≤ x ∧ x < OB + j
      · simp only [h1', and_self, ite_true, show OB ≤ x ∧ x < OB + (j + 1) from ⟨h1'.1, by omega⟩]
      · simp only [h1', ite_false, show ¬(OB ≤ x ∧ x < OB + (j + 1)) by omega]
  · simp [LevelStopLoop.oS2, LevelStopLoop.oS1, hpos]
  · simp [LevelStopLoop.oS2, LevelStopLoop.oS1, hrm]
  · simp [LevelStopLoop.oS2, LevelStopLoop.oS1, hrr]
  · have : c ≤ _ := hc
    refine le_trans this ?_
    simp [LevelStopLoop.hE, LevelStopLoop.tE, LevelStopLoop.qE, Expr.size]

/-- **The offsets pass is verified.** After `genProg`, from the generator's registers (and
`r133 = OB`), `offProg` writes `evCnt (k + 1)` at `OB + k` for every slot `k < L`, leaves the rest of
memory, the stream position and the real state unchanged, and changes only registers `130, 132`. -/
theorem offProgE_triple (st0 : State) (hR : GenRegs m Ev h.length H TO TL OR st0.regs)
    (h133 : st0.regs 133 = OB) (hin : LevelStopE.GenInE e S h Ev H TO TL OR st0.mem) (hEvOB : Ev ≤ OB)
    (hW : OB + h.length + (evsOfE e S h).length < 2 ^ w) (hw1 : 1 < 2 ^ w) :
    Triple w p ω (· = st0) LevelStopLoop.offProg
      (fun o st => o = .normal ∧ OffInvE e S h st0 OB h.length st) (h.length * 44 + 10) := by
  have h30 : st0.regs 30 = h.length := hR.2.2.1
  have a1 : (Expr.const 0).eval w st0 = some 0 := ev_const (by omega)
  set s1 : State := { st0 with regs := Function.update st0.regs 130 0 }
  have a2 : (Expr.const 0).eval w s1 = some 0 := ev_const (by omega)
  set s2 : State := { s1 with regs := Function.update s1.regs 132 0 }
  have hI0 : OffInvE e S h st0 OB 0 s2 := by
    refine ⟨by simp [s2, s1, evCntE, evsOfE], by simp [s2], fun r h1 h2 => by
      simp [s2, s1, Function.update_of_ne h1, Function.update_of_ne h2], ?_, rfl, rfl, rfl⟩
    funext x; simp [s2, s1, offMemE]
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := OffInvE e S h st0 OB)
    (r := 132) (rb := 30) (N := h.length) (body := LevelStopLoop.offBody) (b := 40) hw1
    (fun j st hst => ⟨hst.2.1, by rw [hst.2.2.1 30 (by omega) (by omega)]; exact h30⟩)
    (fun j hj => offBodyE_T e S h st0 hR h133 hin hEvOB hW hj)
  have t3 : Triple w p ω (· = s2) (.loop (.bin .lt (.reg 132) (.reg 30)) LevelStopLoop.offBody)
      (fun o st => o = .normal ∧ OffInvE e S h st0 OB h.length st) (h.length * 44 + 4) := by
    refine triple_conseq hloop (fun st hst => ?_) (fun _ _ h => h) le_rfl
    subst hst; exact hI0
  have t := CCLin.T_seq (CCLin.T_assign (p := p) (ω := ω) (r := 130) a1)
    (CCLin.T_seq (CCLin.T_assign (p := p) (ω := ω) (r := 132) a2) t3)
  unfold LevelStopLoop.offProg
  exact triple_cost_mono t (by simp [Expr.size]; omega)

end OffsetsE


/-! ### Instantiation with the explicit-order list -/

section InstanceE

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m)) (K P Z A T Ev OB M : ℕ)
  (qc : ℝ) (e : Fin m ≃ Fin (Fintype.card (Fin m))) (S : Schedule (Fin m)) (h : List ℕ)

lemma evsOfE_prefix {i : ℕ} (k : ℕ) (hk : i + k ≤ h.length) :
    evsOfE e S (h.take i) <+: evsOfE e S (h.take (i + k)) := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    have ih' := ih (by omega)
    have hlt : i + k < h.length := by omega
    rw [show i + (k + 1) = i + k + 1 by omega, LevelStopE.evsOfE_take_succ e S h hlt]
    exact ih'.trans (List.prefix_append _ _)

/-- The offset prefixes of the explicit-order list are its slot prefixes. -/
lemma take_cntE {j : ℕ} (hj : j ≤ h.length) :
    (evsOfE e S h).take (evCntE e S h j) = evsOfE e S (h.take j) := by
  have hp := evsOfE_prefix e S h (i := j) (h.length - j) (by omega)
  rw [show j + (h.length - j) = h.length by omega, List.take_of_length_le le_rfl] at hp
  exact (List.prefix_iff_eq_take.mp hp).symm

lemma cntE_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h.length) :
    evCntE e S h i ≤ evCntE e S h j := by
  have hp := evsOfE_prefix e S h (i := i) (j - i) (by omega)
  rw [show i + (j - i) = j by omega] at hp
  exact hp.length_le

/-- The layout of the generic loop, for the explicit-order list and its offsets. -/
lemma layG_E (hRL : UnionFind.RunLayoutU w n m K P Z A T (evsOfE e S h).length Ev)
    (hEvOB : Ev + 2 * (evsOfE e S h).length ≤ OB) (hOBT : OB + h.length ≤ T)
    (hMm : (M + 1) * m ≤ h.length) (hK : 0 < K) (hn : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w)
    (hw2 : 2 < 2 ^ w) (hqc : 0 ≤ qc) :
    LayG (w := w) (n := n) K P Z A T Ev OB M qc (evsOfE e S h) (evCntE e S h) h.length :=
  ⟨hRL, hEvOB, hOBT, hMm, hK, hn, hM2, hw2, hqc, fun _ _ hij hj => cntE_mono e S h hij hj,
    fun _ hj => cntE_le e S h hj⟩

lemma stG_E {b : ℕ} (hb : (b + 1) * m ≤ h.length) :
    stG G K (evsOfE e S h) (evCntE e S h) b =
      runEvents G K PState.empty (evsOfE e S (h.take ((b + 1) * m))) := by
  unfold stG; rw [take_cntE e S h hb]

/-- **The loop's stopping batch on the explicit-order list is `bselE`.** -/
theorem bselG_E (hMm : (M + 1) * m ≤ h.length) :
    bselG G K M qc (evsOfE e S h) (evCntE e S h) = LevelStopE.bselE G K qc e S M h := by
  unfold bselG LevelStopE.bselE
  apply StopMain.firstB_congr
  intro b hb
  rw [stG_E G K e S h (le_trans (Nat.mul_le_mul_right m (by omega)) hMm), Fintype.card_fin]

/-- **…which is the standard stopping batch of the relabelled graph and schedule.** -/
theorem bselG_E_eq (hMm : (M + 1) * m ≤ h.length) :
    bselG G K M qc (evsOfE e S h) (evCntE e S h) =
      StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M h := by
  rw [bselG_E G K M qc e S h hMm, LevelStopE.bselE_eq]

/-- The state at the stopping batch, transported. -/
theorem stG_bsel_E (hMm : (M + 1) * m ≤ h.length) :
    stG G K (evsOfE e S h) (evCntE e S h) (bselG G K M qc (evsOfE e S h) (evCntE e S h)) =
      relabelSt (sigmaOf e) (stOf (relabelG G (sigmaOf e)) K (relabelS (sigmaOf e) S)
        (h.take ((StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M h
          + 1) * m))) := by
  have hle := StopMain.firstB_le
    (fun b => StopMain.Meet G K qc (stG G K (evsOfE e S h) (evCntE e S h) b)) M
  have hb : (bselG G K M qc (evsOfE e S h) (evCntE e S h) + 1) * m ≤ h.length :=
    le_trans (Nat.mul_le_mul_right m (by unfold bselG; omega)) hMm
  rw [stG_E G K e S h hb, LevelStopE.stateE_take, bselG_E_eq G K M qc e S h hMm]

/-- **The batch loop on the explicit-order list.** From the running invariant at batch `0`, the
verified loop halts with the stopping batch of the relabelled data (`StopMain.bselS` of
`relabelG G σ`, `relabelS σ S`) in register `128` and a memory encoding the `σ`-image of the
standard state of the relabelled data at that batch. -/
theorem stopLoopE_T (hL : LayG (w := w) (n := n) K P Z A T Ev OB M qc (evsOfE e S h)
      (evCntE e S h) h.length) :
    Triple w p ω (SInvG G K P Z A T Ev OB M qc (evsOfE e S h) (evCntE e S h) h.length 0)
      LevelStopLoop.stopLoop
      (fun o st => o = .normal ∧
        st.regs 128 = StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M h ∧
        UnionFind.EncU G K P Z A T
          (relabelSt (sigmaOf e) (stOf (relabelG G (sigmaOf e)) K (relabelS (sigmaOf e) S)
            (h.take ((StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M h
              + 1) * m)))) st.mem ∧
        ComG (n := n) K P Z A T Ev OB M qc (evsOfE e S h) (evCntE e S h) h.length st)
      ((M + 1) * (LevelStopLoop.stepCost (n := n) K (evsOfE e S h).length + 4) + 4) := by
  have hMm : (M + 1) * m ≤ h.length := hL.2.2.2.1
  refine triple_conseq (stopLoopG_T G K P Z A T Ev OB M qc _ _ _ hL) (fun _ h => h)
    (fun o st ⟨ho, h128, hEnc, hC⟩ => ⟨ho, ?_, ?_, hC⟩) le_rfl
  · rw [h128, bselG_E_eq G K M qc e S h hMm]
  · rw [← stG_bsel_E G K M qc e S h hMm]; exact hEnc

/-- **The selected forest of the explicit-order prefix.** At the stopping batch, the forest of
index `i` of the `e`-order prefix is the `σ`-image of the standard selected forest `selF` of the
relabelled data at its stopping batch. -/
theorem forestE_at_bsel (hMm : (M + 1) * m ≤ h.length) (i : ℕ) :
    forest G i ((evsOfE e S h).take (evCntE e S h
        ((bselG G K M qc (evsOfE e S h) (evCntE e S h) + 1) * m))) =
      (selF (relabelG G (sigmaOf e)) (relabelS (sigmaOf e) S) h
        (StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M h) i).image
        (sigmaOf e) := by
  have hle := StopMain.firstB_le
    (fun b => StopMain.Meet G K qc (stG G K (evsOfE e S h) (evCntE e S h) b)) M
  have hb : (bselG G K M qc (evsOfE e S h) (evCntE e S h) + 1) * m ≤ h.length :=
    le_trans (Nat.mul_le_mul_right m (by unfold bselG; omega)) hMm
  rw [take_cntE e S h hb, bselG_E G K M qc e S h hMm, ← LevelStopE.selFE_at_bsel]
  unfold LevelStopE.selFE
  rw [Fintype.card_fin]

/-- **The recording pass on the selected explicit-order prefix.** Run on the events through the
stopping batch, the verified recording pass flags exactly the `σ`-image of the standard selected
forest of the relabelled data. -/
theorem recordE_selF {REC i : ℕ} (hMm : (M + 1) * m ≤ h.length) (st0 : State) (hw : 2 < 2 ^ w)
    (hRL : LevelForest.RecLayout w n m K P Z A T ((evsOfE e S h).take (evCntE e S h
        ((bselG G K M qc (evsOfE e S h) (evCntE e S h) + 1) * m))).length Ev REC i)
    (hreg : UnionFind.RunRegsU n m K P Z A T ((evsOfE e S h).take (evCntE e S h
        ((bselG G K M qc (evsOfE e S h) (evCntE e S h) + 1) * m))).length Ev st0.regs)
    (h22 : st0.regs 22 = i) (h23 : st0.regs 23 = REC) (hE : EdgesIn G st0.mem)
    (hEv : RunProgram.EvIn Ev ((evsOfE e S h).take (evCntE e S h
        ((bselG G K M qc (evsOfE e S h) (evCntE e S h) + 1) * m))) st0.mem) :
    Triple w p ω (· = st0) LevelForest.recAll
      (fun o st => o = .normal ∧ ∀ f : Fin m, st.mem (REC + f) = 1 ↔
        f ∈ (selF (relabelG G (sigmaOf e)) (relabelS (sigmaOf e) S) h
          (StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M h) i).image
          (sigmaOf e))
      (LevelForest.recAllCost n m K ((evsOfE e S h).take (evCntE e S h
        ((bselG G K M qc (evsOfE e S h) (evCntE e S h) + 1) * m))).length) := by
  refine triple_conseq (LevelForest.recAll_triple G _ st0 hw hRL hreg h22 h23 hE hEv)
    (fun _ h => h) (fun o st ⟨ho, _, hf⟩ => ⟨ho, fun f => ?_⟩) le_rfl
  rw [hf f, forestE_at_bsel G K M qc e S h hMm i]

end InstanceE

end

end ExactMinCut.Section10.LevelStopE2

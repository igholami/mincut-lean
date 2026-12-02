import Mathlib
import ExactMinCut.Section10.LevelStopLoop

/-!
# The batch-wise stopping loop with each event charged once

Paper reference: Algorithm 2, step 4; §10.1 (cost of one recursive step).

`LevelStopLoop.stopLoop_T` bounds the batch loop by `(M + 1)·(stepCost K q + 4) + 4`: every one of
the `M + 1` batches is charged with **all** `q` events. The loop itself processes every event
once (batch `b` runs the event loop only on its own events `O_b ≤ i < O_{b+1}`). This file proves
the sharp bound.

* `stepB_T'`: one batch costs `(O_{b+1} − O_b)·(evCostU n K + 26) + 18n + 70` (the same proof as
  `stepB_T`, without the final weakening to `q`).
* `triple_while_bud`: a loop rule with a budget decreasing along the iterations.
* **`stopLoop_T'`**: the loop of `stopLoop_T`, same postcondition, at cost
  `q·(evCostU n K + 26) + (M + 1)(18n + 78) + 4`: each event once, plus the root-count test per
  batch.
-/

namespace ExactMinCut.Section10.LevelStopLoop

open Finset ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09 ExactMinCut.Model
  ExactMinCut.Model.Programs ExactMinCut.Section09.EventGen

noncomputable section

section Sharp

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m)) (K P Z A T Ev OB M : ℕ)
  (qc : ℝ) (S : Schedule (Fin m)) (h : List ℕ)

/-- Cost of batch `b`: its own events, then the root-count test. -/
def stepCostB (b : ℕ) : ℕ :=
  (evCnt S h ((b + 1) * m) - evCnt S h (b * m)) * (UnionFind.evCostU n K + 26) + n * 18 + 70

theorem stepB_T' (hL : Lay (w := w) (n := n) K P Z A T Ev OB M qc S h) {b : ℕ} (hb : b ≤ M)
    (st : State) (hI : SInv G K P Z A T Ev OB M qc S h b st) :
    Triple w p ω (· = st) stepB
      (fun o st' => o = .normal ∧ ∃ b', b < b' ∧ SInv G K P Z A T Ev OB M qc S h b' st')
      (stepCostB (n := n) K S h b) := by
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
  simp only [stepCostB, oE, Expr.size, ← hO0, ← hO1]
  omega


/-- **Loop with a budget.** If from `I b` the body (guard true) reaches some `I b'` with
`b < b' ≤ N` and `Bud b ≥ c_b + |e| + 1 + Bud b'`, the loop costs at most `Bud b`. -/
theorem triple_while_bud {I : ℕ → State → Prop} {e : Expr} {body : Stmt} {N : ℕ}
    {c Bud : ℕ → ℕ} {Q : Outcome → State → Prop}
    (hev : ∀ b st, I b st → ∃ v, e.eval w st = some v)
    (hle : ∀ b st, I b st → b ≤ N)
    (hbody : ∀ b st, I b st → (∃ v, e.eval w st = some v ∧ v ≠ 0) →
      Triple w p ω (· = st) body (fun o st' => o = .normal ∧ ∃ b', b < b' ∧ I b' st') (c b))
    (hstop : ∀ b st, I b st → e.eval w st = some 0 → Q .normal st)
    (hbud : ∀ b b', b < b' → b' ≤ N → c b + e.size + 1 + Bud b' ≤ Bud b)
    (hbase : ∀ b, e.size + 1 ≤ Bud b) :
    ∀ b, Triple w p ω (I b) (.loop e body) Q (Bud b) := by
  suffices H : ∀ k b, N - b = k → Triple w p ω (I b) (.loop e body) Q (Bud b) from
    fun b => H _ b rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro b hk st hI
    obtain ⟨v, hv⟩ := hev b st hI
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨1, .normal, st, e.size + 1, exec_loop_exit hv, hstop b st hI hv, hbase b⟩
    · obtain ⟨n₁, o₁, st₁, c₁, he₁, ⟨rfl, b', hbb', hI₁⟩, hc₁⟩ :=
        hbody b st hI ⟨v, hv, hv0⟩ st rfl
      have hb'N := hle b' st₁ hI₁
      obtain ⟨n₂, o₂, st₂, c₂, he₂, hQ, hc₂⟩ := ih (N - b') (by omega) b' rfl st₁ hI₁
      refine ⟨max n₁ n₂ + 1, o₂, st₂, e.size + c₁ + c₂ + 1,
        exec_loop_iter hv hv0 (exec_mono (le_max_left _ _) he₁)
          (exec_mono (le_max_right _ _) he₂), hQ, ?_⟩
      have := hbud b b' hbb' hb'N
      omega

/-- **The batch loop, each event charged once.** Same postcondition as `stopLoop_T`, at cost
`q·(evCostU n K + 26) + (M + 1)·(18n + 78) + 4` instead of `(M + 1)(q(evCostU + 26) + 18n + 74) + 4`.
-/
theorem stopLoop_T' (hL : Lay (w := w) (n := n) K P Z A T Ev OB M qc S h) :
    Triple w p ω (SInv G K P Z A T Ev OB M qc S h 0) stopLoop
      (fun o st => o = .normal ∧ st.regs 128 = StopMain.bselS G K qc S M h ∧
        UnionFind.EncU G K P Z A T
          (stOf G K S (h.take ((StopMain.bselS G K qc S M h + 1) * m))) st.mem ∧
        Com (n := n) K P Z A T Ev OB M qc S h st)
      ((evsOf S h).length * (UnionFind.evCostU n K + 26) + (M + 1) * (n * 18 + 78) + 4) := by
  have hw1 : 1 < 2 ^ w := by have := hL.2.2.2.2.2.2.2.1; omega
  have hMm := hL.2.2.2.1
  set q := (evsOf S h).length
  set c := UnionFind.evCostU n K + 26
  -- the budget at batch `b`
  let Bud : ℕ → ℕ := fun b =>
    (q - evCnt S h (min b (M + 1) * m)) * c + (M + 1 - b) * (n * 18 + 78) + 4
  have hmono : ∀ a b, a ≤ b → b ≤ M + 1 → evCnt S h (a * m) ≤ evCnt S h (b * m) := fun a b hab hb =>
    evCnt_mono S h (Nat.mul_le_mul_right m hab) (le_trans (Nat.mul_le_mul_right m hb) hMm)
  have hq : ∀ b, b ≤ M + 1 → evCnt S h (b * m) ≤ q := fun b hb =>
    cnt_le S h (le_trans (Nat.mul_le_mul_right m hb) hMm)
  have hW := triple_while_bud (w := w) (p := p) (ω := ω)
    (I := SInv G K P Z A T Ev OB M qc S h) (e := .bin .lt (.reg 126) (.reg 127)) (body := stepB)
    (N := M + 1) (c := stepCostB (n := n) K S h) (Bud := Bud)
    (Q := fun o st => o = .normal ∧ st.regs 128 = StopMain.bselS G K qc S M h ∧
        UnionFind.EncU G K P Z A T
          (stOf G K S (h.take ((StopMain.bselS G K qc S M h + 1) * m))) st.mem ∧
        Com (n := n) K P Z A T Ev OB M qc S h st)
    (fun b st hI => by
      refine ⟨if st.regs 126 < st.regs 127 then 1 else 0, ?_⟩
      have : (if st.regs 126 < st.regs 127 then 1 else 0) < 2 ^ w := by split_ifs <;> omega
      simp [Expr.eval, BinOp.eval, this])
    (fun b st hI => hI.1)
    (fun b st hI ⟨v, hv, hv0⟩ => by
      have h126 := hI.2.1
      have h127 := hI.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hblt : b < M + 1 := by
        rw [guard_eval hw1 h126 h127] at hv
        by_contra hge
        simp [hge] at hv; exact hv0 hv.symm
      exact stepB_T' G K P Z A T Ev OB M qc S h hL (by omega) st hI)
    (fun b st hI h0 => by
      obtain ⟨hbM, h126, hC, hbr⟩ := hI
      have h127 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hb : b = M + 1 := by
        rw [guard_eval hw1 h126 h127] at h0
        by_contra hne
        have hlt : b < M + 1 := by omega
        simp [hlt] at h0
      rcases hbr with ⟨hbM', -⟩ | ⟨-, h128, hEnc⟩
      · omega
      · exact ⟨rfl, h128, hEnc, hC⟩)
    (fun b b' hbb' hb'N => by
      simp only [Bud, stepCostB, Expr.size]
      rw [show UnionFind.evCostU n K + 26 = c from rfl]
      have h1 := hmono b (b + 1) (by omega) (by omega)
      have h2 := hmono (b + 1) b' (by omega) hb'N
      have h3 := hq b' hb'N
      rw [Nat.min_eq_left (show b ≤ M + 1 by omega), Nat.min_eq_left hb'N]
      have e1 : (evCnt S h ((b + 1) * m) - evCnt S h (b * m)) * c +
          (q - evCnt S h (b' * m)) * c ≤ (q - evCnt S h (b * m)) * c := by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have e2 : (M + 1 - b') * (n * 18 + 78) + (n * 18 + 78) ≤ (M + 1 - b) * (n * 18 + 78) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega)
    (fun b => by simp only [Bud, Expr.size]; omega)
    0
  refine triple_cost_mono hW ?_
  simp only [Bud, Nat.zero_mul, Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero]
  have : evCnt S h 0 = 0 := by simp [evCnt, evsOf]
  rw [this, Nat.sub_zero]

end Sharp

end

end ExactMinCut.Section10.LevelStopLoop

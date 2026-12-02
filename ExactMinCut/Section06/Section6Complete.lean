import Mathlib
import ExactMinCut.Section06.Section6Raw
import ExactMinCut.Section06.Base_Distribution2
import ExactMinCut.Section10.DepthInterface

/-!
# Section 6: the stored tree on original edges, and deterministic prefixes

This file adds two pieces towards running Section 6 from the raw aggregated graph.

* **`t0Prog` (`t0Prog_triple`)**: the stored tree over *original* edges. `BoruvkaMSF.msfB` leaves
  0/1 flags of the maximum spanning tree of the *pair* graph. For every original edge `a` (pair
  index `pair a` read from the table at `PR + a`), the pass writes at `Q + a` the flag
  `1` iff the pair of `a` is a tree pair and `a` is the first original edge of its pair. A scratch
  "seen" array is cleared first. Word memory outside the scratch and output regions, all real
  memory and the stream position are unchanged (cost `≤ 16m + 44·mo + 20`).
* **`t0_mem_iff`, `t0_spanning`**: the written set is exactly `T.image (firstRep pair)` for the
  pair tree `T`, and when `T` is a spanning tree of the pair graph, it is a spanning tree of the
  original multigraph (`Base_Distribution2.spanning_image`). This is the stored tree `T₀` of the
  Section 6 theorems.
* **`det_prefix_law`**: a flip-free prefix with a triple from the start state runs identically on
  every bit stream, so `pre ; s` has exactly the output law of `s` from the prefix's final state.
* `NoFlip` facts for the deterministic Section 6 prefix stages (`maProg`, `lhProg`, `minProg`,
  `t0Prog`).

**Not done here.** Chaining `MAOrd.maProg ; lhProg ; msfB ; t0Prog ; minProg` into one state that
satisfies all of `Section6One.sec6One_law`'s input hypotheses (this needs region frames for `maProg`
and `msfB` in a common layout), and `oneProg` with the division-free scale chain `chProgW` (the
present `oneProg` reads `L_s/2` and `w·M/L_s`, which the model cannot compute; `ScaleChainW` gives the
division-free chain, but its composition with the forest stage is not re-proved).
-/

namespace ExactMinCut.Section06.Section6Complete

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section06
open ExactMinCut.Model.Programs
open ExactMinCut.Section06.Section6Raw (ad load_eval ad_eval)
open Classical

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The values written -/

/-- The flag written for original edge `a`: its pair is a tree pair and `a` is the first edge of
its pair. -/
def qv (M0 : ℕ → ℕ) (PR Z a : ℕ) : ℕ :=
  if M0 (Z + M0 (PR + a)) ≠ 0 ∧ ∀ a' < a, M0 (PR + a') ≠ M0 (PR + a) then 1 else 0

/-- The "seen" flag of pair `k` after `j` original edges. -/
def snv (M0 : ℕ → ℕ) (PR Z j k : ℕ) : ℕ :=
  if M0 (Z + k) ≠ 0 ∧ ∃ a < j, M0 (PR + a) = k then 1 else 0

section Vals

variable {M0 : ℕ → ℕ} {PR Z : ℕ}

lemma snv_zero (k : ℕ) : snv M0 PR Z 0 k = 0 := by simp [snv]

lemma snv_succ_ne {j k : ℕ} (hk : k ≠ M0 (PR + j)) :
    snv M0 PR Z (j + 1) k = snv M0 PR Z j k := by
  unfold snv
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, a, ha, hak⟩
    refine ⟨h1, a, ?_, hak⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | h
    · exact h
    · subst h; exact absurd hak.symm hk
  · rintro ⟨h1, a, ha, hak⟩; exact ⟨h1, a, by omega, hak⟩

lemma snv_succ_flag0 {j k : ℕ} (h0 : M0 (Z + M0 (PR + j)) = 0) :
    snv M0 PR Z (j + 1) k = snv M0 PR Z j k := by
  by_cases hk : k = M0 (PR + j)
  · subst hk; simp [snv, h0]
  · exact snv_succ_ne hk

lemma snv_succ_self {j : ℕ} (h1 : M0 (Z + M0 (PR + j)) ≠ 0) :
    snv M0 PR Z (j + 1) (M0 (PR + j)) = 1 := by
  unfold snv
  split_ifs with h
  · rfl
  · exact absurd ⟨h1, j, Nat.lt_succ_self j, rfl⟩ h

lemma snv_self {j : ℕ} (h1 : M0 (Z + M0 (PR + j)) ≠ 0) :
    snv M0 PR Z j (M0 (PR + j)) = if ∃ a < j, M0 (PR + a) = M0 (PR + j) then 1 else 0 := by
  unfold snv
  by_cases h : ∃ a < j, M0 (PR + a) = M0 (PR + j)
  · simp only [h1, ne_eq, not_false_eq_true, true_and, h, ite_true]
  · simp only [h1, ne_eq, not_false_eq_true, true_and, h, ite_false]

lemma qv_seen {j : ℕ} (h : ∃ a < j, M0 (PR + a) = M0 (PR + j)) : qv M0 PR Z j = 0 := by
  unfold qv
  split_ifs with h'
  · obtain ⟨a, ha, he⟩ := h
    exact absurd he (h'.2 a ha)
  · rfl

lemma qv_flag0 {j : ℕ} (h0 : M0 (Z + M0 (PR + j)) = 0) : qv M0 PR Z j = 0 := by
  unfold qv
  split_ifs with h'
  · exact absurd h0 h'.1
  · rfl

lemma qv_new {j : ℕ} (h1 : M0 (Z + M0 (PR + j)) ≠ 0)
    (h : ¬∃ a < j, M0 (PR + a) = M0 (PR + j)) : qv M0 PR Z j = 1 := by
  unfold qv
  split_ifs with h'
  · rfl
  · exact absurd ⟨h1, fun a ha he => h ⟨a, ha, he⟩⟩ h'

end Vals

/-! ### The program -/

/-- One step at original edge `a` (register `130`): `k := pair a` (register `136`); if pair `k`
is a tree pair and not yet seen, flag `a` and mark `k` seen, otherwise write `0`. -/
def tBody : Stmt :=
  .seq (.assign 136 (.load (ad 132 130)))
    (.seq (.cond (.load (ad 133 136))
        (.cond (.load (ad 134 136)) (.store (ad 135 130) (.const 0))
          (.seq (.store (ad 135 130) (.const 1)) (.store (ad 134 136) (.const 1))))
        (.store (ad 135 130) (.const 0)))
      (.assign 130 (.bin .add (.reg 130) (.const 1))))

/-- Clearing step of the seen array (index in register `137`). -/
def cBody : Stmt :=
  .seq (.store (ad 134 137) (.const 0)) (.assign 137 (.bin .add (.reg 137) (.const 1)))

/-- **The stored-tree pass.** Registers: `131` original edge count `mo`, `132` pair table `PR`,
`133` pair-tree flags `Z`, `134` seen array `SN`, `135` output `Q`, `138` pair count `m`. -/
def t0Prog : Stmt :=
  .seq (.assign 137 (.const 0))
    (.seq (.loop (.bin .lt (.reg 137) (.reg 138)) cBody)
      (.seq (.assign 130 (.const 0)) (.loop (.bin .lt (.reg 130) (.reg 131)) tBody)))

lemma const_ev {w k : ℕ} {st : State} (h : k < 2 ^ w) : (Expr.const k).eval w st = some k := by
  simp [Expr.eval, h]

/-- The layout. -/
structure TLay (w mo m PR Z SN Q : ℕ) (M0 : ℕ → ℕ) : Prop where
  hw : 1 < 2 ^ w
  pr_lt : ∀ a < mo, M0 (PR + a) < m
  prw : PR + mo < 2 ^ w
  zw : Z + m < 2 ^ w
  snw : SN + m < 2 ^ w
  qw : Q + mo < 2 ^ w
  sn_q : SN + m ≤ Q ∨ Q + mo ≤ SN
  pr_sn : PR + mo ≤ SN ∨ SN + m ≤ PR
  pr_q : PR + mo ≤ Q ∨ Q + mo ≤ PR
  z_sn : Z + m ≤ SN ∨ SN + m ≤ Z
  z_q : Z + m ≤ Q ∨ Q + mo ≤ Z

/-- The mapping invariant after `j` original edges. -/
def TJ (mo m PR Z SN Q : ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (P0 : ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 130 = j ∧ st.regs 131 = mo ∧ st.regs 132 = PR ∧ st.regs 133 = Z ∧ st.regs 134 = SN ∧
    st.regs 135 = Q ∧ st.regs 138 = m ∧ st.rmem = R0 ∧ st.pos = P0 ∧
    (∀ x, (x < SN ∨ SN + m ≤ x) → (x < Q ∨ Q + mo ≤ x) → st.mem x = M0 x) ∧
    (∀ a < j, st.mem (Q + a) = qv M0 PR Z a) ∧
    (∀ k < m, st.mem (SN + k) = snv M0 PR Z j k)

/-- The clearing invariant after `j` steps. -/
def CJ (mo m PR Z SN Q : ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (P0 : ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 137 = j ∧ st.regs 138 = m ∧ st.regs 131 = mo ∧ st.regs 132 = PR ∧ st.regs 133 = Z ∧
    st.regs 134 = SN ∧ st.regs 135 = Q ∧ st.rmem = R0 ∧ st.pos = P0 ∧
    (∀ x, (x < SN ∨ SN + m ≤ x) → st.mem x = M0 x) ∧ (∀ k < j, st.mem (SN + k) = 0)

section Prog

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {mo m PR Z SN Q : ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ} {P0 : ℕ}

theorem cBody_T (hL : TLay w mo m PR Z SN Q M0) (j : ℕ) (hj : j < m) :
    Triple w p ω (CJ mo m PR Z SN Q M0 R0 P0 j) cBody
      (fun o st => o = .normal ∧ CJ mo m PR Z SN Q M0 R0 P0 (j + 1) st) 12 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h137, h138, h131, h132, h133, h134, h135, hR, hP, hfr, hcl⟩ := hst
  have hw1 := hL.hw
  have hsnw := hL.snw
  have ha : (ad 134 137).eval w st = some (SN + j) := ad_eval h134 h137 (by omega)
  have hj1 : j + 1 < 2 ^ w := by omega
  set S1 : State := { st with mem := Function.update st.mem (SN + j) 0, touched := st.touch (SN + j) }
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (v := 0) ha (const_ev (by omega)))
    (CCLin.T_fin (CCLin.T_assign (st := S1) (r := 137) (v := j + 1)
      (by simp [Expr.eval, BinOp.eval, S1, h137, hj1, hw1])) ⟨rfl, ?_⟩)) (by simp [Expr.size, ad])
  refine ⟨by simp, by simp [S1, h138], by simp [S1, h131], by simp [S1, h132], by simp [S1, h133],
    by simp [S1, h134], by simp [S1, h135], by simp [S1, hR], by simp [S1, hP], ?_, ?_⟩
  · intro x hx
    simp only [S1]
    rw [Function.update_of_ne (by omega)]
    exact hfr x hx
  · intro k hk
    simp only [S1, Function.update_apply]
    split_ifs with h
    · rfl
    · exact hcl k (by omega)

/-- After the step, from any state with the fixed registers and the new data. -/
lemma tail_T (hL : TLay w mo m PR Z SN Q M0) {j : ℕ} (hj : j < mo) (S : State)
    (s130 : S.regs 130 = j) (s131 : S.regs 131 = mo) (s132 : S.regs 132 = PR)
    (s133 : S.regs 133 = Z) (s134 : S.regs 134 = SN) (s135 : S.regs 135 = Q)
    (s138 : S.regs 138 = m) (sR : S.rmem = R0) (sP : S.pos = P0)
    (sfr : ∀ x, (x < SN ∨ SN + m ≤ x) → (x < Q ∨ Q + mo ≤ x) → S.mem x = M0 x)
    (sq : ∀ a < j + 1, S.mem (Q + a) = qv M0 PR Z a)
    (ssn : ∀ k < m, S.mem (SN + k) = snv M0 PR Z (j + 1) k) :
    Triple w p ω (· = S) (.assign 130 (.bin .add (.reg 130) (.const 1)))
      (fun o st => o = .normal ∧ TJ mo m PR Z SN Q M0 R0 P0 (j + 1) st) 4 := by
  have hw1 := hL.hw
  have hqw := hL.qw
  have hj1 : j + 1 < 2 ^ w := by omega
  refine CCLin.T_fin (CCLin.T_assign (r := 130) (v := j + 1)
    (by simp [Expr.eval, BinOp.eval, s130, hj1, hw1])) ⟨rfl, ?_⟩
  exact ⟨by simp, by simp [s131], by simp [s132], by simp [s133], by simp [s134], by simp [s135],
    by simp [s138], by simp [sR], by simp [sP], fun x h1 h2 => by simpa using sfr x h1 h2,
    fun a ha => by simpa using sq a ha, fun k hk => by simpa using ssn k hk⟩

theorem tBody_T (hL : TLay w mo m PR Z SN Q M0) (j : ℕ) (hj : j < mo) :
    Triple w p ω (TJ mo m PR Z SN Q M0 R0 P0 j) tBody
      (fun o st => o = .normal ∧ TJ mo m PR Z SN Q M0 R0 P0 (j + 1) st) 40 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h130, h131, h132, h133, h134, h135, h138, hR, hP, hfr, hq, hsn⟩ := hst
  have hw1 := hL.hw
  have hprw := hL.prw
  have hzw := hL.zw
  have hsnw := hL.snw
  have hqw := hL.qw
  have hsq := hL.sn_q
  have hpsn := hL.pr_sn
  have hpq := hL.pr_q
  have hzsn := hL.z_sn
  have hzq := hL.z_q
  set k := M0 (PR + j) with hkdef
  have hk : k < m := hL.pr_lt j hj
  have hpr : st.mem (PR + j) = k := hfr _ (by omega) (by omega)
  have hld1 : (Expr.load (ad 132 130)).eval w st = some k := by
    rw [load_eval h132 h130 (by omega), hpr]
  set S1 : State := { st with regs := Function.update st.regs 136 k }
  have r130 : S1.regs 130 = j := by simp [S1, h130]
  have r131 : S1.regs 131 = mo := by simp [S1, h131]
  have r132 : S1.regs 132 = PR := by simp [S1, h132]
  have r133 : S1.regs 133 = Z := by simp [S1, h133]
  have r134 : S1.regs 134 = SN := by simp [S1, h134]
  have r135 : S1.regs 135 = Q := by simp [S1, h135]
  have r136 : S1.regs 136 = k := by simp [S1]
  have r138 : S1.regs 138 = m := by simp [S1, h138]
  have hfl : (Expr.load (ad 133 136)).eval w S1 = some (M0 (Z + k)) := by
    rw [load_eval r133 r136 (by omega)]
    simp only [S1]
    exact congrArg some (hfr _ (by omega) (by omega))
  have hqa : (ad 135 130).eval w S1 = some (Q + j) := ad_eval r135 r130 (by omega)
  have h1 : Triple w p ω (· = st) (.assign 136 (.load (ad 132 130)))
      (fun o x => o = .normal ∧ x = S1) _ := CCLin.T_assign hld1
  -- reading `S1.mem` and the old facts
  have m1 : ∀ x, S1.mem x = st.mem x := fun _ => rfl
  by_cases hf : M0 (Z + k) = 0
  · -- not a tree pair: write `0`
    set S2 : State := { S1 with mem := Function.update S1.mem (Q + j) 0, touched := S1.touch (Q + j) }
    have hc := CCLin.T_condF (p := p) (ω := ω) (st := S1) (e := .load (ad 133 136))
      (s := .cond (.load (ad 134 136)) (.store (ad 135 130) (.const 0))
          (.seq (.store (ad 135 130) (.const 1)) (.store (ad 134 136) (.const 1))))
      (hf ▸ hfl) (CCLin.T_store (v := 0) hqa (const_ev (by omega)))
    refine triple_cost_mono (CCLin.T_seq h1 (CCLin.T_seq hc (tail_T hL hj S2
      (by simp [S2, r130]) (by simp [S2, r131]) (by simp [S2, r132]) (by simp [S2, r133])
      (by simp [S2, r134]) (by simp [S2, r135]) (by simp [S2, r138]) (by simp [S2, S1, hR])
      (by simp [S2, S1, hP]) ?_ ?_ ?_))) (by simp [Expr.size, ad])
    · intro x hx1 hx2
      simp only [S2]
      rw [Function.update_of_ne (by omega), m1]
      exact hfr x hx1 hx2
    · intro a ha
      simp only [S2, Function.update_apply]
      split_ifs with h
      · have : a = j := by omega
        subst this; exact (qv_flag0 hf).symm
      · rw [m1]; exact hq a (by omega)
    · intro k' hk'
      simp only [S2]
      rw [Function.update_of_ne (by omega), m1, hsn k' hk', snv_succ_flag0 hf]
  · have hsnr : (Expr.load (ad 134 136)).eval w S1 = some (snv M0 PR Z j k) := by
      rw [load_eval r134 r136 (by omega)]
      exact congrArg some (hsn k hk)
    by_cases hseen : ∃ a < j, M0 (PR + a) = k
    · -- seen: write `0`
      set S2 : State := { S1 with mem := Function.update S1.mem (Q + j) 0, touched := S1.touch (Q + j) }
      have hsv : snv M0 PR Z j k = 1 := (snv_self hf).trans (ite_eq_left_of_eq_true _ _ (eq_true hseen))
      have hc2 := CCLin.T_condT (p := p) (ω := ω) (st := S1) (e := .load (ad 134 136))
        (t := .seq (.store (ad 135 130) (.const 1)) (.store (ad 134 136) (.const 1)))
        (hsv ▸ hsnr) one_ne_zero (CCLin.T_store (v := 0) hqa (const_ev (by omega)))
      have hc := CCLin.T_condT (p := p) (ω := ω) (st := S1) (e := .load (ad 133 136))
        (t := .store (ad 135 130) (.const 0)) hfl hf hc2
      refine triple_cost_mono (CCLin.T_seq h1 (CCLin.T_seq hc (tail_T hL hj S2
        (by simp [S2, r130]) (by simp [S2, r131]) (by simp [S2, r132]) (by simp [S2, r133])
        (by simp [S2, r134]) (by simp [S2, r135]) (by simp [S2, r138]) (by simp [S2, S1, hR])
        (by simp [S2, S1, hP]) ?_ ?_ ?_))) (by simp [Expr.size, ad])
      · intro x hx1 hx2
        simp only [S2]
        rw [Function.update_of_ne (by omega), m1]
        exact hfr x hx1 hx2
      · intro a ha
        simp only [S2, Function.update_apply]
        split_ifs with h
        · have : a = j := by omega
          subst this; exact (qv_seen hseen).symm
        · rw [m1]; exact hq a (by omega)
      · intro k' hk'
        simp only [S2]
        rw [Function.update_of_ne (by omega), m1, hsn k' hk']
        by_cases hkk : k' = k
        · subst hkk
          rw [snv_succ_self hf]
          exact hsv
        · rw [snv_succ_ne hkk]
    · -- new: flag `a` and mark `k`
      set S2 : State := { S1 with mem := Function.update S1.mem (Q + j) 1, touched := S1.touch (Q + j) }
      set S3 : State := { S2 with mem := Function.update S2.mem (SN + k) 1, touched := S2.touch (SN + k) }
      have hsv : snv M0 PR Z j k = 0 := (snv_self hf).trans (ite_eq_right_of_eq_false _ _ (eq_false hseen))
      have hsa : (ad 134 136).eval w S2 = some (SN + k) :=
        ad_eval (by simp [S2, r134]) (by simp [S2, r136]) (by omega)
      have hst2 := CCLin.T_seq (p := p) (ω := ω) (CCLin.T_store (v := 1) hqa (const_ev (by omega)))
        (CCLin.T_store (st := S2) (v := 1) hsa (const_ev (by omega)))
      have hc2 := CCLin.T_condF (p := p) (ω := ω) (st := S1) (e := .load (ad 134 136))
        (s := .store (ad 135 130) (.const 0)) (hsv ▸ hsnr) hst2
      have hc := CCLin.T_condT (p := p) (ω := ω) (st := S1) (e := .load (ad 133 136))
        (t := .store (ad 135 130) (.const 0)) hfl hf hc2
      refine triple_cost_mono (CCLin.T_seq h1 (CCLin.T_seq hc (tail_T hL hj S3
        (by simp [S3, S2, r130]) (by simp [S3, S2, r131]) (by simp [S3, S2, r132])
        (by simp [S3, S2, r133]) (by simp [S3, S2, r134]) (by simp [S3, S2, r135])
        (by simp [S3, S2, r138]) (by simp [S3, S2, S1, hR]) (by simp [S3, S2, S1, hP])
        ?_ ?_ ?_))) (by simp [Expr.size, ad])
      · intro x hx1 hx2
        simp only [S3, S2]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), m1]
        exact hfr x hx1 hx2
      · intro a ha
        simp only [S3, S2]
        rw [Function.update_of_ne (by omega)]; simp only [Function.update_apply]
        split_ifs with h
        · have : a = j := by omega
          subst this; exact (qv_new hf hseen).symm
        · rw [m1]; exact hq a (by omega)
      · intro k' hk'
        simp only [S3, S2]
        by_cases hkk : k' = k
        · subst hkk
          rw [Function.update_self, snv_succ_self hf]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), m1, hsn k' hk', snv_succ_ne hkk]

/-- **The stored-tree pass.** -/
theorem t0Prog_triple (hL : TLay w mo m PR Z SN Q M0) :
    Triple w p ω (fun st => st.regs 131 = mo ∧ st.regs 132 = PR ∧ st.regs 133 = Z ∧
        st.regs 134 = SN ∧ st.regs 135 = Q ∧ st.regs 138 = m ∧ st.mem = M0 ∧ st.rmem = R0 ∧
        st.pos = P0)
      t0Prog
      (fun o st => o = .normal ∧ st.rmem = R0 ∧ st.pos = P0 ∧
        (∀ x, (x < SN ∨ SN + m ≤ x) → (x < Q ∨ Q + mo ≤ x) → st.mem x = M0 x) ∧
        ∀ a < mo, st.mem (Q + a) = qv M0 PR Z a)
      (m * 16 + mo * 44 + 20) := by
  refine Boruvka.lift fun st ⟨h131, h132, h133, h134, h135, h138, hM, hR, hP⟩ => ?_
  have hw1 := hL.hw
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  have hcl := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := CJ mo m PR Z SN Q M0 R0 P0) (r := 137) (rb := 138) (N := m) (b := 12) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => cBody_T hL j hj)
  have hmp := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := TJ mo m PR Z SN Q M0 R0 P0) (r := 130) (rb := 131) (N := mo) (b := 40) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => tBody_T hL j hj)
  set S1 : State := { st with regs := Function.update st.regs 137 0 }
  have hA : Triple w p ω (CJ mo m PR Z SN Q M0 R0 P0 m) (.assign 130 (.const 0))
      (fun o x => o = .normal ∧ TJ mo m PR Z SN Q M0 R0 P0 0 x) 2 := by
    refine Boruvka.lift fun x hx => ?_
    obtain ⟨-, c138, c131, c132, c133, c134, c135, cR, cP, cfr, ccl⟩ := hx
    refine CCLin.T_fin (CCLin.T_assign (r := 130) (v := 0) (by simp [Expr.eval, h0])) ⟨rfl, ?_⟩
    refine ⟨by simp, by simp [c131], by simp [c132], by simp [c133], by simp [c134],
      by simp [c135], by simp [c138], by simp [cR], by simp [cP],
      fun y hy1 _ => by simpa using cfr y hy1, fun a ha => absurd ha (Nat.not_lt_zero _),
      fun k hk => by simp [ccl k hk, snv_zero]⟩
  refine triple_cost_mono (triple_seq (CCLin.T_assign (r := 137) (v := 0)
      (by simp [Expr.eval, h0]))
    (triple_seq (triple_conseq hcl (fun x hx => ?_) (fun _ _ h => h) le_rfl)
      (triple_seq hA (triple_conseq hmp (fun _ h => h) (fun o x hx => ?_) le_rfl)))) ?_
  · subst hx
    refine ⟨by simp, by simp [h138], by simp [h131], by simp [h132],
      by simp [h133], by simp [h134], by simp [h135], by simp [hR],
      by simp [hP], fun y _ => by simp [hM], fun k hk => by omega⟩
  · obtain ⟨ho, -, -, -, -, -, -, -, xR, xP, xfr, xq, -⟩ := hx
    exact ⟨ho, xR, xP, xfr, xq⟩
  · simp only [Expr.size]; omega

lemma noFlip_t0Prog : ScaleChain.NoFlip t0Prog := by
  simp [ScaleChain.NoFlip, t0Prog, tBody, cBody]

end Prog

/-! ### The stored tree over original edges -/

section Char

variable {mo m : ℕ} (pair : Fin mo → Fin m) (hsurj : Function.Surjective pair)

/-- The first original edge of a pair. -/
def firstRep (k : Fin m) : Fin mo :=
  (univ.filter fun a => pair a = k).min'
    (by obtain ⟨a, ha⟩ := hsurj k; exact ⟨a, by simp [ha]⟩)

lemma pair_firstRep (k : Fin m) : pair (firstRep pair hsurj k) = k := by
  have h := Finset.min'_mem (univ.filter fun a => pair a = k)
    (by obtain ⟨a, ha⟩ := hsurj k; exact ⟨a, by simp [ha]⟩)
  simpa [firstRep] using h

lemma firstRep_le {k : Fin m} {a : Fin mo} (h : pair a = k) : firstRep pair hsurj k ≤ a :=
  Finset.min'_le _ _ (by simp [h])

/-- **The written flags are the representatives of the tree pairs.** -/
theorem t0_mem_iff {M0 : ℕ → ℕ} {PR Z : ℕ} (hpr : ∀ a : Fin mo, M0 (PR + a) = pair a)
    {T : Finset (Fin m)} (hT : ∀ k : Fin m, M0 (Z + k) ≠ 0 ↔ k ∈ T) (a : Fin mo) :
    qv M0 PR Z a = 1 ↔ a ∈ T.image (firstRep pair hsurj) := by
  unfold qv
  split_ifs with h
  · simp only [true_iff, Finset.mem_image]
    refine ⟨pair a, (hT _).1 (by rw [← hpr a]; exact h.1), ?_⟩
    refine le_antisymm (firstRep_le pair hsurj rfl) (not_lt.1 fun hlt => ?_)
    have hf := pair_firstRep pair hsurj (pair a)
    have hne := h.2 (firstRep pair hsurj (pair a)) hlt
    rw [hpr, hpr, hf] at hne
    exact hne rfl
  · simp only [false_iff, Finset.mem_image, not_exists, not_and]
    intro k hk hka
    apply h
    have hpa : pair a = k := by rw [← hka]; exact pair_firstRep pair hsurj k
    refine ⟨by rw [hpr a, hpa]; exact (hT k).2 hk, fun a' ha' he => ?_⟩
    have ha'm : a' < mo := lt_trans ha' a.2
    have hpe : pair ⟨a', ha'm⟩ = k := by
      have := hpr ⟨a', ha'm⟩
      simp only at this
      rw [← hpa]
      exact Fin.ext (by have h2 := hpr a; omega)
    have := firstRep_le pair hsurj hpe
    rw [hka] at this
    exact absurd ha' (not_lt.2 (Fin.le_iff_val_le_val.1 this))

/-- **The stored tree spans.** When the pair flags are a spanning tree of the pair graph, the
written original-edge set is a spanning tree of the original multigraph. -/
theorem t0_spanning {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Multigraph V (Fin m)} {c : Fin mo → ℝ} (hc : ∀ a, 0 < c a) {T : Finset (Fin m)}
    (hT : G.IsSpanningTree T) :
    (origGraph G pair c hc).IsSpanningTree (T.image (firstRep pair hsurj)) :=
  spanning_image hc hT _ fun e _ => pair_firstRep pair hsurj e

end Char

/-! ### Deterministic prefixes -/

section Prefix

open ExactMinCut.Section10.DepthRun

variable {w : ℕ} {p : Program}

/-- **A verified flip-free prefix does not change the output law.** From a triple for a flip-free
`pre` (from the start state), there is a final state `S` with the postcondition such that
`pre ; s` has exactly the output law of `s` from `S`. -/
theorem det_prefix_law {β : Type} [MeasurableSpace β] {pre s : Stmt}
    (hnf : ScaleChain.NoFlip pre) {st : State} {Qp : State → Prop} {B : ℕ} {ω₀ : ℕ → Bool}
    (h : Triple w p ω₀ (· = st) pre (fun o x => o = .normal ∧ Qp x) B) (f : State → β) :
    ∃ S, Qp S ∧ coins.map (outMap w p (.seq pre s) st f) = coins.map (outMap w p s S f) := by
  obtain ⟨o, S, c, ⟨rfl, hQ⟩, -, hrun⟩ := Section10.DepthInterface.triple_runS hnf h
  exact ⟨S, hQ, Section6Raw.prefix_law hrun⟩

lemma noFlip_seq {s t : Stmt} (hs : ScaleChain.NoFlip s) (ht : ScaleChain.NoFlip t) :
    ScaleChain.NoFlip (.seq s t) := ⟨hs, ht⟩

lemma noFlip_minProg : ScaleChain.NoFlip Section6Raw.minProg := by
  simp [ScaleChain.NoFlip, Section6Raw.minProg, Section6Raw.minBody]

lemma noFlip_lhProg : ScaleChain.NoFlip Section6Raw.lhProg := by
  simp [ScaleChain.NoFlip, Section6Raw.lhProg, Section6Raw.lhBody]

lemma noFlip_maProg : ScaleChain.NoFlip MAOrd.maProg := by
  simp [ScaleChain.NoFlip, MAOrd.maProg, MAOrd.initLoop, MAOrd.initBody, MAOrd.roundLoop,
    MAOrd.roundBody, MAOrd.scanInit, MAOrd.scanLoop, MAOrd.scanBody, MAOrd.scanTest, MAOrd.mark,
    MAOrd.edgeLoop, MAOrd.edgeBody, MAOrd.updEnd, MAOrd.setB, MAOrd.incr]

end Prefix

end

end ExactMinCut.Section06.Section6Complete

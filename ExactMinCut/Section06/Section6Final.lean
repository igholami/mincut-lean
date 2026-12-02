import Mathlib
import ExactMinCut.Section06.ScaleChainW
import ExactMinCut.Section06.Section6Complete

/-!
# Section 6 as one machine program, without real division

`Section6One.sec6One_law` composes the scale chain `ScaleChain.chProg` with the forest stage; that
chain reads the real constants `L_s/2` and `w·M/L_s`, which the model cannot compute.
`ScaleChainW.chProgW` removes them (scaled multigraph). This file redoes the composition for
`chProgW`.

* **`prepF`, `chainWF`**: `ScaleChainW.prep_run`/`chainW_run` with memory frames: word memory at
  addresses `≥ 2^{w₀}` outside the test bits, and real memory at addresses `≥ 2^{w₀}` outside the
  two scaled arrays (`lo`, `hi`), are unchanged; real register `24` holds `UofM w (decB C Z)`.
* **The machine's scale law** (`νSW`, `μ0W`): the decoded output law of `chProgW`. It is exact
  (`νSW_eq`: `νSW = optLaw μ0W`) and its scale is bad with probability at most
  `∑_{i ≤ T} testBound G ord λ w L_s i` (`μ0W_bad`, from `chainW_law`).
* **Corollary 6.2 for it** (`fullAlg_cor_6_2_machineW`).
* **`sec6W_law`**: `oneProgW = chProgW ; tailP` returns each tree with **exactly** the probability of
  `fullAlg`'s returned tree with the machine's scale law `μ0W` (no error term).
* **`pre_law`**: the verified deterministic prefix `preProg` (the `lo`/`hi` and certificate tables
  `Section6Raw.lhProg`, the stored tree on original edges `Section6Complete.t0Prog`, the bracket
  `Section6Raw.minProg`, one store of `w` at `WA`), composed by `DepthRun.outMap_seq_det`: from the
  MA-ordering `lo` values, the pair capacities and the maximum-spanning-tree flags it reaches, on
  every bit stream, a state with all of `sec6W_law`'s inputs.
* **`sec6Final_law`**: `preProg … (oneProgW …)` from a state holding the input graph data, the
  outputs of `MAOrd.maProg` (`lo` at `LB`) and of `BoruvkaMSF.msfB` (tree flags at `Z`) and the real
  `1`: the returned tree has **exactly** the law of `fullAlg`'s tree with stored tree
  `T.image firstRep`, bracket `min_T c` and the machine scale law `μ0W` (from the post-prefix state
  `S`, which satisfies `WIn`, so `fullAlg_cor_6_2_machineW` gives Corollary 6.2 for it).

**Not chained (inputs of `sec6Final_law`).** `MAOrd.maProg` and `BoruvkaMSF.msfB` themselves are
not run inside the program: their outputs (`lo` values at `LB` for an MA order `ord`, flags of the
maximum spanning tree `T` at `Z`) are hypotheses on the start state, because neither triple states
memory frames, so nothing yet shows the other inputs survive them. The real constant `1`, the pair
and original-edge tables, and the layout inequalities are inputs/hypotheses. The bracket conditions
`w ≤ λ ≤ 16λ ≤ 2^T w` used by Corollary 6.2 are hypotheses of `fullAlg_cor_6_2_machineW`.
-/

namespace ExactMinCut.Section06.Section6Final

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section06
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Probability ExactMinCut.Section06.ScaleProg ExactMinCut.Section06.ScaleChain
open ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section04 ExactMinCut.Section05
open ExactMinCut.Section06.ScaleChainW ExactMinCut.Section10.DepthRun
open ExactMinCut.Section06.Section6Full (decB UofM UofM_pos measurableSet_readerNone)
open Classical
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The preparation with a real-memory frame -/

section PrepF

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `ScaleChainW.prep_run` with a frame: real memory outside the two scaled arrays is unchanged. -/
theorem prepF {C : CPar} {m h WA : ℕ} (hL : WLay w C m h WA) (st : State) :
    ∃ S c, Run w p (prepW C m h WA) st ω S c ∧ S.mem = st.mem ∧ S.pos = st.pos ∧
      S.rregs 20 = (h : ℝ) * st.rmem C.ONEA ∧
      S.rregs 21 = ((2 * h : ℕ) : ℝ) * st.rmem WA ∧
      S.rregs 22 = ((2 * h + 1 : ℕ) : ℝ) * st.rmem WA ∧
      S.rregs 23 = ((2 * h : ℕ) : ℝ) * st.rmem WA ∧
      (∀ e, e < m → S.rmem (C.LOB + e) = ((2 * h : ℕ) : ℝ) * st.rmem (C.LOB + e)) ∧
      (∀ e, e < m → S.rmem (C.HIB + e) = ((2 * h : ℕ) : ℝ) * st.rmem (C.HIB + e)) ∧
      S.rmem C.ONEA = st.rmem C.ONEA ∧ S.rmem WA = st.rmem WA ∧
      (∀ a, (a < C.LOB ∨ C.LOB + m ≤ a) → (a < C.HIB ∨ C.HIB + m ≤ a) →
        S.rmem a = st.rmem a) := by
  have hw := hL.hw
  have hdisj := hL.disj
  have h1lo := hL.one_lo
  have h1hi := hL.one_hi
  have hwlo := hL.wa_lo
  have hwhi := hL.wa_hi
  obtain ⟨A1, c1, r1, hA1, hm1, hp1, -⟩ :=
    arrP_run (p := p) (ω := ω) hw (B := C.LOB) (S := 2 * h) (m := m) hL.hlo
      (by have := hL.hh; omega) st
  obtain ⟨A2, c2, r2, hA2, hm2, hp2, -⟩ :=
    arrP_run (p := p) (ω := ω) hw (B := C.HIB) (S := 2 * h) (m := m) hL.hhi
      (by have := hL.hh; omega) A1
  have hA : ∀ a, (a < C.LOB ∨ C.LOB + m ≤ a) → (a < C.HIB ∨ C.HIB + m ≤ a) →
      A2.rmem a = st.rmem a := by
    intro a ha hb
    rw [hA2, ite_eq_right (by omega), hA1, ite_eq_right (by omega)]
  have hone : A2.rmem C.ONEA = st.rmem C.ONEA := hA _ h1lo h1hi
  have hwa : A2.rmem WA = st.rmem WA := hA _ hwlo hwhi
  set X3 : State := { A2 with rregs := Function.update A2.rregs 104 (st.rmem C.ONEA) } with hX3
  have r3 := Run.rassign (w := w) (p := p) (ω := ω) (st := A2) (r := 104)
    (e := .load (.const C.ONEA)) (v := st.rmem C.ONEA)
    (by simp [RExpr.eval, Expr.eval, hL.one_w, hone])
  obtain ⟨Y4, c4, r4, hY4, hrr4, -, hm4, hrm4, hp4⟩ :=
    mulP_run (p := p) (ω := ω) hw (ra := 20) (rs := 104) (N := h) (by have := hL.hh; omega)
      (by norm_num) X3
  set X5 : State := { Y4 with rregs := Function.update Y4.rregs 105 (st.rmem WA) } with hX5
  have r5 := Run.rassign (w := w) (p := p) (ω := ω) (st := Y4) (r := 105)
    (e := .load (.const WA)) (v := st.rmem WA)
    (by simp [RExpr.eval, Expr.eval, hL.wa_w, hrm4, X3, hwa])
  obtain ⟨Y6, c6, r6, hY6, hrr6, -, hm6, hrm6, hp6⟩ :=
    mulP_run (p := p) (ω := ω) hw (ra := 23) (rs := 105) (N := 2 * h) (by have := hL.hh; omega)
      (by norm_num) X5
  set X7 : State := { Y6 with rregs := Function.update Y6.rregs 21 (Y6.rregs 23) } with hX7
  have r7 := Run.rassign (w := w) (p := p) (ω := ω) (st := Y6) (r := 21) (e := .reg 23)
    (v := Y6.rregs 23) (by simp [RExpr.eval])
  obtain ⟨Y8, c8, r8, hY8, hrr8, -, hm8, hrm8, hp8⟩ :=
    mulP_run (p := p) (ω := ω) hw (ra := 22) (rs := 105) (N := 2 * h + 1) hL.hh (by norm_num) X7
  have v105 : X7.rregs 105 = st.rmem WA := by
    simp only [X7, Function.update_of_ne (show (105 : ℕ) ≠ 21 by norm_num)]
    rw [hrr6 105 (by norm_num)]; simp [X5]
  have v23 : Y6.rregs 23 = ((2 * h : ℕ) : ℝ) * st.rmem WA := by rw [hY6]; simp [X5]
  have v20 : Y4.rregs 20 = (h : ℝ) * st.rmem C.ONEA := by rw [hY4]; simp [X3]
  have hrm : Y8.rmem = A2.rmem := by
    rw [hrm8]; simp only [X7]; rw [hrm6]; simp only [X5]; rw [hrm4]
  refine ⟨Y8, _, r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq r8)))))), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm8]; simp only [X7]; rw [hm6]; simp only [X5]; rw [hm4]; simp [X3, hm2, hm1]
  · rw [hp8]; simp only [X7]; rw [hp6]; simp only [X5]; rw [hp4]; simp [X3, hp2, hp1]
  · rw [hrr8 20 (by norm_num)]
    simp only [X7, Function.update_of_ne (show (20 : ℕ) ≠ 21 by norm_num)]
    rw [hrr6 20 (by norm_num)]
    simp only [X5, Function.update_of_ne (show (20 : ℕ) ≠ 105 by norm_num)]
    exact v20
  · rw [hrr8 21 (by norm_num)]; simp [X7, v23]
  · rw [hY8, v105]
  · rw [hrr8 23 (by norm_num)]
    simp only [X7, Function.update_of_ne (show (23 : ℕ) ≠ 21 by norm_num)]
    exact v23
  · intro e he
    rw [hrm, hA2, ite_eq_right (by omega), hA1, ite_eq_left (by omega)]
  · intro e he
    rw [hrm, hA2, ite_eq_left (by omega), hA1, ite_eq_right (by omega)]
  · rw [hrm, hone]
  · rw [hrm, hwa]
  · intro a ha hb; rw [hrm]; exact hA a ha hb

end PrepF

/-! ### The division-free chain with memory frames -/

/-- An address outside the two arrays that the preparation scales. -/
def Away (C : CPar) (m x : ℕ) : Prop := (x < C.LOB ∨ C.LOB + m ≤ x) ∧ (x < C.HIB ∨ C.HIB + m ≤ x)

section ChainWF

variable {w w₀ : ℕ} {p : Program} {ω : ℕ → Bool}
variable {nv m : ℕ} (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)

/-- **`chProgW` per bit stream, with frames.** If the test reader of `L_s·G` stops with `s` after
`n` bits, `chProgW` halts after exactly those bits; real register `24` holds `UofM w (decB C Z)`;
word memory at `≥ 2^{w₀}` outside the test bits and real memory at `≥ 2^{w₀}` away from the scaled
arrays are unchanged. -/
theorem chainWF {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) {s : TestΩ (Fin m) (LsOf h) C.T} {n : ℕ}
    (hs : allTestsR (Gs G h) ord (LsOf h * wr) (LsOf h) C.T (shift st.pos ω) = some (s, n)) :
    ∃ Z c, Run w p (chProgW C m nv h WA) st ω Z c ∧ Z.pos = st.pos + n ∧
      Z.rregs 24 = UofM wr (decB C Z) ∧
      (∀ x, 2 ^ w₀ ≤ x → (x < C.TB ∨ C.TB + (C.T + 1) ≤ x) → Z.mem x = st.mem x) ∧
      (∀ x, 2 ^ w₀ ≤ x → Away C m x → Z.rmem x = st.rmem x) := by
  have hw := hC.hw
  have hw₀ : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hC.hle
  have h2 : 2 < 2 ^ w := by have := hC.hW; have := hC.hUb; nlinarith
  obtain ⟨S, c0, rp, hmS, hpS, h20, h21, h22, h23, hlo, hhi, hone, hwaS, hfrS⟩ :=
    prepF (p := p) (ω := ω) hL st
  have hD := cdata_prep G ord hh hin hmS h20 h21 h22 h23 hlo hhi hone
  rw [← hpS] at hs
  obtain ⟨Y, c1, rY, hpY, -, -, hfrm, hfrr⟩ :=
    Section6One.chainF (p := p) (Gs G h) ord hC hD hs
  obtain ⟨Z, c2, rZ, hZ24, hmZ, hpZ⟩ :=
    post_run (p := p) (ω := ω) hw (C := C) (WA := WA) h2 hC.tt hC.tb hL.wa_w Y
  have hrmZ : Z.rmem = Y.rmem := by
    obtain ⟨N, hN⟩ := rZ
    exact rmem_frame N _ _ _ _ _ hN (by simp [postW, bsP, bsLoop, dblP, dblLoop, Stmt.RStores])
  have hYwa : Y.rmem WA = wr := by rw [hfrr WA hWA, hwaS, hin.wa]
  refine ⟨Z, _, rp.seq (rY.seq rZ), by rw [hpZ, hpY, hpS], ?_, ?_, ?_⟩
  · rw [hZ24, hYwa]; simp only [UofM, decB, hmZ]
  · intro x hx hx'; rw [hmZ, hfrm x hx hx', hmS]
  · intro x hx ha; rw [hrmZ, hfrr x hx, hfrS x ha.1 ha.2]

end ChainWF

/-! ### The machine's scale law for `chProgW` -/

section ScaleLawW

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)

variable (w p) in
/-- **The output law of the division-free scale selection**, decoded to the index. -/
def νSW (C : CPar) (m nv h WA : ℕ) (st : State) : Measure (Option ℕ) :=
  coins.map (outMap w p (chProgW C m nv h WA) st (decB C))

lemma νSW_prob (C : CPar) (m nv h WA : ℕ) (st : State) :
    IsProbabilityMeasure (νSW w p C m nv h WA st) := by
  have := Section6Program.coins_prob
  unfold νSW
  infer_instance

variable (w p) in
/-- **The machine's scale law as a PMF on indices** (`none`, of probability `0`, goes to `0`). -/
def μ0W (C : CPar) (m nv h WA : ℕ) (st : State) : PMF ℕ :=
  haveI := νSW_prob (w := w) (p := p) C m nv h WA st
  (νSW w p C m nv h WA st).toPMF.bind fun o => o.elim (PMF.pure 0) PMF.pure

/-- A normal run of `chProgW` whenever the scaled test reader stops. -/
lemma outMapW_some {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) {ω : ℕ → Bool} {s : TestΩ (Fin m) (LsOf h) C.T}
    {n : ℕ}
    (hs : allTestsR (Gs G h) ord (LsOf h * wr) (LsOf h) C.T (shift st.pos ω) = some (s, n)) :
    ∃ Z c, runS w p (chProgW C m nv h WA) st ω = some (.normal, Z, c) ∧
      Z.rregs 24 = UofM wr (decB C Z) := by
  obtain ⟨Z, c, ⟨k, hk⟩, -, hU, -, -⟩ := chainWF (p := p) (ω := ω) G ord hh hC hL hWA hin hs
  exact ⟨Z, c, runS_of_exec hk, hU⟩

/-- **The division-free scale selection halts almost surely.** -/
lemma νSW_none {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) (hwr : 0 < wr) :
    νSW w p C m nv h WA st {none} = 0 := by
  have hLs := LsOf_pos hh
  have hwr' : 0 < LsOf h * wr := mul_pos hLs hwr
  unfold νSW
  rw [Measure.map_apply (measurable_outMap _ _ _) (measurableSet_singleton _)]
  refine le_antisymm ?_ zero_le
  calc coins (outMap w p (chProgW C m nv h WA) st (decB C) ⁻¹' {none})
      ≤ coins (shift st.pos ⁻¹'
          {ω | allTestsR (Gs G h) ord (LsOf h * wr) (LsOf h) C.T ω = none}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rcases hR : allTestsR (Gs G h) ord (LsOf h * wr) (LsOf h) C.T (shift st.pos ω) with
          _ | ⟨s, n⟩
        · rfl
        · obtain ⟨Z, c, hr, -⟩ := outMapW_some (p := p) G ord hh hC hL hWA hin hR
          rw [outMap_of_normal hr] at hω
          exact absurd hω (by simp)
    _ = coins {ω | allTestsR (Gs G h) ord (LsOf h * wr) (LsOf h) C.T ω = none} :=
        coins_shift st.pos (measurableSet_readerNone (Gs G h) ord hwr' hLs C.T)
    _ = 0 := coins_none (Gs G h) ord hwr' hLs C.T

/-- **The decoded output law is exactly `optLaw μ0W`.** -/
lemma νSW_eq {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) (hwr : 0 < wr) :
    νSW w p C m nv h WA st = Section6Program.optLaw (μ0W w p C m nv h WA st) := by
  have := νSW_prob (w := w) (p := p) C m nv h WA st
  refine Section6Program.option_measure_eq fun b => ?_
  rw [Section6Program.optLaw_some]
  unfold μ0W
  rw [PMF.bind_apply, tsum_eq_single (some b)]
  · simp [Measure.toPMF_apply]
  · intro o ho
    cases o with
    | none =>
      simp only [Measure.toPMF_apply, νSW_none (p := p) G ord hh hC hL hWA hin hwr, zero_mul]
    | some b' =>
      have : b' ≠ b := fun h => ho (by rw [h])
      simp [PMF.pure_apply, Ne.symm this]

lemma μ0W_apply {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) (hwr : 0 < wr) (b : ℕ) :
    μ0W w p C m nv h WA st b =
      coins (outMap w p (chProgW C m nv h WA) st (decB C) ⁻¹' {some b}) := by
  rw [← Section6Program.optLaw_some, ← νSW_eq (p := p) G ord hh hC hL hWA hin hwr, νSW,
    Measure.map_apply (measurable_outMap _ _ _) (measurableSet_singleton _)]

/-- **The division-free machine scale is bad with probability at most `∑ testBound`.** -/
theorem μ0W_bad {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hMA : MAOrder G ord)
    (hlam : 0 < G.minCut) (hwr : 0 < wr) (hT : 0 < C.T)
    (hwl : wr ≤ G.minCut) (hTl : 16 * G.minCut ≤ 2 ^ C.T * wr) :
    ExactMinCut.Probability.Ex (μ0W w p C m nv h WA st) (fun b => if GoodScale G (UofM wr) b then 0 else 1) ≤
      ENNReal.ofReal (∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr (LsOf h) i) := by
  classical
  have hLs := LsOf_pos hh
  have hwr' : 0 < LsOf h * wr := mul_pos hLs hwr
  set R := allTestsR (Gs G h) ord (LsOf h * wr) (LsOf h) C.T
  set O := outMap w p (chProgW C m nv h WA) st (decB C)
  set Sb : ℕ → Set (ℕ → Bool) := fun b =>
    if GoodScale G (UofM wr) b then ∅ else O ⁻¹' {some b} with hSb
  have hEx : ExactMinCut.Probability.Ex (μ0W w p C m nv h WA st)
      (fun b => if GoodScale G (UofM wr) b then 0 else 1) = ∑' b, coins (Sb b) := by
    unfold ExactMinCut.Probability.Ex
    refine tsum_congr fun b => ?_
    rw [μ0W_apply (p := p) G ord hh hC hL hWA hin hwr b]
    simp only [hSb]
    split_ifs <;> simp [O]
  have hmeas : ∀ b, MeasurableSet (Sb b) := fun b => by
    simp only [hSb]
    split_ifs
    · exact MeasurableSet.empty
    · exact measurable_outMap _ _ _ (measurableSet_singleton _)
  have hdisj : Pairwise (fun a b => Disjoint (Sb a) (Sb b)) := by
    intro a b hab
    simp only [hSb]
    split_ifs
    all_goals first
      | exact Set.empty_disjoint _
      | exact Set.disjoint_empty _
      | exact Set.disjoint_left.2 fun ω h1 h2 => hab (by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
          rw [h1] at h2; exact Option.some_injective _ h2)
  rw [hEx, ← measure_iUnion hdisj hmeas]
  have hsub : (⋃ b, Sb b) ⊆ {ω | ∃ Z c, Run w p (chProgW C m nv h WA) st ω Z c ∧
        ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)} ∪
      shift st.pos ⁻¹' {ω | R ω = none} := by
    intro ω hω
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hω
    simp only [hSb] at hb
    split_ifs at hb with hg
    · exact absurd hb (Set.notMem_empty _)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
    rcases hR : R (shift st.pos ω) with _ | ⟨s, n⟩
    · exact Or.inr hR
    · left
      obtain ⟨Z, c, hr, hU⟩ := outMapW_some (p := p) G ord hh hC hL hWA hin hR
      rw [show O ω = some (decB C Z) from outMap_of_normal hr] at hb
      have hbZ : decB C Z = b := Option.some_injective _ hb
      obtain ⟨k, hk⟩ := exec_of_runS hr
      refine ⟨Z, c, ⟨k, hk⟩, ?_⟩
      rw [hU, hbZ]
      exact hg
  calc coins (⋃ b, Sb b)
      ≤ coins ({ω | ∃ Z c, Run w p (chProgW C m nv h WA) st ω Z c ∧
          ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)} ∪
          shift st.pos ⁻¹' {ω | R ω = none}) := measure_mono hsub
    _ ≤ coins {ω | ∃ Z c, Run w p (chProgW C m nv h WA) st ω Z c ∧
          ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)} +
          coins (shift st.pos ⁻¹' {ω | R ω = none}) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr (LsOf h) i) + 0 := by
        gcongr
        · exact chainW_law (p := p) G ord hh hC hL hWA hin hinj hloop hsimple hMA hlam hwr hT
            hwl hTl
        · rw [coins_shift st.pos (measurableSet_readerNone (Gs G h) ord hwr' hLs C.T)]
          exact (coins_none (Gs G h) ord hwr' hLs C.T).le
    _ = _ := add_zero _

end ScaleLawW

/-! ### Corollary 6.2 with the division-free machine scale law -/

section CorW

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)
variable {O : Type*} [Fintype O] {pair : O → Fin m} {c : O → ℝ}

/-- **Corollary 6.2 for the faithful Section 6 procedure with the division-free machine scale law.**
-/
theorem fullAlg_cor_6_2_machineW {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card (Fin nv)) (hMA : MAOrder G ord)
    (hlam : 0 < G.minCut) (hwr : 0 < wr) (hT : 0 < C.T)
    (hwl : wr ≤ G.minCut) (hTl : 16 * G.minCut ≤ 2 ^ C.T * wr)
    (L : ℕ) (hL32 : 32000 ≤ L) (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    (hcap : ∀ e, G.cap e = pcap pair c e) (T₀ : Finset O)
    {δ₂ : ℝ} (hδ2 : 0 < δ₂)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card (Fin nv) : ℝ) - 1) / δ₂) ≤ L)
    (hδ : ∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr (LsOf h) i + δ₂ ≤ 1 / 2000)
    (B₀ B₁ B₂ : Finset O)
    (hc₀ : ∑ a ∈ B₀, c a ≤ 49 / 100 * G.minCut) (hc₁ : ∑ a ∈ B₁, c a ≤ 37 / 50 * G.minCut)
    (hc₂ : ∑ a ∈ B₂, c a ≤ G.minCut) :
    let μ := (fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA st) (UofM wr)
      (UofM_pos hwr) hc hsurj).toMeasure
    97 / 10000 ≤ μ.real {ω | (treeAlg G L T₀ ω ∩ B₀).card ≤ 0} ∧
      2521 / 10000 ≤ μ.real {ω | (treeAlg G L T₀ ω ∩ B₁).card ≤ 1} ∧
      326 / 1000 < μ.real {ω | (treeAlg G L T₀ ω ∩ B₂).card ≤ 2} := by
  intro μ
  have hδ1' : 0 ≤ ∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr (LsOf h) i :=
    sum_nonneg fun i _ => testBound_nonneg G ord _ _ _ i
  have hbad := fullAlg_bad (hinj := hinj) (hloop := hloop) (hsimple := hsimple) (hV := hV)
    (μS := μ0W w p C m nv h WA st) (hpos := UofM_pos hwr) (hc := hc) (hsurj := hsurj)
    hMA hlam hL32 hδ1' hδ2
    (μ0W_bad (p := p) G ord hh hC hL hWA hin hinj hloop hsimple hMA hlam hwr hT hwl hTl) hLc
  have hint : ∀ B : Finset O, Integrable ((Ev G L (UofM wr)).indicator
      fun ω => ((treeAlg G L T₀ ω ∩ B).card : ℝ)) μ := fun B =>
    integrable_of_bound _ (outcome_measurable _)
      (fun ω => Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) ω)
      (C := Fintype.card O) (fun ω => by
        rw [Set.indicator_apply]
        split_ifs
        · exact_mod_cast card_le_univ _
        · positivity)
  exact cor_6_2_of_lemma_6_1 (outcome_measurableSet _) c hlam (hbad.trans hδ)
    (fun z hz0 hz1 => fullAlg_label hMA hlam hL32 hcap T₀ z hz0 hz1) B₀ B₁ B₂
    (outcome_measurable _) (outcome_measurable _) (outcome_measurable _)
    (hint B₀) (hint B₁) (hint B₂) hc₀ hc₁ hc₂

end CorW

/-! ### The division-free scale selection, then the forest stage: one exact law -/

section MainW

open ExactMinCut.Section06.Section6One (tailP)

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)
variable {mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

/-- **The program**: the division-free scale selection, then the tail of `Section6One`. -/
def oneProgW (C : CPar) (m nv h WA LO CP CU OUT t K P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP : ℕ) :
    Stmt :=
  .seq (chProgW C m nv h WA)
    (tailP C.ZE m nv LO CP CU OUT t K P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP)

/-- **Section 6 from the scale selection on, without real division: one program, one exact law.**
From a state holding `chProgW`'s inputs (`WIn`: pair ends, `ℓ(G)`, `h(G)`, the real `1`, the bracket
`w`) and, at addresses `≥ 2^{w₀}` (away from the two scaled arrays), the certificate inputs, the pair
table, the original pairs and capacities and the stored tree `T₀`, the program `oneProgW` returns
each tree with **exactly** the probability of `fullAlg`'s returned tree with the machine's scale law
`μ0W`. No error term. -/
theorem sec6W_law {C : CPar} {h WA : ℕ} {wr : ℝ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    {st : State} (hin : WIn G ord C WA wr st) (hwr : 0 < wr) (hw : 2 ≤ w)
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) (hV : 1 < Fintype.card (Fin nv)) (L : ℕ)
    (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    {LO CP CU OUT P ZU A T PT Ev Q TR B RO WS PR CAP : ℕ} (a0 : Fin mo) (T₀ : Finset (Fin mo))
    (hlos : ∀ k < m, st.rmem (LO + k) = ForestProgram.loF G ord k) (hLOh : 2 ^ w₀ ≤ LO)
    (hLOa : ∀ k < m, Away C m (LO + k))
    (hcps : ∀ k < m, st.rmem (CP + k) = ForestProgram.capF G k) (hCPh : 2 ^ w₀ ≤ CP)
    (hCPa : ∀ k < m, Away C m (CP + k))
    (htab : BaseProgram.Tab PT m st.mem) (hPTh : C.TB + (C.T + 1) ≤ PT)
    (hprs : ∀ k (h : k < mo), st.mem (PR + k) = (pair ⟨k, h⟩ : ℕ)) (hPRh : C.TB + (C.T + 1) ≤ PR)
    (hcaps : ∀ k (h : k < mo), st.rmem (CAP + k) = c ⟨k, h⟩) (hCAPh : 2 ^ w₀ ≤ CAP)
    (hCAPa : ∀ k < mo, Away C m (CAP + k))
    (hT0 : ∀ a : Fin mo, st.mem (Q + a) = 1 ↔ a ∈ T₀) (hQh : C.TB + (C.T + 1) ≤ Q)
    (hZE : m + m ≤ C.ZE)
    (hb : CU + Fintype.card (Fin m) + 1 < 2 ^ w) (hLO : LO + Fintype.card (Fin m) ≤ CU)
    (hCP : CP + Fintype.card (Fin m) ≤ CU) (hVw : Fintype.card (Fin nv) < 2 ^ w)
    (hO : OUT + (Fintype.card (Fin nv) - 1) * L < 2 ^ w)
    (hLay : Section08.UnionFind.LayoutU w nv m L P ZU A T) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + (Fintype.card (Fin nv) - 1) * L ≤ Ev)
    (hET : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) ≤ T)
    (hbE : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) + 2 < 2 ^ w)
    (hPRo : PR + mo ≤ OUT) (hQo : Q + mo ≤ OUT) (hCAPo : CAP + mo ≤ CU)
    (hQT : Q + mo ≤ TR) (hnw : nv < 2 ^ w)
    (hbA : A + L * m + m + 1 < 2 ^ w) (hLw : L + 1 < 2 ^ w)
    (hLB : L ≤ 2 ^ B) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A + L * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w) :
    coins.map (outMap w p (oneProgW C m nv h WA LO CP CU OUT
        ((Fintype.card (Fin nv) - 1) * L) L P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP) st
        (BaseTreeProgram.outTree mo TR)) =
      Section6Program.optLaw
        ((fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA st) (UofM wr)
          (UofM_pos hwr) hc hsurj).map (treeAlg G L T₀)) := by
  have := Section6Program.coins_prob
  have hze := hC.ze
  have hzt := hC.ze_tb
  have htb := hC.tb
  have hLs := LsOf_pos hh
  have hwr' : 0 < LsOf h * wr := mul_pos hLs hwr
  set t := (Fintype.card (Fin nv) - 1) * L with ht
  set κ : ℕ → PMF (Finset (Fin mo)) := fun b =>
    (lawAt G L (certPMF hinj hloop hsimple hV (UofM_pos hwr b)) t).bind
      (BaseFull.condTree G L hc hsurj T₀) with hκ
  have hseq := Section6One.seq_law_ae (w := w) (p := p) (chProgW C m nv h WA)
    (tailP C.ZE m nv LO CP CU OUT t L P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP) st
    (BaseTreeProgram.outTree mo TR) (decB C) (fun b => Section6Program.optLaw (κ b))
    (shift st.pos ⁻¹' {ω | allTestsR (Gs G h) ord (LsOf h * wr) (LsOf h) C.T ω = none})
    (by rw [coins_shift st.pos (measurableSet_readerNone (Gs G h) ord hwr' hLs C.T)]
        exact coins_none (Gs G h) ord hwr' hLs C.T) (by
      intro ω hω Z c' hr
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
      obtain ⟨⟨s, n⟩, hs⟩ := Option.ne_none_iff_exists'.1 hω
      obtain ⟨Z', c'', ⟨N, hN⟩, -, hU24, hfrm, hfrr⟩ :=
        chainWF (p := p) (ω := ω) G ord hh hC hL hWA hin hs
      have hr' := runS_of_exec hN
      rw [hr] at hr'
      simp only [Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨-, rfl, -⟩ := hr'
      refine Section6One.tail_law (p := p) hw hinj hloop hsimple hV hc hsurj
        (UofM_pos hwr (decB C Z)) a0 T₀
        ?_ hZE (by omega) ?_ ?_ hU24 ?_ ?_ ?_ ?_ (by omega) (by omega) hb hLO hCP hVw hO hLay h2m
        hPO hOE hET hbE hPRo hQo hCAPo hQT hnw hbA hLw hLB hB1 hBw hWS hPR hCAP hA hRO hTR
      · intro e
        have he := e.isLt
        rw [hfrm _ (by omega) (Or.inl (by omega)), hfrm _ (by omega) (Or.inl (by omega))]
        exact hin.ends e
      · intro k hk; rw [hfrr _ (by omega) (hLOa k hk)]; exact hlos k hk
      · intro k hk; rw [hfrr _ (by omega) (hCPa k hk)]; exact hcps k hk
      · intro j hj; rw [hfrm _ (by omega) (Or.inr (by omega))]; exact htab j hj
      · intro k hk; rw [hfrm _ (by omega) (Or.inr (by omega))]; exact hprs k hk
      · intro k hk; rw [hfrr _ (by omega) (hCAPa k hk)]; exact hcaps k hk
      · intro a; rw [hfrm _ (by omega) (Or.inr (by omega))]; exact hT0 a)
  have hνS : coins.map (outMap w p (chProgW C m nv h WA) st (decB C)) =
      Section6Program.optLaw (μ0W w p C m nv h WA st) :=
    νSW_eq (p := p) G ord hh hC hL hWA hin hwr
  have hfull : (fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA st) (UofM wr)
      (UofM_pos hwr) hc hsurj).map (treeAlg G L T₀) = (μ0W w p C m nv h WA st).bind κ := by
    rw [BaseFull.fullAlg_tree]
    unfold joint
    rw [PMF.bind_bind]
    congr 1
    funext b
    rw [PMF.bind_map]
    rfl
  refine Section6Program.option_measure_eq fun Tt => ?_
  rw [Section6Program.optLaw_some, hfull]
  simp only [oneProgW]
  rw [hseq, hνS, Section6Program.bind_optLaw_some]

end MainW

/-! ### The deterministic prefix after the MA ordering and the maximum spanning tree -/

section Prefix

open ExactMinCut.Section09.ProcessProgram (setL setRegs)
open ExactMinCut.Section06.Section6Raw (lhProg minProg lhR LH lhProg_triple minProg_triple
  minProg_tree lh_tables)
open ExactMinCut.Section06.Section6Complete (t0Prog TLay t0Prog_triple qv t0_mem_iff firstRep
  noFlip_lhProg noFlip_t0Prog noFlip_minProg)

variable {w : ℕ} {p : Program}

/-- The registers of the `lo`/`hi` copy pass. -/
def regsLH (m LB CG LOB HIB LO CP PT : ℕ) : List (ℕ × ℕ) :=
  [(101, m), (102, LB), (103, CG), (104, LOB), (105, HIB), (106, LO), (107, CP), (108, PT)]

/-- The registers of the stored-tree pass. -/
def regsT0 (mo PR Z SN Q m : ℕ) : List (ℕ × ℕ) :=
  [(131, mo), (132, PR), (133, Z), (134, SN), (135, Q), (138, m)]

/-- The registers of the bracket pass. -/
def regsMin (m Z CG : ℕ) : List (ℕ × ℕ) := [(121, m), (122, Z), (123, CG)]

/-- **The prefix** (after the MA ordering and the maximum spanning tree): the `lo`/`hi` and
certificate tables, the stored tree on original edges, the bracket `w = min_{T} c`, stored at `WA`;
then `main`. -/
def preProg (m LB CG LOB HIB LO CP PT mo PR Z SN Q WA : ℕ) (main : Stmt) : Stmt :=
  .seq (setL (regsLH m LB CG LOB HIB LO CP PT)) (.seq lhProg
    (.seq (setL (regsT0 mo PR Z SN Q m)) (.seq t0Prog
      (.seq (setL (regsMin m Z CG)) (.seq minProg
        (.seq (.rstore (.const WA) (.reg 23)) main))))))

lemma lhR_other {m LB CG LOB HIB LO CP PT : ℕ} {R0 : ℕ → ℝ} {M0 : ℕ → ℕ} {a : ℕ}
    (h1 : a < LOB ∨ LOB + m ≤ a) (h2 : a < HIB ∨ HIB + m ≤ a) (h3 : a < LO ∨ LO + m ≤ a)
    (h4 : a < CP ∨ CP + m ≤ a) : lhR m LB CG LOB HIB LO CP PT R0 M0 m a = R0 a := by
  unfold lhR; split_ifs <;> first | rfl | omega

/-- A deterministic `setL` stage. -/
lemma stage_setL (l : List (ℕ × ℕ)) (X : State) (hl : ∀ x ∈ l, x.2 < 2 ^ w) :
    ∃ X' c, (∀ ω, runS w p (setL l) X ω = some (.normal, X', c)) ∧ X'.mem = X.mem ∧
      X'.regs = setRegs X.regs l ∧ X'.rmem = X.rmem ∧ X'.pos = X.pos :=
  Section6Program.setL_run l X hl

/-- **The prefix's final state.** From a state holding the MA-ordering `lo` values at `LB`, the
pair-graph capacities at `CG`, the pair-order table at `PT`, the original-edge pair table at `PR`
and the 0/1 flags of a nonempty edge set `T` of the pair graph at `Z` (the outputs of `maProg` and
`msfB`), the deterministic prefix reaches, on every bit stream, a state with the `lo`/`hi` values at
`LOB`/`HIB`, the certificate tables at `LO`/`CP`, the flags of `T.image firstRep` at `Q`, and
`min_T c` at `WA`; all other listed data are unchanged. -/
theorem pre_law {nv m mo : ℕ} (G : Multigraph (Fin nv) (Fin m))
    (pair : Fin mo → Fin m) (hsurj : Function.Surjective pair)
    {LB CG LOB HIB LO CP PT PR Z SN Q WA : ℕ} {X0 : State}
    (hL : LH w m LB CG LOB HIB LO CP PT X0.mem) (hT : TLay w mo m PR Z SN Q X0.mem)
    (hWAw : WA < 2 ^ w)
    {T : Finset (Fin m)} (hTne : T.Nonempty)
    (hflag : ∀ k : Fin m, X0.mem (Z + k) = if k ∈ T then 1 else 0)
    (hcap0 : ∀ e : Fin m, X0.rmem (CG + e) = G.cap e)
    (hpr : ∀ a : Fin mo, X0.mem (PR + a) = pair a) :
    ∃ S, S.pos = X0.pos ∧
      (∀ x, (x < SN ∨ SN + m ≤ x) → (x < Q ∨ Q + mo ≤ x) → S.mem x = X0.mem x) ∧
      (∀ a : Fin mo, S.mem (Q + a) = 1 ↔ a ∈ T.image (firstRep pair hsurj)) ∧
      S.rmem WA = T.inf' hTne G.cap ∧
      (∀ a, a ≠ WA → S.rmem a = lhR m LB CG LOB HIB LO CP PT X0.rmem X0.mem m a) ∧
      ∀ {β : Type} (main : Stmt) (f : State → β),
        outMap w p (preProg m LB CG LOB HIB LO CP PT mo PR Z SN Q WA main) X0 f =
          outMap w p main S f := by
  classical
  have hw1 : 1 < 2 ^ w := hT.hw
  have wLB := hL.wLB; have wCG := hL.wCG; have wLOB := hL.wLOB; have wHIB := hL.wHIB
  have wLO := hL.wLO; have wCP := hL.wCP; have wPT := hL.wPT
  have prw := hT.prw; have zw := hT.zw; have snw := hT.snw; have qw := hT.qw
  have zsn := hT.z_sn; have zq := hT.z_q
  -- stage 1: registers of the copy pass
  have hl1 : ∀ x ∈ regsLH m LB CG LOB HIB LO CP PT, x.2 < 2 ^ w := by
    intro x hx
    simp only [regsLH, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  obtain ⟨X1, c1, hr1, hm1, hreg1, hrm1, hp1⟩ := stage_setL (p := p) _ X0 hl1
  -- stage 2: the copy pass
  obtain ⟨o2, X2, c2, ⟨ho2, hm2, hp2, -, hrm2⟩, -, hr2⟩ :=
    Section10.DepthInterface.triple_runS (p := p) noFlip_lhProg
      (triple_conseq (lhProg_triple (p := p) (ω := fun _ => false) (M0 := X1.mem) (P0 := X1.pos)
          (RR0 := X1.rregs) (R0 := X1.rmem) (by rw [hm1]; exact hL) hw1)
        (fun st hst => by
          subst hst
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, fun r _ => rfl, rfl⟩ <;>
            rw [hreg1] <;> simp [setRegs, regsLH])
        (fun _ _ h => h) le_rfl)
  subst ho2
  -- stage 3: registers of the stored-tree pass
  have hl3 : ∀ x ∈ regsT0 mo PR Z SN Q m, x.2 < 2 ^ w := by
    intro x hx
    simp only [regsT0, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  obtain ⟨X3, c3, hr3, hm3, hreg3, hrm3, hp3⟩ := stage_setL (p := p) _ X2 hl3
  have hM3 : X3.mem = X0.mem := by rw [hm3, hm2, hm1]
  -- stage 4: the stored tree on original edges
  obtain ⟨o4, X4, c4, ⟨ho4, hrm4, hp4, hfr4, hq4⟩, -, hr4⟩ :=
    Section10.DepthInterface.triple_runS (p := p) noFlip_t0Prog
      (triple_conseq (t0Prog_triple (p := p) (ω := fun _ => false) (M0 := X3.mem) (R0 := X3.rmem)
          (P0 := X3.pos) (by rw [hM3]; exact hT))
        (fun st hst => by
          subst hst
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;> rw [hreg3] <;> simp [setRegs, regsT0])
        (fun _ _ h => h) le_rfl)
  subst ho4
  -- stage 5: registers of the bracket pass
  have hl5 : ∀ x ∈ regsMin m Z CG, x.2 < 2 ^ w := by
    intro x hx
    simp only [regsMin, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp <;> omega
  obtain ⟨X5, c5, hr5, hm5, hreg5, hrm5, hp5⟩ := stage_setL (p := p) _ X4 hl5
  have hZ5 : ∀ k : Fin m, X5.mem (Z + k) = if k ∈ T then 1 else 0 := by
    intro k
    have hk := k.isLt
    rw [hm5, hfr4 _ (by omega) (by omega), hM3]; exact hflag k
  have hd1 := hL.d1
  have hCG5 : ∀ k : Fin m, X5.rmem (CG + k) = G.cap k := by
    intro k
    have hk := k.isLt
    have e1 := hd1 LOB (by simp) CG (by simp)
    have e2 := hd1 HIB (by simp) CG (by simp)
    have e3 := hd1 LO (by simp) CG (by simp)
    have e4 := hd1 CP (by simp) CG (by simp)
    rw [hrm5, hrm4, hrm3, hrm2, lhR_other (by omega) (by omega) (by omega) (by omega), hrm1]
    exact hcap0 k
  obtain ⟨k0, hk0⟩ := hTne
  have hne5 : ∃ k < m, X5.mem (Z + k) ≠ 0 :=
    ⟨k0, k0.isLt, by rw [hZ5 k0]; simp [hk0]⟩
  -- stage 6: the bracket pass
  obtain ⟨o6, X6, c6, ⟨ho6, hm6, hrm6, hp6, hex6, hle6⟩, -, hr6⟩ :=
    Section10.DepthInterface.triple_runS (p := p) noFlip_minProg
      (triple_conseq (minProg_triple (p := p) (ω := fun _ => false) (M0 := X5.mem) (R0 := X5.rmem)
          (P0 := X5.pos) hw1 zw wCG hne5)
        (fun st hst => by
          subst hst
          refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩ <;> rw [hreg5] <;> simp [setRegs, regsMin])
        (fun _ _ h => h) le_rfl)
  subst ho6
  have hw6 : X6.rregs 23 = T.inf' ⟨k0, hk0⟩ G.cap :=
    minProg_tree ⟨k0, hk0⟩ hZ5 hCG5 hex6 hle6
  -- stage 7: store the bracket at `WA`
  obtain ⟨n7, he7⟩ := ScaleChainW.run_rstore (w := w) (p := p) (ω := fun _ => false)
    (a := .const WA) (e := .reg 23) (st := X6) (x := WA) (v := X6.rregs 23)
    (by simp [Expr.eval, hWAw]) (by simp [RExpr.eval])
  have hr7 := Section10.DepthInterface.det_runS (p := p)
    (show ScaleChain.NoFlip (Stmt.rstore (.const WA) (.reg 23)) by simp [ScaleChain.NoFlip]) he7
  refine ⟨{ X6 with rmem := Function.update X6.rmem WA (X6.rregs 23), touched := X6.touch WA },
    ?_, ?_, ?_, ?_, ?_, fun main f => ?_⟩
  · simp [hp6, hp5, hp4, hp3, hp2, hp1]
  · intro x h1 h2
    show X6.mem x = X0.mem x
    rw [hm6, hm5, hfr4 x h1 h2, hM3]
  · intro a
    have ha := a.isLt
    show X6.mem (Q + a) = 1 ↔ _
    rw [hm6, hm5, hq4 a ha]
    refine t0_mem_iff pair hsurj (fun a' => by rw [hM3]; exact hpr a') (fun k => ?_) a
    rw [hM3, hflag k]; split_ifs with hk <;> simp [hk]
  · simp [hw6]
  · intro a ha
    simp only [Function.update_of_ne ha]
    rw [hrm6, hrm5, hrm4, hrm3, hrm2, hrm1, hm1]
  · simp only [preProg]
    rw [outMap_seq_det hr1, outMap_seq_det hr2, outMap_seq_det hr3, outMap_seq_det hr4,
      outMap_seq_det hr5, outMap_seq_det hr6, outMap_seq_det hr7]

end Prefix

/-! ### Section 6 from the outputs of the MA ordering and the maximum spanning tree -/

section Final

open ExactMinCut.Section06.Section6Raw (lhR LH lh_tables)
open ExactMinCut.Section06.Section6Complete (TLay firstRep)

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)
variable {mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

lemma rng {A B n k x : ℕ} (h : A + n ≤ B ∨ B + k ≤ A) (hx : x < n) :
    A + x < B ∨ B + k ≤ A + x := by omega

lemma ne_out {A W n x : ℕ} (h : W < A ∨ A + n ≤ W) (hx : x < n) : A + x ≠ W := by omega

lemma dbl_lt {e m : ℕ} (h : e < m) : e + e < m + m := by omega

lemma dbl1_lt {e m : ℕ} (h : e < m) : e + e + 1 < m + m := by omega

/-- **Section 6 as one machine program from the MA-ordering and maximum-spanning-tree outputs:
one exact law.** Start from a state `X0` holding the pair ends at `C.ZE`, the MA-ordering `lo`
values at `LB` and the pair capacities at `CG` (the outputs of `MAOrd.maProg` and the input), the
0/1 flags of the maximum spanning tree `T` of the pair graph at `Z` (the output of
`BoruvkaMSF.msfB`), the pair-order table at `PT`, the original-edge pair table at `PR` and the
original capacities at `CAP`, and the real constant `1` at `C.ONEA`. The program
`preProg … (oneProgW …)` (the copy pass, the stored tree on original edges, the bracket
`w = min_T c`, the division-free scale selection, the forest stage) returns each tree with
**exactly** the probability of `fullAlg`'s returned tree, with the stored tree
`T.image firstRep`, the bracket `min_T c`, and the machine's scale law `μ0W` from the state `S`
after the deterministic prefix. -/
theorem sec6Final_law {C : CPar} {h WA : ℕ} (hh : 1 ≤ h)
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hWL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    (hw : 2 ≤ w) (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) (hV : 1 < Fintype.card (Fin nv)) (L : ℕ)
    (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (hGpos : ∀ e, 0 < G.cap e)
    {T : Finset (Fin m)} (hTne : T.Nonempty)
    {LB CG LO CP CU OUT P ZU A TU PT Ev Q TR B RO WS PR CAP Z SN : ℕ} (a0 : Fin mo)
    {X0 : State}
    -- the inputs and the outputs of `maProg` and `msfB`
    (hends : ∀ e : Fin m, X0.mem (C.ZE + (e + e)) = (G.ends e).1 ∧
      X0.mem (C.ZE + (e + e) + 1) = (G.ends e).2)
    (hlo0 : ∀ e : Fin m, X0.rmem (LB + e) = Section06.lo G ord e)
    (hcap0 : ∀ e : Fin m, X0.rmem (CG + e) = G.cap e)
    (hflag : ∀ k : Fin m, X0.mem (Z + k) = if k ∈ T then 1 else 0)
    (htab : BaseProgram.Tab PT m X0.mem)
    (hpr : ∀ a : Fin mo, X0.mem (PR + a) = pair a)
    (hcaps : ∀ k (h : k < mo), X0.rmem (CAP + k) = c ⟨k, h⟩)
    (hone : X0.rmem C.ONEA = 1)
    -- the prefix's layout
    (hLH : LH w m LB CG C.LOB C.HIB LO CP PT X0.mem) (hTL : TLay w mo m PR Z SN Q X0.mem)
    (hZEsn : C.ZE + (m + m) ≤ SN ∨ SN + m ≤ C.ZE) (hZEq : C.ZE + (m + m) ≤ Q ∨ Q + mo ≤ C.ZE)
    (hPTsn : PT + m ≤ SN ∨ SN + m ≤ PT) (hPTq : PT + m ≤ Q ∨ Q + mo ≤ PT)
    (hWAlo : WA < LO ∨ LO + m ≤ WA) (hWAcp : WA < CP ∨ CP + m ≤ WA)
    (hWA1 : WA ≠ C.ONEA) (hWAcap : WA < CAP ∨ CAP + mo ≤ WA)
    (h1lo : C.ONEA < LO ∨ LO + m ≤ C.ONEA) (h1cp : C.ONEA < CP ∨ CP + m ≤ C.ONEA)
    (hCAPlo : CAP + mo ≤ C.LOB ∨ C.LOB + m ≤ CAP) (hCAPhi : CAP + mo ≤ C.HIB ∨ C.HIB + m ≤ CAP)
    (hCAPl : CAP + mo ≤ LO ∨ LO + m ≤ CAP) (hCAPc : CAP + mo ≤ CP ∨ CP + m ≤ CAP)
    -- the forest stage's layout
    (hLOh : 2 ^ w₀ ≤ LO) (hCPh : 2 ^ w₀ ≤ CP) (hPTh : C.TB + (C.T + 1) ≤ PT)
    (hPRh : C.TB + (C.T + 1) ≤ PR) (hCAPh : 2 ^ w₀ ≤ CAP) (hQh : C.TB + (C.T + 1) ≤ Q)
    (hZE : m + m ≤ C.ZE)
    (hb : CU + Fintype.card (Fin m) + 1 < 2 ^ w) (hLO : LO + Fintype.card (Fin m) ≤ CU)
    (hCP : CP + Fintype.card (Fin m) ≤ CU) (hVw : Fintype.card (Fin nv) < 2 ^ w)
    (hO : OUT + (Fintype.card (Fin nv) - 1) * L < 2 ^ w)
    (hLay : Section08.UnionFind.LayoutU w nv m L P ZU A TU) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + (Fintype.card (Fin nv) - 1) * L ≤ Ev)
    (hET : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) ≤ TU)
    (hbE : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) + 2 < 2 ^ w)
    (hPRo : PR + mo ≤ OUT) (hQo : Q + mo ≤ OUT) (hCAPo : CAP + mo ≤ CU)
    (hQT : Q + mo ≤ TR) (hnw : nv < 2 ^ w)
    (hbA : A + L * m + m + 1 < 2 ^ w) (hLw : L + 1 < 2 ^ w)
    (hLB : L ≤ 2 ^ B) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A + L * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w) :
    ∃ S, WIn G ord C WA (T.inf' hTne G.cap) S ∧
      coins.map (outMap w p (preProg m LB CG C.LOB C.HIB LO CP PT mo PR Z SN Q WA
          (oneProgW C m nv h WA LO CP CU OUT ((Fintype.card (Fin nv) - 1) * L) L P ZU A TU PT Ev
            mo a0 Q TR B RO WS PR CAP)) X0 (BaseTreeProgram.outTree mo TR)) =
        Section6Program.optLaw
          ((fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA S) (UofM (T.inf' hTne G.cap))
            (UofM_pos ((Finset.lt_inf'_iff _).2 fun e _ => hGpos e)) hc hsurj).map
            (treeAlg G L (T.image (firstRep pair hsurj)))) := by
  have hwr : 0 < T.inf' hTne G.cap := (Finset.lt_inf'_iff _).2 fun e _ => hGpos e
  obtain ⟨S, -, hfrS, hqS, hwaS, hrmS, hlaw⟩ :=
    pre_law (p := p) G pair hsurj hLH hTL hWL.wa_w hTne hflag hcap0 hpr
  obtain ⟨tLOB, tHIB, tLO, tCP⟩ := lh_tables G ord hLH hlo0 hcap0 htab
  have wlo := hWL.wa_lo; have whi := hWL.wa_hi; have olo := hWL.one_lo; have ohi := hWL.one_hi
  have d3 := hLH.d3; have d4 := hLH.d4; have d5 := hLH.d5; have d6 := hLH.d6
  have prsn := hTL.pr_sn; have prq := hTL.pr_q
  have hin : WIn G ord C WA (T.inf' hTne G.cap) S := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, ?_, hwaS⟩
    · have he := e.isLt
      have h1 := hfrS (C.ZE + (e + e)) (rng hZEsn (dbl_lt he)) (rng hZEq (dbl_lt he))
      have h2 := hfrS (C.ZE + (e + e + 1)) (rng hZEsn (dbl1_lt he)) (rng hZEq (dbl1_lt he))
      rw [← Nat.add_assoc] at h2
      rw [h1, h2]
      exact hends e
    · rw [hrmS (C.LOB + e) (ne_out wlo e.isLt)]; exact tLOB e
    · rw [hrmS (C.HIB + e) (ne_out whi e.isLt)]; exact tHIB e
    · rw [hrmS C.ONEA hWA1.symm, lhR_other (a := C.ONEA) olo ohi h1lo h1cp]
      exact hone
  refine ⟨S, hin, ?_⟩
  rw [hlaw]
  exact sec6W_law (p := p) G ord hh hC hWL hWA hin hwr hw hinj hloop hsimple hV L hc hsurj a0
    (T.image (firstRep pair hsurj))
    (fun k hk => by rw [hrmS (LO + k) (ne_out hWAlo hk)]; exact tLO k hk) hLOh
    (fun k hk => ⟨rng d3.symm hk, rng d5.symm hk⟩)
    (fun k hk => by rw [hrmS (CP + k) (ne_out hWAcp hk)]; exact tCP k hk) hCPh
    (fun k hk => ⟨rng d4.symm hk, rng d6.symm hk⟩)
    (fun j hj => by rw [hfrS (PT + j) (rng hPTsn hj) (rng hPTq hj)]; exact htab j hj) hPTh
    (fun k hk => by rw [hfrS (PR + k) (rng prsn hk) (rng prq hk)]; exact hpr ⟨k, hk⟩) hPRh
    (fun k hk => by
      rw [hrmS (CAP + k) (ne_out hWAcap hk),
        lhR_other (a := CAP + k) (rng hCAPlo hk) (rng hCAPhi hk) (rng hCAPl hk) (rng hCAPc hk)]
      exact hcaps k hk) hCAPh
    (fun k hk => ⟨rng hCAPlo hk, rng hCAPhi hk⟩)
    hqS hQh hZE hb hLO hCP hVw hO hLay h2m hPO hOE hET hbE hPRo hQo hCAPo hQT hnw hbA hLw hLB
    hB1 hBw hWS hPR hCAP hA hRO hTR

end Final

end

end ExactMinCut.Section06.Section6Final

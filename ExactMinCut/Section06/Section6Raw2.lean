import Mathlib
import ExactMinCut.Section06.Section6Final
import ExactMinCut.Model.Programs.BoruvkaMSF

namespace ExactMinCut.Section06.Section6Raw2

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs ExactMinCut.Model.Programs.Boruvka

lemma noFlip_cc : ScaleChain.NoFlip CCLin.componentsLin := by
  simp [ScaleChain.NoFlip, CCLin.componentsLin, CCLin.setup, CCLin.initLoopL, CCLin.initBody,
    CCLin.buildLoop, CCLin.buildBody, CCLin.dfsLoop, CCLin.dfsBody, CCLin.busyS, CCLin.idleS,
    CCLin.scanS, CCLin.popS, CCLin.pushS, CCLin.openS]

lemma noFlip_boruvkaStep : ScaleChain.NoFlip boruvkaStep := by
  have h := noFlip_cc
  simp only [boruvkaStep, zeroJ, Boruvka.initLoop, Boruvka.initBody, incJ, selLoop, selBody, updS,
    hLoop, hBody, callCC, cLoop, cBody, ScaleChain.NoFlip] at h ⊢
  simp [h]

lemma noFlip_msfB : ScaleChain.NoFlip BoruvkaMSF.msfB := by
  have h := noFlip_boruvkaStep
  simp only [BoruvkaMSF.msfB, BoruvkaMSF.zeroBody, BoruvkaMSF.roundBody, BoruvkaMSF.flagPass,
    BoruvkaMSF.flagBody, BoruvkaMSF.flagSet, BoruvkaMSF.inc31, BoruvkaMSF.copyPass,
    BoruvkaMSF.copyBody, ScaleChain.NoFlip] at h ⊢
  simp [h]

lemma below_msfB : Below (· = 9) BoruvkaMSF.msfB := by
  have h := BoruvkaMSF.boruvkaStep_below
  simp only [BoruvkaMSF.msfB, BoruvkaMSF.zeroBody, BoruvkaMSF.roundBody, BoruvkaMSF.flagPass,
    BoruvkaMSF.flagBody, BoruvkaMSF.flagSet, BoruvkaMSF.inc31, BoruvkaMSF.copyPass,
    BoruvkaMSF.copyBody, BoruvkaMSF.ad, Below, SafeA] at h ⊢
  simp [h]

lemma noRStores_msfB : ¬ BoruvkaMSF.msfB.RStores := by
  have h := Frames.boruvkaStep_no_rstore
  simp only [BoruvkaMSF.msfB, BoruvkaMSF.zeroBody, BoruvkaMSF.roundBody, BoruvkaMSF.flagPass,
    BoruvkaMSF.flagBody, BoruvkaMSF.flagSet, BoruvkaMSF.inc31, BoruvkaMSF.copyPass,
    BoruvkaMSF.copyBody, Stmt.RStores] at h ⊢
  simp [h]

lemma maProg_frames : Below (fun _ => False) MAOrd.maProg ∧ ScaleChain.RSafe (fun _ => False) MAOrd.maProg := by
  simp [Below, SafeA, ScaleChain.RSafe, MAOrd.maProg, MAOrd.initLoop, MAOrd.initBody, MAOrd.roundLoop,
    MAOrd.roundBody, MAOrd.scanInit, MAOrd.scanLoop, MAOrd.scanBody, MAOrd.scanTest, MAOrd.mark,
    MAOrd.edgeLoop, MAOrd.edgeBody, MAOrd.updEnd, MAOrd.setB, MAOrd.incr, MAOrd.at_]


open ExactMinCut.Section10.DepthRun

section Stages

variable {w : ℕ} {p : Program}

/-- Deterministic sequential composition of `runS` facts. -/
lemma runS_seq_det {s t : Stmt} {X X1 X2 : State} {c1 c2 : ℕ}
    (h1 : ∀ ω, runS w p s X ω = some (.normal, X1, c1))
    (h2 : ∀ ω, runS w p t X1 ω = some (.normal, X2, c2)) :
    ∀ ω, runS w p (.seq s t) X ω = some (.normal, X2, c1 + c2 + 1) := by
  intro ω
  rw [runS_seq_normal (h1 ω), h2 ω]
  rfl

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- **The MA-ordering stage.** `maProg` run at a smaller word size `w₂` and widened: it halts
deterministically with the invariant `RInv`, and word and real memory at addresses `≥ 2^{w₂}` are
unchanged. -/
theorem maStage {w₂ : ℕ} (hle : w₂ ≤ w) (L : MAOrd.Lay) (hok : L.ok n m w₂) (X : State)
    (hR : MAOrd.Regs (n := n) (m := m) L X) (hD : MAOrd.Data G X) :
    ∃ X' c, (∀ ω, runS w p MAOrd.maProg X ω = some (.normal, X', c)) ∧
      MAOrd.RInv G L n X' ∧ (∀ a, 2 ^ w₂ ≤ a → X'.mem a = X.mem a) ∧
      (∀ a, 2 ^ w₂ ≤ a → X'.rmem a = X.rmem a) := by
  obtain ⟨N, o, X', c, he, ⟨rfl, hI⟩, -⟩ :=
    MAOrd.maProg_triple (w := w₂) (p := p) (ω := fun _ => false) G L hok X ⟨hR, hD⟩
  refine ⟨X', c, Section10.DepthInterface.det_runS Section6Complete.noFlip_maProg
    (exec_widen hle N _ _ _ he), hI, ?_, ?_⟩
  · exact (below_frame (fun _ => False) N _ X _ X' c he maProg_frames.1 (by simp)).2
  · exact ScaleChain.rbelow_frame (fun _ => False) N _ X _ X' c he maProg_frames.1
      maProg_frames.2 (by simp)

/-- **The maximum-spanning-tree stage.** `msfB` run at a smaller word size `w₁` and widened: it
halts deterministically with the flags of `T`; word memory at addresses `≥ 2^{w₁}` and all real
memory are unchanged. -/
theorem msfStage {wB w₁ Bc Bb Co A Z : ℕ} (hle : w₁ ≤ w) (hL : BoruvkaMSF.MLay wB w₁ n m Bc Bb Co A Z)
    {R : ℕ → ℝ} {T : Finset (Fin m)}
    (hT : G.IsMaxSTOn Finset.univ (W R) T)
    (hw : Set.InjOn (W R) ((Finset.univ : Finset (Fin m)) : Set (Fin m))) (X : State)
    (hB : Base n m Bc Bb Co A X) (h32 : X.regs 32 = Z) (h9 : X.regs 9 = 0)
    (hin : ∀ j : Fin m, X.mem (A + 2 * j) = (G.ends j).1 ∧ X.mem (A + 2 * j + 1) = (G.ends j).2)
    (hR : ∀ j : Fin m, X.rmem j = R j) :
    ∃ X' c, (∀ ω, runS w p BoruvkaMSF.msfB X ω = some (.normal, X', c)) ∧
      (∀ k : Fin m, X'.mem (Z + k) = if k ∈ T then 1 else 0) ∧
      (∀ a, 2 ^ w₁ ≤ a → X'.mem a = X.mem a) ∧ X'.rmem = X.rmem := by
  obtain ⟨N, o, X', c, he, ⟨rfl, hF⟩, -⟩ :=
    BoruvkaMSF.msfB_triple (w := w₁) (p := p) (ω := fun _ => false) (G := G) hL hT hw X
      ⟨hB, h32, hin, hR⟩
  refine ⟨X', c, Section10.DepthInterface.det_runS noFlip_msfB (exec_widen hle N _ _ _ he), hF,
    ?_, rmem_frame N _ X _ X' c he noRStores_msfB⟩
  exact (below_frame (· = 9) N _ X _ X' c he below_msfB
    (by rintro r rfl; rw [h9]; exact Nat.two_pow_pos _)).2

end Stages

/-! ### The prefix: MA ordering and maximum spanning tree from the raw graph -/

section Prefix

open ExactMinCut.Section09.ProcessProgram (setL setRegs)
open ExactMinCut.Section10.DepthInterface (copyStage copyStage_run)

/-- The registers of `maProg`. -/
def regsMA (n m : ℕ) (L : MAOrd.Lay) : List (ℕ × ℕ) :=
  [(0, n), (1, m), (10, L.VB), (11, L.OB), (12, L.KB), (13, L.AB), (14, L.LB)]

/-- The registers of `msfB` (and register `9 = 0` for its frame). -/
def regsB (n m Bc Bb Co A Z : ℕ) : List (ℕ × ℕ) :=
  [(20, n), (21, m), (22, Bc), (23, Bb), (24, Co), (25, A), (32, Z), (9, 0)]

/-- **The raw prefix.** Copy the pair ends from the master copy at `ZE` to address `0`, run the
MA ordering, copy the ends to `A`, run the iterated-Borůvka maximum spanning tree. -/
def pre0 (n m ZE A Bc Bb Co Z : ℕ) (L : MAOrd.Lay) : Stmt :=
  .seq (copyStage (2 * m) ZE 0) (.seq (setL (regsMA n m L)) (.seq MAOrd.maProg
    (.seq (copyStage (2 * m) 0 A) (.seq (setL (regsB n m Bc Bb Co A Z)) BoruvkaMSF.msfB))))

lemma noFlip_pre0 (n m ZE A Bc Bb Co Z : ℕ) (L : MAOrd.Lay) :
    ScaleChain.NoFlip (pre0 n m ZE A Bc Bb Co Z L) := by
  have h1 := Section10.DepthInterface.copyStage_noFlip (2 * m) ZE 0
  have h2 := Section10.DepthInterface.copyStage_noFlip (2 * m) 0 A
  have hs : ∀ l, ScaleChain.NoFlip (setL l) := by
    intro l; induction l with
    | nil => simp [setL, ScaleChain.NoFlip]
    | cons x l ih => obtain ⟨r, c⟩ := x; exact ⟨trivial, ih⟩
  exact ⟨h1, hs _, Section6Complete.noFlip_maProg, h2, hs _, noFlip_msfB⟩

variable {w : ℕ} {p : Program} {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- The weight function read by `msfB`: the capacities at real addresses `0, …, m−1`. -/
def capR (G : Multigraph (Fin n) (Fin m)) (j : ℕ) : ℝ := if h : j < m then G.cap ⟨j, h⟩ else 0

lemma W_capR : (W (m := m) (capR G)) = G.cap := by
  funext j; simp [W, capR, j.isLt]

/-- **The raw prefix runs deterministically.** From a state holding the pair ends at `ZE` (above
`2^{w₁}`) and the capacities at real addresses `0, …, m−1`, the prefix halts on every bit stream in
a state `X0` with: the machine's MA order `ord` (injective, values `< n`, an MA order) and its
certificate values `lo` at `L.LB`; the capacities still at `0, …, m−1`; the flags of the maximum
spanning tree `T` at `Z`; word memory `≥ 2^{w₁}` and real memory `≥ 2^{w₂}` unchanged. -/
theorem prefix_run {wB w₁ w₂ : ℕ} (h21 : w₂ ≤ w₁) (h1w : w₁ ≤ w) (L : MAOrd.Lay)
    (hok : L.ok n m w₂) {ZE A Bc Bb Co Z : ℕ} (hML : BoruvkaMSF.MLay wB w₁ n m Bc Bb Co A Z)
    (hZE : 2 ^ w₁ ≤ ZE) (hZEw : ZE + 2 * m < 2 ^ w)
    (hlMA : ∀ x ∈ regsMA n m L, x.2 < 2 ^ w) (hlB : ∀ x ∈ regsB n m Bc Bb Co A Z, x.2 < 2 ^ w)
    {T : Finset (Fin m)} (hT : G.IsMaxSTOn Finset.univ G.cap T)
    (hinjc : Function.Injective G.cap) (Y0 : State)
    (hends : ∀ e : Fin m, Y0.mem (ZE + (e + e)) = (G.ends e).1 ∧
      Y0.mem (ZE + (e + e) + 1) = (G.ends e).2)
    (hcap : ∀ e : Fin m, Y0.rmem e = G.cap e) :
    ∃ X0 c, (∀ ω, runS w p (pre0 n m ZE A Bc Bb Co Z L) Y0 ω = some (.normal, X0, c)) ∧
      (∃ ord : Fin n → ℕ, Function.Injective ord ∧ (∀ v, ord v < n) ∧ MAOrder G ord ∧
        (Simple G → ∀ e : Fin m, (G.ends e).1 ≠ (G.ends e).2 →
          X0.rmem (L.LB + e) = Section06.lo G ord e)) ∧
      (∀ e : Fin m, X0.rmem e = G.cap e) ∧
      (∀ k : Fin m, X0.mem (Z + k) = if k ∈ T then 1 else 0) ∧
      (∀ a, 2 ^ w₁ ≤ a → X0.mem a = Y0.mem a) ∧
      (∀ a, 2 ^ w₂ ≤ a → X0.rmem a = Y0.rmem a) := by
  have p21 : 2 ^ w₂ ≤ 2 ^ w₁ := Nat.pow_le_pow_right (by norm_num) h21
  have p1w : 2 ^ w₁ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h1w
  have hA4 := hML.lay.hA; have hABb := hML.lay.hBb; have hCo := hML.lay.hCo
  have hBc := hML.lay.hBc; have hWB := hML.lay.hW; have hZB := hML.hZ; have hZ1 := hML.hW
  have pB1 : 2 ^ wB ≤ 2 ^ w₁ := Nat.pow_le_pow_right (by norm_num) hML.hle
  have hw1 : 1 < 2 ^ w := by omega
  -- (1) copy the ends to address 0
  obtain ⟨X1, c1, run1, cp1, fr1, -, rm1, -⟩ :=
    copyStage_run (w := w) (p := p) (N := 2 * m) (Q := ZE) (D := 0) hw1 (by omega) (by omega)
      (by omega) Y0
  -- (2) the MA registers
  obtain ⟨X2, c2, run2, mem2, regs2, rm2, -⟩ :=
    Section6Final.stage_setL (w := w) (p := p) (regsMA n m L) X1 hlMA
  -- (3) the MA ordering
  have hR2 : MAOrd.Regs (n := n) (m := m) L X2 := by
    simp [MAOrd.Regs, regs2, setRegs, regsMA]
  have hD2 : MAOrd.Data G X2 := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have hj := j.isLt
      have e1 := cp1 (2 * j) (by omega)
      have e2 := cp1 (2 * j + 1) (by omega)
      rw [mem2]
      have ee : (j : ℕ) + j = 2 * j := by ring
      rw [zero_add] at e1 e2
      refine ⟨by rw [e1, ← ee]; exact (hends j).1, by rw [e2, ← ee]; exact (hends j).2⟩
    · rw [rm2, rm1]; exact hcap j
  obtain ⟨X3, c3, run3, hI, fr3, rfr3⟩ := maStage (w := w) (p := p) G (h21.trans h1w) L hok X2 hR2 hD2
  have hD3 : MAOrd.Data G X3 := hI.2.2.2.1
  -- (4) copy the ends to `A`
  obtain ⟨X4, c4, run4, cp4, fr4, -, rm4, -⟩ :=
    copyStage_run (w := w) (p := p) (N := 2 * m) (Q := 0) (D := A) hw1 (by omega) (by omega)
      (by omega) X3
  -- (5) the Borůvka registers
  obtain ⟨X5, c5, run5, mem5, regs5, rm5, -⟩ :=
    Section6Final.stage_setL (w := w) (p := p) (regsB n m Bc Bb Co A Z) X4 hlB
  have r5 : ∀ r v, (r, v) ∈ regsB n m Bc Bb Co A Z → X5.regs r = v := by
    intro r v hrv
    simp [regs5, setRegs, regsB, Function.update_apply] at hrv ⊢
    rcases hrv with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> simp
  have hB5 : Base n m Bc Bb Co A X5 :=
    ⟨r5 20 n (by simp [regsB]), r5 21 m (by simp [regsB]), r5 22 Bc (by simp [regsB]),
      r5 23 Bb (by simp [regsB]), r5 24 Co (by simp [regsB]), r5 25 A (by simp [regsB])⟩
  have hin5 : ∀ j : Fin m, X5.mem (A + 2 * j) = (G.ends j).1 ∧
      X5.mem (A + 2 * j + 1) = (G.ends j).2 := by
    intro j
    have hj := j.isLt
    rw [mem5, cp4 (2 * j) (by omega), Nat.add_assoc, cp4 (2 * j + 1) (by omega), zero_add,
      zero_add]
    exact hD3.1 j
  have hR5 : ∀ j : Fin m, X5.rmem j = capR G j := by
    intro j; rw [rm5, rm4]; simp [capR, j.isLt]; exact hD3.2 j
  have hT' : G.IsMaxSTOn Finset.univ (W (capR G)) T := by rw [W_capR]; exact hT
  have hw' : Set.InjOn (W (m := m) (capR G)) ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
    rw [W_capR]; exact hinjc.injOn
  -- (6) the maximum spanning tree
  obtain ⟨X6, c6, run6, hflag, fr6, rm6⟩ := msfStage (w := w) (p := p) G h1w hML hT' hw' X5 hB5
    (r5 32 Z (by simp [regsB])) (r5 9 0 (by simp [regsB])) hin5 hR5
  -- composition
  have run := runS_seq_det run1 (runS_seq_det run2 (runS_seq_det run3 (runS_seq_det run4
    (runS_seq_det run5 run6))))
  obtain ⟨hinj, hlt, hMA, -, hlo⟩ := MAOrd.rinv_final G L hI
  refine ⟨X6, _, run, ⟨MAOrd.ordOf L X3, hinj, hlt, hMA, fun hs e he => ?_⟩, fun e => ?_,
    hflag, fun a ha => ?_, fun a ha => ?_⟩
  · rw [rm6, rm5, rm4]; exact hlo hs e he
  · rw [rm6, rm5, rm4]; exact hD3.2 e
  · rw [fr6 a ha, mem5, fr4 a (Or.inr (by omega)), fr3 a (by omega), mem2,
      fr1 a (Or.inr (by omega))]
  · rw [rm6, rm5, rm4, rfr3 a ha, rm2, rm1]

end Prefix

/-! ### Transfer of the layout predicates -/

lemma lh_congr {w m LB CG LOB HIB LO CP PT : ℕ} {M M' : ℕ → ℕ}
    (h : Section6Raw.LH w m LB CG LOB HIB LO CP PT M) (hM : ∀ k < m, M' (PT + k) = M (PT + k)) :
    Section6Raw.LH w m LB CG LOB HIB LO CP PT M' :=
  { h with tab := fun k hk => by rw [hM k hk]; exact h.tab k hk }

lemma tlay_congr {w mo m PR Z SN Q : ℕ} {M M' : ℕ → ℕ}
    (h : Section6Complete.TLay w mo m PR Z SN Q M) (hM : ∀ a < mo, M' (PR + a) = M (PR + a)) :
    Section6Complete.TLay w mo m PR Z SN Q M' :=
  { h with pr_lt := fun a ha => by rw [hM a ha]; exact h.pr_lt a ha }

/-! ### Section 6 as one machine program from the raw aggregated graph -/

section Main

open MeasureTheory Finset ExactMinCut.Section06
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Probability ExactMinCut.Section06.ScaleProg ExactMinCut.Section06.ScaleChain
open ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section04 ExactMinCut.Section05
open ExactMinCut.Section06.ScaleChainW ExactMinCut.Section06.Section6Final
open ExactMinCut.Section06.Section6Full (decB UofM UofM_pos)
open ExactMinCut.Section06.Section6Complete (firstRep TLay)
open Classical

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m))
variable {mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

/-- **Section 6 as one machine program from the raw aggregated graph: one exact law.**
Start from a state `Y0` holding only the raw data: the pair ends at `C.ZE`, the pair capacities at
real addresses `0, …, m−1`, the pair-order table at `PT`, the original-edge pair table at `PR`, the
original capacities at `CAP` and the real constant `1` at `C.ONEA`. The program runs the MA
ordering (`maProg`), the iterated-Borůvka maximum spanning tree (`msfB`, distinct capacities), the
copy and bracket prefix, the division-free scale selection and the forest stage. Its output tree
law is **exactly** that of `fullAlg` with the machine's MA order `ord`, the stored tree
`T.image firstRep` of the maximum spanning tree `T`, the bracket `min_T c` and the machine's scale
law `μ0W`. -/
theorem sec6Raw2_law {C : CPar} {h WA : ℕ} (hh : 1 ≤ h) {wB w₁ w₂ : ℕ} (h21 : w₂ ≤ w₁)
    (h1w : w₁ ≤ w) (La : MAOrd.Lay) (hok : La.ok nv m w₂) {A Bc Bb Co : ℕ}
    (hC : CLay w w₀ C m nv (nDraw (LsOf h))) (hWL : WLay w C m h WA) (hWA : 2 ^ w₀ ≤ WA)
    (hw : 2 ≤ w) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) (hV : 1 < Fintype.card (Fin nv)) (L : ℕ)
    (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (hGpos : ∀ e, 0 < G.cap e)
    (hinjc : Function.Injective G.cap)
    {T : Finset (Fin m)} (hT : G.IsMaxSTOn univ G.cap T) (hTne : T.Nonempty)
    {LO CP CU OUT P ZU A' TU PT Ev Q TR B RO WS PR CAP Z SN : ℕ} (a0 : Fin mo)
    (hML : BoruvkaMSF.MLay wB w₁ nv m Bc Bb Co A Z)
    (hlMA : ∀ x ∈ regsMA nv m La, x.2 < 2 ^ w) (hlB : ∀ x ∈ regsB nv m Bc Bb Co A Z, x.2 < 2 ^ w)
    {Y0 : State}
    -- the raw inputs
    (hends : ∀ e : Fin m, Y0.mem (C.ZE + (e + e)) = (G.ends e).1 ∧
      Y0.mem (C.ZE + (e + e) + 1) = (G.ends e).2)
    (hcap0 : ∀ e : Fin m, Y0.rmem e = G.cap e)
    (htab : BaseProgram.Tab PT m Y0.mem)
    (hpr : ∀ a : Fin mo, Y0.mem (PR + a) = pair a)
    (hcaps : ∀ k (h : k < mo), Y0.rmem (CAP + k) = c ⟨k, h⟩)
    (hone : Y0.rmem C.ONEA = 1)
    -- the raw data lies above the prefix's working areas
    (hZEh : 2 ^ w₁ ≤ C.ZE) (hZEw : C.ZE + 2 * m < 2 ^ w) (hPTh1 : 2 ^ w₁ ≤ PT)
    (hPRh1 : 2 ^ w₁ ≤ PR) (hCAPh2 : 2 ^ w₂ ≤ CAP) (hONEh : 2 ^ w₂ ≤ C.ONEA)
    -- the prefix's layout
    (hLH : Section6Raw.LH w m La.LB 0 C.LOB C.HIB LO CP PT Y0.mem)
    (hTL : TLay w mo m PR Z SN Q Y0.mem)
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
    (hLay : Section08.UnionFind.LayoutU w nv m L P ZU A' TU) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + (Fintype.card (Fin nv) - 1) * L ≤ Ev)
    (hET : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) ≤ TU)
    (hbE : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) + 2 < 2 ^ w)
    (hPRo : PR + mo ≤ OUT) (hQo : Q + mo ≤ OUT) (hCAPo : CAP + mo ≤ CU)
    (hQT : Q + mo ≤ TR) (hnw : nv < 2 ^ w)
    (hbA : A' + L * m + m + 1 < 2 ^ w) (hLw : L + 1 < 2 ^ w)
    (hLB : L ≤ 2 ^ B) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A' + L * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w) :
    ∃ ord : Fin nv → ℕ, ∃ hinj : Function.Injective ord, MAOrder G ord ∧
      ∃ S, WIn G ord C WA (T.inf' hTne G.cap) S ∧
      coins.map (outMap w p (.seq (pre0 nv m C.ZE A Bc Bb Co Z La)
          (preProg m La.LB 0 C.LOB C.HIB LO CP PT mo PR Z SN Q WA
            (oneProgW C m nv h WA LO CP CU OUT ((Fintype.card (Fin nv) - 1) * L) L P ZU A' TU PT Ev
              mo a0 Q TR B RO WS PR CAP))) Y0 (BaseTreeProgram.outTree mo TR)) =
        Section6Program.optLaw
          ((fullAlg G L hinj hloop hsimple hV (μ0W w p C m nv h WA S) (UofM (T.inf' hTne G.cap))
            (UofM_pos ((Finset.lt_inf'_iff _).2 fun e _ => hGpos e)) hc hsurj).map
            (treeAlg G L (T.image (firstRep pair hsurj)))) := by
  obtain ⟨X0, c0, run, ⟨ord, hinj, -, hMA, hlo⟩, hcapX, hflag, frm, frr⟩ :=
    prefix_run (w := w) (p := p) G h21 h1w La hok hML hZEh hZEw hlMA hlB hT hinjc Y0 hends hcap0
  have p21 : 2 ^ w₂ ≤ 2 ^ w₁ := Nat.pow_le_pow_right (by norm_num) h21
  have hends0 : ∀ e : Fin m, X0.mem (C.ZE + (e + e)) = (G.ends e).1 ∧
      X0.mem (C.ZE + (e + e) + 1) = (G.ends e).2 := fun e => by
    rw [frm _ (by omega), frm _ (by omega)]; exact hends e
  have hlo0 : ∀ e : Fin m, X0.rmem (La.LB + e) = Section06.lo G ord e :=
    fun e => hlo hsimple e (hloop e)
  have hcap0' : ∀ e : Fin m, X0.rmem (0 + e) = G.cap e := fun e => by
    rw [zero_add]; exact hcapX e
  have htab' : BaseProgram.Tab PT m X0.mem := fun j hj => by
    rw [frm (PT + j) (by omega)]; exact htab j hj
  have hpr' : ∀ a : Fin mo, X0.mem (PR + a) = pair a := fun a => by
    rw [frm (PR + a) (by omega)]; exact hpr a
  have hcaps' : ∀ k (h : k < mo), X0.rmem (CAP + k) = c ⟨k, h⟩ := fun k hk => by
    rw [frr (CAP + k) (by omega)]; exact hcaps k hk
  have hone' : X0.rmem C.ONEA = 1 := by rw [frr _ hONEh]; exact hone
  have hLH' := lh_congr hLH (M' := X0.mem) (fun k _ => frm (PT + k) (by omega))
  have hTL' := tlay_congr hTL (M' := X0.mem) (fun a _ => frm (PR + a) (by omega))
  obtain ⟨S, hin, hlaw⟩ := sec6Final_law (p := p) G ord hh hC hWL hWA hw hinj hloop hsimple hV L
    hc hsurj hGpos hTne a0 hends0 hlo0 hcap0' hflag htab' hpr' hcaps' hone' hLH' hTL' hZEsn hZEq
    hPTsn hPTq hWAlo hWAcp hWA1 hWAcap h1lo h1cp hCAPlo hCAPhi hCAPl hCAPc hLOh hCPh hPTh hPRh
    hCAPh hQh hZE hb hLO hCP hVw hO hLay h2m hPO hOE hET hbE hPRo hQo hCAPo hQT hnw hbA hLw hLB
    hB1 hBw hWS hPR hCAP hA hRO hTR
  refine ⟨ord, hinj, hMA, S, hin, ?_⟩
  rw [Section6Raw.prefix_law run]
  exact hlaw

end Main

end ExactMinCut.Section06.Section6Raw2

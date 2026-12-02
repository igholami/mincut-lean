import Mathlib
import ExactMinCut.Section10.LevelForest

/-!
# One full level of the recursion on the machine, with the selected forest

Paper reference: §10.1 (one recursive step), §8.2–§8.3 (the process) and Lemma 8.4.

`LevelContract.levelFullProg` outputs the quotient by the selected forest but not the forest;
`LevelForest.recAll` outputs the forest but is a self-contained replay. This file builds **one**
program in which the recording run *replaces* the plain union–find run:

`levelAll = uniProg; slotsProg; setL; genProg; r22 := r60; r23 := REC; recAll; rootsProg;
contractProg`

* `levelAll_run` — per bit stream: if the index reader stops with `i` and the slot reader with
  counts `hs` (`nb + 2 < 2^w`) and the events fit below the record region, the program halts with
  the index `i < K` in register `60`, **record flags `REC + f` equal to `selF G S hs M i`**, and
  `LevelOut` (normalised labels whose fibres are the components of `selF`, and the quotient edge
  array).
* `levelAll_law` — law transfer: the joint law of `(i, hs)` is `levelLaw` (uniform index × slot
  law), with the same two-sided bound and the same `Bad` event as `level_law`; the error terms are
  those already bounded there and in `procUF_law_full` (`notFits_le`, with the record region `REC`
  as the event-region bound).
-/

namespace ExactMinCut.Section10.LevelFull

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.RunProgram ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.LevelContract
  ExactMinCut.Section10.LevelForest ExactMinCut.Section05
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-- **One full level**: index, counts, parameters, generation, index and record base into
registers `22`, `23`, the recording union–find run, the root labels of partition `i`, the
normalisation and contraction. -/
def levelAll (n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q : ℕ) : Stmt :=
  .seq uniProg (.seq slotsProg (.seq (setL (procRegsU n m K P Z A T Ev L H TO TL OR))
    (.seq genProg (.seq (.assign 22 (.reg 60)) (.seq (.assign 23 (.const REC))
      (.seq recAll (.seq (rootsProg n P Lab) (contractProg n m Lab Mp Nl Q))))))))

/-- The part after the index and the counts. -/
def levelTail (n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q : ℕ) : Stmt :=
  .seq (setL (procRegsU n m K P Z A T Ev L H TO TL OR))
    (.seq genProg (.seq (.assign 22 (.reg 60)) (.seq (.assign 23 (.const REC))
      (.seq recAll (.seq (rootsProg n P Lab) (contractProg n m Lab Mp Nl Q))))))

lemma slotsProg_not_writes (r : ℕ) (hr : 60 ≤ r) : ¬ slotsProg.Writes r := fun h =>
  procProgUF_not_writes (n := 0) (m := 0) (K := 0) (P := 0) (Z := 0) (A := 0) (T := 0) (Ev := 0)
    (L := 0) (H := 0) (TO := 0) (TL := 0) (OR := 0) r hr (Or.inl h)

lemma genProg_not_writes (r : ℕ) (hr : 60 ≤ r) : ¬ genProg.Writes r := fun h =>
  procProgUF_not_writes (n := 0) (m := 0) (K := 0) (P := 0) (Z := 0) (A := 0) (T := 0) (Ev := 0)
    (L := 0) (H := 0) (TO := 0) (TL := 0) (OR := 0) r hr (Or.inr (Or.inr (Or.inl h)))

lemma runBodyUF_not_writes60 (r : ℕ) (hr : 60 ≤ r) : ¬ runBodyUF.Writes r := fun h =>
  procProgUF_not_writes (n := 0) (m := 0) (K := 0) (P := 0) (Z := 0) (A := 0) (T := 0) (Ev := 0)
    (L := 0) (H := 0) (TO := 0) (TL := 0) (OR := 0) r hr
    (Or.inr (Or.inr (Or.inr (Or.inr (by
      simp only [runProgUF, runLoopUF, Stmt.Writes]; exact Or.inr (Or.inr (Or.inr h)))))))

lemma recAll_not_writes (r : ℕ) (hr : 60 ≤ r) : ¬ recAll.Writes r := by
  have hi : ¬ initProgUF.Writes r := fun h =>
    procProgUF_not_writes (n := 0) (m := 0) (K := 0) (P := 0) (Z := 0) (A := 0) (T := 0)
      (Ev := 0) (L := 0) (H := 0) (TO := 0) (TL := 0) (OR := 0) r hr
      (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hb := runBodyUF_not_writes60 r hr
  have hc : ¬ recCheck.Writes r := by
    simp [Stmt.Writes, recCheck, prep, findP]; omega
  have hf : ∀ e, ¬ (fill e).Writes r := by
    intro e; simp [Stmt.Writes, fill]; omega
  simp only [recAll, zeroRec, recRun, recLoop, recBody, recPre, mergeProg, mergeLoop, mergeBody,
    Stmt.Writes, hi, hb, hc, hf, false_or, or_false]
  omega

lemma rootsProg_not_writes {n P Lab : ℕ} : ¬ (rootsProg n P Lab).Writes 60 := by
  simp [Stmt.Writes, rootsProg, rootsBody, findP]

lemma contractProg_not_writes {n m Lab Mp Nl Q : ℕ} :
    ¬ (contractProg n m Lab Mp Nl Q).Writes 60 := by
  simp [Stmt.Writes, contractProg, zBody, nBody, cBody, inc80]

/-- The cost bound of one full level. -/
def levelAllCost (n m K L ni nb q : ℕ) : ℕ :=
  40 * ni + 190 * nb + 73 * L + 54 * L + 34 * q + recAllCost n m K q +
    n * (14 * Nat.log 2 n + 34) + n * 16 + n * 64 + m * 44 + 140

variable {n m : ℕ}

/-- **One full level on the machine, per bit stream.** If the index reader stops with `(i, ni)`
and then the slot reader with `(hs, nb)` (`nb + 2 < 2^w`), and the events fit below the record
region (`Fits S Ev REC hs`, `REC + m ≤ T`), then `levelAll` halts with

* the uniform index `i < K` in register `60`;
* **record flags equal to the selected forest**: `mem (REC + f) = 1 ↔ f ∈ selF G S hs M i`;
* `LevelOut` for `selF G S hs M i`: labels onto `0, …, c − 1` whose fibres are exactly the
  components of `selF`, and the edge array of the quotient of `G` by them at `Q`.
-/
theorem levelAll_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B REC Lab M Mp Nl Q : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L ≤ (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (hRT : REC + m ≤ T)
    {ω : ℕ → Bool} {i ni nb : ℕ} {hs : List ℕ}
    (hu : uniformU K B (shift st0.pos ω) = some (i, ni))
    (hsl : slotsReader y d L (shift (st0.pos + ni) ω) = some (hs, nb)) (hn : nb + 2 < 2 ^ w)
    (hfit : Fits S Ev REC hs) :
    ∃ st' c, Run w p (levelAll n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q) st0 ω st' c ∧
      i < K ∧ st'.regs 60 = i ∧
      (∀ f : Fin m, st'.mem (REC + f) = 1 ↔ f ∈ selF G S hs M i) ∧
      LevelOut G (selF G S hs M i) Nl Q st' ∧
      c ≤ levelAllCost n m K L ni nb (evsOf S hs).length := by
  have hw1 : 1 ≤ w := by omega
  have hw2 : 2 < 2 ^ w := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hLay' := hLay
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLay'
  have hfitT : Fits S Ev T hs := by simp only [Fits] at hfit ⊢; omega
  set q := (evsOf S hs).length with hq
  -- the index
  obtain ⟨s1, c1, r1, h60, hp1, hc1, hf1⟩ := uni_run (p := p) hw1 hBw hB1 h64 h65 hu
  have hin1 : SlotIn L H Y y d s1 :=
    ⟨by rw [hf1.regs 16 (by simp [uniW])]; exact hin.r16,
     by rw [hf1.regs 17 (by simp [uniW])]; exact hin.r17,
     by rw [hf1.regs 18 (by simp [uniW])]; exact hin.r18,
     by rw [hf1.rmem, hf1.regs 19 (by simp [uniW])]; exact hin.one,
     fun k hk => by rw [hf1.rmem]; exact hin.ys k hk,
     fun k hk => by rw [hf1.rmem]; exact hin.ds k hk⟩
  have h15' : s1.regs 15 = 0 := by rw [hf1.regs 15 (by simp [uniW])]; exact h15
  have hT1 : TabIn G S L Ev H TO TL OR s1.mem := by rw [hf1.mem]; exact hT
  have hsl' : slotsReader y d L (shift s1.pos ω) = some (hs, nb) := by rw [hp1]; exact hsl
  -- the counts
  obtain ⟨s2, c2, r2, hm2, hlen, -, -, hoth, hc2⟩ :=
    slots_run (p := p) hw1 hy hd hin1 h15' hHL hYL hsl' hn
  have h60b : s2.regs 60 = i := by
    obtain ⟨k, he⟩ := r2
    rw [regs_frame 60 k _ s1 _ s2 c2 he (slotsProg_not_writes 60 le_rfl), h60]
  have hbel : ∀ a, a < H → s2.mem a = s1.mem a := fun a ha => hoth a (fun j _ => by omega)
  obtain ⟨hgen, hE2⟩ := genIn_of hT1 hlen hbel hm2
  have h2mEv : 2 * m ≤ Ev := by have := hT.edgeLay; have := hT.cntLay; omega
  -- parameters
  obtain ⟨k3, o3, s3, c3, he3, ⟨rfl, hm3, hr3⟩, hc3⟩ :=
    setL_triple (p := p) (ω := ω) (procRegsU n m K P Z A T Ev L H TO TL OR) s2 hsmall s2 rfl
  have hR3 : GenRegs m Ev hs.length H TO TL OR s3.regs := by
    rw [hr3, hlen]; simp [GenRegs, setRegs, procRegsU]
  have hreg3 : s3.regs 0 = n ∧ s3.regs 1 = m ∧ s3.regs 9 = Z ∧ s3.regs 10 = P ∧
      s3.regs 11 = K ∧ s3.regs 12 = A ∧ s3.regs 13 = T ∧ s3.regs 21 = Ev ∧ s3.regs 60 = i := by
    rw [hr3]; simp [setRegs, procRegsU, h60b]
  -- generation
  have hW : Ev + 2 * q < 2 ^ w := by simp only [Fits] at hfit; omega
  obtain ⟨k4, o4, s4, c4, he4, ⟨rfl, hB4⟩, hc4⟩ :=
    genProg_triple (p := p) (ω := ω) s3 hw2 hW hR3 (hm3 ▸ hgen) s3 rfl
  obtain ⟨hk4, h20, hlow4, hEv4⟩ := hB4
  have kr4 : ∀ r, r ≠ 20 → r ≠ 35 → r ≠ 36 → r ≠ 37 → r ≠ 38 → r ≠ 39 →
      s4.regs r = s3.regs r := fun r a b c d e f => hk4 r (not_scr a b c d e f)
  -- registers 22, 23
  have r5 := Run.assign (w := w) (p := p) (r := 22) (ω := ω) (st := s4) (e := .reg 60) (v := i)
    (by simp [Expr.eval, kr4 60 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), hreg3.2.2.2.2.2.2.2.2])
  set s5 : State := { s4 with regs := Function.update s4.regs 22 i } with hs5
  have hRECw : REC < 2 ^ w := by omega
  have r6 := Run.assign (w := w) (p := p) (r := 23) (ω := ω) (st := s5) (e := .const REC)
    (v := REC) (by simp [Expr.eval, hRECw])
  set s6 : State := { s5 with regs := Function.update s5.regs 23 REC } with hs6
  have kr6 : ∀ r, r ≠ 22 → r ≠ 23 → s6.regs r = s4.regs r := by
    intro r a b; simp [hs6, hs5, Function.update_of_ne a, Function.update_of_ne b]
  -- the recording run
  have hRL : RecLayout w n m K P Z A T q Ev REC i :=
    ⟨⟨hLay, h2mEv, by simp only [Fits] at hfit; omega⟩, hfit, hRT, by
      exact uniformU_lt hu⟩
  have hiK : i < K := uniformU_lt hu
  have hreg6 : RunRegsU n m K P Z A T q Ev s6.regs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [kr6 _ (by omega) (by omega)]
    · rw [kr4 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hreg3.1
    · rw [kr4 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hreg3.2.1
    · rw [kr4 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hreg3.2.2.1
    · rw [kr4 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hreg3.2.2.2.1
    · rw [kr4 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hreg3.2.2.2.2.1
    · rw [kr4 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hreg3.2.2.2.2.2.1
    · rw [kr4 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hreg3.2.2.2.2.2.2.1
    · exact h20
    · rw [kr4 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hreg3.2.2.2.2.2.2.2.1
  have hE6 : EdgesIn G s6.mem := by
    intro j
    have hj := j.isLt
    show s4.mem _ = _ ∧ s4.mem _ = _
    rw [hlow4 _ (by omega), hlow4 _ (by omega), hm3]
    exact hE2 j
  obtain ⟨k7, o7, s7, c7, he7, ⟨rfl, henc7, hflag7⟩, hc7⟩ :=
    recAll_triple (p := p) (ω := ω) G (evsOf S hs) s6 hw2 hRL hreg6
      (by simp [hs6, hs5]) (by simp [hs6]) hE6 hEv4 s6 rfl
  have h60c : s7.regs 60 = i := by
    rw [regs_frame 60 k7 _ s6 _ s7 c7 he7 (recAll_not_writes 60 le_rfl),
      kr6 60 (by omega) (by omega),
      kr4 60 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hreg3.2.2.2.2.2.2.2.2
  -- root labels
  rw [← stOf_eq_run] at henc7
  obtain ⟨hE7, hU7, -, -⟩ := henc7
  obtain ⟨dd, hI, hiff⟩ := hU7 i hiK
  have hinb : i * n + n ≤ K * n := by
    have := Nat.mul_le_mul_right n (show i + 1 ≤ K by omega); rw [Nat.succ_mul] at this
    exact this
  have hLw : Lab + n < 2 ^ w := by
    have := hCL.hW; have := hCL.hL; have := hCL.hM; have := hCL.hN; omega
  have hw1' : 1 < 2 ^ w := by omega
  obtain ⟨k8, o8, s8, c8, he8, ⟨rfl, hlow8, hlab8⟩, hc8⟩ :=
    rootsProg_triple (p := p) (ω := ω) (n := n) (P := P) (Lab := Lab) hw1' h60c hI (by omega)
      hLw s7 rfl
  have hE8 : EdgesIn G s8.mem := by
    intro j
    have hj := j.isLt
    rw [hlow8 _ (by omega), hlow8 _ (by omega)]
    exact hE7 j
  -- contraction
  obtain ⟨k9, o9, s9, c9, he9, ⟨rfl, cc, π, h81, hNl, hsurj, hfib, hlow9, hout⟩, hc9⟩ :=
    contract_triple (p := p) (ω := ω) G hCL hE8
      (fun v hv => by rw [hlab8 v hv]; exact rt_lt hI.toShape hv) s8 rfl
  have htake : hs.take ((M + 1) * Fintype.card (Fin m)) = hs := by
    rw [Fintype.card_fin]; exact List.take_of_length_le (by omega)
  have hsel : selF G S hs M i = forest G i (evsOf S hs) := by
    simp only [selF, htake]
  refine ⟨s9, _, r1.seq (r2.seq (Run.seq ⟨k3, he3⟩ (Run.seq ⟨k4, he4⟩ (r5.seq (r6.seq
    (Run.seq ⟨k7, he7⟩ (Run.seq ⟨k8, he8⟩ ⟨k9, he9⟩))))))), hiK, ?_, fun f => ?_,
    ⟨cc, π, h81, hNl, hsurj, fun x y => ?_, hout⟩, ?_⟩
  · rw [regs_frame 60 k9 _ s8 _ s9 c9 he9 contractProg_not_writes,
      regs_frame 60 k8 _ s7 _ s8 c8 he8 rootsProg_not_writes, h60c]
  · have hf := f.isLt
    rw [hlow9 _ (by omega), hlow8 _ (by omega), hsel]
    exact hflag7 f
  · rw [hfib, hlab8 x x.2, hlab8 y y.2, hiff, selF_joined G K S hs M hiK]
    simp only [stB, htake]
  · rw [hlen] at hc4
    have hc3' : c3 ≤ 40 := by simpa [procRegsU] using hc3
    have hc7' : c7 ≤ recAllCost n m K q := hc7
    simp only [levelAllCost, Expr.size]
    generalize recAllCost n m K q = RC at hc7' ⊢
    omega

/-- **The law of one full level.** For every property `Q'` of (index, slot history), let `E_Q'` be
the event that `levelAll` halts with the index `i < K` in register `60`, record flags equal to
`selF G S hs M i` and `LevelOut` for `selF G S hs M i`, for its own draws `(i, hs)` satisfying
`Q'`. Then `E_level[Q' ∧ Fits_REC] ≤ P[E_Q'] + P[Bad]` and `P[E_Q'] ≤ E_level[Q']`, where
`E_level` is the expectation under `levelLaw` (uniform index × slot law) and `Bad` is the event of
`level_law`, bounded there by `(E[index bits] + ∑_{k<L}(9 y_k/d_k + 11))/(2^w − 2)`. The event
`¬ Fits S Ev REC` is bounded by Markov as in `notFits_le` (with `REC` in place of `T`). -/
theorem levelAll_law [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B REC Lab M Mp Nl Q : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L ≤ (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (hRT : REC + m ≤ T) (Q' : ℕ → List ℕ → Prop) :
    let Ev' : Set (ℕ → Bool) := {ω | ∃ st' c,
      Run w p (levelAll n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q) st0 ω st' c ∧
        ∃ i hs n', levelR K B y d L (shift st0.pos ω) = some ((i, hs), n') ∧ Q' i hs ∧ i < K ∧
          st'.regs 60 = i ∧ (∀ f : Fin m, st'.mem (REC + f) = 1 ↔ f ∈ selF G S hs M i) ∧
          LevelOut G (selF G S hs M i) Nl Q st'}
    let bad := Bad (levelR K B y d L) st0.pos (2 ^ w - 2)
    Probability.Ex (levelLaw S K hK0 L)
        (fun x => ({x | Q' x.1 x.2 ∧ Fits S Ev REC x.2} : Set _).indicator 1 x) ≤
        coins Ev' + coins bad ∧
      coins Ev' ≤ Probability.Ex (levelLaw S K hK0 L)
        (fun x => ({x | Q' x.1 x.2} : Set _).indicator 1 x) := by
  intro Ev' bad
  have hlaw := hasLaw_levelR (L := L) S hK0 hK hy hd hm
  refine ⟨?_, ?_⟩
  · rw [← coins_outSet hlaw st0.pos (fun x => Q' x.1 x.2 ∧ Fits S Ev REC x.2)]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le Ev' bad)
    obtain ⟨⟨i, hs⟩, n', h, hQ, hfit⟩ := hω
    by_cases hlt : n' < 2 ^ w - 2
    · left
      obtain ⟨i', ni, m2, hu, hc, rfl⟩ := bind_eq_some.1 h
      obtain ⟨hs', hsl, hx⟩ := map_eq_some.1 hc
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
      subst hx1; subst hx2
      rw [shift_shift] at hsl
      obtain ⟨st', c, hr, hiK, h60, hflag, hout, -⟩ := levelAll_run (p := p) (M := M) hw G S hy
        hd hin h15 hT hLay hsmall hHL hYL h64 h65 hBw hB1 hZL hLM hCL hRT hu hsl (by omega) hfit
      exact ⟨st', c, hr, _, _, ni + m2, h, hQ, hiK, h60, hflag, hout⟩
    · right
      show ((2 ^ w - 2 : ℕ) : ℝ≥0∞) ≤ (levelR K B y d L).bits (shift st0.pos ω)
      rw [bits_of_some h]
      exact_mod_cast (not_lt.1 hlt)
  · rw [← coins_outSet hlaw st0.pos (fun x => Q' x.1 x.2)]
    refine measure_mono fun ω hω => ?_
    obtain ⟨st', c, -, i, hs, n', h, hQ, -⟩ := hω
    exact ⟨(i, hs), n', h, hQ⟩

end

end ExactMinCut.Section10.LevelFull

import Mathlib
import ExactMinCut.Section10.LevelStopLoop
import ExactMinCut.Section10.StopIdentity
import ExactMinCut.Section10.DepthConcrete

/-!
# The §10 level with the paper's stopping rule, as one machine program

Paper reference: Algorithm 2, step 4 ("select the first complete physical time meeting the
component bound in the last MST"), §10.1.

`levelStop` composes the verified stages

`uniProg; slotsProg; setL; genProg; r133 := OB; offProg; initProgUF; setL (stop registers);
stopLoop; r20 := O_{b*}; r22 := r60; r23 := REC; recAll; rootsProg; contractProg`

where the batch loop `stopLoop` records the stopping batch `b* = bselS` in register `128` and
`O_{b*}` is read from the offset table.

* `levelStop_run` (**per bit stream**): if the index reader stops with `i` and the slot reader with
  `hs` and the events fit below the offset table, the program halts with the index `i < K` in
  register `60`, `b* = bselS` in register `128`, **record flags equal to `selF G S hs b* i`** (the
  forest of index `i` on the events through the selected batch) and the quotient by it
  (`LevelOut`).
* `levelStop_gOut_run`: the same, stated for the machine output map `gOut` of the reader.
* `levelStop_close` (**law**): the machine output map is `Close` to the ideal output, whose law is
  exactly `levelLaw` (uniform index × slot law), within `P[Bad] + P_levelLaw[¬Fits]`.
* `levelStop_faithful`: with the lumped schedule, `StopIdentity.machine_stop_close`'s hypothesis
  `hmach` is discharged, so the machine stopping level is within
  `P[Bad] + P[¬Fits] + ∑_a c_a t` of the faithful stop-exact step for every `[0,1]`-valued
  functional `f (i, selected list)`.
-/

namespace ExactMinCut.Section10.LevelStopProg

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.RunProgram ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.LevelContract
  ExactMinCut.Section10.LevelForest ExactMinCut.Section10.LevelFull
  ExactMinCut.Section10.LevelStopLoop ExactMinCut.Section10.DepthProgram ExactMinCut.Section05
  ExactMinCut.Section10.RecursionProgram ExactMinCut.StopMain
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-! ### Helpers -/

lemma setRegs_ne (R : ℕ → ℕ) (l : List (ℕ × ℕ)) (r : ℕ) (h : ∀ x ∈ l, x.1 ≠ r) :
    setRegs R l r = R r := by
  induction l generalizing R with
  | nil => rfl
  | cons a l ih =>
    show setRegs (Function.update R a.1 a.2) l r = R r
    rw [ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      Function.update_of_ne (h a List.mem_cons_self).symm]

lemma genIn_congr {m : ℕ} [Nonempty (Fin m)] {S : Schedule (Fin m)} {h : List ℕ}
    {Ev H TO TL OR : ℕ} {M M' : ℕ → ℕ} (hM : ∀ x < Ev, M' x = M x)
    (hg : GenIn S h Ev H TO TL OR M) : GenIn S h Ev H TO TL OR M' := by
  have hTO : ∀ k < h.length, k % m = 0 → M' (TO + k / m) = M (TO + k / m) ∧
      M' (TO + k / m + 1) = M (TO + k / m + 1) := fun k hk hk0 => by
    have := hg.toLay k hk hk0
    exact ⟨hM _ (by omega), hM _ (by omega)⟩
  refine ⟨fun k hk => ?_, hg.cntLay, fun j hj => ?_, hg.ordLay, hg.toLay, fun k hk hk0 => ?_,
    fun k hk hk0 => ?_, fun k hk hk0 t ht => ?_⟩
  · have := hg.cntLay; rw [hM _ (by omega)]; exact hg.cnt k hk
  · have := hg.ordLay; rw [hM _ (by omega)]; exact hg.ord j hj
  · rw [(hTO k hk hk0).1, (hTO k hk hk0).2]; exact hg.trLen k hk hk0
  · rw [(hTO k hk hk0).2]; exact hg.trLay k hk hk0
  · have hl := hg.trLay k hk hk0
    have hlen := hg.trLen k hk hk0
    rw [(hTO k hk hk0).1, hM _ (by omega)]
    exact hg.trDat k hk hk0 t ht

lemma evIn_take {m : ℕ} {Ev : ℕ} {l : List (Event (Fin m))} {M : ℕ → ℕ} (k : ℕ)
    (h : EvIn Ev l M) : EvIn Ev (l.take k) M := by
  intro i hi
  have hi' : i < l.length := by rw [List.length_take] at hi; omega
  simpa [List.getElem_take] using h i hi'

lemma initMemUF_low {n m K P Z A T : ℕ} (hL : LayoutU w n m K P Z A T) (M : ℕ → ℕ) {x : ℕ}
    (hx : x < T) : initMemUF M n m K P Z A T x = M x := by
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL
  simp only [initMemUF, initMem3, fillMem]
  split_ifs <;> first | rfl | omega

/-! ### The program -/

/-- The registers of the batch loop (`SInv … 0`). -/
def stopRegs (n K P T M c1 : ℕ) : List (ℕ × ℕ) :=
  [(2, T), (3, T), (19, 0), (122, P + (K - 1) * n), (123, n), (125, c1), (126, 0),
    (127, M + 1), (128, M)]

/-- The end offset of the selected batch `b*` (register `128`): `OB[(b* + 1) m − 1]`. -/
def pfxE : Expr := .load (.bin .sub (.bin .add (.reg 133)
  (.bin .mul (.bin .add (.reg 128) (.const 1)) (.reg 1))) (.const 1))

/-- **One level with the paper's stopping rule.** -/
def levelStop (n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M c1 : ℕ) : Stmt :=
  .seq uniProg (.seq slotsProg (.seq (setL (procRegsU n m K P Z A T Ev L H TO TL OR))
    (.seq genProg (.seq (setL [(133, OB)]) (.seq offProg (.seq initProgUF
      (.seq (setL (stopRegs n K P T M c1)) (.seq stopLoop (.seq (.assign 20 pfxE)
        (.seq (.assign 22 (.reg 60)) (.seq (.assign 23 (.const REC))
          (.seq recAll (.seq (rootsProg n P Lab) (contractProg n m Lab Mp Nl Q))))))))))))))

lemma stopLoop_not_writes (r : ℕ) (hr : 60 ≤ r) (h120 : r ≠ 120) (h121 : r ≠ 121)
    (h124 : r ≠ 124) (h126 : r ≠ 126) (h128 : r ≠ 128) : ¬ stopLoop.Writes r := by
  have hu := runLoopUF_not_writes r hr
  simp only [stopLoop, stepB, LevelStop.rcProg, LevelStop.rcBody, Stmt.Writes, hu, false_or]
  omega

lemma rootsProg_not_writes' {n P Lab r : ℕ} (hr : 73 ≤ r) : ¬ (rootsProg n P Lab).Writes r := by
  simp [Stmt.Writes, rootsProg, rootsBody, findP]
  omega

lemma contractProg_not_writes' {n m Lab Mp Nl Q r : ℕ} (hr : 85 ≤ r) :
    ¬ (contractProg n m Lab Mp Nl Q).Writes r := by
  simp [Stmt.Writes, contractProg, zBody, nBody, cBody, inc80]; omega

variable {n m : ℕ}

/-! ### (1) The run theorem -/

/-- **The stopping level on the machine, per bit stream.** -/
theorem levelStop_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B OB REC Lab M Mp Nl Q : ℕ}
    {qc : ℝ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hsmallS : ∀ x ∈ stopRegs n K P T M (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L = (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (hOR : OB + L ≤ REC) (hRT : REC + m ≤ T) (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w)
    (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w)
    {ω : ℕ → Bool} {i ni nb : ℕ} {hs : List ℕ}
    (hu : uniformU K B (shift st0.pos ω) = some (i, ni))
    (hsl : slotsReader y d L (shift (st0.pos + ni) ω) = some (hs, nb)) (hn : nb + 2 < 2 ^ w)
    (hfit : Fits S Ev OB hs) :
    ∃ st' c, Run w p (levelStop n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M
        (Nat.ceil qc + 1)) st0 ω st' c ∧
      i < K ∧ st'.regs 60 = i ∧ st'.regs 128 = StopMain.bselS G K qc S M hs ∧
      (∀ f : Fin m, st'.mem (REC + f) = 1 ↔
        f ∈ selF G S hs (StopMain.bselS G K qc S M hs) i) ∧
      LevelOut G (selF G S hs (StopMain.bselS G K qc S M hs) i) Nl Q st' := by
  have hw1 : 1 ≤ w := by omega
  have hw2 : 2 < 2 ^ w := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hw1' : 1 < 2 ^ w := by omega
  have hm0 : 0 < m := Fin.pos_iff_nonempty.mpr inferInstance
  have hLay' := hLay
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLay'
  have hTw : T < 2 ^ w := by have := Nat.zero_le (K * n); omega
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
  have hfq : Ev + 2 * q ≤ OB := hfit
  have hfq' : Ev + 2 * (evsOf S hs).length ≤ OB := hfit
  -- parameters
  obtain ⟨k3, o3, s3, c3, he3, ⟨rfl, hm3, hr3⟩, hc3⟩ :=
    setL_triple (p := p) (ω := ω) (procRegsU n m K P Z A T Ev L H TO TL OR) s2 hsmall s2 rfl
  have hR3 : GenRegs m Ev hs.length H TO TL OR s3.regs := by
    rw [hr3, hlen]; simp [GenRegs, setRegs, procRegsU]
  have hreg3 : s3.regs 0 = n ∧ s3.regs 1 = m ∧ s3.regs 9 = Z ∧ s3.regs 10 = P ∧
      s3.regs 11 = K ∧ s3.regs 12 = A ∧ s3.regs 13 = T ∧ s3.regs 21 = Ev ∧ s3.regs 60 = i := by
    rw [hr3]; simp [setRegs, procRegsU, h60b]
  -- generation
  have hW : Ev + 2 * q < 2 ^ w := by omega
  obtain ⟨k4, o4, s4, c4, he4, ⟨rfl, hB4⟩, hc4⟩ :=
    genProg_triple (p := p) (ω := ω) s3 hw2 hW hR3 (hm3 ▸ hgen) s3 rfl
  obtain ⟨hk4, h20, hlow4, hEv4⟩ := hB4
  have kr4 : ∀ r, r ≠ 20 → r ≠ 35 → r ≠ 36 → r ≠ 37 → r ≠ 38 → r ≠ 39 →
      s4.regs r = s3.regs r := fun r a b c d e f => hk4 r (not_scr a b c d e f)
  -- r133 := OB
  have hOBw : OB < 2 ^ w := by omega
  obtain ⟨k5, o5, s5, c5, he5, ⟨rfl, hm5, hr5⟩, hc5⟩ :=
    setL_triple (p := p) (ω := ω) [(133, OB)] s4 (by simpa using hOBw) s4 rfl
  have kr5 : ∀ r, r ≠ 133 → s5.regs r = s4.regs r := fun r hr => by
    rw [hr5]; exact setRegs_ne _ _ _ (by simpa using fun h => hr h.symm)
  have h133 : s5.regs 133 = OB := by rw [hr5]; simp [setRegs]
  have k45 : ∀ r, r ≠ 20 → r ≠ 35 → r ≠ 36 → r ≠ 37 → r ≠ 38 → r ≠ 39 → r ≠ 133 →
      s5.regs r = s3.regs r := fun r a b c d e f g => by rw [kr5 r g, kr4 r a b c d e f]
  have hR5 : GenRegs m Ev hs.length H TO TL OR s5.regs := by
    obtain ⟨g1, g21, g30, g31, g32, g33, g34⟩ := hR3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [k45 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact g1
    · rw [k45 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact g21
    · rw [k45 30 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact g30
    · rw [k45 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact g31
    · rw [k45 32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact g32
    · rw [k45 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact g33
    · rw [k45 34 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact g34
  have hgen5 : GenIn S hs Ev H TO TL OR s5.mem := by
    refine genIn_congr (M := s3.mem) (fun x hx => ?_) (hm3 ▸ hgen)
    rw [hm5]; exact hlow4 x hx
  -- the offsets
  have hWo : OB + hs.length + q < 2 ^ w := by rw [hlen]; omega
  obtain ⟨k6, o6, s6, c6, he6, ⟨rfl, hOI⟩, hc6⟩ :=
    offProg_triple (p := p) (ω := ω) S hs s5 hR5 h133 hgen5 (by omega) hWo hw1' s5 rfl
  obtain ⟨-, -, kr6, hm6, -, -, -⟩ := hOI
  -- union–find initialisation
  have hreg6 : s6.regs 0 = n ∧ s6.regs 1 = m ∧ s6.regs 9 = Z ∧ s6.regs 10 = P ∧
      s6.regs 11 = K ∧ s6.regs 12 = A ∧ s6.regs 13 = T := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [kr6 _ (by omega) (by omega),
        k45 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exacts [hreg3.1, hreg3.2.1, hreg3.2.2.1, hreg3.2.2.2.1, hreg3.2.2.2.2.1,
      hreg3.2.2.2.2.2.1, hreg3.2.2.2.2.2.2.1]
  obtain ⟨k7, o7, s7, c7, he7, ⟨rfl, kr7, hm7⟩, hc7⟩ :=
    initProgUF_triple (p := p) (ω := ω) s6 hw1' hLay hreg6 s6 rfl
  -- the loop registers
  obtain ⟨k8, o8, s8, c8, he8, ⟨rfl, hm8, hr8⟩, hc8⟩ :=
    setL_triple (p := p) (ω := ω) (stopRegs n K P T M (Nat.ceil qc + 1)) s7 hsmallS s7 rfl
  have kr8 : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 19 → r ≠ 122 → r ≠ 123 → r ≠ 125 → r ≠ 126 → r ≠ 127 →
      r ≠ 128 → s8.regs r = s7.regs r := fun r a b c d e f g h k => by
    rw [hr8]; refine setRegs_ne _ _ _ ?_
    simp only [stopRegs, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp <;> omega
  have back : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 19 → r ≠ 122 → r ≠ 123 → r ≠ 125 → r ≠ 126 →
      r ≠ 127 → r ≠ 128 → r ≠ 17 → r ≠ 18 → r ≠ 130 → r ≠ 132 → r ≠ 20 → r ≠ 35 → r ≠ 36 →
      r ≠ 37 → r ≠ 38 → r ≠ 39 → r ≠ 133 → s8.regs r = s3.regs r := by
    intro r a b c d e f g h k l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
    rw [kr8 r a b c d e f g h k, kr7 r l1 l2, kr6 r l3 l4, k45 r l5 l6 l7 l8 l9 l10 l11]
  have hmem8 : s8.mem = initMemUF s6.mem n m K P Z A T := by rw [hm8, hm7]
  have hmem6 : s6.mem = offMem S hs s5.mem OB hs.length := hm6
  -- the edges survive to `s6`
  have hE6 : EdgesIn G s6.mem := by
    intro j
    have hj := j.isLt
    rw [hmem6]
    have a1 : ¬(OB ≤ 2 * (j : ℕ) ∧ 2 * (j : ℕ) < OB + hs.length) := by omega
    have a2 : ¬(OB ≤ 2 * (j : ℕ) + 1 ∧ 2 * (j : ℕ) + 1 < OB + hs.length) := by omega
    simp only [offMem, a1, a2, ↓reduceIte]
    rw [hm5, hlow4 _ (by omega), hlow4 _ (by omega), hm3]
    exact hE2 j
  -- the event list survives to `s8`
  have hEv8 : EvIn Ev (evsOf S hs) s8.mem := by
    intro k hk
    have hk' : k < q := hk
    rw [hmem8, initMemUF_low hLay _ (x := Ev + 2 * k) (by omega),
      initMemUF_low hLay _ (x := Ev + 2 * k + 1) (by omega), hmem6]
    have a1 : ¬(OB ≤ Ev + 2 * k ∧ Ev + 2 * k < OB + hs.length) := by omega
    have a2 : ¬(OB ≤ Ev + 2 * k + 1 ∧ Ev + 2 * k + 1 < OB + hs.length) := by omega
    simp only [offMem, a1, a2, ↓reduceIte]
    rw [hm5]
    exact hEv4 k hk
  -- the offset table survives to `s8`
  have hOB8 : ∀ k < hs.length, s8.mem (OB + k) = evCnt S hs (k + 1) := by
    intro k hk
    rw [hmem8, initMemUF_low hLay _ (x := OB + k) (by omega), hmem6]
    have a1 : OB ≤ OB + k ∧ OB + k < OB + hs.length := by omega
    simp only [offMem, a1, and_self, ↓reduceIte]
    congr 1; omega
  -- the loop invariant at batch `0`
  have hLayS : Lay (w := w) (n := n) K P Z A T Ev OB M qc S hs :=
    ⟨⟨hLay, h2mEv, by omega⟩, hfq, by omega, by rw [hlen, hLM], by have := uniformU_lt hu; omega, hn1, hM2, hw2, hqc⟩
  have hSI : SInv G K P Z A T Ev OB M qc S hs 0 s8 := by
    have hc : Com (n := n) K P Z A T Ev OB M qc S hs s8 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hEv8, ?_, ?_, ?_, ?_, ?_, hOB8⟩
      · rw [back 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hreg3.1
      · rw [back 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hreg3.2.1
      · rw [back 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hreg3.2.2.1
      · rw [back 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hreg3.2.2.2.1
      · rw [back 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hreg3.2.2.2.2.1
      · rw [back 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hreg3.2.2.2.2.2.1
      · rw [back 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hreg3.2.2.2.2.2.2.1
      · rw [back 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hreg3.2.2.2.2.2.2.2.1
      · rw [hr8]; simp [setRegs, stopRegs]
      · rw [hr8]; simp [setRegs, stopRegs]
      · rw [hr8]; simp [setRegs, stopRegs]
      · rw [hr8]; simp [setRegs, stopRegs]
      · rw [hr8]; simp [setRegs, stopRegs]
      · rw [hr8]; simp [setRegs, stopRegs]
      · rw [kr8 133 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega), kr7 133 (by omega) (by omega),
          kr6 133 (by omega) (by omega)]
        exact h133
    refine ⟨by omega, by rw [hr8]; simp [setRegs, stopRegs], hc, Or.inl ⟨by omega, ?_, ?_, ?_,
      fun b' hb' => absurd hb' (Nat.not_lt_zero _)⟩⟩
    · rw [hr8]; simp [setRegs, stopRegs, evCnt, evsOf]
    · rw [hr8]; simp [setRegs, stopRegs]
    · have h0 : evCnt S hs (0 * m) = 0 := by simp [evCnt, evsOf]
      rw [h0, List.take_zero, hmem8]
      exact encU_init G hLay hE6
  -- the batch loop
  obtain ⟨k9, o9, s9, c9, he9, ⟨rfl, h128, hEnc9, hCom9⟩, hc9⟩ :=
    stopLoop_T (p := p) (ω := ω) G K P Z A T Ev OB M qc S hs hLayS s8 hSI
  obtain ⟨c0', c1', c9', c10', c11', c12', c13', c21', -, -, cEv', -, -, -, -, c133', cOB'⟩ := hCom9
  have h60c : s9.regs 60 = i := by
    rw [regs_frame 60 k9 _ s8 _ s9 c9 he9 (stopLoop_not_writes 60 le_rfl (by omega) (by omega)
      (by omega) (by omega) (by omega)),
      back 60 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hreg3.2.2.2.2.2.2.2.2
  -- the selected batch and its prefix length
  set bs := StopMain.bselS G K qc S M hs with hbs
  have hbM : bs ≤ M := by rw [hbs, bselS_eq]; exact StopMain.firstB_le _ _
  have hbm : (bs + 1) * m ≤ hs.length := by
    rw [hlen, hLM]; exact Nat.mul_le_mul_right m (by omega)
  have hbm1 : 1 ≤ (bs + 1) * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set O1 := evCnt S hs ((bs + 1) * m) with hO1
  have hO1q : O1 ≤ q := cnt_le S hs hbm
  have e10 : pfxE.eval w s9 = some O1 := by
    have a := ev_bin (w := w) (op := .add) (ev_reg (r := 128) (st := s9))
      (ev_const (k := 1) hw1') (by simp only [BinOp.eval, h128]; omega)
    have b' := ev_bin (w := w) (op := .mul) a (ev_reg (r := 1))
      (by simp only [BinOp.eval, h128, c1']; omega)
    have c' := ev_bin (w := w) (op := .add) (ev_reg (r := 133) (st := s9)) b'
      (by simp only [BinOp.eval, h128, c1', c133']; omega)
    have d := ev_bin (w := w) (op := .sub) c' (ev_const (k := 1) hw1')
      (by simp only [BinOp.eval, h128, c1', c133']; omega)
    have e := ev_load d
    rw [pfxE, e]
    simp only [BinOp.eval, h128, c1', c133']
    have hidx : OB + (bs + 1) * m - 1 = OB + ((bs + 1) * m - 1) := by omega
    rw [hidx, cOB' _ (by omega), show (bs + 1) * m - 1 + 1 = (bs + 1) * m by omega]
  have r10 := Run.assign (w := w) (p := p) (r := 20) (ω := ω) e10
  set s10 : State := { s9 with regs := Function.update s9.regs 20 O1 } with hs10
  have r11 := Run.assign (w := w) (p := p) (r := 22) (ω := ω) (st := s10) (e := .reg 60) (v := i)
    (by simp [Expr.eval, hs10, h60c])
  set s11 : State := { s10 with regs := Function.update s10.regs 22 i } with hs11
  have hRECw : REC < 2 ^ w := by omega
  have r12 := Run.assign (w := w) (p := p) (r := 23) (ω := ω) (st := s11) (e := .const REC)
    (v := REC) (by simp [Expr.eval, hRECw])
  set s12 : State := { s11 with regs := Function.update s11.regs 23 REC } with hs12
  have kr12 : ∀ r, r ≠ 20 → r ≠ 22 → r ≠ 23 → s12.regs r = s9.regs r := by
    intro r a b c
    simp [hs12, hs11, hs10, Function.update_of_ne a, Function.update_of_ne b,
      Function.update_of_ne c]
  -- the recording run on the selected prefix
  set evs' := evsOf S (hs.take ((bs + 1) * Fintype.card (Fin m))) with hevs'
  have hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hlen' : evs'.length = O1 := by rw [hevs', hcard]; rfl
  have hiK : i < K := uniformU_lt hu
  have hRL : RecLayout w n m K P Z A T evs'.length Ev REC i :=
    ⟨⟨hLay, h2mEv, by omega⟩, by omega, hRT, hiK⟩
  have hreg12 : RunRegsU n m K P Z A T evs'.length Ev s12.regs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kr12 0 (by omega) (by omega) (by omega)]; exact c0'
    · rw [kr12 1 (by omega) (by omega) (by omega)]; exact c1'
    · rw [kr12 9 (by omega) (by omega) (by omega)]; exact c9'
    · rw [kr12 10 (by omega) (by omega) (by omega)]; exact c10'
    · rw [kr12 11 (by omega) (by omega) (by omega)]; exact c11'
    · rw [kr12 12 (by omega) (by omega) (by omega)]; exact c12'
    · rw [kr12 13 (by omega) (by omega) (by omega)]; exact c13'
    · rw [hlen']; simp [hs12, hs11, hs10]
    · rw [kr12 21 (by omega) (by omega) (by omega)]; exact c21'
  have hE12 : EdgesIn G s12.mem := hEnc9.1
  have hEv12 : EvIn Ev evs' s12.mem := by
    have h := evIn_take (evCnt S hs ((bs + 1) * m)) cEv'
    rw [take_evCnt S hs hbm] at h
    rw [hevs', hcard]
    exact h
  obtain ⟨k13, o13, s13, c13, he13, ⟨rfl, henc13, hflag13⟩, hc13⟩ :=
    recAll_triple (p := p) (ω := ω) G evs' s12 hw2 hRL hreg12
      (by simp [hs12, hs11]) (by simp [hs12]) hE12 hEv12 s12 rfl
  have h60d : s13.regs 60 = i := by
    rw [regs_frame 60 k13 _ s12 _ s13 c13 he13 (recAll_not_writes 60 le_rfl),
      kr12 60 (by omega) (by omega) (by omega)]
    exact h60c
  have h128d : s13.regs 128 = bs := by
    rw [regs_frame 128 k13 _ s12 _ s13 c13 he13 (recAll_not_writes 128 (by omega)),
      kr12 128 (by omega) (by omega) (by omega)]
    exact h128
  -- root labels
  rw [hevs', ← stOf_eq_run] at henc13
  obtain ⟨hE13, hU13, -, -⟩ := henc13
  obtain ⟨dd, hI, hiff⟩ := hU13 i hiK
  have hinb : i * n + n ≤ K * n := by
    have := Nat.mul_le_mul_right n (show i + 1 ≤ K by omega); rw [Nat.succ_mul] at this
    exact this
  have hLw : Lab + n < 2 ^ w := by
    have := hCL.hW; have := hCL.hL; have := hCL.hM; have := hCL.hN; omega
  obtain ⟨k14, o14, s14, c14, he14, ⟨rfl, hlow14, hlab14⟩, hc14⟩ :=
    rootsProg_triple (p := p) (ω := ω) (n := n) (P := P) (Lab := Lab) hw1' h60d hI (by omega)
      hLw s13 rfl
  have hE14 : EdgesIn G s14.mem := by
    intro j
    have hj := j.isLt
    rw [hlow14 _ (by omega), hlow14 _ (by omega)]
    exact hE13 j
  -- contraction
  obtain ⟨k15, o15, s15, c15, he15, ⟨rfl, cc, π, h81, hNl, hsurj, hfib, hlow15, hout⟩, hc15⟩ :=
    contract_triple (p := p) (ω := ω) G hCL hE14
      (fun v hv => by rw [hlab14 v hv]; exact rt_lt hI.toShape hv) s14 rfl
  have hsel : selF G S hs bs i = forest G i evs' := rfl
  refine ⟨s15, _, r1.seq (r2.seq (Run.seq ⟨k3, he3⟩ (Run.seq ⟨k4, he4⟩ (Run.seq ⟨k5, he5⟩
    (Run.seq ⟨k6, he6⟩ (Run.seq ⟨k7, he7⟩ (Run.seq ⟨k8, he8⟩ (Run.seq ⟨k9, he9⟩
      (r10.seq (r11.seq (r12.seq (Run.seq ⟨k13, he13⟩ (Run.seq ⟨k14, he14⟩
        ⟨k15, he15⟩))))))))))))), hiK, ?_, ?_, fun f => ?_,
    ⟨cc, π, h81, hNl, hsurj, fun x y => ?_, hout⟩⟩
  · rw [regs_frame 60 k15 _ s14 _ s15 c15 he15 contractProg_not_writes,
      regs_frame 60 k14 _ s13 _ s14 c14 he14 rootsProg_not_writes, h60d]
  · rw [regs_frame 128 k15 _ s14 _ s15 c15 he15 (contractProg_not_writes' (by omega)),
      regs_frame 128 k14 _ s13 _ s14 c14 he14 (rootsProg_not_writes' (by omega)), h128d]
  · have hf := f.isLt
    rw [hlow15 _ (by omega), hlow14 _ (by omega), hsel]
    exact hflag13 f
  · rw [hfib, hlab14 x x.2, hlab14 y y.2, hiff, selF_joined G K S hs bs hiK]

/-! ### (2) The output map and its law -/

/-- **The stopping level realises its output map.** Whenever the machine output map returns
`(i, hs)` (reader stopped within `2^w − 2` bits, events fit below `OB`), `levelStop` halts with
`i < K` in register `60`, `bselS` in register `128`, the record flags equal to the selected forest
`selF G S hs (bselS …) i`, and the quotient by it. -/
theorem levelStop_gOut_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B OB REC Lab M Mp Nl Q : ℕ}
    {qc : ℝ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hsmallS : ∀ x ∈ stopRegs n K P T M (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L = (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (hOR : OB + L ≤ REC) (hRT : REC + m ≤ T) (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w)
    (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w) {ω : ℕ → Bool} {i : ℕ} {hs : List ℕ}
    (hg : gOut (levelR K B y d L) st0.pos (2 ^ w - 2) (fun z => Fits S Ev OB z.2) ω =
      some (i, hs)) :
    ∃ st' c, Run w p (levelStop n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M
        (Nat.ceil qc + 1)) st0 ω st' c ∧
      i < K ∧ st'.regs 60 = i ∧ st'.regs 128 = StopMain.bselS G K qc S M hs ∧
      (∀ f : Fin m, st'.mem (REC + f) = 1 ↔
        f ∈ selF G S hs (StopMain.bselS G K qc S M hs) i) ∧
      LevelOut G (selF G S hs (StopMain.bselS G K qc S M hs) i) Nl Q st' := by
  classical
  unfold gOut at hg
  rcases h : levelR K B y d L (shift st0.pos ω) with _ | ⟨⟨i', hs'⟩, n'⟩
  · rw [h] at hg; cases hg
  · rw [h] at hg
    simp only at hg
    split_ifs at hg with hc
    cases hg
    obtain ⟨hlt, hfit⟩ := hc
    obtain ⟨i'', ni, m2, hu, hc, rfl⟩ := bind_eq_some.1 h
    obtain ⟨hs'', hsl, hx⟩ := map_eq_some.1 hc
    obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
    subst hx1; subst hx2
    rw [shift_shift] at hsl
    exact levelStop_run (p := p) hw G S hy hd hin h15 hT hLay hsmall hsmallS hHL hYL h64 h65
      hBw hB1 hZL hLM hCL hOR hRT hn1 hM2 hqc h2T hu hsl (by omega) hfit

/-- **The law of the stopping level.** The machine output map is `Close` to the ideal output,
whose law is exactly `levelLaw` (uniform index × slot law), within
`P[Bad] + P_levelLaw[¬Fits]`; `P[Bad] ≤ E[bits]/(2^w − 2)`. -/
theorem levelStop_close [Nonempty (Fin m)] (S : Schedule (Fin m)) {K B L Ev OB : ℕ}
    {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) (pos : ℕ) (hw2 : 2 < 2 ^ w) :
    let r := levelR K B y d L
    let P : ℕ × List ℕ → Prop := fun z => Fits S Ev OB z.2
    Close (coins.map (gOut r pos (2 ^ w - 2) P)) (coins.map (rOut r pos))
        (coins (Bad r pos (2 ^ w - 2)) +
          Probability.Ex (levelLaw S K hK0 L)
            (fun z => ({z | ¬ Fits S Ev OB z.2} : Set _).indicator 1 z)) ∧
      (∀ f : Option (ℕ × List ℕ) → ℝ≥0∞, ∫⁻ z, f z ∂(coins.map (rOut r pos)) =
        Probability.Ex (levelLaw S K hK0 L) (fun a => f (some a))) ∧
      coins (Bad r pos (2 ^ w - 2)) ≤ EBits r / (2 ^ w - 2 : ℕ) :=
  levelAll_close (w := w) (L := L) (Ev := Ev) (REC := OB) S hy hd hm hK0 hK pos hw2

/-! ### (3) Against the faithful stop-exact step -/

section Faithful

open StopIdentity Section09.TieBreak Section09.AllCells Section10.MachineFaithful in
/-- **The stopping level against the faithful stop-exact step.** With the lumped schedule
`lumpSL lst Γ Tr τ cap t` and horizon `jx Γ Tr τ t x`, the machine output map of the stopping
level (whose runs realise the selected forest, `levelStop_gOut_run`) is within
`P[Bad] + P[¬Fits] + ∑_a c_a t` of the faithful step for every `[0,1]`-valued functional
`f (i, selected list)`: the hypothesis `hmach` of `StopIdentity.machine_stop_close` is discharged
by `levelStop_close`. -/
theorem levelStop_faithful [Nonempty (Fin m)] {lst : Finset (Fin m) → List (Fin m)}
    (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)}
    {τ : Fin m → ℝ} {cap : Fin m → ℝ} {δ : ℝ} (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)
    (G : Multigraph (Fin n) (Fin m)) (qc : ℝ) (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ}
    (ht : 0 < t) (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f) {K B Ev OB : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, ((lumpSL lst Γ Tr τ cap t).mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) =
      y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) (pos : ℕ) (hw2 : 2 < 2 ^ w)
    (f : ℕ × List (Event (Fin m)) → ℝ≥0∞) (hf : ∀ q, f q ≤ 1) :
    let L := Fintype.card (Fin m) + jx Γ Tr τ t x * Fintype.card (Fin m)
    let r := levelR K B y d L
    let ν := coins.map (gOut r pos (2 ^ w - 2)
      (fun z => Fits (lumpSL lst Γ Tr τ cap t) Ev OB z.2))
    let ε := coins (Bad r pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw (lumpSL lst Γ Tr τ cap t) K hK0 L)
        (fun z => ({z | ¬ Fits (lumpSL lst Γ Tr τ cap t) Ev OB z.2} : Set _).indicator 1 z)
    let selS : List ℕ → List (Event (Fin m)) := fun h => evsOf (lumpSL lst Γ Tr τ cap t)
      (h.take ((StopMain.bselS G K qc (lumpSL lst Γ Tr τ cap t) (jx Γ Tr τ t x) h + 1) *
        Fintype.card (Fin m)))
    let g : Option (ℕ × List ℕ) → ℝ≥0∞ := fun o => o.elim 0 fun q => f (q.1, selS q.2)
    let algY := ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      f (i, selListL lst G K qc Γ Tr τ ω x) ∂(cellLaw Γ cap)
    ∫⁻ o, g o ∂ν ≤ algY + (ε + ENNReal.ofReal (∑ a, cap a * t)) ∧
      algY ≤ ∫⁻ o, g o ∂ν + (ε + ENNReal.ofReal (∑ a, cap a * t)) := by
  intro L r ν ε
  refine machine_stop_close hlst hΓ hδ G qc hcap ht htx hτ hK0 ν ε ?_ f hf
  intro f' hf' selS' slotX g'
  obtain ⟨hC, hI, -⟩ := levelStop_close (w := w) (L := L) (Ev := Ev) (OB := OB)
    (lumpSL lst Γ Tr τ cap t) hy hd hm hK0 hK pos hw2
  have hle : ∀ o, g' o ≤ 1 := fun o => by cases o <;> simp [g', hf']
  obtain ⟨h1, h2⟩ := hC g' (measurable_of_countable g') hle
  rw [hI g'] at h1 h2
  exact ⟨h1, h2⟩

end Faithful

end

end ExactMinCut.Section10.LevelStopProg

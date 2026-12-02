import Mathlib
import ExactMinCut.Section10.LevelStopE2
import ExactMinCut.Section10.LevelStopProg

/-!
# The stopping level in the explicit edge order, per bit stream

The machine program is the unchanged `LevelStopProg.levelStop`; only the generator's slot-edge
table differs. With a table in an arbitrary order `e` (`TabInE`, e.g. the identity table of
`LevelStopE.genInE_of_id`, which needs no choice), the run theorem `levelStopE_run` states: if the
index reader stops with `i` and the slot reader with `hs` and the events fit, the program halts with
`i < K` in register `60`, the stopping batch of the relabelled data
(`StopMain.bselS (relabelG G σ) K qc (relabelS σ S) M hs`) in register `128`, record flags equal to
the `σ`-image of the standard selected forest of the relabelled data, and the quotient by that
forest (`LevelOut`). The proof is `LevelStopProg.levelStop_run` with the generator, the offsets pass
and the batch loop replaced by their explicit-order versions (`LevelStopE.genProgE_triple`,
`LevelStopE2.offProgE_triple`, `LevelStopE2.stopLoopE_T`) and the selected forest transported by
`LevelStopE2.forestE_at_bsel`.
-/

namespace ExactMinCut.Section10.LevelStopE3

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.RunProgram ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.LevelContract
  ExactMinCut.Section10.LevelForest ExactMinCut.Section10.LevelFull
  ExactMinCut.Section10.LevelStopLoop ExactMinCut.Section10.DepthProgram ExactMinCut.Section05
  ExactMinCut.Section10.RecursionProgram ExactMinCut.StopMain
  ExactMinCut.Section10.LevelStopProg ExactMinCut.Section10.LevelStopE2
  ExactMinCut.Section09.CompSched
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-! ### The tables below `H`, with the order table in the order `e` -/

/-- `ProcessProgram.TabIn` with the slot-edge table in the order `e`. -/
structure TabInE {n m : ℕ} [Nonempty (Fin m)] (e : Fin m ≃ Fin (Fintype.card (Fin m)))
    (G : Multigraph (Fin n) (Fin m)) (S : Schedule (Fin m))
    (L Ev H TO TL OR : ℕ) (M : ℕ → ℕ) : Prop where
  edges : EdgesIn G M
  edgeLay : 2 * m ≤ H
  cntLay : H + L ≤ Ev
  ord : ∀ j < m, M (OR + j) = ((slotEdgeE e j : Fin m) : ℕ)
  ordLay : OR + m ≤ H
  toLay : ∀ k < L, k % m = 0 → TO + k / m + 1 < H
  trLen : ∀ k < L, k % m = 0 →
    M (TO + k / m + 1) = M (TO + k / m) + (S.trees (k / m)).length
  trLay : ∀ k < L, k % m = 0 → TL + M (TO + k / m + 1) ≤ H
  trDat : ∀ k < L, k % m = 0 → ∀ t (ht : t < (S.trees (k / m)).length),
    M (TL + (M (TO + k / m) + t)) = ((S.trees (k / m))[t] : ℕ)

lemma genInE_of {n m : ℕ} [Nonempty (Fin m)] {e : Fin m ≃ Fin (Fintype.card (Fin m))}
    {G : Multigraph (Fin n) (Fin m)} {S : Schedule (Fin m)}
    {L Ev H TO TL OR : ℕ} {M M' : ℕ → ℕ} (hT : TabInE e G S L Ev H TO TL OR M) {hs : List ℕ}
    (hlen : hs.length = L) (hbel : ∀ a, a < H → M' a = M a)
    (hcnt : ∀ j < L, M' (H + j) = hs.getD j 0) :
    LevelStopE.GenInE e S hs Ev H TO TL OR M' ∧ EdgesIn G M' := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k hk
    rw [hcnt k (hlen ▸ hk), List.getD_eq_getElem _ _ hk]
  · have := hT.cntLay; omega
  · intro j hj
    rw [hbel _ (by have := hT.ordLay; omega)]; exact hT.ord j hj
  · have := hT.ordLay; have := hT.cntLay; omega
  · intro k hk h0
    have := hT.toLay k (hlen ▸ hk) h0; have := hT.cntLay; omega
  · intro k hk h0
    have h1 := hT.toLay k (hlen ▸ hk) h0
    rw [hbel _ h1, hbel _ (by omega)]; exact hT.trLen k (hlen ▸ hk) h0
  · intro k hk h0
    have h1 := hT.toLay k (hlen ▸ hk) h0
    rw [hbel _ h1]
    have := hT.trLay k (hlen ▸ hk) h0; have := hT.cntLay; omega
  · intro k hk h0 t ht
    have h1 := hT.toLay k (hlen ▸ hk) h0
    rw [hbel (TO + k / m) (by omega)]
    have hlen' := hT.trLen k (hlen ▸ hk) h0
    have hlay := hT.trLay k (hlen ▸ hk) h0
    rw [hbel _ (by omega)]; exact hT.trDat k (hlen ▸ hk) h0 t ht
  · intro j
    have hj := j.isLt
    have := hT.edgeLay
    rw [hbel _ (by omega), hbel _ (by omega)]
    exact hT.edges j

lemma genInE_congr {m : ℕ} [Nonempty (Fin m)] {e : Fin m ≃ Fin (Fintype.card (Fin m))}
    {S : Schedule (Fin m)} {h : List ℕ}
    {Ev H TO TL OR : ℕ} {M M' : ℕ → ℕ} (hM : ∀ x < Ev, M' x = M x)
    (hg : LevelStopE.GenInE e S h Ev H TO TL OR M) :
    LevelStopE.GenInE e S h Ev H TO TL OR M' := by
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

variable {n m : ℕ}

/-! ### (1) The run theorem -/

/-- **The stopping level on the machine, per bit stream.** -/
theorem levelStopE_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (e : Fin m ≃ Fin (Fintype.card (Fin m))) (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B OB REC Lab M Mp Nl Q : ℕ}
    {qc : ℝ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabInE e G S L Ev H TO TL OR st0.mem)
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
    (hfit : Ev + 2 * (evsOfE e S hs).length ≤ OB) :
    ∃ st' c, Run w p (levelStop n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M
        (Nat.ceil qc + 1)) st0 ω st' c ∧
      i < K ∧ st'.regs 60 = i ∧
      st'.regs 128 = StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M hs ∧
      (∀ f : Fin m, st'.mem (REC + f) = 1 ↔
        f ∈ (selF (relabelG G (sigmaOf e)) (relabelS (sigmaOf e) S) hs
          (StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M hs) i).image
          (sigmaOf e)) ∧
      LevelOut G ((selF (relabelG G (sigmaOf e)) (relabelS (sigmaOf e) S) hs
          (StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M hs) i).image
          (sigmaOf e)) Nl Q st' := by
  have hw1 : 1 ≤ w := by omega
  have hw2 : 2 < 2 ^ w := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hw1' : 1 < 2 ^ w := by omega
  have hm0 : 0 < m := Fin.pos_iff_nonempty.mpr inferInstance
  have hLay' := hLay
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLay'
  have hTw : T < 2 ^ w := by have := Nat.zero_le (K * n); omega
  set q := (evsOfE e S hs).length with hq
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
  have hT1 : TabInE e G S L Ev H TO TL OR s1.mem := by rw [hf1.mem]; exact hT
  have hsl' : slotsReader y d L (shift s1.pos ω) = some (hs, nb) := by rw [hp1]; exact hsl
  -- the counts
  obtain ⟨s2, c2, r2, hm2, hlen, -, -, hoth, hc2⟩ :=
    slots_run (p := p) hw1 hy hd hin1 h15' hHL hYL hsl' hn
  have h60b : s2.regs 60 = i := by
    obtain ⟨k, he⟩ := r2
    rw [regs_frame 60 k _ s1 _ s2 c2 he (slotsProg_not_writes 60 le_rfl), h60]
  have hbel : ∀ a, a < H → s2.mem a = s1.mem a := fun a ha => hoth a (fun j _ => by omega)
  obtain ⟨hgen, hE2⟩ := genInE_of hT1 hlen hbel hm2
  have h2mEv : 2 * m ≤ Ev := by have := hT.edgeLay; have := hT.cntLay; omega
  have hfq : Ev + 2 * q ≤ OB := hfit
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
    LevelStopE.genProgE_triple (p := p) (ω := ω) (e := e) (S := S) (h := hs) s3 hw2 hW hR3 (hm3 ▸ hgen) s3 rfl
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
  have hgen5 : LevelStopE.GenInE e S hs Ev H TO TL OR s5.mem := by
    refine genInE_congr (M := s3.mem) (fun x hx => ?_) (hm3 ▸ hgen)
    rw [hm5]; exact hlow4 x hx
  -- the offsets
  have hWo : OB + hs.length + q < 2 ^ w := by rw [hlen]; omega
  obtain ⟨k6, o6, s6, c6, he6, ⟨rfl, hOI⟩, hc6⟩ :=
    offProgE_triple (p := p) (ω := ω) e S hs s5 hR5 h133 hgen5 (by omega) hWo hw1' s5 rfl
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
  have hmem6 : s6.mem = offMemE e S hs s5.mem OB hs.length := hm6
  -- the edges survive to `s6`
  have hE6 : EdgesIn G s6.mem := by
    intro j
    have hj := j.isLt
    rw [hmem6]
    have a1 : ¬(OB ≤ 2 * (j : ℕ) ∧ 2 * (j : ℕ) < OB + hs.length) := by omega
    have a2 : ¬(OB ≤ 2 * (j : ℕ) + 1 ∧ 2 * (j : ℕ) + 1 < OB + hs.length) := by omega
    simp only [offMemE, a1, a2, ↓reduceIte]
    rw [hm5, hlow4 _ (by omega), hlow4 _ (by omega), hm3]
    exact hE2 j
  -- the event list survives to `s8`
  have hEv8 : EvIn Ev (evsOfE e S hs) s8.mem := by
    intro k hk
    have hk' : k < q := hk
    rw [hmem8, initMemUF_low hLay _ (x := Ev + 2 * k) (by omega),
      initMemUF_low hLay _ (x := Ev + 2 * k + 1) (by omega), hmem6]
    have a1 : ¬(OB ≤ Ev + 2 * k ∧ Ev + 2 * k < OB + hs.length) := by omega
    have a2 : ¬(OB ≤ Ev + 2 * k + 1 ∧ Ev + 2 * k + 1 < OB + hs.length) := by omega
    simp only [offMemE, a1, a2, ↓reduceIte]
    rw [hm5]
    exact hEv4 k hk
  -- the offset table survives to `s8`
  have hOB8 : ∀ k < hs.length, s8.mem (OB + k) = evCntE e S hs (k + 1) := by
    intro k hk
    rw [hmem8, initMemUF_low hLay _ (x := OB + k) (by omega), hmem6]
    have a1 : OB ≤ OB + k ∧ OB + k < OB + hs.length := by omega
    simp only [offMemE, a1, and_self, ↓reduceIte]
    congr 1; omega
  -- the loop invariant at batch `0`
  have hLayS : LayG (w := w) (n := n) K P Z A T Ev OB M qc (evsOfE e S hs) (evCntE e S hs)
      hs.length :=
    layG_E K P Z A T Ev OB M qc e S hs ⟨hLay, h2mEv, by omega⟩ hfq (by omega)
      (by rw [hlen, hLM]) (by have := uniformU_lt hu; omega) hn1 hM2 hw2 hqc
  have hSI : SInvG G K P Z A T Ev OB M qc (evsOfE e S hs) (evCntE e S hs) hs.length 0 s8 := by
    have hc : ComG (n := n) K P Z A T Ev OB M qc (evsOfE e S hs) (evCntE e S hs) hs.length s8 := by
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
    · rw [hr8]; simp [setRegs, stopRegs, evCntE, evsOfE]
    · rw [hr8]; simp [setRegs, stopRegs]
    · have h0 : evCntE e S hs (0 * m) = 0 := by simp [evCntE, evsOfE]
      rw [h0, List.take_zero, hmem8]
      exact encU_init G hLay hE6
  -- the batch loop
  obtain ⟨k9, o9, s9, c9, he9, ⟨rfl, h128, hEnc9, hCom9⟩, hc9⟩ :=
    stopLoopE_T (p := p) (ω := ω) G K P Z A T Ev OB M qc e S hs hLayS s8 hSI
  obtain ⟨c0', c1', c9', c10', c11', c12', c13', c21', -, -, cEv', -, -, -, -, c133', cOB'⟩ := hCom9
  have h60c : s9.regs 60 = i := by
    rw [regs_frame 60 k9 _ s8 _ s9 c9 he9 (stopLoop_not_writes 60 le_rfl (by omega) (by omega)
      (by omega) (by omega) (by omega)),
      back 60 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hreg3.2.2.2.2.2.2.2.2
  -- the selected batch and its prefix length
  set bs := StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M hs
    with hbs
  have hbM : bs ≤ M := by rw [hbs, bselS_eq]; exact StopMain.firstB_le _ _
  have hbm : (bs + 1) * m ≤ hs.length := by
    rw [hlen, hLM]; exact Nat.mul_le_mul_right m (by omega)
  have hbm1 : 1 ≤ (bs + 1) * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set O1 := evCntE e S hs ((bs + 1) * m) with hO1
  have hO1q : O1 ≤ q := cntE_le e S hs hbm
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
  set evs' := evsOfE e S (hs.take ((bs + 1) * m)) with hevs'
  have hlen' : evs'.length = O1 := rfl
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
    have h := evIn_take (evCntE e S hs ((bs + 1) * m)) cEv'
    rw [take_cntE e S hs hbm] at h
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
  have hMm : (M + 1) * m ≤ hs.length := by rw [hlen, hLM]
  have hsel : forest G i evs' = (selF (relabelG G (sigmaOf e)) (relabelS (sigmaOf e) S) hs bs
      i).image (sigmaOf e) := by
    have hx := forestE_at_bsel G K M qc e S hs hMm i
    rw [bselG_E_eq G K M qc e S hs hMm, take_cntE e S hs hbm] at hx
    exact hx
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
    rw [hlow15 _ (by omega), hlow14 _ (by omega), ← hsel]
    exact hflag13 f
  · rw [hfib, hlab14 x x.2, hlab14 y y.2, hiff, ← hsel, passes_prefix G K evs' i hiK]

/-! ### The output map and its law, in the explicit order -/

lemma length_evsOfE_eq {m : ℕ} [Nonempty (Fin m)] (e : Fin m ≃ Fin (Fintype.card (Fin m)))
    (S : Schedule (Fin m)) (h : List ℕ) :
    (evsOfE e S h).length = (evsOf (relabelS (sigmaOf e) S) h).length := by
  rw [← evsOfE_eq, List.length_map]

/-- **The explicit-order stopping level realises its output map.** Whenever the machine output map
returns `(i, hs)` (the reader stopped within `2^w − 2` bits and the events fit, measured with the
relabelled schedule), the program halts with the stopping batch of the relabelled data in register
`128`, record flags equal to the `σ`-image of the standard selected forest of the relabelled data,
and the quotient by it. -/
theorem levelStopE_gOut_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (e : Fin m ≃ Fin (Fintype.card (Fin m))) (S : Schedule (Fin m))
    {K P Z A T Ev L H TO TL OR Y B OB REC Lab M Mp Nl Q : ℕ}
    {qc : ℝ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabInE e G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hsmallS : ∀ x ∈ stopRegs n K P T M (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L = (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (hOR : OB + L ≤ REC) (hRT : REC + m ≤ T) (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w)
    (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w) {ω : ℕ → Bool} {i : ℕ} {hs : List ℕ}
    (hg : gOut (levelR K B y d L) st0.pos (2 ^ w - 2)
      (fun z => Fits (relabelS (sigmaOf e) S) Ev OB z.2) ω = some (i, hs)) :
    ∃ st' c, Run w p (levelStop n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M
        (Nat.ceil qc + 1)) st0 ω st' c ∧
      i < K ∧ st'.regs 60 = i ∧
      st'.regs 128 = StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M hs ∧
      (∀ f : Fin m, st'.mem (REC + f) = 1 ↔
        f ∈ (selF (relabelG G (sigmaOf e)) (relabelS (sigmaOf e) S) hs
          (StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M hs) i).image
          (sigmaOf e)) ∧
      LevelOut G ((selF (relabelG G (sigmaOf e)) (relabelS (sigmaOf e) S) hs
          (StopMain.bselS (relabelG G (sigmaOf e)) K qc (relabelS (sigmaOf e) S) M hs) i).image
          (sigmaOf e)) Nl Q st' := by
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
    have hfitE : Ev + 2 * (evsOfE e S hs).length ≤ OB := by
      rw [length_evsOfE_eq]; exact hfit
    exact levelStopE_run (p := p) hw G e S hy hd hin h15 hT hLay hsmall hsmallS hHL hYL h64 h65
      hBw hB1 hZL hLM hCL hOR hRT hn1 hM2 hqc h2T hu hsl (by omega) hfitE

/-- **The law of the explicit-order stopping level.** The slot means read in the order `e` are the
standard means of the relabelled schedule, so the machine output map is `Close` to the ideal output
whose law is exactly `levelLaw (relabelS σ S)`, within `P[Bad] + P[¬Fits]`. -/
theorem levelStopE_close [Nonempty (Fin m)] (e : Fin m ≃ Fin (Fintype.card (Fin m)))
    (S : Schedule (Fin m)) {K B L Ev OB : ℕ}
    {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdgeE e k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) (pos : ℕ) (hw2 : 2 < 2 ^ w) :
    let r := levelR K B y d L
    let P : ℕ × List ℕ → Prop := fun z => Fits (relabelS (sigmaOf e) S) Ev OB z.2
    Close (coins.map (gOut r pos (2 ^ w - 2) P)) (coins.map (rOut r pos))
        (coins (Bad r pos (2 ^ w - 2)) +
          Probability.Ex (levelLaw (relabelS (sigmaOf e) S) K hK0 L)
            (fun z => ({z | ¬ Fits (relabelS (sigmaOf e) S) Ev OB z.2} : Set _).indicator 1 z)) ∧
      (∀ f : Option (ℕ × List ℕ) → ℝ≥0∞, ∫⁻ z, f z ∂(coins.map (rOut r pos)) =
        Probability.Ex (levelLaw (relabelS (sigmaOf e) S) K hK0 L) (fun a => f (some a))) ∧
      coins (Bad r pos (2 ^ w - 2)) ≤ EBits r / (2 ^ w - 2 : ℕ) := by
  have hm' : ∀ k, ((relabelS (sigmaOf e) S).mean (slotBatch (E := Fin m) k)
      (slotEdge k) : ℝ) = y k / d k := by
    intro k
    simp only [relabelS]
    rw [sigma_slotEdge]
    exact hm k
  exact levelStop_close (w := w) (L := L) (Ev := Ev) (OB := OB) (relabelS (sigmaOf e) S) hy hd hm'
    hK0 hK pos hw2

end

end ExactMinCut.Section10.LevelStopE3

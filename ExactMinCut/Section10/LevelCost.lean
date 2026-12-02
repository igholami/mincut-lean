import Mathlib
import ExactMinCut.Section10.LevelStopProg

/-!
# The cost of one §10 stopping level on the machine

Paper reference: §10.1 (cost of one recursive step), §10.3.

`LevelStopProg.levelStop_run` proves that the stopping level `levelStop` halts on every bit stream
on which the level reader stops within the word bound and the events fit, but hides the cost of
the run. This file makes the cost explicit and takes its expectation over the fair bits.

* `levelStop_run_cost` (**per bit stream**): the same run as `levelStop_run`, with
  `cost ≤ 40·(index bits) + 190·(slot bits) + q · lvlPerEv n K M + lvlConst n m K M L`, where
  `q = |evsOf S hs|` is the number of generated events.
* `levelStop_cost` (**expected cost on the good event**): with `good` the event that the level
  reader stops after fewer than `2^w − 2` bits with events that fit,
  `∫ 1_good · haltCost ≤ 190·EBits(levelR) + lvlPerEv · E_slot[q] + lvlConst`.
* `levelStop_cost_explicit`: the same with `EBits` and `E_slot[q]` evaluated:
  `190·(B/(K·q₂(B)) + ∑_{k<L}(9 y_k/d_k + 11)) + lvlPerEv · ∑_{k<L}(trLen_k + mean_k) + lvlConst`.

**Honest scope.** The bound is the verified one, not the paper's `O(m + vK²)`: the stopping loop's
verified bound charges every batch with all `q` events (`(M + 1)·q` term in `lvlPerEv`), the
union–find has no path compression, and the schedule tables are inputs. The cost is controlled only
on the good event; off it (probability `≤ P[Bad] + P[¬Fits]`, `levelStop_close`) no halting claim
is made.
-/

namespace ExactMinCut.Section10.LevelCost

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.RunProgram ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.LevelContract
  ExactMinCut.Section10.LevelForest ExactMinCut.Section10.LevelFull
  ExactMinCut.Section10.LevelStopLoop ExactMinCut.Section10.DepthProgram ExactMinCut.Section05
  ExactMinCut.Section10.RecursionProgram ExactMinCut.StopMain ExactMinCut.Section10.LevelStopProg
open ExactMinCut.Probability (hist)
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-! ### The cost constants -/

/-- The per-event cost of one stopping level: generation (`34`), the batch loop (every one of the
`M + 1` batches is charged with all events) and the recording run. -/
def lvlPerEv (n K M : ℕ) : ℕ :=
  34 + (M + 1) * (evCostU n K + 26) + (recPreCost n + evCostU n K + 27)

/-- The event-independent cost of one stopping level. -/
def lvlConst (n m K M L : ℕ) : ℕ :=
  171 * L + (m * 12 + K * m * 12 + K * n * 28 + 57) + ((M + 1) * (n * 18 + 74) + 4) +
    recAllCost n m K 0 + n * (14 * Nat.log 2 n + 34) + (n * 80 + m * 44) + 300

lemma stop_cost_split {n : ℕ} (K M q : ℕ) :
    (M + 1) * (stepCost (n := n) K q + 4) + 4 =
      q * ((M + 1) * (evCostU n K + 26)) + ((M + 1) * (n * 18 + 74) + 4) := by
  unfold stepCost; ring

lemma recAllCost_le (n m K : ℕ) {a q : ℕ} (h : a ≤ q) :
    recAllCost n m K a ≤ q * (recPreCost n + evCostU n K + 27) + recAllCost n m K 0 := by
  have := Nat.mul_le_mul_right (recPreCost n + evCostU n K + 27) h
  unfold recAllCost; omega

lemma lvlPerEv_mul (n K M q : ℕ) :
    q * lvlPerEv n K M = q * 34 + q * ((M + 1) * (evCostU n K + 26)) +
      q * (recPreCost n + evCostU n K + 27) := by
  unfold lvlPerEv; ring

variable {n m : ℕ}

/-! ### The run with its cost -/

/-- **The stopping level on the machine, per bit stream, with its cost.** As `levelStop_run`, and
the run costs at most `40·ni + 190·nb + q·lvlPerEv n K M + lvlConst n m K M L`, where `ni`, `nb`
are the bits read by the index and slot readers and `q` the number of events. -/
theorem levelStop_run_cost [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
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
      LevelOut G (selF G S hs (StopMain.bselS G K qc S M hs) i) Nl Q st' ∧
      c ≤ 40 * ni + 190 * nb + (evsOf S hs).length * lvlPerEv n K M + lvlConst n m K M L := by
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
    ⟨cc, π, h81, hNl, hsurj, fun x y => ?_, hout⟩, ?_⟩
  · rw [regs_frame 60 k15 _ s14 _ s15 c15 he15 contractProg_not_writes,
      regs_frame 60 k14 _ s13 _ s14 c14 he14 rootsProg_not_writes, h60d]
  · rw [regs_frame 128 k15 _ s14 _ s15 c15 he15 (contractProg_not_writes' (by omega)),
      regs_frame 128 k14 _ s13 _ s14 c14 he14 (rootsProg_not_writes' (by omega)), h128d]
  · have hf := f.isLt
    rw [hlow15 _ (by omega), hlow14 _ (by omega), hsel]
    exact hflag13 f
  · rw [hfib, hlab14 x x.2, hlab14 y y.2, hiff, selF_joined G K S hs bs hiK]
  · -- the cost
    simp only [procRegsU, stopRegs, List.length_cons, List.length_nil] at hc3 hc8
    simp only [List.length_singleton] at hc5
    rw [hlen] at hc4 hc6
    rw [← hq] at hc4 hc9
    have h9 := stop_cost_split (n := n) K M q
    have h13 : recAllCost n m K evs'.length ≤
        q * (recPreCost n + evCostU n K + 27) + recAllCost n m K 0 :=
      recAllCost_le n m K (hlen'.trans_le hO1q)
    have hsz : pfxE.size = 10 := rfl
    have hpe := lvlPerEv_mul n K M q
    simp only [Expr.size]
    rw [hsz]
    unfold lvlConst
    omega

/-! ### The expected cost -/

/-- The expectation of a function of the slot history under the level law is its expectation
under the slot law (the index is independent and unused). -/
lemma Ex_levelLaw_snd [Nonempty (Fin m)] (S : Schedule (Fin m)) {K : ℕ} (hK0 : 0 < K) (L : ℕ)
    (g : List ℕ → ℝ≥0∞) :
    Probability.Ex (levelLaw S K hK0 L) (fun z => g z.2) =
      Probability.Ex (hist (slotLawS S) L) g := by
  rw [Ex_levelLaw]
  congr 1
  funext hs
  simp only
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ENNReal.inv_mul_cancel_left (by exact_mod_cast hK0.ne') (ENNReal.natCast_ne_top K)

/-- The good event of the level: the level reader stops after fewer than `2^w − 2` bits and the
events of the sampled history fit below the offset table. -/
def goodL [Nonempty (Fin m)] (w : ℕ) (S : Schedule (Fin m)) (K B : ℕ) (y d : ℕ → ℝ)
    (L Ev OB pos : ℕ) : Set (ℕ → Bool) :=
  {ω | ∃ i hs nn, levelR K B y d L (shift pos ω) = some ((i, hs), nn) ∧ nn < 2 ^ w - 2 ∧
    Fits S Ev OB hs}

/-- **Expected cost of the stopping level on its good event.** Under the hypotheses of
`levelStop_run` (which do not depend on the bit stream), the expected cost of `levelStop` on the
good event is at most `190·EBits(levelR) + lvlPerEv · E_slot[q] + lvlConst`, with `q` the number
of events. -/
theorem levelStop_cost [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B OB REC Lab M Mp Nl Q : ℕ}
    {qc : ℝ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hsmallS : ∀ x ∈ stopRegs n K P T M (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L = (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (hOR : OB + L ≤ REC) (hRT : REC + m ≤ T) (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w)
    (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w) :
    ∫⁻ ω, (goodL w S K B y d L Ev OB st0.pos).indicator
        (haltCost w p (levelStop n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M
          (Nat.ceil qc + 1)) st0) ω ∂coins ≤
      190 * EBits (levelR K B y d L) +
        (lvlPerEv n K M : ℝ≥0∞) *
          Probability.Ex (hist (slotLawS S) L) (fun hs => ((evsOf S hs).length : ℝ≥0∞)) +
        (lvlConst n m K M L : ℝ≥0∞) := by
  set R := levelR K B y d L
  have hlaw : R.HasLaw (levelLaw S K hK0 L) := hasLaw_levelR S hK0 hK hy hd hm
  set Cq : ℝ≥0∞ := (lvlPerEv n K M : ℝ≥0∞)
  set D : ℝ≥0∞ := (lvlConst n m K M L : ℝ≥0∞)
  set g := outFun R st0.pos (fun z => ((evsOf S z.2).length : ℝ≥0∞))
  have hpt : ∀ ω, (goodL w S K B y d L Ev OB st0.pos).indicator
      (haltCost w p (levelStop n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M
        (Nat.ceil qc + 1)) st0) ω ≤ 190 * R.bits (shift st0.pos ω) + Cq * g ω + D := by
    intro ω
    by_cases hg : ω ∈ goodL w S K B y d L Ev OB st0.pos
    · rw [Set.indicator_of_mem hg]
      obtain ⟨i, hs, nn, h, hlt, hfit⟩ := hg
      obtain ⟨i'', ni, m2, hu, hc, rfl⟩ := bind_eq_some.1 h
      obtain ⟨hs'', hsl, hx⟩ := map_eq_some.1 hc
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
      subst hx1; subst hx2
      rw [shift_shift] at hsl
      obtain ⟨st', c, ⟨k, he⟩, -, -, -, -, -, hcost⟩ := levelStop_run_cost (p := p) hw G S hy hd
        hin h15 hT hLay hsmall hsmallS hHL hYL h64 h65 hBw hB1 hZL hLM hCL hOR hRT hn1 hM2 hqc
        h2T hu hsl (by omega) hfit
      rw [haltCost_eq he, bits_of_some h, show g ω = _ from outFun_eq h]
      have : (c : ℝ≥0∞) ≤ ((190 * (ni + m2) + (evsOf S hs).length * lvlPerEv n K M +
          lvlConst n m K M L : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega)
      refine this.trans (le_of_eq ?_)
      simp only [Cq, D]; push_cast; ring
    · rw [Set.indicator_of_notMem hg]; exact bot_le
  have hmb : Measurable fun ω => R.bits (shift st0.pos ω) :=
    (measurable_bits hlaw.1).comp (measurable_shift st0.pos)
  have hmg : Measurable g := measurable_outFun hlaw.1 st0.pos _
  calc _ ≤ ∫⁻ ω, (190 * R.bits (shift st0.pos ω) + Cq * g ω + D) ∂coins := lintegral_mono hpt
    _ = 190 * EBits R + Cq * Probability.Ex (levelLaw S K hK0 L)
          (fun z => ((evsOf S z.2).length : ℝ≥0∞)) + D := by
      rw [lintegral_add_right _ measurable_const,
        lintegral_add_left (hmb.const_mul _) _, lintegral_const_mul _ hmb,
        lintegral_const_mul _ hmg, lintegral_shift st0.pos (measurable_bits hlaw.1),
        lintegral_outFun hlaw st0.pos]
      simp [EBits]
    _ = _ := by rw [Ex_levelLaw_snd S hK0 L (fun hs => ((evsOf S hs).length : ℝ≥0∞))]

/-- The expected bits of the level reader: the index bits plus the slot bits. -/
lemma EBits_levelR [Nonempty (Fin m)] (S : Schedule (Fin m)) {K B L : ℕ} (hK0 : 0 < K)
    (hK : K ≤ 2 ^ B) {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k) :
    EBits (levelR K B y d L) ≤ B * ((K : ℝ≥0∞) * q2 B)⁻¹ +
      ∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11) := by
  have hsl : (slotsReader y d L).HasLaw (hist (slotLawS S) L) := slots_slotLawS S hy hd hm L
  rw [levelR, EBits_bind (g := fun i => map (fun hs => (i, hs)) (slotsReader y d L))
    (hasLaw_uniformU hK0 hK) (fun _ => (hasLaw_map _ hsl).1)]
  simp_rw [EBits_map _ hsl]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  gcongr
  · exact EBits_uniformU hK0 hK
  · exact EBits_slotsReader hy hd L

/-- **Expected cost of the stopping level on its good event, explicit.**
`190·(B/(K q₂(B)) + ∑_{k<L}(9 y_k/d_k + 11)) + lvlPerEv · ∑_{k<L}(trLen_k + mean_k) + lvlConst`:
the index and slot bits, the expected number of events (initial-tree insertions plus expected
occurrences), and the event-independent part. -/
theorem levelStop_cost_explicit [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B OB REC Lab M Mp Nl Q : ℕ}
    {qc : ℝ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hsmallS : ∀ x ∈ stopRegs n K P T M (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L = (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (hOR : OB + L ≤ REC) (hRT : REC + m ≤ T) (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w)
    (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w) :
    ∫⁻ ω, (goodL w S K B y d L Ev OB st0.pos).indicator
        (haltCost w p (levelStop n m K P Z A T Ev L H TO TL OR OB REC Lab Mp Nl Q M
          (Nat.ceil qc + 1)) st0) ω ∂coins ≤
      190 * (B * ((K : ℝ≥0∞) * q2 B)⁻¹ +
          ∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) +
        (lvlPerEv n K M : ℝ≥0∞) *
          ∑ k ∈ Finset.range L, (((trLen S k : ℕ) : ℝ≥0∞) +
            ENNReal.ofReal (S.mean (slotBatch (E := Fin m) k) (slotEdge k))) +
        (lvlConst n m K M L : ℝ≥0∞) := by
  refine (levelStop_cost (p := p) hw G S hy hd hm hK0 hK hin h15 hT hLay hsmall hsmallS hHL hYL
    h64 h65 hBw hB1 hZL hLM hCL hOR hRT hn1 hM2 hqc h2T).trans ?_
  rw [Ex_len_evsOf S L]
  gcongr
  exact EBits_levelR S hK0 hK hy hd hm

end

end ExactMinCut.Section10.LevelCost

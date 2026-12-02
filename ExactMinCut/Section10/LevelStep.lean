import Mathlib
import ExactMinCut.Section10.LevelChain4
import ExactMinCut.Section10.LevelCostE
import ExactMinCut.Section10.DepthConcrete2

/-!
# One level step: the table chain followed by the stopping level

`levelStep = levelPre ; levelStop` is one program. `levelPre` is `LevelChain4.chainL` with
`Ln = (M + 1) m` slots, followed by the registers `64 = K`, `65 = Bk` of the index reader.
`levelStop` is `LevelStopProg.levelStop`, reading the chain's tables (`TO`, `TL`, the order table
`ORD`) with `L = (M + 1) m` and horizon `M`.

## Results

* `levelPre_run`: on a bit stream where the priority reader succeeds without overflow (list `l`,
  `nb` bits), and under the level's hypothesis `t₀ < τ f` on the trees, `levelPre` halts. Its
  final state satisfies every state hypothesis of `levelStopE_outMap_close`,
  `levelStopE_outMap_faithful` and `levelStopE_run_cost` for `e = eId`, `lst = idL`,
  `Γ = gridSet 1 D` and the schedule `SGl = relabelS σ⁻¹ SLl`: `SlotIn`, register `15 = 0`,
  `TabInE`, registers `64`, `65`, `hy`, `hd`, `hm`. Its position is `st.pos + nb` and its cost is
  explicitly bounded.
* `levelStep_run_cost`: on the good event of both stages (priority reader; index reader
  `uniformU`; slot reader within `2^w − 2` bits; events fit), `levelStep` halts with the selected
  index and forest flags. Its cost is at most the chain's bound plus
  `40·ni + 190·ns + q·lvlPerEv + lvlConst` (`LevelCostE.levelStopE_run_cost`).
* `levelStep_faithful`: if the horizon `M` equals `AllCells.jx …` for the drawn tree times (the
  faithful theorem's `M`, so `L = m + M·m = (M + 1) m`), then for every `[0,1]`-valued functional
  `φ` of (index, forest) the stopping level's output law from the state `levelPre` reaches is
  within `2·levelErr + Σ_a cap a · t₀` of the faithful stop-exact step on `G`, in both directions
  (`DepthConcrete2.levelStopE_outMap_faithful`). Here `levelErr = P[Bad] + P[¬Fits]`.

## Not done

* **The unconditional law of `levelStep`** (a `Close` statement for the whole program under fair
  bits via `DepthClose.seq_close`, with priorities drawn from `priLaw m`) is not proved. Three
  obstacles:
  1. The horizon `M = jx (τ_l)` and the condition `t₀ < τ_l f` depend on the drawn priorities `l`.
     A single program has one constant `M`, so `levelStep_faithful` holds only on the event
     `M = jx (τ_l)`. The machine does not compute `jx`, and `levelStop` takes `M` as a constant.
  2. On draws with some tree time `≤ t₀`, `levelPre` is not shown to produce `levelStop`'s
     inputs. `seq_close` asks for closeness from every reachable state, so it needs a variant
     with an exceptional set, plus a tail bound
     `P[∃ f, 2^{R_f} cap_f ≥ 1024K/t₀] ≤ Σ_f 2 cap_f t₀ / 1024K`.
  3. The chain's priority output law needs a refinement statement for the whole chain on good
     lists (only `priProg` has one, `LevelInputs.priProg_refines`).
* The per-level target consumed by `DepthClose.DepthHypClose` (`lev r g`) is not instantiated.
-/

namespace ExactMinCut.Section10.LevelStep

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.DepthProgram ExactMinCut.Section05
  ExactMinCut.Section10.RecursionProgram ExactMinCut.StopMain
  ExactMinCut.Section10.LevelStopProg ExactMinCut.Section09.CompSched
  ExactMinCut.Section10.LevelStopE3 ExactMinCut.Section10.LevelCost
  ExactMinCut.Section09.TieBreak ExactMinCut.Section10.LevelContract
  ExactMinCut.Section08.RunProgram ExactMinCut.Section09.EventGen
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section10.LevelForest
  ExactMinCut.Section10.LevelFull ExactMinCut.Section10.LevelStopLoop
  ExactMinCut.Section10.LevelStopE2 ExactMinCut.Section10.DepthConcrete
  ExactMinCut.Section10.DepthRun
open ExactMinCut.Section10.LevelChain4 (chainL chainL_run)
open ExactMinCut.Section10.LevelInputs (priR)
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-- The schedule the level runs on: the relabelled lumped schedule of
`DepthConcrete2.levelStopE_outMap_faithful` with `e = eId`, `lst = idL`, `Γ = gridSet 1 D`. -/
def SGl {m : ℕ} [Nonempty (Fin m)] (D : ℕ) (Tr : Finset (Fin m)) (τ : Fin m → ℝ)
    (cap : Fin m → ℝ) (t₀ : ℝ) : Schedule (Fin m) :=
  relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
    (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
      (fun _ : Fin m => gridSet 1 D)
      (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
      (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
      (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀)

/-- The lumped schedule of the relabelled parameters (`S'` of `levelStopE_outMap_faithful`);
`SGl = relabelS σ⁻¹ SLl`. -/
def SLl {m : ℕ} [Nonempty (Fin m)] (D : ℕ) (Tr : Finset (Fin m)) (τ : Fin m → ℝ)
    (cap : Fin m → ℝ) (t₀ : ℝ) : Schedule (Fin m) :=
  lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
    (fun _ : Fin m => gridSet 1 D)
    (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
    (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
    (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀

/-- The prefix of a level step: the table chain with `Ln = (M + 1) m` slots, then the registers
`64 = K`, `65 = Bk` of the slot sampler's index reader. -/
def levelPre (m FB CB PB B RB D E0 K M ONE Y DVA H Bk : ℕ) (z₀ : ℤ) : Stmt :=
  .seq (chainL m FB CB PB B RB D E0 K M ONE ((M + 1) * m) Y DVA H z₀) (setL [(64, K), (65, Bk)])

/-- **One level step as one program**: `levelPre ; levelStop`, the stopping level reading the
tables the chain wrote (`TO`, `TL` of the chain, order table `ORD`, `L = (M + 1) m`). -/
def levelStep (n m FB CB PB B RB D E0 K M ONE Y DVA H Bk P Z A T Ev ORD OB REC Lab Mp Nl Q c1 : ℕ)
    (z₀ : ℤ) : Stmt :=
  .seq (levelPre m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀)
    (levelStop n m K P Z A T Ev ((M + 1) * m) H (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7)
      (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD OB REC Lab Mp Nl Q M c1)

lemma div_le_of_lt_succ_mul {m M i : ℕ} (hi : i < (M + 1) * m) : i / m ≤ M := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hi
    · exact h
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 hi)

/-- **The prefix establishes the stopping level's inputs.** On a bit stream where the priority
reader succeeds without overflow (`l`, `nb` bits), with the level's hypothesis `t₀ < τ f` on the
trees, `levelPre` halts in a state satisfying every state hypothesis of `levelStopE_outMap_close`
/ `levelStopE_outMap_faithful` / `levelStopE_run_cost` (`SlotIn`, register `15 = 0`, `TabInE` for
`SGl`, registers `64`, `65`), with `hy`, `hd`, `hm` for `SGl`, `L = (M + 1) m`, position
`st.pos + nb` and an explicit cost bound. -/
theorem levelPre_run (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    (hfl : ∀ f, f < m → st.mem (FB + f) = fl f)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hτ0 : ∀ f ∈ Tr, t₀ < τ f)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev) :
    ∃ st1 c1 y d, Run w p (levelPre m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀) st ω st1 c1 ∧
      SlotIn ((M + 1) * m) H Y y d st1 ∧ st1.regs 15 = 0 ∧
      TabInE LevelStopE.eId Gr (SGl D Tr τ cap t₀) ((M + 1) * m) Ev H
        (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        ORD st1.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((SGl D Tr τ cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st1.regs 64 = K ∧ st1.regs 65 = Bk ∧ st1.pos = st.pos + nb ∧
      c1 ≤ 9 * nb + (13 * nb + 60) * m + (45 * m + 30) * m + 13 * (1024 * K * (2 * D)) +
        13 * E0 + M * (26 * D + 13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 218) + 64 * M +
        84 * ((M + 1) * m) + m * (13 * (D + 1 + D) + 40) +
        (13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 80) * ((M + 1) * m) + 182 * m + 1108 := by
  obtain ⟨s1, c, y, d, q, hin, h15, hT, hy, hd, hm, hpos, hc⟩ :=
    chainL_run (p := p) (ω := ω) (Ln := (M + 1) * m) hw Gr st hl hn hfl hcapm hONE hdv edges ord
      hTr hτ hcap hcapT hD hK ht₀ hτ0 hz₀ hz₀' hE (fun i hi => div_le_of_lt_succ_mul hi) hN hE0w
      hSw hTop hRBw hY hHw hOF hFP hPB hCB hRY hONEc hDVc hH hHE
  have hKw : K < 2 ^ w := by
    have : K ≤ 1024 * K * (2 * D) := by nlinarith
    omega
  have qg := LevelChain.setL_run (w := w) (p := p) (ω := ω) [(64, K), (65, Bk)] s1 (by
    intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> simpa)
  obtain ⟨r16, r17, r18, rone, rys, rds⟩ := hin
  refine ⟨_, _, y, d, q.seq qg, ⟨?_, ?_, ?_, ?_, rys, rds⟩, ?_, hT, hy, hd, hm, ?_, ?_, hpos, ?_⟩
  · simp [setRegs, r16]
  · simp [setRegs, r17]
  · simp [setRegs, r18]
  · simpa [setRegs] using rone
  · simp [setRegs, h15]
  · simp [setRegs]
  · simp [setRegs]
  · simp only [List.length_cons, List.length_nil]; omega

theorem levelStep_run_cost (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    (hfl : ∀ f, f < m → st.mem (FB + f) = fl f)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hτ0 : ∀ f ∈ Tr, t₀ < τ f)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev) 
    -- the stopping level's layout
    {P Z A T OB REC Lab Mp Nl Q : ℕ} {qc : ℝ}
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev ((M + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD,
      x.2 < 2 ^ w)
    (hsmallS : ∀ x ∈ stopRegs n K P T M (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hBw : 2 ^ Bk < 2 ^ w) (hB1 : 1 ≤ Bk) (hZL : Z + K * n ≤ Lab)
    (hCL : CLay w n m Lab Mp Nl Q) (hOR : OB + (M + 1) * m ≤ REC) (hRT : REC + m ≤ T)
    (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w) (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w) :
    ∃ st1 c1 y d, Run w p (levelPre m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀) st ω st1 c1 ∧
      st1.pos = st.pos + nb ∧
      c1 ≤ 9 * nb + (13 * nb + 60) * m + (45 * m + 30) * m + 13 * (1024 * K * (2 * D)) +
        13 * E0 + M * (26 * D + 13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 218) + 64 * M +
        84 * ((M + 1) * m) + m * (13 * (D + 1 + D) + 40) +
        (13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 80) * ((M + 1) * m) + 182 * m + 1108 ∧
      (∀ k, ((SGl D Tr τ cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      ∀ {i ni ns : ℕ} {hs : List ℕ}, uniformU K Bk (shift st1.pos ω) = some (i, ni) →
        slotsReader y d ((M + 1) * m) (shift (st1.pos + ni) ω) = some (hs, ns) →
        ns + 2 < 2 ^ w →
        Ev + 2 * (evsOfE LevelStopE.eId (SGl D Tr τ cap t₀) hs).length ≤ OB →
        ∃ st' c, Run w p (levelStep n m FB CB PB B RB D E0 K M ONE Y DVA H Bk P Z A T Ev ORD OB REC
            Lab Mp Nl Q (Nat.ceil qc + 1) z₀) st ω st' c ∧ i < K ∧ st'.regs 60 = i ∧
          (∀ f : Fin m, st'.mem (REC + f) = 1 ↔
            f ∈ (selF (relabelG Gr (sigmaOf LevelStopE.eId)) (relabelS (sigmaOf LevelStopE.eId)
              (SGl D Tr τ cap t₀)) hs (StopMain.bselS (relabelG Gr (sigmaOf LevelStopE.eId)) K qc
                (relabelS (sigmaOf LevelStopE.eId) (SGl D Tr τ cap t₀)) M hs) i).image
              (sigmaOf LevelStopE.eId)) ∧
          c ≤ c1 + 40 * ni + 190 * ns +
            (evsOfE LevelStopE.eId (SGl D Tr τ cap t₀) hs).length * lvlPerEv n K M +
            lvlConst n m K M ((M + 1) * m) + 1 := by
  obtain ⟨st1, c1, y, d, q1, hin, h15, hT, hy, hd, hm, h64, h65, hpos, hc1⟩ :=
    levelPre_run (p := p) hw Gr st hl hn hfl hcapm hONE hdv edges ord hTr hτ hcap hcapT hD hK ht₀
      hτ0 hz₀ hz₀' hE hN hE0w hSw hTop hRBw hY hHw hBk hOF hFP hPB hCB hRY hONEc hDVc hH hHE
  refine ⟨st1, c1, y, d, q1, hpos, hc1, hm, fun {i ni ns hs} hu hsl hns hfit => ?_⟩
  obtain ⟨st', c, q2, hiK, h60, -, hflag, -, hc⟩ :=
    LevelCostE.levelStopE_run_cost (p := p) (qc := qc) hw Gr LevelStopE.eId (SGl D Tr τ cap t₀)
      hy hd hin h15 hT hLay hsmall hsmallS (by omega) hY h64 h65 hBw hB1 hZL rfl hCL hOR hRT hn1
      hM2 hqc h2T hu hsl hns hfit
  exact ⟨st', _, q1.seq q2, hiK, h60, hflag, by omega⟩


/-- The level's error term `P[Bad] + P[¬Fits]` of `levelStopE_outMap_faithful`, for the slot
reader `levelR K Bk y d L` started at position `pos` and the (unrelabelled) schedule `S'`. -/
def levelErr (K Bk : ℕ) (y d : ℕ → ℝ) (L Ev OB pos : ℕ) {m : ℕ} [Nonempty (Fin m)] (hK : 0 < K)
    (S' : Schedule (Fin m)) : ℝ≥0∞ :=
  coins (Bad (levelR K Bk y d L) pos (2 ^ w - 2)) +
    ExactMinCut.Probability.Ex (levelLaw S' K hK L)
      (fun z => ({z | ¬ Fits S' Ev OB z.2} : Set _).indicator 1 z)

theorem levelStep_faithful (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    (hfl : ∀ f, f < m → st.mem (FB + f) = fl f)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hτ0 : ∀ f ∈ Tr, t₀ < τ f)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev) 
    -- the stopping level's layout
    {P Z A T OB REC Lab Mp Nl Q : ℕ} {qc : ℝ}
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev ((M + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD,
      x.2 < 2 ^ w)
    (hsmallS : ∀ x ∈ stopRegs n K P T M (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hKB : K ≤ 2 ^ Bk) (hBw : 2 ^ Bk < 2 ^ w) (hB1 : 1 ≤ Bk) (hZL : Z + K * n ≤ Lab)
    (hCL : CLay w n m Lab Mp Nl Q) (hOR : OB + (M + 1) * m ≤ REC) (hRT : REC + m ≤ T)
    (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w) (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w)
    (hHL : H + (M + 1) * m < 2 ^ w)
    -- the horizon: `M` is the number of batches up to `x`
    {x : ℝ} (htx : t₀ ≤ x)
    (hMjx : M = AllCells.jx (fun _ : Fin m => gridSet 1 D)
      (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
      (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b)) t₀ x)
    (φ : ℕ × Finset (Fin m) → ℝ≥0∞) (hφ : ∀ q, φ q ≤ 1) :
    ∃ st1 c1, Run w p (levelPre m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀) st ω st1 c1 ∧
      st1.pos = st.pos + nb ∧ ∃ y d : ℕ → ℝ,
      (∫⁻ o, (fun o : Option (ℕ × Finset (Fin m)) => o.elim 0 φ) o ∂(coins.map
          (outMap w p (levelStop n m K P Z A T Ev ((M + 1) * m) H
            (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
            ORD OB REC Lab Mp Nl Q M (Nat.ceil qc + 1)) st1 (DepthConcrete.selAbs m REC))) ≤
        (∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
          φ (i, forest Gr i (LevelStopE4.selListO (slotEdgeE LevelStopE.eId) idL
            (fun _ : Fin m => gridSet 1 D) Tr τ
            (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))).symm (fun s => s.toList))
            Gr K qc c x)) ∂(AllCells.cellLaw (fun _ : Fin m => gridSet 1 D) cap)) +
          (levelErr (w := w) K Bk y d ((M + 1) * m) Ev OB st1.pos hK
              (SLl D Tr τ cap t₀) +
            levelErr (w := w) K Bk y d ((M + 1) * m) Ev OB st1.pos hK
              (SLl D Tr τ cap t₀) +
            ENNReal.ofReal (∑ a, cap a * t₀))) ∧
      (∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
          φ (i, forest Gr i (LevelStopE4.selListO (slotEdgeE LevelStopE.eId) idL
            (fun _ : Fin m => gridSet 1 D) Tr τ
            (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))).symm (fun s => s.toList))
            Gr K qc c x)) ∂(AllCells.cellLaw (fun _ : Fin m => gridSet 1 D) cap)) ≤
        (∫⁻ o, (fun o : Option (ℕ × Finset (Fin m)) => o.elim 0 φ) o ∂(coins.map
          (outMap w p (levelStop n m K P Z A T Ev ((M + 1) * m) H
            (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
            ORD OB REC Lab Mp Nl Q M (Nat.ceil qc + 1)) st1 (DepthConcrete.selAbs m REC)))) +
          (levelErr (w := w) K Bk y d ((M + 1) * m) Ev OB st1.pos hK
              (SLl D Tr τ cap t₀) +
            levelErr (w := w) K Bk y d ((M + 1) * m) Ev OB st1.pos hK
              (SLl D Tr τ cap t₀) +
            ENNReal.ofReal (∑ a, cap a * t₀)) := by
  obtain ⟨st1, c1, y, d, q1, hin, h15, hT, hy, hd, hm, h64, h65, hpos, -⟩ :=
    levelPre_run (p := p) hw Gr st hl hn hfl hcapm hONE hdv edges ord hTr hτ hcap hcapT hD hK ht₀
      hτ0 hz₀ hz₀' hE hN hE0w hSw hTop hRBw hY hHw hBk hOF hFP hPB hCB hRY hONEc hDVc hH hHE
  refine ⟨st1, c1, q1, hpos, y, d, ?_⟩
  have key := DepthConcrete2.levelStopE_outMap_faithful (p := p) (n := n) hw LevelStopE.eId
    (lst := idL) (fun s a => mem_idL s a) (Γ := fun _ : Fin m => gridSet 1 D) (Tr := Tr) (τ := τ)
    (cap := cap) (δ := 1 / ((D : ℝ) + 1)) (fun _ => isGrid_gridSet one_pos hD)
    (by rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
        linarith) Gr qc hcap ht₀ htx hτ0 (K := K) (P := P) (Z := Z) (A := A) (T := T) (Ev := Ev)
    (H := H) (TO := B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7)
    (TL := B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) (OR := ORD) (Y := Y) (B := Bk) (OB := OB)
    (REC := REC) (Lab := Lab) (Mp := Mp) (Nl := Nl) (Q := Q) hy hd hm hK hKB (st0 := st1) φ hφ
  simp only at key
  rw [← hMjx, show Fintype.card (Fin m) + M * Fintype.card (Fin m) = (M + 1) * m by
    simp [Fintype.card_fin]; ring] at key
  exact key hin h15 hT hLay hsmall hsmallS hHL hY h64 h65 hBw hB1 hZL hCL hOR hRT hn1 hM2
    hqc h2T

end

end ExactMinCut.Section10.LevelStep

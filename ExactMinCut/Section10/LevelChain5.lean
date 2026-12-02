import Mathlib
import ExactMinCut.Section10.LevelChain4
import ExactMinCut.Section10.MSTStage

/-!
# The level table chain, part 5: the initial tree computed on the machine

`LevelChain4.chainL` takes the initial-tree flags at `FB` as an input. `chainM` computes them:
after sampling the priorities (`LevelInputs.priProg`), it runs `MSTStage.mstStage`, which writes
`FB + f = [f ∈ MSTMain.mstSel Gr K (List.finRange m) (R, ·)]` for the sampled priorities
`R f = l[f]`, and then continues exactly as `chainL` (`frontB`, the zero group pointer, `midC`,
`tablesK`, `meansStage`, the slot registers).

**Layout of the stage's scratch.** The sorted array and the vertex labels of `mstStage` go to
`[B, B + m + n)` (`OA = B`, `LB = B + m`) and its denominators to real `[RB, RB + m)` (`TD = RB`).
`frontB` and the later stages overwrite these regions before reading them. New hypotheses:
`2m ≤ ORD` (the edge array lies below the identity table) and `B + m + n < 2^w`.

* `chainM_runP`: the conclusions of `LevelStepLaw.chainL_runP` (`LevelChain4.chainL_run` plus
  the sampled priorities still at `PB`). The tree-flag input (`hfl`, `hTr : f ∈ Tr ↔ fl f ≠ 0`)
  is replaced by `hTr : Tr = mstSel Gr K (List.finRange m) (l.getD · 0, pm)` (any `pm`; the tree
  uses only the priorities). The capacities are `Gr.cap` (`hcapG`), all positive (`hcpos`,
  which replaces `hcap`/`hcapT`). The cost bound is `chainL_run`'s bound plus `mstStage`'s.
* `chainM_run`: the same without the `PB` conjunct.

The proof is `chainL_runP`'s, with the `mstStage_run` step inserted after the priorities and its
frames threaded through.
-/

namespace ExactMinCut.Section10.LevelChain5

open ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram
open ExactMinCut.Section09.ProcessProgram (setL setRegs)
open ExactMinCut.Section10.LevelChain2 ExactMinCut.Section10.LevelChain3
open ExactMinCut.Section10.LevelTables (tauProg tau_run)
open ExactMinCut.Section10.LevelTables2 (sortProg sortProg_sorted rank bef rank_surj rank_inj)
open ExactMinCut.Section10.LevelTables3 (tieProg tie_groups gc bnd InW gc_zero gc_mono gc_le)
open ExactMinCut.Section10.LevelTables6 (cntG ge_table)
open ExactMinCut.Section10.LevelChain4

noncomputable section

section ChainM

variable {w : ℕ} {p : Program}

open ExactMinCut.Section09 ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
open ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
open ExactMinCut.Model.Programs (EdgesIn)
open ExactMinCut.Section10.LevelMerge (pSt PInv)
open ExactMinCut.Section10.LevelMerge2 (Hyp recK recP encZ)
open ExactMinCut.Section10.LevelTables5 (cf)
open ExactMinCut.Section10.LevelInputs (priR priProg)
open ExactMinCut.Section05 (shift)

/-- **The level's table chain with the initial tree computed on the machine.** As
`LevelChain4.chainL`, with `MSTStage.mstStage` (scratch `OA = B`, `LB = B + m`, `TD = RB`)
between the priority sampler and `frontB`. -/
def chainM (n m FB CB PB B RB D E0 K M ONE Ln Y DVA H ORD : ℕ) (z₀ : ℤ) : Stmt :=
  .seq (setL (priRegs m PB)) <|
  .seq priProg <|
  .seq (MSTStage.mstStage n m FB CB PB ORD B (B + m) RB) <|
  .seq (frontB m FB CB PB B RB) <|
  .seq (.store (.const (B + 4 * m + 5)) (.const 0)) <|
  .seq (midC D E0 K M (B + 3 * m + 1) (B + m) RB (B + 4 * m + 6) (B + 4 * m + 4)
    (B + 4 * m + 5) ONE (B + 4 * m + 5) z₀) <|
  .seq (tablesK (B + 4 * m + 3) (B + m) (B + 4 * m + 3 * M + 2 * Ln + 7) M (B + 4 * m + 6)
    (B + 3 * m + 3) (B + 5 * m + 3 * M + 2 * Ln + 7) (B + 4 * m + 5)) <|
  .seq (LevelChain.meansStage Ln m (B + 4 * m + 2 * M + 6) (B + 4 * m + 3 * M + 7)
    (B + 4 * m + 3 * M + Ln + 7) D CB Y DVA) <|
  setL (slotRegs Ln H Y ONE)

set_option maxHeartbeats 1600000 in
/-- **The chain with the machine-computed initial tree, run.** `LevelStepLaw.chainL_runP` with
the tree-flag input replaced by `Tr = mstSel Gr K (List.finRange m) (l.getD · 0, pm)` for the
sampled priorities `l`: the stage itself writes the flags. Conclusions: `levelStop`'s inputs
(`SlotIn`, `TabInE` for the relabelled lumped schedule of the tree times `τ`, the means), stream
position `st.pos + nb`, the sampled priorities still at `PB`, and the cost bound of `chainL_run`
plus that of `mstStage_run`. -/
theorem chainM_runP (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Ln Y DVA Ev H ORD : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    -- the sampled priorities
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    -- input data in memory
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    -- the initial trees and their times
    (pm : Fin m → Fin m)
    (hTr : Tr = MSTMain.mstSel Gr K (List.finRange m) (fun f => l.getD f 0, pm))
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcpos : ∀ a, 0 < cap a) (hcapG : ∀ a, Gr.cap a = cap a)
    -- the level's grid and start time
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hτ0 : ∀ f ∈ Tr, t₀ < τ f)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hLM : ∀ i, i < Ln → i / m ≤ M)
    -- word sizes
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * Ln + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + (Ln + Ln) + 1 < 2 ^ w) (hHw : H < 2 ^ w)
    -- layout
    (hEO : 2 * m ≤ ORD) (hLw : B + m + n < 2 ^ w)
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * Ln + 9 ≤ H) (hHE : H + Ln ≤ Ev) :
    ∃ st' c y d, Run w p (chainM n m FB CB PB B RB D E0 K M ONE Ln Y DVA H ORD z₀) st ω st' c ∧
      SlotIn Ln H Y y d st' ∧ st'.regs 15 = 0 ∧
      LevelStopE3.TabInE LevelStopE.eId Gr
        (relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
          (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
            (fun _ : Fin m => gridSet 1 D)
            (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
            (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
            (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀))
        Ln Ev H (B + 5 * m + 3 * M + 2 * Ln + 7) (B + 4 * m + 3 * M + 2 * Ln + 7) ORD st'.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
          (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
            (fun _ : Fin m => gridSet 1 D)
            (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
            (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
            (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀)).mean
          (slotBatch (E := Fin m) k) (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st'.pos = st.pos + nb ∧ (∀ f, f < m → st'.mem (PB + f) = l.getD f 0) ∧
      c ≤ 9 * nb + (13 * nb + 60) * m + (45 * m + 30) * m + 13 * (1024 * K * (2 * D)) +
        13 * E0 + M * (26 * D + 13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 218) + 64 * M +
        84 * Ln + m * (13 * (D + 1 + D) + 40) + (13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 80) * Ln +
        182 * m + 1100 +
        ((13 * nb + 60) * m + (45 * m + 30) * m + (21 * n + 60) * m + 14 * n + 15 * m + 121) := by
  set R : ℕ → ℕ := fun f => l.getD f 0 with hRdef
  have hm0 : 0 < m := Fin.pos_iff_nonempty.2 inferInstance
  have hw1 : 1 ≤ w := by omega
  set c : ℕ → ℝ := fun f => if h : f < m then cap ⟨f, h⟩ else 0 with hcdef
  have hcin : ∀ f (hf : f < m), c f = cap ⟨f, hf⟩ := fun f hf => by simp [hcdef, hf]
  obtain ⟨g₀, hg0def⟩ : ∃ g₀ : ℕ, g₀ = 0 := ⟨0, rfl⟩
  -- 0. the priorities
  have qP0 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (priRegs m PB) st (by
      intro x hx; simp only [priRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp <;> omega)
  set sP0 : State := { st with regs := setRegs st.regs (priRegs m PB) } with hsP0
  obtain ⟨sP, cP, qP, hPout, hPfr, hPpos, hPrm, -, -, hcP⟩ :=
    LevelInputs.pri_run (p := p) (PR := PB) hw1 m 0 sP0 ω l nb
      (by simp [sP0, priRegs, setRegs]) (by simp [sP0, priRegs, setRegs])
      (by simp [sP0, priRegs, setRegs]) (by simpa [sP0] using hl) hn (by omega)
  have hPr : ∀ f, f < m → sP.mem (PB + f) = R f := fun f hf => by
    rw [show PB + f = PB + 0 + f by omega, hPout f hf]
  have hPo : ∀ a, (∀ i, i < m → a ≠ PB + i) → sP.mem a = st.mem a := fun a ha => by
    rw [hPfr a (fun i hi => by have := ha i hi; omega)]
  have hRle : ∀ f, R f ≤ nb := fun f => priR_le m _ l nb hl f
  have hcap : ∀ a, 0 ≤ cap a := fun a => (hcpos a).le
  have hcapT : ∀ f ∈ Tr, 0 < cap f := fun f _ => hcpos f
  -- 0b. the initial tree: `mstStage` (scratch at `[B, B + m + n)` and real `[RB, RB + m)`)
  obtain ⟨sQ, cQ, qQ, hflQ, hfrQ, hrfQ, hpQ, hcQ⟩ :=
    MSTStage.mstStage_run (p := p) (ω := ω) (K := K) (R := fun f : Fin m => l.getD f 0)
      (Rmax := nb) (FB := FB) (CB := CB) (PB := PB) (ORD := ORD) (OA := B) (LB := B + m)
      (TD := RB) hw Gr hK (fun f => by rw [hcapG]; exact hcpos f) sP (by omega)
      (fun f => hRle f) (fun f => hPr f f.2)
      (fun f => by rw [hPrm, hcapm f f.2, hcapG])
      (fun j => by
        have := j.2
        rw [hPo _ (fun i _ => by omega), hPo _ (fun i _ => by omega)]; exact edges j)
      (fun j hj => by rw [hPo _ (fun i _ => by omega)]; exact ord j hj)
      hEO hOF hFP hPB (by omega) hLw (by omega) (by omega)
  set fl : ℕ → ℕ := fun f => if h : f < m then (if (⟨f, h⟩ : Fin m) ∈ Tr then 1 else 0) else 0
    with hfldef
  have hTrfl : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0 := fun f => by
    by_cases h : f ∈ Tr <;> simp [hfldef, f.2, h]
  have hflQ' : ∀ f, f < m → sQ.mem (FB + f) = fl f := fun f hf => by
    have := hflQ pm ⟨f, hf⟩
    rw [← hTr] at this
    rw [this]; simp [hfldef, hf]
  -- 1. the front
  obtain ⟨sF0, cF, qF0, hOAF, hTDF, hKAF, hGCF, hStF, hgeF, hfrF, hrfF, hpF, hcF⟩ :=
    frontB_runC (p := p) (ω := ω) (m := m) (FB := FB) (CB := CB) (PB := PB) (B := B) (RB := RB)
      (fl := fl) (R := R) (c := c) (Rmax := nb) hw sQ (by omega) hRle (by omega) (by omega)
      (by omega) (by omega) hRBw
      (fun f hf => ⟨hflQ' f hf,
        by rw [hfrQ _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hPr f hf,
        by rw [hrfQ _ (Or.inl (by omega)), hPrm, hcapm f hf, hcin f hf]⟩)
      (fun f hf hne => by rw [hcin f hf]; exact hcapT _ ((hTrfl ⟨f, hf⟩).2 hne))
  have hk0 : kT fl m ≤ m := length_trs_le fl m
  -- the zero cell for the initial group pointer
  have qZ := Run.store (w := w) (p := p) (ω := ω) (st := sF0) (a := .const (B + 4 * m + 5))
    (e := .const 0) (x := B + 4 * m + 5) (v := 0) (by simp [Expr.eval]; omega)
    (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
  set sF : State := { sF0 with mem := Function.update sF0.mem (B + 4 * m + 5) 0, touched := sF0.touch (B + 4 * m + 5) } with hsF
  have hZ : ∀ a, a ≠ B + 4 * m + 5 → sF.mem a = sF0.mem a := fun a ha => by
    simp only [sF]; rw [Function.update_of_ne ha]
  replace hOAF : ∀ r, r < kT fl m → sF.mem (B + m + r) = edT fl R c m r := fun r hr => by
    rw [hZ _ (by omega)]; exact hOAF r hr
  replace hTDF : ∀ f, f < m → fl f ≠ 0 → sF.rmem (RB + f) = 2 ^ R f * c f := hTDF
  replace hKAF : sF.mem (B + 4 * m + 3) = kT fl m := by rw [hZ _ (by omega)]; exact hKAF
  replace hGCF : sF.mem (B + 4 * m + 4) = gc (dsT fl R c m) (kT fl m) := by
    rw [hZ _ (by omega)]; exact hGCF
  replace hStF : ∀ i, i < kT fl m → bnd (dsT fl R c m) i →
      sF.mem (B + 3 * m + 1 + gc (dsT fl R c m) (i + 1)) = i := fun i hi hb => by
    have := gc_le (ds := dsT fl R c m) (i + 1)
    rw [hZ _ (by omega)]; exact hStF i hi hb
  replace hgeF : ∀ h, h ≤ gc (dsT fl R c m) (kT fl m) →
      sF.mem (B + 3 * m + 1 + h + 1) = cntG (dsT fl R c m) (kT fl m) h := fun h hh => by
    have := gc_le (ds := dsT fl R c m) (kT fl m)
    rw [hZ _ (by omega)]; exact hgeF h hh
  replace hfrF : ∀ a, (a < B ∨ B + 4 * m + 5 ≤ a) → a ≠ B + 4 * m + 5 → sF.mem a = sQ.mem a :=
    fun a ha hne => by rw [hZ _ hne]; exact hfrF a ha
  replace hrfF : ∀ a, (a < RB ∨ RB + 2 * m ≤ a) → sF.rmem a = st.rmem a := fun a ha => by
    show sF0.rmem a = _
    rw [hrfF a ha, hrfQ a (by omega), hPrm]
  replace hpF : sF.pos = st.pos + nb := by show sF0.pos = _; rw [hpF, hpQ, hPpos]
  set k := kT fl m with hkdef
  set ds := dsT fl R c m with hdsdef
  set T : ℝ := 1024 * (K : ℝ) with hTdef
  set d := dTree fl R c m with hddef
  set pos := posT fl R c m with hposdef
  set idf : ℕ → Fin m := fun x => ⟨(trs fl m).getD x 0 % m, Nat.mod_lt _ hm0⟩ with hidfdef
  have hk : k ≤ m := length_trs_le fl m
  have hidf : ∀ x, x < k → (idf x : ℕ) = (trs fl m).getD x 0 := fun x hx =>
    Nat.mod_eq_of_lt (getD_trs_lt hx)
  have hmemx : ∀ x, x < k → (trs fl m).getD x 0 ∈ trs fl m := fun x hx => by
    rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
  have hxTr : ∀ x, x < k → idf x ∈ Tr := fun x hx => by
    rw [hTrfl]; rw [hidf x hx]; exact (mem_trs.1 (hmemx x hx)).2
  have hcx : ∀ x, x < k → c ((trs fl m).getD x 0) = cap (idf x) := fun x hx => by
    rw [hcin _ (getD_trs_lt hx)]; congr 1; exact Fin.ext (hidf x hx).symm
  have hdx : ∀ x, x < k → d x = 2 ^ R (idf x) * cap (idf x) := fun x hx => by
    simp only [hddef, dTree]; rw [hcx x hx, hidf x hx]
  have hdpos : ∀ x, x < k → 0 < d x := fun x hx => by
    rw [hdx x hx]; have := hcapT _ (hxTr x hx); positivity
  have hposs : ∀ r, r < k → pos r < k ∧ LevelTables2.rank d k (pos r) = r := fun r hr =>
    posR_spec hr
  have hTr' : Tr = (Finset.range k).image idf := by
    ext f
    rw [hTrfl, Finset.mem_image]
    constructor
    · intro hf
      have hmem : (f : ℕ) ∈ trs fl m := mem_trs.2 ⟨f.2, hf⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨x, Finset.mem_range.2 hx, Fin.ext ?_⟩
      rw [hidf x hx, List.getD_eq_getElem _ _ hx, hxe]
    · rintro ⟨x, hx, rfl⟩
      have := hxTr x (Finset.mem_range.1 hx)
      rwa [hTrfl] at this
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hT : 0 < T := by simp only [hTdef]; positivity
  have hτ' : ∀ x, x < k → τ (idf x) = T / d x := fun x hx => by
    rw [hτ _ (hxTr x hx), hdx x hx]
  have hmono : ∀ x y, x < k → y < k → x < y → idf x < idf y := by
    intro x y hx hy hxy
    rw [Fin.lt_def, hidf x hx, hidf y hy, List.getD_eq_getElem _ _ hx,
      List.getD_eq_getElem _ _ hy]
    exact List.pairwise_iff_getElem.1 (trs_sorted fl m) x y hx hy hxy
  set L := LevelTables6.Lg k d T pos with hLdef
  have hLp : L.Pairwise (· < ·) := LevelTables6.pairwise' hT hdpos hposs
  have hLm : ∀ y, y ∈ L ↔ ∃ f ∈ Tr, τ f = y := LevelTables6.memL hT hdpos hposs hTr' hτ'
  have hg₀P : PInv L g₀ t₀ := by
    rw [hg0def]
    refine ⟨Nat.zero_le _, fun i _ hi => absurd hi (Nat.not_lt_zero _), fun i h _ => ?_⟩
    obtain ⟨f, hf, hfe⟩ := (hLm _).1 (List.getElem_mem h)
    rw [← hfe]; exact hτ0 f hf
  -- 2. the tie tables are the merge inputs
  have hed : ∀ r, r < k → edT fl R c m r = (idf (pos r) : ℕ) := fun r hr => by
    rw [hidf _ (hposs r hr).1]; rfl
  have hedm : ∀ r, r < k → edT fl R c m r < m := fun r hr => by
    rw [hed r hr]; exact (idf (pos r)).2
  have hdsr : ∀ r, r < k → ds r = d (pos r) := fun r _ => rfl
  obtain ⟨hlen, hLv, hdg, hps, he, hdd, hposf⟩ :=
    LevelSchedule.tie_tables (ds := ds) (k := k) (OA := B + m) (TD := RB) (SA := B + 3 * m + 1)
      (K := K) (mem := sF.mem) (rmem := sF.rmem) hStF
      (fun r hr => by
        rw [hOAF r hr, hTDF _ (hedm r hr) (by
          rw [hed r hr, ← hTrfl]; exact hxTr _ (hposs r hr).1)]
        rw [hdsr r hr, hdx _ (hposs r hr).1, hed r hr, hcin _ (idf (pos r)).2])
      (fun r hr => by rw [hdsr r hr]; exact hdpos _ (hposs r hr).1)
  set G := gc ds k with hGdef
  have hGk : G ≤ k := gc_le k
  have hlen' : L.length = G := hlen
  have hg₀G : g₀ ≤ G := by have := hg₀P.1; omega
  set Smax := ((E0 : ℤ) + (z₀ + M) / D).toNat with hSmax
  have hexp : ∀ j, j ≤ M → ((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D).toNat ≤ Smax := fun j hj =>
    exp_le hD (by have := pSt_fst_le (D := D) (L := L) (z₀ := z₀) (g₀ := g₀) j; omega)
  have hz0 : ∀ j, 0 ≤ (E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D := fun j => by
    have h1 := LevelTables7.pSt_ge (D := D) (L := L) (z₀ := z₀) (g₀ := g₀) j
    have : (z₀ - 1) / (D : ℤ) ≤ (pSt 1 D L z₀ g₀ j).1 / (D : ℤ) :=
      Int.ediv_le_ediv (by omega) (by omega)
    omega
  have hSmw : D * (Smax + 1) + D < 2 ^ w := hSw
  have hD2 : 2 * D + 1 ≤ 1024 * K * (2 * D) := by nlinarith
  have Hm : Hyp w D E0 K G M (B + 3 * m + 1) (B + m) RB (B + 4 * m + 6) Smax L z₀ g₀
      (LevelSchedule.posf ds k) (fun g => sF.mem (B + m + LevelSchedule.posf ds k g))
      (fun g => ds (LevelSchedule.posf ds k g)) sF.mem sF.rmem :=
    { hw := hw1, hD := hD, hlen := hlen', hg₀ := hg₀G, hL := hLv, hdg := hdg, hps := hps,
      he := he, hd := hdd, hSAB := by omega,
      hOAB := fun g hg => by have := hposf g hg; omega
      hTDw := fun g hg => by
        have h1 := hposf g hg
        show RB + sF.mem (B + m + LevelSchedule.posf ds k g) < 2 ^ w
        rw [hOAF _ h1]; have := hedm _ h1; omega
      hBR := by omega, hD2 := by omega, hz := fun j _ => hz0 j
      hs := fun j hj => by
        have h1 := hexp j hj
        have : D * (((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D).toNat + 1) ≤ D * (Smax + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      hSm := hexp }
  -- 3. the middle
  obtain ⟨sM, cM, qM, hrec, hcode, hPAM, hfrM, hrmM, hpM, hcM⟩ :=
    midC_runC (p := p) (ω := ω) (GC := B + 4 * m + 4) (G0A := B + 4 * m + 5) (ONE := ONE)
      (PA := B + 4 * m + 5) sF Hm hGCF (by simp [sF, hg0def])
      (by rw [hrfF _ (Or.inl (by omega)), hONE]) hN hE0w (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
  have hPA : sM.mem (B + 4 * m + 5) = cntG ds k g₀ := by
    rw [hPAM, show B + 3 * m + 1 + 1 + g₀ = B + 3 * m + 1 + g₀ + 1 by omega, hgeF g₀ hg₀G]
  -- 4. the tree tables
  have hbM : ∀ a, a < B + 4 * m + 5 → sM.mem a = sF.mem a := fun a ha =>
    hfrM a (Or.inl (by omega)) (by omega)
  have htree : ∀ j, j < M → recK D L (pSt 1 D L z₀ g₀ j) ≠ 0 →
      B + 3 * m + 3 + recP D E0 L (pSt 1 D L z₀ g₀ j) < B + 4 * m + 3 * M + 2 * Ln + 7 ∧
      sM.mem (B + 3 * m + 3 + recP D E0 L (pSt 1 D L z₀ g₀ j)) =
        cntG ds k (recP D E0 L (pSt 1 D L z₀ g₀ j) + 1) := by
    intro j _ hk0
    have ht : LevelMerge2.isTree D L (pSt 1 D L z₀ g₀ j) := by
      by_contra h; simp [recK, h] at hk0
    have hp : recP D E0 L (pSt 1 D L z₀ g₀ j) = (pSt 1 D L z₀ g₀ j).2 := by
      simp [recP, ht]
    have hlt : (pSt 1 D L z₀ g₀ j).2 + 1 ≤ G := by rw [← hlen']; exact ht.1
    rw [hp]
    refine ⟨by omega, ?_⟩
    rw [hbM _ (by omega), show B + 3 * m + 3 + (pSt 1 D L z₀ g₀ j).2 =
      B + 3 * m + 1 + ((pSt 1 D L z₀ g₀ j).2 + 1) + 1 by omega]
    exact hgeF _ hlt
  obtain ⟨sT, cT, qT, hTLT, hTO0, hTOs, hbelT, hrmT, hpT, hcT⟩ :=
    tablesK_runC (p := p) (ω := ω) (k := k) (KA := B + 4 * m + 3) (OA := B + m)
      (TL := B + 4 * m + 3 * M + 2 * Ln + 7) (NR := M) (BR := B + 4 * m + 6)
      (GE := B + 3 * m + 3) (TO := B + 5 * m + 3 * M + 2 * Ln + 7) (PA := B + 4 * m + 5)
      (kind := fun j => recK D L (pSt 1 D L z₀ g₀ j))
      (pay := fun j => recP D E0 L (pSt 1 D L z₀ g₀ j))
      (ge := fun g => cntG ds k (g + 1)) hw1 sM
      (by rw [hbM _ (by omega)]; exact hKAF) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun j hj => (hrec j hj).1) (fun j hj => (hrec j hj).2)
      htree
  -- 5. the slot means
  set cz : ℕ → ℕ := fun b => encZ D E0 (pSt 1 D L z₀ g₀ b).1 with hczdef
  have hczb : ∀ b, b ≤ M → cz b / D ≤ Smax := fun b hb => by
    simp only [hczdef]; rw [encZ_div hD]; exact hexp b hb
  have hczw : ∀ b, b < M + 1 → cz b + 1 < 2 ^ w := fun b hb => by
    have h1 := encZ_lt (E0 := E0) hD (pSt 1 D L z₀ g₀ b).1
    have h2 := hexp b (by omega)
    have : D * (((E0 : ℤ) + (pSt 1 D L z₀ g₀ b).1 / D).toNat + 1) ≤ D * (Smax + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [hczdef]; omega
  have hrS : ∀ a, a < RB → sT.rmem a = st.rmem a := fun a ha => by
    rw [hrmT, hrmM, hrfF a (Or.inl ha)]
  obtain ⟨sS, cS, qS, hout, hfrS, hrfS, hpS, hcS⟩ :=
    meansStage_frameC (p := p) (ω := ω) (m := m) (D := D) (E0 := E0) (M := M) (cap := cap)
      (L := L) (z₀ := z₀) (g₀ := g₀) (cz := cz) hw1 (Ln := Ln) (ZT := B + 4 * m + 2 * M + 6)
      (SX := B + 4 * m + 3 * M + 7) (OR := B + 4 * m + 3 * M + Ln + 7) (CG := CB) (Y := Y)
      (DVA := DVA) (NB := M + 1) (Smax := Smax) sT hD (fun b _ => rfl) (fun b _ => hz0 b) hE hLM
      (fun b hb => by
        rw [hbelT _ (by omega), show B + 4 * m + 2 * M + 6 + b = B + 4 * m + 6 + 2 * M + b by omega]
        exact hcode b (by omega))
      hczw (fun i hi => by have := hLM i hi; omega) (by omega)
      (fun e he => by rw [hrS _ (by omega)]; exact hcapm e he)
      (by rw [hrS _ (by omega)]; exact hdv) (Or.inl (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hY
      (by have : Smax + 1 ≤ D * (Smax + 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega)
      (fun i hi => by
        unfold LevelTables8.sxW
        split_ifs
        · exact (Nat.div_le_div_right (Nat.sub_le _ _)).trans (hczb 0 (Nat.zero_le _))
        · exact hczb _ (by have := hLM i hi; omega))
  -- 6. assembly
  have hSfr : ∀ a, (a < B + 4 * m + 3 * M + 7 ∨ B + 4 * m + 3 * M + 2 * Ln + 7 ≤ a) →
      sS.mem a = sT.mem a := fun a ha => hfrS a (fun i hi => ⟨by omega, by omega⟩)
  have hbel : ∀ a, a < FB → sS.mem a = st.mem a := fun a ha => by
    rw [hSfr a (Or.inl (by omega)), hbelT a (by omega), hbM a (by omega),
      hfrF a (Or.inl (by omega)) (by omega), hfrQ a (Or.inl ha), hPo a (fun i _ => by omega)]
  have hTab := LevelTables6.tabInE_merge hT hdpos hposs hTr' hτ' hD ht₀ hz₀ hz₀' hg₀P hmono Gr cap
    (L := Ln) (Ev := Ev) (H := H) (TO := B + 5 * m + 3 * M + 2 * Ln + 7)
    (TL := B + 4 * m + 3 * M + 2 * Ln + 7) (OR := ORD) (NR := M)
    (kind := fun j => recK D L (pSt 1 D L z₀ g₀ j))
    (pay := fun j => recP D E0 L (pSt 1 D L z₀ g₀ j)) (M := sS.mem)
    (fun j _ => rfl) (fun j _ => rfl)
    (fun r hr => by
      rw [hSfr _ (Or.inr (by omega)), hTLT r hr, hbM _ (by omega), hOAF r hr, hed r hr])
    (by rw [hSfr _ (Or.inr (by omega))]; exact hTO0)
    (fun b hb => by
      rw [hSfr _ (Or.inr (by omega)), hTOs b hb, hPA]; rfl)
    hLM (by omega) (by omega)
    (fun j => by
      have hj := j.2
      rw [hbel _ (by omega), hbel _ (by omega)]; exact edges j)
    (by omega) hHE
    (fun j hj => by rw [hbel _ (by omega)]; exact ord j hj) (by omega)
  obtain ⟨hys, hds, hmean, hdpos'⟩ := LevelTables7.slotIn_means (Tr := Tr) (τ := τ) (t₀ := t₀)
    hD ht₀ hcap hz₀ hz₀' hLp hLm hg₀P hE (rmem := sS.rmem) (Y := Y) (Ln := Ln) hout
  have hrel : relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
      (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
        (fun _ : Fin m => gridSet 1 D) (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
        (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
        (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀) =
      lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀ :=
    lumpSL_relabel (sigmaOf (LevelStopE.eId (m := m))) (fun _ : Fin m => gridSet 1 D) Tr τ idL
      cap t₀
  have hONEs : sS.rmem ONE = 1 := by
    rw [hrfS ONE (by omega), hrS ONE (by omega), hONE]
  have qE := LevelChain.setL_run (w := w) (p := p) (ω := ω) (slotRegs Ln H Y ONE) sS (by
      intro x hx; simp only [slotRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  refine ⟨_, _, _, _, qP0.seq (qP.seq (qQ.seq (qF0.seq (qZ.seq (qM.seq (qT.seq (qS.seq qE))))))),
    ⟨by simp [setRegs, slotRegs], by simp [setRegs, slotRegs], by simp [setRegs, slotRegs],
      by simp [setRegs, slotRegs, hONEs], hys, hds⟩, by simp [setRegs, slotRegs],
    by rw [hrel]; exact hTab, fun i => LevelTables7.y_nonneg hD hcap i, hdpos',
    by rw [hrel]; exact hmean, by rw [hpS, hpT, hpM]; exact hpF, fun f hf => ?_, ?_⟩
  · show sS.mem (PB + f) = _
    rw [hSfr _ (Or.inl (by omega)), hbelT _ (by omega), hbM _ (by omega),
      hfrF _ (Or.inl (by omega)) (by omega),
      hfrQ _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hPr f hf]
  simp only [Expr.size, priRegs, slotRegs, List.length_cons, List.length_nil]
  omega



/-- **`LevelChain4.chainL_run` for `chainM`**: the chain with the machine-computed initial tree
`Tr = mstSel Gr K (List.finRange m) (l.getD · 0, pm)` has `chainL_run`'s conclusions. -/
theorem chainM_run (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Ln Y DVA Ev H ORD : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    -- the sampled priorities
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    -- input data in memory
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    -- the initial trees and their times
    (pm : Fin m → Fin m)
    (hTr : Tr = MSTMain.mstSel Gr K (List.finRange m) (fun f => l.getD f 0, pm))
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcpos : ∀ a, 0 < cap a) (hcapG : ∀ a, Gr.cap a = cap a)
    -- the level's grid and start time
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hτ0 : ∀ f ∈ Tr, t₀ < τ f)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hLM : ∀ i, i < Ln → i / m ≤ M)
    -- word sizes
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * Ln + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + (Ln + Ln) + 1 < 2 ^ w) (hHw : H < 2 ^ w)
    -- layout
    (hEO : 2 * m ≤ ORD) (hLw : B + m + n < 2 ^ w)
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * Ln + 9 ≤ H) (hHE : H + Ln ≤ Ev) :
    ∃ st' c y d, Run w p (chainM n m FB CB PB B RB D E0 K M ONE Ln Y DVA H ORD z₀) st ω st' c ∧
      SlotIn Ln H Y y d st' ∧ st'.regs 15 = 0 ∧
      LevelStopE3.TabInE LevelStopE.eId Gr
        (relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
          (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
            (fun _ : Fin m => gridSet 1 D)
            (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
            (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
            (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀))
        Ln Ev H (B + 5 * m + 3 * M + 2 * Ln + 7) (B + 4 * m + 3 * M + 2 * Ln + 7) ORD st'.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
          (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
            (fun _ : Fin m => gridSet 1 D)
            (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
            (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
            (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀)).mean
          (slotBatch (E := Fin m) k) (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st'.pos = st.pos + nb ∧
      c ≤ 9 * nb + (13 * nb + 60) * m + (45 * m + 30) * m + 13 * (1024 * K * (2 * D)) +
        13 * E0 + M * (26 * D + 13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 218) + 64 * M +
        84 * Ln + m * (13 * (D + 1 + D) + 40) + (13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 80) * Ln +
        182 * m + 1100 +
        ((13 * nb + 60) * m + (45 * m + 30) * m + (21 * n + 60) * m + 14 * n + 15 * m + 121) := by
  obtain ⟨st', c, y, d, q, h1, h2, h3, h4, h5, h6, h7, -, h9⟩ :=
    chainM_runP (p := p) hw Gr st hl hn hcapm hONE hdv edges ord pm hTr hτ hcpos hcapG hD hK ht₀
      hτ0 hz₀ hz₀' hE hLM hN hE0w hSw hTop hRBw hY hHw hEO hLw hOF hFP hPB hCB hRY hONEc hDVc hH
      hHE
  exact ⟨st', c, y, d, q, h1, h2, h3, h4, h5, h6, h7, h9⟩

end ChainM

end

end ExactMinCut.Section10.LevelChain5

import Mathlib
import ExactMinCut.Section10.LevelStepH
import ExactMinCut.Section10.MSTStage

/-!
# The level step with the machine's initial tree, and its cost

* `priR_sum_le`: the sampled priorities sum to at most the bits read.
* `chainH2_run`, `levelPreH2_run`, `levelStepH2_close`, `levelStepH2_faithful_draw`: the
  `LevelStepH` theorems with a richer tree-flag interface `hmst`. The stage also receives the edge
  array, the order table and the bound `Σ priorities < 2^w`, so the real stage applies, and its
  cost may depend on the priorities. `levelPreH2_run` also bounds the prefix's cost.
* `trM`, `flM`, `mem_trM`, `cMst`, `getD_le_sum`, **`mst_iface`**: `MSTStage.mstStage`
  (scratch `OA = B`, `LB = B + m`, `TD = RB`) satisfies the interface, with tree
  `trM l = mstSel Gr K (finRange m) (l.getD · 0, id)`, the initial tree of `algStepMST` for the
  priorities `l`.
* **`levelStepM_close`**: the fair-bits law of `levelStepH` with the machine MST stage:
  `Close (law) (stepIdealH … Gr.cap (trM Gr K) …) (2·P[badPriH] + errSupH)`. The step's initial
  tree is `algStepMST`'s, and the horizon is the faithful `jx (gIdx zx)`.
* **`levelStepH2_run_cost`**: on the good event of all readers, `levelStepH` halts at cost
  `≤ c1 + 40 ni + 190 ns + |evs|·lvlPerEv n K J + lvlConst n m K J ((J + 1) m) + 4M + 1`, where
  `c1` is the prefix bound (chain, MST stage `cMs`, count pass) and `J = jx (gIdx zx)`.

## Not done

`TowerMST.tower_close_mst`'s `hstep` compares the whole machine step (level, contraction, inner
call on the quotient, lift) with `stepRef`, the full faithful step `algOuterSel` built on the
all-time selection `selListAllO`. The level part proved here (index and forest, horizon `x`) still
needs three things for `hstep`:
1. The comparison of the horizon-`x` selection with the all-time selection (they agree when the
   bound is met by `x`; `StopExact.selListAll_eq_selListL` and the meeting-probability bound at
   `x ≥ T_max`).
2. The faithful level as a measure (via `faithful_transport` and `aem_selListL`), and its
   integration over the priorities.
3. The copy, inner-depth and lift stages composed with `levelStepH` (`DepthHypClose`).
-/

namespace ExactMinCut.Section10.LevelStepM




open ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram
open ExactMinCut.Section09.ProcessProgram (setL setRegs)
open ExactMinCut.Section10.LevelChain2 ExactMinCut.Section10.LevelChain3
open ExactMinCut.Section10.LevelTables (tauProg tau_run)
open ExactMinCut.Section10.LevelTables2 (sortProg sortProg_sorted rank bef rank_surj rank_inj)
open ExactMinCut.Section10.LevelTables3 (tieProg tie_groups gc bnd InW gc_zero gc_mono gc_le)
open ExactMinCut.Section10.LevelTables6 (cntG ge_table)

open ExactMinCut.Section10.LevelChain4

open ExactMinCut.Section10.LevelStepLaw

open ExactMinCut.Section10.LevelStepH

noncomputable section

section Pri

open ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
open ExactMinCut.Section10.LevelInputs (priR)

/-- The sampled priorities sum to at most the number of bits read. -/
lemma priR_sum_le : ∀ (k : ℕ) (ω : ℕ → Bool) (l : List ℕ) (n : ℕ),
    priR k ω = some (l, n) → l.sum ≤ n
  | 0, ω, l, n, h => by
    simp only [priR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | k + 1, ω, l, n, h => by
    obtain ⟨c0, n1, m, hg, h2, rfl⟩ := bind_eq_some.1 h
    obtain ⟨t, ht, rfl⟩ := map_eq_some.1 h2
    obtain ⟨rfl, -, -⟩ := geomR_eq_some.1 hg
    have := priR_sum_le k _ t m ht
    simp only [List.sum_cons]; omega

end Pri

section ChainH2


variable {w : ℕ} {p : Program}

open ExactMinCut.Section09 ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
open ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
open ExactMinCut.Model.Programs (EdgesIn)
open ExactMinCut.Section10.LevelMerge (pSt PInv pointer_merge)
open ExactMinCut.Section10.LevelMerge2 (Hyp recK recP encZ)
open ExactMinCut.Section10.LevelTables5 (cf)
open ExactMinCut.Section10.LevelInputs (priR priProg)
open ExactMinCut.Section05 (shift)

set_option maxHeartbeats 1600000 in
/-- **The chain with an abstract tree-flag stage and the horizon index.** As
`LevelStepLaw.chainL_runP`, with a stage `mstS` after the priority sampler that writes the tree
flags `fl` (any run theorem of the shape `hmst`), and stating that the grid codes compare with
`encZ zx` exactly below the horizon index `jx (gIdx zx)`, which is at most `M`. -/
theorem chainH2_run (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Ln Y DVA Ev H ORD : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    -- the sampled priorities
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    -- input data in memory
    -- the tree-flag stage
    (mstS : Stmt) {cMs : ℕ}
    (hmst : ∀ s : State, EdgesIn Gr s.mem → (∀ j < m, s.mem (ORD + j) = j) →
      l.sum < 2 ^ w → (∀ f, f < m → s.mem (PB + f) = l.getD f 0) →
      (∀ f (hf : f < m), s.rmem (CB + f) = cap ⟨f, hf⟩) →
      ∃ s' c, Run w p mstS s ω s' c ∧ (∀ f, f < m → s'.mem (FB + f) = fl f) ∧
        (∀ a, a < B → (a < FB ∨ FB + m ≤ a) → s'.mem a = s.mem a) ∧
        (∀ a, a < RB → s'.rmem a = s.rmem a) ∧ s'.pos = s.pos ∧ c ≤ cMs)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    -- the initial trees and their times
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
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
    (h2F : 2 * m ≤ FB) {zx : ℤ} (hzx : z₀ ≤ zx) (hMx : (zx - z₀).toNat + m + 1 ≤ M)
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * Ln + 9 ≤ H) (hHE : H + Ln ≤ Ev) :
    ∃ st' c y d, Run w p (chainH m FB CB PB B RB D E0 K M ONE Ln Y DVA H z₀ mstS) st ω st' c ∧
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
      (∀ j, j ≤ M → (st'.mem (B + 4 * m + 2 * M + 6 + j) < encZ D E0 zx + 1 ↔
        j < AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx))) ∧
      AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) ≤ M ∧
      c ≤ 9 * nb + (13 * nb + 60) * m + (45 * m + 30) * m + 13 * (1024 * K * (2 * D)) +
        13 * E0 + M * (26 * D + 13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 218) + 64 * M +
        84 * Ln + m * (13 * (D + 1 + D) + 40) + (13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 80) * Ln +
        182 * m + 1100 + cMs + 1 := by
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
  obtain ⟨sQ, cP, qP, hPout, hPfr, hPpos, hPrm, -, -, hcP⟩ :=
    LevelInputs.pri_run (p := p) (PR := PB) hw1 m 0 sP0 ω l nb
      (by simp [sP0, priRegs, setRegs]) (by simp [sP0, priRegs, setRegs])
      (by simp [sP0, priRegs, setRegs]) (by simpa [sP0] using hl) hn (by omega)
  -- 0'. the tree flags
  have edgesQ : EdgesIn Gr sQ.mem := fun j => by
    have hj := j.2
    rw [hPfr _ (fun i hi => by omega), hPfr _ (fun i hi => by omega)]; exact edges j
  have ordQ : ∀ j < m, sQ.mem (ORD + j) = j := fun j hj => by
    rw [hPfr _ (fun i hi => by omega)]; exact ord j hj
  have hsumQ : l.sum < 2 ^ w := by have := priR_sum_le m _ l nb hl; omega
  obtain ⟨sP, cMs', qMs, hMfl, hMfr, hMrf, hMpos, hcMs⟩ := hmst sQ edgesQ ordQ hsumQ
    (fun f hf => by rw [show PB + f = PB + 0 + f by omega, hPout f hf])
    (fun f hf => by rw [hPrm]; exact hcapm f hf)
  have hPr : ∀ f, f < m → sP.mem (PB + f) = R f := fun f hf => by
    rw [hMfr _ (by omega) (Or.inr (by omega)), show PB + f = PB + 0 + f by omega, hPout f hf]
  have hPo : ∀ a, a < B → (a < FB ∨ FB + m ≤ a) → (∀ i, i < m → a ≠ PB + i) →
      sP.mem a = st.mem a := fun a ha hb hc => by
    rw [hMfr a ha hb, hPfr a (fun i hi => by have := hc i hi; omega)]
  have hRle : ∀ f, R f ≤ nb := fun f => priR_le m _ l nb hl f
  -- 1. the front
  obtain ⟨sF0, cF, qF0, hOAF, hTDF, hKAF, hGCF, hStF, hgeF, hfrF, hrfF, hpF, hcF⟩ :=
    frontB_runC (p := p) (ω := ω) (m := m) (FB := FB) (CB := CB) (PB := PB) (B := B) (RB := RB)
      (fl := fl) (R := R) (c := c) (Rmax := nb) hw sP (by omega) hRle (by omega) (by omega)
      (by omega) (by omega) hRBw
      (fun f hf => ⟨hMfl f hf, hPr f hf,
        by rw [hMrf _ (by omega), hPrm, hcapm f hf, hcin f hf]⟩)
      (fun f hf hne => by rw [hcin f hf]; exact hcapT _ ((hTr ⟨f, hf⟩).2 hne))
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
  replace hfrF : ∀ a, (a < B ∨ B + 4 * m + 5 ≤ a) → a ≠ B + 4 * m + 5 → sF.mem a = sP.mem a :=
    fun a ha hne => by rw [hZ _ hne]; exact hfrF a ha
  replace hrfF : ∀ a, a < RB → sF.rmem a = st.rmem a := fun a ha => by
    show sF0.rmem a = _
    rw [hrfF a (Or.inl ha), hMrf a ha, hPrm]
  replace hpF : sF.pos = st.pos + nb := by show sF0.pos = _; rw [hpF, hMpos, hPpos]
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
    rw [hTr]; rw [hidf x hx]; exact (mem_trs.1 (hmemx x hx)).2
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
    rw [hTr, Finset.mem_image]
    constructor
    · intro hf
      have hmem : (f : ℕ) ∈ trs fl m := mem_trs.2 ⟨f.2, hf⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨x, Finset.mem_range.2 hx, Fin.ext ?_⟩
      rw [hidf x hx, List.getD_eq_getElem _ _ hx, hxe]
    · rintro ⟨x, hx, rfl⟩
      have := hxTr x (Finset.mem_range.1 hx)
      rwa [hTr] at this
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
          rw [hed r hr, ← hTr]; exact hxTr _ (hposs r hr).1)]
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
      (by rw [hrfF _ (by omega), hONE]) hN hE0w (by omega) (by omega) (by omega)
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
    rw [hrmT, hrmM, hrfF a ha]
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
      hfrF a (Or.inl (by omega)) (by omega), hPo a (by omega) (Or.inl (by omega))
        (fun i _ => by omega)]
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
  -- the horizon index
  have hΓg : ∀ a : Fin m, IsGrid (1 / ((D : ℝ) + 1)) ((fun _ : Fin m => gridSet 1 D) a) :=
    fun _ => isGrid_gridSet one_pos hD
  have hδg : 1 / ((D : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hmonoG := gIdx_strictMono one_pos hD
  have hxt : t₀ < gIdx 1 D zx := lt_of_lt_of_le hz₀ (hmonoG.monotone hzx)
  have hsm := batchT_strictMono hΓg hδg ht₀ (Tr := Tr) (τ := τ)
  set jxv := AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) with hjxv
  have hjxb : batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ jxv = gIdx 1 D zx := by
    obtain ⟨h1, h2⟩ := AllCells.jx_spec hΓg hδg (Tr := Tr) (τ := τ) ht₀ hxt.le
    have hq : gIdx 1 D zx ∈ Tset (fun _ : Fin m => gridSet 1 D) Tr τ t₀ :=
      Or.inr ⟨hxt, Or.inl ⟨Classical.arbitrary _, by rw [← gIdx_range hD]; exact ⟨_, rfl⟩⟩⟩
    obtain ⟨j', hj'⟩ := batchT_surj hΓg hδg ht₀ hq
    have e1 : ¬ jxv + 1 ≤ j' := fun h => by
      have := hsm.monotone h; rw [hj'] at this; linarith
    have e2 : ¬ j' < jxv := fun h => by
      have := hsm h; rw [hj'] at this; linarith
    rw [show jxv = j' by omega, hj']
  have hme := LevelTables6.mergeT_eq hT hdpos hposs hTr' hτ' hD ht₀ hz₀ hz₀'
  have hsand : ∀ j, gIdx 1 D ((pSt 1 D L z₀ g₀ j).1 - 1) ≤
        batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ j ∧
      batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ j < gIdx 1 D (pSt 1 D L z₀ g₀ j).1 := by
    intro j
    have hi := LevelTables7.mSt_inv hD hLp hz₀ hz₀' j
    have hz := (pointer_merge hmonoG hLp hz₀ hz₀' hg₀P j).1
    have hb : (LevelTables.mSt 1 D L t₀ z₀ j).2 = batchT (fun _ : Fin m => gridSet 1 D) Tr τ t₀ j :=
      congrFun hme j
    rw [← hz, ← hb]; exact hi
  have hidx := LevelHorizon.idx_iff hD hsm hsand hjxb
  have hzxE : 0 ≤ (E0 : ℤ) + zx / D := by
    have : (z₀ - 1) / (D : ℤ) ≤ zx / (D : ℤ) := Int.ediv_le_ediv (by omega) (by omega)
    omega
  have hjxM : jxv ≤ M := by
    rcases Nat.eq_zero_or_pos jxv with h0 | hpos
    · omega
    · have h1 := (hidx (jxv - 1)).2 (by omega)
      have h2 := LevelHorizon.pSt_sum (D := D) (L := L) (z₀ := z₀) (g₀ := g₀) (jxv - 1)
      have h3 := LevelMerge2.pSt_le (D := D) (z₀ := z₀) (L := L) (le_of_le_of_eq hg₀G hlen'.symm) (jxv - 1)
      have h4 : L.length ≤ m := by omega
      have h5 : ((jxv - 1 : ℕ) : ℤ) = (jxv : ℤ) - 1 := by omega
      rw [h5] at h2
      have h6 : ((pSt 1 D L z₀ g₀ (jxv - 1)).2 : ℤ) ≤ m := by exact_mod_cast h3.trans h4
      have h7 : (jxv : ℤ) ≤ zx - z₀ + m + 1 := by
        have := Int.natCast_nonneg g₀
        linarith
      omega
  have qE := LevelChain.setL_run (w := w) (p := p) (ω := ω) (slotRegs Ln H Y ONE) sS (by
      intro x hx; simp only [slotRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  refine ⟨_, _, _, _, qP0.seq (qP.seq (qMs.seq (qF0.seq (qZ.seq (qM.seq (qT.seq (qS.seq qE))))))),
    ⟨by simp [setRegs, slotRegs], by simp [setRegs, slotRegs], by simp [setRegs, slotRegs],
      by simp [setRegs, slotRegs, hONEs], hys, hds⟩, by simp [setRegs, slotRegs],
    by rw [hrel]; exact hTab, fun i => LevelTables7.y_nonneg hD hcap i, hdpos',
    by rw [hrel]; exact hmean, by rw [hpS, hpT, hpM]; exact hpF, fun f hf => ?_, fun j hj => ?_, hjxM, ?_⟩
  · show sS.mem (PB + f) = _
    rw [hSfr _ (Or.inl (by omega)), hbelT _ (by omega), hbM _ (by omega),
      hfrF _ (Or.inl (by omega)) (by omega), hPr f hf]
  · show sS.mem (B + 4 * m + 2 * M + 6 + j) < _ ↔ _
    rw [hSfr _ (Or.inl (by omega)), hbelT _ (by omega),
      show B + 4 * m + 2 * M + 6 + j = B + 4 * m + 6 + 2 * M + j by omega, hcode j hj,
      LevelHorizon.encZ_lt_succ_iff hD (hz0 j) hzxE]
    exact hidx j
  simp only [Expr.size, priRegs, slotRegs, List.length_cons, List.length_nil]
  omega


/-- **The level prefix with the horizon as data, run.** On a good bit stream it halts with the
horizon index `J = jx (gIdx zx)` (the faithful theorem's `M`) in register `234`, and the inputs of
`levelStop` with `L = (J + 1) m` slots. -/
theorem levelPreH2_run (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    -- the sampled priorities
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    -- input data in memory
    -- the tree-flag stage
    (mstS : Stmt) {cMs : ℕ}
    (hmst : ∀ s : State, EdgesIn Gr s.mem → (∀ j < m, s.mem (ORD + j) = j) →
      l.sum < 2 ^ w → (∀ f, f < m → s.mem (PB + f) = l.getD f 0) →
      (∀ f (hf : f < m), s.rmem (CB + f) = cap ⟨f, hf⟩) →
      ∃ s' c, Run w p mstS s ω s' c ∧ (∀ f, f < m → s'.mem (FB + f) = fl f) ∧
        (∀ a, a < B → (a < FB ∨ FB + m ≤ a) → s'.mem a = s.mem a) ∧
        (∀ a, a < RB → s'.rmem a = s.rmem a) ∧ s'.pos = s.pos ∧ c ≤ cMs)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    -- the initial trees and their times
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
    -- the level's grid and start time
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hτ0 : ∀ f ∈ Tr, t₀ < τ f)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    -- word sizes
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + (((M + 1) * m) + ((M + 1) * m)) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    -- layout
    (h2F : 2 * m ≤ FB) {zx : ℤ} (hzx : z₀ ≤ zx) (hMx : (zx - z₀).toNat + m + 1 ≤ M)
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + ((M + 1) * m) ≤ Ev)  :
    ∃ st1 c1 y d, Run w p (levelPreH m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀ zx mstS)
        st ω st1 c1 ∧
      st1.regs 234 = AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) ∧
      AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) ≤ M ∧
      SlotIn ((AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) + 1) * m) H Y y d
        st1 ∧ st1.regs 15 = 0 ∧
      LevelStopE3.TabInE LevelStopE.eId Gr (LevelStep.SGl D Tr τ cap t₀)
        ((AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) + 1) * m) Ev H
        (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        ORD st1.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((LevelStep.SGl D Tr τ cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st1.regs 64 = K ∧ st1.regs 65 = Bk ∧ st1.pos = st.pos + nb ∧
      (∀ f, f < m → st1.mem (PB + f) = l.getD f 0) ∧
      c1 ≤ 9 * nb + (13 * nb + 60) * m + (45 * m + 30) * m + 13 * (1024 * K * (2 * D)) +
        13 * E0 + M * (26 * D + 13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 218) + 64 * M +
        84 * ((M + 1) * m) + m * (13 * (D + 1 + D) + 40) +
        (13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 80) * ((M + 1) * m) + 182 * m + 1100 + cMs + 1 +
        20 * (M + 1) + 60 := by
  obtain ⟨s1, c, y, d, q, hin, h15, hT, hy, hd, hm, hpos, hPBf, hcode, hjM, hcC⟩ :=
    chainH2_run (p := p) (ω := ω) (Ln := (M + 1) * m) hw Gr st hl hn mstS hmst hcapm hONE hdv edges
      ord hTr hτ hcap hcapT hD hK ht₀ hτ0 hz₀ hz₀' hE
      (fun i hi => LevelStep.div_le_of_lt_succ_mul hi) hN hE0w hSw hTop hRBw hY hHw h2F hzx hMx
      hOF hFP hPB hCB hRY hONEc hDVc hH hHE
  set J := AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) with hJ
  have hm0 : 0 < m := Fin.pos_iff_nonempty.2 inferInstance
  have hw1 : 1 ≤ w := by omega
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  -- the code bound
  have hzxE : 0 ≤ (E0 : ℤ) + zx / D := by
    have : (z₀ - 1) / (D : ℤ) ≤ zx / (D : ℤ) := Int.ediv_le_ediv (by omega) (by omega)
    omega
  have hCz : encZ D E0 zx + 1 < 2 ^ w := by
    have e1 := encZ_lt (E0 := E0) hD zx
    have e2 : ((E0 : ℤ) + zx / D).toNat ≤ ((E0 : ℤ) + (z₀ + M) / D).toNat :=
      exp_le hD (by omega)
    have : D * (((E0 : ℤ) + zx / D).toNat + 1) ≤ D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- the count
  obtain ⟨s2, c2, q2, h234, hreg2, hm2, hrm2, hp2, hc2⟩ :=
    LevelHorizon.cnt_run (p := p) (ω := ω) (N := M + 1) (ZT := B + 4 * m + 2 * M + 6)
      (Cz := encZ D E0 zx + 1) (cz := fun i => s1.mem (B + 4 * m + 2 * M + 6 + i)) hw1 s1
      (by omega) hCz (fun i _ => rfl)
  have hcnt : LevelHorizon.cntOf (fun i => s1.mem (B + 4 * m + 2 * M + 6 + i))
      (encZ D E0 zx + 1) (M + 1) = J := by
    unfold LevelHorizon.cntOf
    rw [Finset.filter_congr (q := fun j => j < J) (fun j hj => hcode j
      (by have := Finset.mem_range.1 hj; omega))]
    exact LevelHorizon.card_filter_lt (by omega)
  -- register 16
  have hJw : (J + 1) * m < 2 ^ w := by
    have : (J + 1) * m ≤ (M + 1) * m := Nat.mul_le_mul_right _ (by omega)
    omega
  set s3 : State := { s2 with regs := Function.update s2.regs 16 ((J + 1) * m) } with hs3
  have q3 : Run w p (.assign 16 (.bin .mul (.bin .add (.reg 234) (.const 1)) (.const m))) s2 ω s3
      _ := Run.assign (by
        have hJ1 : J + 1 ≤ (J + 1) * m := Nat.le_mul_of_pos_right _ hm0
        simp [Expr.eval, BinOp.eval, h234, hcnt, h1, show m < 2 ^ w by omega,
          show J + 1 < 2 ^ w by omega, hJw])
  have hKw : K < 2 ^ w := by
    have e : 1024 * K * (2 * D) = K * (2048 * D) := by ring
    have : K ≤ 1024 * K * (2 * D) := by rw [e]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have q4 := LevelChain.setL_run (w := w) (p := p) (ω := ω) [(64, K), (65, Bk)] s3 (by
    intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> simpa)
  have hr2 : ∀ r, r ∉ [230, 231, 232, 233, 234] → s2.regs r = s1.regs r := hreg2
  obtain ⟨r16, r17, r18, rone, rys, rds⟩ := hin
  refine ⟨_, _, y, d, q.seq (q2.seq (q3.seq q4)), ?_, hjM, ⟨?_, ?_, ?_, ?_,
    fun k hk => ?_, fun k hk => ?_⟩, ?_, ?_, hy, hd, hm, ?_, ?_, ?_, fun f hf => ?_, ?_⟩
  · simp [setRegs, hs3, h234, hcnt]
  · simp [setRegs, hs3]
  · simp [setRegs, hs3]; rw [hr2 17 (by simp)]; exact r17
  · simp [setRegs, hs3]; rw [hr2 18 (by simp)]; exact r18
  · simp [setRegs, hs3]; rw [hr2 19 (by simp), hrm2]; exact rone
  · show s2.rmem _ = _
    rw [hrm2]; exact rys k (lt_of_lt_of_le hk (by
      have : (J + 1) * m ≤ (M + 1) * m := Nat.mul_le_mul_right _ (by omega)
      exact this))
  · show s2.rmem _ = _
    rw [hrm2]; exact rds k (lt_of_lt_of_le hk (by
      have : (J + 1) * m ≤ (M + 1) * m := Nat.mul_le_mul_right _ (by omega)
      exact this))
  · simp [setRegs, hs3]; rw [hr2 15 (by simp)]; exact h15
  · show LevelStopE3.TabInE _ _ _ _ _ _ _ _ _ s2.mem
    rw [hm2]
    exact tabInE_mono hT (Nat.mul_le_mul_right _ (by omega))
  · simp [setRegs]
  · simp [setRegs]
  · show s2.pos = _; rw [hp2]; exact hpos
  · show s2.mem _ = _; rw [hm2]; exact hPBf f hf
  · simp only [Expr.size, List.length_cons, List.length_nil]; omega



end ChainH2

section LawH2


open ExactMinCut.Section10.LevelStep ExactMinCut.Section10.LevelStepLaw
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
open ExactMinCut.Section10.LevelInputs (priR)
open scoped ENNReal



variable {w : ℕ} {p : Program}

set_option maxHeartbeats 800000 in
/-- **The law of one level step with the horizon as data, under fair bits.** The tree flags come
from a stage `mstS` given abstractly by its run theorem (flags `flL l` of the tree set `TrL l` of
the sampled priorities `l`). The output law of `levelStepH` is within
`2·P[badPriH] + errSupH` of `stepIdealH`: priorities from `priR m` (law `priLaw m`), then the
slot-model level law of the lumped schedule of `TrL l` and the tree times of `l`, with that draw's
own horizon `jx (gIdx zx)` — the faithful theorem's `M`. -/
theorem levelStepH2_close (hw : 2 ≤ w) {n m : ℕ} [Nonempty (Fin m)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ zx : ℤ} {t₀ : ℝ}
    {flL : List ℕ → ℕ → ℕ} {cap : Fin m → ℝ} {TrL : List ℕ → Finset (Fin m)} (st : State)
    (mstS : Stmt) {cMs : List ℕ → ℕ}
    (hmst : ∀ (l : List ℕ) (ω : ℕ → Bool) (s : State),
      EdgesIn Gr s.mem → (∀ j < m, s.mem (ORD + j) = j) → l.sum < 2 ^ w →
      (∀ f, f < m → s.mem (PB + f) = l.getD f 0) →
      (∀ f (hf : f < m), s.rmem (CB + f) = cap ⟨f, hf⟩) →
      ∃ s' c, Run w p mstS s ω s' c ∧ (∀ f, f < m → s'.mem (FB + f) = flL l f) ∧
        (∀ a, a < B → (a < FB ∨ FB + m ≤ a) → s'.mem a = s.mem a) ∧
        (∀ a, a < RB → s'.rmem a = s.rmem a) ∧ s'.pos = s.pos ∧ c ≤ cMs l)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hTrL : ∀ l (f : Fin m), f ∈ TrL l ↔ flL l f ≠ 0)
    (hcappos : ∀ a, 0 < cap a)
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hzx : z₀ ≤ zx) (hMx : (zx - z₀).toNat + m + 1 ≤ M)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (h2F : 2 * m ≤ FB) (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev)
    {P Z A T OB REC Lab Mp Nl Q : ℕ} {qc : ℝ}
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ J, J ≤ M → ∀ x ∈ procRegsU n m K P Z A T Ev ((J + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD,
      x.2 < 2 ^ w)
    (hsmallS : ∀ J, J ≤ M → ∀ x ∈ stopRegs n K P T J (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hKB : K ≤ 2 ^ Bk) (hBw : 2 ^ Bk < 2 ^ w) (hB1 : 1 ≤ Bk) (hZL : Z + K * n ≤ Lab)
    (hCL : CLay w n m Lab Mp Nl Q) (hOR : OB + (M + 1) * m ≤ REC) (hRT : REC + m ≤ T)
    (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w) (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w)
    (hHL : H + (M + 1) * m < 2 ^ w) :
    Close (coins.map (outMap w p (levelStepH n m FB CB PB B RB D E0 K M ONE Y DVA H Bk P Z A T Ev
        ORD OB REC Lab Mp Nl Q (Nat.ceil qc + 1) z₀ zx mstS) st (selAbs m REC)))
      (stepIdealH Gr D K hK qc cap TrL t₀ zx st.pos)
      (coins (badPriH w m K cap TrL t₀ st.pos) + errSupH w D K M Bk Ev OB hK cap TrL t₀ zx +
        coins (badPriH w m K cap TrL t₀ st.pos)) := by
  classical
  have hw1 : 1 ≤ w := by omega
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  set Nb := badPriH w m K cap TrL t₀ st.pos with hNb
  have pre : ∀ ω, ω ∉ Nb → ∃ l nb st1 c1 y d,
      priR m (shift st.pos ω) = some (l, nb) ∧ GoodH K cap TrL t₀ l ∧
      Run w p (levelPreH m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀ zx mstS) st ω st1 c1 ∧
      st1.regs 234 = Jl D K cap TrL t₀ zx l ∧ Jl D K cap TrL t₀ zx l ≤ M ∧
      SlotIn ((Jl D K cap TrL t₀ zx l + 1) * m) H Y y d st1 ∧ st1.regs 15 = 0 ∧
      TabInE LevelStopE.eId Gr (SGl D (TrL l) (τL K cap l) cap t₀)
        ((Jl D K cap TrL t₀ zx l + 1) * m) Ev H
        (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        ORD st1.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((SGl D (TrL l) (τL K cap l) cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st1.regs 64 = K ∧ st1.regs 65 = Bk ∧
      LevelInputs.priOut m PB st1 = l := by
    intro ω hω
    have hB : ω ∉ Bad (priR m) st.pos (2 ^ w - 1) := fun h => hω (Or.inl h)
    obtain ⟨l, nb, hl, hn⟩ := LevelChain4.good_of_not_bad (w := w) hw1 hB
    have hG : GoodH K cap TrL t₀ l := by
      by_contra hG; exact hω (Or.inr ⟨l, nb, hl, hG⟩)
    obtain ⟨st1, c1, y, d, q, h234, hJM, hin, h15, hT, hy, hd, hm, h64, h65, -, hPBf, -⟩ :=
      levelPreH2_run (p := p) (τ := τL K cap l) (Tr := TrL l) (fl := flL l) (Bk := Bk) hw Gr st hl hn
        mstS (hmst l ω) hcapm hONE hdv edges ord (hTrL l) (fun f _ => rfl) (fun a => (hcappos a).le)
        (fun f _ => hcappos f) hD hK ht₀ hG hz₀ hz₀' hE hN hE0w hSw hTop hRBw hY hHw hBk h2F hzx
        hMx hOF hFP hPB hCB hRY hONEc hDVc hH hHE
    have hlen := LevelInputs.priR_length m _ l nb hl
    refine ⟨l, nb, st1, c1, y, d, hl, hG, q, h234, hJM, hin, h15, hT, hy, hd, hm, h64, h65, ?_⟩
    refine List.ext_getElem (by simp [LevelInputs.priOut, hlen]) fun i hi1 hi2 => ?_
    have hi : i < m := by simpa [LevelInputs.priOut] using hi1
    simp only [LevelInputs.priOut, List.getElem_map, List.getElem_range]
    rw [hPBf i hi, List.getD_eq_getElem _ _ (by omega)]
  refine seq_close_off (p := p) _ _ st (selAbs m REC) (LevelInputs.priOut m PB)
    (coins.map (rOut (priR m) st.pos)) (κH Gr D K hK qc cap TrL t₀ zx)
    (κH_prob Gr D K hK qc cap TrL t₀ zx) (measurableSet_badPriH st.pos) ?_ ?_
  · refine close_of_agree (measurable_outMap _ _ _)
      (measurable_rOut (LevelInputs.hasLaw_priR m).1 st.pos) (measurableSet_badPriH st.pos)
      fun ω hω => ?_
    obtain ⟨l, nb, st1, c1, y, d, hl, -, ⟨k, he⟩, -, -, -, -, -, -, -, -, -, -, hout⟩ := pre ω hω
    rw [outMap_of_normal (runS_of_exec he), hout]
    simp [rOut, hl]
  · intro ω hω st1' c' hr
    obtain ⟨l, nb, st1, c1, y, d, hl, hG, ⟨k, he⟩, h234, hJM, hin, h15, hT, hy, hd, hm, h64, h65,
      hout⟩ := pre ω hω
    have hst : st1' = st1 := by
      rw [runS_of_exec he] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      exact hr.2.1.symm
    subst hst
    rw [hout]
    set J := Jl D K cap TrL t₀ zx l with hJ
    have hsel : coins.map (outMap w p (LevelHorizon.selStop 234 (fun J => levelStop n m K P Z A T Ev
        ((J + 1) * m) H (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD OB REC Lab Mp Nl Q J (Nat.ceil qc + 1)) M)
        st1' (selAbs m REC)) =
        coins.map (outMap w p (levelStop n m K P Z A T Ev ((J + 1) * m) H
        (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        ORD OB REC Lab Mp Nl Q J (Nat.ceil qc + 1)) st1' (selAbs m REC)) := by
      congr 1
      funext ω'
      rw [LevelHorizon.outMap_selStop h1 M (by omega) (by omega), h234]
    rw [hsel]
    have hLJ : (J + 1) * m ≤ (M + 1) * m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨hc, hint⟩ := DepthConcrete2.levelStopE_outMap_close (p := p) (qc := qc) hw Gr
      LevelStopE.eId (SGl D (TrL l) (τL K cap l) cap t₀) hy hd hm hK hKB hin h15 hT hLay
      (hsmall J hJM) (hsmallS J hJM) (by omega) (by omega) h64 h65 hBw hB1 hZL rfl hCL
      (le_trans (Nat.add_le_add_left hLJ _) hOR) hRT hn1 (by omega) hqc h2T
    have hκ : κH Gr D K hK qc cap TrL t₀ zx l =
        pmfPush (levelLaw (relabelS (sigmaOf (LevelStopE.eId (m := m)))
          (SGl D (TrL l) (τL K cap l) cap t₀)) K hK ((J + 1) * m))
          (some ∘ DepthConcrete2.phiE Gr LevelStopE.eId (SGl D (TrL l) (τL K cap l) cap t₀) K qc
            J) := by
      simp [κH, hG, hJ]
    rw [hκ]
    refine (close_of_integrals hc fun g _ => ?_).mono ?_
    · rw [hint g, lintegral_pmfPush]; rfl
    · exact le_iSup_of_le l (le_iSup_of_le y (le_iSup_of_le d
        (le_iSup_of_le ⟨hJM, hy, hd, hm⟩ (le_iSup_of_le st1'.pos le_rfl))))

/-- **Per draw, the level is close to the faithful step.** Off the exceptional set, the prefix
reaches a state from which the selected stopping level (horizon `J = jx (gIdx zx)` of the drawn
tree times, exactly the faithful theorem's `M`) is within `2·levelErr + Σ_a cap a · t₀` of the
faithful stop-exact step on `G` with horizon `x = gIdx zx`, for every `[0,1]`-valued functional. -/
theorem levelStepH2_faithful_draw (hw : 2 ≤ w) {n m : ℕ} [Nonempty (Fin m)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ zx : ℤ} {t₀ : ℝ}
    {flL : List ℕ → ℕ → ℕ} {cap : Fin m → ℝ} {TrL : List ℕ → Finset (Fin m)} (st : State)
    (mstS : Stmt) {cMs : List ℕ → ℕ}
    (hmst : ∀ (l : List ℕ) (ω : ℕ → Bool) (s : State),
      EdgesIn Gr s.mem → (∀ j < m, s.mem (ORD + j) = j) → l.sum < 2 ^ w →
      (∀ f, f < m → s.mem (PB + f) = l.getD f 0) →
      (∀ f (hf : f < m), s.rmem (CB + f) = cap ⟨f, hf⟩) →
      ∃ s' c, Run w p mstS s ω s' c ∧ (∀ f, f < m → s'.mem (FB + f) = flL l f) ∧
        (∀ a, a < B → (a < FB ∨ FB + m ≤ a) → s'.mem a = s.mem a) ∧
        (∀ a, a < RB → s'.rmem a = s.rmem a) ∧ s'.pos = s.pos ∧ c ≤ cMs l)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hTrL : ∀ l (f : Fin m), f ∈ TrL l ↔ flL l f ≠ 0)
    (hcappos : ∀ a, 0 < cap a)
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hzx : z₀ ≤ zx) (hMx : (zx - z₀).toNat + m + 1 ≤ M)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (h2F : 2 * m ≤ FB) (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev)
    {P Z A T OB REC Lab Mp Nl Q : ℕ} {qc : ℝ}
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ J, J ≤ M → ∀ x ∈ procRegsU n m K P Z A T Ev ((J + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD,
      x.2 < 2 ^ w)
    (hsmallS : ∀ J, J ≤ M → ∀ x ∈ stopRegs n K P T J (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hKB : K ≤ 2 ^ Bk) (hBw : 2 ^ Bk < 2 ^ w) (hB1 : 1 ≤ Bk) (hZL : Z + K * n ≤ Lab)
    (hCL : CLay w n m Lab Mp Nl Q) (hOR : OB + (M + 1) * m ≤ REC) (hRT : REC + m ≤ T)
    (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w) (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w)
    (hHL : H + (M + 1) * m < 2 ^ w)  (ω : ℕ → Bool) (hω : ω ∉ badPriH w m K cap TrL t₀ st.pos)
    (φ : ℕ × Finset (Fin m) → ℝ≥0∞) (hφ : ∀ q, φ q ≤ 1) :
    ∃ l nb st1 c1, priR m (shift st.pos ω) = some (l, nb) ∧
      Run w p (levelPreH m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀ zx mstS) st ω st1 c1 ∧
      ∃ y d : ℕ → ℝ,
      (∫⁻ o, (fun o : Option (ℕ × Finset (Fin m)) => o.elim 0 φ) o ∂(coins.map
          (outMap w p (LevelHorizon.selStop 234 (fun J => levelStop n m K P Z A T Ev ((J + 1) * m) H
            (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
            ORD OB REC Lab Mp Nl Q J (Nat.ceil qc + 1)) M) st1 (DepthConcrete.selAbs m REC))) ≤
        (∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
          φ (i, forest Gr i (LevelStopE4.selListO (slotEdgeE LevelStopE.eId) idL
            (fun _ : Fin m => gridSet 1 D) (TrL l) (τL K cap l)
            (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))).symm (fun s => s.toList))
            Gr K qc c (gIdx 1 D zx))) ∂(AllCells.cellLaw (fun _ : Fin m => gridSet 1 D) cap)) +
          (levelErr (w := w) K Bk y d ((Jl D K cap TrL t₀ zx l + 1) * m) Ev OB st1.pos hK
              (SLl D (TrL l) (τL K cap l) cap t₀) +
            levelErr (w := w) K Bk y d ((Jl D K cap TrL t₀ zx l + 1) * m) Ev OB st1.pos hK
              (SLl D (TrL l) (τL K cap l) cap t₀) +
            ENNReal.ofReal (∑ a, cap a * t₀))) ∧
      (∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
          φ (i, forest Gr i (LevelStopE4.selListO (slotEdgeE LevelStopE.eId) idL
            (fun _ : Fin m => gridSet 1 D) (TrL l) (τL K cap l)
            (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))).symm (fun s => s.toList))
            Gr K qc c (gIdx 1 D zx))) ∂(AllCells.cellLaw (fun _ : Fin m => gridSet 1 D) cap)) ≤
        (∫⁻ o, (fun o : Option (ℕ × Finset (Fin m)) => o.elim 0 φ) o ∂(coins.map
          (outMap w p (LevelHorizon.selStop 234 (fun J => levelStop n m K P Z A T Ev ((J + 1) * m) H
            (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
            ORD OB REC Lab Mp Nl Q J (Nat.ceil qc + 1)) M) st1 (DepthConcrete.selAbs m REC)))) +
          (levelErr (w := w) K Bk y d ((Jl D K cap TrL t₀ zx l + 1) * m) Ev OB st1.pos hK
              (SLl D (TrL l) (τL K cap l) cap t₀) +
            levelErr (w := w) K Bk y d ((Jl D K cap TrL t₀ zx l + 1) * m) Ev OB st1.pos hK
              (SLl D (TrL l) (τL K cap l) cap t₀) +
            ENNReal.ofReal (∑ a, cap a * t₀)) := by
  classical
  have hw1 : 1 ≤ w := by omega
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  set Nb := badPriH w m K cap TrL t₀ st.pos with hNb
  have pre : ∀ ω, ω ∉ Nb → ∃ l nb st1 c1 y d,
      priR m (shift st.pos ω) = some (l, nb) ∧ GoodH K cap TrL t₀ l ∧
      Run w p (levelPreH m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀ zx mstS) st ω st1 c1 ∧
      st1.regs 234 = Jl D K cap TrL t₀ zx l ∧ Jl D K cap TrL t₀ zx l ≤ M ∧
      SlotIn ((Jl D K cap TrL t₀ zx l + 1) * m) H Y y d st1 ∧ st1.regs 15 = 0 ∧
      TabInE LevelStopE.eId Gr (SGl D (TrL l) (τL K cap l) cap t₀)
        ((Jl D K cap TrL t₀ zx l + 1) * m) Ev H
        (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
        ORD st1.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((SGl D (TrL l) (τL K cap l) cap t₀).mean (slotBatch (E := Fin m) k)
        (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st1.regs 64 = K ∧ st1.regs 65 = Bk ∧
      LevelInputs.priOut m PB st1 = l := by
    intro ω hω
    have hB : ω ∉ Bad (priR m) st.pos (2 ^ w - 1) := fun h => hω (Or.inl h)
    obtain ⟨l, nb, hl, hn⟩ := LevelChain4.good_of_not_bad (w := w) hw1 hB
    have hG : GoodH K cap TrL t₀ l := by
      by_contra hG; exact hω (Or.inr ⟨l, nb, hl, hG⟩)
    obtain ⟨st1, c1, y, d, q, h234, hJM, hin, h15, hT, hy, hd, hm, h64, h65, -, hPBf, -⟩ :=
      levelPreH2_run (p := p) (τ := τL K cap l) (Tr := TrL l) (fl := flL l) (Bk := Bk) hw Gr st hl hn
        mstS (hmst l ω) hcapm hONE hdv edges ord (hTrL l) (fun f _ => rfl) (fun a => (hcappos a).le)
        (fun f _ => hcappos f) hD hK ht₀ hG hz₀ hz₀' hE hN hE0w hSw hTop hRBw hY hHw hBk h2F hzx
        hMx hOF hFP hPB hCB hRY hONEc hDVc hH hHE
    have hlen := LevelInputs.priR_length m _ l nb hl
    refine ⟨l, nb, st1, c1, y, d, hl, hG, q, h234, hJM, hin, h15, hT, hy, hd, hm, h64, h65, ?_⟩
    refine List.ext_getElem (by simp [LevelInputs.priOut, hlen]) fun i hi1 hi2 => ?_
    have hi : i < m := by simpa [LevelInputs.priOut] using hi1
    simp only [LevelInputs.priOut, List.getElem_map, List.getElem_range]
    rw [hPBf i hi, List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨l, nb, st1, c1, y, d, hl, hG, q, h234, hJM, hin, h15, hT, hy, hd, hm, h64, h65, -⟩ :=
    pre ω hω
  refine ⟨l, nb, st1, c1, hl, q, y, d, ?_⟩
  set J := Jl D K cap TrL t₀ zx l with hJ
  have hsel : coins.map (outMap w p (LevelHorizon.selStop 234 (fun J => levelStop n m K P Z A T Ev
      ((J + 1) * m) H (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7)
      (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD OB REC Lab Mp Nl Q J (Nat.ceil qc + 1)) M)
      st1 (selAbs m REC)) =
      coins.map (outMap w p (levelStop n m K P Z A T Ev ((J + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
      ORD OB REC Lab Mp Nl Q J (Nat.ceil qc + 1)) st1 (selAbs m REC)) := by
    congr 1
    funext ω'
    rw [LevelHorizon.outMap_selStop h1 M (by omega) (by omega), h234]
  rw [hsel]
  have hLJ : (J + 1) * m ≤ (M + 1) * m := Nat.mul_le_mul_right _ (by omega)
  have hxt : t₀ ≤ gIdx 1 D zx :=
    (lt_of_lt_of_le hz₀ ((gIdx_strictMono one_pos hD).monotone hzx)).le
  have key := DepthConcrete2.levelStopE_outMap_faithful (p := p) (n := n) hw LevelStopE.eId
    (lst := idL) (fun s a => mem_idL s a) (Γ := fun _ : Fin m => gridSet 1 D) (Tr := TrL l)
    (τ := τL K cap l) (cap := cap) (δ := 1 / ((D : ℝ) + 1)) (fun _ => isGrid_gridSet one_pos hD)
    (by rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
        linarith) Gr qc (fun a => (hcappos a).le) ht₀ hxt hG (K := K) (P := P) (Z := Z) (A := A)
    (T := T) (Ev := Ev)
    (H := H) (TO := B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7)
    (TL := B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) (OR := ORD) (Y := Y) (B := Bk) (OB := OB)
    (REC := REC) (Lab := Lab) (Mp := Mp) (Nl := Nl) (Q := Q) hy hd hm hK hKB (st0 := st1) φ hφ
  simp only at key
  rw [jx_relabel (sigmaOf (LevelStopE.eId (m := m))) D (TrL l) (τL K cap l) t₀ (gIdx 1 D zx),
    show Fintype.card (Fin m) + AllCells.jx (fun _ : Fin m => gridSet 1 D) (TrL l) (τL K cap l) t₀
      (gIdx 1 D zx) * Fintype.card (Fin m) = (J + 1) * m by simp [Fintype.card_fin, hJ, Jl]; ring]
    at key
  exact key hin h15 hT hLay (hsmall J hJM) (hsmallS J hJM)
    (lt_of_le_of_lt (Nat.add_le_add_left hLJ H) hHL)
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add hLJ hLJ) Y) 1) hY)
    h64 h65 hBw hB1
    hZL hCL (le_trans (Nat.add_le_add_left hLJ _) hOR) hRT hn1
    (lt_of_le_of_lt (Nat.add_le_add_right hJM 2) hM2) hqc h2T

/-- **The cost of one level step with the horizon as data**, on the good event of all readers:
the prefix's bound plus the stopping level's run bound (`LevelCostE.levelStopE_run_cost` at
horizon `J`) plus `4M` for the selector. -/
theorem levelStepH2_run_cost (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    -- the sampled priorities
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    -- input data in memory
    -- the tree-flag stage
    (mstS : Stmt) {cMs : ℕ}
    (hmst : ∀ s : State, EdgesIn Gr s.mem → (∀ j < m, s.mem (ORD + j) = j) →
      l.sum < 2 ^ w → (∀ f, f < m → s.mem (PB + f) = l.getD f 0) →
      (∀ f (hf : f < m), s.rmem (CB + f) = cap ⟨f, hf⟩) →
      ∃ s' c, Run w p mstS s ω s' c ∧ (∀ f, f < m → s'.mem (FB + f) = fl f) ∧
        (∀ a, a < B → (a < FB ∨ FB + m ≤ a) → s'.mem a = s.mem a) ∧
        (∀ a, a < RB → s'.rmem a = s.rmem a) ∧ s'.pos = s.pos ∧ c ≤ cMs)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    -- the initial trees and their times
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
    -- the level's grid and start time
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hτ0 : ∀ f ∈ Tr, t₀ < τ f)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    -- word sizes
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + (((M + 1) * m) + ((M + 1) * m)) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    -- layout
    (h2F : 2 * m ≤ FB) {zx : ℤ} (hzx : z₀ ≤ zx) (hMx : (zx - z₀).toNat + m + 1 ≤ M)
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + ((M + 1) * m) ≤ Ev)  
    {P Z A T OB REC Lab Mp Nl Q : ℕ} {qc : ℝ}
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ J, J ≤ M → ∀ x ∈ procRegsU n m K P Z A T Ev ((J + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD,
      x.2 < 2 ^ w)
    (hsmallS : ∀ J, J ≤ M → ∀ x ∈ stopRegs n K P T J (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hBw : 2 ^ Bk < 2 ^ w) (hB1 : 1 ≤ Bk) (hZL : Z + K * n ≤ Lab)
    (hCL : CLay w n m Lab Mp Nl Q) (hOR : OB + (M + 1) * m ≤ REC) (hRT : REC + m ≤ T)
    (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w) (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w)
    (hHL : H + (M + 1) * m < 2 ^ w) :
    ∃ st1 c1 y d, Run w p (levelPreH m FB CB PB B RB D E0 K M ONE Y DVA H Bk z₀ zx mstS)
        st ω st1 c1 ∧
      c1 ≤ 9 * nb + (13 * nb + 60) * m + (45 * m + 30) * m + 13 * (1024 * K * (2 * D)) +
        13 * E0 + M * (26 * D + 13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 218) + 64 * M +
        84 * ((M + 1) * m) + m * (13 * (D + 1 + D) + 40) +
        (13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 80) * ((M + 1) * m) + 182 * m + 1100 + cMs + 1 +
        20 * (M + 1) + 60 ∧
      st1.pos = st.pos + nb ∧ AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) ≤ M ∧
      ∀ {i ni ns : ℕ} {hs : List ℕ}, uniformU K Bk (shift st1.pos ω) = some (i, ni) →
        slotsReader y d ((AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) + 1) * m) (shift (st1.pos + ni) ω) = some (hs, ns) →
        ns + 2 < 2 ^ w →
        Ev + 2 * (evsOfE LevelStopE.eId (LevelStep.SGl D Tr τ cap t₀) hs).length ≤ OB →
        ∃ st' c, Run w p (levelStepH n m FB CB PB B RB D E0 K M ONE Y DVA H Bk P Z A T Ev ORD OB
            REC Lab Mp Nl Q (Nat.ceil qc + 1) z₀ zx mstS) st ω st' c ∧ i < K ∧
          c ≤ c1 + 40 * ni + 190 * ns +
            (evsOfE LevelStopE.eId (LevelStep.SGl D Tr τ cap t₀) hs).length *
              lvlPerEv n K (AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx)) + lvlConst n m K (AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx)) ((AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) + 1) * m) + 4 * M + 1 := by
  obtain ⟨st1, c1, y, d, q1, h234, hJM, hin, h15, hT, hy, hd, hm, h64, h65, hpos, -, hc1⟩ :=
    levelPreH2_run (p := p) hw Gr st hl hn mstS hmst hcapm hONE hdv edges ord hTr hτ hcap hcapT hD
      hK ht₀ hτ0 hz₀ hz₀' hE hN hE0w hSw hTop hRBw hY hHw hBk h2F hzx hMx hOF hFP hPB hCB hRY
      hONEc hDVc hH hHE
  refine ⟨st1, c1, y, d, q1, hc1, hpos, hJM, fun {i ni ns hs} hu hsl hns hfit => ?_⟩
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  set J := AllCells.jx (fun _ : Fin m => gridSet 1 D) Tr τ t₀ (gIdx 1 D zx) with hJ
  have hLJ : (J + 1) * m ≤ (M + 1) * m := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨st', c, q2, hiK, -, -, -, -, hc⟩ :=
    LevelCostE.levelStopE_run_cost (p := p) (qc := qc) hw Gr LevelStopE.eId
      (LevelStep.SGl D Tr τ cap t₀) hy hd hin h15 hT hLay (hsmall J hJM) (hsmallS J hJM)
      (lt_of_le_of_lt (Nat.add_le_add_left hLJ H) hHL)
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add hLJ hLJ) Y) 1) hY)
      h64 h65 hBw hB1 hZL rfl hCL (le_trans (Nat.add_le_add_left hLJ _) hOR) hRT hn1
      (lt_of_le_of_lt (Nat.add_le_add_right hJM 2) hM2) hqc h2T hu hsl hns hfit
  obtain ⟨c', q3, hc'⟩ := LevelHorizon.run_selStop (p := p) (R := 234) (st := st1) (st' := st') (c := c) (ω := ω)
    (f := fun J => levelStop n m K P Z A T Ev ((J + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7)
      ORD OB REC Lab Mp Nl Q J (Nat.ceil qc + 1)) h1 M (by omega) (by rw [h234]; exact hJM)
    (by rw [h234]; exact q2)
  exact ⟨st', _, q1.seq q3, hiK, by omega⟩

end LawH2


/-! ## The machine's initial-tree stage in the interface form -/

section MstIface



open ExactMinCut.Section10.LevelStep ExactMinCut.Section10.LevelStepLaw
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
open ExactMinCut.Section10.LevelInputs (priR)
open scoped ENNReal





variable {w : ℕ} {p : Program}

open ExactMinCut.Model.Programs (EdgesIn)

/-- The initial tree of the sampled priorities `l`: `mstSel` (Kruskal by decreasing `2^{R}c`,
identifier tie-break). -/
def trM {n m : ℕ} (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m)) (K : ℕ) (l : List ℕ) :
    Finset (Fin m) :=
  MSTMain.mstSel Gr K (List.finRange m) (fun f => l.getD f 0, id)

/-- Its flags. -/
def flM {n m : ℕ} (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m)) (K : ℕ) (l : List ℕ)
    (f : ℕ) : ℕ :=
  if h : f < m then (if (⟨f, h⟩ : Fin m) ∈ trM Gr K l then 1 else 0) else 0

lemma mem_trM {n m : ℕ} (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m)) (K : ℕ)
    (l : List ℕ) (f : Fin m) : f ∈ trM Gr K l ↔ flM Gr K l f ≠ 0 := by
  unfold flM; simp only [f.2, ↓reduceDIte]; split_ifs with h <;> simp [h]

/-- The cost of the stage. -/
def cMst (n m : ℕ) (l : List ℕ) : ℕ :=
  (13 * l.sum + 60) * m + (45 * m + 30) * m + (21 * n + 60) * m + 14 * n + 15 * m + 120

lemma getD_le_sum : ∀ (l : List ℕ) (f : ℕ), l.getD f 0 ≤ l.sum
  | [], f => by simp
  | a :: l, 0 => by simp
  | a :: l, f + 1 => by
    simp only [List.getD_cons_succ, List.sum_cons]
    have := getD_le_sum l f; omega

/-- **The machine's initial-tree stage satisfies the interface** of `chainH2_run` /
`levelStepH2_close` (`hmst`), with flags `flM` of the tree `trM = mstSel …` and cost `cMst`. -/
theorem mst_iface (hw : 2 ≤ w) {n m : ℕ} (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m))
    {K : ℕ} (hK : 0 < K) (hcap : ∀ f, 0 < Gr.cap f) {FB CB PB B RB ORD : ℕ}
    (hEO : 2 * m ≤ ORD) (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hLw : B + m + n < 2 ^ w) (hCB : CB + m ≤ RB) (hTw : RB + m < 2 ^ w) :
    ∀ (l : List ℕ) (ω : ℕ → Bool) (s : State),
      EdgesIn Gr s.mem → (∀ j < m, s.mem (ORD + j) = j) → l.sum < 2 ^ w →
      (∀ f, f < m → s.mem (PB + f) = l.getD f 0) →
      (∀ f (hf : f < m), s.rmem (CB + f) = Gr.cap ⟨f, hf⟩) →
      ∃ s' c, Run w p (MSTStage.mstStage n m FB CB PB ORD B (B + m) RB) s ω s' c ∧
        (∀ f, f < m → s'.mem (FB + f) = flM Gr K l f) ∧
        (∀ a, a < B → (a < FB ∨ FB + m ≤ a) → s'.mem a = s.mem a) ∧
        (∀ a, a < RB → s'.rmem a = s.rmem a) ∧ s'.pos = s.pos ∧ c ≤ cMst n m l := by
  intro l ω s hed hord hsum hPBs hCBs
  obtain ⟨s', c, q, hfl, hfr, hrf, hpos, hc⟩ :=
    MSTStage.mstStage_run (p := p) (ω := ω) hw Gr hK hcap (FB := FB) (CB := CB) (PB := PB)
      (ORD := ORD) (OA := B) (LB := B + m) (TD := RB) (Rmax := l.sum)
      (R := fun f => l.getD f 0) s hsum (fun f => getD_le_sum l f)
      (fun f => hPBs f f.2) (fun f => hCBs f f.2) hed hord hEO hOF hFP (by omega) le_rfl hLw hCB hTw
  refine ⟨s', c, q, fun f hf => ?_, fun a ha hb => hfr a (by omega), fun a ha => hrf a (Or.inl ha),
    hpos, hc⟩
  rw [hfl id ⟨f, hf⟩]
  simp [flM, hf, trM]

set_option maxHeartbeats 800000 in
/-- **The law of one level step with the machine's initial tree.** `levelStepH2_close` with the
tree-flag stage `MSTStage.mstStage`: the step's initial tree is `trM = mstSel Gr K (finRange m)`
of the sampled priorities, exactly `algStepMST`'s initial tree. -/
theorem levelStepM_close (hw : 2 ≤ w) {n m : ℕ} [Nonempty (Fin m)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ zx : ℤ} {t₀ : ℝ}
    (st : State)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = Gr.cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hcappos : ∀ a, 0 < Gr.cap a)
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hzx : z₀ ≤ zx) (hMx : (zx - z₀).toNat + m + 1 ≤ M)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (hEO : 2 * m ≤ ORD) (hLw : B + m + n < 2 ^ w) (h2F : 2 * m ≤ FB) (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev)
    {P Z A T OB REC Lab Mp Nl Q : ℕ} {qc : ℝ}
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ J, J ≤ M → ∀ x ∈ procRegsU n m K P Z A T Ev ((J + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD,
      x.2 < 2 ^ w)
    (hsmallS : ∀ J, J ≤ M → ∀ x ∈ stopRegs n K P T J (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hKB : K ≤ 2 ^ Bk) (hBw : 2 ^ Bk < 2 ^ w) (hB1 : 1 ≤ Bk) (hZL : Z + K * n ≤ Lab)
    (hCL : CLay w n m Lab Mp Nl Q) (hOR : OB + (M + 1) * m ≤ REC) (hRT : REC + m ≤ T)
    (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w) (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w)
    (hHL : H + (M + 1) * m < 2 ^ w) :
    Close (coins.map (outMap w p (levelStepH n m FB CB PB B RB D E0 K M ONE Y DVA H Bk P Z A T Ev
        ORD OB REC Lab Mp Nl Q (Nat.ceil qc + 1) z₀ zx (MSTStage.mstStage n m FB CB PB ORD B (B + m) RB)) st (selAbs m REC)))
      (stepIdealH Gr D K hK qc Gr.cap (trM Gr K) t₀ zx st.pos)
      (coins (badPriH w m K Gr.cap (trM Gr K) t₀ st.pos) + errSupH w D K M Bk Ev OB hK Gr.cap (trM Gr K) t₀ zx +
        coins (badPriH w m K Gr.cap (trM Gr K) t₀ st.pos))
    := by
  exact levelStepH2_close (p := p) hw Gr st (MSTStage.mstStage n m FB CB PB ORD B (B + m) RB)
    (mst_iface hw Gr hK hcappos hEO hOF hFP hPB hLw (by omega) (by omega)) hcapm hONE hdv edges ord
    (mem_trM Gr K) hcappos hD hK ht₀ hz₀ hz₀' hE hzx hMx hN hE0w hSw hTop hRBw hY hHw hBk h2F hOF
    hFP hPB hCB hRY hONEc hDVc hH hHE hLay hsmall hsmallS hKB hBw hB1 hZL hCL hOR hRT hn1 hM2 hqc
    h2T hHL

end MstIface

end

end ExactMinCut.Section10.LevelStepM

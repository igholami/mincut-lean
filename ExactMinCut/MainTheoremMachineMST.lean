import Mathlib
import ExactMinCut.PolylogWord
import ExactMinCut.MainTheoremMST

/-!
# The machine-side main theorems against the faithful tower `mainLawMST`

Paper reference: Theorem 1.2, §9–§10.

The machine-side chain (`MainTheoremMachine2`, `MainTheoremOracle`, `MainTheoremRooting`,
`MainTheoremPrep`, `PolylogWord`) was stated with the closeness hypothesis `hclose` against
`OrderMain.mainLawOrd`. Those proofs use the target law only through its common guarantee
`targetProb s`, via `trials_success_marginR`, which takes any tree law with that guarantee. This
file restates the chain for an arbitrary target tree law with the guarantee, and instantiates it
with the faithful tower `MSTMain.mainLawMST`: maximum-spanning-tree initial trees and one
predecessor call per level.

* `machine_oracle_finalG`: `machine_oracle_finalR` for any target law `Lw` with the guarantee.
* `machine_oracle_final_progG`: the complete procedure (recursion → start-state program → machine
  Algorithm 1, realized work), any target law.
* `machine_prog_two_thirds_logG`: success probability `> 2/3` under `w ≥ 3·⌈log₂(17·B·D·U)⌉`,
  any target law.
* **`machine_prog_two_thirds_log_mst`**: the same with `hclose` against `mainLawMST`.

The remaining hypotheses are those of `PolylogWord.machine_prog_two_thirds_log`: the per-level
error decomposition, the closeness of the machine tree law, the recursion's output interface
(`PrepIn`, spanning-tree output), the layout, and the recursion's expected cost.
-/

namespace ExactMinCut.MachineMain.MSTM

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Model
  ExactMinCut.Model.Programs ExactMinCut.Section10 ExactMinCut.OrderMain ExactMinCut.WorkMain
  ExactMinCut.Section10.RecursionProgram ExactMinCut.Section09.TieBreak
  ExactMinCut.Section09.CompSched ExactMinCut.MachineMain ExactMinCut.MachineMain.Prep
  ExactMinCut.MachineMain.Polylog
open ExactMinCut.Section05 (output coinSpace outputVec sharedVec coinVec)
open ExactMinCut.Section05.Alg1Full (alg1Full PIn PLay)
open ExactMinCut.Section08 (TreeLaw HasCommonGuarantee)
open scoped ENNReal

noncomputable section

/-! ### Generic versions: any tree law with the common guarantee -/

section GenR

variable {n m : ℕ} {L : Section05.Selection.Addr} {F0 CB RB a₀ w₀ w : ℕ} {p : Program}

/-- **`machine_oracle_finalR` for any target tree law** `Lw` with the common guarantee
`targetProb s` (on connected graphs): the machine law need only be close to `Lw`. -/
theorem machine_oracle_finalG (s : ℕ) (G : Multigraph (Fin n) (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n)) (r : Fin n) (ρ : Rooting G)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {oSt : Finset (Fin m) → State}
    (hO : ∀ T, PIn G (ρ.tree T) L RB a₀ (oSt T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (Lw : G.Spans univ → TreeLaw G) (hLw : ∀ h, HasCommonGuarantee G (Lw h) (targetProb s))
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr) (Lw h).μ ε)
    {wk : MΩ₂ → ℝ≥0∞} (hwk : Measurable wk) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0) (hWt : W₁ ≠ ⊤)
    (hW : ∫⁻ x, wk x ∂mtrial2 ≤ W₁) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * W₁) ω) ∧
      (∀ ω, G.minCut ≤ machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * W₁) ω) ∧
      2 / 3 + 2 / 75 - trialsCount s * ε.toReal <
        (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
          {ω | machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * W₁) ω = G.minCut} := by
  set B := trialsCount s
  have hB := trialsCount_pos s
  set W : ℝ≥0∞ := (B : ℝ≥0∞) * W₁
  have hcut : ∀ ω, ∃ S, Multigraph.IsCut S ∧
      G.cutCap S = machOFinal G r s w p L F0 CB RB tr oSt wk W ω := by
    intro ω
    unfold machOFinal
    split_ifs with h
    · unfold machOCapped
      split_ifs
      · exact ⟨{r}, isCut_singleton hV, rfl⟩
      · obtain ⟨i, -, hi⟩ := exists_mem_eq_inf'
          (⟨⟨0, hB⟩, mem_univ _⟩ : (univ : Finset (Fin B)).Nonempty)
          fun i => mtOut (n := n) w p L F0 CB RB tr oSt (ω i)
        rw [hi]
        exact moOut_isCut (ρ.ne _) lay pl (hO _) _
    · exact zero_cut_of_minCut_eq_zero G hV (minCut_eq_zero_of_not_spans G h)
  refine ⟨hcut, fun ω => ?_, ?_⟩
  · obtain ⟨S, hS, hSeq⟩ := hcut ω
    rw [← hSeq]; exact G.minCut_le hS
  by_cases hsp : G.Spans univ
  swap
  · have : {ω : Fin B → MΩ₂ | machOFinal G r s w p L F0 CB RB tr oSt wk W ω = G.minCut} =
        Set.univ := by
      ext ω
      simp [machOFinal, hsp, minCut_eq_zero_of_not_spans G hsp]
    rw [this, probReal_univ]
    have : (0 : ℝ) ≤ B * ε.toReal := by positivity
    linarith
  have hlam := minCut_pos_of_spans G hpos hV hsp
  set Lw := Lw hsp
  have := Lw.isProb
  set Y := mtOut (n := n) w p L F0 CB RB tr oSt
  obtain ⟨hY, hlaw1⟩ := mtOut_lawR (p := p) ρ lay pl htr hO
  set P := Measure.pi fun _ : Fin B => mtrial2
  set SS := {y : Fin B → ℝ | ∃ i, y i = G.minCut}
  have hSS : MeasurableSet SS := by
    have : SS = ⋃ i, (fun y : Fin B → ℝ => y i) ⁻¹' {G.minCut} := by ext y; simp [SS]
    rw [this]
    exact MeasurableSet.iUnion fun i => measurable_pi_apply i (measurableSet_singleton _)
  have hYY : Measurable fun (ω : Fin B → MΩ₂) (i : Fin B) => Y (ω i) :=
    Measurable.of_eval fun i => hY.comp (measurable_pi_apply i)
  have hto := measurable_trialOutR ρ
  have hTT : Measurable fun (θ : Fin B → Finset (Fin m) × (Fin m → ℕ → Bool)) (i : Fin B) =>
      trialOutR ρ (θ i) :=
    Measurable.of_eval fun i => hto.comp (measurable_pi_apply i)
  have hlawY : P.map (fun ω i => Y (ω i)) =
      Measure.pi fun _ : Fin B => ((coins.map tr).prod (coinSpace (Fin m))).map (trialOutR ρ) := by
    rw [Measure.pi_map_pi (fun _ => hY.aemeasurable), hlaw1]
  have hlawM : (trials G Lw B).map (fun θ i => trialOutR ρ (θ i)) =
      Measure.pi fun _ : Fin B => (trialμ G Lw).map (trialOutR ρ) := by
    rw [trials, Measure.pi_map_pi (fun _ => hto.aemeasurable)]
  have hc1 : Close (((coins.map tr).prod (coinSpace (Fin m))).map (trialOutR ρ))
      ((trialμ G Lw).map (trialOutR ρ)) ε := by
    rw [trialμ]
    simpa using (close_prod (hclose hsp) (close_refl (coinSpace (Fin m)))).map hto
  have hcl := (close_pi hc1 B).set hSS
  rw [← hlawY, ← hlawM, Measure.map_apply hYY hSS, Measure.map_apply hTT hSS] at hcl
  have h43 := trials_success_marginR ρ s Lw (hLw hsp) hlam
  have hAeq : {θ : Fin B → Finset (Fin m) × (Fin m → ℕ → Bool) |
      ∃ i, trialOutR ρ (θ i) = G.minCut} = (fun θ i => trialOutR ρ (θ i)) ⁻¹' SS := rfl
  rw [hAeq] at h43
  have hBε : (B : ℝ≥0∞) * ε ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hε
  have hT : (trials G Lw B).real ((fun θ i => trialOutR ρ (θ i)) ⁻¹' SS) ≤
      P.real ((fun ω i => Y (ω i)) ⁻¹' SS) + B * ε.toReal := by
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hBε⟩) hcl.2
    rw [ENNReal.toReal_add (measure_ne_top _ _) hBε, ENNReal.toReal_mul,
      ENNReal.toReal_natCast] at h2
    simpa [measureReal_def] using h2
  have hwm : Measurable (trialsWork (B := B) wk) := measurable_trialsWork hwk
  have hint : ∫⁻ ω, trialsWork wk ω ∂P ≤ W := by
    rw [lintegral_trialsWork _ hwk]; exact mul_le_mul' le_rfl hW
  have hW0' : W ≠ 0 := mul_ne_zero (by exact_mod_cast hB.ne') hW0
  have hWt' : W ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hWt
  have hC := cap_prob_le P (trialsWork wk) hwm.aemeasurable hW0' hWt' hint
  set C := {ω : Fin B → MΩ₂ | 6 * W ≤ trialsWork wk ω}
  set Succ := {ω | machOFinal G r s w p L F0 CB RB tr oSt wk W ω = G.minCut}
  have hsub : (fun ω i => Y (ω i)) ⁻¹' SS ⊆ Succ ∪ C := by
    intro ω hω
    by_cases hc : 6 * W ≤ trialsWork wk ω
    · exact Or.inr hc
    · left
      obtain ⟨i, hi⟩ := hω
      show machOFinal G r s w p L F0 CB RB tr oSt wk W ω = G.minCut
      simp only [machOFinal, hsp, ite_true, machOCapped, hc, ite_false]
      refine le_antisymm ?_ ?_
      · exact (inf'_le _ (mem_univ i)).trans (le_of_eq hi)
      · refine le_inf' _ _ fun j _ => ?_
        obtain ⟨S, hS, hSeq⟩ := moOut_isCut (p := p) (ρ.ne (tr (ω j).1)) lay pl (hO _) (ω j).2
        show G.minCut ≤ moOut w p (alg1Full n m L F0 CB RB) (oSt (tr (ω j).1)) (ω j).2
        rw [← hSeq]
        exact G.minCut_le hS
  have hU : P.real ((fun ω i => Y (ω i)) ⁻¹' SS) ≤ P.real Succ + P.real C :=
    (measureReal_mono hsub).trans (measureReal_union_le Succ C)
  linarith


end GenR

section GenP

variable {n m : ℕ} {L : Section05.Selection.Addr} {F0 CB RB a₀ w₁ w w₀ REC B : ℕ} {p : Program}

/-- **`machine_oracle_final_prog` for any target tree law** with the common guarantee. -/
theorem machine_oracle_final_progG (s : ℕ) (G : Multigraph (Fin n) (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n)) (r : Fin n)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₁ w) (pl : PLay n m L RB w)
    (hle : w₀ ≤ w) (hBm : 2 * m + 4 * n ≤ B) (hW0 : B + 3 * n + 2 * m + 2 < 2 ^ w₀)
    (hREC : 2 ^ w₀ ≤ REC) (hEB : 2 ^ w₀ ≤ L.EB) (hPB : 2 ^ w₀ ≤ L.PB) (hRw : REC + m < 2 ^ w)
    (hEw : L.EB + 2 * m < 2 ^ w) (hPw : L.PB + n < 2 ^ w)
    (hPE : L.PB + n ≤ L.EB ∨ L.EB + 2 * m ≤ L.PB)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr)
    (htrsp : G.Spans univ → ∀ ω, G.IsSpanningTree (tr ω))
    (ι : Finset (Fin m) → State) (hι : ∀ T, PrepIn G REC L.EB RB a₀ T (ι T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (Lw : G.Spans univ → TreeLaw G) (hLw : ∀ h, HasCommonGuarantee G (Lw h) (targetProb s))
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr) (Lw h).μ ε)
    (prog : Stmt) (st : State) (K : ℝ≥0∞) {good : Set (ℕ → Bool)} (hg : MeasurableSet good)
    {Wrec : ℝ≥0∞}
    (hWrec : ∫⁻ ω, good.indicator (haltCost w p prog st) ω ∂coins + K * coins goodᶜ ≤ Wrec)
    (hW0' : Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ 0)
    (hWt : Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ ⊤) :
    let oS := oStP w p REC B L.EB L.PB G tr ι
    let W₁ : ℝ≥0∞ := Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞)
    let wk : MΩ₂ → ℝ≥0∞ := fun x => min (haltCost w p prog st x.1) K +
      haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr (tr x.1))) x.2 +
      haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω) ∧
      (∀ ω, G.minCut ≤ machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω) ∧
      2 / 3 + 2 / 75 - trialsCount s * ε.toReal <
        (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
          {ω | machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω = G.minCut} := by
  intro oS W₁ wk
  have hn : 0 < n := by rw [Fintype.card_fin] at hV; omega
  by_cases hsp : G.Spans univ
  swap
  · -- disconnected: the procedure returns `0 = λ` and runs no trials
    have hz : ∀ ω, machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω = 0 := by
      intro ω; simp [machOFinal, hsp]
    have h0 := minCut_eq_zero_of_not_spans G hsp
    refine ⟨fun ω => ?_, fun ω => by rw [hz, h0], ?_⟩
    · rw [hz]; exact zero_cut_of_minCut_eq_zero G hV h0
    · have : {ω : Fin (trialsCount s) → MΩ₂ |
          machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω = G.minCut} =
          Set.univ := by
        ext ω; simp [hz, h0]
      rw [this, probReal_univ]
      have : (0 : ℝ) ≤ trialsCount s * ε.toReal := by positivity
      linarith
  -- connected: every trial tree is a spanning tree
  have hsp' := htrsp hsp
  have hfix : ∀ T, G.IsSpanningTree (fixT G tr T) := fun T => by
    unfold fixT; split_ifs with h
    · exact h
    · exact hsp' _
  have hfixT : ∀ T, G.IsSpanningTree T → fixT G tr T = T := fun T h => by simp [fixT, h]
  have hpin := fun T => prep_pin (p := p) (L := L) (RB := RB) (a₀ := a₀) hle hn G hBm hW0 hREC hEB
    hPB hRw hEw hPw hPE (hfix T) (hι (fixT G tr T))
  -- the rooting written by the program
  have hex : ∀ T, ∃ T' : RootedTree (Fin n),
      (∀ v : Fin n, (oS T).mem (L.PB + v) = T'.parent v) ∧
      ∀ S : Finset (Fin n), (treeBoundary T' S).card ≤ (fixT G tr T ∩ G.boundary S).card := by
    intro T
    obtain ⟨-, T', hpar, hbd, -⟩ := hpin T
    exact ⟨T', hpar, hbd⟩
  have htree : ∀ T, prepTree hn w p REC B L.EB L.PB G tr ι T = Classical.choose (hex T) := by
    intro T; unfold prepTree; rw [dite_eq_left (hex T)]
  let ρ : Rooting G :=
    { tree := prepTree hn w p REC B L.EB L.PB G tr ι
      ne := fun T => by
        obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hV
          (prepTree hn w p REC B L.EB L.PB G tr ι T).root
        exact ⟨⟨x, hx⟩, mem_univ _⟩
      bd := fun T hT S => by
        rw [htree]
        have h := (Classical.choose_spec (hex T)).2 S
        calc (treeBoundary (Classical.choose (hex T)) S).card
            ≤ (fixT G tr T ∩ G.boundary S).card := h
          _ = (T ∩ G.boundary S).card := by rw [hfixT T hT] }
  have hO : ∀ T, PIn G (ρ.tree T) L RB a₀ (oS T) := by
    intro T
    obtain ⟨-, T', hpar, -, hP⟩ := hpin T
    obtain ⟨-, hE, hR, hPs⟩ := hP
    refine ⟨fun v => ?_, hE, hR, hPs⟩
    show (oS T).mem (L.PB + v) = (prepTree hn w p REC B L.EB L.PB G tr ι T).parent v
    rw [htree]
    exact (Classical.choose_spec (hex T)).1 v
  -- the work
  set Cor : ℝ≥0∞ := ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞)
  have hc : Measurable (haltCost w p prog st) := measurable_haltCost prog st
  have h1 : Measurable fun x : MΩ₂ => min (haltCost w p prog st x.1) K :=
    (hc.comp measurable_fst).min measurable_const
  have hF2 : Measurable fun q : Finset (Fin m) × (ℕ → Bool) =>
      haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr q.1)) q.2 :=
    measurable_from_prod_countable_right fun T =>
      (measurable_haltCost (w := w) (p := p) (prepProg n m REC L.EB B L.PB) (ι (fixT G tr T)) :)
  have h2 : Measurable fun x : MΩ₂ =>
      haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr (tr x.1))) x.2 :=
    hF2.comp ((htr.comp measurable_fst).prodMk measurable_snd)
  have hF3 : Measurable fun q : Finset (Fin m) × (ℕ → Bool) =>
      haltCost w p (alg1Full n m L F0 CB RB) (oS q.1) q.2 :=
    measurable_from_prod_countable_right fun T =>
      (measurable_haltCost (w := w) (p := p) (alg1Full n m L F0 CB RB) (oS T) :)
  have h3 : Measurable fun x : MΩ₂ => haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2 :=
    hF3.comp ((htr.comp measurable_fst).prodMk measurable_snd)
  have hpre : ∀ x : MΩ₂, haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr (tr x.1))) x.2
      ≤ (prepCostP n m : ℝ≥0∞) := fun x => (hpin (tr x.1)).1 x.2
  have hor : ∀ x : MΩ₂, haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2 ≤ Cor :=
    fun x => haltCost_alg1Full_le (ρ.ne _) lay pl (hO _) x.2
  have hW : ∫⁻ x, wk x ∂mtrial2 ≤ W₁ := by
    have hfst : ∫⁻ x, min (haltCost w p prog st x.1) K ∂mtrial2 =
        ∫⁻ ω, min (haltCost w p prog st ω) K ∂coins := by
      have hm : MeasurePreserving Prod.fst mtrial2 coins := by
        unfold mtrial2; exact measurePreserving_fst
      exact hm.lintegral_comp (f := fun ω => min (haltCost w p prog st ω) K)
        (hc.min measurable_const)
    have htr' : ∫⁻ ω, min (haltCost w p prog st ω) K ∂coins ≤ Wrec := by
      have := lintegral_truncWork (E := Fin m) hc K hg
      unfold truncWork at this
      have hm : MeasurePreserving Prod.fst (mtrial (Fin m)) coins := by
        unfold mtrial; exact measurePreserving_fst
      rw [hm.lintegral_comp (f := fun ω => min (haltCost w p prog st ω) K)
        (hc.min measurable_const)] at this
      exact this.trans hWrec
    calc ∫⁻ x, wk x ∂mtrial2
        = ∫⁻ x, min (haltCost w p prog st x.1) K ∂mtrial2 +
            ∫⁻ x, haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr (tr x.1))) x.2
              ∂mtrial2 +
            ∫⁻ x, haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2 ∂mtrial2 := by
          rw [lintegral_add_left (f := fun x : MΩ₂ => min (haltCost w p prog st x.1) K +
              haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr (tr x.1))) x.2)
              (h1.add h2),
            lintegral_add_left (f := fun x : MΩ₂ => min (haltCost w p prog st x.1) K) h1]
      _ ≤ Wrec + ∫⁻ _, (prepCostP n m : ℝ≥0∞) ∂mtrial2 + ∫⁻ _, Cor ∂mtrial2 := by
          rw [hfst]
          exact add_le_add (add_le_add htr' (lintegral_mono hpre)) (lintegral_mono hor)
      _ = W₁ := by simp [W₁, Cor]
  exact machine_oracle_finalG (p := p) s G hpos hV r ρ lay pl htr hO hε Lw hLw hclose
    ((h1.add h2).add h3) hW0' hWt hW


end GenP

section GenL

/-- **The complete machine procedure (recursion → start-state program → machine Algorithm 1) with
the paper's constant and a logarithmic word size.** `machine_oracle_final_prog` with
`B·ε ≤ 2/75` from `eps_absorbed_log`: success probability `> 2/3` when
`w ≥ 3·⌈log₂(17·B·D·U)⌉`. -/
theorem machine_prog_two_thirds_logG {n m : ℕ} {L : Section05.Selection.Addr}
    {F0 CB RB a₀ w₁ w w₀ REC Bw : ℕ} {p : Program} (s : ℕ)
    (G : Multigraph (Fin n) (Fin m)) (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n))
    (r : Fin n) (lay : Section05.Alg1.Layout n m L F0 CB RB w₁ w) (pl : PLay n m L RB w)
    (hle : w₀ ≤ w) (hBm : 2 * m + 4 * n ≤ Bw) (hW0 : Bw + 3 * n + 2 * m + 2 < 2 ^ w₀)
    (hREC : 2 ^ w₀ ≤ REC) (hEB : 2 ^ w₀ ≤ L.EB) (hPB : 2 ^ w₀ ≤ L.PB) (hRw : REC + m < 2 ^ w)
    (hEw : L.EB + 2 * m < 2 ^ w) (hPw : L.PB + n < 2 ^ w)
    (hPE : L.PB + n ≤ L.EB ∨ L.EB + 2 * m ≤ L.PB)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr)
    (htrsp : G.Spans univ → ∀ ω, G.IsSpanningTree (tr ω))
    (ι : Finset (Fin m) → State) (hι : ∀ T, PrepIn G REC L.EB RB a₀ T (ι T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (Lw : G.Spans univ → TreeLaw G) (hLw : ∀ h, HasCommonGuarantee G (Lw h) (targetProb s))
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr) (Lw h).μ ε)
    (prog : Stmt) (st : State) (K : ℝ≥0∞) {good : Set (ℕ → Bool)} (hg : MeasurableSet good)
    {Wrec : ℝ≥0∞}
    (hWrec : ∫⁻ ω, good.indicator (haltCost w p prog st) ω ∂coins + K * coins goodᶜ ≤ Wrec)
    (hW0' : Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ 0)
    (hWt : Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ ⊤)
    {D U : ℕ} (hD : 0 < D) (hU : 1 ≤ U) {H : ℕ → ℝ} (hH : ∀ l, 0 ≤ H l) {Xf Nf : ℕ → ℝ → ℝ}
    (hX0 : ∀ l t, 0 ≤ Xf l t) {bad nf hor : ℕ → ℝ}
    (hdec : ε.toReal ≤ ∑ l ∈ Finset.range D, (bad l + nf l + hor l))
    (hbad : ∀ l < D, bad l ≤ Xf l (horizonChoice (trialsCount s) D (H l)) / (2 ^ w - 2))
    (hnf : ∀ l < D, ((capChoice (trialsCount s) D (Nf l (horizonChoice (trialsCount s) D (H l))) :
      ℝ) + 1) * nf l ≤ Nf l (horizonChoice (trialsCount s) D (H l)))
    (hhor : ∀ l < D, hor l ≤ H l * horizonChoice (trialsCount s) D (H l))
    (hXU : ∀ l < D, Xf l (horizonChoice (trialsCount s) D (H l)) ≤ 60 * (U : ℝ) ^ 3)
    (hw : 3 * Nat.clog 2 (17 * trialsCount s * D * U) ≤ w) :
    let oS := oStP w p REC Bw L.EB L.PB G tr ι
    let W₁ : ℝ≥0∞ := Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞)
    let wk : MΩ₂ → ℝ≥0∞ := fun x => min (haltCost w p prog st x.1) K +
      haltCost w p (prepProg n m REC L.EB Bw L.PB) (ι (fixT G tr (tr x.1))) x.2 +
      haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2
    2 / 3 < (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
      {ω | machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω = G.minCut} := by
  intro oS W₁ wk
  have hBε := eps_absorbed_log (trialsCount_pos s) hD hU hH hX0 hdec hbad hnf hhor hXU hw
  obtain ⟨-, -, h⟩ := machine_oracle_final_progG (p := p) s G hpos hV r lay pl hle hBm hW0
    hREC hEB hPB hRw hEw hPw hPE htr htrsp ι hι hε Lw hLw hclose prog st K hg hWrec hW0' hWt
  linarith


end GenL

/-! ### The faithful tower -/

section MST

open ExactMinCut.MSTMain

/-- **The complete machine procedure against the faithful tower, paper's constant, logarithmic
word size.** Recursion (tree map `tr`) → start-state program → machine Algorithm 1, the realized
work of all three, cap `6·B·W₁`. On every multigraph on `Fin n` with positive capacities and at
least two vertices, the output is a cut capacity `≥ λ` (`machine_oracle_final_progG`). With the
machine tree law `ε`-close to **`mainLawMST`** (the paper's tower: maximum-spanning-tree initial
trees, one predecessor call per level), the per-level error decomposition, per-level bits
`≤ 60·U³` and `w ≥ 3·⌈log₂(17·B·D·U)⌉`, it returns `λ` with probability `> 2/3`. -/
theorem machine_prog_two_thirds_log_mst {n m : ℕ} [Nonempty (Fin m)]
    {L : Section05.Selection.Addr} {F0 CB RB a₀ w₁ w w₀ REC Bw : ℕ} {p : Program}
    (σ : Fin m ≃ Fin m) {lst : Finset (Fin m) → List (Fin m)} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
    (ids : List (Fin m)) (s : ℕ) (v : ℕ → ℕ)
    (G : Multigraph (Fin n) (Fin m)) (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n))
    (r : Fin n) (lay : Section05.Alg1.Layout n m L F0 CB RB w₁ w) (pl : PLay n m L RB w)
    (hle : w₀ ≤ w) (hBm : 2 * m + 4 * n ≤ Bw) (hW0 : Bw + 3 * n + 2 * m + 2 < 2 ^ w₀)
    (hREC : 2 ^ w₀ ≤ REC) (hEB : 2 ^ w₀ ≤ L.EB) (hPB : 2 ^ w₀ ≤ L.PB) (hRw : REC + m < 2 ^ w)
    (hEw : L.EB + 2 * m < 2 ^ w) (hPw : L.PB + n < 2 ^ w)
    (hPE : L.PB + n ≤ L.EB ∨ L.EB + 2 * m ≤ L.PB)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr)
    (htrsp : G.Spans univ → ∀ ω, G.IsSpanningTree (tr ω))
    (ι : Finset (Fin m) → State) (hι : ∀ T, PrepIn G REC L.EB RB a₀ T (ι T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawMST σ hlst ids s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    (prog : Stmt) (st : State) (K : ℝ≥0∞) {good : Set (ℕ → Bool)} (hg : MeasurableSet good)
    {Wrec : ℝ≥0∞}
    (hWrec : ∫⁻ ω, good.indicator (haltCost w p prog st) ω ∂coins + K * coins goodᶜ ≤ Wrec)
    (hW0' : Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ 0)
    (hWt : Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ ⊤)
    {D U : ℕ} (hD : 0 < D) (hU : 1 ≤ U) {H : ℕ → ℝ} (hH : ∀ l, 0 ≤ H l) {Xf Nf : ℕ → ℝ → ℝ}
    (hX0 : ∀ l t, 0 ≤ Xf l t) {bad nf hor : ℕ → ℝ}
    (hdec : ε.toReal ≤ ∑ l ∈ Finset.range D, (bad l + nf l + hor l))
    (hbad : ∀ l < D, bad l ≤ Xf l (horizonChoice (trialsCount s) D (H l)) / (2 ^ w - 2))
    (hnf : ∀ l < D, ((capChoice (trialsCount s) D (Nf l (horizonChoice (trialsCount s) D (H l))) :
      ℝ) + 1) * nf l ≤ Nf l (horizonChoice (trialsCount s) D (H l)))
    (hhor : ∀ l < D, hor l ≤ H l * horizonChoice (trialsCount s) D (H l))
    (hXU : ∀ l < D, Xf l (horizonChoice (trialsCount s) D (H l)) ≤ 60 * (U : ℝ) ^ 3)
    (hw : 3 * Nat.clog 2 (17 * trialsCount s * D * U) ≤ w) :
    let oS := oStP w p REC Bw L.EB L.PB G tr ι
    let W₁ : ℝ≥0∞ := Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞)
    let wk : MΩ₂ → ℝ≥0∞ := fun x => min (haltCost w p prog st x.1) K +
      haltCost w p (prepProg n m REC L.EB Bw L.PB) (ι (fixT G tr (tr x.1))) x.2 +
      haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2
    2 / 3 < (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
      {ω | machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω = G.minCut} :=
  machine_prog_two_thirds_logG s G hpos hV r lay pl hle hBm hW0 hREC hEB hPB hRw hEw hPw hPE htr
    htrsp ι hι hε (fun h => mainLawMST σ hlst ids s v G hpos (minCut_pos_of_spans G hpos hV h))
    (fun h => mainLawMST_guarantee σ hlst ids s v G hpos (minCut_pos_of_spans G hpos hV h))
    hclose prog st K hg hWrec hW0' hWt hD hU hH hX0 hdec hbad hnf hhor hXU hw

end MST

end

end ExactMinCut.MachineMain.MSTM

import Mathlib
import ExactMinCut.Section06.Section6Program
import ExactMinCut.Section06.ScaleChain
import ExactMinCut.Section06.CompletedPrefix

/-!
# Section 6 with the machine's own scale law

The scale-selection program `ScaleChain.chProg` is deterministic apart from its test bits, so the
scale it outputs has a genuine law. This file turns that law into a scale law `μ0` for the faithful
Section 6 procedure `fullAlg` and composes it with the forest stage.

* `νS`: the output law of `chProg`, decoded to the binary-search index `b`
  (`U = 2^{b+1}·w`, `UofM`).
* `νS_none`: `chProg` halts almost surely (`chain_run` + `coins_none`).
* `μ0`, `νS_eq`: the index law as a PMF on `ℕ`; `νS = optLaw μ0` exactly.
* `μ0_bad`: **the machine scale is bad with probability at most `∑_{i ≤ T} testBound i`**
  (`chain_law`), in the form `fullAlg_bad` takes.
* `fullAlg_cor_6_2_machine`: **Corollary 6.2 for `fullAlg` with the machine's scale law** (only the
  parameter conditions of `fullAlg_cor_6_2'`, the bracket, and the per-test bound `δ₁ = ∑ testBound`).
* `scale_then_law`: the composition `chProg ; tail`. If, from every state `chProg` reaches
  normally, the tail's output law is the forest-stage law at the decoded scale (`htail`), then the
  whole program's output law is **exactly** `optLaw` of `fullAlg`'s returned-tree law with scale
  law `μ0`. `sec6_law` (`Section6Program`) is exactly such a tail law at a fixed scale.

**What is not glued (honest).** `htail` is a hypothesis: discharging it for
`tail = setup ; Section6Program.sec6Prog` needs that `chProg` preserves the forest stage's inputs
(the `lo` values, the pair table, capacities, the stored tree flags) and that the setup loads the
decoded `U` into the forest stage's register. `chain_run` states no memory frames for these
regions, so this is not proved here. The MA ordering (`maProg`) and the stored tree (`msfB`) are not
chained either: their outputs are inputs of the theorems below (`hMA`, `T₀`).

**Stored tree.** In the paper (§6.2, §6.3) "the stored tree" is the maximum spanning tree computed
before scale selection (its least edge gives the bracket `w`); an endpoint failure of the search
and an empty completed prefix both return it. `BoruvkaMSF.msfB` computes exactly the maximum
spanning tree. All results here hold for every spanning stored tree `T₀`.
-/

namespace ExactMinCut.Section06.Section6Full

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section06
open ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section10.DepthRun
open ExactMinCut.Section06.ScaleChain ExactMinCut.Section06.ScaleProg ExactMinCut.Section09.CountSampler
open ExactMinCut.Section09.CountSampler.Reader
open ExactMinCut.Section05 (shift coins_shift)
open Classical
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The machine's scale law -/

section ScaleLaw

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)

/-- The binary-search index read off the final state of `chProg`. -/
def decB (C : CPar) (Z : State) : ℕ := bsearch (fun j => decide (Z.mem (C.TB + j) ≠ 0)) 0 C.T

/-- The scale at index `b`. -/
def UofM (wr : ℝ) (b : ℕ) : ℝ := 2 ^ (b + 1) * wr

lemma UofM_pos {wr : ℝ} (h : 0 < wr) (b : ℕ) : 0 < UofM wr b := by unfold UofM; positivity

variable (w p) in
/-- **The output law of scale selection**, decoded to the index. -/
def νS (C : CPar) (Ls : ℝ) (st : State) : Measure (Option ℕ) :=
  coins.map (outMap w p (chProg C m nv (nDraw Ls)) st (decB C))

lemma νS_prob (C : CPar) (Ls : ℝ) (st : State) :
    IsProbabilityMeasure (νS (m := m) (nv := nv) w p C Ls st) := by
  have := Section6Program.coins_prob
  unfold νS
  infer_instance

variable (w p) in
/-- **The machine's scale law as a PMF on indices.** (`none`, which has probability `0` by
`νS_none`, is sent to index `0`.) -/
def μ0 (C : CPar) (Ls : ℝ) (st : State) : PMF ℕ :=
  haveI := νS_prob (w := w) (p := p) (m := m) (nv := nv) C Ls st
  (νS (m := m) (nv := nv) w p C Ls st).toPMF.bind fun o => o.elim (PMF.pure 0) PMF.pure

/-- A normal run of `chProg` whenever the test reader stops. -/
lemma outMap_some_of_reader {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls))
    {st : State} (hD : CData G ord C Ls wr 0 st) {ω : ℕ → Bool} {s : TestΩ (Fin m) Ls C.T} {n : ℕ}
    (hs : allTestsR G ord wr Ls C.T (shift st.pos ω) = some (s, n)) :
    ∃ Z c, runS w p (chProg C m nv (nDraw Ls)) st ω = some (.normal, Z, c) ∧
      Z.rregs 24 = UofM wr (decB C Z) := by
  obtain ⟨Z, c, ⟨k, hk⟩, -, -, hU⟩ := chain_run (p := p) G ord hC hD hs
  exact ⟨Z, c, runS_of_exec hk, hU⟩

/-- The set where the test reader never stops is measurable. -/
lemma measurableSet_readerNone {wr Ls : ℝ} (hwr : 0 < wr) (hLs : 0 < Ls) (T : ℕ) :
    MeasurableSet {ω | allTestsR G ord wr Ls T ω = none} := by
  have hlaw := hasLaw_allTestsR G ord hwr hLs T
  set R := allTestsR G ord wr Ls T
  have : {ω | R ω = none} = (⋃ s, R.Out s)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion,
      Reader.Out, not_exists]
    constructor
    · intro h s n h'; rw [h] at h'; simp at h'
    · intro h
      rcases hω : R ω with _ | ⟨s, n⟩
      · rfl
      · exact absurd hω (h s n)
  rw [this]
  exact (MeasurableSet.iUnion fun s => measurableSet_Out
    hlaw.1 s).compl

/-- **Scale selection halts almost surely.** -/
lemma νS_none {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {st : State}
    (hD : CData G ord C Ls wr 0 st) (hwr : 0 < wr) (hLs : 0 < Ls) :
    νS (m := m) (nv := nv) w p C Ls st {none} = 0 := by
  unfold νS
  rw [Measure.map_apply (measurable_outMap _ _ _) (measurableSet_singleton _)]
  refine le_antisymm ?_ zero_le
  calc coins (outMap w p (chProg C m nv (nDraw Ls)) st (decB C) ⁻¹' {none})
      ≤ coins (shift st.pos ⁻¹' {ω | allTestsR G ord wr Ls C.T ω = none}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rcases hR : allTestsR G ord wr Ls C.T (shift st.pos ω) with _ | ⟨s, n⟩
        · rfl
        · obtain ⟨Z, c, hr, -⟩ := outMap_some_of_reader (p := p) G ord hC hD hR
          rw [outMap_of_normal hr] at hω
          exact absurd hω (by simp)
    _ = coins {ω | allTestsR G ord wr Ls C.T ω = none} :=
        coins_shift st.pos (measurableSet_readerNone G ord hwr hLs C.T)
    _ = 0 := coins_none G ord hwr hLs C.T

/-- **The decoded output law is exactly `optLaw μ0`.** -/
lemma νS_eq {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {st : State}
    (hD : CData G ord C Ls wr 0 st) (hwr : 0 < wr) (hLs : 0 < Ls) :
    νS (m := m) (nv := nv) w p C Ls st = Section6Program.optLaw (μ0 (m := m) (nv := nv) w p C Ls st) := by
  have := νS_prob (w := w) (p := p) (m := m) (nv := nv) C Ls st
  refine Section6Program.option_measure_eq fun b => ?_
  rw [Section6Program.optLaw_some]
  unfold μ0
  rw [PMF.bind_apply, tsum_eq_single (some b)]
  · simp [Measure.toPMF_apply]
  · intro o ho
    cases o with
    | none =>
      simp only [Measure.toPMF_apply, νS_none (p := p) G ord hC hD hwr hLs, zero_mul]
    | some b' =>
      have : b' ≠ b := fun h => ho (by rw [h])
      simp [PMF.pure_apply, Ne.symm this]

lemma μ0_apply {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {st : State}
    (hD : CData G ord C Ls wr 0 st) (hwr : 0 < wr) (hLs : 0 < Ls) (b : ℕ) :
    μ0 (m := m) (nv := nv) w p C Ls st b =
      coins (outMap w p (chProg C m nv (nDraw Ls)) st (decB C) ⁻¹' {some b}) := by
  rw [← Section6Program.optLaw_some, ← νS_eq (p := p) G ord hC hD hwr hLs, νS,
    Measure.map_apply (measurable_outMap _ _ _) (measurableSet_singleton _)]

/-- **The machine's scale is bad with probability at most `∑ testBound`** (Inequality (4) for the
machine's own scale law, in the form `fullAlg_bad` takes). -/
theorem μ0_bad {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {st : State}
    (hD : CData G ord C Ls wr 0 st) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hMA : MAOrder G ord)
    (hlam : 0 < G.minCut) (hwr : 0 < wr) (hLs : 0 < Ls) (hT : 0 < C.T)
    (hwl : wr ≤ G.minCut) (hTl : 16 * G.minCut ≤ 2 ^ C.T * wr) :
    ExactMinCut.Probability.Ex (μ0 (m := m) (nv := nv) w p C Ls st) (fun b => if GoodScale G (UofM wr) b then 0 else 1) ≤
      ENNReal.ofReal (∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr Ls i) := by
  classical
  set R := allTestsR G ord wr Ls C.T
  set O := outMap w p (chProg C m nv (nDraw Ls)) st (decB C)
  set Sb : ℕ → Set (ℕ → Bool) := fun b =>
    if GoodScale G (UofM wr) b then ∅ else O ⁻¹' {some b} with hSb
  have hEx : ExactMinCut.Probability.Ex (μ0 (m := m) (nv := nv) w p C Ls st)
      (fun b => if GoodScale G (UofM wr) b then 0 else 1) = ∑' b, coins (Sb b) := by
    unfold ExactMinCut.Probability.Ex
    refine tsum_congr fun b => ?_
    rw [μ0_apply (p := p) G ord hC hD hwr hLs b]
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
  have hsub : (⋃ b, Sb b) ⊆ {ω | ∃ Z c, Run w p (chProg C m nv (nDraw Ls)) st ω Z c ∧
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
      obtain ⟨Z, c, hr, hU⟩ := outMap_some_of_reader (p := p) G ord hC hD hR
      rw [show O ω = some (decB C Z) from outMap_of_normal hr] at hb
      have hbZ : decB C Z = b := Option.some_injective _ hb
      obtain ⟨k, hk⟩ := exec_of_runS hr
      refine ⟨Z, c, ⟨k, hk⟩, ?_⟩
      rw [hU, hbZ]
      exact hg
  calc coins (⋃ b, Sb b)
      ≤ coins ({ω | ∃ Z c, Run w p (chProg C m nv (nDraw Ls)) st ω Z c ∧
          ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)} ∪
          shift st.pos ⁻¹' {ω | R ω = none}) := measure_mono hsub
    _ ≤ coins {ω | ∃ Z c, Run w p (chProg C m nv (nDraw Ls)) st ω Z c ∧
          ¬ (G.minCut < Z.rregs 24 ∧ Z.rregs 24 < 32 * G.minCut)} +
          coins (shift st.pos ⁻¹' {ω | R ω = none}) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr Ls i) + 0 := by
        gcongr
        · exact chain_law (p := p) G ord hC hD hinj hloop hsimple hMA hlam hwr hLs hT hwl hTl
        · rw [coins_shift st.pos
            (measurableSet_readerNone G ord hwr hLs C.T)]
          exact (coins_none G ord hwr hLs C.T).le
    _ = _ := add_zero _

end ScaleLaw

/-! ### Corollary 6.2 for `fullAlg` with the machine's scale law -/

section Cor

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)
variable {O : Type*} [Fintype O] {pair : O → Fin m} {c : O → ℝ}

/-- **Corollary 6.2 for the faithful Section 6 procedure, with the machine's own scale law.** The
scale error is the machine's: `δ₁ = ∑_{i ≤ T} testBound i` (`μ0_bad`). -/
theorem fullAlg_cor_6_2_machine {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls))
    {st : State} (hD : CData G ord C Ls wr 0 st) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card (Fin nv)) (hMA : MAOrder G ord)
    (hlam : 0 < G.minCut) (hwr : 0 < wr) (hLs : 0 < Ls) (hT : 0 < C.T)
    (hwl : wr ≤ G.minCut) (hTl : 16 * G.minCut ≤ 2 ^ C.T * wr)
    (L : ℕ) (hL : 32000 ≤ L) (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    (hcap : ∀ e, G.cap e = pcap pair c e) (T₀ : Finset O)
    {δ₂ : ℝ} (hδ2 : 0 < δ₂)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card (Fin nv) : ℝ) - 1) / δ₂) ≤ L)
    (hδ : ∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr Ls i + δ₂ ≤ 1 / 2000)
    (B₀ B₁ B₂ : Finset O)
    (hc₀ : ∑ a ∈ B₀, c a ≤ 49 / 100 * G.minCut) (hc₁ : ∑ a ∈ B₁, c a ≤ 37 / 50 * G.minCut)
    (hc₂ : ∑ a ∈ B₂, c a ≤ G.minCut) :
    let μ := (fullAlg G L hinj hloop hsimple hV (μ0 (m := m) (nv := nv) w p C Ls st) (UofM wr)
      (UofM_pos hwr) hc hsurj).toMeasure
    97 / 10000 ≤ μ.real {ω | (treeAlg G L T₀ ω ∩ B₀).card ≤ 0} ∧
      2521 / 10000 ≤ μ.real {ω | (treeAlg G L T₀ ω ∩ B₁).card ≤ 1} ∧
      326 / 1000 < μ.real {ω | (treeAlg G L T₀ ω ∩ B₂).card ≤ 2} := by
  intro μ
  have hδ1' : 0 ≤ ∑ i ∈ range (C.T + 1), testBound G ord G.minCut wr Ls i :=
    sum_nonneg fun i _ => testBound_nonneg G ord _ _ _ i
  have hbad := fullAlg_bad (hinj := hinj) (hloop := hloop) (hsimple := hsimple) (hV := hV)
    (μS := μ0 (m := m) (nv := nv) w p C Ls st) (hpos := UofM_pos hwr) (hc := hc) (hsurj := hsurj)
    hMA hlam hL hδ1' hδ2
    (μ0_bad (p := p) G ord hC hD hinj hloop hsimple hMA hlam hwr hLs hT hwl hTl) hLc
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
    (fun z hz0 hz1 => fullAlg_label hMA hlam hL hcap T₀ z hz0 hz1) B₀ B₁ B₂
    (outcome_measurable _) (outcome_measurable _) (outcome_measurable _)
    (hint B₀) (hint B₁) (hint B₂) hc₀ hc₁ hc₂

end Cor

/-! ### Composition: scale selection, then the forest stage -/

section Compose

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)
variable {O : Type} [Fintype O] {pair : O → Fin m} {c : O → ℝ}

/-- **Scale selection followed by the forest stage has exactly `fullAlg`'s tree law.** If, from
every state that `chProg` reaches normally, the tail's output law is the forest-stage tree law at the
decoded scale (`htail`; `Section6Program.sec6_law` is such a law at a fixed scale), then the whole
program returns each tree with exactly the probability of `fullAlg`'s returned tree, with the
machine's scale law `μ0`. -/
theorem scale_then_law {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls)) {st : State}
    (hD : CData G ord C Ls wr 0 st) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card (Fin nv)) (hwr : 0 < wr) (hLs : 0 < Ls)
    (L : ℕ) (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (T₀ : Finset O)
    (tail : Stmt) (f : State → Finset O)
    (htail : ∀ ω Z k, runS w p (chProg C m nv (nDraw Ls)) st ω = some (.normal, Z, k) →
      coins.map (outMap w p tail Z f) = Section6Program.optLaw
        ((lawAt G L (certPMF hinj hloop hsimple hV (UofM_pos hwr (decB C Z)))
          ((Fintype.card (Fin nv) - 1) * L)).bind (BaseFull.condTree G L hc hsurj T₀))) :
    coins.map (outMap w p (.seq (chProg C m nv (nDraw Ls)) tail) st f) =
      Section6Program.optLaw
        ((fullAlg G L hinj hloop hsimple hV (μ0 (m := m) (nv := nv) w p C Ls st) (UofM wr)
          (UofM_pos hwr) hc hsurj).map (treeAlg G L T₀)) := by
  have := Section6Program.coins_prob
  set κ : ℕ → PMF (Finset O) := fun b =>
    (lawAt G L (certPMF hinj hloop hsimple hV (UofM_pos hwr b))
      ((Fintype.card (Fin nv) - 1) * L)).bind (BaseFull.condTree G L hc hsurj T₀) with hκ
  have hseq := seq_law (w := w) (p := p) (chProg C m nv (nDraw Ls)) tail st f (decB C)
    (fun b => Section6Program.optLaw (κ b)) (fun ω Z k hr => htail ω Z k hr)
  have hfull : (fullAlg G L hinj hloop hsimple hV (μ0 (m := m) (nv := nv) w p C Ls st) (UofM wr)
      (UofM_pos hwr) hc hsurj).map (treeAlg G L T₀) = (μ0 (m := m) (nv := nv) w p C Ls st).bind κ := by
    rw [BaseFull.fullAlg_tree]
    unfold joint
    rw [PMF.bind_bind]
    congr 1
    funext b
    rw [PMF.bind_map]
    rfl
  rw [hfull]
  have : IsProbabilityMeasure
      (coins.map (outMap w p (.seq (chProg C m nv (nDraw Ls)) tail) st f)) :=
    inferInstance
  refine Section6Program.option_measure_eq fun T => ?_
  rw [hseq]
  have hνS : coins.map (outMap w p (chProg C m nv (nDraw Ls)) st (decB C)) =
      Section6Program.optLaw (μ0 (m := m) (nv := nv) w p C Ls st) :=
    νS_eq (p := p) G ord hC hD hwr hLs
  rw [hνS, Section6Program.bind_optLaw_some, Section6Program.optLaw_some]

end Compose

end

end ExactMinCut.Section06.Section6Full

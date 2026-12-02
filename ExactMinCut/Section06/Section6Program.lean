import Mathlib
import ExactMinCut.Section06.BaseFull
import ExactMinCut.Section10.DepthInterface

/-!
# Section 6 from a fixed scale: one program, one exact law

`sec6Prog` glues the verified §6.3 forest stage (`BaseProgram.baseProg`) with the completed-prefix
branch (`BaseFull.branchProg`: scan for `kStar`, then uniform index and proportional
representatives, or the stored tree). Between them a deterministic stage writes the stored tree
`T₀` into the output region (`copyStage`) and loads the branch registers (`setL`).

* `sec6_law`: **exact law of the returned tree** given the scale `U`:
  `coins (ProgOut … sec6Prog … T) = ((lawAt G K (certPMF …) t).bind (condTree … T₀)) T`, the law
  of `fullAlg`'s tree conditional on the scale (compare `BaseFull.fullAlg_tree`). No error term.
* Composition: `DepthRun.seq_law` (strong Markov on the shared stream). Its hypothesis is checked
  for *every* normal run of the forest stage (`base_run_facts`), using new frames:
  `rest_low` (conversion + union–find leave memory below `OUT` unchanged),
  `rabove_procProg` (the choices leave real memory below `CU` unchanged), `rest_noRStores`.
* Helpers: `condTree_congr` / `condTree_eq_condX` (`condTree` depends only on the tree and the
  first `K` forests), `option_measure_eq`, `optLaw`, `outMap_law_eq`, `bind_optLaw_some`,
  `setL_run`, `reach_runChoices`, `forestInv_runChoices`.

**Not glued here (inputs of `sec6_law`):** the MA-order stage (`lo` values and `CertIn` at scale
`U`), the scale selection (`ScaleChain.chProg`, whose output law is only bounded by `chain_law`,
not matched to a fixed scale distribution because Matula's value is not a fixed function), and the
stored tree `T₀` (e.g. `BoruvkaMSF.msfB`), whose flags are taken in memory at `Q`.
-/

namespace ExactMinCut.Section06.Section6Program

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability
  MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

section Pure

variable {V E O : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
  [Fintype O]
variable (G : Multigraph V E) (L : ℕ) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
  (hsurj : Function.Surjective pair)

lemma findGreatest_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] :
    ∀ n, (∀ j ≤ n, (P j ↔ Q j)) → Nat.findGreatest P n = Nat.findGreatest Q n
  | 0, _ => by simp
  | n + 1, h => by
    rw [Nat.findGreatest_succ, Nat.findGreatest_succ,
      findGreatest_congr n (fun j hj => h j (by omega))]
    by_cases hp : P (n + 1)
    · simp [hp, (h (n + 1) le_rfl).1 hp]
    · have hq : ¬ Q (n + 1) := fun hq => hp ((h (n + 1) le_rfl).2 hq)
      simp [hp, hq]

lemma deficit_congr {s s' : PState E} (ht : s.tree = s'.tree) (ha : ∀ j < L, s.acc j = s'.acc j)
    {i : ℕ} (hi : i ≤ L) : deficit G s i = deficit G s' i := by
  unfold deficit
  refine Finset.sum_congr rfl fun j hj => ?_
  have : j < L := by simp at hj; omega
  simp [cnt, ht, ha j this]

lemma kStar_congr {s s' : PState E} (ht : s.tree = s'.tree) (ha : ∀ j < L, s.acc j = s'.acc j) :
    kStar G L s = kStar G L s' := by
  unfold kStar
  exact findGreatest_congr L fun j hj => by rw [deficit_congr G L ht ha hj]

/-- `condTree` depends only on the tree and the first `L` forests. -/
lemma condTree_congr (T₀ : Finset O) {s s' : PState E} (ht : s.tree = s'.tree)
    (ha : ∀ j < L, s.acc j = s'.acc j) :
    BaseFull.condTree G L hc hsurj T₀ s = BaseFull.condTree G L hc hsurj T₀ s' := by
  have hk := kStar_congr G L ht ha
  unfold BaseFull.condTree
  rw [hk]
  split_ifs with h0
  · ext T
    simp only [PMF.bind_apply]
    refine tsum_congr fun j => ?_
    by_cases hj : j ∈ (idxLaw (kStar G L s')).support
    · have hjk := idxLaw_support h0 hj
      have hjL : j < L := lt_of_lt_of_le hjk (kStar_le G L s')
      rw [ha j hjL]
    · rw [(PMF.apply_eq_zero_iff _ _).2 hj, zero_mul, zero_mul]
  · rfl

/-- The finite part `(tree, first K forests)` read back as a state. -/
def sOf (K : ℕ) (x : Finset E × (Fin K → Finset E)) : PState E :=
  ⟨x.1, fun i => if h : i < K then x.2 ⟨i, h⟩ else ∅⟩

/-- The conditional tree law as a function of the decoded finite part. -/
def condX (K : ℕ) (T₀ : Finset O) (x : Finset E × (Fin K → Finset E)) : PMF (Finset O) :=
  BaseFull.condTree G K hc hsurj T₀ (sOf K x)

lemma condTree_eq_condX (K : ℕ) (T₀ : Finset O) (s : PState E) :
    BaseFull.condTree G K hc hsurj T₀ s =
      condX G hc hsurj K T₀ (s.tree, fun i : Fin K => s.acc i) :=
  condTree_congr G K hc hsurj T₀ rfl fun j hj => by simp [sOf, hj]

end Pure

/-! ### Measures on `Option` -/

section OptMeas

lemma option_measure_eq {α : Type} [Countable α] {μ ν : Measure (Option α)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ a, μ {some a} = ν {some a}) :
    μ = ν := by
  have hU : ∀ ρ : Measure (Option α), ρ ({none}ᶜ) = ∑' a, ρ {some a} := fun ρ => by
    have : ({none}ᶜ : Set (Option α)) = ⋃ a, {some a} := by
      ext o; cases o <;> simp
    rw [this, measure_iUnion (fun a b hab => by simpa using hab) (fun _ => measurableSet_singleton _)]
  rw [Measure.ext_iff_singleton]
  intro o
  cases o with
  | some a => exact h a
  | none =>
    rw [← compl_compl ({none} : Set (Option α)), prob_compl_eq_one_sub (measurableSet_singleton _).compl,
      prob_compl_eq_one_sub (measurableSet_singleton _).compl, hU μ, hU ν]
    simp_rw [h]

end OptMeas

/-! ### Machine: frames of the forest stage -/

section Machine

open ExactMinCut.Model ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section10.DepthRun

variable {w : ℕ} {p : Program}

/-- The real-memory stores of the forest-choice program all lead with register `34`. -/
lemma rabove_procProg : Model.Programs.MatulaStep.RAbove (fun r => r = 34) ForestProgram.procProg := by
  simp [Model.Programs.MatulaStep.RAbove, RunProgram.lead, ForestProgram.procProg,
    ForestProgram.certPre, ForestProgram.clipProg, ForestProgram.clipLoop,
    ForestProgram.clipBody, ForestProgram.mulProg, ForestProgram.mulLoop, ForestProgram.mulBody,
    ForestProgram.choiceLoop, ForestProgram.choiceBody, ForestProgram.selProg,
    ForestProgram.selLoop, ForestProgram.selBody, ForestProgram.loadW, ForestProgram.testSt,
    ForestProgram.coinBr, ForestProgram.recBr, ForestProgram.incJ, Section09.CountSamplerProgram.coinProg,
    Section04.ratioLoop, Section04.ratioBody]

lemma rest_noRStores (n m K P Z A T PT OUT Ev t : ℕ) :
    ¬ (BaseProgram.restProg n m K P Z A T PT OUT Ev t).RStores := by
  simp [Stmt.RStores, BaseProgram.restProg, BaseProgram.convProg, BaseProgram.convLoop,
    BaseProgram.convBody, BaseProgram.occBr, BaseProgram.regsL, Section09.ProcessProgram.setL,
    UnionFind.initProgUF, RunProgram.initProg, RunProgram.fill, UnionFind.runProgUF,
    UnionFind.runLoopUF, UnionFind.runBodyUF, UnionFind.treeProgUF, UnionFind.treeLoopUF,
    UnionFind.treeBodyUF, UnionFind.occProgUF, UnionFind.occLoopUF, UnionFind.occBodyUF,
    UnionFind.occFinal, UnionFind.prep, UnionFind.pbase, UnionFind.zbase, UnionFind.findP,
    UnionFind.unionP, UnionFind.attach, UnionFind.incr, StepProgram.loadU, StepProgram.loadV,
    StepProgram.accAddr]

open Section09.ProcessProgram (setL setRegs setL_triple) in
lemma setL_noFlip : ∀ l : List (ℕ × ℕ), Section06.ScaleChain.NoFlip (setL l)
  | [] => by simp [setL, Section06.ScaleChain.NoFlip]
  | x :: l => by simpa [setL, Section06.ScaleChain.NoFlip] using setL_noFlip l

open Section09.ProcessProgram (setL setRegs setL_triple) in
lemma setL_noRStores : ∀ l : List (ℕ × ℕ), ¬ (setL l).RStores
  | [] => by simp [setL, Stmt.RStores]
  | x :: l => by simpa [setL, Stmt.RStores] using setL_noRStores l

open Section09.ProcessProgram (setL setRegs setL_triple) in
/-- `setL` runs deterministically: memory, real memory and position unchanged. -/
lemma setL_run (l : List (ℕ × ℕ)) (st : State) (hl : ∀ x ∈ l, x.2 < 2 ^ w) :
    ∃ st' c, (∀ ω, runS w p (setL l) st ω = some (.normal, st', c)) ∧ st'.mem = st.mem ∧
      st'.regs = setRegs st.regs l ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos := by
  obtain ⟨n, o, st', c, he, ⟨ho, hm, hr⟩, -⟩ :=
    setL_triple (p := p) (ω := fun _ => false) l st hl st rfl
  subst ho
  exact ⟨st', c, Section10.DepthInterface.det_runS (setL_noFlip l) he, hm, hr,
    rmem_frame n _ st _ st' c he (setL_noRStores l),
    Section06.ScaleChain.pos_frame n _ st _ st' c he (setL_noFlip l)⟩

lemma run_of_runS {s : Stmt} {st st' : State} {ω : ℕ → Bool} {c : ℕ}
    (h : runS w p s st ω = some (.normal, st', c)) : Run w p s st ω st' c :=
  exec_of_runS h

lemma initMemUF_low {n m K P Z A T : ℕ} (M : ℕ → ℕ) (hLay : UnionFind.LayoutU w n m K P Z A T)
    {x : ℕ} (hx : x < T) : UnionFind.initMemUF M n m K P Z A T x = M x := by
  obtain ⟨-, hTA, hAP, hPZ, -, -⟩ := hLay
  simp only [UnionFind.initMemUF, RunProgram.initMem3, RunProgram.fillMem]
  split_ifs <;> first | rfl | omega

lemma above_runLoopUF : RunProgram.Above UnionFind.RsU UnionFind.runLoopUF := by
  simp [RunProgram.Above, UnionFind.runLoopUF, UnionFind.runBodyUF, UnionFind.above_treeProgUF,
    UnionFind.above_occProgUF, UnionFind.RsU]

/-- **Low-memory frame of the conversion + union–find stage.** -/
lemma rest_low {n m K P Z A T PT OUT Ev t : ℕ} (hw : 2 ≤ w)
    (hLay : UnionFind.LayoutU w n m K P Z A T) (hPO : PT + m ≤ OUT)
    (hOE : OUT + t ≤ Ev) (hET : Ev + 2 * t ≤ T) (hbE : Ev + 2 * t + 2 < 2 ^ w)
    {stm st1 : State} {ω : ℕ → Bool} {c : ℕ} (htab : BaseProgram.Tab PT m stm.mem)
    (hr : Run w p (BaseProgram.restProg n m K P Z A T PT OUT Ev t) stm ω st1 c) :
    ∀ x, x < OUT → st1.mem x = stm.mem x := by
  have hLay' := hLay
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLay'
  have hw1 : 1 < 2 ^ w := by omega
  obtain ⟨sa, c1, c2, h1, h2⟩ := BaseFull.run_seq_inv hr
  obtain ⟨sa', ca, hra, hI, -⟩ :=
    BaseProgram.conv_run (p := p) (ω := ω) hw hbE hOE (by omega) htab
  obtain ⟨rfl, -⟩ := Run.unique h1 hra
  obtain ⟨sb, c3, c4, h3, h4⟩ := BaseFull.run_seq_inv h2
  have hsmall : ∀ x ∈ BaseProgram.regsL n m K P Z A T Ev, x.2 < 2 ^ w := by
    intro x hx
    simp only [BaseProgram.regsL, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> nlinarith
  obtain ⟨sb', cb, hrb, hmb, hregb, -, -⟩ :=
    setL_run (p := p) (BaseProgram.regsL n m K P Z A T Ev) sa hsmall
  obtain ⟨rfl, -⟩ := Run.unique h3 (run_of_runS (hrb ω))
  obtain ⟨sc, c5, c6, h5, h6⟩ := BaseFull.run_seq_inv h4
  have hreg : sb.regs 0 = n ∧ sb.regs 1 = m ∧ sb.regs 9 = Z ∧ sb.regs 10 = P ∧
      sb.regs 11 = K ∧ sb.regs 12 = A ∧ sb.regs 13 = T := by
    rw [hregb]; simp [Section09.ProcessProgram.setRegs, BaseProgram.regsL]
  obtain ⟨N5, o5, sc', c5', he5, ⟨ho5, hreg5, hmem5⟩, -⟩ :=
    UnionFind.initProgUF_triple (p := p) (ω := ω) sb hw1 hLay hreg sb rfl
  subst ho5
  obtain ⟨rfl, -⟩ := Run.unique h5 ⟨N5, he5⟩
  obtain ⟨sd, c7, c8, h7, h8⟩ := BaseFull.run_seq_inv h6
  obtain ⟨rfl, -⟩ := Run.unique h7
    (Run.assign (w := w) (p := p) (r := 2) (e := .reg 13) (st := sc) (ω := ω) (v := sc.regs 13)
      (by simp [Expr.eval]))
  obtain ⟨se, c9, c10, h9, h10⟩ := BaseFull.run_seq_inv h8
  obtain ⟨rfl, -⟩ := Run.unique h9
    (Run.assign (w := w) (p := p) (r := 3) (e := .reg 13) (ω := ω) (v := sc.regs 13)
      (by simp [Expr.eval]))
  obtain ⟨sf, c11, c12, h11, h12⟩ := BaseFull.run_seq_inv h10
  obtain ⟨rfl, -⟩ := Run.unique h11
    (Run.assign (w := w) (p := p) (r := 19) (e := .const 0) (ω := ω) (v := 0)
      (by simp [Expr.eval]))
  obtain ⟨N12, he12⟩ := h12
  have h13 : sc.regs 13 = T := by rw [hreg5 13 (by omega) (by omega)]; exact hreg.2.2.2.2.2.2
  have hfr := (RunProgram.above_frame UnionFind.RsU T N12 _ _ _ _ _ he12 above_runLoopUF (by
    intro r hr
    simp only [UnionFind.RsU] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h13, hreg5 9 (by omega) (by omega),
        hreg5 10 (by omega) (by omega), hreg5 12 (by omega) (by omega), hreg] <;> omega)).2
  intro x hx
  rw [hfr x (by omega)]
  simp only
  rw [hmem5, initMemUF_low _ hLay (by omega), hmb, hI.low x (by omega)]

lemma coins_prob : IsProbabilityMeasure coins := by unfold coins; infer_instance

/-- The output event of a statement, as a preimage of its output map. -/
lemma outMap_preimage {β : Type} (s : Stmt) (st : State) (f : State → β) (a : β) :
    outMap w p s st f ⁻¹' {some a} = ProgOut w p s st f a := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, ProgOut, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_cases hn : ∃ st' c, runS w p s st ω = some (.normal, st', c)
    · obtain ⟨st', c, hr⟩ := hn
      rw [outMap_of_normal hr] at h
      exact ⟨st', c, run_of_runS hr, Option.some_injective _ h⟩
    · simp only [not_exists] at hn
      rw [outMap_of_not_normal hn] at h
      exact absurd h (by simp)
  · rintro ⟨st', c, ⟨n, hn⟩, rfl⟩
    exact outMap_of_normal (runS_of_exec hn)

/-- The law of `μ`, seen on `Option`. -/
def optLaw {α : Type} (μ : PMF α) : Measure (Option α) := (μ.map some).toMeasure

instance optLaw_prob {α : Type} (μ : PMF α) : IsProbabilityMeasure (optLaw μ) := by
  unfold optLaw; infer_instance

lemma optLaw_some {α : Type} (μ : PMF α) (a : α) : optLaw μ {some a} = μ a := by
  rw [optLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
  rw [tsum_eq_single a (fun b hb => by simp [Ne.symm hb])]
  simp

/-- A program output law determined by its output probabilities. -/
lemma outMap_law_eq {α : Type} [Countable α] (s : Stmt) (st : State) (f : State → α)
    (μ : PMF α) (h : ∀ a, coins (ProgOut w p s st f a) = μ a) :
    coins.map (outMap w p s st f) = optLaw μ := by
  have := coins_prob
  refine option_measure_eq fun a => ?_
  rw [Measure.map_apply (measurable_outMap s st f) (measurableSet_singleton _), outMap_preimage,
    h a, optLaw_some]

variable {n m : ℕ} [Nonempty (Fin n)] {G : Graph.Multigraph (Fin n) (Fin m)}

lemma reach_runChoices (K : ℕ) : ∀ (l : List (Option (Fin m))) (st : PState (Fin m)),
    Reach G st → Reach G (ForestProgram.runChoices G K st l)
  | [], st, h => h
  | o :: l, st, h => by
    have := reach_runChoices K l (choose G K st o) (reach_choose G K h o)
    simpa [ForestProgram.runChoices, List.foldl] using this

lemma forestInv_runChoices (K : ℕ) : ∀ (l : List (Option (Fin m))) (st : PState (Fin m)),
    Reach G st → ForestInv G st → ForestInv G (ForestProgram.runChoices G K st l)
  | [], st, _, h => h
  | o :: l, st, hR, hI => by
    have := forestInv_runChoices K l (choose G K st o) (reach_choose G K hR o)
      (forestInv_choose G K hR hI o)
    simpa [ForestProgram.runChoices, List.foldl] using this

lemma reach_empty (K : ℕ) : Reach G (PState.empty : PState (Fin m)) :=
  reach_lawAt G K (PMF.pure none) 0 _ (by simp [lawAt])

variable {ord : Fin n → ℕ}

/-- **What every halting run of the forest stage leaves behind.** -/
theorem base_run_facts (hw : 2 ≤ w) {LO CP CU OUT t K P Z A T PT Ev : ℕ} {U : ℝ} {st0 : State}
    (hin : ForestProgram.ProcIn G ord LO CP CU OUT t U st0)
    (hLay : UnionFind.LayoutU w n m K P Z A T) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + t ≤ Ev) (hET : Ev + 2 * t ≤ T) (hbE : Ev + 2 * t + 2 < 2 ^ w)
    (hE : Model.Programs.EdgesIn G st0.mem) (htab : BaseProgram.Tab PT m st0.mem)
    {st1 : State} {ω : ℕ → Bool} {c : ℕ}
    (hr : Run w p (BaseProgram.baseProg n m K P Z A T PT OUT Ev t) st0 ω st1 c) :
    ∃ s : PState (Fin m), Reach G s ∧ ForestInv G s ∧ UnionFind.EncU G K P Z A T s st1.mem ∧
      (∀ x, x < OUT → st1.mem x = st0.mem x) ∧ (∀ x, x < CU → st1.rmem x = st0.rmem x) := by
  obtain ⟨stm, c1, c2, h1, h2⟩ := BaseFull.run_seq_inv hr
  obtain ⟨N1, he1⟩ := h1
  have hfr1 := (RunProgram.above_frame (fun r => r = 41) OUT N1 _ st0 _ stm c1 he1
    BaseProgram.above_procProg (fun r hr => by subst hr; rw [hin.r41])).2
  have hrf1 := (Model.Programs.MatulaStep.rabove_frame (fun r => r = 34) CU N1 _ st0 _ stm c1 he1
    rabove_procProg (fun r hr => by subst hr; rw [hin.cert.clip.r34])).2
  have hE1 : Model.Programs.EdgesIn G stm.mem := fun j => by
    have hj := j.isLt
    rw [hfr1 _ (by omega), hfr1 _ (by omega)]
    exact hE j
  have htab1 : BaseProgram.Tab PT m stm.mem := fun j hj => by
    rw [hfr1 _ (by omega)]
    exact htab j hj
  have hlow := rest_low (p := p) hw hLay hPO hOE hET hbE htab1 h2
  obtain ⟨N2, he2⟩ := h2
  have hrm2 := rmem_frame N2 _ stm _ st1 c2 he2 (rest_noRStores n m K P Z A T PT OUT Ev t)
  obtain ⟨st2, c2', hr2, henc, -⟩ :=
    BaseProgram.rest_run (p := p) hw G hLay h2m hPO hOE hET hbE hE1 htab1 ω
  obtain ⟨rfl, -⟩ := Run.unique ⟨N2, he2⟩ hr2
  set l := (BaseProgram.rawWords OUT stm.mem t).map fun x => ForestProgram.toE (E := Fin m)
    (ForestProgram.dec x)
  have hs : runEvents G K PState.empty (BaseProgram.convEvs m (BaseProgram.rawWords OUT stm.mem t))
      = ForestProgram.runChoices G K PState.empty l :=
    (BaseProgram.runChoices_eq_runEvents G K _ PState.empty).symm
  refine ⟨_, ?_, ?_, henc, fun x hx => by rw [hlow x hx, hfr1 x hx],
    fun x hx => by rw [hrm2, hrf1 x hx]⟩
  · rw [hs]; exact reach_runChoices K l _ (reach_empty K)
  · rw [hs]; exact forestInv_runChoices K l _ (reach_empty K) (forestInv_empty G)

/-- Binding an `Option`-law with a kernel that propagates `none`. -/
lemma bind_optLaw_some {α β : Type} [Countable α] (ν : PMF α) (κ : α → PMF β) (b : β) :
    ((optLaw ν).bind (fun o => o.elim (Measure.dirac none) (fun x => optLaw (κ x)))) {some b} =
      (ν.bind κ) b := by
  rw [Measure.bind_apply (measurableSet_singleton _) Measurable.of_discrete.aemeasurable,
    lintegral_countable', PMF.bind_apply]
  rw [← (Option.some_injective α).tsum_eq]
  · refine tsum_congr fun x => ?_
    simp only [Option.elim_some, optLaw_some, mul_comm]
  · intro o ho
    cases o with
    | none => simp [Measure.dirac_apply'] at ho
    | some x => exact ⟨x, rfl⟩

open Section09.ProcessProgram (setL setRegs) in
/-- The branch registers, loaded after the forests. -/
def regsB (n m mo K B TR A RO WS PR CAP : ℕ) : List (ℕ × ℕ) :=
  [(111, K), (112, n - 1), (65, B), (82, TR), (86, A), (77, m), (76, RO), (21, mo), (22, WS),
    (73, PR), (75, CAP)]

open Section09.ProcessProgram (setL setRegs) in
/-- After the forests: write the stored tree, load the branch registers, run the branch. -/
def postProg (mo a0 Q TR : ℕ) (rb : List (ℕ × ℕ)) : Stmt :=
  .seq (Section10.DepthInterface.copyStage mo Q TR) (.seq (setL rb) (BaseFull.branchProg mo a0))

/-- **The program of Section 6 from a fixed scale**: the forests, then the returned tree. -/
def sec6Prog (n m K P Z A T PT OUT Ev t mo a0 Q TR B RO WS PR CAP : ℕ) : Stmt :=
  .seq (BaseProgram.baseProg n m K P Z A T PT OUT Ev t)
    (postProg mo a0 Q TR (regsB n m mo K B TR A RO WS PR CAP))

variable {mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

open Section09.ProcessProgram (setL setRegs) in
/-- **The tail stage's law** from any state the forest stage leaves. -/
theorem post_law (hw : 1 ≤ w) (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    {K A P Z T Q TR B RO WS PR CAP : ℕ} (a0 : Fin mo) (T₀ : Finset (Fin mo))
    {s : PState (Fin m)} (hR : Reach G s) (hI : ForestInv G s) {st1 : State}
    (henc : UnionFind.EncU G K P Z A T s st1.mem)
    (hprs : ∀ k (h : k < mo), st1.mem (PR + k) = (pair ⟨k, h⟩ : ℕ))
    (hcaps : ∀ k (h : k < mo), st1.rmem (CAP + k) = c ⟨k, h⟩)
    (hT0 : ∀ a : Fin mo, st1.mem (Q + a) = 1 ↔ a ∈ T₀)
    (hQT : Q + mo ≤ TR) (hnw : n < 2 ^ w)
    (hb : A + K * m + m + 1 < 2 ^ w) (hLw : K + 1 < 2 ^ w)
    (hLB : K ≤ 2 ^ B) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A + K * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w) :
    coins.map (outMap w p (postProg mo a0 Q TR (regsB n m mo K B TR A RO WS PR CAP)) st1
      (BaseTreeProgram.outTree mo TR)) = optLaw (BaseFull.condTree G K hc hsurj T₀ s) := by
  have hw1 : 1 < 2 ^ w := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hBlt : B < 2 ^ B := Nat.lt_two_pow_self
  obtain ⟨st2, c2, hrun2, hcp, hfr2, -, hrm2, -⟩ :=
    Section10.DepthInterface.copyStage_run (p := p) hw1 (Or.inl hQT) hTR (by omega) st1
  have hsmall : ∀ x ∈ regsB n m mo K B TR A RO WS PR CAP, x.2 < 2 ^ w := by
    intro x hx
    simp only [regsB, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;>
      omega
  obtain ⟨st3, c3, hrun3, hm3, hr3, hrm3, -⟩ := setL_run (p := p) _ st2 hsmall
  rw [postProg, outMap_seq_det hrun2, outMap_seq_det hrun3]
  refine outMap_law_eq _ _ _ _ fun Tt => ?_
  have hreg : ∀ r v, (r, v) ∈ regsB n m mo K B TR A RO WS PR CAP → st3.regs r = v := by
    intro r v hrv
    rw [hr3]
    simp only [regsB, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hrv
    rcases hrv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [setRegs, regsB]
  have hflags : ∀ j < K, ∀ g : Fin m, st3.mem (A + j * m + g) = 1 ↔ g ∈ s.acc j := by
    intro j hj g
    have hjm : j * m + g < K * m := by
      have h1 : (j + 1) * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
      have h2 : (g : ℕ) < m := g.isLt
      nlinarith
    rw [hm3, hfr2 _ (Or.inl (by omega))]
    exact BaseTreeProgram.flags_of_encU henc le_rfl j hj g
  have hrin : BaseTreeProgram.RIn m mo WS PR CAP RO pair c st3 :=
    ⟨hreg 77 m (by simp [regsB]), hreg 76 RO (by simp [regsB]), hreg 21 mo (by simp [regsB]),
      hreg 22 WS (by simp [regsB]), hreg 73 PR (by simp [regsB]), hreg 75 CAP (by simp [regsB]),
      fun k hk => by rw [hm3, hfr2 _ (Or.inl (by omega))]; exact hprs k hk,
      fun k hk => by rw [hrm3, hrm2]; exact hcaps k hk⟩
  have hT₀ : BaseTreeProgram.outTree mo TR st3 = T₀ := by
    ext a
    simp only [BaseTreeProgram.outTree, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hm3, hcp a a.isLt]
    exact hT0 a
  exact BaseFull.branchProg_law hw G K a0 hc hsurj hR hI T₀ hflags
    (hreg 111 K (by simp [regsB])) (hreg 112 (n - 1) (by simp [regsB])) hrin
    (hreg 65 B (by simp [regsB])) (hreg 82 TR (by simp [regsB])) (hreg 86 A (by simp [regsB]))
    hT₀ hb hLw hLB hB1 hBw hWS hPR hCAP hA hRO hTR Tt

/-- **Section 6 from a fixed scale, as one program, with an exact law.** From a state holding the
certificate inputs at scale `U`, the graph, the pair table, the original pairs and capacities, and
the stored tree `T₀`, the program `sec6Prog` (the §6.3 forests, then the completed-prefix branch)
returns the tree `T` with probability exactly
`((lawAt G K (certPMF …) t).bind (condTree … T₀)) T` — the law of `fullAlg`'s returned tree
conditional on the scale `U` (`BaseFull.fullAlg_tree`). There is no error term. -/
theorem sec6_law (hw : 2 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    (hV : 1 < Fintype.card (Fin n)) (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    {LO CP CU OUT t K P Z A T PT Ev Q TR B RO WS PR CAP : ℕ} {U : ℝ} (hU : 0 < U)
    (a0 : Fin mo) (T₀ : Finset (Fin mo)) {st0 : State}
    (hin : ForestProgram.ProcIn G ord LO CP CU OUT t U st0)
    (hb : CU + Fintype.card (Fin m) + 1 < 2 ^ w) (hLO : LO + Fintype.card (Fin m) ≤ CU)
    (hCP : CP + Fintype.card (Fin m) ≤ CU) (hVw : Fintype.card (Fin n) < 2 ^ w)
    (hO : OUT + t < 2 ^ w) (hLay : UnionFind.LayoutU w n m K P Z A T) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + t ≤ Ev) (hET : Ev + 2 * t ≤ T)
    (hbE : Ev + 2 * t + 2 < 2 ^ w) (hE : Model.Programs.EdgesIn G st0.mem)
    (htab : BaseProgram.Tab PT m st0.mem)
    (hprs : ∀ k (h : k < mo), st0.mem (PR + k) = (pair ⟨k, h⟩ : ℕ))
    (hcaps : ∀ k (h : k < mo), st0.rmem (CAP + k) = c ⟨k, h⟩)
    (hT0 : ∀ a : Fin mo, st0.mem (Q + a) = 1 ↔ a ∈ T₀)
    (hPRo : PR + mo ≤ OUT) (hQo : Q + mo ≤ OUT) (hCAPo : CAP + mo ≤ CU)
    (hQT : Q + mo ≤ TR) (hnw : n < 2 ^ w)
    (hbA : A + K * m + m + 1 < 2 ^ w) (hLw : K + 1 < 2 ^ w)
    (hLB : K ≤ 2 ^ B) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A + K * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w) (Tt : Finset (Fin mo)) :
    coins (ProgOut w p (sec6Prog n m K P Z A T PT OUT Ev t mo a0 Q TR B RO WS PR CAP) st0
        (BaseTreeProgram.outTree mo TR) Tt) =
      ((lawAt G K (certPMF hinj hloop hsimple hV hU) t).bind
        (BaseFull.condTree G K hc hsurj T₀)) Tt := by
  have hseq := seq_law (w := w) (p := p) (BaseProgram.baseProg n m K P Z A T PT OUT Ev t)
    (postProg mo a0 Q TR (regsB n m mo K B TR A RO WS PR CAP)) st0
    (BaseTreeProgram.outTree mo TR) (fun st => BaseProgram.decF m K A T st.mem)
    (fun x => optLaw (condX G hc hsurj K T₀ x)) (by
      intro ω st1 c' hr
      obtain ⟨s, hR, hI, henc, hlow, hrlow⟩ :=
        base_run_facts (p := p) hw hin hLay h2m hPO hOE hET hbE hE htab (run_of_runS hr)
      rw [post_law (p := p) (by omega) hc hsurj a0 T₀ hR hI henc
        (fun k hk => by rw [hlow _ (by omega)]; exact hprs k hk)
        (fun k hk => by rw [hrlow _ (by omega)]; exact hcaps k hk)
        (fun a => by rw [hlow _ (by have := a.isLt; omega)]; exact hT0 a)
        hQT hnw hbA hLw hLB hB1 hBw hWS hPR hCAP hA hRO hTR,
        condTree_eq_condX, BaseProgram.decF_of_encU henc]
      rfl)
  have hbase := outMap_law_eq (p := p) (BaseProgram.baseProg n m K P Z A T PT OUT Ev t) st0
    (fun st => BaseProgram.decF m K A T st.mem)
    ((lawAt G K (certPMF hinj hloop hsimple hV hU) t).map (BaseProgram.proj K))
    (fun x => BaseProgram.base_law (p := p) hw hinj hloop hsimple hV hU hin hb hLO hCP hVw hO
      hLay h2m hPO hOE hET hbE hE htab x)
  rw [← outMap_preimage, ← Measure.map_apply (measurable_outMap _ _ _) (measurableSet_singleton _)]
  unfold sec6Prog
  rw [hseq, hbase, bind_optLaw_some, PMF.bind_map]
  congr 2
  funext s
  rw [Function.comp_apply, condTree_eq_condX]
  rfl

end Machine

end

end ExactMinCut.Section06.Section6Program

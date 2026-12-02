import Mathlib
import ExactMinCut.Section10.RecursionProgram

/-!
# The depth recursion: closeness of one machine level, the copy step, and the depth program

Paper reference: §10 (the recursion over depths), §10.1 (one recursive step).

**(1) One machine level is close to the mathematical step** (`levelAll_close`). The level reader
`levelR` has exactly the law `levelLaw` (uniform index × slot law). The machine level
`LevelFull.levelAll` realises the reader's output on every bit stream on which the reader stops
within the word bound and the events fit below the record region (`levelAll_run`). We define the
*machine output map* `gOut` (the reader's output on that good event, `none` otherwise) and the
*ideal output map* `rOut` (the reader's output). Then
* `lintegral_rOut`: `coins.map rOut` has exactly the law `levelLaw` (every test integrates to
  `Ex levelLaw`);
* `close_gOut` / `levelAll_close`: `coins.map gOut` is `ε`-close (`RecursionProgram.Close`) to
  `coins.map rOut`, with `ε = P[Bad] + P_levelLaw[¬ Fits]`, where `P[Bad] ≤ E[bits]/(2^w − 2)`
  (`bad_le`) and `P[¬ Fits]` is bounded by Markov in `ProcessProgramUF.notFits_le`;
* `gOut_run`: whenever `gOut` returns `(i, hs)`, the machine level halts with the index `i`, flags
  equal to `selF G S hs M i` and the quotient by `selF` in memory (from `levelAll_run`).

**(2) The copy step** (`copyProg_triple`): copying a word array of length `N` from `Q` to `D`
(disjoint ranges), memory outside `[D, D + N)` unchanged, cost `≤ 22 N + 7`. Contraction keeps
edge identifiers, so the capacities (real memory, indexed by edge) need no copying; the selected
forest flags of the outer level survive because they lie outside `[D, D + N)`.

**(3) The depth program** (`depthProg`): built by structural recursion on the depth,
`depth 0 = base`, `depth (r+1) = level r; copy r; depth r; lift r`, with per-depth programs
(`level r`, `copy r`, `lift r` use per-depth address offsets so that inner levels do not overwrite
the outer level's flags).

**(4) Composition over depths** (`depth_close`): for families of laws indexed by instances (graphs),
if every machine level is `ε_lev r`-close to the mathematical step and the base is `ε₀`-close, the
depth-`s` output is `(ε₀ + Σ_{r<s} ε_lev r)`-close. `levelAll_close` supplies the per-level
hypothesis.

**Not done here (honest list).**
* The run theorem of the nested program `depthProg s` (memory plumbing at every depth: per-depth
  regions, frames for the inner calls, and the fact that the machine depth law has the `bind`
  form used in `depth_close`) is not proved.
* The mathematical step law here is the slot-model level law `levelLaw`; the bridge from it to the
  faithful step of `AlgStepFinal.lawAtFull` (the all-cells law at a fixed time) is not written.
* Per-level inputs are still memory inputs of `levelAll`: the schedule tables (computable by
  `ScheduleProgram` from grid inputs) and the initial trees (at the machine level another run of the
  depth-`r` program on the same graph).
* The base level is an interface hypothesis (`ε₀`-closeness), to be discharged by the Section 6
  machine programs.
-/

namespace ExactMinCut.Section10.DepthProgram

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.RunProgram ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.LevelContract
  ExactMinCut.Section10.LevelForest ExactMinCut.Section10.LevelFull
  ExactMinCut.Section10.RecursionProgram ExactMinCut.Section05
open scoped ENNReal

noncomputable section

/-! ### Output spaces: discrete -/

/-- The output space of a reader, with the discrete σ-algebra. -/
instance optMeasurableSpace {α : Type} : MeasurableSpace (Option α) := ⊤

instance optDiscrete {α : Type} : DiscreteMeasurableSpace (Option α) := ⟨fun _ => trivial⟩

/-! ### (1) Ideal and machine output maps of a reader -/

section Out

variable {α : Type} [Countable α]

/-- The ideal output: the reader's output (or `none` if it never stops). -/
def rOut (r : Reader α) (pos : ℕ) (ω : ℕ → Bool) : Option α := (r (shift pos ω)).map Prod.fst

open scoped Classical in
/-- The machine output: the reader's output on the good event (fewer than `N` bits and `P`). -/
def gOut (r : Reader α) (pos N : ℕ) (P : α → Prop) (ω : ℕ → Bool) : Option α :=
  match r (shift pos ω) with
  | some (a, n) => if n < N ∧ P a then some a else none
  | none => none

lemma rOut_preimage_some (r : Reader α) (pos : ℕ) (a : α) :
    rOut r pos ⁻¹' {some a} = shift pos ⁻¹' r.Out a := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, rOut, Out]
  rcases h : r (shift pos ω) with _ | ⟨b, n⟩ <;> simp [h]

lemma rOut_preimage_none (r : Reader α) (pos : ℕ) :
    rOut r pos ⁻¹' {none} = (⋃ a, shift pos ⁻¹' r.Out a)ᶜ := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, rOut,
    Out, Set.mem_ofPred_eq]
  rcases r (shift pos ω) with _ | ⟨b, n⟩ <;> simp

lemma measurableSet_stops {r : Reader α} (hr : r.Det) (pos : ℕ) :
    MeasurableSet (⋃ a, shift pos ⁻¹' r.Out a) :=
  MeasurableSet.iUnion fun a => measurable_shift pos (measurableSet_Out hr a)

lemma measurable_rOut {r : Reader α} (hr : r.Det) (pos : ℕ) : Measurable (rOut r pos) := by
  refine measurable_to_countable' fun x => ?_
  cases x with
  | none => rw [rOut_preimage_none]; exact (measurableSet_stops hr pos).compl
  | some a => rw [rOut_preimage_some]; exact measurable_shift pos (measurableSet_Out hr a)

open scoped Classical in
lemma gOut_preimage_some (r : Reader α) (pos N : ℕ) (P : α → Prop) (a : α) :
    gOut r pos N P ⁻¹' {some a} =
      if P a then ⋃ n ∈ Finset.range N, shift pos ⁻¹' r.OutN a n else ∅ := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, gOut]
  rcases h : r (shift pos ω) with _ | ⟨b, n⟩
  · split_ifs <;> simp [OutN, h]
  · simp only
    by_cases hP : P a
    · simp only [hP, ite_true, Set.mem_iUnion, Set.mem_preimage, OutN, Set.mem_ofPred_eq, h,
        Option.some.injEq, Prod.mk.injEq, Finset.mem_range, exists_prop]
      constructor
      · intro h1
        split_ifs at h1 with h2
        · cases h1; exact ⟨n, h2.1, rfl, rfl⟩
      · rintro ⟨n', hn', rfl, rfl⟩
        exact ite_eq_left_iff.2 fun hc => absurd ⟨hn', hP⟩ hc
    · simp only [hP, ite_false, Set.mem_empty_iff_false, iff_false]
      intro h1
      split_ifs at h1 with h2
      · cases h1; exact hP h2.2

lemma measurable_gOut {r : Reader α} (hr : r.Det) (pos N : ℕ) (P : α → Prop) :
    Measurable (gOut r pos N P) := by
  classical
  have hs : ∀ a, MeasurableSet (gOut r pos N P ⁻¹' {some a}) := fun a => by
    rw [gOut_preimage_some]
    split_ifs
    · exact MeasurableSet.biUnion (Set.to_countable _) fun n _ =>
        measurable_shift pos (measurableSet_OutN hr a n)
    · exact MeasurableSet.empty
  refine measurable_to_countable' fun x => ?_
  cases x with
  | some a => exact hs a
  | none =>
    have : gOut r pos N P ⁻¹' {none} = (⋃ a, gOut r pos N P ⁻¹' {some a})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      constructor
      · intro h a h'; rw [h] at h'; cases h'
      · intro h
        rcases hg : gOut r pos N P ω with _ | b
        · rfl
        · exact absurd hg (h b)
    rw [this]; exact (MeasurableSet.iUnion hs).compl

/-- The reader stops almost surely (its law is a probability distribution). -/
lemma coins_rOut_none {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ) (pos : ℕ) :
    coins (rOut r pos ⁻¹' {none}) = 0 := by
  rw [rOut_preimage_none, prob_compl_eq_zero_iff (measurableSet_stops hr.1 pos)]
  have h := coins_outSet hr pos (fun _ => True)
  have hset : {ω | ∃ a n, r (shift pos ω) = some (a, n) ∧ True} =
      ⋃ a, shift pos ⁻¹' r.Out a := by
    ext ω; simp [Out]
  rw [hset] at h
  rw [h]
  unfold Probability.Ex
  simp

/-- **The ideal output has exactly the reader's law.** -/
lemma lintegral_rOut {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ) (pos : ℕ)
    (f : Option α → ℝ≥0∞) :
    ∫⁻ ω, f (rOut r pos ω) ∂coins = Probability.Ex μ (fun a => f (some a)) := by
  have hpt : ∀ ω, f (rOut r pos ω) = outFun r pos (fun a => f (some a)) ω +
      (rOut r pos ⁻¹' {none}).indicator (fun _ => f none) ω := by
    intro ω
    rcases h : r (shift pos ω) with _ | ⟨a, n⟩
    · have h0 : outFun r pos (fun a => f (some a)) ω = 0 := by
        unfold outFun
        refine ENNReal.tsum_eq_zero.2 fun a => Set.indicator_of_notMem ?_ _
        simp [Out, h]
      have hr0 : rOut r pos ω = none := by simp [rOut, h]
      rw [h0, Set.indicator_of_mem (by simpa using hr0), hr0, zero_add]
    · have hr0 : rOut r pos ω = some a := by simp [rOut, h]
      rw [outFun_eq h, Set.indicator_of_notMem (by simp [hr0]), hr0, add_zero]
  simp_rw [hpt]
  rw [lintegral_add_right _ (measurable_const.indicator
      ((measurable_rOut hr.1 pos) (measurableSet_singleton _))),
    lintegral_outFun hr, lintegral_indicator_const
      ((measurable_rOut hr.1 pos) (measurableSet_singleton _)), coins_rOut_none hr, mul_zero,
    add_zero]

open scoped Classical in
/-- Outside `Bad ∪ {stops with ¬ P}`, the machine and ideal outputs agree. -/
lemma gOut_eq_rOut {r : Reader α} (pos N : ℕ) (P : α → Prop) {ω : ℕ → Bool}
    (hb : ω ∉ Bad r pos N) (hp : ω ∉ {ω | ∃ a n, r (shift pos ω) = some (a, n) ∧ ¬ P a}) :
    gOut r pos N P ω = rOut r pos ω := by
  unfold gOut rOut
  rcases h : r (shift pos ω) with _ | ⟨a, n⟩
  · rfl
  · simp only [Option.map_some]
    have hn : n < N := by
      by_contra hn
      apply hb
      show (N : ℝ≥0∞) ≤ r.bits (shift pos ω)
      rw [bits_of_some h]; exact_mod_cast not_lt.1 hn
    have hP : P a := by
      by_contra hP; exact hp ⟨a, n, h, hP⟩
    exact ite_eq_left_iff.2 fun hc => absurd ⟨hn, hP⟩ hc

/-- **The machine output is close to the ideal output.** -/
theorem close_gOut {r : Reader α} (hr : r.Det) (pos N : ℕ) (P : α → Prop) :
    Close (coins.map (gOut r pos N P)) (coins.map (rOut r pos))
      (coins (Bad r pos N) + coins {ω | ∃ a n, r (shift pos ω) = some (a, n) ∧ ¬ P a}) := by
  set D := Bad r pos N ∪ {ω | ∃ a n, r (shift pos ω) = some (a, n) ∧ ¬ P a} with hD
  have hNP : MeasurableSet {ω | ∃ a n, r (shift pos ω) = some (a, n) ∧ ¬ P a} := by
    have : {ω | ∃ a n, r (shift pos ω) = some (a, n) ∧ ¬ P a} =
        ⋃ a, ⋃ (_ : ¬ P a), shift pos ⁻¹' r.Out a := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Out, exists_prop]
      constructor
      · rintro ⟨a, n, h, hP⟩; exact ⟨a, hP, n, h⟩
      · rintro ⟨a, hP, n, h⟩; exact ⟨a, n, h, hP⟩
    rw [this]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
      measurable_shift pos (measurableSet_Out hr a)
  have hBad : MeasurableSet (Bad r pos N) :=
    ((measurable_bits hr).comp (measurable_shift pos)) measurableSet_Ici
  have hDm : MeasurableSet D := hBad.union hNP
  have hDle : coins D ≤ coins (Bad r pos N) +
      coins {ω | ∃ a n, r (shift pos ω) = some (a, n) ∧ ¬ P a} := measure_union_le _ _
  have hpt : ∀ (g g' : (ℕ → Bool) → Option α) (f : Option α → ℝ≥0∞), (∀ x, f x ≤ 1) →
      (∀ ω, ω ∉ D → g ω = g' ω) → ∀ ω, f (g ω) ≤ f (g' ω) + D.indicator 1 ω := by
    intro g g' f h1 hgg ω
    by_cases hω : ω ∈ D
    · rw [Set.indicator_of_mem hω]; exact (h1 _).trans (by simp)
    · rw [hgg ω hω]; exact le_self_add
  have hagree : ∀ ω, ω ∉ D → gOut r pos N P ω = rOut r pos ω := fun ω hω =>
    gOut_eq_rOut pos N P (fun h => hω (Or.inl h)) (fun h => hω (Or.inr h))
  intro f hf h1
  rw [lintegral_map hf (measurable_gOut hr pos N P), lintegral_map hf (measurable_rOut hr pos)]
  have hint : ∀ (g g' : (ℕ → Bool) → Option α), Measurable g' →
      (∀ ω, ω ∉ D → g ω = g' ω) →
      ∫⁻ ω, f (g ω) ∂coins ≤ ∫⁻ ω, f (g' ω) ∂coins + coins D := by
    intro g g' hg' hgg
    calc ∫⁻ ω, f (g ω) ∂coins ≤ ∫⁻ ω, (f (g' ω) + D.indicator 1 ω) ∂coins :=
          lintegral_mono (hpt g g' f h1 hgg)
      _ = ∫⁻ ω, f (g' ω) ∂coins + coins D := by
          rw [lintegral_add_right _ (measurable_one.indicator hDm),
            lintegral_indicator_one hDm]
  exact ⟨(hint _ _ (measurable_rOut hr pos) hagree).trans (by gcongr),
    (hint _ _ (measurable_gOut hr pos N P) fun ω hω => (hagree ω hω).symm).trans
      (by gcongr)⟩

end Out

/-! ### (1) One machine level -/

section Level

variable {w : ℕ} {p : Program} {n m : ℕ}

/-- **One machine level is close to the mathematical step.** The machine output map (the reader's
output on the event that it stops within `2^w − 2` bits and the events fit below `REC`) is
`ε`-close to the ideal output, whose law is exactly `levelLaw`; `ε = P[Bad] + P_levelLaw[¬Fits]`,
with `P[Bad] ≤ E[bits]/(2^w − 2)`. -/
theorem levelAll_close [Nonempty (Fin m)] (S : Schedule (Fin m)) {K B L Ev REC : ℕ}
    {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) (pos : ℕ) (hw2 : 2 < 2 ^ w) :
    let r := levelR K B y d L
    let P : ℕ × List ℕ → Prop := fun x => Fits S Ev REC x.2
    Close (coins.map (gOut r pos (2 ^ w - 2) P)) (coins.map (rOut r pos))
        (coins (Bad r pos (2 ^ w - 2)) +
          Probability.Ex (levelLaw S K hK0 L)
            (fun x => ({x | ¬ Fits S Ev REC x.2} : Set _).indicator 1 x)) ∧
      (∀ f : Option (ℕ × List ℕ) → ℝ≥0∞, ∫⁻ x, f x ∂(coins.map (rOut r pos)) =
        Probability.Ex (levelLaw S K hK0 L) (fun a => f (some a))) ∧
      coins (Bad r pos (2 ^ w - 2)) ≤ EBits r / (2 ^ w - 2 : ℕ) := by
  intro r P
  have hlaw := hasLaw_levelR (L := L) S hK0 hK hy hd hm
  refine ⟨?_, fun f => ?_, bad_le hlaw.1 pos (by omega)⟩
  · have h := close_gOut hlaw.1 pos (2 ^ w - 2) P
    rwa [coins_outSet hlaw pos (fun x => ¬ P x)] at h
  · rw [lintegral_map (measurable_of_countable f) (measurable_rOut hlaw.1 pos)]
    exact lintegral_rOut hlaw pos f

/-- **The machine level realises its output map.** Whenever the machine output map returns
`(i, hs)`, the program `levelAll` halts with the index `i < K` in register `60`, the record flags
equal to `selF G S hs M i`, and the quotient by `selF` (`LevelOut`). -/
theorem gOut_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B REC Lab M Mp Nl Q : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L ≤ (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (hRT : REC + m ≤ T) {ω : ℕ → Bool} {i : ℕ} {hs : List ℕ}
    (hg : gOut (levelR K B y d L) st0.pos (2 ^ w - 2) (fun x => Fits S Ev REC x.2) ω =
      some (i, hs)) :
    ∃ st' c, Run w p (levelAll n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q) st0 ω st' c ∧
      i < K ∧ st'.regs 60 = i ∧
      (∀ f : Fin m, st'.mem (REC + f) = 1 ↔ f ∈ selF G S hs M i) ∧
      LevelOut G (selF G S hs M i) Nl Q st' := by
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
    obtain ⟨st', c, hr, hiK, h60, hflag, hout, -⟩ := levelAll_run (p := p) (M := M) hw G S hy
      hd hin h15 hT hLay hsmall hHL hYL h64 h65 hBw hB1 hZL hLM hCL hRT hu hsl (by omega) hfit
    exact ⟨st', c, hr, hiK, h60, hflag, hout⟩

end Level

/-! ### (2) The copy step -/

section Copy

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- One word: `D[j] := Q[j]; j := j + 1`. Registers: `95 = j`, `96 = N`, `97 = Q`, `98 = D`. -/
def copyBody : Stmt :=
  .seq (.store (eR 98 95) (.load (eR 97 95)))
    (.assign 95 (.bin .add (.reg 95) (.const 1)))

/-- **The copy program.** -/
def copyProg : Stmt :=
  .seq (.assign 95 (.const 0)) (.loop (.bin .lt (.reg 95) (.reg 96)) copyBody)

/-- The loop invariant after `j` words. -/
def CJ (N Q D : ℕ) (M0 : ℕ → ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 95 = j ∧ st.regs 96 = N ∧ st.regs 97 = Q ∧ st.regs 98 = D ∧
    ∀ a, st.mem a = if D ≤ a ∧ a < D + j then M0 (Q + (a - D)) else M0 a

variable {N Q D : ℕ} {M0 : ℕ → ℕ}

theorem copyBody_T (hw1 : 1 < 2 ^ w) (hdisj : Q + N ≤ D ∨ D + N ≤ Q) (hD : D + N < 2 ^ w)
    (hQ : Q + N < 2 ^ w) (j : ℕ) (hj : j < N) :
    Triple w p ω (CJ N Q D M0 j) copyBody
      (fun o st => o = .normal ∧ CJ N Q D M0 (j + 1) st) 18 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h95, h96, h97, h98, hmem⟩ := hst
  have hQj : st.mem (Q + j) = M0 (Q + j) := by
    rw [hmem]; split_ifs with h
    · omega
    · rfl
  have hDw : D + j < 2 ^ w := by omega
  have hQw : Q + j < 2 ^ w := by omega
  have hj1 : j + 1 < 2 ^ w := by omega
  have ea : (eR 98 95).eval w st = some (D + j) := by
    simp [eR, Expr.eval, BinOp.eval, h98, h95, hDw]
  have ee : (Expr.load (eR 97 95)).eval w st = some (M0 (Q + j)) := by
    simp [eR, Expr.eval, BinOp.eval, h97, h95, hQw, hQj]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store ea ee)
    (CCLin.T_fin (CCLin.T_assign (r := 95) (v := j + 1) ?_) ?_)) ?_
  · simp [Expr.eval, BinOp.eval, h95, hw1, hj1]
  · refine ⟨rfl, ?_, ?_, ?_, ?_, fun a => ?_⟩
    · simp
    · simp [h96]
    · simp [h97]
    · simp [h98]
    · simp only
      by_cases ha : a = D + j
      · subst ha
        simp only [Function.update_self]
        split_ifs with h
        · congr 1; omega
        · omega
      · rw [Function.update_of_ne ha, hmem]
        split_ifs with h1 h2 h2
        · rfl
        · omega
        · omega
        · rfl
  · simp [eR, Expr.size]

/-- **Copying a word array.** From registers `96 = N`, `97 = Q`, `98 = D` and memory `M0`, the
program halts with `D + j` holding `M0 (Q + j)` for `j < N`, every other address unchanged, at cost
`≤ 22 N + 7`. -/
theorem copyProg_triple (hw1 : 1 < 2 ^ w) (hdisj : Q + N ≤ D ∨ D + N ≤ Q)
    (hD : D + N < 2 ^ w) (hQ : Q + N < 2 ^ w) :
    Triple w p ω (fun st => st.regs 96 = N ∧ st.regs 97 = Q ∧ st.regs 98 = D ∧ st.mem = M0)
      copyProg
      (fun o st => o = .normal ∧ (∀ j < N, st.mem (D + j) = M0 (Q + j)) ∧
        ∀ a, (a < D ∨ D + N ≤ a) → st.mem a = M0 a)
      (N * 22 + 7) := by
  refine Boruvka.lift fun st ⟨h96, h97, h98, hM⟩ => ?_
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := CJ N Q D M0) (r := 95) (rb := 96) (N := N) (b := 18) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => copyBody_T hw1 hdisj hD hQ j hj)
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (r := 95) (v := 0) (by
      simp [Expr.eval, h0])) (triple_conseq hloop (fun x hx => ?_) (fun o x hx => ?_) le_rfl))
    ?_
  · subst hx
    refine ⟨by simp, by simp [h96], by simp [h97], by simp [h98], fun a => ?_⟩
    simp [hM]
  · obtain ⟨ho, _, _, _, _, hmem⟩ := hx
    refine ⟨ho, fun j hj => ?_, fun a ha => ?_⟩
    · rw [hmem]; split_ifs with h
      · congr 1; omega
      · omega
    · rw [hmem]; split_ifs with h
      · omega
      · rfl
  · simp [Expr.size]; omega

end Copy

/-! ### (3) The depth program -/

/-- **The depth program**, by structural recursion on the depth: the base program at depth `0`;
at depth `r + 1`, the level `level r`, the copy of the quotient to the next level's input region
`copy r`, the depth-`r` program on the quotient, and the lifting `lift r`. The per-depth programs
carry per-depth address offsets. -/
def depthProg (base : Stmt) (level copy lift : ℕ → Stmt) : ℕ → Stmt
  | 0 => base
  | r + 1 => .seq (level r) (.seq (copy r) (.seq (depthProg base level copy lift r) (lift r)))

lemma depthProg_zero (base : Stmt) (level copy lift : ℕ → Stmt) :
    depthProg base level copy lift 0 = base := rfl

lemma depthProg_succ (base : Stmt) (level copy lift : ℕ → Stmt) (r : ℕ) :
    depthProg base level copy lift (r + 1) =
      .seq (level r) (.seq (copy r) (.seq (depthProg base level copy lift r) (lift r))) := rfl

/-! ### (4) Composition over depths, for families indexed by instances -/

section Depth

variable {ι γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]

/-- **Composition over depths.** `μ r g` (mathematical) and `ν r g` (machine) are the depth-`r`
output laws on the instance `g`. Depth `r + 1` on `g` is a level law (`lev`, resp. `lev'`) bound
with the lifted depth-`r` law on the quotient instance `q g x`. If every machine level is
`εl r`-close to the mathematical one and the bases are `ε₀`-close, then at depth `s` the laws are
`(ε₀ + Σ_{r<s} εl r)`-close, on every instance. -/
theorem depth_close (μ ν : ℕ → ι → Measure β) (lev lev' : ℕ → ι → Measure γ)
    (q : ι → γ → ι) (lift : ι → γ → β → β)
    (hlift : ∀ g x, Measurable (lift g x))
    (hκ : ∀ r g, Measurable fun x => (μ r (q g x)).map (lift g x))
    (hκ' : ∀ r g, Measurable fun x => (ν r (q g x)).map (lift g x))
    (hμ : ∀ r g, μ (r + 1) g = (lev r g).bind fun x => (μ r (q g x)).map (lift g x))
    (hν : ∀ r g, ν (r + 1) g = (lev' r g).bind fun x => (ν r (q g x)).map (lift g x))
    (hlp : ∀ r g, IsProbabilityMeasure (lev r g))
    (hlp' : ∀ r g, IsProbabilityMeasure (lev' r g))
    (hμ0 : ∀ g, IsProbabilityMeasure (μ 0 g)) (hν0 : ∀ g, IsProbabilityMeasure (ν 0 g))
    {ε₀ : ℝ≥0∞} {εl : ℕ → ℝ≥0∞} (h0 : ∀ g, Close (ν 0 g) (μ 0 g) ε₀)
    (hl : ∀ r g, Close (lev' r g) (lev r g) (εl r)) (s : ℕ) :
    ∀ g, IsProbabilityMeasure (μ s g) ∧ IsProbabilityMeasure (ν s g) ∧
      Close (ν s g) (μ s g) (ε₀ + ∑ r ∈ Finset.range s, εl r) := by
  induction s with
  | zero => intro g; exact ⟨hμ0 g, hν0 g, by simpa using h0 g⟩
  | succ s ih =>
    intro g
    have hpμ : ∀ x, IsProbabilityMeasure ((μ s (q g x)).map (lift g x)) := fun x => by
      have := (ih (q g x)).1
      infer_instance
    have hpν : ∀ x, IsProbabilityMeasure ((ν s (q g x)).map (lift g x)) := fun x => by
      have := (ih (q g x)).2.1
      infer_instance
    have hk : ∀ x, Close ((ν s (q g x)).map (lift g x)) ((μ s (q g x)).map (lift g x))
        (ε₀ + ∑ r ∈ Finset.range s, εl r) := fun x =>
      (ih (q g x)).2.2.map (hlift g x)
    have := hlp s g
    have := hlp' s g
    refine ⟨?_, ?_, ?_⟩
    · rw [hμ]; exact isProb_bind (hκ s g) hpμ
    · rw [hν]; exact isProb_bind (hκ' s g) hpν
    · rw [hμ, hν, Finset.sum_range_succ]
      have := Close.bind (hκ' s g) (hκ s g) hpν hpμ (hl s g) hk
      refine this.mono (le_of_eq ?_)
      ring

end Depth

end

end ExactMinCut.Section10.DepthProgram

import Mathlib
import ExactMinCut.Section10.DepthSpan

/-!
# Depth induction: normal outputs are spanning trees, and the failure probability adds up

Paper reference: §10 (the recursion over depths), Lemma 8.5 (validity of the lift).

For the nested program `DepthProgram.depthProg` (`level r; copy r; depth r; lift r`), under the
copy/lift part of the stage interface (`DepthRunHyp`: deterministic copy producing an input state
of the inner depth on the quotient instance, deterministic lift decoding to `liftF`):
* **`depth_span`**: if the base's normal outputs satisfy `Sp` (e.g. are spanning trees of the
  instance) and the lift maps `Sp` on the quotient instance to `Sp` on the instance (Lemma 8.5,
  `Graph.lift_isSpanningTree` when the level's forest is a forest), then every normal output of
  `depthProg s` satisfies `Sp`. With `DepthSpan.map_badSet_eq_none`, the mass `η` of
  `DepthStep.hstep_machine` is the failure probability;
* `outMap_some`, `outMap_none_iff`, **`seq_none_le`** (strong Markov, failure version):
  `P[s; t fails] ≤ P[s fails] + sup_{st₁ reached} P[t fails from st₁]`;
* **`depth_fail_le`**: `P[depthProg s fails] ≤ P_base + Σ_{r<s} P_level r` (uniform bounds on the
  base's and the levels' failure probabilities). The failure of the copies and lifts is `0`.
-/

namespace ExactMinCut.Section10.DepthNorm

open MeasureTheory ExactMinCut.Model ExactMinCut.Section10.DepthRun
  ExactMinCut.Section10.DepthProgram
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program}

private lemma coins_prob : IsProbabilityMeasure coins := by unfold coins; infer_instance

section Out

variable {β γ : Type}

lemma outMap_some {s : Stmt} {st : State} {f : State → β} {ω : ℕ → Bool} {x : β}
    (h : outMap w p s st f ω = some x) :
    ∃ st1 c, runS w p s st ω = some (.normal, st1, c) ∧ x = f st1 := by
  unfold outMap at h
  rcases hr : runS w p s st ω with _ | ⟨_ | v, st1, c⟩ <;> rw [hr] at h
  · cases h
  · exact ⟨st1, c, rfl, (Option.some.inj h).symm⟩
  · cases h

lemma outMap_none_iff {s : Stmt} {st : State} {f : State → β} {g : State → γ} {ω : ℕ → Bool} :
    outMap w p s st f ω = none ↔ outMap w p s st g ω = none := by
  unfold outMap
  rcases runS w p s st ω with _ | ⟨_ | v, st1, c⟩ <;> simp

lemma setOf_none_eq {s : Stmt} {st : State} (f : State → β) (g : State → γ) :
    {ω | outMap w p s st f ω = none} = {ω | outMap w p s st g ω = none} := by
  ext ω; exact outMap_none_iff

lemma none_null_of_det {s : Stmt} {st st' : State} {c : ℕ} (f : State → β)
    (h : ∀ ω, runS w p s st ω = some (.normal, st', c)) :
    coins {ω | outMap w p s st f ω = none} = 0 := by
  have : {ω | outMap w p s st f ω = none} = ∅ := by
    ext ω; simp [outMap_of_normal (h ω)]
  rw [this, measure_empty]

/-- **Failure of a sequence.** -/
theorem seq_none_le (s t : Stmt) (st : State) (f : State → β) {b : ℝ≥0∞}
    (hb : ∀ ω st1 c, runS w p s st ω = some (.normal, st1, c) →
      coins {ω' | outMap w p t st1 f ω' = none} ≤ b) :
    coins {ω | outMap w p (.seq s t) st f ω = none} ≤ coins {ω | outMap w p s st id ω = none} + b := by
  have := coins_prob
  have hX := seq_law (w := w) (p := p) s t st f id (fun st1 => coins.map (outMap w p t st1 f))
    (fun _ _ _ _ => rfl)
  have e1 : coins {ω | outMap w p (.seq s t) st f ω = none} =
      (coins.map (outMap w p (.seq s t) st f)) {none} := by
    rw [Measure.map_apply (measurable_outMap _ _ _) MeasurableSet.of_discrete]; rfl
  have hm : MeasurableSet {ω | outMap w p s st id ω = none} :=
    measurable_outMap (w := w) (p := p) s st id (MeasurableSet.of_discrete (s := {none}))
  rw [e1, hX, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    lintegral_map Measurable.of_discrete (measurable_outMap _ _ _)]
  calc ∫⁻ ω, ((outMap w p s st id ω).elim (Measure.dirac none)
          (fun st1 => coins.map (outMap w p t st1 f))) {none} ∂coins
      ≤ ∫⁻ ω, ({ω | outMap w p s st id ω = none}.indicator 1 ω + b) ∂coins := by
        refine lintegral_mono fun ω => ?_
        rcases ho : outMap w p s st id ω with _ | x
        · simp [Set.indicator, ho]
        · obtain ⟨st1, c, hr, hx⟩ := outMap_some ho
          rw [hx]
          simp only [Option.elim_some, id]
          rw [Measure.map_apply (measurable_outMap _ _ _) MeasurableSet.of_discrete]
          exact (hb ω st1 c hr).trans le_add_self
    _ = coins {ω | outMap w p s st id ω = none} + b := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hm, lintegral_const,
          measure_univ, mul_one]

end Out

/-! ### The depth induction -/

section Depth

variable {ι β γ : Type}

/-- The copy/lift part of the stage interface (`DepthRun.DepthHyp` without the laws). -/
structure DepthRunHyp (w : ℕ) (p : Program) (base : Stmt) (level copy lift : ℕ → Stmt)
    (In : ℕ → ι → State → Prop) (dec : ℕ → ι → State → β) (absL : ℕ → ι → State → γ)
    (q : ι → γ → ι) (liftF : ι → γ → β → β) : Prop where
  copy_run : ∀ r g st ω st1 c, In (r + 1) g st →
    runS w p (level r) st ω = some (.normal, st1, c) →
    ∃ st2 c2, In r (q g (absL r g st1)) st2 ∧
      ∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2)
  lift_run : ∀ r g st ω st1 c st2 c2, In (r + 1) g st →
    runS w p (level r) st ω = some (.normal, st1, c) →
    (∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2)) →
    ∀ ω' st3 c3, runS w p (DepthProgram.depthProg base level copy lift r) st2 ω' =
      some (.normal, st3, c3) →
      ∃ st4 c4, (∀ ω'', runS w p (lift r) st3 ω'' = some (.normal, st4, c4)) ∧
        dec (r + 1) g st4 = liftF g (absL r g st1) (dec r (q g (absL r g st1)) st3)

variable {base : Stmt} {level copy lift : ℕ → Stmt} {In : ℕ → ι → State → Prop}
  {dec : ℕ → ι → State → β} {absL : ℕ → ι → State → γ} {q : ι → γ → ι}
  {liftF : ι → γ → β → β}

/-- **Normal outputs of the depth program satisfy `Sp`.** -/
theorem depth_span (H : DepthRunHyp w p base level copy lift In dec absL q liftF)
    (Sp : ι → β → Prop)
    (hbase : ∀ g st, In 0 g st → ∀ ω T, outMap w p base st (dec 0 g) ω = some T → Sp g T)
    (hlift : ∀ r g st ω st1 c, In (r + 1) g st →
      runS w p (level r) st ω = some (.normal, st1, c) →
      ∀ T, Sp (q g (absL r g st1)) T → Sp g (liftF g (absL r g st1) T)) (s : ℕ) :
    ∀ g st, In s g st → ∀ ω T,
      outMap w p (DepthProgram.depthProg base level copy lift s) st (dec s g) ω = some T → Sp g T := by
  induction s with
  | zero => exact hbase
  | succ r ih =>
    intro g st hin ω T hT
    rw [DepthProgram.depthProg_succ] at hT
    rw [outMap_seq] at hT
    rcases h1 : runS w p (level r) st ω with _ | ⟨_ | v, st1, c⟩ <;> simp only [h1] at hT
    · cases hT
    · obtain ⟨st2, c2, hin2, hcopy⟩ := H.copy_run r g st ω st1 c hin h1
      rw [outMap_seq, hcopy ω] at hT
      simp only at hT
      rw [outMap_seq] at hT
      rcases h3 : runS w p (DepthProgram.depthProg base level copy lift r) st2 ω with
        _ | ⟨_ | v', st3, c3⟩ <;> simp only [h3] at hT
      · cases hT
      · obtain ⟨st4, c4, hl, hd⟩ := H.lift_run r g st ω st1 c st2 c2 hin h1 hcopy ω st3 c3 h3
        rw [outMap_of_normal (hl ω), Option.some.injEq] at hT
        rw [← hT, hd]
        exact hlift r g st ω st1 c hin h1 _ (ih _ st2 hin2 ω _ (outMap_of_normal h3))
      · cases hT
    · cases hT

/-- **The failure probability of the depth program adds up over the levels.** -/
theorem depth_fail_le (H : DepthRunHyp w p base level copy lift In dec absL q liftF)
    {fb : ℝ≥0∞} {fl : ℕ → ℝ≥0∞}
    (hb : ∀ g st, In 0 g st → coins {ω | outMap w p base st (dec 0 g) ω = none} ≤ fb)
    (hl : ∀ r g st, In (r + 1) g st →
      coins {ω | outMap w p (level r) st (absL r g) ω = none} ≤ fl r) (s : ℕ) :
    ∀ g st, In s g st →
      coins {ω | outMap w p (DepthProgram.depthProg base level copy lift s) st (dec s g) ω = none}
        ≤ fb + ∑ r ∈ Finset.range s, fl r := by
  induction s with
  | zero =>
    intro g st h
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    exact hb g st h
  | succ r ih =>
    intro g st hin
    rw [DepthProgram.depthProg_succ]
    refine (seq_none_le _ _ _ _ (b := fb + ∑ r' ∈ Finset.range r, fl r') ?_).trans ?_
    · intro ω st1 c hlev
      obtain ⟨st2, c2, hin2, hcopy⟩ := H.copy_run r g st ω st1 c hin hlev
      refine (seq_none_le _ _ _ _ (b := fb + ∑ r' ∈ Finset.range r, fl r') ?_).trans ?_
      · intro ω' st2' c' hc
        have e : st2' = st2 := by
          rw [hcopy ω'] at hc; cases hc; rfl
        subst e
        refine (seq_none_le _ _ _ _ (b := 0) ?_).trans ?_
        · intro ω'' st3 c3 h3
          obtain ⟨st4, c4, hl4, -⟩ := H.lift_run r g st ω st1 c st2' c2 hin hlev hcopy ω'' st3 c3 h3
          exact (none_null_of_det _ hl4).le
        · rw [add_zero, setOf_none_eq id (dec r (q g (absL r g st1)))]
          exact ih _ st2' hin2
      · rw [none_null_of_det id hcopy, zero_add]
    · rw [setOf_none_eq id (absL r g), Finset.sum_range_succ]
      calc coins {ω | outMap w p (level r) st (absL r g) ω = none} +
            (fb + ∑ r' ∈ Finset.range r, fl r')
          ≤ fl r + (fb + ∑ r' ∈ Finset.range r, fl r') := by gcongr; exact hl r g st hin
        _ = fb + (∑ r' ∈ Finset.range r, fl r' + fl r) := by ring

end Depth

end

end ExactMinCut.Section10.DepthNorm

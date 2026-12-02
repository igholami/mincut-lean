import Mathlib
import ExactMinCut.Section10.DepthStep

/-!
# Normal-halt outputs of a machine level are spanning trees

Paper reference: §8 (Lemma 8.5, validity: the selected forest together with a spanning tree of
the quotient is a spanning tree).

`DepthStep.hstep_machine` charges the mass `η r` of non-spanning machine outputs
(`DepthStep.badSet`, failure `none` included). This file shows that only failure counts, as soon as
every normal halt outputs a spanning tree, and that this property passes through one machine level
(`level; copy; inner; lift`) when the level's selected forest is loop-free with
`|F| + #components(F) = |V|` (a forest; e.g. `pass_loopless`, `forest_card_add_compCount` for
`forest G i l`).

* `NormSpan H g`: every `some` value of `g` is a spanning tree of `H`.
* **`map_badSet_eq_none`**: under `NormSpan`, the law's mass on `badSet H` is its mass on `none`.
* **`normSpan_level`**: `NormSpan` of the inner call on the quotient by the level's forest (on every
  state the copy reaches), plus the forest property of the level's output, gives `NormSpan` of the
  level step on `H` (`Graph.lift_isSpanningTree`).
* `bad_eq_none_of_run`: for `DepthStep.LevelInst`-style data, the depth-`(r+1)` machine law's
  `badSet` mass is its failure probability.
-/

namespace ExactMinCut.Section10.DepthSpan

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section10 ExactMinCut.Model ExactMinCut.Section10.DepthRun
  ExactMinCut.Section10.DepthStep
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program} {E : Type} [Fintype E] [DecidableEq E]
variable {W : Type} [Fintype W] [DecidableEq W]

/-- Every `some` value of `g` is a spanning tree of `H`. -/
def NormSpan (H : Multigraph W E) (g : (ℕ → Bool) → Option (Finset E)) : Prop :=
  ∀ ω T, g ω = some T → H.IsSpanningTree T

/-- **Only failure is bad.** Under `NormSpan`, the mass on non-spanning outputs is the mass on
`none`. -/
theorem map_badSet_eq_none (H : Multigraph W E) {g : (ℕ → Bool) → Option (Finset E)}
    (hg : Measurable g) (h : NormSpan H g) :
    (coins.map g) (badSet H) = (coins.map g) {none} := by
  rw [Measure.map_apply hg MeasurableSet.of_discrete, Measure.map_apply hg MeasurableSet.of_discrete]
  congr 1
  ext ω
  simp only [badSet, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_exists,
    not_and]
  constructor
  · intro hω
    rcases hgo : g ω with _ | T
    · rfl
    · exact absurd (h ω T hgo) (hω T hgo)
  · intro hω T hT
    rw [hω] at hT
    cases hT

/-- **One level keeps normal outputs spanning.** -/
theorem normSpan_level (H : Multigraph W E) {level copy inner lift : Stmt} {st : State}
    {dec : State → Finset E} {absL : State → ℕ × Finset E} {decI : ℕ × Finset E → State → Finset E}
    (hrun : ∀ ω st1 c, runS w p level st ω = some (.normal, st1, c) →
      ∃ st2 c2, (∀ ω', runS w p copy st1 ω' = some (.normal, st2, c2)) ∧
        NormSpan (H.quotient (Quotient.mk (jSetoid H (absL st1).2)))
          (outMap w p inner st2 (decI (absL st1))) ∧
        ∀ ω' st3 c3, runS w p inner st2 ω' = some (.normal, st3, c3) →
          ∃ st4 c4, (∀ ω'', runS w p lift st3 ω'' = some (.normal, st4, c4)) ∧
            dec st4 = (absL st1).2 ∪ decI (absL st1) st3)
    (hF : ∀ ω st1 c, runS w p level st ω = some (.normal, st1, c) →
      (∀ e ∈ (absL st1).2, (H.ends e).1 ≠ (H.ends e).2) ∧
        (absL st1).2.card + compCount H (absL st1).2 = Fintype.card W) :
    NormSpan H (outMap w p (.seq level (.seq copy (.seq inner lift))) st dec) := by
  intro ω T hT
  rw [outMap_seq] at hT
  rcases h1 : runS w p level st ω with _ | ⟨_ | v, st1, c⟩ <;> simp only [h1] at hT <;>
    try exact absurd hT (by simp)
  obtain ⟨st2, c2, hcopy, hspan, hlift⟩ := hrun ω st1 c h1
  obtain ⟨hloop, hforest⟩ := hF ω st1 c h1
  rw [outMap_seq, hcopy ω] at hT
  simp only at hT
  rw [outMap_seq] at hT
  rcases h3 : runS w p inner st2 ω with _ | ⟨_ | v', st3, c3⟩ <;> simp only [h3] at hT <;>
    try exact absurd hT (by simp)
  obtain ⟨st4, c4, hl, hd⟩ := hlift ω st3 c3 h3
  rw [outMap_of_normal (hl ω), Option.some.injEq] at hT
  rw [← hT, hd]
  exact lift_isSpanningTree (cq_surj H _) (cq_fib H _) hloop hforest
    (hspan ω _ (outMap_of_normal h3))

/-- **The bad mass of a machine level is its failure probability.** -/
theorem bad_eq_none_of_run (H : Multigraph W E) {level copy inner lift : Stmt} {st : State}
    {dec : State → Finset E} {absL : State → ℕ × Finset E} {decI : ℕ × Finset E → State → Finset E}
    (hrun : ∀ ω st1 c, runS w p level st ω = some (.normal, st1, c) →
      ∃ st2 c2, (∀ ω', runS w p copy st1 ω' = some (.normal, st2, c2)) ∧
        NormSpan (H.quotient (Quotient.mk (jSetoid H (absL st1).2)))
          (outMap w p inner st2 (decI (absL st1))) ∧
        ∀ ω' st3 c3, runS w p inner st2 ω' = some (.normal, st3, c3) →
          ∃ st4 c4, (∀ ω'', runS w p lift st3 ω'' = some (.normal, st4, c4)) ∧
            dec st4 = (absL st1).2 ∪ decI (absL st1) st3)
    (hF : ∀ ω st1 c, runS w p level st ω = some (.normal, st1, c) →
      (∀ e ∈ (absL st1).2, (H.ends e).1 ≠ (H.ends e).2) ∧
        (absL st1).2.card + compCount H (absL st1).2 = Fintype.card W) :
    (coins.map (outMap w p (.seq level (.seq copy (.seq inner lift))) st dec)) (badSet H) =
      (coins.map (outMap w p (.seq level (.seq copy (.seq inner lift))) st dec)) {none} :=
  map_badSet_eq_none H (measurable_outMap _ _ _) (normSpan_level H hrun hF)

end

end ExactMinCut.Section10.DepthSpan

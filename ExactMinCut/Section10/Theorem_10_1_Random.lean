import Mathlib
import ExactMinCut.Section10.Theorem_10_1_Final

/-!
# Theorem 10.1 with initial trees drawn from the predecessor law

Paper reference: §8.2 ("the initial trees are sampled from the predecessor distribution") and the
§9 introduction, display (12).

`Theorem_10_1_Final.lean` builds the recursive laws `lawAt tp` with a *deterministic* initial-tree
selector `tp` (one fixed edge set per graph) and proves the guarantee for every selector. Here the
initial-tree set at depth `r+1` on a graph `H` is instead **drawn from the depth-`r` law on `H`
itself**, as in the algorithm: the law at depth `r+1` is the mixture, over `T₀` distributed as the
depth-`r` law of `H`, of the recursive step run with initial-tree set `T₀`.

**Why no predecessor guarantee is needed for avoidance.** Display (12) bounds, over the priority
randomness of Lemma 7.3, the probability that a marked initial-tree representative appears by
`T_max`. That bound (`Section09.eq_12`, used by `stepData_of_jointLaw`) holds for *every* fixed
initial-tree set `T₀`: restricting to the pairs of the tree only shrinks the event. Hence the step's
guarantee holds conditionally on every `T₀` (`stepGuar` with the constant selector `T₀`), and a
mixture of laws that all satisfy a common guarantee satisfies it too (`mixLaw_guarantee`).

* `mixLaw`, `mixLaw_apply`, `mixLaw_guarantee`: mixtures of tree laws over a tree law.
* `stepFamR`, `lawAtR`: the recursion with random initial trees.
* `theorem_10_1_random`: the same guarantee `targetProb s` as `theorem_10_1_final`.
* `lawAtR_succ_of_pos`: at depth `r+1` with `λ > 0` the law is literally the mixture, over
  `T₀ ∼ lawAtR r H`, of the step's `outerLaw` with initial-tree set `T₀`.
-/

namespace ExactMinCut.Section10

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
open scoped ENNReal

noncomputable section

section Mix

variable {W E : Type*} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-- The mixture of the tree laws `L T₀` with `T₀` distributed as `P`. -/
def mixLaw {H : Multigraph W E} (P : TreeLaw H) (L : Finset E → TreeLaw H) : TreeLaw H where
  μ := Measure.sum (fun T₀ => P.μ {T₀} • (L T₀).μ)
  isProb := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul, tsum_fintype]
    have h1 : ∀ T₀, (L T₀).μ Set.univ = 1 := fun T₀ => by
      have := (L T₀).isProb; exact measure_univ
    simp only [h1, mul_one]
    have := P.isProb
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  spanning := by
    rw [ae_iff, Measure.sum_apply _ (MeasurableSpace.measurableSet_top)]
    simp only [Measure.smul_apply, smul_eq_mul]
    have h0 : ∀ T₀, (L T₀).μ {T | ¬H.IsSpanningTree T} = 0 := fun T₀ =>
      ae_iff.1 (L T₀).spanning
    simp [h0]

lemma mixLaw_apply {H : Multigraph W E} (P : TreeLaw H) (L : Finset E → TreeLaw H)
    (A : Set (Finset E)) :
    (mixLaw P L).μ A = ∑ T₀, P.μ {T₀} * (L T₀).μ A := by
  show Measure.sum (fun T₀ => P.μ {T₀} • (L T₀).μ) A = _
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top)]
  simp only [Measure.smul_apply, smul_eq_mul, tsum_fintype]

/-- A lower bound holding for every component law holds for the mixture. -/
lemma mixLaw_lower {H : Multigraph W E} (P : TreeLaw H) (L : Finset E → TreeLaw H)
    (A : Set (Finset E)) {c : ℝ} (h : ∀ T₀, c ≤ (L T₀).μ.real A) :
    c ≤ (mixLaw P L).μ.real A := by
  have hP := P.isProb
  have hle : ENNReal.ofReal c ≤ (mixLaw P L).μ A := by
    rw [mixLaw_apply]
    calc ENNReal.ofReal c = ∑ T₀, P.μ {T₀} * ENNReal.ofReal c := by
          rw [← Finset.sum_mul, sum_measure_singleton, Finset.coe_univ, measure_univ, one_mul]
      _ ≤ ∑ T₀, P.μ {T₀} * (L T₀).μ A := by
          refine Finset.sum_le_sum fun T₀ _ => ?_
          have hL := (L T₀).isProb
          gcongr
          exact ENNReal.ofReal_le_of_le_toReal (h T₀)
  have hM := (mixLaw P L).isProb
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hle

/-- **Mixtures preserve a common guarantee.** -/
theorem mixLaw_guarantee {H : Multigraph W E} (P : TreeLaw H) (L : Finset E → TreeLaw H) {p : ℝ}
    (h : ∀ T₀, HasCommonGuarantee H (L T₀) p) : HasCommonGuarantee H (mixLaw P L) p :=
  ⟨fun B hB => mixLaw_lower P L _ fun T₀ => (h T₀).1 B hB,
    fun B hB => mixLaw_lower P L _ fun T₀ => (h T₀).2.1 B hB,
    fun S hS => mixLaw_lower P L _ fun T₀ => (h T₀).2.2 S hS⟩

end Mix

section TowerR

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- The step's law with a fixed initial-tree set `T₀` (the constant selector). -/
def stepLawAt (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r))
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H)
    (hlam : 0 < H.minCut) : TreeLaw H :=
  outerLaw (K := Kof towerC s r v) (stepDataAt T₀ s r v hrs H hH.2.1 hlam).ν
    (fun ω => famKernel prev hH ((stepDataAt T₀ s r v hrs H hH.2.1 hlam).S ω))
    (stepDataAt T₀ s r v hrs H hH.2.1 hlam).M (Kof_pos s r v)

lemma stepLawAt_guarantee (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H (stepLawAt T₀ s r v hrs prev H hH hlam) (targetProb (r + 1)) :=
  stepGuar (fun _ => T₀) s r v hrs prev H hH hlam

/-- **One recursive step with random initial trees**: the initial-tree set is drawn from the
predecessor law `prev` on the same graph, then the step runs with it. -/
def stepFamR (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨mixLaw (prev W H hH).1 (fun T₀ => stepLawAt T₀ s r v hrs prev H hH hlam),
      mixLaw_guarantee _ _ fun T₀ => stepLawAt_guarantee T₀ s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam),
      diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

/-- **The laws by depth, with random initial trees.** -/
def lawAtR (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFam
  | r + 1, h => stepFamR s r v (by omega) (lawAtR s v r (by omega))

/-- **Theorem 10.1 with initial trees drawn from the predecessor law.** For every multigraph with
positive capacities and `λ > 0` and every depth `s`, `lawAtR s` has common guarantee
`targetProb s = (1/200)·1000^{−s}`. -/
theorem theorem_10_1_random (s : ℕ) (v : ℕ → ℕ) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hpos : ∀ e, 0 < H.cap e) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H
      (lawAtR s v s le_rfl W H
        ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
          Or.inr hlam⟩).1
      (targetProb s) :=
  (lawAtR s v s le_rfl W H _).2

/-- **The law at depth `r+1` is the mixture over the predecessor's trees**: for `λ > 0` it is
`mixLaw (lawAtR r H) (T₀ ↦ outerLaw of the step with initial-tree set T₀)`. -/
theorem lawAtR_succ_of_pos (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAtR s v (r + 1) h W H hH).1 =
      mixLaw (lawAtR s v r (by omega) W H hH).1
        (fun T₀ => stepLawAt T₀ s r v (by omega) (lawAtR s v r (by omega)) H hH hlam) := by
  show (stepFamR s r v _ (lawAtR s v r _) W H hH).1 = _
  unfold stepFamR
  simp only [hlam, ↓reduceDIte]

end TowerR

end

end ExactMinCut.Section10

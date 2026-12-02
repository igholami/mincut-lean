import Mathlib
import ExactMinCut.Model.Machine

/-!
# The fair-bit probability space

Paper reference: Section 4 ("Each independent fair bit costs one operation"); all probability
statements about algorithms are taken under `coins`, the law of an infinite sequence of independent
fair bits.

The basic facts are adapted from `WordRAM/Coins.lean` of
<https://github.com/mahdi-jfri/WordRam> (Apache 2.0, revision `dad802a`), restated for the PMF-based
definition of `coins` used here.

* `coins` is a probability measure.
* `coins_prefix_cylinder`: fixing `q` given bits (at positions `pos, …, pos + q - 1`) has
  probability `2⁻¹ ^ q`.
-/

namespace ExactMinCut.Probability

open MeasureTheory ExactMinCut.Model

/-- `coins` is a probability measure. -/
instance isProbabilityMeasure_coins : IsProbabilityMeasure coins := by
  unfold coins; infer_instance

/-- The one-bit law is uniform: each value has mass `1/2`. -/
lemma uniformBool_singleton (b : Bool) :
    (PMF.uniformOfFintype Bool).toMeasure {b} = (2⁻¹ : ENNReal) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.uniformOfFintype_apply]

/-- The cylinder fixing bits `pos, …, pos + q - 1` to `b 0, …, b (q-1)` has measure `2⁻¹ ^ q`. -/
theorem coins_prefix_cylinder (pos q : ℕ) (b : ℕ → Bool) :
    coins {ω | ∀ i < q, ω (pos + i) = b i} = (2⁻¹ : ENNReal) ^ q := by
  classical
  have hset : {ω : ℕ → Bool | ∀ i < q, ω (pos + i) = b i} =
      ((Finset.Ico pos (pos + q) : Finset ℕ) : Set ℕ).pi
        (fun j => if pos ≤ j ∧ j < pos + q then {b (j - pos)} else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_Ico, Set.mem_Ico]
    constructor
    · intro h j hj
      rw [ite_eq_left hj]
      have := h (j - pos) (by omega)
      rw [show pos + (j - pos) = j by omega] at this
      simpa using this
    · intro h i hi
      have := h (pos + i) ⟨by omega, by omega⟩
      rw [ite_eq_left ⟨by omega, by omega⟩] at this
      simpa using this
  rw [hset]
  unfold coins
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  calc ∏ j ∈ Finset.Ico pos (pos + q), (PMF.uniformOfFintype Bool).toMeasure
        (if pos ≤ j ∧ j < pos + q then {b (j - pos)} else Set.univ)
      = ∏ j ∈ Finset.Ico pos (pos + q), (2⁻¹ : ENNReal) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [ite_eq_left hj, uniformBool_singleton]
    _ = (2⁻¹ : ENNReal) ^ q := by simp

end ExactMinCut.Probability

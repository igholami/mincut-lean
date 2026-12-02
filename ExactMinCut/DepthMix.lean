import Mathlib
import ExactMinCut.PolylogWord

/-!
# Depth composition of the tower with initial trees, and the index-bit bound

Paper reference: §10 (Theorem 10.1 with random initial trees: at depth `r + 1` the initial trees
are drawn from the depth-`r` law on the same graph, then the step recurses at depth `r` on the
quotients), §9.2 (the uniform index of Lemma 9.x on `B` fair bits).

**The structure of the faithful law.** `OrderMain.lawAtOrd (r + 1)` on a graph `H` is
`mixLaw (lawAtOrd r H) (T₀ ↦ algStepSO T₀ (lawAtOrd r) H)` (`lawAtOrd_succ_of_pos`). The initial
trees `T₀` come from a *full depth-`r` run on `H` itself*, and the step then uses the depth-`r`
family on the quotients (through `kernelOf`). So the machine program realizing `mainLawOrd` makes
two depth-`r` calls per level. The existing `DepthProgram.depthProg`
(`level r; copy r; depth r; lift r`) makes one: it has no initial-tree stage. Its law
`DepthRun.depthLaw` is therefore not of the form of `lawAtOrd`, and `depth_machine_close` /
`depth_concrete_close` cannot be instantiated against `mainLawOrd` as they stand.

This file proves the measure-level composition for the faithful structure:

* `mixLaw_eq_bind`: `mixLaw P L` is `P.μ.bind (T₀ ↦ (L T₀).μ)`.
* `close_mixLaw`: mixtures are close if the mixing laws are `ε`-close and the components are
  pointwise `δ`-close: distance `ε + δ`.
* `towerErr`, **`tower_close`** (generic, any instance type `ι`): let the true laws satisfy
  `μ (r+1) g = (μ r g).bind (T₀ ↦ S r g T₀ (μ r))` and the machine laws
  `ν (r+1) g = (ν r g).bind (T₀ ↦ S' r g T₀ (ν r))`. Suppose the true step is `1`-Lipschitz in the
  inner family (`Close` with the same `ε` on all instances) and the machine step is `δ_r`-close to
  the true step on every family. Then depth `s` is within
  `towerErr ε₀ δ s = 2^s ε₀ + ∑_{l<s} 2^{s−1−l} δ_l` (`towerErr_eq`). The factor `2` per level
  comes from the two depth-`r` calls.
* `towerErr_mul_le`: `B · towerErr ≤ 2^s·B·(ε₀ + ∑_l δ_l)`. With `s = s(n) ≤ log* n + 1` the
  factor `2^s` is `2^{O(log* n)}`, absorbed by the logarithmic word size of `PolylogWord`, since
  each `δ_l` carries the factor `1/(2^w − 2)`.
* `index_bits_le` (the hypothesis `hI` of `PolylogWord.level_bits_poly`): with `2^B ≤ 2K`, the
  uniform index reads in expectation `B·(K·q₂(B))⁻¹ ≤ 2B` bits.

**Not done (honest list).**
* A machine program with two depth-`r` calls per level (initial-tree run on the same graph, then
  level, copy, depth-`r` on the quotient, lift), and its `DepthHyp`-style run/law theorems.
* The Lipschitz property of the faithful step `algStepSO T₀ · H` in its family argument. It is
  linear in the family through `kernelOf`/`kerL`, but this file does not prove it.
* The final-state facts (`PrepIn`, spanning-tree output) and the cost sum over the two-call
  recursion. With two calls per level, the work of one trial is `2^s` times the per-level work,
  not the paper's single recursive chain (30).
* Hence `machine_depth_two_thirds` is **not** stated: its hypotheses `hclose`/`hdec` cannot yet be
  derived from per-level hypotheses alone.
-/

namespace ExactMinCut.MachineMain.Depth

open MeasureTheory ExactMinCut.Section10 ExactMinCut.Section10.RecursionProgram
  ExactMinCut.Section10.DepthConcrete ExactMinCut.Graph ExactMinCut.Section08
open scoped ENNReal

noncomputable section

/-! ### The index-bit bound -/

open ExactMinCut.Section10.LevelProgram in
/-- **Index bits.** With `2^B ≤ 2K`, `B·(K·q₂(B))⁻¹ ≤ 2B`. -/
theorem index_bits_le {K B : ℕ} (hB : 2 ^ B ≤ 2 * K) :
    (B : ℝ≥0∞) * ((K : ℝ≥0∞) * q2 B)⁻¹ ≤ ENNReal.ofReal (2 * B) := by
  have hq : ((K : ℝ≥0∞) * q2 B)⁻¹ ≤ 2 := by
    rw [ENNReal.inv_le_iff_le_mul (fun h => absurd h ENNReal.ofNat_ne_top)
      (fun h => absurd h (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) (q2_ne_top B)))]
    have h1 := two_pow_mul_q2 B
    have h2 : ((2 ^ B : ℕ) : ℝ≥0∞) ≤ 2 * K := by exact_mod_cast hB
    calc (1 : ℝ≥0∞) = ((2 ^ B : ℕ) : ℝ≥0∞) * q2 B := h1.symm
      _ ≤ (2 * K) * q2 B := by gcongr
      _ = (K : ℝ≥0∞) * q2 B * 2 := by ring
  calc (B : ℝ≥0∞) * ((K : ℝ≥0∞) * q2 B)⁻¹ ≤ B * 2 := by gcongr
    _ = ENNReal.ofReal (2 * B) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_comm]

/-! ### Mixtures -/

section Mix

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
/-- A mixture is a bind. -/
lemma mixLaw_eq_bind {H : Multigraph V E} (P : TreeLaw H) (L : Finset E → TreeLaw H) :
    (mixLaw P L).μ = P.μ.bind fun T₀ => (L T₀).μ := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_from_top (f := fun T₀ => (L T₀).μ)).aemeasurable]
  show (Measure.sum fun T₀ => P.μ {T₀} • (L T₀).μ) s = _
  rw [Measure.sum_apply _ hs, lintegral_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun T₀ _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, mul_comm]

omit [DecidableEq V] [DecidableEq E] in
/-- **Closeness of mixtures.** -/
theorem close_mixLaw {H : Multigraph V E} {P P' : TreeLaw H} {L L' : Finset E → TreeLaw H}
    {ε δ : ℝ≥0∞} (hP : Close P.μ P'.μ ε) (hL : ∀ T₀, Close (L T₀).μ (L' T₀).μ δ) :
    Close (mixLaw P L).μ (mixLaw P' L').μ (ε + δ) := by
  have := P.isProb
  have := P'.isProb
  rw [mixLaw_eq_bind, mixLaw_eq_bind]
  exact Close.bind measurable_from_top measurable_from_top (fun T₀ => (L T₀).isProb)
    (fun T₀ => (L' T₀).isProb) hP hL

end Mix

/-! ### The tower with initial trees -/

/-- The error of the tower: `ε₀` at depth `0`, `2·err + δ_r` per level. -/
def towerErr (ε₀ : ℝ≥0∞) (δ : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => ε₀
  | r + 1 => towerErr ε₀ δ r + towerErr ε₀ δ r + δ r

/-- Closed form: `2^s ε₀ + ∑_{l<s} 2^{s−1−l} δ_l`. -/
theorem towerErr_eq (ε₀ : ℝ≥0∞) (δ : ℕ → ℝ≥0∞) (s : ℕ) :
    towerErr ε₀ δ s = 2 ^ s * ε₀ + ∑ l ∈ Finset.range s, 2 ^ (s - 1 - l) * δ l := by
  induction s with
  | zero => simp [towerErr]
  | succ s ih =>
    rw [towerErr, ih, Finset.sum_range_succ]
    have hsum : ∑ l ∈ Finset.range s, (2 : ℝ≥0∞) ^ (s + 1 - 1 - l) * δ l =
        2 * ∑ l ∈ Finset.range s, 2 ^ (s - 1 - l) * δ l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl := Finset.mem_range.1 hl
      rw [show s + 1 - 1 - l = (s - 1 - l) + 1 by omega, pow_succ]
      ring
    rw [hsum, show s + 1 - 1 - s = 0 by omega, pow_zero, one_mul, pow_succ]
    ring

/-- `towerErr ≤ 2^s (ε₀ + ∑_{l<s} δ_l)`. -/
theorem towerErr_le (ε₀ : ℝ≥0∞) (δ : ℕ → ℝ≥0∞) (s : ℕ) :
    towerErr ε₀ δ s ≤ 2 ^ s * (ε₀ + ∑ l ∈ Finset.range s, δ l) := by
  rw [towerErr_eq, mul_add, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun l hl => ?_)
  exact mul_le_mul_left (pow_le_pow_right₀ one_le_two (by omega)) _

/-- **The tower composition.** True laws `μ` and machine laws `ν` on instances `ι`, both of the
form "draw the initial trees from the depth-`r` law on the same instance, then a step that uses
the depth-`r` family". Suppose the true step is `1`-Lipschitz in the family and the machine step is
`δ_r`-close to the true step on every family. Then depth `s` is within `towerErr ε₀ δ s`. -/
theorem tower_close {ι : Type*} {X : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    (μ ν : ℕ → ι → Measure X) (S S' : ℕ → ι → X → (ι → Measure X) → Measure X)
    (hμ : ∀ r g, μ (r + 1) g = (μ r g).bind fun T₀ => S r g T₀ (μ r))
    (hν : ∀ r g, ν (r + 1) g = (ν r g).bind fun T₀ => S' r g T₀ (ν r))
    (hμp : ∀ r g, IsProbabilityMeasure (μ r g)) (hνp : ∀ r g, IsProbabilityMeasure (ν r g))
    (hSp : ∀ r g T₀ a, IsProbabilityMeasure (S r g T₀ a))
    (hS'p : ∀ r g T₀ a, IsProbabilityMeasure (S' r g T₀ a))
    (hLip : ∀ r g T₀ (a b : ι → Measure X) (ε : ℝ≥0∞), (∀ g', Close (a g') (b g') ε) →
      Close (S r g T₀ a) (S r g T₀ b) ε)
    {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (h0 : ∀ g, Close (ν 0 g) (μ 0 g) ε₀)
    (hstep : ∀ r g T₀ (a : ι → Measure X), Close (S' r g T₀ a) (S r g T₀ a) (δ r)) :
    ∀ s g, Close (ν s g) (μ s g) (towerErr ε₀ δ s) := by
  have hmeas : ∀ f : X → Measure X, Measurable f := fun f => Measurable.of_discrete
  intro s
  induction s with
  | zero => exact h0
  | succ r ih =>
    intro g
    rw [hμ, hν, towerErr]
    have := hμp r g
    have := hνp r g
    have hk : ∀ T₀, Close (S' r g T₀ (ν r)) (S r g T₀ (μ r)) (δ r + towerErr ε₀ δ r) := by
      intro T₀
      exact Close.trans (hstep r g T₀ (ν r)) (hLip r g T₀ (ν r) (μ r) _ ih)
    have hb := Close.bind (hmeas _) (hmeas _) (fun T₀ => hS'p r g T₀ (ν r))
      (fun T₀ => hSp r g T₀ (μ r)) (ih g) hk
    refine hb.mono (le_of_eq ?_)
    ring

/-- **Absorbing the tower factor.** `B · towerErr ≤ 2^s · B · (ε₀ + ∑_l δ_l)`. -/
theorem towerErr_mul_le (B : ℕ) (ε₀ : ℝ≥0∞) (δ : ℕ → ℝ≥0∞) (s : ℕ) :
    (B : ℝ≥0∞) * towerErr ε₀ δ s ≤ 2 ^ s * B * (ε₀ + ∑ l ∈ Finset.range s, δ l) := by
  calc (B : ℝ≥0∞) * towerErr ε₀ δ s ≤ B * (2 ^ s * (ε₀ + ∑ l ∈ Finset.range s, δ l)) := by
        gcongr; exact towerErr_le ε₀ δ s
    _ = 2 ^ s * B * (ε₀ + ∑ l ∈ Finset.range s, δ l) := by ring

end

end ExactMinCut.MachineMain.Depth

import Mathlib
import ExactMinCut.Section09.SlotDeviation

/-!
# Upper deviations after a restart inside a slot (Lemma 9.4 with restarts)

Paper reference: §9.3, Lemma 9.4: "Both start from zero, either at a fixed expanded time or at a
random expanded time whose occurrence can be recognized from the history already revealed …
The same argument, conditional on the revealed history, applies after a restart at such a random
time." Used in Lemma 9.6 with the restart at the `i`-th target occurrence, which may lie inside a
slot.

**Skip specification.** For each slot the history determines whether it is counted and, if so, how
many of its occurrences are skipped (`skip h = some r`): the count gains `(X − r)₊` and the
compensator gains the slot mean once `X ≥ r`. With `r = (i − Z)₊` for the target slots this counts
exactly the target occurrences after the `i`-th one, and credits the means of the slots from the
restart slot on.

* `slot_upper_skip`: if the credited compensator stays `≤ v`, then
  `P[∃ prefix, Zskip ≥ Mskip + u] ≤ e^{−u²/(4v)}` for `0 < u ≤ 2v`.
-/

namespace ExactMinCut.Section09

open Real ExactMinCut.Probability ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

/-- History-dependent slot means and skip counts. -/
structure SkipSpec where
  mean : List ℕ → ℝ≥0
  skip : List ℕ → Option ℕ

/-- The law of the next slot outcome. -/
def skipLaw (σ : SkipSpec) : List ℕ → PMF ℕ := fun h => poisPMF (σ.mean h)

/-- Counted occurrences after the skipped ones. -/
def Zskip (σ : SkipSpec) : List ℕ → ℝ :=
  Acc fun h x => match σ.skip h with
    | none => 0
    | some r => ((x - r : ℕ) : ℝ)

open Classical in
/-- Credited compensator. -/
def Mskip (σ : SkipSpec) : List ℕ → ℝ :=
  Acc fun h x => match σ.skip h with
    | none => 0
    | some r => if r ≤ x then (σ.mean h : ℝ) else 0

open Classical in
/-- **Uniform upper deviation with restarts.** -/
theorem slot_upper_skip (σ : SkipSpec) {u v : ℝ} (hu : 0 < u) (huv : u ≤ 2 * v)
    (hM : ∀ h, Mskip σ h ≤ v) (n : ℕ) :
    Ex (hist (skipLaw σ) n)
        (fun h => if ∃ j ≤ h.length, Mskip σ (h.take j) + u ≤ Zskip σ (h.take j) then 1 else 0) ≤
      ENNReal.ofReal (exp (-(u ^ 2 / (4 * v)))) := by
  have hv : 0 < v := by linarith
  set θ := u / (2 * v)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one (by positivity)]; exact huv
  set g : List ℕ → ℕ → ℝ := fun h x => match σ.skip h with
    | none => 0
    | some r => if r ≤ x then θ * ((x - r : ℕ) : ℝ) - (exp θ - 1) * (σ.mean h : ℝ) else 0
  have hgAcc : ∀ h, Acc g h = θ * Zskip σ h - (exp θ - 1) * Mskip σ h := by
    intro h
    induction h using List.reverseRecOn with
    | nil => simp [Acc_nil, Zskip, Mskip]
    | append_singleton h x ih =>
      simp only [Zskip, Mskip] at ih ⊢
      rw [Acc_snoc, Acc_snoc, Acc_snoc, ih]
      simp only [g]
      cases σ.skip h with
      | none => simp
      | some r =>
        simp only
        split_ifs with hr
        · ring
        · have : x - r = 0 := by omega
          rw [this]; simp
  set F : List ℕ → ℕ → ℝ≥0∞ := fun h x => ENNReal.ofReal (exp (g h x))
  have hF : ∀ h, Ex (skipLaw σ h) (F h) ≤ 1 := by
    intro h
    simp only [F, skipLaw, g]
    cases hs : σ.skip h with
    | none => simp only [exp_zero, ENNReal.ofReal_one, Ex_const, le_refl]
    | some r =>
      simp only
      have hk := skip_factor hθ0 (σ.mean h).coe_nonneg r
      have heq : ∀ x, exp (if r ≤ x then θ * ((x - r : ℕ) : ℝ) - (exp θ - 1) * (σ.mean h : ℝ)
          else 0) = skipFac θ (σ.mean h) r x := by
        intro x; unfold skipFac; split_ifs <;> simp
      simp_rw [heq]
      rw [Ex_poisson_ofReal (fun x => by unfold skipFac; split_ifs <;> positivity) hk.1]
      exact ENNReal.ofReal_le_one.2 hk.2
  set c := ENNReal.ofReal (exp (u ^ 2 / (4 * v)))
  have hville := ville F hF c n
  have hsub : ∀ h : List ℕ, (if ∃ j ≤ h.length, Mskip σ (h.take j) + u ≤ Zskip σ (h.take j)
      then (1 : ℝ≥0∞) else 0) ≤ if Reached F c h then 1 else 0 := by
    intro h
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      obtain ⟨j, hj, hZ⟩ := h1
      refine ⟨j, hj, ?_⟩
      simp only [F]
      rw [Mof_exp, hgAcc]
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.2
      have hM0 : 0 ≤ Mskip σ (h.take j) := Acc_nonneg (fun h x => by
        cases σ.skip h with
        | none => exact le_rfl
        | some r => simp only; split_ifs <;> simp) _
      have hMv := hM (h.take j)
      have hq1 := exp_sub_one_sub_le_sq hθ0 hθ1
      have hkey := lemma_9_4_exponent (u := u) hv
      have h2 : (exp θ - 1 - θ) * Mskip σ (h.take j) ≤ θ ^ 2 * v := by
        calc (exp θ - 1 - θ) * Mskip σ (h.take j) ≤ θ ^ 2 * Mskip σ (h.take j) :=
              mul_le_mul_of_nonneg_right hq1 hM0
          _ ≤ θ ^ 2 * v := mul_le_mul_of_nonneg_left hMv (by positivity)
      have : θ * u - θ ^ 2 * v = u ^ 2 / (4 * v) := hkey
      nlinarith
    · exact zero_le
    · exact le_rfl
  have hle := Ex_mono (hist (skipLaw σ) n) hsub
  exact le_trans hle (le_exp_neg_of_mul_le hville)

end

end ExactMinCut.Section09

import Mathlib
import ExactMinCut.Section06.LabelBound
import ExactMinCut.Section06.PrefixBound
import ExactMinCut.Section06.Representatives
import ExactMinCut.Section06.Corollary_6_2
import ExactMinCut.Section06.ScaleSelection

/-!
# Lemma 6.1 (base tree distribution): assembly

Paper reference: §6, Lemma 6.1: "For every fixed positive error allowance `δ`, there is a randomized
algorithm returning a valid original-edge spanning tree `T` and an event `E` for the analysis, with
`P[Eᶜ] ≤ δ` … For every fixed assignment of labels `z_e` in the unit interval to the original edges,
`E[1_E ∑_{e∈T} z_e] ≤ (101/(50λ)) ∑_e c_e z_e`."

**What is assembled here.**

* `scale_window`: a good scale `λ < U < 32λ` (inequality (4)) with `L ≥ 32000` gives
  `A = Lλ/U ≥ 1000` and `k = ⌊199A/400⌋ ≤ L` — the hypotheses of the fixed-scale bounds.
* `lemma_6_1_fixed_scale`: at a fixed scale `U ≥ λ` with `A ≥ 1000`, for original edges grouped into
  aggregate pairs (`G.cap = pcap pair c`) and labels `z ∈ [0,1]` on original edges:
  - the expected label of a uniform member of the first `k` forests, with proportional original
    representatives (`repProb`), is at most `(101/(50λ)) ∑_a c_a z_a`;
  - the incomplete-prefix probability is at most `(n−1) k e^{−A/160000}` (§6.3).
* `lemma_6_1_error`: the error allowance — on any probability space, if scale selection fails with
  probability `≤ δ₁` and the prefix is incomplete with probability `≤ δ₂`, then `E` (both succeed)
  has `P[Eᶜ] ≤ δ₁ + δ₂`.
* `cor_6_2_of_lemma_6_1`: Corollary 6.2 from the label form of Lemma 6.1, by taking `z = 1_B`.

**Bridges taken as hypotheses (not modelled).** The joint probability space of the whole procedure
(scale tests, then `(n−1)L` certificate choices at the selected scale, then a uniform index and the
representatives) is not constructed: the fixed-scale bounds are stated for the PMF `lawAt` of the
forest process at a fixed `U`, and `lemma_6_1_error` / `cor_6_2_of_lemma_6_1` take the composed
probability space, the event `E` and the label bound on it as inputs. The work cap and the running
time are not addressed.
-/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 MeasureTheory
open scoped ENNReal

noncomputable section

/-- **The scale window.** -/
theorem scale_window {lam U : ℝ} {L : ℕ} (hlam : 0 < lam) (hU1 : lam < U) (hU2 : U < 32 * lam)
    (hL : 32000 ≤ L) :
    1000 ≤ L * lam / U ∧ ⌊199 * (L * lam / U) / 400⌋₊ ≤ L := by
  have hU0 : 0 < U := lt_trans hlam hU1
  have hLr : (32000 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hU0]; nlinarith
  · apply Nat.floor_le_of_le
    have hA : L * lam / U ≤ L := by
      rw [div_le_iff₀ hU0]; nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have hA0 : 0 ≤ L * lam / U := by positivity
    linarith

variable {V E O : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
  [Fintype O] [DecidableEq O]

/-- Representatives realize the averaged labels inside the forest average. -/
lemma avgLabel_reps (pair : O → E) (c z : O → ℝ) (k : ℕ) (st : PState E) :
    (∑ j ∈ range k, ∑ e ∈ st.acc j, ENNReal.ofReal (∑ a, repProb pair c e a * z a)) / k =
      avgLabel (avgLabel' pair c z) k st := by
  unfold avgLabel
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
  rw [expected_rep_one]

/-- **Lemma 6.1 at a fixed scale.** -/
theorem lemma_6_1_fixed_scale (G : Multigraph V E) (L : ℕ) (pair : O → E) (c z : O → ℝ)
    (hc : ∀ a, 0 < c a) (hz0 : ∀ a, 0 ≤ z a) (hz1 : ∀ a, z a ≤ 1)
    (hcap : ∀ e, G.cap e = pcap pair c e)
    {ord : V → ℕ} (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Simple G) (hMA : MAOrder G ord) (hV : 1 < Fintype.card V) {U : ℝ} (hU : 0 < U)
    (hUl : G.minCut ≤ U) (hlam : 0 < G.minCut) (hA : 1000 ≤ L * G.minCut / U)
    (hkL : ⌊199 * (L * G.minCut / U) / 400⌋₊ ≤ L) :
    expectE (lawAt G L (certPMF hinj hloop hsimple hV hU) ((Fintype.card V - 1) * L))
        (fun st => (∑ j ∈ range ⌊199 * (L * G.minCut / U) / 400⌋₊, ∑ e ∈ st.acc j,
          ENNReal.ofReal (∑ a, repProb pair c e a * z a)) / ⌊199 * (L * G.minCut / U) / 400⌋₊) ≤
      ENNReal.ofReal (101 / (50 * G.minCut) * ∑ a, c a * z a) ∧
    (lawAt G L (certPMF hinj hloop hsimple hV hU) ((Fintype.card V - 1) * L)).toOuterMeasure
        {st | 0 < deficit G st ⌊199 * (L * G.minCut / U) / 400⌋₊} ≤
      ENNReal.ofReal (((Fintype.card V : ℝ) - 1) * ⌊199 * (L * G.minCut / U) / 400⌋₊ *
        Real.exp (-((L * G.minCut / U) / 160000))) := by
  refine ⟨?_, prefix_bound_6_3 hinj hloop hsimple hMA hV hU hUl L hkL⟩
  simp_rw [avgLabel_reps]
  have hzbar : ∀ e, 0 ≤ avgLabel' pair c z e := fun e => (avg_mem_unit hc hz0 hz1 e).1
  have h := label_bound_6_4' (G := G) L (avgLabel' pair c z) hinj hloop hsimple hV hU hlam hzbar hA hkL
  have hsum : ∑ e, G.cap e * avgLabel' pair c z e = ∑ a, c a * z a := by
    simp_rw [hcap]; exact sum_cap_avg hc
  rwa [hsum] at h

/-- **The error allowance of Lemma 6.1.** -/
theorem lemma_6_1_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Sbad Pbad : Set Ω} {δ₁ δ₂ : ℝ} (h₁ : μ.real Sbad ≤ δ₁) (h₂ : μ.real Pbad ≤ δ₂) :
    μ.real ((Sbad ∪ Pbad)ᶜ)ᶜ ≤ δ₁ + δ₂ := by
  rw [compl_compl]
  exact (measureReal_union_le Sbad Pbad).trans (add_le_add h₁ h₂)

/-- Indicator labels. -/
lemma sum_indicator_labels {α : Type*} (s : Finset α) (B : Finset α) (c : α → ℝ) :
    ∑ a ∈ s, c a * (if a ∈ B then 1 else 0) = ∑ a ∈ s ∩ B, c a := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter]

/-- **Corollary 6.2 from Lemma 6.1.** If the label bound of Lemma 6.1 holds for the indicator
labels of three edge sets, the three base probabilities follow. -/
theorem cor_6_2_of_lemma_6_1 {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype α] {Ev : Set Ω} (hE : MeasurableSet Ev) {T : Ω → Finset α}
    (c : α → ℝ) {lam : ℝ} (hlam : 0 < lam) (hδ : μ.real Evᶜ ≤ 1 / 2000)
    (h61 : ∀ z : α → ℝ, (∀ a, 0 ≤ z a) → (∀ a, z a ≤ 1) →
      ∫ ω, Ev.indicator (fun ω => ∑ a ∈ T ω, z a) ω ∂μ ≤ 101 / (50 * lam) * ∑ a, c a * z a)
    (B₀ B₁ B₂ : Finset α)
    (hT₀ : Measurable fun ω => (T ω ∩ B₀).card) (hT₁ : Measurable fun ω => (T ω ∩ B₁).card)
    (hT₂ : Measurable fun ω => (T ω ∩ B₂).card)
    (hi₀ : Integrable (Ev.indicator fun ω => ((T ω ∩ B₀).card : ℝ)) μ)
    (hi₁ : Integrable (Ev.indicator fun ω => ((T ω ∩ B₁).card : ℝ)) μ)
    (hi₂ : Integrable (Ev.indicator fun ω => ((T ω ∩ B₂).card : ℝ)) μ)
    (hc₀ : ∑ a ∈ B₀, c a ≤ 49 / 100 * lam) (hc₁ : ∑ a ∈ B₁, c a ≤ 37 / 50 * lam)
    (hc₂ : ∑ a ∈ B₂, c a ≤ lam) :
    97 / 10000 ≤ μ.real {ω | (T ω ∩ B₀).card ≤ 0} ∧
      2521 / 10000 ≤ μ.real {ω | (T ω ∩ B₁).card ≤ 1} ∧
      326 / 1000 < μ.real {ω | (T ω ∩ B₂).card ≤ 2} := by
  have key : ∀ B : Finset α, ∫ ω, Ev.indicator (fun ω => ((T ω ∩ B).card : ℝ)) ω ∂μ ≤
      101 / (50 * lam) * ∑ a ∈ B, c a := by
    intro B
    have h := h61 (fun a => if a ∈ B then 1 else 0) (fun a => by split_ifs <;> norm_num)
      (fun a => by split_ifs <;> norm_num)
    have e1 : (fun ω => ∑ a ∈ T ω, (if a ∈ B then (1 : ℝ) else 0)) =
        fun ω => ((T ω ∩ B).card : ℝ) := by
      funext ω; rw [sum_boole, filter_mem_eq_inter]
    have e2 : ∑ a, c a * (if a ∈ B then (1 : ℝ) else 0) = ∑ a ∈ B, c a := by
      rw [sum_indicator_labels, univ_inter]
    rw [e1, e2] at h
    exact h
  exact cor_6_2 hE hlam hδ B₀ B₁ B₂ hT₀ hT₁ hT₂ (key B₀) (key B₁) (key B₂) hi₀ hi₁ hi₂ hc₀ hc₁ hc₂

end

end ExactMinCut.Section06

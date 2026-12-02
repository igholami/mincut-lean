import Mathlib
import ExactMinCut.Section05.Lemma_5_2
import ExactMinCut.Probability.BernoulliProduct

/-!
# Lemma 5.3 (the sample isolates the optimal pair)

Paper reference: Section 5.2, sampling law (2) and Lemma 5.3 with its proof.

**Sampling law (2).** Each original edge `a` is included independently with probability
`p_a = min {1, c(a)/(2μ)}`.

**Statement.** For the pair fixed in Lemma 5.2, with probability greater than `(1 - e^{-1/4})/2`,
no sampled edge crosses its cut and some sampled edge has a tree path containing both edges of the
pair.

**Lean formulation.** The cut's original boundary is `C = (F e \ F f) ∪ (F f \ F e)`
(`PathSystem.D_eq_symmDiff`), and the set of original edges whose path contains both edges is
`J = F e ∩ F f`. The event is `allFalse C \ allFalse (C ∪ J)` under `bernoulliSample` with the law
(2). The hypothesis `hDμ : D e f < μ` is "the best two-respecting cut is strictly better than the
one-respecting fallback", and `hμ : ∀ g, μ ≤ A g` says `μ` is a lower bound for the one-respecting
capacities (the paper's `μ` is their minimum).
-/

namespace ExactMinCut.Section05

open Finset MeasureTheory ExactMinCut.Probability

variable {α E : Type*} [Fintype α] [DecidableEq α] [DecidableEq E]

namespace PathSystem

variable (P : PathSystem α E)

/-- The sampling probabilities (2): `p_a = min {1, c(a)/(2μ)}`. -/
noncomputable def samplingLaw (μ : ℝ) (hμ : 0 < μ) : ProbVec α where
  p a := min 1 (P.c a / (2 * μ))
  nonneg a := le_min zero_le_one (div_nonneg (P.c_nonneg a) (by linarith))
  le_one a := min_le_left _ _

/-- The original edge boundary of the cut with tree boundary `{e, f}`. -/
def cutBoundary (e f : E) : Finset α := (P.F e \ P.F f) ∪ (P.F f \ P.F e)

/-- Original edges whose tree path contains both `e` and `f`. -/
def common (e f : E) : Finset α := P.F e ∩ P.F f

lemma disjoint_cutBoundary_common (e f : E) : Disjoint (P.cutBoundary e f) (P.common e f) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [cutBoundary, common, mem_union, mem_sdiff, mem_inter] at ha hb
  tauto

/-- Numerical fact used for strictness: `0 < 1 - e^{-1/4}`. -/
lemma one_sub_exp_neg_quarter_pos : 0 < 1 - Real.exp (-(1 / 4)) := by
  have : Real.exp (-(1 / 4)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  linarith

/-- **Lemma 5.3.** -/
theorem lemma_5_3 {e f : E} (hopt : P.IsShortestOptimalPair e f) {μ : ℝ} (hμpos : 0 < μ)
    (hμ : ∀ g, μ ≤ P.A g) (hDμ : P.D e f < μ) :
    ENNReal.ofReal ((1 - Real.exp (-(1 / 4))) / 2) <
      bernoulliSample (P.samplingLaw μ hμpos)
        (allFalse (P.cutBoundary e f) \ allFalse (P.cutBoundary e f ∪ P.common e f)) := by
  set Q := P.samplingLaw μ hμpos with hQ
  rw [measure_missC_hitJ Q (P.disjoint_cutBoundary_common e f)]
  have hbetter : ∀ g, P.D e f < P.A g := fun g => lt_of_lt_of_le hDμ (hμ g)
  obtain ⟨hI, hB, -⟩ := P.lemma_5_2 hopt hbetter hμ
  -- the cut part: every crossing edge is unsaturated, and `∑_C p = D/(2μ) < 1/2`
  have hC : (1 : ℝ) / 2 < ∏ a ∈ P.cutBoundary e f, (1 - Q.p a) := by
    have hDsum : P.D e f = ∑ a ∈ P.cutBoundary e f, P.c a := P.D_eq_symmDiff e f
    have hunsat : ∀ a ∈ P.cutBoundary e f, Q.p a = P.c a / (2 * μ) := by
      intro a ha
      have hle : P.c a ≤ P.D e f := by
        rw [hDsum]
        exact Finset.single_le_sum (fun b _ => P.c_nonneg b) ha
      simp only [hQ, samplingLaw]
      apply min_eq_right
      rw [div_le_one (by linarith)]; linarith
    have hsum : ∑ a ∈ P.cutBoundary e f, Q.p a = P.D e f / (2 * μ) := by
      rw [Finset.sum_congr rfl hunsat, ← Finset.sum_div, ← hDsum]
    have hlt : ∑ a ∈ P.cutBoundary e f, Q.p a < 1 / 2 := by
      rw [hsum, div_lt_iff₀ (by linarith)]; linarith
    have := prod_one_sub_ge Q (P.cutBoundary e f)
    linarith
  -- the common part: either a saturated edge is sampled surely, or `∑_J p > 1/4`
  have hJ : 1 - Real.exp (-(1 / 4)) < 1 - ∏ a ∈ P.common e f, (1 - Q.p a) := by
    by_cases hsat : ∃ a ∈ P.common e f, 2 * μ ≤ P.c a
    · obtain ⟨a, ha, hca⟩ := hsat
      have hpa : Q.p a = 1 := by
        simp only [hQ, samplingLaw]
        exact min_eq_left (by rw [le_div_iff₀ (by linarith)]; linarith)
      have h0 : ∏ b ∈ P.common e f, (1 - Q.p b) = 0 :=
        Finset.prod_eq_zero ha (by rw [hpa]; ring)
      rw [h0]
      have : 0 < Real.exp (-(1 / 4)) := Real.exp_pos _
      linarith
    · push Not at hsat
      have hunsat : ∀ a ∈ P.common e f, Q.p a = P.c a / (2 * μ) := by
        intro a ha
        simp only [hQ, samplingLaw]
        apply min_eq_right
        rw [div_le_one (by linarith)]; linarith [hsat a ha]
      have hsum : ∑ a ∈ P.common e f, Q.p a = P.I e f / (2 * μ) := by
        rw [Finset.sum_congr rfl hunsat, ← Finset.sum_div]; rfl
      have hgt : 1 / 4 < ∑ a ∈ P.common e f, Q.p a := by
        rw [hsum, lt_div_iff₀ (by linarith)]; linarith
      have hexp := prod_one_sub_le_exp Q (P.common e f)
      have : Real.exp (-∑ a ∈ P.common e f, Q.p a) < Real.exp (-(1 / 4)) :=
        Real.exp_lt_exp.2 (by linarith)
      linarith
  apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [one_sub_exp_neg_quarter_pos]) |>.2
  have hpos := one_sub_exp_neg_quarter_pos
  nlinarith

end PathSystem

end ExactMinCut.Section05

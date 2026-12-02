import Mathlib
import ExactMinCut.Section06.AllCutSampling

/-!
# The scale test at one threshold (§6.2)

Paper reference: §6.2: "apply Matula's linear-time unweighted three-approximation to `H(k)` …
`λ(H(k)) ≤ a_k ≤ 3λ(H(k))` … Declare the test true when `a_k` is smaller than `L_s/2`. For
thresholds at most `λ`, the preceding all-cut bound makes the test false. For thresholds at least
`16λ`, a fixed original minimum cut is unchanged by clipping and has expected sample count at most
`L_s/16`. A one-cut Chernoff bound makes that count at most `L_s/8`, so the approximation makes the
test true."

The approximation algorithm enters only through its guarantee `λ(H) ≤ a ≤ 3λ(H)` (hypotheses
`hlo`, `hhi`); Matula's algorithm itself is an outstanding external obligation.

* `test_false_whp`: if `k ≤ λ(certificate)` then `P[test true] ≤ ∑_j n^{2(j+1)} e^{−jL_s/8}`.
* `one_cut_small`: a cut with mean count `≤ L_s/16` has `P[count ≥ L_s/6] ≤ e^{−L_s/20}`.
* `test_true_whp`: if a fixed cut has mean `≤ L_s/16` then `P[test false] ≤ e^{−L_s/20}`
  (the count `< L_s/6` gives `a ≤ 3λ(H) < L_s/2`, slightly stronger than the paper's `L_s/8`).
-/

namespace ExactMinCut.Section06

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Probability Real

noncomputable section

variable {V E α I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [MeasurableSpace α] [DiscreteMeasurableSpace α]

variable (G : Multigraph V E) (toEdge : α → Option E)
variable (μ : I → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Below the minimum cut the test is false w.h.p.** `lamH ω` is the sampled minimum cut (a
value attained by some cut) and `a ω ≥ lamH ω` is the approximation's output. -/
theorem test_false_whp {k Ls : ℝ} (hk : 0 < k) (hLs : 0 ≤ Ls) (hlam : k ≤ G.minCut)
    (hmean : ∀ S, meanCnt μ (landIn G toEdge S) = Ls / k * G.cutCap S)
    (lamH a : (I → α) → ℝ)
    (hattain : ∀ ω, ∃ S, Multigraph.IsCut S ∧ lamH ω = cnt (landIn G toEdge S) ω)
    (hlo : ∀ ω, lamH ω ≤ a ω) :
    (Measure.pi μ).real {ω | a ω < Ls / 2} ≤
      ∑ j ∈ Ico 1 (⌊G.capOf univ / k⌋₊ + 1),
        (Fintype.card V : ℝ) ^ (2 * (j + 1)) * exp (-(j * Ls / 8)) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (all_cuts_large G toEdge μ hk hLs hlam hmean)
  intro ω hω
  obtain ⟨S, hS, hval⟩ := hattain ω
  exact ⟨S, hS, by rw [← hval]; exact lt_of_le_of_lt (hlo ω) hω⟩

/-- **One-cut upper tail.** -/
theorem one_cut_small {Ls : ℝ} (hLs : 0 ≤ Ls) (B : Set α)
    (hmean : meanCnt μ B ≤ Ls / 16) :
    (Measure.pi μ).real {ω | Ls / 6 ≤ (cnt B ω : ℝ)} ≤ exp (-(Ls / 20)) := by
  have h := cnt_upper_tail μ (MeasurableSet.of_discrete (s := B)) (θ := log 2)
    (log_nonneg (by norm_num)) (Ls / 6)
  rw [exp_log (by norm_num)] at h
  refine h.trans (exp_le_exp.2 ?_)
  have hlog := Real.log_two_gt_d9
  nlinarith

/-- **Above `16λ` the test is true w.h.p.** `S₀` is a fixed cut with mean count at most `L_s/16`;
`lamH ω ≤ count(S₀)` and `a ω ≤ 3 lamH ω`. -/
theorem test_true_whp {Ls : ℝ} (hLs : 0 ≤ Ls) (S₀ : Finset V)
    (hmean : meanCnt μ (landIn G toEdge S₀) ≤ Ls / 16)
    (lamH a : (I → α) → ℝ) (hmin : ∀ ω, lamH ω ≤ cnt (landIn G toEdge S₀) ω)
    (hhi : ∀ ω, a ω ≤ 3 * lamH ω) :
    (Measure.pi μ).real {ω | ¬ a ω < Ls / 2} ≤ exp (-(Ls / 20)) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (one_cut_small μ hLs _ hmean)
  intro ω hω
  simp only [Set.mem_ofPred_eq, not_lt] at hω ⊢
  by_contra hlt
  push Not at hlt
  have := hhi ω
  have := hmin ω
  linarith

end

end ExactMinCut.Section06

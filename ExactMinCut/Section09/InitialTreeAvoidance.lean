import Mathlib
import ExactMinCut.Section07.Lemma_7_3
import ExactMinCut.Section09.Numerics

/-!
# Equation (12): initial-tree representatives avoid a marked set through `T_max`

Paper reference: §9 introduction, display (12): "Fix a marked set `B` of total capacity at most `λ`.
An initial-tree edge introduced by `T_max` has priority at least `L/T_max`, so Lemma 7.3 gives
`P[a marked initial-tree representative appears by T_max] ≤ c(B) T_max / L ≤ 2.004/1024 < .002`."

An initial-tree edge `f` is introduced at analytical time `L/κ_f`, so it appears by `T_max` iff
`κ_f ≥ L/T_max`; with `L = 1024K` and `T_max = 2.004K/λ` this threshold is `1024λ/2.004`.
Restricting to pairs of the tree only shrinks the event, so the event below (over all pairs)
dominates the paper's.

* `eq_12`: the probability is at most `2.004/1024`, hence `< .002`.
-/

namespace ExactMinCut.Section09

open MeasureTheory ExactMinCut.Section07
open scoped ENNReal

variable {E α : Type*} [Fintype E] [DecidableEq E] [Fintype α] [DecidableEq α]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]
variable {pr : α → E} {co : α → ℝ}

/-- **Equation (12).** -/
theorem eq_12 (hco : ∀ a, 0 < co a) (hne : ∀ e, ∃ a, pr a = e) (B : Finset α) {lam : ℝ}
    (hlam : 0 < lam) (hB : ∑ b ∈ B, co b ≤ lam) :
    jointLaw hco hne {ω | ∃ e, ω.2 e ∈ B ∧
        ENNReal.ofReal (1024 * lam / (2004 / 1000)) ≤ kappa (pairCap pr co) ω.1 e} ≤
      ENNReal.ofReal (2004 / 1000 / 1024) ∧
    jointLaw hco hne {ω | ∃ e, ω.2 e ∈ B ∧
        ENNReal.ofReal (1024 * lam / (2004 / 1000)) ≤ kappa (pairCap pr co) ω.1 e} <
      ENNReal.ofReal (2 / 1000) := by
  have ha : 0 < 1024 * lam / (2004 / 1000) := by positivity
  have h := lemma_7_3_measure hco hne B ha
  have hb : (∑ b ∈ B, co b) / (1024 * lam / (2004 / 1000)) ≤ 2004 / 1000 / 1024 := by
    rw [div_le_iff₀ ha]
    have : 2004 / 1000 / 1024 * (1024 * lam / (2004 / 1000)) = lam := by field_simp
    linarith
  have h1 := h.trans (ENNReal.ofReal_le_ofReal hb)
  refine ⟨h1, h1.trans_lt ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 initialTree_numeric

end ExactMinCut.Section09

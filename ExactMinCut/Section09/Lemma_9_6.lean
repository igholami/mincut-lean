import Mathlib
import ExactMinCut.Section09.Numerics

/-!
# Lemma 9.6 (residual target capacity) — the deterministic implication

Paper reference: §9.5, Lemma 9.6 and its proof. With `h = K/1000`, outside the concentration
failure, for `β ∈ {.49, .74}`, every index `i` and every time after the `i`-th target occurrence,

  `S_i − i + h ≤ β(Z − i) ⟹ b_i ≤ βλ`   (19).

The proof restarts the deviation estimates at the `i`-th target occurrence (`S_i = Z = i` there),
obtaining (20) `N_i ≥ A°_i − h/4`, `Z°_i ≤ M°_i + h/4`, the envelope (21)
`A°_i ≥ b_i max{0, (1−δ)t − t_i}`, and `M°_i ≤ λ(t − (1−δ)t_i)`. This file proves that these
inequalities imply (19); the probabilistic inputs (Lemma 9.4 after a restart, Lemma 9.1) are the
outstanding part.

* `lemma_9_6_core`: the implication, for any `0 ≤ β ≤ .74`, `h ≥ 1`, `0 ≤ t_i ≤ t`, and
  `2βδλt ≤ .004`.
* `lemma_9_6_core_params`: the same with the paper's parameters `δ = 1/(1024K+1)`, `λt ≤ 2.004K`.
-/

namespace ExactMinCut.Section09

/-- **The implication (19).** -/
theorem lemma_9_6_core {lam β δ h t ti b N Zc A M : ℝ} (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 74 / 100) (hh : 1 ≤ h) (_hti : 0 ≤ ti) (htt : ti ≤ t) (hδ0 : 0 ≤ δ)
    (hmesh : 2 * β * δ * (lam * t) ≤ 4 / 1000)
    (hA0 : 0 ≤ A)
    (h20a : A - h / 4 ≤ N) (h20b : Zc ≤ M + h / 4)
    (h21 : b * max 0 ((1 - δ) * t - ti) ≤ A) (hM : M ≤ lam * (t - (1 - δ) * ti))
    (hante : N + h ≤ β * Zc) :
    b ≤ β * lam := by
  by_contra hcon
  push Not at hcon
  -- `A ≥ βλ((1−δ)t − t_i)` (also when the time difference is negative)
  have hA1 : β * lam * ((1 - δ) * t - ti) ≤ A := by
    rcases le_total 0 ((1 - δ) * t - ti) with hpos | hneg
    · rw [max_eq_right hpos] at h21
      have : β * lam * ((1 - δ) * t - ti) ≤ b * ((1 - δ) * t - ti) :=
        mul_le_mul_of_nonneg_right hcon.le hpos
      linarith
    · have : β * lam * ((1 - δ) * t - ti) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ0 hlam) hneg
      linarith
  -- hence `A ≥ βM − 2βδλt ≥ βM − .004`
  have hA2 : β * M - 4 / 1000 ≤ A := by
    have h1 : β * M ≤ β * (lam * (t - (1 - δ) * ti)) := mul_le_mul_of_nonneg_left hM hβ0
    have h2 : β * (lam * (t - (1 - δ) * ti)) - β * lam * ((1 - δ) * t - ti) =
        β * lam * δ * (t + ti) := by ring
    have h3 : β * lam * δ * (t + ti) ≤ 2 * β * δ * (lam * t) := by
      have : t + ti ≤ 2 * t := by linarith
      have hbl : 0 ≤ β * lam * δ := mul_nonneg (mul_nonneg hβ0 hlam) hδ0
      nlinarith
    linarith
  -- combine with (20) and the antecedent
  have h4 : β * Zc - (1 + β) * h / 4 - 4 / 1000 ≤ N := by
    have : β * Zc ≤ β * M + β * h / 4 := by nlinarith
    linarith
  have hslack := lemma_9_6_slack hh hβ0 hβ
  linarith

/-- **(19) with the paper's parameters.** -/
theorem lemma_9_6_core_params {K lam β h t ti b N Zc A M : ℝ} (hK : 1000 ≤ K) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 74 / 100) (hh : 1 ≤ h) (hti : 0 ≤ ti) (htt : ti ≤ t)
    (hhor : lam * t ≤ 2004 / 1000 * K) (hA0 : 0 ≤ A)
    (h20a : A - h / 4 ≤ N) (h20b : Zc ≤ M + h / 4)
    (h21 : b * max 0 ((1 - 1 / (1024 * K + 1)) * t - ti) ≤ A)
    (hM : M ≤ lam * (t - (1 - 1 / (1024 * K + 1)) * ti))
    (hante : N + h ≤ β * Zc) :
    b ≤ β * lam := by
  have hlt : 0 ≤ lam * t := mul_nonneg hlam (hti.trans htt)
  have hmesh := lemma_9_6_mesh hK hβ0 hβ hlt hhor
  exact lemma_9_6_core hlam hβ0 hβ hh hti htt (by positivity) (by linarith) hA0 h20a h20b h21 hM
    hante

end ExactMinCut.Section09

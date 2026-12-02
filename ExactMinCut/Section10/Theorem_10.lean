import Mathlib
import ExactMinCut.Section10.Numerics
import ExactMinCut.Section10.ConstantChoice
import ExactMinCut.Section10.ChainWork

/-!
# Theorems 10.1 and 10.2: composition of the recursion (abstract form)

Paper reference: §10. The recursion starts from the base distribution of Lemma 6.1 (guarantee
probability `p₀ = 1/200` by Corollary 6.2) and applies the closure of Theorem 9.9 `s` times; the
constant of (29) makes the failure bound (23) at most `p/10000` at every call; the chain work is
(30); a final tree crosses a fixed minimum cut at most twice with probability `≥ p_s`, Theorem 5.1
then succeeds with probability `> 1/10`, and `B = 4000·1000^s` independent trials amplify.

**Hypotheses standing for unformalized results.**
* `hbase : p₀ ≤ g 0` — Corollary 6.2 / Lemma 6.1 (base guarantee `≥ 1/200`).
* `hclose` — Theorem 9.9: a recursive step whose total failure bound (23) is at most `g r/10000`
  keeps guarantee `g (r+1) ≥ g r / 1000`.
* `hfail` — Lemma 9.8: the failure at depth `r` is at most `A₀ (R+1) K^{b₀} e^{-a₀ K}` with
  `R = L_r(v)^4`, `K = C(s+1+L_{r+1}(v))`.
* `htrial` — Theorem 5.1 combined with the final tree: each trial succeeds with probability
  `≥ g s / 10`, independently.

* `guarantee_chain`: with `C` from (29), `g r ≥ p₀·1000^{-r}` for all `r ≤ s`.
* `theorem_10_amplify`: `B = 4000·1000^s` independent trials each succeeding with probability
  `≥ p_s/10` all fail with probability `< 1/6`; with an abort probability `≤ 1/6` the overall
  success exceeds `2/3`.
* `theorem_10_work`: the chain work bound (30) (re-export of `chain_work`).
-/

namespace ExactMinCut.Section10

/-- **The guarantee along the recursion chain (Theorem 10.1, probability part).** -/
theorem guarantee_chain {A₀ a₀ b₀ : ℝ} (hA : 0 < A₀) (ha : 0 < a₀) (hb : 0 ≤ b₀) :
    ∃ C : ℕ, 1000 ≤ C ∧ ∀ (s : ℕ) (v : ℕ → ℕ) (g fail : ℕ → ℝ),
      (1 / 200 ≤ g 0) →
      (∀ r, r < s → fail r ≤
        A₀ * (((iterLog (s - r) (v r) : ℝ) ^ 4) + 1) *
          ((C * (s + 1 + iterLog (s - r + 1) (v r)) : ℕ) : ℝ) ^ b₀ *
          Real.exp (-(a₀ * ((C * (s + 1 + iterLog (s - r + 1) (v r)) : ℕ) : ℝ)))) →
      (∀ r, r < s → fail r ≤ g r / 10000 → g r / 1000 ≤ g (r + 1)) →
      ∀ r, r ≤ s → targetProb r ≤ g r := by
  obtain ⟨C, hC, hcc⟩ := constant_choice hA ha hb (show (0 : ℝ) < 1 / 200 by norm_num)
  refine ⟨C, hC, fun s v g fail hbase hfail hclose => ?_⟩
  intro r hr
  induction r with
  | zero => simpa [targetProb] using hbase
  | succ r ih =>
    have ih' := ih (by omega)
    -- the failure bound is at most `p₀ 1000^{-s}/10000 ≤ targetProb r / 10000 ≤ g r / 10000`
    have h29 := hcc s (s - r) (v r) (by omega)
    have hle : (1 / 200 : ℝ) * (1000 : ℝ)⁻¹ ^ s / 10000 ≤ targetProb r / 10000 := by
      unfold targetProb
      have : (1000 : ℝ)⁻¹ ^ s ≤ (1000 : ℝ)⁻¹ ^ r :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h1 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 200)
      linarith
    have hf : fail r ≤ g r / 10000 := by
      have := hfail r (by omega)
      have h2 : targetProb r / 10000 ≤ g r / 10000 := by linarith
      linarith
    have hstep := hclose r (by omega) hf
    rw [targetProb_succ]
    linarith

/-- **Amplification (Theorem 10.2).** -/
theorem theorem_10_amplify (s : ℕ) {q abort : ℝ} (hq : targetProb s / 10 ≤ q) (hq1 : q ≤ 1)
    (habort : abort ≤ 1 / 6) :
    (1 - q) ^ (4000 * 1000 ^ s) < 1 / 6 ∧
      2 / 3 < 1 - (abort + (1 - q) ^ (4000 * 1000 ^ s)) := by
  have hq0 : 0 ≤ targetProb s / 10 := by have := targetProb_pos s; positivity
  have hB : ((4000 * 1000 ^ s : ℕ) : ℝ) * (targetProb s / 10) = 2 := by
    push_cast; rw [← trials_mul_prob s]; ring
  have hamp := amplification hq0 (by linarith [hq, hq1]) (4000 * 1000 ^ s) hB
  have hmono : (1 - q) ^ (4000 * 1000 ^ s) ≤ (1 - targetProb s / 10) ^ (4000 * 1000 ^ s) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hmiss : (1 - q) ^ (4000 * 1000 ^ s) < 1 / 6 := lt_of_le_of_lt hmono hamp
  exact ⟨hmiss, final_success habort hmiss⟩

/-- **The chain work (30)**, re-exported for Theorem 10.1. -/
theorem theorem_10_work {n s C M : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hdepth : iterLog s n = 2)
    (ch : Chain n s) :
    ∑ j ∈ Finset.range ch.J, (M + ch.v j * (C * (s + 1 + iterLog (s - j + 1) (ch.v j))) ^ 2) +
        (M + ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3) ≤
      (s + 1) * M + (52 * C ^ 2 + 17) * n * (s + 1) ^ 2 :=
  chain_work hn hs hdepth ch

end ExactMinCut.Section10

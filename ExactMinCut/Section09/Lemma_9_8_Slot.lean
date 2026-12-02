import Mathlib

/-!
# Lemma 9.8: collecting the failure probabilities into `A₀(R+1)K^{b₀}e^{−a₀K}` (slot form)

Paper reference: §9.6, Lemma 9.8: "All counting failures proved above are a fixed finite collection
of polynomials in `K` times exponentials with negative absolute linear coefficients. Enlarging
`A₀, b₀` and decreasing `a₀` bounds their sum by (23)."

The failure probabilities proved in slot form are
* stopping (15): `2002 R e^{αt₀} e^{−K/3000000}` (`markov_15`, with `e^{αt₀} ≤ 2`),
* fixed minimum cut: `2K e^{−K/192000000} + e^{−3·10⁻⁶K}` (`useful_slot`),
* marked set `≤ .74λ`: `K e^{−η²K/768} + e^{−η²K/192} + e^{−3K/400}` (`guarantee2_slot`),
* marked set `≤ .49λ`: `e^{−K/187500}` (`guarantee1_slot`),
with `η = 10⁻⁴`. `lemma_9_8_bound` shows that each guarantee's total failure (stopping plus its own
counting failures) is at most `A₀(R+1)K e^{−a₀K}` with `A₀ = 4010`, `b₀ = 1`,
`a₀ = 1/(768·10⁸) = η²/768` (the smallest rate).
-/

namespace ExactMinCut.Section09

open Real

/-- The decay rate `a₀ = η²/768`. -/
noncomputable def a₀ : ℝ := 1 / (768 * 10 ^ 8)

lemma exp_le_exp_a0 {c K : ℝ} (hK : 0 ≤ K) (hc : a₀ ≤ c) : exp (-(c * K)) ≤ exp (-(a₀ * K)) :=
  exp_le_exp.2 (by nlinarith)

/-- **Lemma 9.8, numeric collection (slot form).** For `K ≥ 1`, `R ≥ 1` and a stopping factor
`e^{αt₀} ≤ 2`, each of the three guarantees fails (stopping or counting) with probability at most
`4010 (R+1) K e^{−a₀K}`. -/
theorem lemma_9_8_bound {K R E0 : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) (hE0 : 0 ≤ E0) (hE0' : E0 ≤ 2) :
    -- stopping + fixed minimum cut
    2002 * R * E0 * exp (-(K / 3000000)) +
        (2 * K * exp (-(K / 192000000)) + exp (-(3 / 10 ^ 6 * K))) ≤
      4010 * (R + 1) * K * exp (-(a₀ * K)) ∧
    -- stopping + marked set `≤ .74λ`
    2002 * R * E0 * exp (-(K / 3000000)) +
        (K * exp (-((1 / 10 ^ 4) ^ 2 * K / 768)) + exp (-((1 / 10 ^ 4) ^ 2 * K / 192)) +
          exp (-(3 * K / 400))) ≤
      4010 * (R + 1) * K * exp (-(a₀ * K)) ∧
    -- stopping + marked set `≤ .49λ`
    2002 * R * E0 * exp (-(K / 3000000)) + exp (-(K / 187500)) ≤
      4010 * (R + 1) * K * exp (-(a₀ * K)) := by
  have hK0 : 0 ≤ K := by linarith
  have ha : a₀ = 1 / (768 * 10 ^ 8) := rfl
  set e := exp (-(a₀ * K))
  have he : 0 ≤ e := (exp_pos _).le
  -- every rate is at least `a₀`
  have e1 : exp (-(K / 3000000)) ≤ e := by
    have := exp_le_exp_a0 (c := 1 / 3000000) hK0 (by rw [ha]; norm_num)
    have h' : (1 / 3000000 : ℝ) * K = K / 3000000 := by ring
    rwa [h'] at this
  have e2 : exp (-(K / 192000000)) ≤ e := by
    have := exp_le_exp_a0 (c := 1 / 192000000) hK0 (by rw [ha]; norm_num)
    have h' : (1 / 192000000 : ℝ) * K = K / 192000000 := by ring
    rwa [h'] at this
  have e3 : exp (-(3 / 10 ^ 6 * K)) ≤ e := exp_le_exp_a0 hK0 (by rw [ha]; norm_num)
  have e4 : exp (-((1 / 10 ^ 4) ^ 2 * K / 768)) ≤ e := by
    have := exp_le_exp_a0 (c := (1 / 10 ^ 4) ^ 2 / 768) hK0 (by rw [ha]; norm_num)
    have h' : (1 / 10 ^ 4 : ℝ) ^ 2 / 768 * K = (1 / 10 ^ 4) ^ 2 * K / 768 := by ring
    rwa [h'] at this
  have e5 : exp (-((1 / 10 ^ 4) ^ 2 * K / 192)) ≤ e := by
    have := exp_le_exp_a0 (c := (1 / 10 ^ 4) ^ 2 / 192) hK0 (by rw [ha]; norm_num)
    have h' : (1 / 10 ^ 4 : ℝ) ^ 2 / 192 * K = (1 / 10 ^ 4) ^ 2 * K / 192 := by ring
    rwa [h'] at this
  have e6 : exp (-(3 * K / 400)) ≤ e := by
    have := exp_le_exp_a0 (c := 3 / 400) hK0 (by rw [ha]; norm_num)
    have h' : (3 / 400 : ℝ) * K = 3 * K / 400 := by ring
    rwa [h'] at this
  have e7 : exp (-(K / 187500)) ≤ e := by
    have := exp_le_exp_a0 (c := 1 / 187500) hK0 (by rw [ha]; norm_num)
    have h' : (1 / 187500 : ℝ) * K = K / 187500 := by ring
    rwa [h'] at this
  have hstop : 2002 * R * E0 * exp (-(K / 3000000)) ≤ 4004 * R * e := by
    have h1 : 2002 * R * E0 ≤ 4004 * R := by nlinarith
    calc 2002 * R * E0 * exp (-(K / 3000000)) ≤ 2002 * R * E0 * e :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ 4004 * R * e := mul_le_mul_of_nonneg_right h1 he
  have hKe : e ≤ K * e := by nlinarith [mul_nonneg (sub_nonneg.2 hK) he]
  have hRK : R * e ≤ R * K * e := by
    have := mul_le_mul_of_nonneg_left hKe (by linarith : (0 : ℝ) ≤ R)
    linarith [show R * (K * e) = R * K * e by ring]
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * K)
    nlinarith
  · have := mul_le_mul_of_nonneg_left e4 hK0
    nlinarith
  · nlinarith

end ExactMinCut.Section09

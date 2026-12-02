import Mathlib
import ExactMinCut.Foundations.IteratedLog

/-!
# One absolute forest-count constant (§10.2, inequality (29))

Paper reference: §10.2, display (27) `R = L_r(v)⁴`, `K = C(s + 1 + L_{r+1}(v))`, and (29)
`A₀ (R+1) K^{b₀} e^{-a₀K} ≤ p₀ 1000^{-s} / 10000`, with the justification: "first choose an
absolute threshold after which `b₀ log K` is at most `a₀K/4`. The logarithm of `R + 1` is at most
`5 L_{r+1}(v)`, since `R` is the fourth power of that iterate's predecessor and all iterates are at
least two. A sufficiently large `C` absorbs this term into another `a₀K/4`, exceeds the fixed
threshold and 1000, and makes the remaining `a₀K/2` dominate `s log 1000 + log(10000 A₀/p₀)`."

* `log_R_add_one_le`: `log (L_r(v)⁴ + 1) ≤ 5 L_{r+1}(v)` for `r ≥ 1`.
* `b_log_le`: `b log K ≤ a K / 4` once `K ≥ (8b/a)²`.
* `constant_choice` (**(29)**): for all positive `A₀, a₀, p₀` and nonnegative `b₀` there is a
  natural `C ≥ 1000` such that the inequality holds for every `s, r ≥ 1, v`.
-/

namespace ExactMinCut.Section10

open Real

/-- `L_r(v) ≤ 2^{L_{r+1}(v)}`. -/
lemma iterLog_le_two_pow (r v : ℕ) : iterLog r v ≤ 2 ^ iterLog (r + 1) v := by
  rw [iterLog_succ]
  calc iterLog r v ≤ 2 ^ Nat.clog 2 (iterLog r v) := Nat.le_pow_clog (by norm_num) _
    _ ≤ 2 ^ max 2 (Nat.clog 2 (iterLog r v)) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

/-- The shrink ratio's logarithm is absorbed by the next iterate. -/
theorem log_R_add_one_le {r : ℕ} (hr : 1 ≤ r) (v : ℕ) :
    Real.log ((iterLog r v : ℝ) ^ 4 + 1) ≤ 5 * (iterLog (r + 1) v : ℝ) := by
  set x := iterLog (r + 1) v
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast iterLog_two_le (by omega) v
  have hL : (iterLog r v : ℝ) ≤ 2 ^ x := by exact_mod_cast iterLog_le_two_pow r v
  have hLpos : (0 : ℝ) ≤ iterLog r v := Nat.cast_nonneg _
  have hle : (iterLog r v : ℝ) ^ 4 + 1 ≤ 2 ^ (4 * x + 1) := by
    have h1 : (iterLog r v : ℝ) ^ 4 ≤ ((2 : ℝ) ^ x) ^ 4 := pow_le_pow_left₀ hLpos hL 4
    have h2 : ((2 : ℝ) ^ x) ^ 4 = 2 ^ (4 * x) := by rw [← pow_mul, mul_comm]
    have h3 : (1 : ℝ) ≤ 2 ^ (4 * x) := one_le_pow₀ (by norm_num)
    calc (iterLog r v : ℝ) ^ 4 + 1 ≤ 2 ^ (4 * x) + 2 ^ (4 * x) := by linarith
      _ = 2 ^ (4 * x + 1) := by ring
  have hpos : (0 : ℝ) < (iterLog r v : ℝ) ^ 4 + 1 := by positivity
  calc Real.log ((iterLog r v : ℝ) ^ 4 + 1) ≤ Real.log (2 ^ (4 * x + 1)) :=
        Real.log_le_log hpos (by exact_mod_cast hle)
    _ = (4 * x + 1 : ℕ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (4 * x + 1 : ℕ) * (7 / 10) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have := Real.log_two_lt_d9; linarith
    _ ≤ 5 * x := by push_cast; nlinarith

/-- `log K ≤ 2 √K`. -/
lemma log_le_two_sqrt {K : ℝ} (hK : 0 < K) : Real.log K ≤ 2 * Real.sqrt K := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have h1 : Real.log (Real.sqrt K) ≤ Real.sqrt K - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log K = 2 * Real.log (Real.sqrt K) := by
    rw [← Real.log_rpow hs, Real.rpow_two, Real.sq_sqrt hK.le]
  linarith

/-- `b log K ≤ a K / 4` for `K ≥ (8b/a)²`. -/
theorem b_log_le {a b K : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hK1 : 1 ≤ K) (hK : (8 * b / a) ^ 2 ≤ K) :
    b * Real.log K ≤ a * K / 4 := by
  have hKpos : 0 < K := by linarith
  have hs : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hsK : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hKpos.le
  have h8 : 8 * b / a ≤ Real.sqrt K := by
    rw [show 8 * b / a = Real.sqrt ((8 * b / a) ^ 2) by
      rw [Real.sqrt_sq (div_nonneg (by linarith) ha.le)]]
    exact Real.sqrt_le_sqrt hK
  have h8' : 8 * b ≤ a * Real.sqrt K := by
    rw [div_le_iff₀ ha] at h8; linarith
  calc b * Real.log K ≤ b * (2 * Real.sqrt K) := mul_le_mul_of_nonneg_left (log_le_two_sqrt hKpos) hb
    _ = (8 * b) * Real.sqrt K / 4 := by ring
    _ ≤ (a * Real.sqrt K) * Real.sqrt K / 4 := by gcongr
    _ = a * K / 4 := by rw [mul_assoc, hsK]

/-- **Inequality (29).** One absolute constant `C` works for every call. -/
theorem constant_choice {A₀ a₀ b₀ p₀ : ℝ} (hA : 0 < A₀) (ha : 0 < a₀) (hb : 0 ≤ b₀) (hp : 0 < p₀) :
    ∃ C : ℕ, 1000 ≤ C ∧ ∀ s r v : ℕ, 1 ≤ r →
      A₀ * (((iterLog r v : ℝ) ^ 4) + 1) *
          ((C * (s + 1 + iterLog (r + 1) v) : ℕ) : ℝ) ^ b₀ *
          Real.exp (-(a₀ * ((C * (s + 1 + iterLog (r + 1) v) : ℕ) : ℝ))) ≤
        p₀ * (1000 : ℝ)⁻¹ ^ s / 10000 := by
  -- the constant
  set c' := Real.log (10000 * A₀ / p₀) with hc'
  set M : ℝ := max (max (20 / a₀) ((8 * b₀ / a₀) ^ 2))
    (2 * (Real.log 1000 + |c'|) / a₀) with hM
  obtain ⟨C₀, hC₀⟩ := exists_nat_ge M
  refine ⟨max 1000 C₀, le_max_left _ _, fun s r v hr => ?_⟩
  set C := max 1000 C₀
  set x := iterLog (r + 1) v
  set K : ℝ := ((C * (s + 1 + x) : ℕ) : ℝ) with hKdef
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast iterLog_two_le (by omega) v
  have hCM : M ≤ (C : ℝ) := hC₀.trans (by exact_mod_cast le_max_right 1000 C₀)
  have hC1000 : (1000 : ℝ) ≤ C := by exact_mod_cast le_max_left 1000 C₀
  have hK : K = C * (s + 1 + x) := by rw [hKdef]; push_cast; ring
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hKpos : (0 : ℝ) < K := by linarith
  -- three estimates
  have hM1 : 20 / a₀ ≤ (C : ℝ) := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hCM
  have hM2 : (8 * b₀ / a₀) ^ 2 ≤ (C : ℝ) := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hCM
  have hM3 : 2 * (Real.log 1000 + |c'|) / a₀ ≤ (C : ℝ) := (le_max_right _ _).trans hCM
  have hCK : (C : ℝ) ≤ K := by rw [hK]; nlinarith
  have e1 : Real.log ((iterLog r v : ℝ) ^ 4 + 1) ≤ a₀ * K / 4 := by
    have := log_R_add_one_le hr v
    have h20 : 20 ≤ a₀ * C := by have := (div_le_iff₀ ha).1 hM1; linarith
    have : 5 * (x : ℝ) ≤ a₀ * K / 4 := by rw [hK]; nlinarith
    linarith
  have e2 : b₀ * Real.log K ≤ a₀ * K / 4 := b_log_le ha hb hK1 (hM2.trans hCK)
  have e3 : Real.log A₀ - Real.log (p₀ / 10000) + s * Real.log 1000 ≤ a₀ * K / 2 := by
    have hlog : Real.log A₀ - Real.log (p₀ / 10000) = c' := by
      have h1 : Real.log (10000 * A₀ / p₀) = Real.log 10000 + Real.log A₀ - Real.log p₀ := by
        rw [Real.log_div (by positivity) hp.ne', Real.log_mul (by norm_num) hA.ne']
      have h2 : Real.log (p₀ / 10000) = Real.log p₀ - Real.log 10000 :=
        Real.log_div hp.ne' (by norm_num)
      rw [hc', h1, h2]; ring
    rw [hlog]
    have h1 : 2 * (Real.log 1000 + |c'|) ≤ a₀ * C := by
      have := (div_le_iff₀ ha).1 hM3; linarith
    have hl : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
    have hca : c' ≤ |c'| := le_abs_self c'
    have : a₀ * C * (s + 1) ≤ a₀ * K := by
      rw [hK]; have : 0 ≤ a₀ * C * x := by positivity
      nlinarith
    nlinarith [abs_nonneg c']
  -- combine in logarithmic form
  have hR : (0 : ℝ) < (iterLog r v : ℝ) ^ 4 + 1 := by positivity
  have hlhs_pos : 0 < A₀ * ((iterLog r v : ℝ) ^ 4 + 1) * K ^ b₀ * Real.exp (-(a₀ * K)) := by
    positivity
  rw [← Real.log_le_log_iff hlhs_pos (by positivity)]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul hA.ne' hR.ne',
    Real.log_rpow hKpos, Real.log_div (by positivity) (by norm_num),
    Real.log_mul hp.ne' (by positivity), Real.log_pow, Real.log_inv]
  have : Real.log (p₀ / 10000) = Real.log p₀ - Real.log 10000 :=
    Real.log_div hp.ne' (by norm_num)
  nlinarith

end ExactMinCut.Section10

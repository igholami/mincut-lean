import Mathlib

/-!
# Numerical facts of Section 10

Paper references:
* §10.2, (28): `p_r = p₀ 1000^{-r}` with `p₀ = 1/200`, and the step
  `0.998 (p_{r-1}/200 - p_{r-1}/10000) > p_{r-1}/1000 = p_r`.
* §10.4, (31): `B = 4000 · 1000^s` trials; `(1 - p_s/10)^B ≤ e^{-B p_s/10} = e^{-2} < 1/6`.
* §10.4: abort probability `≤ 1/6` and miss probability `< 1/6` give success `> 2/3`.
-/

namespace ExactMinCut.Section10

/-- The target probability at depth `r`, (28). -/
noncomputable def targetProb (r : ℕ) : ℝ := (1 / 200) * (1000 : ℝ)⁻¹ ^ r

lemma targetProb_pos (r : ℕ) : 0 < targetProb r := by unfold targetProb; positivity

lemma targetProb_succ (r : ℕ) : targetProb (r + 1) = targetProb r / 1000 := by
  unfold targetProb; rw [pow_succ]; ring

/-- §10.2: one uncapped recursive step loses at most a factor 1000. -/
lemma depth_step (r : ℕ) :
    targetProb (r + 1) < 998 / 1000 * (targetProb r / 200 - targetProb r / 10000) := by
  rw [targetProb_succ]; have := targetProb_pos r; nlinarith

/-- §10.4: `B · p_s / 10 = 2` for `B = 4000 · 1000^s`. -/
lemma trials_mul_prob (s : ℕ) : (4000 * (1000 : ℝ) ^ s) * targetProb s / 10 = 2 := by
  unfold targetProb
  rw [inv_pow]
  field_simp
  ring

/-- `e^{-2} < 1/6`. -/
lemma exp_neg_two_lt : Real.exp (-2) < 1 / 6 := by
  have he := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hgt : 6 < Real.exp 2 := by rw [h2]; nlinarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith

/-- §10.4 amplification: `(1 - q)^B ≤ e^{-Bq}` and with `Bq = 2` this is `< 1/6`. -/
lemma amplification {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) (B : ℕ) (hBq : (B : ℝ) * q = 2) :
    (1 - q) ^ B < 1 / 6 := by
  have h1 : (1 - q) ^ B ≤ Real.exp (-q) ^ B :=
    pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-q); linarith) B
  have h2 : Real.exp (-q) ^ B = Real.exp (-2) := by
    rw [← Real.exp_nat_mul, ← hBq]; ring_nf
  linarith [exp_neg_two_lt]

/-- §10.4 union bound: abort `≤ 1/6` and miss `< 1/6` leave success `> 2/3`. -/
lemma final_success {abort miss : ℝ} (ha : abort ≤ 1 / 6) (hm : miss < 1 / 6) :
    2 / 3 < 1 - (abort + miss) := by linarith

end ExactMinCut.Section10

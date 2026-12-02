import Mathlib
import ExactMinCut.Foundations.IteratedLog

/-!
# Charging the work of a recursive chain (§10.3)

Paper reference: §10.3. A call on `v` vertices with remaining parameter `r` has child size at most
`q = max{2, ⌈v / L_r(v)⁴⌉}`.

* `child_le_two_thirds`: for `v ≥ 3`, `q ≤ 2v/3` ("because every iterate is at least two"), so the
  vertex counts along the chain sum to at most `3n` (`chain_sum_le`).
* `child_log_charge`: if `v / x⁴ ≥ 1` with `x = L_r(v)`, then `q · L_r(q)² ≤ v/2`.
* `child_log_charge_small`: otherwise `q = 2` and the term is `2 · L_r(2)² = 8`.
* `base_cubic_charge`: at remaining parameter one, if `v / L₁(v)⁴ ≥ 1` then `q · L₁(q)³ ≤ v`;
  otherwise it is `2 · L₁(2)³ = 16`.

Natural-number division: `⌈v/d⌉ = (v + d - 1)/d`.
-/

namespace ExactMinCut.Section10

/-- The child size bound `max{2, ⌈v/x⁴⌉}`. -/
def childSize (x v : ℕ) : ℕ := max 2 ((v + x ^ 4 - 1) / x ^ 4)

lemma ceil_div_le_two_mul {v d : ℕ} (hd : 0 < d) (hv : d ≤ v) : (v + d - 1) / d * d ≤ 2 * v := by
  have : (v + d - 1) / d * d ≤ v + d - 1 := Nat.div_mul_le_self _ _
  omega

/-- For `v ≥ 3` and `x ≥ 2`, the child has at most `2v/3` vertices: `3 q ≤ 2 v`. -/
theorem child_le_two_thirds {x v : ℕ} (hx : 2 ≤ x) (hv : 3 ≤ v) : 3 * childSize x v ≤ 2 * v := by
  unfold childSize
  have hx4 : 16 ≤ x ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ x ^ 4 := Nat.pow_le_pow_left hx 4
  rcases le_total 2 ((v + x ^ 4 - 1) / x ^ 4) with h | h
  · rw [max_eq_right h]
    -- `⌈v/x⁴⌉ ≤ v/16 + 1`
    have h1 : (v + x ^ 4 - 1) / x ^ 4 * x ^ 4 ≤ v + x ^ 4 - 1 := Nat.div_mul_le_self _ _
    have h2 : 2 * x ^ 4 ≤ (v + x ^ 4 - 1) / x ^ 4 * x ^ 4 := Nat.mul_le_mul_right _ h
    have hvx : x ^ 4 + 1 ≤ v := by omega
    have h3 : (v + x ^ 4 - 1) / x ^ 4 * 16 ≤ (v + x ^ 4 - 1) / x ^ 4 * x ^ 4 :=
      Nat.mul_le_mul_left _ hx4
    omega
  · rw [max_eq_left h]; omega

/-- Sizes shrinking by a factor `2/3` sum to at most three times the first. -/
theorem chain_sum_le (v : ℕ → ℕ) (hstep : ∀ j, 3 * v (j + 1) ≤ 2 * v j) (s : ℕ) :
    ∑ j ∈ Finset.range s, v j ≤ 3 * v 0 := by
  -- `∑_{j<s} v_j + 3 v_s ≤ 3 v_0`
  have key : ∀ s, ∑ j ∈ Finset.range s, v j + 3 * v s ≤ 3 * v 0 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ]
      have := hstep s
      omega
  have := key s
  omega

/-- The logarithmic vertex term of a child charged to its parent: if `x⁴ ≤ v`, `x = L_r(v)`,
`r ≥ 1`, then `q · L_r(q)² ≤ v/2` (stated as `2 q L_r(q)² ≤ v`). -/
theorem child_log_charge {r v : ℕ} (hr : 1 ≤ r) (hv : iterLog r v ^ 4 ≤ v) :
    2 * (childSize (iterLog r v) v * iterLog r (childSize (iterLog r v) v) ^ 2) ≤ v := by
  set x := iterLog r v with hxdef
  have hx2 : 2 ≤ x := iterLog_two_le hr v
  have hx4pos : 0 < x ^ 4 := by positivity
  have hq : childSize x v * x ^ 4 ≤ 2 * v := by
    unfold childSize
    rcases le_total 2 ((v + x ^ 4 - 1) / x ^ 4) with h | h
    · rw [max_eq_right h]; exact ceil_div_le_two_mul hx4pos hv
    · rw [max_eq_left h]
      have : 16 ≤ x ^ 4 := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ x ^ 4 := Nat.pow_le_pow_left hx2 4
      omega
  -- the child size is at most `v`, so its iterate is at most `x`
  have hqv : childSize x v ≤ v := by
    have : 16 ≤ v := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ x ^ 4 := Nat.pow_le_pow_left hx2 4
        _ ≤ v := hv
    have := hq
    have h16 : 16 ≤ x ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ x ^ 4 := Nat.pow_le_pow_left hx2 4
    nlinarith
  have hLq : iterLog r (childSize x v) ≤ x := iterLog_mono r hqv
  have hLq2 : iterLog r (childSize x v) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hLq 2
  -- `2 q x² ≤ v` since `q x⁴ ≤ 2v` and `x² ≥ 4`
  have hx2sq : 4 ≤ x ^ 2 := by nlinarith
  have : 2 * (childSize x v * x ^ 2) * x ^ 2 ≤ v * x ^ 2 := by
    calc 2 * (childSize x v * x ^ 2) * x ^ 2 = 2 * (childSize x v * x ^ 4) := by ring
      _ ≤ 2 * (2 * v) := by omega
      _ = 4 * v := by ring
      _ ≤ v * x ^ 2 := by nlinarith
  have hmain : 2 * (childSize x v * x ^ 2) ≤ v := by
    have hpos : 0 < x ^ 2 := by positivity
    exact le_of_mul_le_mul_right this hpos
  calc 2 * (childSize x v * iterLog r (childSize x v) ^ 2)
      ≤ 2 * (childSize x v * x ^ 2) := by gcongr
    _ ≤ v := hmain

/-- `L_r(2) = 2` for every `r ≥ 1`. -/
lemma iterLog_at_two {r : ℕ} (hr : 1 ≤ r) : iterLog r 2 = 2 := by
  have hc : Nat.clog 2 2 ≤ 2 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num)
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction k with
  | zero => simp only [iterLog_succ, iterLog_zero]; exact max_eq_left hc
  | succ k ih => rw [iterLog_succ, ih]; exact max_eq_left hc

/-- When `v < x⁴` the child size bound is `2`, and the charge is the constant `2 · L_r(2)² = 8`. -/
theorem child_log_charge_small {r v : ℕ} (hr : 1 ≤ r) (hv : v < iterLog r v ^ 4) :
    childSize (iterLog r v) v = 2 ∧ 2 * iterLog r 2 ^ 2 = 8 := by
  refine ⟨?_, ?_⟩
  · unfold childSize
    apply max_eq_left
    have hpos : 0 < iterLog r v ^ 4 := by have := iterLog_two_le hr v; positivity
    have : (v + iterLog r v ^ 4 - 1) / iterLog r v ^ 4 ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hpos]; omega
    omega
  · rw [iterLog_at_two hr]; norm_num

/-- The terminal cubic base term charged to the parent with remaining parameter one: if
`L₁(v)⁴ ≤ v` then `q · L₁(q)³ ≤ v`. -/
theorem base_cubic_charge {v : ℕ} (hv : iterLog 1 v ^ 4 ≤ v) :
    childSize (iterLog 1 v) v * iterLog 1 (childSize (iterLog 1 v) v) ^ 3 ≤ v := by
  set x := iterLog 1 v
  have hx2 : 2 ≤ x := iterLog_two_le le_rfl v
  have hx4pos : 0 < x ^ 4 := by positivity
  have h16 : 16 ≤ x ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ x ^ 4 := Nat.pow_le_pow_left hx2 4
  have hq : childSize x v * x ^ 4 ≤ 2 * v := by
    unfold childSize
    rcases le_total 2 ((v + x ^ 4 - 1) / x ^ 4) with h | h
    · rw [max_eq_right h]; exact ceil_div_le_two_mul hx4pos hv
    · rw [max_eq_left h]; omega
  have hqv : childSize x v ≤ v := by nlinarith
  have hLq : iterLog 1 (childSize x v) ≤ x := iterLog_mono 1 hqv
  have hLq3 : iterLog 1 (childSize x v) ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hLq 3
  have : childSize x v * x ^ 3 * x ≤ v * x := by
    calc childSize x v * x ^ 3 * x = childSize x v * x ^ 4 := by ring
      _ ≤ 2 * v := hq
      _ ≤ v * x := by nlinarith
  have hmain : childSize x v * x ^ 3 ≤ v := le_of_mul_le_mul_right this (by omega)
  calc childSize x v * iterLog 1 (childSize x v) ^ 3 ≤ childSize x v * x ^ 3 := by gcongr
    _ ≤ v := hmain

end ExactMinCut.Section10

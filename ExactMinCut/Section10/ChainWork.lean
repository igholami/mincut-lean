import Mathlib
import ExactMinCut.Section10.Charging

/-!
# The work of one recursive chain (§10.3, bound (30))

Paper reference: §10.3. Along the unique recursive chain `v₀ = n, v₁, …` a call on `v` vertices
with remaining parameter `r` uses forest count `K = C(s + 1 + L_{r+1}(v))` and does outer work
`O(M + vK²)`; the terminal base does `O(M + v L₁(v)³)`. The paper concludes (30):
`E[trial work] ≤ C₁((s+1)m + n(s+1)²)`.

**Formulation.** A chain of length `J ≤ s` with `v 0 = n`; call `j < J` has remaining parameter
`s − j`, at least three vertices, and child size at most `max{2, ⌈v_j/L_{s−j}(v_j)⁴⌉}`; the chain
ends at the base (`J = s`) or at a graph with at most two vertices. With `L_s(n) = 2` (the depth
`s = s(n)`),

`∑_{j<J} (M + v_j K_j²) + (M + v_J L₁(v_J)³) ≤ (s+1) M + (52C² + 17) n (s+1)²`

(`chain_work`). The proof follows the paper: the vertex counts sum to `≤ 3n`; the `s²` part of
`K²` sums to `O(n s²)`; each nonroot logarithmic term is charged to its parent (`child_log_charge`,
`child_log_charge_small`), the root term is `4n` because `L_{s+1}(n) = 2`; the cubic base term is
charged to its parent (`base_cubic_charge`).
-/

namespace ExactMinCut.Section10

open Finset

/-- A recursive chain. -/
structure Chain (n s : ℕ) where
  J : ℕ
  v : ℕ → ℕ
  v0 : v 0 = n
  hJ : J ≤ s
  big : ∀ j < J, 3 ≤ v j
  step : ∀ j < J, v (j + 1) ≤ childSize (iterLog (s - j) (v j)) (v j)
  stop : J = s ∨ v J ≤ 2

/-- `x ↦ x L_r(x)^k` is monotone. -/
lemma mul_iterLog_pow_mono (r k : ℕ) {x y : ℕ} (h : x ≤ y) :
    x * iterLog r x ^ k ≤ y * iterLog r y ^ k :=
  Nat.mul_le_mul h (Nat.pow_le_pow_left (iterLog_mono r h) k)

/-- The logarithmic term of a child, charged to its parent: `2 q L_r(q)² ≤ v + 16`. -/
lemma child_term_le {r v w : ℕ} (hr : 1 ≤ r) (hw : w ≤ childSize (iterLog r v) v) :
    2 * (w * iterLog r w ^ 2) ≤ v + 16 := by
  have hmono := mul_iterLog_pow_mono r 2 hw
  rcases le_or_gt (iterLog r v ^ 4) v with h | h
  · have := child_log_charge hr h; omega
  · obtain ⟨hq, h8⟩ := child_log_charge_small hr h
    rw [hq] at hmono
    omega

/-- The cubic base term, charged to its parent with remaining parameter one. -/
lemma base_term_le {v w : ℕ} (hw : w ≤ childSize (iterLog 1 v) v) :
    w * iterLog 1 w ^ 3 ≤ v + 16 := by
  have hmono := mul_iterLog_pow_mono 1 3 hw
  rcases le_or_gt (iterLog 1 v ^ 4) v with h | h
  · have := base_cubic_charge h; omega
  · have hq : childSize (iterLog 1 v) v = 2 := (child_log_charge_small le_rfl h).1
    rw [hq, iterLog_at_two le_rfl] at hmono
    omega

/-- Small graphs have constant cubic term. -/
lemma small_base_term {w : ℕ} (hw : w ≤ 2) : w * iterLog 1 w ^ 3 ≤ 16 := by
  have := mul_iterLog_pow_mono 1 3 hw
  rw [iterLog_at_two le_rfl] at this
  omega

/-- **The chain work bound (30).** -/
theorem chain_work {n s C M : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hdepth : iterLog s n = 2)
    (ch : Chain n s) :
    ∑ j ∈ range ch.J, (M + ch.v j * (C * (s + 1 + iterLog (s - j + 1) (ch.v j))) ^ 2) +
        (M + ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3) ≤
      (s + 1) * M + (52 * C ^ 2 + 17) * n * (s + 1) ^ 2 := by
  obtain ⟨J, v, v0, hJ, big, step, stop⟩ := ch
  simp only
  -- vertex counts shrink by `2/3` and sum to at most `3n`
  have hshrink : ∀ j < J, 3 * v (j + 1) ≤ 2 * v j := by
    intro j hj
    have h1 := step j hj
    have h2 := child_le_two_thirds (x := iterLog (s - j) (v j)) (iterLog_two_le (by omega) _)
      (big j hj)
    omega
  have hsum : ∑ j ∈ range J, v j ≤ 3 * n := by
    -- extend the shrinking sequence beyond `J` by zero
    let w : ℕ → ℕ := fun j => if j < J then v j else 0
    have hw : ∀ j, 3 * w (j + 1) ≤ 2 * w j := by
      intro j
      simp only [w]
      by_cases h : j + 1 < J
      · rw [ite_eq_left h, ite_eq_left (by omega)]; exact hshrink j (by omega)
      · rw [ite_eq_right h]; omega
    have := chain_sum_le w hw J
    have heq : ∑ j ∈ range J, w j = ∑ j ∈ range J, v j :=
      sum_congr rfl fun j hj => by simp [w, mem_range.1 hj]
    rw [heq] at this
    have hw0 : w 0 ≤ n := by simp only [w]; split_ifs <;> omega
    omega
  -- the logarithmic terms
  have hlog : ∑ j ∈ range J, v j * iterLog (s - j + 1) (v j) ^ 2 ≤ 4 * n + (3 * n + 16 * s) := by
    rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
    · subst hJ0; simp
    obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    rw [sum_range_succ']
    -- root: `L_{s+1}(n) = 2`
    have hroot : v 0 * iterLog (s - 0 + 1) (v 0) ^ 2 = 4 * n := by
      rw [v0, Nat.sub_zero, iterLog_succ, hdepth]
      have : Nat.clog 2 2 = 1 := by decide
      rw [this]; norm_num; ring
    -- children: `2 v_{j+1} L_{s-j}(v_{j+1})² ≤ v_j + 16`
    have hchild : ∀ j ∈ range J', 2 * (v (j + 1) * iterLog (s - (j + 1) + 1) (v (j + 1)) ^ 2) ≤
        v j + 16 := by
      intro j hj
      rw [mem_range] at hj
      have he : s - (j + 1) + 1 = s - j := by omega
      rw [he]
      exact child_term_le (by omega) (step j (by omega))
    have h2 : 2 * ∑ j ∈ range J', v (j + 1) * iterLog (s - (j + 1) + 1) (v (j + 1)) ^ 2 ≤
        ∑ j ∈ range J', (v j + 16) := by
      rw [mul_sum]; exact sum_le_sum hchild
    have h3 : ∑ j ∈ range J', (v j + 16) ≤ 3 * n + 16 * s := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
      have : ∑ j ∈ range J', v j ≤ ∑ j ∈ range (J' + 1), v j :=
        sum_le_sum_of_subset (range_mono (Nat.le_succ J'))
      have : J' ≤ s := by omega
      nlinarith
    omega
  -- the base term
  have hbase : v J * iterLog 1 (v J) ^ 3 ≤ n + 16 := by
    rcases stop with hJs | hsmall
    · obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
      have hst := step J' (by omega)
      have hpar : s - J' = 1 := by omega
      rw [hpar] at hst
      rw [hJ']
      have := base_term_le hst
      -- `v_{J'} ≤ n`
      have hvle : ∀ j ≤ J', v j ≤ n := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ih =>
          have := hshrink j (by omega)
          have := ih (by omega)
          omega
      have := hvle J' le_rfl
      omega
    · have := small_base_term hsmall; omega
  -- assemble
  have hK : ∀ j ∈ range J, v j * (C * (s + 1 + iterLog (s - j + 1) (v j))) ^ 2 ≤
      2 * C ^ 2 * (v j * (s + 1) ^ 2) + 2 * C ^ 2 * (v j * iterLog (s - j + 1) (v j) ^ 2) := by
    intro j _
    have : (C * (s + 1 + iterLog (s - j + 1) (v j))) ^ 2 ≤
        2 * C ^ 2 * (s + 1) ^ 2 + 2 * C ^ 2 * iterLog (s - j + 1) (v j) ^ 2 := by
      have := two_mul_le_add_sq (s + 1) (iterLog (s - j + 1) (v j))
      nlinarith
    nlinarith
  have hA := sum_le_sum hK
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul] at hA
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have hs1 : (s + 1) ^ 2 ≥ 1 := Nat.one_le_pow _ _ (by omega)
  have hJM : J * M + M ≤ (s + 1) * M := by nlinarith
  have hB : 2 * C ^ 2 * ((∑ j ∈ range J, v j) * (s + 1) ^ 2) ≤ 6 * C ^ 2 * n * (s + 1) ^ 2 := by
    have := Nat.mul_le_mul_right ((s + 1) ^ 2) hsum
    nlinarith
  have hC : 2 * C ^ 2 * (4 * n + (3 * n + 16 * s)) ≤ 46 * C ^ 2 * n * (s + 1) ^ 2 := by
    have h1 : s ≤ n * (s + 1) ^ 2 := by nlinarith
    have h2 : n ≤ n * (s + 1) ^ 2 := Nat.le_mul_of_pos_right n (by positivity)
    have : 4 * n + (3 * n + 16 * s) ≤ 23 * (n * (s + 1) ^ 2) := by omega
    calc 2 * C ^ 2 * (4 * n + (3 * n + 16 * s)) ≤ 2 * C ^ 2 * (23 * (n * (s + 1) ^ 2)) :=
          Nat.mul_le_mul_left _ this
      _ = 46 * C ^ 2 * n * (s + 1) ^ 2 := by ring
  have hD : n + 16 ≤ 17 * n * (s + 1) ^ 2 := by nlinarith
  have hlog2 := Nat.mul_le_mul_left (2 * C ^ 2) hlog
  nlinarith

end ExactMinCut.Section10

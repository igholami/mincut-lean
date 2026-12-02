import Mathlib
import ExactMinCut.Section10.ChainWork
import ExactMinCut.Section10.Numerics
import ExactMinCut.Foundations.IteratedLog

/-!
# Running-time accounting for Theorems 1.1 and 1.2 (abstract expected operation counts)

Paper reference: §1 (Theorems 1.1 and 1.2), §2.5, §10.1, §10.3 (bound (30)), §10.4 ((31), (32)).

This file composes **per-component cost bounds** into the paper's two running-time statements:

* Theorem 1.1: `O_h(m + n L_h(n))` for every fixed depth `h`;
* Theorem 1.2: worst-case (capped) work `O(1000^{s(n)}((s(n)+1)m + n(s(n)+1)²)) ⊆ O((m+n)2^{O(log* n)})`.

It is **accounting only**: the cost of each component enters as an explicit hypothesis named after
the component it stands for, and the theorems prove that these bounds compose to the paper's
totals. It does not prove that one machine program realises the whole algorithm.

## Component hypotheses and their status

| hypothesis | component (paper) | status in this repository |
| --- | --- | --- |
| `hRounded` | one recursive call outside its child: rounded §8–9 construction, `O(m + vK²)` | **not** verified at this bound. The verified machine process (`Section09.ProcessProgramUF.procUF_run`) costs `O(bits + #events·K log n + K(m+n))`, with union-find without path compression and schedule tables partly as inputs |
| `hBase` | Section 6 base distribution, `O(m + v L₁(v)³)` | **not** verified on the machine (Section 6 is proved mathematically; MA ordering and the Matula step are verified only in `O(n² + nm)`) |
| `hOracle` | Theorem 5.1 linear oracle, `O(m + n)` | **partly**: the capped sampling pass is verified in `≤ 9060(m+n) + 8` (`Section05.capPass_cost`); candidate selection/evaluation are verified only in polynomial time |
| `hTrial` | linearity of expectation along the unique recursive chain | paper §10.3 ("expected local bounds hold uniformly conditional on every quotient history") |
| `hSetup` | initial nontrivial cut, iterate table, `O(m + n)` | not verified on the machine |
| `hTotal` | `B` independent trials plus setup | linearity of expectation |

## Main results

* `chain_work_fixed`: the fixed-depth analogue of (30) (§10.1): along a depth-`h` chain with
  `K = C·L_{r+1}(v)`, `∑ (M + vK²) + (M + v L₁(v)³) ≤ (h+1)M + C²(n L_{h+1}(n)² + 2n + 8h) + n + 16`.
* `theorem_1_1_work`: Theorem 1.1's bound `≤ T(c_L((h+1)m + (3C²+1) n L_h(n) + 8hC² + 16) + c_O(m+n))
  + c_S(m+n)` for a fixed number `T` of trials, hence `O_h(m + n L_h(n))` (`theorem_1_1_bigO`).
* `trial_work_uniform`: one uniform trial costs `≤ C₁((s+1)m + n(s+1)²)` — (30) with components.
* `cap_abort`: Markov — a cap at six times the expected-work bound aborts with probability `≤ 1/6`.
* `theorem_1_2_work`: the capped worst-case work `6·(c_S(m+n) + B·C₁((s+1)m + n(s+1)²))` with
  `s = s(n)` is `≤ Cabs·(m+n)·2^{12·log* n}`, i.e. `O((m+n)2^{O(log* n)})`.
-/

namespace ExactMinCut.Section10

open Finset

/-! ### Facts about recursive chains (shared by both depth regimes) -/

section ChainFacts

variable {n s : ℕ}

lemma Chain.shrink (ch : Chain n s) : ∀ j < ch.J, 3 * ch.v (j + 1) ≤ 2 * ch.v j := by
  intro j hj
  have hJ := ch.hJ
  have h1 := ch.step j hj
  have h2 := child_le_two_thirds (x := iterLog (s - j) (ch.v j)) (iterLog_two_le (by omega) _)
    (ch.big j hj)
  omega

lemma Chain.vsum_le (ch : Chain n s) : ∑ j ∈ range ch.J, ch.v j ≤ 3 * n := by
  let w : ℕ → ℕ := fun j => if j < ch.J then ch.v j else 0
  have hw : ∀ j, 3 * w (j + 1) ≤ 2 * w j := by
    intro j
    simp only [w]
    by_cases h : j + 1 < ch.J
    · rw [ite_eq_left h, ite_eq_left (by omega)]; exact ch.shrink j (by omega)
    · rw [ite_eq_right h]; omega
  have := chain_sum_le w hw ch.J
  have heq : ∑ j ∈ range ch.J, w j = ∑ j ∈ range ch.J, ch.v j :=
    sum_congr rfl fun j hj => by simp [w, mem_range.1 hj]
  rw [heq] at this
  have hw0 : w 0 ≤ n := by
    have h0 := ch.v0
    simp only [w]; split_ifs <;> omega
  omega

lemma Chain.v_le (ch : Chain n s) : ∀ j ≤ ch.J, ch.v j ≤ n := by
  intro j hj
  induction j with
  | zero => rw [ch.v0]
  | succ j ih =>
    have := ch.shrink j (by omega)
    have := ih (by omega)
    omega

/-- The cubic base term is at most `n + 16`. -/
lemma Chain.base_le (ch : Chain n s) (hs : 1 ≤ s) :
    ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 ≤ n + 16 := by
  rcases ch.stop with hJs | hsmall
  · obtain ⟨J', hJ'⟩ : ∃ J', ch.J = J' + 1 := ⟨ch.J - 1, by omega⟩
    have hst := ch.step J' (by omega)
    have hpar : s - J' = 1 := by omega
    rw [hpar] at hst
    rw [hJ']
    have := base_term_le hst
    have := ch.v_le J' (by omega)
    omega
  · have := small_base_term hsmall; omega

end ChainFacts

/-! ### Fixed depth (§10.1, Theorem 1.1) -/

/-- **Fixed-depth chain work.** Along a depth-`h` chain with forest count `K_j = C·L_{h−j+1}(v_j)`,
the outer work and the base sum to `(h+1)M + C²(n L_{h+1}(n)² + 2n + 8h) + n + 16`. -/
theorem chain_work_fixed {n h C M : ℕ} (hh : 1 ≤ h) (ch : Chain n h) :
    ∑ j ∈ range ch.J, (M + ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2) +
        (M + ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3) ≤
      (h + 1) * M + C ^ 2 * (n * iterLog (h + 1) n ^ 2 + 2 * n + 8 * h) + n + 16 := by
  have hsum := ch.vsum_le
  have hbase := ch.base_le hh
  have hJ := ch.hJ
  -- the logarithmic terms: `2 ∑ v_j L_{h-j+1}(v_j)² ≤ 2 n L_{h+1}(n)² + 3n + 16h`
  have hlog : 2 * ∑ j ∈ range ch.J, ch.v j * iterLog (h - j + 1) (ch.v j) ^ 2 ≤
      2 * (n * iterLog (h + 1) n ^ 2) + (3 * n + 16 * h) := by
    obtain ⟨J, v, v0, hJ', big, step, stop⟩ := ch
    simp only at hsum hJ ⊢
    rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
    · subst hJ0; simp
    obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    rw [sum_range_succ']
    have hroot : v 0 * iterLog (h - 0 + 1) (v 0) ^ 2 = n * iterLog (h + 1) n ^ 2 := by
      rw [v0, Nat.sub_zero]
    have hchild : ∀ j ∈ range J', 2 * (v (j + 1) * iterLog (h - (j + 1) + 1) (v (j + 1)) ^ 2) ≤
        v j + 16 := by
      intro j hj
      rw [mem_range] at hj
      have he : h - (j + 1) + 1 = h - j := by omega
      rw [he]
      exact child_term_le (by omega) (step j (by omega))
    have h2 : 2 * ∑ j ∈ range J', v (j + 1) * iterLog (h - (j + 1) + 1) (v (j + 1)) ^ 2 ≤
        ∑ j ∈ range J', (v j + 16) := by
      rw [mul_sum]; exact sum_le_sum hchild
    have h3 : ∑ j ∈ range J', (v j + 16) ≤ 3 * n + 16 * h := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
      have : ∑ j ∈ range J', v j ≤ ∑ j ∈ range (J' + 1), v j :=
        sum_le_sum_of_subset (range_mono (Nat.le_succ J'))
      have : J' ≤ h := by omega
      nlinarith
    rw [hroot]
    omega
  have hK : ∀ j ∈ range ch.J, ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2 =
      C ^ 2 * (ch.v j * iterLog (h - j + 1) (ch.v j) ^ 2) := by
    intro j _; ring
  rw [sum_add_distrib, sum_congr rfl hK, ← mul_sum, sum_const, card_range, smul_eq_mul]
  have hJM : ch.J * M + M ≤ (h + 1) * M := by nlinarith
  have hlog' : ∑ j ∈ range ch.J, ch.v j * iterLog (h - j + 1) (ch.v j) ^ 2 ≤
      n * iterLog (h + 1) n ^ 2 + 2 * n + 8 * h := by omega
  have := Nat.mul_le_mul_left (C ^ 2) hlog'
  omega

/-- Absorption (§10.1): with `L_{h+1}(n)² ≤ 2 L_h(n)` and `L_h(n) ≥ 2`, the fixed-depth chain bound
is `≤ (h+1)M + (3C²+1) n L_h(n) + 8hC² + 16`. -/
theorem chain_work_fixed_absorbed {n h C M : ℕ} (hh : 1 ≤ h) (ch : Chain n h) :
    ∑ j ∈ range ch.J, (M + ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2) +
        (M + ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3) ≤
      (h + 1) * M + (3 * C ^ 2 + 1) * (n * iterLog h n) + 8 * h * C ^ 2 + 16 := by
  have h1 := chain_work_fixed (C := C) (M := M) hh ch
  have hsq : iterLog (h + 1) n ^ 2 ≤ 2 * iterLog h n := iterLog_succ_sq_le hh n
  have hL2 : 2 ≤ iterLog h n := iterLog_two_le hh n
  have ha : n * iterLog (h + 1) n ^ 2 + 2 * n + 8 * h ≤ 3 * (n * iterLog h n) + 8 * h := by
    have := Nat.mul_le_mul_left n hsq
    have := Nat.mul_le_mul_left n hL2
    nlinarith
  have hb : n ≤ n * iterLog h n := Nat.le_mul_of_pos_right n (by omega)
  have := Nat.mul_le_mul_left (C ^ 2) ha
  nlinarith

/-- **Theorem 1.1, work composition.** Suppose that along a depth-`h` chain:
* `hRounded`: call `j` (rounded §8–9 construction) costs `≤ c_L(m + v_j K_j²)` with
  `K_j = C·L_{h−j+1}(v_j)`;
* `hBase`: the Section 6 base costs `≤ c_L(m + v_J L₁(v_J)³)`;
* `hOracle`: the Theorem 5.1 oracle costs `≤ c_O(m+n)`;
* `hTrial`: a trial costs at most the sum of these;
* `hSetup`, `hTotal`: `T` trials plus setup `≤ c_S(m+n)`.

Then the total is `≤ T(c_L((h+1)m + (3C²+1) n L_h(n) + 8hC² + 16) + c_O(m+n)) + c_S(m+n)`. -/
theorem theorem_1_1_work {n m h C T : ℕ} (hh : 1 ≤ h) (ch : Chain n h) {cL cO cS : ℝ}
    (hcL : 0 ≤ cL) (outer : ℕ → ℝ) (base oracle trial setup total : ℝ)
    (hRounded : ∀ j < ch.J,
      outer j ≤ cL * ((m : ℝ) + ((ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2 : ℕ) : ℝ)))
    (hBase : base ≤ cL * ((m : ℝ) + ((ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 : ℕ) : ℝ)))
    (hOracle : oracle ≤ cO * ((m : ℝ) + n))
    (hTrial : trial ≤ ∑ j ∈ range ch.J, outer j + base + oracle)
    (hSetup : setup ≤ cS * ((m : ℝ) + n))
    (hTotal : total ≤ T * trial + setup) :
    total ≤ T * (cL * (((h + 1) * m + (3 * C ^ 2 + 1) * (n * iterLog h n) + 8 * h * C ^ 2 + 16 : ℕ)
      : ℝ) + cO * ((m : ℝ) + n)) + cS * ((m : ℝ) + n) := by
  have hchain := chain_work_fixed_absorbed (C := C) (M := m) hh ch
  have h1 : ∑ j ∈ range ch.J, outer j ≤
      ∑ j ∈ range ch.J, cL * ((m : ℝ) + ((ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2 : ℕ) : ℝ)) :=
    sum_le_sum fun j hj => hRounded j (mem_range.1 hj)
  rw [← mul_sum] at h1
  have hcast : (∑ j ∈ range ch.J, ((m : ℝ) + ((ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2 : ℕ)
      : ℝ))) + ((m : ℝ) + ((ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 : ℕ) : ℝ)) =
      ((∑ j ∈ range ch.J, (m + ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2) +
        (m + ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3) : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_sum]
  have hle : ((∑ j ∈ range ch.J, (m + ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2) +
        (m + ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3) : ℕ) : ℝ) ≤
      (((h + 1) * m + (3 * C ^ 2 + 1) * (n * iterLog h n) + 8 * h * C ^ 2 + 16 : ℕ) : ℝ) := by
    exact_mod_cast hchain
  have htrial : trial ≤ cL * (((h + 1) * m + (3 * C ^ 2 + 1) * (n * iterLog h n) +
      8 * h * C ^ 2 + 16 : ℕ) : ℝ) + cO * ((m : ℝ) + n) := by
    have := mul_le_mul_of_nonneg_left hle hcL
    rw [← hcast, mul_add] at this
    linarith
  have hT : (T : ℝ) * trial ≤ T * (cL * (((h + 1) * m + (3 * C ^ 2 + 1) * (n * iterLog h n) +
      8 * h * C ^ 2 + 16 : ℕ) : ℝ) + cO * ((m : ℝ) + n)) :=
    mul_le_mul_of_nonneg_left htrial (by positivity)
  linarith

/-- Real-number absorption used for `theorem_1_1_bigO`. -/
lemma bigO_real {T cL cO cS A B D m n L total : ℝ} (hT : 0 ≤ T) (hcL : 0 ≤ cL) (hcO : 0 ≤ cO)
    (hcS : 0 ≤ cS) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hm : 0 ≤ m) (hn : 1 ≤ n)
    (hL : 2 ≤ L)
    (hw : total ≤ T * (cL * (A * m + B * (n * L) + D) + cO * (m + n)) + cS * (m + n)) :
    total ≤ (T * (cL * (A + B + D) + 2 * cO) + 2 * cS) * (m + n * L) := by
  have hnL : n ≤ n * L := by nlinarith
  set X := m + n * L with hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hmn : m + n ≤ X := by linarith
  have e1 : A * m ≤ A * X := mul_le_mul_of_nonneg_left (by nlinarith) hA
  have e2 : B * (n * L) ≤ B * X := mul_le_mul_of_nonneg_left (by linarith) hB
  have e3 : D ≤ D * X := le_mul_of_one_le_right hD hX1
  have hin : A * m + B * (n * L) + D ≤ (A + B + D) * X := by
    have : (A + B + D) * X = A * X + B * X + D * X := by ring
    linarith
  have h1 : cL * (A * m + B * (n * L) + D) ≤ cL * ((A + B + D) * X) :=
    mul_le_mul_of_nonneg_left hin hcL
  have hO1 : cO * (m + n) ≤ cO * X := mul_le_mul_of_nonneg_left hmn hcO
  have hO2 : 0 ≤ cO * X := mul_nonneg hcO hX0
  have hS1 : cS * (m + n) ≤ cS * X := mul_le_mul_of_nonneg_left hmn hcS
  have hS2 : 0 ≤ cS * X := mul_nonneg hcS hX0
  have h2 : T * (cL * (A * m + B * (n * L) + D) + cO * (m + n)) ≤
      T * (cL * ((A + B + D) * X) + 2 * (cO * X)) :=
    mul_le_mul_of_nonneg_left (by linarith) hT
  have : (T * (cL * (A + B + D) + 2 * cO) + 2 * cS) * X =
      T * (cL * ((A + B + D) * X) + 2 * (cO * X)) + 2 * (cS * X) := by ring
  linarith

/-- **Theorem 1.1, `O_h(m + n L_h(n))` form.** With `n ≥ 1` and nonnegative constants, the total of
`theorem_1_1_work` is at most `Ch·(m + n L_h(n))` for a constant `Ch` depending only on `h`, `C`,
`T` and the component constants. -/
theorem theorem_1_1_bigO {n m h C T : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) (ch : Chain n h)
    {cL cO cS : ℝ} (hcL : 0 ≤ cL) (hcO : 0 ≤ cO) (hcS : 0 ≤ cS)
    (outer : ℕ → ℝ) (base oracle trial setup total : ℝ)
    (hRounded : ∀ j < ch.J,
      outer j ≤ cL * ((m : ℝ) + ((ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2 : ℕ) : ℝ)))
    (hBase : base ≤ cL * ((m : ℝ) + ((ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 : ℕ) : ℝ)))
    (hOracle : oracle ≤ cO * ((m : ℝ) + n))
    (hTrial : trial ≤ ∑ j ∈ range ch.J, outer j + base + oracle)
    (hSetup : setup ≤ cS * ((m : ℝ) + n))
    (hTotal : total ≤ T * trial + setup) :
    total ≤ (T * (cL * ((h + 1) + (3 * C ^ 2 + 1) + (8 * h * C ^ 2 + 16)) + 2 * cO) + 2 * cS) *
      ((m : ℝ) + n * iterLog h n) := by
  have hw := theorem_1_1_work hh ch hcL outer base oracle trial setup total hRounded hBase hOracle
    hTrial hSetup hTotal
  have hcast : (((h + 1) * m + (3 * C ^ 2 + 1) * (n * iterLog h n) + 8 * h * C ^ 2 + 16 : ℕ) : ℝ)
      = ((h : ℝ) + 1) * m + (3 * (C : ℝ) ^ 2 + 1) * (n * (iterLog h n : ℝ)) +
        (8 * (h : ℝ) * C ^ 2 + 16) := by
    push_cast; ring
  rw [hcast] at hw
  exact bigO_real (Nat.cast_nonneg T) hcL hcO hcS (by positivity) (by positivity) (by positivity)
    (Nat.cast_nonneg m) (by exact_mod_cast hn) (by exact_mod_cast iterLog_two_le hh n) hw

/-! ### Uniform depth (§10.2–10.4, Theorem 1.2) -/

/-- **One uniform trial (30), from component bounds.** With `s` the depth (`L_s(n) = 2`), forest
counts `K_j = C(s + 1 + L_{s−j+1}(v_j))` (27), and the component hypotheses as in
`theorem_1_1_work`, a trial costs `≤ (c_L(52C²+17) + c_O)((s+1)m + n(s+1)²)`. -/
theorem trial_work_uniform {n m s C : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hdepth : iterLog s n = 2)
    (ch : Chain n s) {cL cO : ℝ} (hcL : 0 ≤ cL) (hcO : 0 ≤ cO)
    (outer : ℕ → ℝ) (base oracle trial : ℝ)
    (hRounded : ∀ j < ch.J, outer j ≤
      cL * ((m : ℝ) + ((ch.v j * (C * (s + 1 + iterLog (s - j + 1) (ch.v j))) ^ 2 : ℕ) : ℝ)))
    (hBase : base ≤ cL * ((m : ℝ) + ((ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 : ℕ) : ℝ)))
    (hOracle : oracle ≤ cO * ((m : ℝ) + n))
    (hTrial : trial ≤ ∑ j ∈ range ch.J, outer j + base + oracle) :
    trial ≤ (cL * (52 * C ^ 2 + 17) + cO) * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2) := by
  have hchain := chain_work (C := C) (M := m) hn hs hdepth ch
  have h1 : ∑ j ∈ range ch.J, outer j ≤ ∑ j ∈ range ch.J,
      cL * ((m : ℝ) + ((ch.v j * (C * (s + 1 + iterLog (s - j + 1) (ch.v j))) ^ 2 : ℕ) : ℝ)) :=
    sum_le_sum fun j hj => hRounded j (mem_range.1 hj)
  rw [← mul_sum] at h1
  have hcast : (∑ j ∈ range ch.J, ((m : ℝ) +
      ((ch.v j * (C * (s + 1 + iterLog (s - j + 1) (ch.v j))) ^ 2 : ℕ) : ℝ))) +
      ((m : ℝ) + ((ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 : ℕ) : ℝ)) =
      ((∑ j ∈ range ch.J, (m + ch.v j * (C * (s + 1 + iterLog (s - j + 1) (ch.v j))) ^ 2) +
        (m + ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3) : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_sum]
  have hle : ((∑ j ∈ range ch.J, (m + ch.v j * (C * (s + 1 + iterLog (s - j + 1) (ch.v j))) ^ 2) +
        (m + ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3) : ℕ) : ℝ) ≤
      (((s + 1) * m + (52 * C ^ 2 + 17) * n * (s + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hchain
  have hcast2 : (((s + 1) * m + (52 * C ^ 2 + 17) * n * (s + 1) ^ 2 : ℕ) : ℝ) =
      ((s : ℝ) + 1) * m + (52 * (C : ℝ) ^ 2 + 17) * (n * ((s : ℝ) + 1) ^ 2) := by
    push_cast; ring
  rw [hcast2] at hle
  have hA : (1 : ℝ) ≤ 52 * (C : ℝ) ^ 2 + 17 := by nlinarith [sq_nonneg (C : ℝ)]
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set Y : ℝ := ((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2 with hY
  have hsq : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by nlinarith
  have hmY : (m : ℝ) + n ≤ Y := by nlinarith
  have hL : ((s : ℝ) + 1) * m + (52 * (C : ℝ) ^ 2 + 17) * (n * ((s : ℝ) + 1) ^ 2) ≤
      (52 * C ^ 2 + 17) * Y := by
    have : ((s : ℝ) + 1) * m ≤ (52 * C ^ 2 + 17) * (((s : ℝ) + 1) * m) := by
      have : (0 : ℝ) ≤ ((s : ℝ) + 1) * m := by positivity
      nlinarith
    nlinarith
  have hlc := mul_le_mul_of_nonneg_left hle hcL
  rw [← hcast, mul_add] at hlc
  have hlc2 := mul_le_mul_of_nonneg_left hL hcL
  have hO : cO * ((m : ℝ) + n) ≤ cO * Y := mul_le_mul_of_nonneg_left hmY hcO
  have : (cL * (52 * C ^ 2 + 17) + cO) * Y = cL * ((52 * C ^ 2 + 17) * Y) + cO * Y := by ring
  linarith

/-- **The work cap (§10.4), Markov.** If the total work `X ≥ 0` has expectation at most `W`, a cap
at `6W` is reached with probability at most `1/6`. -/
theorem cap_abort {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (X : Ω → ENNReal) (hX : AEMeasurable X μ) {W : ENNReal} (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hE : ∫⁻ ω, X ω ∂μ ≤ W) : μ {ω | 6 * W ≤ X ω} ≤ 1 / 6 := by
  have hM := MeasureTheory.mul_meas_ge_le_lintegral₀ hX (6 * W)
  have h1 : (μ {ω | 6 * W ≤ X ω} * 6) * W ≤ 1 * W := by
    calc (μ {ω | 6 * W ≤ X ω} * 6) * W = 6 * W * μ {ω | 6 * W ≤ X ω} := by ring
      _ ≤ ∫⁻ ω, X ω ∂μ := hM
      _ ≤ W := hE
      _ = 1 * W := (one_mul W).symm
  have h2 : μ {ω | 6 * W ≤ X ω} * 6 ≤ 1 := (ENNReal.mul_le_mul_iff_left hW0 hWt).mp h1
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  exact h2

/-- `(s+1)² ≤ 4^s` for `s ≥ 1`. -/
lemma succ_sq_le_four_pow {s : ℕ} (hs : 1 ≤ s) : (s + 1) ^ 2 ≤ 4 ^ s := by
  induction s with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have := ih hk
      have : (k + 1 + 1) ^ 2 ≤ 4 * (k + 1) ^ 2 := by nlinarith
      calc (k + 1 + 1) ^ 2 ≤ 4 * (k + 1) ^ 2 := this
        _ ≤ 4 * 4 ^ k := by omega
        _ = 4 ^ (k + 1) := by ring

/-- `1000^s ((s+1)m + n(s+1)²) ≤ 2^{12 s}(m+n)` for `s ≥ 1`. -/
lemma trials_poly_le {s m n : ℕ} (hs : 1 ≤ s) :
    1000 ^ s * ((s + 1) * m + n * (s + 1) ^ 2) ≤ 2 ^ (12 * s) * (m + n) := by
  have h4 := succ_sq_le_four_pow hs
  have h1 : s + 1 ≤ (s + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hA : (s + 1) * m + n * (s + 1) ^ 2 ≤ 4 ^ s * (m + n) := by
    have : (s + 1) * m ≤ 4 ^ s * m := Nat.mul_le_mul_right m (le_trans h1 h4)
    have : n * (s + 1) ^ 2 ≤ n * 4 ^ s := Nat.mul_le_mul_left n h4
    nlinarith
  have hB : 1000 ^ s ≤ 1024 ^ s := Nat.pow_le_pow_left (by norm_num) s
  have hpow : 1024 ^ s * 4 ^ s = 2 ^ (12 * s) := by
    rw [← mul_pow, pow_mul]; norm_num
  calc 1000 ^ s * ((s + 1) * m + n * (s + 1) ^ 2) ≤ 1024 ^ s * (4 ^ s * (m + n)) :=
        Nat.mul_le_mul hB hA
    _ = 2 ^ (12 * s) * (m + n) := by rw [← mul_assoc, hpow]

/-- **Theorem 1.2, work composition (32).** Let `s = s(n)` be the depth (26). Suppose one trial has
expected work `≤ C₁((s+1)m + n(s+1)²)` (`hTrial`, e.g. from `trial_work_uniform`), the setup costs
`≤ c_S(m+n)` (`hSetup`), and the expected total of `B = 4000·1000^s` independent trials plus setup
is at most the sum (`hTotal`, linearity of expectation). Put the cap at six times this bound. Then:
* the expected total is `≤ W := c_S(m+n) + B·C₁((s+1)m + n(s+1)²)`;
* the capped worst-case work `6W` is at most `(6c_S + 24000·2^{12}·C₁)(m+n)·2^{12·log* n}`,
  i.e. `O((m+n)2^{O(log* n)})`.

The abort probability of the cap is bounded by `cap_abort`. -/
theorem theorem_1_2_work {n m : ℕ} (hn : 1 ≤ n) {C₁ cS : ℝ} (hC₁ : 0 ≤ C₁) (hcS : 0 ≤ cS)
    (trial setup total : ℝ)
    (hTrial : trial ≤ C₁ * (((depth n : ℝ) + 1) * m + n * ((depth n : ℝ) + 1) ^ 2))
    (hSetup : setup ≤ cS * ((m : ℝ) + n))
    (hTotal : total ≤ (4000 * 1000 ^ depth n : ℕ) * trial + setup) :
    total ≤ cS * ((m : ℝ) + n) + (4000 * 1000 ^ depth n : ℕ) *
        (C₁ * (((depth n : ℝ) + 1) * m + n * ((depth n : ℝ) + 1) ^ 2)) ∧
      6 * (cS * ((m : ℝ) + n) + (4000 * 1000 ^ depth n : ℕ) *
        (C₁ * (((depth n : ℝ) + 1) * m + n * ((depth n : ℝ) + 1) ^ 2))) ≤
      (6 * cS + 24000 * 2 ^ 12 * C₁) * ((m : ℝ) + n) * 2 ^ (12 * logStar n) := by
  set s := depth n with hsdef
  have hs : 1 ≤ s := one_le_depth n
  have hslog : s ≤ logStar n + 1 := depth_le_logStar_add_one n
  have hB0 : (0 : ℝ) ≤ ((4000 * 1000 ^ s : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hTrial hB0
    linarith
  · -- the trial term
    have hpoly := trials_poly_le (m := m) (n := n) hs
    have hpolyR : (1000 : ℝ) ^ s * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2) ≤
        2 ^ (12 * s) * ((m : ℝ) + n) := by exact_mod_cast hpoly
    have hexp : (2 : ℝ) ^ (12 * s) ≤ 2 ^ 12 * 2 ^ (12 * logStar n) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hmn : (0 : ℝ) ≤ (m : ℝ) + n := by positivity
    have hP : (0 : ℝ) ≤ 2 ^ (12 * logStar n) := by positivity
    have hP1 : (1 : ℝ) ≤ 2 ^ (12 * logStar n) := one_le_pow₀ (by norm_num)
    have hBcast : ((4000 * 1000 ^ s : ℕ) : ℝ) = 4000 * (1000 : ℝ) ^ s := by push_cast; ring
    rw [hBcast]
    have hT : 4000 * (1000 : ℝ) ^ s * (C₁ * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2)) ≤
        4000 * C₁ * (2 ^ 12 * 2 ^ (12 * logStar n) * ((m : ℝ) + n)) := by
      have e1 : 4000 * (1000 : ℝ) ^ s * (C₁ * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2)) =
          4000 * C₁ * ((1000 : ℝ) ^ s * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2)) := by ring
      rw [e1]
      have h4C : (0 : ℝ) ≤ 4000 * C₁ := by positivity
      apply mul_le_mul_of_nonneg_left _ h4C
      calc (1000 : ℝ) ^ s * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2)
          ≤ 2 ^ (12 * s) * ((m : ℝ) + n) := hpolyR
        _ ≤ 2 ^ 12 * 2 ^ (12 * logStar n) * ((m : ℝ) + n) :=
          mul_le_mul_of_nonneg_right hexp hmn
    have hS : cS * ((m : ℝ) + n) ≤ cS * ((m : ℝ) + n) * 2 ^ (12 * logStar n) := by
      have : (0 : ℝ) ≤ cS * ((m : ℝ) + n) := by positivity
      nlinarith
    have hfin : (6 * cS + 24000 * 2 ^ 12 * C₁) * ((m : ℝ) + n) * 2 ^ (12 * logStar n) =
        6 * (cS * ((m : ℝ) + n) * 2 ^ (12 * logStar n)) +
          6 * (4000 * C₁ * (2 ^ 12 * 2 ^ (12 * logStar n) * ((m : ℝ) + n))) := by ring
    rw [hfin]
    linarith

end ExactMinCut.Section10

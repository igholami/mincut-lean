import Mathlib

/-!
# Truncated iterated logarithms

Paper reference: Section 1 (definition of `L_j`, `log* n`), Section 10.2 (definition (26) of the
depth `s(n)` and the claim "this depth differs from `log* n` by an absolute additive constant").

For a natural argument `x ≥ 2`:

  `L₁(x) = max{2, ⌈log₂ x⌉}`,  `L_{j+1}(x) = max{2, ⌈log₂ L_j(x)⌉}`.

We set `iterLog 0 x = x`, so that `iterLog (j+1) x = max 2 (Nat.clog 2 (iterLog j x))` covers both
displayed equations uniformly; the paper only uses indices `j ≥ 1`.

Main results:
* `iterLog_two_le`: `2 ≤ L_j(x)` for `j ≥ 1`.
* `iterLog_mono`: each `L_j` is monotone in its argument (used in §10.1 and §10.3).
* `iterLog_succ_le`: `L_{j+1}(x) ≤ L_j(x)` for `j ≥ 1`.
* `iterLog_succ_sq_le`: `L_{j+1}(x)² ≤ 2 L_j(x)` for `j ≥ 1` (the absorption "`L_{h+1}(n)²` is
  `O(L_h(n))`" used to deduce Theorem 1.1 from Theorem 10.1, with explicit constant 2).
* `depth`: the stabilized depth `s(n)` of (26), and `depth_le_logStar_add_one`:
  `s(n) ≤ log* n + 1` where `log*` uses the *unrounded* base-two logarithm, as in the paper.
-/

namespace ExactMinCut

/-- The truncated iterated logarithm `L_j(x)`; `iterLog 0 x = x`. -/
def iterLog : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => max 2 (Nat.clog 2 (iterLog j x))

@[simp] lemma iterLog_zero (x : ℕ) : iterLog 0 x = x := rfl

lemma iterLog_succ (j x : ℕ) : iterLog (j + 1) x = max 2 (Nat.clog 2 (iterLog j x)) := rfl

/-- Every iterate of positive index is at least two. -/
lemma iterLog_two_le {j : ℕ} (hj : 1 ≤ j) (x : ℕ) : 2 ≤ iterLog j x := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact le_max_left _ _

/-- Monotonicity of every iterate in its argument. -/
lemma iterLog_mono (j : ℕ) : Monotone (iterLog j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih =>
    intro a b hab
    simp only [iterLog_succ]
    exact max_le_max le_rfl (Nat.clog_mono_right 2 (ih hab))

/-- `⌈log₂ y⌉ ≤ y - 1` for `y ≥ 1`, i.e. `clog` strictly decreases values `≥ 2`. -/
lemma clog_two_le_sub_one {y : ℕ} (hy : 1 ≤ y) : Nat.clog 2 y ≤ y - 1 := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have h : y ≤ 2 ^ (y - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact Nat.lt_two_pow_self
  exact h

/-- The iterates are nonincreasing from index one on. -/
lemma iterLog_succ_le {j : ℕ} (hj : 1 ≤ j) (x : ℕ) : iterLog (j + 1) x ≤ iterLog j x := by
  rw [iterLog_succ]
  have h2 := iterLog_two_le hj x
  refine max_le h2 ?_
  have := clog_two_le_sub_one (y := iterLog j x) (by omega)
  omega

/-- If `L_j(x) > 2` then the next iterate is strictly smaller. -/
lemma iterLog_succ_lt {j : ℕ} (_hj : 1 ≤ j) {x : ℕ} (h : 2 < iterLog j x) :
    iterLog (j + 1) x < iterLog j x := by
  rw [iterLog_succ]
  have := clog_two_le_sub_one (y := iterLog j x) (by omega)
  exact max_lt h (by omega)

/-- Elementary: `k² ≤ 2^k` for `k ≥ 4`. -/
lemma sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

/-- Elementary: `k² ≤ 2^k + 2` for every natural `k`. -/
lemma sq_le_two_pow_add_two (k : ℕ) : k ^ 2 ≤ 2 ^ k + 2 := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;> norm_num
  · have := sq_le_two_pow hk; omega

/-- `(max 2 ⌈log₂ y⌉)² ≤ 2 y` for every `y ≥ 2`. -/
lemma max_two_clog_sq_le {y : ℕ} (hy : 2 ≤ y) : (max 2 (Nat.clog 2 y)) ^ 2 ≤ 2 * y := by
  rcases le_total (Nat.clog 2 y) 2 with h | h
  · rw [max_eq_left h]; omega
  · rw [max_eq_right h]
    set k := Nat.clog 2 y with hk
    -- `2^(k-1) < y` because `clog` is the least exponent with `y ≤ 2^k`
    have hlt : 2 ^ (k - 1) < y := by
      by_contra hcon
      push Not at hcon
      have : Nat.clog 2 y ≤ k - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hcon
      omega
    have hsq := sq_le_two_pow_add_two k
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk'] at hsq hlt
    simp only [Nat.add_sub_cancel] at hlt
    rw [hk']
    have : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
    omega

/-- Absorption of the squared next iterate: `L_{j+1}(x)² ≤ 2 L_j(x)` for `j ≥ 1`. -/
lemma iterLog_succ_sq_le {j : ℕ} (hj : 1 ≤ j) (x : ℕ) :
    iterLog (j + 1) x ^ 2 ≤ 2 * iterLog j x := by
  rw [iterLog_succ]
  exact max_two_clog_sq_le (iterLog_two_le hj x)

/-- Some positive iterate equals two. -/
lemma exists_iterLog_eq_two (x : ℕ) : ∃ j, 1 ≤ j ∧ iterLog j x = 2 := by
  -- strong induction on the value of `L_1(x)`: the sequence strictly decreases while `> 2`
  suffices h : ∀ v j, 1 ≤ j → iterLog j x ≤ v → ∃ j', 1 ≤ j' ∧ iterLog j' x = 2 by
    exact h _ 1 le_rfl le_rfl
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro j hj hle
    by_cases h2 : iterLog j x = 2
    · exact ⟨j, hj, h2⟩
    · have hgt : 2 < iterLog j x := lt_of_le_of_ne (iterLog_two_le hj x) (Ne.symm h2)
      have hlt := iterLog_succ_lt hj hgt
      exact ih (iterLog (j + 1) x) (by omega) (j + 1) (by omega) le_rfl

open Classical in
/-- The depth `s(n) = min {j ≥ 1 : L_j(n) = 2}` of equation (26). -/
noncomputable def depth (n : ℕ) : ℕ := Nat.find (exists_iterLog_eq_two n)

lemma one_le_depth (n : ℕ) : 1 ≤ depth n := by
  classical
  exact (Nat.find_spec (exists_iterLog_eq_two n)).1

lemma iterLog_depth (n : ℕ) : iterLog (depth n) n = 2 := by
  classical
  exact (Nat.find_spec (exists_iterLog_eq_two n)).2

/-- Once an iterate equals two, all later iterates equal two. -/
lemma iterLog_eq_two_of_le {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {x : ℕ} (h : iterLog j x = 2) :
    iterLog k x = 2 := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k hjk ih =>
    have := iterLog_succ_le (le_trans hj hjk) x
    have := iterLog_two_le (j := k + 1) (by omega) x
    omega

/-! ### Relation to `log*` with the unrounded logarithm -/

/-- The iterated unrounded base-two logarithm `log₂^{(j)}`. -/
noncomputable def realIterLog (j : ℕ) (x : ℝ) : ℝ := (Real.logb 2)^[j] x

/-- Upper comparison: if `x ≥ 1` then `L_j(x) ≤ log₂^{(j)}(x) + 2` as long as all intermediate
real iterates are at least two (for indices `< j`). -/
lemma iterLog_le_realIterLog_add_two (x : ℕ) (hx : 1 ≤ x) :
    ∀ j, 1 ≤ j → (∀ i, 1 ≤ i → i < j → 2 ≤ realIterLog i x) →
      (iterLog j x : ℝ) ≤ realIterLog j x + 2 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    simp only [realIterLog, Function.iterate_one]
    rw [iterLog_succ, iterLog_zero]
    have hlogpos : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) (by exact_mod_cast hx)
    have hclog : (Nat.clog 2 x : ℝ) ≤ Real.logb 2 x + 1 := by
      -- `2^(clog x - 1) < x` so `clog x - 1 < log₂ x`
      rcases Nat.eq_zero_or_pos (Nat.clog 2 x) with h0 | hpos
      · rw [h0]; push_cast; linarith
      · have hlt : 2 ^ (Nat.clog 2 x - 1) < x := by
          by_contra hcon
          push Not at hcon
          have : Nat.clog 2 x ≤ Nat.clog 2 x - 1 :=
            (Nat.clog_le_iff_le_pow (by norm_num)).2 hcon
          omega
        have hreal : ((2 : ℝ) ^ ((Nat.clog 2 x - 1 : ℕ) : ℝ)) < (x : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hlt
        have := (Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast hx)).2 hreal
        have hcast : ((Nat.clog 2 x - 1 : ℕ) : ℝ) = (Nat.clog 2 x : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hcast] at this
        linarith
    rcases le_total (Nat.clog 2 x) 2 with h | h
    · rw [max_eq_left h]; push_cast; linarith
    · rw [max_eq_right h]; linarith
  | succ j hj ih =>
    intro hall
    have hprev := ih (fun i hi hij => hall i hi (by omega))
    have hj2 : 2 ≤ realIterLog j x := hall j hj (by omega)
    have hLpos : (1 : ℝ) ≤ iterLog j x := by
      have := iterLog_two_le hj x; exact_mod_cast (by omega : 1 ≤ iterLog j x)
    have hstep : realIterLog (j + 1) x = Real.logb 2 (realIterLog j x) := by
      simp only [realIterLog]; rw [Function.iterate_succ_apply']
    rw [hstep, iterLog_succ]
    set y := realIterLog j x
    set L := iterLog j x
    -- `⌈log₂ L⌉ ≤ log₂ L + 1 ≤ log₂ (y + 2) + 1 ≤ log₂ (2y) + 1 = log₂ y + 2`
    have hclog : (Nat.clog 2 L : ℝ) ≤ Real.logb 2 L + 1 := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 L) with h0 | hpos
      · rw [h0]; push_cast
        have := Real.logb_nonneg (b := 2) (by norm_num) hLpos; linarith
      · have hlt : 2 ^ (Nat.clog 2 L - 1) < L := by
          by_contra hcon
          push Not at hcon
          have : Nat.clog 2 L ≤ Nat.clog 2 L - 1 :=
            (Nat.clog_le_iff_le_pow (by norm_num)).2 hcon
          omega
        have hreal : ((2 : ℝ) ^ ((Nat.clog 2 L - 1 : ℕ) : ℝ)) < (L : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hlt
        have := (Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)).2 hreal
        have hcast : ((Nat.clog 2 L - 1 : ℕ) : ℝ) = (Nat.clog 2 L : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hcast] at this
        linarith
    have hmono : Real.logb 2 L ≤ Real.logb 2 (2 * y) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by linarith)
      linarith
    have h2y : Real.logb 2 (2 * y) = Real.logb 2 y + 1 := by
      rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
      ring
    have hlogy : 1 ≤ Real.logb 2 y := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hj2
    rcases le_total (Nat.clog 2 L) 2 with h | h
    · rw [max_eq_left h]; push_cast; linarith
    · rw [max_eq_right h]; linarith

/-- The iterated real logarithm eventually drops to at most two. -/
lemma exists_realIterLog_le_two (x : ℕ) : ∃ k, realIterLog k x ≤ 2 := by
  by_contra hcon
  push Not at hcon
  -- then all real iterates exceed two, and `L_j(x) ≥ 2` …
  -- compare with `L_{depth x + 1} = 2`: we get `log₂^{(depth+1)} x + 2 ≥ 2`, no contradiction yet;
  -- instead use that `log₂ y ≤ y - 1` for `y ≥ 2`, so the iterates decrease by one each step.
  have hdec : ∀ k, realIterLog k x ≤ (x : ℝ) - k := by
    intro k
    induction k with
    | zero => simp [realIterLog]
    | succ k ih =>
      have hk2 := hcon k
      have hstep : realIterLog (k + 1) x = Real.logb 2 (realIterLog k x) := by
        simp only [realIterLog]; rw [Function.iterate_succ_apply']
      rw [hstep]
      set y := realIterLog k x
      -- `log₂ y ≤ y - 1` for `y ≥ 2`
      have hlog : Real.logb 2 y ≤ y - 1 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
        -- `y ≤ 2^(y-1)` for `y ≥ 2`, via Bernoulli: `2^(y-1) ≥ 1 + (y-1)`
        have hb := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ 1 by norm_num)
          (show (1 : ℝ) ≤ y - 1 by linarith)
        norm_num at hb
        linarith
      push_cast
      linarith
  have := hcon (x + 1)
  have := hdec (x + 1)
  push_cast at this
  linarith

open Classical in
/-- `log* x`: the number of applications of the unrounded base-two logarithm needed to reduce `x`
to at most two. -/
noncomputable def logStar (x : ℕ) : ℕ := Nat.find (exists_realIterLog_le_two x)

lemma realIterLog_logStar_le (x : ℕ) : realIterLog (logStar x) x ≤ 2 := by
  classical
  exact Nat.find_spec (exists_realIterLog_le_two x)

lemma two_lt_realIterLog_of_lt_logStar {x i : ℕ} (hi : i < logStar x) : 2 < realIterLog i x := by
  classical
  have := Nat.find_min (exists_realIterLog_le_two x) hi
  push Not at this
  exact this

/-- **Depth versus `log*`** (Section 10.2): `s(n) ≤ log* n + 1`. Hence `1000^{s(n)}` is
`2^{O(log* n)}`, with an absolute constant. -/
theorem depth_le_logStar_add_one (n : ℕ) : depth n ≤ logStar n + 1 := by
  classical
  -- it suffices to show `L_{log* n + 1}(n) = 2`
  suffices h : iterLog (logStar n + 1) n = 2 by
    exact Nat.find_min' (exists_iterLog_eq_two n) ⟨by omega, h⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    -- `L_1(0) = max 2 (clog 0) = 2`, and later iterates stay two
    exact iterLog_eq_two_of_le le_rfl (by omega) (by simp [iterLog_succ])
  rcases Nat.eq_zero_or_pos (logStar n) with h0 | hpos
  · -- `n ≤ 2`, so `L_1(n) = 2`
    rw [h0]
    have hle : (n : ℝ) ≤ 2 := by
      have := realIterLog_logStar_le n; rw [h0] at this; simpa [realIterLog] using this
    have hn2 : n ≤ 2 := by exact_mod_cast hle
    simp only [zero_add, iterLog_succ, iterLog_zero]
    have hc : Nat.clog 2 n ≤ 2 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num; omega)
    exact max_eq_left hc
  · set k := logStar n
    have hall : ∀ i, 1 ≤ i → i < k → 2 ≤ realIterLog i n :=
      fun i _ hi => (two_lt_realIterLog_of_lt_logStar hi).le
    have hL := iterLog_le_realIterLog_add_two n hn k hpos hall
    have hk := realIterLog_logStar_le n
    have hL4 : iterLog k n ≤ 4 := by
      have : (iterLog k n : ℝ) ≤ 4 := by linarith
      exact_mod_cast this
    rw [iterLog_succ]
    have hc : Nat.clog 2 (iterLog k n) ≤ 2 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]; norm_num; omega
    exact max_eq_left hc

end ExactMinCut

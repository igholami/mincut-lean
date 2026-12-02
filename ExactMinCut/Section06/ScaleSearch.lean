import Mathlib

/-!
# The binary search for a constant-factor scale (§6.2, inequality (4))

Paper reference: §6.2: "Construct consecutive dyadic thresholds beginning at `w` and ending at the
first one at least `32sw` … Test the endpoints, then binary-search between an observed false lower
endpoint and a true upper endpoint until they are adjacent. No monotonicity is needed inside the
factor-sixteen transition: every true test is above `λ`, and every false test is below `16λ`. Let
`U` be the final upper threshold. Adjacency gives `λ < U < 32λ` (4) … Only doubly logarithmically
many tests are made."

* `bsearch t lo hi`: binary search on an arbitrary (not necessarily monotone) test sequence.
* `bsearch_spec`: if `t lo = false` and `t hi = true` then the result `i` has `t i = false`,
  `t (i+1) = true`, `lo ≤ i < hi`.
* `bsearch_tests_le`: the number of tests made is at most `⌈log₂(hi − lo)⌉`.
* `scale_bound` **(4)**: on the event that every true test is above `λ` and every false test is
  below `16λ`, the dyadic thresholds `k_i = 2^i w` give `λ < U < 32λ` for `U = k_{i+1}`.
-/

namespace ExactMinCut.Section06

/-- Binary search for adjacent false/true tests. -/
def bsearch (t : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if lo + 1 < hi then
    if t ((lo + hi) / 2) then bsearch t lo ((lo + hi) / 2) else bsearch t ((lo + hi) / 2) hi
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Number of tests made by the search. -/
def bsteps (t : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if lo + 1 < hi then
    (if t ((lo + hi) / 2) then bsteps t lo ((lo + hi) / 2) else bsteps t ((lo + hi) / 2) hi) + 1
  else 0
termination_by hi - lo
decreasing_by all_goals omega

/-- **Correctness of the search** (no monotonicity needed). -/
theorem bsearch_spec (t : ℕ → Bool) : ∀ d lo hi, hi - lo = d → lo < hi → t lo = false →
    t hi = true → lo ≤ bsearch t lo hi ∧ bsearch t lo hi < hi ∧
      t (bsearch t lo hi) = false ∧ t (bsearch t lo hi + 1) = true := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi hd hlt hlo hhi
    rw [bsearch]
    split_ifs with h1 h2
    · obtain ⟨a, b, c, e⟩ := ih (((lo + hi) / 2) - lo) (by omega) lo ((lo + hi) / 2) rfl
        (by omega) hlo h2
      exact ⟨a, by omega, c, e⟩
    · have h2' : t ((lo + hi) / 2) = false := by simpa using h2
      obtain ⟨a, b, c, e⟩ := ih (hi - (lo + hi) / 2) (by omega) ((lo + hi) / 2) hi rfl
        (by omega) h2' hhi
      exact ⟨by omega, b, c, e⟩
    · have : hi = lo + 1 := by omega
      subst this
      exact ⟨le_rfl, by omega, hlo, hhi⟩

/-- **Doubly logarithmic number of tests:** at most `⌈log₂ (hi − lo)⌉`. -/
theorem bsearch_tests_le (t : ℕ → Bool) : ∀ d lo hi, hi - lo = d → bsteps t lo hi ≤ Nat.clog 2 d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi hd
    rw [bsteps]
    split_ifs with h1 h2
    · have := ih (((lo + hi) / 2) - lo) (by omega) lo ((lo + hi) / 2) rfl
      have hmono : Nat.clog 2 ((lo + hi) / 2 - lo) ≤ Nat.clog 2 ((d + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hstep : Nat.clog 2 d = Nat.clog 2 ((d + 2 - 1) / 2) + 1 :=
        Nat.clog_of_two_le (by norm_num) (by omega)
      have hd2 : (d + 2 - 1) / 2 = (d + 1) / 2 := by omega
      rw [hd2] at hstep
      omega
    · have := ih (hi - (lo + hi) / 2) (by omega) ((lo + hi) / 2) hi rfl
      have hmono : Nat.clog 2 (hi - (lo + hi) / 2) ≤ Nat.clog 2 ((d + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hstep : Nat.clog 2 d = Nat.clog 2 ((d + 2 - 1) / 2) + 1 :=
        Nat.clog_of_two_le (by norm_num) (by omega)
      have hd2 : (d + 2 - 1) / 2 = (d + 1) / 2 := by omega
      rw [hd2] at hstep
      omega
    · exact Nat.zero_le _

/-- **Inequality (4).** Thresholds `k i = 2^i w`; tests on `[0, T]` with a false lower endpoint
and a true upper endpoint; every true test is above `λ`, every false test is below `16λ`. Then the
final upper threshold `U` satisfies `λ < U < 32 λ`. -/
theorem scale_bound (t : ℕ → Bool) {w lam : ℝ} {T : ℕ} (hT : 0 < T)
    (h0 : t 0 = false) (hTt : t T = true)
    (htrue : ∀ i ≤ T, t i = true → lam < 2 ^ i * w)
    (hfalse : ∀ i ≤ T, t i = false → 2 ^ i * w < 16 * lam) :
    lam < 2 ^ (bsearch t 0 T + 1) * w ∧ 2 ^ (bsearch t 0 T + 1) * w < 32 * lam := by
  obtain ⟨-, hlt, hf, ht⟩ := bsearch_spec t (T - 0) 0 T rfl hT h0 hTt
  refine ⟨htrue _ (by omega) ht, ?_⟩
  have := hfalse _ (by omega) hf
  rw [pow_succ]
  linarith

end ExactMinCut.Section06

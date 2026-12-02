import Mathlib
import ExactMinCut.Section10.RunningTime
import ExactMinCut.Model.Programs.UFPathCompress
import ExactMinCut.Section10.SetupProgram

/-!
# Running-time compositions with a `log*`-type factor on the rounded calls

Paper reference: §10.1 (Theorem 1.1), §10.3–10.4 (Theorem 1.2, bounds (30)–(32)).

`Section10/RunningTime.lean` assumes that one rounded recursive call costs `≤ c_L(m + vK²)`
(`hRounded`). The machine implementation of the nested partitions uses union–find; with union by
rank and path compression (`Model/Programs/UFPathCompress.lean`) the partition operations of a call
cost an amortised factor `G(v) + 1` per operation, where `G(v) ≤ s(v) ≤ log* v + 1`
(`UFPC.G_le_depth`). This file proves that the paper's two running-time statements still hold
when every rounded call is only assumed to cost

  `outer j ≤ c_L (m + v_j K_j² (G(v_j) + 1))`   (`hRounded` with the union–find factor).

* **Theorem 1.1** (`theorem_1_1_work_ls`): the total stays `O_h(m + n L_h(n))`; the extra factor is
  absorbed using `s(n) ≤ h + 1 + L_{h+1}(n)` (`depth_le_add_iterLog`) and
  `L_{h+1}(n)³ ≤ 32 L_h(n)` (`iterLog_succ_cube_le`). Explicitly the constant in front of
  `n L_h(n)` becomes `(C² + 1)(h + 2)(8h + 50)`.
* **Theorem 1.2** (`trial_work_uniform_ls`, `theorem_1_2_work_ls`): one trial costs
  `≤ C₁ (s+1)((s+1)m + n(s+1)²)` and the capped worst-case work is
  `≤ (6c_S + 24000·2^{13} C₁)(m + n) 2^{13 log* n}`, i.e. still `O((m+n) 2^{O(log* n)})`: the
  `log*` factor is absorbed into the exponential (`trials_poly_le_ls`).

Auxiliary: `depth_mono`, `G_le_depth_of_le` (`G(v) ≤ s(n)` for `v ≤ n`), `iterLog_add`.
-/

namespace ExactMinCut.Section10

open Finset

/-! ### Facts on iterated logarithms and the depth -/

lemma iterLog_add (a : ℕ) : ∀ b x, iterLog (a + b) x = iterLog b (iterLog a x)
  | 0, x => rfl
  | b + 1, x => by
    rw [show a + (b + 1) = (a + b) + 1 by omega, iterLog_succ, iterLog_succ, iterLog_add a b x]

/-- The depth is monotone. -/
lemma depth_mono {v n : ℕ} (h : v ≤ n) : depth v ≤ depth n := by
  classical
  have h1 := iterLog_mono (depth n) h
  rw [iterLog_depth] at h1
  have h2 := iterLog_two_le (one_le_depth n) v
  exact Nat.find_min' (exists_iterLog_eq_two v) ⟨one_le_depth n, by omega⟩

/-- `G(v) ≤ s(n)` for `v ≤ n`. -/
lemma G_le_depth_of_le {v n : ℕ} (h : v ≤ n) : Model.Programs.UFPC.G v ≤ depth n :=
  (Model.Programs.UFPC.G_le_depth v).trans (depth_mono h)

/-- `s(n) ≤ h + 1 + L_{h+1}(n)`. -/
lemma depth_le_add_iterLog (h n : ℕ) : depth n ≤ h + 1 + iterLog (h + 1) n := by
  classical
  set L := iterLog (h + 1) n
  have hL : 2 ≤ L := iterLog_two_le (by omega) n
  have hd := SetupProg.depth_le_self hL
  have h1 : iterLog (h + 1 + depth L) n = 2 := by rw [iterLog_add, iterLog_depth]
  have := Nat.find_min' (exists_iterLog_eq_two n) ⟨by omega, h1⟩
  unfold depth
  omega

/-- `L³ ≤ 2^{L+4}`. -/
lemma cube_le_two_pow : ∀ L : ℕ, L ^ 3 ≤ 2 ^ (L + 4)
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | L + 5 => by
    have ih := cube_le_two_pow (L + 4)
    have h1 : (L + 5) ^ 3 ≤ 2 * (L + 4) ^ 3 := by
      have a1 : 4 * ((L + 4) * (L + 4)) ≤ (L + 4) * ((L + 4) * (L + 4)) :=
        Nat.mul_le_mul_right _ (by omega)
      have a2 : 4 * (L + 4) ≤ (L + 4) * (L + 4) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    calc (L + 5) ^ 3 ≤ 2 * (L + 4) ^ 3 := h1
      _ ≤ 2 * 2 ^ (L + 4 + 4) := by omega
      _ = 2 ^ (L + 5 + 4) := by ring

/-- `L_{h+1}(n)³ ≤ 32 L_h(n)` for `h ≥ 1`. -/
lemma iterLog_succ_cube_le {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    iterLog (h + 1) n ^ 3 ≤ 32 * iterLog h n := by
  have h2 := iterLog_two_le hh n
  rw [iterLog_succ]
  set y := iterLog h n
  rcases le_total (Nat.clog 2 y) 2 with hc | hc
  · rw [max_eq_left hc]; omega
  · rw [max_eq_right hc]
    set L := Nat.clog 2 y
    have hpow : 2 ^ (L - 1) < y := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have hc3 := cube_le_two_pow L
    have : 2 ^ (L + 4) = 32 * 2 ^ (L - 1) := by
      rw [show L + 4 = (L - 1) + 5 by omega, pow_add]; ring
    omega

/-- `L_{h+1}(n) ≤ n L_h(n) + 2`. -/
lemma iterLog_succ_le_mul {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    iterLog (h + 1) n ≤ n * iterLog h n + 2 := by
  have h1 := iterLog_succ_le hh n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have : ∀ j, iterLog (j + 1) 0 = 2 := by
      intro j
      induction j with
      | zero => simp [iterLog]
      | succ k ih =>
        rw [iterLog_succ, ih]
        exact max_eq_left ((Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num))
    rw [this h]; omega
  · have : iterLog h n ≤ n * iterLog h n := Nat.le_mul_of_pos_left _ hpos
    omega

/-- **Absorption of `s(n) + 1` (fixed depth).** -/
lemma absorb_fixed {h C n : ℕ} (hh : 1 ≤ h) :
    (depth n + 1) * (C ^ 2 * (n * iterLog (h + 1) n ^ 2 + 2 * n + 8 * h) + n + 16) ≤
      (C ^ 2 + 1) * (h + 2) * (8 * h + 50) * (n * iterLog h n) +
        (C ^ 2 + 1) * (h + 2) * (16 * h + 32) := by
  set L := iterLog (h + 1) n
  set Lh := iterLog h n
  have hL : 2 ≤ L := iterLog_two_le (by omega) n
  have hs := depth_le_add_iterLog h n
  have hs1 : depth n + 1 ≤ (h + 2) * L := by nlinarith
  have hcube := iterLog_succ_cube_le hh n
  have hLLh : L ≤ Lh := iterLog_succ_le hh n
  have hLn := iterLog_succ_le_mul hh n
  set X := n * L ^ 2 + 2 * n + 8 * h
  have hnX : n ≤ X := by simp only [X]; omega
  have hY : C ^ 2 * X + n + 16 ≤ (C ^ 2 + 1) * (X + 16) := by nlinarith
  have hXL : L * (X + 16) ≤ 32 * (n * Lh) + 2 * (n * Lh) + (8 * h + 16) * (n * Lh + 2) := by
    have e : L * (X + 16) = n * L ^ 3 + 2 * n * L + (8 * h + 16) * L := by simp only [X]; ring
    rw [e]
    have a1 : n * L ^ 3 ≤ 32 * (n * Lh) := by nlinarith
    have a2 : 2 * n * L ≤ 2 * (n * Lh) := by nlinarith
    have a3 : (8 * h + 16) * L ≤ (8 * h + 16) * (n * Lh + 2) := Nat.mul_le_mul_left _ hLn
    omega
  calc (depth n + 1) * (C ^ 2 * X + n + 16)
      ≤ ((h + 2) * L) * ((C ^ 2 + 1) * (X + 16)) := Nat.mul_le_mul hs1 hY
    _ = (C ^ 2 + 1) * (h + 2) * (L * (X + 16)) := by ring
    _ ≤ (C ^ 2 + 1) * (h + 2) * (32 * (n * Lh) + 2 * (n * Lh) + (8 * h + 16) * (n * Lh + 2)) :=
        Nat.mul_le_mul_left _ hXL
    _ = (C ^ 2 + 1) * (h + 2) * (8 * h + 50) * (n * Lh) + (C ^ 2 + 1) * (h + 2) * (16 * h + 32) := by
        ring

/-! ### Theorem 1.1 with the union–find factor -/

/-- **Theorem 1.1, work composition, with the union–find factor on the rounded calls.** As
`theorem_1_1_work`, but call `j` is only assumed to cost `c_L(m + v_j K_j² (G(v_j) + 1))`. The
total is still `O_h(m + n L_h(n))`. -/
theorem theorem_1_1_work_ls {n m h C T : ℕ} (hh : 1 ≤ h) (ch : Chain n h) {cL cO cS : ℝ}
    (hcL : 0 ≤ cL) (outer : ℕ → ℝ) (base oracle trial setup total : ℝ)
    (hRounded : ∀ j < ch.J, outer j ≤ cL * ((m : ℝ) +
      ((ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2 *
        (Model.Programs.UFPC.G (ch.v j) + 1) : ℕ) : ℝ)))
    (hBase : base ≤ cL * ((m : ℝ) + ((ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 : ℕ) : ℝ)))
    (hOracle : oracle ≤ cO * ((m : ℝ) + n))
    (hTrial : trial ≤ ∑ j ∈ range ch.J, outer j + base + oracle)
    (hSetup : setup ≤ cS * ((m : ℝ) + n))
    (hTotal : total ≤ T * trial + setup) :
    total ≤ T * (cL * (((h + 1) * m + (C ^ 2 + 1) * (h + 2) * (8 * h + 50) * (n * iterLog h n) +
        (C ^ 2 + 1) * (h + 2) * (16 * h + 32) : ℕ) : ℝ) + cO * ((m : ℝ) + n)) +
      cS * ((m : ℝ) + n) := by
  set s := depth n
  -- the chain sums with `M = 0`
  have hchain := chain_work_fixed (C := C) (M := 0) hh ch
  simp only [zero_add, mul_zero] at hchain
  set Y := C ^ 2 * (n * iterLog (h + 1) n ^ 2 + 2 * n + 8 * h) + n + 16
  have habs := absorb_fixed (C := C) (n := n) hh
  set SK := ∑ j ∈ range ch.J, ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2
  set bt := ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3
  -- each call: the factor is at most `s + 1`
  have hfac : ∀ j < ch.J, ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2 *
      (Model.Programs.UFPC.G (ch.v j) + 1) ≤
      (s + 1) * (ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2) := by
    intro j hj
    have := G_le_depth_of_le (ch.v_le j hj.le)
    rw [mul_comm (s + 1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hsum : ∑ j ∈ range ch.J, outer j ≤
      cL * ((ch.J * m : ℕ) + ((s + 1) * SK : ℕ)) := by
    have h1 : ∑ j ∈ range ch.J, outer j ≤ ∑ j ∈ range ch.J,
        cL * ((m : ℝ) + (((s + 1) * (ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2) : ℕ) : ℝ)) :=
      sum_le_sum fun j hj => (hRounded j (mem_range.1 hj)).trans
        (mul_le_mul_of_nonneg_left (by
          have := hfac j (mem_range.1 hj)
          have : ((ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2 *
              (Model.Programs.UFPC.G (ch.v j) + 1) : ℕ) : ℝ) ≤
              (((s + 1) * (ch.v j * (C * iterLog (h - j + 1) (ch.v j)) ^ 2) : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith) hcL)
    refine h1.trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    simp only [SK, Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_one, ← mul_sum]
  -- assemble
  have hJ : ch.J ≤ h := ch.hJ
  have hkey : ch.J * m + (s + 1) * SK + (m + bt) ≤
      (h + 1) * m + (C ^ 2 + 1) * (h + 2) * (8 * h + 50) * (n * iterLog h n) +
        (C ^ 2 + 1) * (h + 2) * (16 * h + 32) := by
    have h1 : (s + 1) * SK + bt ≤ (s + 1) * Y := by
      have : SK + bt ≤ Y := hchain
      nlinarith
    have h2 : ch.J * m ≤ h * m := Nat.mul_le_mul_right m hJ
    have h3 : (h + 1) * m = h * m + m := by ring
    have hk : (s + 1) * Y = (depth n + 1) *
        (C ^ 2 * (n * iterLog (h + 1) n ^ 2 + 2 * n + 8 * h) + n + 16) := rfl
    omega
  have hkeyR : ((ch.J * m : ℕ) : ℝ) + (((s + 1) * SK : ℕ) : ℝ) + ((m : ℝ) + (bt : ℝ)) ≤
      (((h + 1) * m + (C ^ 2 + 1) * (h + 2) * (8 * h + 50) * (n * iterLog h n) +
        (C ^ 2 + 1) * (h + 2) * (16 * h + 32) : ℕ) : ℝ) := by
    exact_mod_cast hkey
  have htrial : trial ≤ cL * (((h + 1) * m + (C ^ 2 + 1) * (h + 2) * (8 * h + 50) *
      (n * iterLog h n) + (C ^ 2 + 1) * (h + 2) * (16 * h + 32) : ℕ) : ℝ) + cO * ((m : ℝ) + n) := by
    have := mul_le_mul_of_nonneg_left hkeyR hcL
    have hb : base ≤ cL * ((m : ℝ) + (bt : ℝ)) := hBase
    nlinarith
  have hT : (T : ℝ) * trial ≤ T * (cL * (((h + 1) * m + (C ^ 2 + 1) * (h + 2) * (8 * h + 50) *
      (n * iterLog h n) + (C ^ 2 + 1) * (h + 2) * (16 * h + 32) : ℕ) : ℝ) +
      cO * ((m : ℝ) + n)) :=
    mul_le_mul_of_nonneg_left htrial (by positivity)
  linarith

/-! ### Theorem 1.2 with the union–find factor -/

/-- **One uniform trial with the union–find factor.** As `trial_work_uniform` with call `j`
costing `c_L(m + v_j K_j² (G(v_j) + 1))`: a trial costs
`≤ (c_L(52C²+17) + c_O)(s+1)((s+1)m + n(s+1)²)`. -/
theorem trial_work_uniform_ls {n m s C : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hdepth : iterLog s n = 2)
    (ch : Chain n s) {cL cO : ℝ} (hcL : 0 ≤ cL) (hcO : 0 ≤ cO)
    (outer : ℕ → ℝ) (base oracle trial : ℝ)
    (hRounded : ∀ j < ch.J, outer j ≤ cL * ((m : ℝ) +
      ((ch.v j * (C * (s + 1 + iterLog (s - j + 1) (ch.v j))) ^ 2 *
        (Model.Programs.UFPC.G (ch.v j) + 1) : ℕ) : ℝ)))
    (hBase : base ≤ cL * ((m : ℝ) + ((ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 : ℕ) : ℝ)))
    (hOracle : oracle ≤ cO * ((m : ℝ) + n))
    (hTrial : trial ≤ ∑ j ∈ range ch.J, outer j + base + oracle) :
    trial ≤ (cL * (52 * C ^ 2 + 17) + cO) * ((s : ℝ) + 1) *
      (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2) := by
  classical
  have hds : depth n ≤ s := Nat.find_min' (exists_iterLog_eq_two n) ⟨hs, hdepth⟩
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hcL' : 0 ≤ ((s : ℝ) + 1) * cL := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR' : ∀ j < ch.J, outer j ≤ ((s : ℝ) + 1) * cL * ((m : ℝ) +
      ((ch.v j * (C * (s + 1 + iterLog (s - j + 1) (ch.v j))) ^ 2 : ℕ) : ℝ)) := by
    intro j hj
    have hG : Model.Programs.UFPC.G (ch.v j) ≤ s :=
      (G_le_depth_of_le (ch.v_le j hj.le)).trans hds
    set X : ℕ := ch.v j * (C * (s + 1 + iterLog (s - j + 1) (ch.v j))) ^ 2
    have hX : ((X * (Model.Programs.UFPC.G (ch.v j) + 1) : ℕ) : ℝ) ≤ ((s : ℝ) + 1) * X := by
      have h1 : X * (Model.Programs.UFPC.G (ch.v j) + 1) ≤ X * (s + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      calc ((X * (Model.Programs.UFPC.G (ch.v j) + 1) : ℕ) : ℝ) ≤ ((X * (s + 1) : ℕ) : ℝ) := by
            exact_mod_cast h1
        _ = ((s : ℝ) + 1) * X := by push_cast; ring
    have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have := hRounded j hj
    calc outer j ≤ cL * ((m : ℝ) + ((X * (Model.Programs.UFPC.G (ch.v j) + 1) : ℕ) : ℝ)) := this
      _ ≤ cL * ((m : ℝ) + ((s : ℝ) + 1) * X) := mul_le_mul_of_nonneg_left (by linarith [hX]) hcL
      _ ≤ ((s : ℝ) + 1) * cL * ((m : ℝ) + X) := by
        nlinarith [mul_nonneg hs0 (mul_nonneg hcL hm0)]
  have hB' : base ≤ ((s : ℝ) + 1) * cL * ((m : ℝ) +
      ((ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 : ℕ) : ℝ)) := by
    have h0 : (0 : ℝ) ≤ ((ch.v ch.J * iterLog 1 (ch.v ch.J) ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    have := mul_nonneg hs0 (mul_nonneg hcL (add_nonneg hm0 h0))
    nlinarith
  have h := trial_work_uniform hn hs hdepth ch hcL' hcO outer base oracle trial hR' hB' hOracle
    hTrial
  have hY : (0 : ℝ) ≤ ((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2 := by positivity
  have hC : (0 : ℝ) ≤ 52 * (C : ℝ) ^ 2 + 17 := by positivity
  calc trial ≤ (((s : ℝ) + 1) * cL * (52 * C ^ 2 + 17) + cO) *
        (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2) := h
    _ ≤ (cL * (52 * C ^ 2 + 17) + cO) * ((s : ℝ) + 1) *
        (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hY
      nlinarith [mul_nonneg hcL hC]

/-- `1000^s (s+1)((s+1)m + n(s+1)²) ≤ 2^{13 s}(m+n)` for `s ≥ 1`: the extra `s + 1` is absorbed
into the exponential. -/
lemma trials_poly_le_ls {s m n : ℕ} (hs : 1 ≤ s) :
    1000 ^ s * ((s + 1) * ((s + 1) * m + n * (s + 1) ^ 2)) ≤ 2 ^ (13 * s) * (m + n) := by
  have h1 := trials_poly_le (m := m) (n := n) hs
  have h2 : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
  calc 1000 ^ s * ((s + 1) * ((s + 1) * m + n * (s + 1) ^ 2))
      = (s + 1) * (1000 ^ s * ((s + 1) * m + n * (s + 1) ^ 2)) := by ring
    _ ≤ 2 ^ s * (2 ^ (12 * s) * (m + n)) := Nat.mul_le_mul h2 h1
    _ = 2 ^ (13 * s) * (m + n) := by rw [← mul_assoc, ← pow_add]; ring_nf

/-- **Theorem 1.2, work composition, with the union–find factor.** If one trial has expected
work `≤ C₁(s+1)((s+1)m + n(s+1)²)` (`trial_work_uniform_ls`), with `s = s(n)`, then the expected
total of `B = 4000·1000^s` trials plus setup is `≤ W` and the capped worst-case work `6W` is
`≤ (6c_S + 24000·2^{13} C₁)(m+n)·2^{13 log* n}` — still `O((m+n) 2^{O(log* n)})`. -/
theorem theorem_1_2_work_ls {n m : ℕ} {C₁ cS : ℝ} (hC₁ : 0 ≤ C₁) (hcS : 0 ≤ cS)
    (trial setup total : ℝ)
    (hTrial : trial ≤ C₁ * (((depth n : ℝ) + 1) *
      (((depth n : ℝ) + 1) * m + n * ((depth n : ℝ) + 1) ^ 2)))
    (hSetup : setup ≤ cS * ((m : ℝ) + n))
    (hTotal : total ≤ (4000 * 1000 ^ depth n : ℕ) * trial + setup) :
    total ≤ cS * ((m : ℝ) + n) + (4000 * 1000 ^ depth n : ℕ) *
        (C₁ * (((depth n : ℝ) + 1) * (((depth n : ℝ) + 1) * m + n * ((depth n : ℝ) + 1) ^ 2))) ∧
      6 * (cS * ((m : ℝ) + n) + (4000 * 1000 ^ depth n : ℕ) *
        (C₁ * (((depth n : ℝ) + 1) * (((depth n : ℝ) + 1) * m + n * ((depth n : ℝ) + 1) ^ 2)))) ≤
      (6 * cS + 24000 * 2 ^ 13 * C₁) * ((m : ℝ) + n) * 2 ^ (13 * logStar n) := by
  set s := depth n with hsdef
  have hs : 1 ≤ s := one_le_depth n
  have hslog : s ≤ logStar n + 1 := depth_le_logStar_add_one n
  have hB0 : (0 : ℝ) ≤ ((4000 * 1000 ^ s : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hTrial hB0
    linarith
  · have hpoly := trials_poly_le_ls (m := m) (n := n) hs
    have hpolyR : (1000 : ℝ) ^ s * (((s : ℝ) + 1) * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2)) ≤
        2 ^ (13 * s) * ((m : ℝ) + n) := by exact_mod_cast hpoly
    have hexp : (2 : ℝ) ^ (13 * s) ≤ 2 ^ 13 * 2 ^ (13 * logStar n) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hmn : (0 : ℝ) ≤ (m : ℝ) + n := by positivity
    have hP1 : (1 : ℝ) ≤ 2 ^ (13 * logStar n) := one_le_pow₀ (by norm_num)
    have hBcast : ((4000 * 1000 ^ s : ℕ) : ℝ) = 4000 * (1000 : ℝ) ^ s := by push_cast; ring
    rw [hBcast]
    have hT : 4000 * (1000 : ℝ) ^ s *
        (C₁ * (((s : ℝ) + 1) * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2))) ≤
        4000 * C₁ * (2 ^ 13 * 2 ^ (13 * logStar n) * ((m : ℝ) + n)) := by
      have e1 : 4000 * (1000 : ℝ) ^ s *
          (C₁ * (((s : ℝ) + 1) * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2))) =
          4000 * C₁ * ((1000 : ℝ) ^ s *
            (((s : ℝ) + 1) * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2))) := by ring
      rw [e1]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (1000 : ℝ) ^ s * (((s : ℝ) + 1) * (((s : ℝ) + 1) * m + n * ((s : ℝ) + 1) ^ 2))
          ≤ 2 ^ (13 * s) * ((m : ℝ) + n) := hpolyR
        _ ≤ 2 ^ 13 * 2 ^ (13 * logStar n) * ((m : ℝ) + n) :=
          mul_le_mul_of_nonneg_right hexp hmn
    have hS : cS * ((m : ℝ) + n) ≤ cS * ((m : ℝ) + n) * 2 ^ (13 * logStar n) := by
      have : (0 : ℝ) ≤ cS * ((m : ℝ) + n) := by positivity
      nlinarith
    have hfin : (6 * cS + 24000 * 2 ^ 13 * C₁) * ((m : ℝ) + n) * 2 ^ (13 * logStar n) =
        6 * (cS * ((m : ℝ) + n) * 2 ^ (13 * logStar n)) +
          6 * (4000 * C₁ * (2 ^ 13 * 2 ^ (13 * logStar n) * ((m : ℝ) + n))) := by ring
    rw [hfin]
    linarith

end ExactMinCut.Section10

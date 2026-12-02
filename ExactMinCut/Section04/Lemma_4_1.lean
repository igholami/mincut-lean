import Mathlib
import ExactMinCut.Probability.Coins

/-!
# Lemma 4.1 (exact ratio coin)

Paper reference: Section 4.1, Lemma 4.1 and its proof.

**Statement.** Let `D` be a positive opaque register and `x` a register with `0 ≤ x ≤ D`. An exact
Bernoulli variable of parameter `x/D` can be generated using at most two iterations in expectation.
Each iteration uses a constant number of permitted operations and one fair bit. The bound holds
uniformly over the register values.

**Algorithm.** Keep a numerator register `num`, initially `x`. In iteration `i`: compute
`num + num` (one addition), compare it with `D` (one comparison) to obtain the digit
`dᵢ = [num + num ≥ D]`, and set `num := num + num - dᵢ·D` (one subtraction if `dᵢ`). Read one fair
bit `bᵢ`. If `bᵢ ≠ dᵢ`, stop and return `dᵢ` (the random digit `bᵢ = 0` is smaller than `dᵢ = 1`
exactly when `dᵢ = 1`). Only addition, subtraction and comparison touch the opaque registers; no
quotient is formed.

**This file** proves the analysis, for the bit stream read from position `pos`:
* `ratioDigits_sum`: the digits are the binary digits of `x/D`, i.e.
  `x/D = ∑_{j<k} dⱼ 2^{-(j+1)} + num_k / (D 2^k)` with `0 ≤ num_k ≤ D`.
* `lemma_4_1_law`: the probability of returning `true` is exactly `x/D`.
* `lemma_4_1_iterations`: the expected number of iterations (= fair bits read) is exactly `2`,
  for every `0 ≤ x ≤ D`, `0 < D` (uniformity). The iteration count is the tail sum
  `∑_k 1[the first k bits agree with the digits]`, which equals `N + 1` at the first difference `N`
  (`ratioIterations_eq`), and `⊤` on the null event that the bits never differ.
* `lemma_4_1_terminates`: the procedure stops almost surely.

The machine program realizing this procedure, with its per-iteration operation count, is
`ExactMinCut/Section04/RatioCoinProgram.lean`.
-/

namespace ExactMinCut.Section04

open Function MeasureTheory ExactMinCut.Model ExactMinCut.Probability

variable (x D : ℝ)

/-- Numerator register after `i` doubling steps. Uses only `+`, `-` and comparison. -/
noncomputable def ratioNum : ℕ → ℝ
  | 0 => x
  | i + 1 =>
    let y := ratioNum i + ratioNum i
    if D ≤ y then y - D else y

/-- The `i`-th binary digit of `x/D`, produced by comparison. -/
noncomputable def ratioDigit (i : ℕ) : Bool := decide (D ≤ ratioNum x D i + ratioNum x D i)

variable {x D}

lemma ratioNum_bounds (_hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) (i : ℕ) :
    0 ≤ ratioNum x D i ∧ ratioNum x D i ≤ D := by
  induction i with
  | zero => exact ⟨hx0, hxD⟩
  | succ i ih =>
    simp only [ratioNum]
    split_ifs with h
    · constructor <;> linarith
    · push Not at h; constructor <;> linarith

/-- The digit identity: `x/D = ∑_{j<k} dⱼ 2^{-(j+1)} + num_k/(D·2^k)`. -/
lemma ratioDigits_sum (hD : 0 < D) (k : ℕ) :
    x / D = (∑ j ∈ Finset.range k, if ratioDigit x D j then (1 / 2 : ℝ) ^ (j + 1) else 0) +
      ratioNum x D k / (D * 2 ^ k) := by
  induction k with
  | zero => simp [ratioNum]
  | succ k ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hstep : ratioNum x D (k + 1) =
        if D ≤ ratioNum x D k + ratioNum x D k then ratioNum x D k + ratioNum x D k - D
        else ratioNum x D k + ratioNum x D k := rfl
    have hD' : D ≠ 0 := hD.ne'
    rw [hstep]
    by_cases h : D ≤ ratioNum x D k + ratioNum x D k
    · have hd : ratioDigit x D k = true := decide_eq_true h
      rw [hd, ite_eq_left rfl, ite_eq_left h, one_div_pow, pow_succ]
      field_simp; ring
    · have hd : ratioDigit x D k = false := decide_eq_false h
      rw [hd, ite_eq_right (by simp), ite_eq_right h, pow_succ]
      field_simp; ring

/-- The digits' binary series has sum `x/D`. -/
lemma hasSum_ratioDigits (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    HasSum (fun j => if ratioDigit x D j then (1 / 2 : ℝ) ^ (j + 1) else 0) (x / D) := by
  have hnn : ∀ j, 0 ≤ (if ratioDigit x D j then (1 / 2 : ℝ) ^ (j + 1) else 0) := by
    intro j; split_ifs <;> positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hrem : Filter.Tendsto (fun k => ratioNum x D k / (D * 2 ^ k)) Filter.atTop (nhds 0) := by
    have hup : ∀ k, ratioNum x D k / (D * 2 ^ k) ≤ (1 / 2 : ℝ) ^ k := by
      intro k
      have hb := (ratioNum_bounds hD hx0 hxD k).2
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 2 : ℝ) ^ k * (D * 2 ^ k) = D := by
        rw [div_pow, one_pow]; field_simp
      linarith
    have hlo : ∀ k, 0 ≤ ratioNum x D k / (D * 2 ^ k) := fun k =>
      div_nonneg (ratioNum_bounds hD hx0 hxD k).1 (by positivity)
    exact squeeze_zero hlo hup (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have := (tendsto_const_nhds (x := x / D)).sub hrem
  simp only [sub_zero] at this
  refine this.congr fun k => ?_
  rw [ratioDigits_sum (x := x) hD k]; ring

/-- Bits `pos, …, pos + k - 1` agree with the first `k` digits. -/
def prefixMatch (x D : ℝ) (pos k : ℕ) : Set (ℕ → Bool) :=
  {ω | ∀ j < k, ω (pos + j) = ratioDigit x D j}

/-- The procedure stops at iteration `i` (first difference at `i`) and returns `true`. -/
def stopTrueAt (x D : ℝ) (pos i : ℕ) : Set (ℕ → Bool) :=
  {ω | (∀ j < i, ω (pos + j) = ratioDigit x D j) ∧ ω (pos + i) = false ∧ ratioDigit x D i = true}

/-- The event that the ratio coin returns `true`. -/
def ratioCoinTrue (x D : ℝ) (pos : ℕ) : Set (ℕ → Bool) := ⋃ i, stopTrueAt x D pos i

/-- The number of iterations (= number of fair bits read), as a tail sum. -/
noncomputable def ratioIterations (x D : ℝ) (pos : ℕ) (ω : ℕ → Bool) : ENNReal :=
  ∑' k, (prefixMatch x D pos k).indicator 1 ω

lemma prefixMatch_measure (pos k : ℕ) : coins (prefixMatch x D pos k) = (2⁻¹ : ENNReal) ^ k :=
  coins_prefix_cylinder pos k (ratioDigit x D)

lemma measurableSet_prefixMatch (pos k : ℕ) : MeasurableSet (prefixMatch x D pos k) := by
  have : prefixMatch x D pos k = ⋂ j ∈ Finset.range k, {ω | ω (pos + j) = ratioDigit x D j} := by
    ext ω; simp [prefixMatch]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ =>
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const

lemma stopTrueAt_measure (pos i : ℕ) :
    coins (stopTrueAt x D pos i) =
      if ratioDigit x D i then (2⁻¹ : ENNReal) ^ (i + 1) else 0 := by
  split_ifs with hd
  · have : stopTrueAt x D pos i =
        {ω | ∀ j < i + 1, ω (pos + j) = Function.update (ratioDigit x D) i false j} := by
      ext ω
      simp only [stopTrueAt, Set.mem_ofPred_eq, hd, and_true]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [Function.update_of_ne (by omega)]; exact h1 j hj
        · rw [Function.update_self]; exact h2
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have := h j (by omega); rwa [Function.update_of_ne (by omega)] at this
        · have := h i (by omega); rwa [Function.update_self] at this
    rw [this, coins_prefix_cylinder]
  · have : stopTrueAt x D pos i = ∅ := by
      ext ω; simp only [stopTrueAt, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, -, h⟩; exact hd h
    rw [this, measure_empty]

lemma measurableSet_stopTrueAt (pos i : ℕ) : MeasurableSet (stopTrueAt x D pos i) := by
  have : stopTrueAt x D pos i = prefixMatch x D pos i ∩ {ω | ω (pos + i) = false} ∩
      {_ω | ratioDigit x D i = true} := by
    ext ω; simp [stopTrueAt, prefixMatch, and_assoc]
  rw [this]
  exact ((measurableSet_prefixMatch pos i).inter
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)).inter (MeasurableSet.const _)

lemma stopTrueAt_disjoint (pos : ℕ) : Pairwise (Disjoint on stopTrueAt x D pos) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro ω ⟨hi1, hi2, hi3⟩ ⟨hj1, hj2, hj3⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := hj1 i h; rw [hi2, hi3] at this; exact Bool.false_ne_true this
  · have := hi1 j h; rw [hj2, hj3] at this; exact Bool.false_ne_true this

/-- **Lemma 4.1, exact law.** The ratio coin returns `true` with probability exactly `x/D`. -/
theorem lemma_4_1_law (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) (pos : ℕ) :
    coins (ratioCoinTrue x D pos) = ENNReal.ofReal (x / D) := by
  rw [ratioCoinTrue, measure_iUnion (stopTrueAt_disjoint pos) (measurableSet_stopTrueAt pos)]
  simp_rw [stopTrueAt_measure]
  have hs := hasSum_ratioDigits hD hx0 hxD
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by split_ifs <;> positivity) hs.summable]
  congr 1; ext j
  split_ifs
  · rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  · simp

/-- The tail-sum iteration count equals `N + 1` when the first difference is at `N`. -/
lemma ratioIterations_eq {pos N : ℕ} {ω : ℕ → Bool}
    (hmatch : ∀ j < N, ω (pos + j) = ratioDigit x D j)
    (hdiff : ω (pos + N) ≠ ratioDigit x D N) :
    ratioIterations x D pos ω = (N + 1 : ℕ) := by
  have hind : ∀ k, (prefixMatch x D pos k).indicator (1 : (ℕ → Bool) → ENNReal) ω =
      if k ≤ N then 1 else 0 := by
    intro k
    by_cases hk : k ≤ N
    · rw [ite_eq_left hk]
      exact Set.indicator_of_mem
        (show ω ∈ prefixMatch x D pos k from fun j hj => hmatch j (by omega)) _
    · rw [ite_eq_right hk]
      exact Set.indicator_of_notMem
        (show ω ∉ prefixMatch x D pos k from fun h => hdiff (h N (by omega))) _
  simp only [ratioIterations, hind]
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · rw [Finset.sum_congr rfl (fun k hk => ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))]
    simp
  · intro k hk; simp at hk; rw [ite_eq_right (by omega)]

/-- **Lemma 4.1, iterations.** The expected number of iterations, equal to the expected number of
fair bits read, is exactly `2`, uniformly over `0 ≤ x ≤ D`, `0 < D`. -/
theorem lemma_4_1_iterations (pos : ℕ) : ∫⁻ ω, ratioIterations x D pos ω ∂coins = 2 := by
  simp only [ratioIterations]
  rw [lintegral_tsum (fun k => (measurable_one.indicator (measurableSet_prefixMatch pos k)).aemeasurable)]
  simp_rw [lintegral_indicator (measurableSet_prefixMatch pos _), Pi.one_apply, setLIntegral_const,
    one_mul, prefixMatch_measure]
  rw [ENNReal.tsum_geometric]
  norm_num [ENNReal.one_sub_inv_two, inv_inv]

/-- **Lemma 4.1, termination.** The bits never differ from the digits with probability zero. -/
theorem lemma_4_1_terminates (pos : ℕ) : coins (⋂ k, prefixMatch x D pos k) = 0 := by
  rw [← le_zero_iff]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_two_pow_lt (by exact_mod_cast hε.ne' : (ε : ENNReal) ≠ 0)
  calc coins (⋂ k, prefixMatch x D pos k) ≤ coins (prefixMatch x D pos k) :=
        measure_mono (Set.iInter_subset _ k)
    _ = (2⁻¹ : ENNReal) ^ k := prefixMatch_measure pos k
    _ ≤ 0 + ε := by rw [zero_add]; exact hk.le

end ExactMinCut.Section04

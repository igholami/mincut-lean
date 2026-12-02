import Mathlib
import ExactMinCut.Section08.RoundedOrderCore
import ExactMinCut.Section08.RoundedCallExp

/-!
# Expected cost of one rounded call's core with the merge-sort ordering

Paper reference: §8.2 (expected generation cost), Lemma 8.3 (`E N ≤ 2L(n − 1)`) and Lemma 8.4.

* `coreProgL_cost`: `E[cost; good] ≤ 190 · genBits + ∑_L genLaw(L) · coreFL(L)` for the core
  `coreProgL` (generation, records, recovery with the merge sort), as `coreProg_cost`.
* `coreProgL_cost_explicit`: for every integer `M ≥ 1`, with `μ` the expected number of generated
  occurrences,

    `E[cost; good] ≤ 190 · genBits + A₀ + B₁ (μ + T) + 370 ⌈log₂ M⌉ (μ + T)
        + 740 · (μ + μ² + 2Tμ + T²) / M`,

  `A₀ = 75m + 364 + K(26n + 49)`, `B₁ = 41D + 318 + 12K + K(28 ⌊log₂ n⌋ + 154)`. With
  `M ≈ μ + T` this is `O((μ + T)(D + K log n + log(μ + T)))`: the `204 (μ + T)²` term of
  `coreProg_cost_explicit` is replaced by an `O((μ + T) log(μ + T))` term
  (`N ⌈log₂ N⌉ ≤ N ⌈log₂ M⌉ + 2N²/M`, `nclog_le`).

**Status relative to the paper.** The remaining overheads against Lemma 8.4's `O(K(N + n))` are
the `⌈log₂ N⌉` factor of the comparison ordering (the paper does not sort; the keys are real, so
an integer sort is not available) and the `⌊log₂ n⌋` factor of the union–find passes (the paper
uses one KKT minimum-spanning-tree computation per pass).
-/

namespace ExactMinCut.Section08.RoundedCall

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Section09.CountSampler
  ExactMinCut.Section09.CountSampler.Reader ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section05 ExactMinCut.Section08.GenSampler ExactMinCut.Section08.GenProgram
  ExactMinCut.Graph ExactMinCut.Section08.RecoverPass ExactMinCut.Section08.RoundedOrder Classical
open scoped ENNReal NNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-- The conditional cost of the stages after generation, given the per-edge cells `L`. -/
def coreFL (n m K D T : ℕ) (L : List (List (ℕ × ℕ))) : ℕ :=
  75 * m + 10 + (100 * ((evts 0 L).length + T) + 60) +
    recoverCostL n ((evts 0 L).length + T) K D + 20

set_option maxHeartbeats 1600000 in
/-- **Expected cost of the core with the merge-sort ordering.** On the event that the generator reads
fewer than `Nb` bits, the expected cost is at most `190 · genBits` (expected generation bits) plus
the conditional cost of building and recovery integrated against the exact §8.2 law of the
generated list. -/
theorem coreProgL_cost (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA : ℕ} [NeZero D] {y d : ℕ → ℝ}
    {kap : ℕ → ℝ} {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hkap : ∀ t, 0 < kap t) (hD1' : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK : 1 ≤ K) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t) :
    ∫⁻ ω, (Bad (genFrom y d b D 0 m) st0.pos Nb)ᶜ.indicator (haltCost w p coreProgL st0) ω
        ∂coins ≤
      190 * genBits y d b m +
        ∑' L, genLaw (fun j => (y j / d j).toNNReal) D 0 m L * (coreFL n m K D T L : ℝ≥0∞) := by
  set mm : ℕ → ℝ≥0 := fun j => (y j / d j).toNNReal
  have hm : ∀ j, (mm j : ℝ) = y j / d j := fun j =>
    Real.coe_toNNReal _ (div_nonneg (hy j) (hd j).le)
  have hlaw := hasLaw_genFrom hy hd mm hm hD1' m 0
  have hRC : RefinesC w p coreProgL st0 (genFrom y d b D 0 m) Nb 190 0
      (fun L => (coreFL n m K D T L : ℝ≥0∞)) := by
    intro ω L nb h hnb
    obtain ⟨st', c, hr, hc, -, -⟩ := coreProgL_run (p := p) (ω := ω) hw G (kap := kap) (tl := tl)
      hy hd hkap hb hb1 hD (Nat.one_le_iff_ne_zero.2 (NeZero.ne D)) hEN hAN hO hY hK hL hin hR
      hE htl hka h hnb.le
    refine ⟨st', c, hr, ?_⟩
    have : c ≤ 190 * nb + 0 + coreFL n m K D T L := by unfold coreFL; omega
    have h' : (c : ℝ≥0∞) ≤ ((190 * nb + 0 + coreFL n m K D T L : ℕ) : ℝ≥0∞) := by exact_mod_cast this
    simpa using h'
  refine (refinesC_cost hlaw hRC).trans ?_
  have hEB : EBits (genFrom y d b D 0 m) ≤ genBits y d b m := by
    simpa [genBits] using EBits_genFrom hy hd hD1' hD2 m 0
  simp only [Nat.cast_zero, add_zero]
  exact add_le_add (mul_le_mul' (by norm_num) hEB) le_rfl

/-- `M ⌈log₂ N⌉ ≤ M ⌈log₂ M⌉ + 2N` for `M ≥ 1`. -/
lemma clog_mul_le (M N : ℕ) (hM : 1 ≤ M) : M * Nat.clog 2 N ≤ M * Nat.clog 2 M + 2 * N := by
  rcases le_or_gt N M with h | h
  · have := Nat.clog_mono_right 2 h
    have := Nat.mul_le_mul_left M this
    omega
  · have hab : Nat.clog 2 M ≤ Nat.clog 2 N := Nat.clog_mono_right 2 h.le
    have hM2 : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
    have hN2 : 2 ^ (Nat.clog 2 N - 1) < N := by
      have := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (show 1 < N by omega)
      simpa [Nat.pred_eq_sub_one] using this
    have hb1 : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
    have hlt : Nat.clog 2 N - Nat.clog 2 M < 2 ^ (Nat.clog 2 N - Nat.clog 2 M) :=
      Nat.lt_two_pow_self
    have key : M * (Nat.clog 2 N - Nat.clog 2 M) ≤ 2 ^ Nat.clog 2 N := by
      calc M * (Nat.clog 2 N - Nat.clog 2 M)
          ≤ 2 ^ Nat.clog 2 M * 2 ^ (Nat.clog 2 N - Nat.clog 2 M) :=
            Nat.mul_le_mul hM2 hlt.le
        _ = 2 ^ Nat.clog 2 N := by rw [← pow_add, Nat.add_sub_cancel' hab]
    have h2 : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      rw [← pow_succ']; congr 1; omega
    have e : M * Nat.clog 2 N = M * Nat.clog 2 M + M * (Nat.clog 2 N - Nat.clog 2 M) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hab]
    omega

/-- `N ⌈log₂ N⌉ ≤ N ⌈log₂ M⌉ + 2N²/M` for `M ≥ 1`. -/
lemma nclog_le (N M : ℕ) (hM : 1 ≤ M) :
    ((N * Nat.clog 2 N : ℕ) : ℝ≥0∞) ≤
      (N : ℝ≥0∞) * (Nat.clog 2 M : ℝ≥0∞) + 2 * (M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) ^ 2 := by
  have hnat : M * (N * Nat.clog 2 N) ≤ M * (N * Nat.clog 2 M) + 2 * N ^ 2 := by
    have h := Nat.mul_le_mul_left N (clog_mul_le M N hM)
    calc M * (N * Nat.clog 2 N) = N * (M * Nat.clog 2 N) := by ring
      _ ≤ N * (M * Nat.clog 2 M + 2 * N) := h
      _ = M * (N * Nat.clog 2 M) + 2 * N ^ 2 := by ring
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hMt : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hinv : (M : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hM0 hMt
  rw [← ENNReal.mul_le_mul_iff_right hM0 hMt]
  calc (M : ℝ≥0∞) * ((N * Nat.clog 2 N : ℕ) : ℝ≥0∞)
      = ((M * (N * Nat.clog 2 N) : ℕ) : ℝ≥0∞) := by push_cast; ring
    _ ≤ ((M * (N * Nat.clog 2 M) + 2 * N ^ 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast hnat
    _ = (M : ℝ≥0∞) * ((N : ℝ≥0∞) * (Nat.clog 2 M : ℝ≥0∞)) +
          2 * (N : ℝ≥0∞) ^ 2 * ((M : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹) := by rw [hinv]; push_cast; ring
    _ = (M : ℝ≥0∞) * ((N : ℝ≥0∞) * (Nat.clog 2 M : ℝ≥0∞) +
          2 * (M : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) ^ 2) := by ring

/-- `coreFL` against `N ⌈log₂ N⌉`. -/
lemma coreFL_le (n m K D T : ℕ) (L : List (List (ℕ × ℕ))) :
    coreFL n m K D T L ≤ 75 * m + 364 + K * (26 * n + 49) +
      ((evts 0 L).length + T) * (41 * D + 318 + 12 * K + K * (posCost n + 4)) +
      370 * (((evts 0 L).length + T) * Nat.clog 2 ((evts 0 L).length + T)) := by
  set N := (evts 0 L).length + T
  have hX : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have e : coreFL n m K D T L = 75 * m + 344 + K * (26 * n + 49) +
      N * (41 * D + 262 + 12 * K + K * (posCost n + 4)) +
      (Nat.clog 2 N * (370 * N + 40) + 16 * N + 20) := by
    simp only [coreFL, recoverCostL, msortCost, passCost, pPassCost, N]; ring
  rw [e]
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Expected cost of the core with the merge-sort ordering, explicitly.** For every integer
`M ≥ 1`, with `μ = ∑_j m_j` the expected number of generated occurrences (`m_j = y_j/d_j`), the
expected cost on the good event is at most
`190 · genBits + A₀ + B₁ (μ + T) + 370 ⌈log₂ M⌉ (μ + T) + 740 (μ + μ² + 2Tμ + T²)/M`, with
`A₀ = 75m + 364 + K(26n + 49)`, `B₁ = 41D + 318 + 12K + K(28 ⌊log₂ n⌋ + 154)`. -/
theorem coreProgL_cost_explicit (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA : ℕ} [NeZero D] {y d : ℕ → ℝ}
    {kap : ℕ → ℝ} {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hkap : ∀ t, 0 < kap t) (hD1' : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK : 1 ≤ K) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t) (M : ℕ) (hM : 1 ≤ M) :
    ∫⁻ ω, (Bad (genFrom y d b D 0 m) st0.pos Nb)ᶜ.indicator (haltCost w p coreProgL st0) ω
        ∂coins ≤
      190 * genBits y d b m +
        (((75 * m + 364 + K * (26 * n + 49) : ℕ) : ℝ≥0∞) +
          ((41 * D + 318 + 12 * K + K * (posCost n + 4) : ℕ) : ℝ≥0∞) *
            ((∑ j ∈ Finset.range m, (((y j / d j).toNNReal : ℝ≥0) : ℝ≥0∞)) + T) +
          370 * (Nat.clog 2 M : ℝ≥0∞) *
            ((∑ j ∈ Finset.range m, (((y j / d j).toNNReal : ℝ≥0) : ℝ≥0∞)) + T) +
          740 * (M : ℝ≥0∞)⁻¹ * ((∑ j ∈ Finset.range m, (((y j / d j).toNNReal : ℝ≥0) : ℝ≥0∞)) +
            (∑ j ∈ Finset.range m, (((y j / d j).toNNReal : ℝ≥0) : ℝ≥0∞)) ^ 2 +
            2 * T * (∑ j ∈ Finset.range m, (((y j / d j).toNNReal : ℝ≥0) : ℝ≥0∞)) +
            (T : ℝ≥0∞) ^ 2))
    := by
  refine (coreProgL_cost (p := p) hw G hy hd hkap hD1' hD2 hb hb1 hD hEN hAN hO hY hK hL hin hR hE
    htl hka).trans (add_le_add le_rfl ?_)
  set mm : ℕ → ℝ≥0 := fun j => (y j / d j).toNNReal
  set μs := ∑ j ∈ Finset.range m, ((mm j : ℝ≥0) : ℝ≥0∞)
  obtain ⟨h1, h2⟩ := genLaw_moments mm D m 0
  simp only [zero_add] at h1 h2
  set A0 : ℝ≥0∞ := ((75 * m + 364 + K * (26 * n + 49) : ℕ) : ℝ≥0∞)
  set B1 : ℝ≥0∞ := ((41 * D + 318 + 12 * K + K * (posCost n + 4) : ℕ) : ℝ≥0∞)
  set C : ℝ≥0∞ := (Nat.clog 2 M : ℝ≥0∞)
  set I : ℝ≥0∞ := (M : ℝ≥0∞)⁻¹
  have hpt : ∀ L : List (List (ℕ × ℕ)), (coreFL n m K D T L : ℝ≥0∞) ≤
      (A0 + (B1 + 370 * C) * T + 740 * I * (T : ℝ≥0∞) ^ 2) +
        ((B1 + 370 * C + 1480 * I * T) * ((evts 0 L).length : ℝ≥0∞) +
          740 * I * (((evts 0 L).length : ℝ≥0∞) ^ 2)) := fun L => by
    set N := (evts 0 L).length + T
    have h := coreFL_le n m K D T L
    have hc := nclog_le N M hM
    calc (coreFL n m K D T L : ℝ≥0∞)
        ≤ ((75 * m + 364 + K * (26 * n + 49) +
            N * (41 * D + 318 + 12 * K + K * (posCost n + 4)) +
            370 * (N * Nat.clog 2 N) : ℕ) : ℝ≥0∞) := by exact_mod_cast h
      _ = A0 + (N : ℝ≥0∞) * B1 + 370 * ((N * Nat.clog 2 N : ℕ) : ℝ≥0∞) := by
          simp only [A0, B1]; push_cast; ring
      _ ≤ A0 + (N : ℝ≥0∞) * B1 + 370 * ((N : ℝ≥0∞) * C + 2 * I * (N : ℝ≥0∞) ^ 2) := by
          gcongr
      _ = _ := by simp only [N]; push_cast; ring
  refine (ENNReal.tsum_le_tsum fun L => mul_le_mul' le_rfl (hpt L)).trans (le_of_eq ?_)
  rw [tsum_pmf_add, tsum_pmf_const, tsum_pmf_add, tsum_pmf_smul, tsum_pmf_smul, h1, h2]
  ring

end

end ExactMinCut.Section08.RoundedCall

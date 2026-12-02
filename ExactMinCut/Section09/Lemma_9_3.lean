import Mathlib
import ExactMinCut.Section09.SlotDrift
import ExactMinCut.Section09.Numerics

/-!
# Lemma 9.3 (stopping estimate), slot form

Paper reference: §9.2, Lemma 9.3: "Conditional on every fixed initial-tree history,
`E(c_K(T∗) − 1) ≤ 1001(n − 1)e^{−K/3000000}`. … Consequently the probability of stopping later than
`Tmax` is at most `2002 R e^{−K/3000000}` (15)."

For the slot model of `SlotDrift.lean` with `ρ = 1000/1001`, `α = (1 − 10⁻⁵) λ/2002` and a final
batch time `t_M ≥ T∗ = 2.002K/λ`:

* `lemma_9_3_slot`: `E(c_K(t_M) − 1) ≤ 1001 (n − 1) e^{α t_0} e^{−K/3000000}` (the factor
  `e^{α t_0}` accounts for the first batch time `t_0 > 0`; it tends to one as `t_0 → 0`).
* `markov_15`: if `c_K − 1 ≥ n/(2R)` on the stopping-failure event, its probability is at most
  `2002 R e^{α t_0} e^{−K/3000000}`.

Indices are `0, …, K − 1` here; the paper's last index `K` is `K − 1`.
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

variable {G : Multigraph V E} {K : ℕ} (S : Schedule E)

/-- The initial potential: `Ψ(0) = (n − 1) ∑_{i<K} ρ^i`. -/
lemma Psi_empty (ρ : ℝ) :
    Psi G K ρ (PState.empty : PState E) = ∑ i ∈ range K, ρ ^ i * ((Fintype.card V : ℝ) - 1) := by
  unfold Psi
  refine sum_congr rfl fun i _ => ?_
  have : partEdges (PState.empty : PState E) i = ∅ := by simp [partEdges, PState.empty]
  rw [cnt, this, compCount_empty]

/-- The last index's deficit is controlled by the potential. -/
lemma last_le_Psi {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hK : 1 ≤ K) (st : PState E) [Nonempty V] :
    ρ ^ (K - 1) * ((cnt G st (K - 1) : ℝ) - 1) ≤ Psi G K ρ st := by
  unfold Psi
  have hmem : K - 1 ∈ range K := mem_range.2 (by omega)
  refine single_le_sum (f := fun i => ρ ^ i * ((cnt G st i : ℝ) - 1)) (fun i _ => ?_) hmem
  have : 0 < compCount G (partEdges st i) := card_pos.2 (comps_nonempty G _)
  have : (1 : ℝ) ≤ cnt G st i := by unfold cnt; exact_mod_cast this
  exact mul_nonneg (pow_nonneg hρ0 i) (by linarith)

/-- **Lemma 9.3 (slot form).** -/
theorem lemma_9_3_slot (hK : 1 ≤ K) [Nonempty V] {M : ℕ} {δ : ℝ} (hlam : 0 < G.minCut)
    (hδ : 0 ≤ δ) (ht0 : 0 ≤ S.t 0) (hmono : ∀ i, S.t i ≤ S.t (i + 1))
    (hmesh : ∀ i, S.t (i + 1) - S.t i ≤ δ * S.t (i + 1))
    (hlo : ∀ a i, (1 - δ) * G.cap a * S.t i ≤ cumMean S a (i + 1))
    (hhi : ∀ a i, cumMean S a (i + 1) ≤ G.cap a * S.t i)
    (hε : 2 * δ * (1 + (1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t M) ≤ 1 / 10 ^ 5)
    (hT : 2002 / 1000 * K / G.minCut ≤ S.t M) :
    Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
        (fun h => ENNReal.ofReal ((cnt G (stOf G K S h) (K - 1) : ℝ) - 1)) ≤
      ENNReal.ofReal (1001 * ((Fintype.card V : ℝ) - 1) *
        exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) * exp (-(K / 3000000))) := by
  set ρ : ℝ := 1000 / 1001
  set α : ℝ := (1 - 1 / 10 ^ 5) * (G.minCut / 2002)
  have hα : 0 < α := by positivity
  have hαdef : α = (1 - 1 / 10 ^ 5) * (G.minCut * (1 - ρ) / 2) := by
    simp only [α, ρ]; ring
  have hρ0 : 0 ≤ ρ := by norm_num
  have hρ1 : ρ ≤ 1 := by norm_num
  have hdrift := slot_drift (G := G) (K := K) S α hK hρ0 hρ1 hδ (by norm_num) hα hαdef ht0 hmono
    hmesh hlo hhi hε
  -- pointwise: `c − 1 ≤ e^{−α t_M} ρ^{−(K−1)} · e^{α t_M} Ψ`
  set w : ℝ := exp (-(α * S.t M)) / ρ ^ (K - 1)
  have hw0 : 0 ≤ w := by positivity
  have hpt : ∀ h, ENNReal.ofReal ((cnt G (stOf G K S h) (K - 1) : ℝ) - 1) ≤
      ENNReal.ofReal w * ENNReal.ofReal (exp (α * S.t M) * Psi G K ρ (stOf G K S h)) := by
    intro h
    rw [← ENNReal.ofReal_mul hw0]
    apply ENNReal.ofReal_le_ofReal
    have hl := last_le_Psi (G := G) (K := K) hρ0 hK (stOf G K S h)
    have hρpos : 0 < ρ ^ (K - 1) := by positivity
    have : w * (exp (α * S.t M) * Psi G K ρ (stOf G K S h)) = Psi G K ρ (stOf G K S h) /
        ρ ^ (K - 1) := by
      simp only [w]
      rw [show exp (-(α * S.t M)) = (exp (α * S.t M))⁻¹ from exp_neg _]
      field_simp
    rw [this, le_div_iff₀ hρpos]
    linarith
  have hEx := (Ex_mono (hist (slotLawS S) ((M + 1) * Fintype.card E)) hpt).trans
    (le_of_eq (Ex_const_mul _ _ _))
  refine hEx.trans ?_
  refine (mul_le_mul_right hdrift _).trans ?_
  rw [← ENNReal.ofReal_mul hw0]
  apply ENNReal.ofReal_le_ofReal
  -- numerics
  rw [Psi_empty]
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hgeom : ∑ i ∈ range K, ρ ^ i * ((Fintype.card V : ℝ) - 1) ≤ 1001 * ((Fintype.card V : ℝ) - 1) := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (geom_weights_le K) (by linarith)
  have hdecay : w ≤ exp (-(K / 3000000)) := by
    simp only [w]
    -- `ρ^{-(K−1)} ≤ ρ^{-K} = e^{K log(1001/1000)}` and `α t_M ≥ (1 − 10⁻⁵) K/1000`
    have hρK : (1 : ℝ) / ρ ^ (K - 1) ≤ exp (K * log (1001 / 1000)) := by
      rw [show exp (K * log (1001 / 1000)) = (1001 / 1000 : ℝ) ^ K by
        rw [← exp_log (show (0 : ℝ) < 1001 / 1000 by norm_num), ← exp_nat_mul, exp_log (by norm_num)]
        ]
      rw [one_div, ← inv_pow, show ρ⁻¹ = 1001 / 1000 by norm_num [ρ]]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hαT : (1 - 1 / 10 ^ 5) * K / 1000 ≤ α * S.t M := by
      have := mul_le_mul_of_nonneg_left hT hα.le
      have heq : α * (2002 / 1000 * K / G.minCut) = (1 - 1 / 10 ^ 5) * K / 1000 := by
        simp only [α]; field_simp
      linarith
    have hdec := lemma_9_3_decay
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    calc exp (-(α * S.t M)) / ρ ^ (K - 1) = exp (-(α * S.t M)) * (1 / ρ ^ (K - 1)) := by ring
      _ ≤ exp (-((1 - 1 / 10 ^ 5) * K / 1000)) * exp (K * log (1001 / 1000)) :=
          mul_le_mul (exp_le_exp.2 (by linarith)) hρK (by positivity) (exp_pos _).le
      _ = exp (K * (log (1001 / 1000) - (1 - 1 / 10 ^ 5) / 1000)) := by
          rw [← exp_add]; ring_nf
      _ ≤ exp (-(K / 3000000)) := exp_le_exp.2 (by nlinarith)
  have hP0 : 0 ≤ ∑ i ∈ range K, ρ ^ i * ((Fintype.card V : ℝ) - 1) :=
    sum_nonneg fun i _ => mul_nonneg (pow_nonneg hρ0 i) (by linarith)
  calc w * (exp (α * S.t 0) * ∑ i ∈ range K, ρ ^ i * ((Fintype.card V : ℝ) - 1))
      ≤ exp (-(K / 3000000)) * (exp (α * S.t 0) * (1001 * ((Fintype.card V : ℝ) - 1))) :=
        mul_le_mul hdecay (mul_le_mul_of_nonneg_left hgeom (exp_pos _).le)
          (mul_nonneg (exp_pos _).le hP0) (by positivity)
    _ = 1001 * ((Fintype.card V : ℝ) - 1) * exp (α * S.t 0) * exp (-(K / 3000000)) := by ring

/-- **The stopping error (15)** by Markov's inequality: with a component threshold whose excess
`q = q_cap − 1` is at least `n/(2R)`, the probability that the last partition still has more than
`q_cap` components at `t_M` is at most `2002 R e^{α t_0} e^{−K/3000000}`. -/
theorem markov_15 (hK : 1 ≤ K) [Nonempty V] {M : ℕ} {δ q R : ℝ} (hlam : 0 < G.minCut)
    (hδ : 0 ≤ δ) (ht0 : 0 ≤ S.t 0) (hmono : ∀ i, S.t i ≤ S.t (i + 1))
    (hmesh : ∀ i, S.t (i + 1) - S.t i ≤ δ * S.t (i + 1))
    (hlo : ∀ a i, (1 - δ) * G.cap a * S.t i ≤ cumMean S a (i + 1))
    (hhi : ∀ a i, cumMean S a (i + 1) ≤ G.cap a * S.t i)
    (hε : 2 * δ * (1 + (1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t M) ≤ 1 / 10 ^ 5)
    (hT : 2002 / 1000 * K / G.minCut ≤ S.t M) (hR : 0 < R)
    (hq : (Fintype.card V : ℝ) / (2 * R) ≤ q) :
    Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
        (fun h => if q ≤ (cnt G (stOf G K S h) (K - 1) : ℝ) - 1 then 1 else 0) ≤
      ENNReal.ofReal (2002 * R * exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) *
        exp (-(K / 3000000))) := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  set B := 1001 * ((Fintype.card V : ℝ) - 1) *
    exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) * exp (-(K / 3000000))
  have hmain := lemma_9_3_slot S hK hlam hδ ht0 hmono hmesh hlo hhi hε hT
  have hmk : ENNReal.ofReal q * Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
      (fun h => if q ≤ (cnt G (stOf G K S h) (K - 1) : ℝ) - 1 then 1 else 0) ≤ ENNReal.ofReal B := by
    rw [← Ex_const_mul]
    refine le_trans (Ex_mono _ fun h => ?_) hmain
    split_ifs with hc
    · rw [mul_one]; exact ENNReal.ofReal_le_ofReal hc
    · simp
  have hqne : ENNReal.ofReal q ≠ 0 := by simp [hqpos]
  have hP : Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
      (fun h => if q ≤ (cnt G (stOf G K S h) (K - 1) : ℝ) - 1 then 1 else 0) ≤
        ENNReal.ofReal B / ENNReal.ofReal q := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hqne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmk
  refine hP.trans ?_
  rw [← ENNReal.ofReal_div_of_pos hqpos]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hqpos]
  have hE : 0 ≤ exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) * exp (-(K / 3000000)) := by
    positivity
  have h2R : (Fintype.card V : ℝ) ≤ 2 * R * q := by
    rw [div_le_iff₀ (by positivity)] at hq; linarith
  calc B = 1001 * ((Fintype.card V : ℝ) - 1) *
        (exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) * exp (-(K / 3000000))) := by
        simp only [B]; ring
    _ ≤ 1001 * (2 * R * q) * (exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) *
          exp (-(K / 3000000))) := by
        apply mul_le_mul_of_nonneg_right _ hE
        linarith
    _ = 2002 * R * exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) *
          exp (-(K / 3000000)) * q := by ring

end

end ExactMinCut.Section09

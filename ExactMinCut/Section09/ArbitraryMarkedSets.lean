import Mathlib
import ExactMinCut.Section09.Numerics

/-!
# §9.4 Arbitrary marked sets — the deterministic steps

Paper reference: §9.4 (unnumbered), displays (16)–(18) and the charging bound.

* `bound_17`: from the lower count deviation `S_i ≥ (1−δ) b_i t − ηK/8` (simultaneous form of
  (16) and Lemma 9.4), at physical times `t ≥ K/(4λ)` one gets (17) `b_i ≤ λ(S_i/(λt) + η)`, using
  that the rounding error `δ b_i t` is below `.002` (`b_i ≤ .74λ`, `t ≤ T_max`).
* `nonuseful_charge`: the charging argument. An index is useful if it has no marked acceptance or
  exactly one with `S_i ≤ u`. Charging cumulative marked acceptances at rate `1/2` below `u` and `1`
  above, `#{nonuseful} ≤ ½ min(Z, u) + max(0, Z − u) + 1` whenever the cumulative count is at most
  `Z`.
* `nonuseful_count`: with `u = (.49 − η)A`, `Z ≤ (.74 + η)A`, `A = λ t ≤ 2.004 K`, `η = 10⁻⁴`,
  at most `.9922806 K + 1` indices are nonuseful, hence at least `K/200` are useful (`K ≥ 1000`).
-/

namespace ExactMinCut.Section09

open Finset

/-! ### Inequality (17) -/

/-- **(17).** -/
theorem bound_17 {lam K δ η t b S : ℝ} (hlam : 0 < lam) (hK : 1000 ≤ K) (hη : η = 1 / 10 ^ 4)
    (hδ : δ = 1 / (1024 * K + 1)) (_hb0 : 0 ≤ b) (hb : b ≤ 74 / 100 * lam)
    (ht : K / (4 * lam) ≤ t) (htmax : t ≤ 2004 / 1000 * K / lam)
    (hdev : (1 - δ) * b * t - η * K / 8 ≤ S) :
    b ≤ lam * (S / (lam * t) + η) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  -- the rounding error `δ b t` is below `.002`
  have hround : δ * b * t ≤ 2 / 1000 := by
    have hbt : b * t ≤ 74 / 100 * (2004 / 1000) * K := by
      have h1 : b * t ≤ (74 / 100 * lam) * (2004 / 1000 * K / lam) :=
        mul_le_mul hb htmax ht0.le (by positivity)
      have h2 : (74 / 100 * lam) * (2004 / 1000 * K / lam) = 74 / 100 * (2004 / 1000) * K := by
        field_simp
      linarith
    have hK' : 0 < 1024 * K + 1 := by linarith
    rw [mul_assoc, hδ, one_div_mul_eq_div, div_le_iff₀ hK']
    nlinarith
  -- `ηλt ≥ ηK/4`
  have hlt : η * K / 4 ≤ η * (lam * t) := by
    have : K / 4 ≤ lam * t := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * lam)).1 ht
      linarith
    rw [hη]; nlinarith
  have habs := absorption_17 hK
  rw [← hη] at habs
  -- `b t ≤ S + ηλt`
  have hbt : b * t ≤ S + η * (lam * t) := by nlinarith
  have hrhs : lam * (S / (lam * t) + η) = (S + η * (lam * t)) / t := by
    field_simp
  rw [hrhs, le_div_iff₀ ht0]
  exact hbt

/-! ### The charging argument -/

/-- The charge `½ min(s, u) + max(0, s − u)`. -/
noncomputable def charge (u s : ℝ) : ℝ := 1 / 2 * min s u + max 0 (s - u)

lemma charge_mono (u : ℝ) : Monotone (charge u) := by
  intro a b hab
  unfold charge
  have := min_le_min_right u hab
  have := max_le_max (le_refl (0 : ℝ)) (sub_le_sub_right hab u)
  linarith

/-- Cumulative marked acceptances through the first `m` indices. -/
def cum (x : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ range m, x i

/-- An index is useful: no marked acceptance, or exactly one with `S_i ≤ u`. -/
def UsefulArb (x : ℕ → ℕ) (u : ℝ) (i : ℕ) : Prop := x i = 0 ∨ (x i = 1 ∧ (cum x (i + 1) : ℝ) ≤ u)

open Classical in
/-- **The charging bound.** -/
theorem nonuseful_charge (x : ℕ → ℕ) {u : ℝ} (hu : 0 ≤ u) (K : ℕ) :
    (((range K).filter fun i => ¬UsefulArb x u i).card : ℝ) ≤
      charge u (cum x K) + (if u < (cum x K : ℝ) then 1 else 0) := by
  induction K with
  | zero =>
    simp only [range_zero, filter_empty, card_empty, Nat.cast_zero, cum, sum_empty, charge]
    split_ifs <;> simp [hu]
  | succ m ih =>
    rw [Finset.range_add_one, filter_insert]
    have hT : (cum x (m + 1) : ℝ) = cum x m + x m := by
      simp [cum, sum_range_succ]
    have hmono := charge_mono u (show (cum x m : ℝ) ≤ cum x (m + 1) by rw [hT]; simp)
    have hind : (if u < (cum x m : ℝ) then (1 : ℝ) else 0) ≤
        (if u < (cum x (m + 1) : ℝ) then 1 else 0) := by
      split_ifs with h1 h2 <;> try norm_num
      exact absurd (lt_of_lt_of_le h1 (by rw [hT]; simp)) h2
    have hnot : m ∉ (range m).filter fun i => ¬UsefulArb x u i := by simp
    by_cases hU : ¬UsefulArb x u m
    · -- nonuseful step
      rw [ite_eq_left hU, card_insert_of_notMem hnot]
      push_cast
      have hx : 1 ≤ x m := by
        by_contra h; push Not at h; exact hU (Or.inl (by omega))
      set T := (cum x m : ℝ)
      set T' := (cum x (m + 1) : ℝ)
      have hxr : (1 : ℝ) ≤ x m := by exact_mod_cast hx
      unfold charge at ih ⊢
      rcases le_or_gt T' u with h1 | h1
      · -- below the threshold: at least two acceptances
        have hx2 : 2 ≤ x m := by
          by_contra h; push Not at h
          exact hU (Or.inr ⟨by omega, h1⟩)
        have hx2r : (2 : ℝ) ≤ x m := by exact_mod_cast hx2
        have hTu : T ≤ u := by linarith [hT]
        rw [ite_eq_right (not_lt.2 hTu), min_eq_left hTu, max_eq_left (by linarith)] at ih
        rw [ite_eq_right (not_lt.2 h1), min_eq_left h1, max_eq_left (by linarith)]
        linarith
      · rcases le_or_gt T u with h2 | h2
        · -- the crossing step: the indicator supplies the extra unit
          rw [ite_eq_right (not_lt.2 h2)] at ih
          rw [ite_eq_left h1]
          have := charge_mono u (show T ≤ T' by linarith)
          unfold charge at this
          linarith
        · -- above the threshold: at least one acceptance at rate one
          rw [ite_eq_left h2, min_eq_right h2.le, max_eq_right (by linarith)] at ih
          rw [ite_eq_left h1, min_eq_right h1.le, max_eq_right (by linarith)]
          linarith
    · -- useful step
      rw [ite_eq_right hU]
      linarith

open Classical in
/-- **Nonuseful count for a set of capacity at most `.74λ`.** -/
theorem nonuseful_count (x : ℕ → ℕ) {K : ℕ} {A Z η : ℝ} (hA : 0 ≤ A) (hη : η = 1 / 10 ^ 4)
    (hZ : Z ≤ (74 / 100 + η) * A) (hcum : (cum x K : ℝ) ≤ Z) (hAK : A ≤ 2004 / 1000 * K) :
    (((range K).filter fun i => ¬UsefulArb x ((49 / 100 - η) * A) i).card : ℝ) ≤
      9922806 / 10 ^ 7 * K + 1 := by
  classical
  have hu : 0 ≤ (49 / 100 - η) * A := mul_nonneg (by rw [hη]; norm_num) hA
  have h := nonuseful_charge x hu K
  have hZ0 : 0 ≤ Z := le_trans (Nat.cast_nonneg _) hcum
  have h1 : charge ((49 / 100 - η) * A) (cum x K) ≤ charge ((49 / 100 - η) * A) Z :=
    charge_mono _ hcum
  have h2 : (if (49 / 100 - η) * A < (cum x K : ℝ) then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have h3 := arbitrary_charge hA (by rw [hη]; norm_num) (by rw [hη]; norm_num) hZ hZ0
  unfold charge at h1 h
  have h4 : (495 / 1000 + 3 / 2 * η) * A ≤ 9922806 / 10 ^ 7 * K := by
    rw [hη]
    have := arbitrary_074_count
    nlinarith
  linarith

end ExactMinCut.Section09

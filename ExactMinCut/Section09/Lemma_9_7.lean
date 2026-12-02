import Mathlib

/-!
# Lemma 9.7 (useful-index count)

Paper reference: Section 9.5, Lemma 9.7, its proof, the potential (22), and Figure 2.

**Setting** (after Lemmas 9.5 and 9.6). Let `ℓ` be the length of the positive prefix of target
acceptance counts `x₁, …, x_ℓ ≥ 1`, `S_i = x₁ + ⋯ + x_i`, `Z` the number of target occurrences
(`S_ℓ ≤ Z`), `h ≥ 0` the slack. With `D_i = Z - i` and `Y'_i = S_i - i + h`, a prefix index `i` is
*useful* when `x_i = 1` and `Y'_i ≤ β₁ D_i`, or `x_i = 2` and `Y'_i ≤ β₀ D_i`, where `β₀ = 49/100`,
`β₁ = 37/50` (these are the antecedents of (19)). Indices after the prefix have no target
acceptance and are useful by definition.

**Combinatorial core** (`nonuseful_card_le`): the number of non-useful prefix indices is at most
`(1 - p) Z + h + 2` with `p = 11026/21663`. The proof is the paper's: the convex potential
`Φ(D, Y') = max {p D + (p/2) Y', b (D + Y'), Y'}`, `b = 37/87`, loses at most one per useful step and
per threshold-crossing step (at most one crossing for each of `β₀`, `β₁`), and loses nothing on any
other non-useful step.

**Lemma 9.7** (`lemma_9_7`): if moreover `K ≥ 1000`, `ℓ ≤ K`, `h = K/1000` and `Z ≤ 2.01 K`, then at
least `K/100` of the `K` indices are useful.

We index steps from `0`: step `j < ℓ` is the paper's index `j + 1`, and quantities "after `k`
steps" are the paper's quantities at index `k`.
-/

namespace ExactMinCut.Section09

open Finset

/-- The constant `p = 11026/21663`. -/
noncomputable def pC : ℝ := 11026 / 21663
/-- The constant `b = 37/87`. -/
noncomputable def bC : ℝ := 37 / 87
/-- `β₀ = 49/100`. -/
noncomputable def β₀ : ℝ := 49 / 100
/-- `β₁ = 37/50`. -/
noncomputable def β₁ : ℝ := 37 / 50

/-- The convex potential (22). -/
noncomputable def Φ (D Y : ℝ) : ℝ := max (max (pC * D + pC / 2 * Y) (bC * (D + Y))) Y

/-- The paper's claim "the active expression changes when `Y'/D` passes `β₀`": the first piece is
dominated by the second exactly beyond `β₀`, i.e. `(p - b) = β₀ (b - p/2)`. -/
lemma breakpoint₀ : pC - bC = β₀ * (bC - pC / 2) := by
  simp only [pC, bC, β₀]; norm_num

/-- … and the second is dominated by the third beyond `β₁`: `b = β₁ (1 - b)`. -/
lemma breakpoint₁ : bC = β₁ * (1 - bC) := by simp only [bC, β₁]; norm_num

/-- `a = 1 - p = 10637/21663`, as displayed in the paper. -/
lemma one_sub_pC : 1 - pC = 10637 / 21663 := by simp only [pC]; norm_num

/-- Every step with at least one acceptance loses at most one unit of potential. -/
lemma Φ_step_ge_sub_one (D Y : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Φ D Y - 1 ≤ Φ (D - 1) (Y + x - 1) := by
  have hp0 : 0 ≤ pC := by simp only [pC]; norm_num
  have hp1 : pC ≤ 1 := by simp only [pC]; norm_num
  have hb0 : 0 ≤ bC := by simp only [bC]; norm_num
  have hb1 : bC ≤ 1 := by simp only [bC]; norm_num
  unfold Φ
  have e1 : pC * D + pC / 2 * Y - 1 ≤ pC * (D - 1) + pC / 2 * (Y + x - 1) := by nlinarith
  have e2 : bC * (D + Y) - 1 ≤ bC * (D - 1 + (Y + x - 1)) := by nlinarith
  have e3 : Y - 1 ≤ Y + x - 1 := by linarith
  rw [sub_le_iff_le_add]
  refine max_le (max_le ?_ ?_) ?_
  · have := le_max_left (pC * (D - 1) + pC / 2 * (Y + x - 1)) (bC * (D - 1 + (Y + x - 1)))
    have := le_max_left (max (pC * (D - 1) + pC / 2 * (Y + x - 1)) (bC * (D - 1 + (Y + x - 1))))
      (Y + x - 1)
    linarith
  · have := le_max_right (pC * (D - 1) + pC / 2 * (Y + x - 1)) (bC * (D - 1 + (Y + x - 1)))
    have := le_max_left (max (pC * (D - 1) + pC / 2 * (Y + x - 1)) (bC * (D - 1 + (Y + x - 1))))
      (Y + x - 1)
    linarith
  · have := le_max_right (max (pC * (D - 1) + pC / 2 * (Y + x - 1)) (bC * (D - 1 + (Y + x - 1))))
      (Y + x - 1)
    linarith

/-- A step with at least three acceptances does not decrease any affine piece. -/
lemma Φ_step_ge_of_three (D Y : ℝ) {x : ℝ} (hx : 3 ≤ x) : Φ D Y ≤ Φ (D - 1) (Y + x - 1) := by
  have hp0 : 0 ≤ pC := by simp only [pC]; norm_num
  have hb0 : 0 ≤ bC := by simp only [bC]; norm_num
  unfold Φ
  refine max_le_max (max_le_max ?_ ?_) ?_
  · nlinarith
  · nlinarith
  · linarith

/-- A two-acceptance step starting strictly beyond the first threshold does not decrease `Φ`. -/
lemma Φ_step_ge_of_two (D Y : ℝ) (hY : β₀ * D < Y) : Φ D Y ≤ Φ (D - 1) (Y + 2 - 1) := by
  have h12 : pC * D + pC / 2 * Y ≤ bC * (D + Y) := by
    have hb := breakpoint₀
    have hpos : 0 < bC - pC / 2 := by simp only [bC, pC]; norm_num
    have : (pC - bC) * D ≤ (bC - pC / 2) * Y := by
      rw [hb]; nlinarith
    nlinarith
  unfold Φ
  rw [max_eq_right h12]
  have : bC * (D + Y) = bC * (D - 1 + (Y + 2 - 1)) := by ring
  rw [this]
  exact max_le_max (le_max_right _ _) (by linarith)

/-- A one-acceptance step starting strictly beyond the second threshold does not change the
active third piece. -/
lemma Φ_step_ge_of_one (D Y : ℝ) (hD : 0 ≤ D) (hY : β₁ * D < Y) :
    Φ D Y ≤ Φ (D - 1) (Y + 1 - 1) := by
  have h23 : bC * (D + Y) ≤ Y := by
    have hb := breakpoint₁
    have : bC * D ≤ (1 - bC) * Y := by
      have h1b : 0 < 1 - bC := by simp only [bC]; norm_num
      calc bC * D = β₁ * (1 - bC) * D := by rw [← hb]
        _ = (1 - bC) * (β₁ * D) := by ring
        _ ≤ (1 - bC) * Y := by nlinarith
    linarith
  have h13 : pC * D + pC / 2 * Y ≤ bC * (D + Y) := by
    have hb := breakpoint₀
    have hpos : 0 < bC - pC / 2 := by simp only [bC, pC]; norm_num
    have hβ : β₀ * D ≤ β₁ * D := by
      apply mul_le_mul_of_nonneg_right _ hD; simp only [β₀, β₁]; norm_num
    have : (pC - bC) * D ≤ (bC - pC / 2) * Y := by rw [hb]; nlinarith
    nlinarith
  unfold Φ
  rw [max_eq_right h13, max_eq_right h23]
  have : Y + 1 - 1 = Y := by ring
  rw [this]
  exact le_max_right _ _

/-! ### The prefix process -/

section Prefix

open scoped Classical

variable (Z h : ℝ) (x : ℕ → ℕ)

/-- Cumulative accepted count after `k` steps. -/
noncomputable def S (k : ℕ) : ℝ := ∑ j ∈ range k, (x j : ℝ)

/-- `D` after `k` steps. -/
noncomputable def Dv (k : ℕ) : ℝ := Z - k

/-- `Y'` after `k` steps. -/
noncomputable def Yv (k : ℕ) : ℝ := S x k - k + h

/-- Step `j` (paper index `j + 1`) is useful. -/
def Useful (j : ℕ) : Prop :=
  (x j = 1 ∧ Yv h x (j + 1) ≤ β₁ * Dv Z (j + 1)) ∨ (x j = 2 ∧ Yv h x (j + 1) ≤ β₀ * Dv Z (j + 1))

/-- Step `j` crosses threshold `β`. -/
def Crosses (β : ℝ) (j : ℕ) : Prop :=
  Yv h x j ≤ β * Dv Z j ∧ β * Dv Z (j + 1) < Yv h x (j + 1)

/-- Step `j` is charged one unit: it is useful or crosses one of the two thresholds. -/
def Bad (j : ℕ) : Prop :=
  Useful Z h x j ∨ Crosses Z h x β₀ j ∨ Crosses Z h x β₁ j

lemma S_succ (k : ℕ) : S x (k + 1) = S x k + x k := by simp [S, sum_range_succ]

/-- `Y' - β D` is nondecreasing along the positive prefix. -/
lemma Yv_sub_mono {β : ℝ} (hβ : 0 ≤ β) {ℓ : ℕ} (hx : ∀ j < ℓ, 1 ≤ x j) :
    ∀ {i k : ℕ}, i ≤ k → k ≤ ℓ → Yv h x i - β * Dv Z i ≤ Yv h x k - β * Dv Z k := by
  intro i k hik hkℓ
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    have := ih (by omega)
    have hxk : (1 : ℝ) ≤ x k := by exact_mod_cast hx k (by omega)
    simp only [Yv, Dv, S_succ] at this ⊢
    push_cast
    nlinarith

/-- At most one step crosses a given nonnegative threshold. -/
lemma crosses_card_le_one {β : ℝ} (hβ : 0 ≤ β) {ℓ : ℕ} (hx : ∀ j < ℓ, 1 ≤ x j) :
    ((range ℓ).filter (Crosses Z h x β)).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_range, Crosses] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hab | hab
  · have := Yv_sub_mono (Z := Z) (h := h) (x := x) hβ hx (i := a + 1) (k := b) (by omega) (by omega)
    linarith [ha.2.2, hb.2.1]
  · have := Yv_sub_mono (Z := Z) (h := h) (x := x) hβ hx (i := b + 1) (k := a) (by omega) (by omega)
    linarith [hb.2.2, ha.2.1]

/-- **Combinatorial core of Lemma 9.7.** The number of non-useful prefix indices is at most
`(1 - p) Z + h + 2`. -/
theorem nonuseful_card_le {ℓ : ℕ} (hx : ∀ j < ℓ, 1 ≤ x j) (hSZ : S x ℓ ≤ Z) (hh : 0 ≤ h) :
    (((range ℓ).filter fun j => ¬ Useful Z h x j).card : ℝ) ≤ (1 - pC) * Z + h + 2 := by
  classical
  -- `S k ≥ k` and `D k ≥ 0` along the prefix
  have hSk : ∀ k ≤ ℓ, (k : ℝ) ≤ S x k := by
    intro k hk
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [S_succ]; push_cast
      have := ih (by omega)
      have : (1 : ℝ) ≤ x k := by exact_mod_cast hx k (by omega)
      linarith
  have hSmono : ∀ k ≤ ℓ, S x k ≤ S x ℓ := by
    intro k hk
    apply sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk)
    intro i _ _; positivity
  have hD : ∀ k ≤ ℓ, 0 ≤ Dv Z k := by
    intro k hk; simp only [Dv]; linarith [hSk k hk, hSmono k hk]
  -- the bad steps: useful or crossing
  have hstep : ∀ k < ℓ, ¬ Bad Z h x k → Φ (Dv Z k) (Yv h x k) ≤ Φ (Dv Z (k + 1)) (Yv h x (k + 1)) := by
    intro k hk hnb
    simp only [Bad, not_or] at hnb
    obtain ⟨hnu, hnc0, hnc1⟩ := hnb
    have hDsucc : Dv Z (k + 1) = Dv Z k - 1 := by simp only [Dv]; push_cast; ring
    have hYsucc : Yv h x (k + 1) = Yv h x k + (x k : ℝ) - 1 := by
      simp only [Yv, S_succ]; push_cast; ring
    rw [hDsucc, hYsucc]
    have hxk := hx k hk
    rcases Nat.lt_or_ge (x k) 3 with h3 | h3
    · interval_cases hxv : x k
      · -- one acceptance
        have hbeyond : β₁ * Dv Z (k + 1) < Yv h x (k + 1) := by
          by_contra hc; push Not at hc; exact hnu (Or.inl ⟨hxv, hc⟩)
        have hprev : β₁ * Dv Z k < Yv h x k := by
          simp only [Crosses, not_and, not_lt] at hnc1
          by_contra hc; push Not at hc
          have := hnc1 hc; linarith
        push_cast
        exact Φ_step_ge_of_one _ _ (hD k hk.le) hprev
      · -- two acceptances
        have hbeyond : β₀ * Dv Z (k + 1) < Yv h x (k + 1) := by
          by_contra hc; push Not at hc; exact hnu (Or.inr ⟨hxv, hc⟩)
        have hprev : β₀ * Dv Z k < Yv h x k := by
          simp only [Crosses, not_and, not_lt] at hnc0
          by_contra hc; push Not at hc
          have := hnc0 hc; linarith
        push_cast
        exact Φ_step_ge_of_two _ _ hprev
    · exact Φ_step_ge_of_three _ _ (by exact_mod_cast h3)
  -- telescoping: `Φ_k ≥ Φ_0 - #bad steps among the first k`
  have htel : ∀ k ≤ ℓ, Φ (Dv Z 0) (Yv h x 0) - ((range k).filter (Bad Z h x)).card ≤
      Φ (Dv Z k) (Yv h x k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ih := ih (by omega)
      rw [Finset.range_add_one, filter_insert]
      by_cases hb : Bad Z h x k
      · rw [ite_eq_left hb]
        have hnot : k ∉ (range k).filter (Bad Z h x) := by simp
        rw [card_insert_of_notMem hnot]
        have hDsucc : Dv Z (k + 1) = Dv Z k - 1 := by simp only [Dv]; push_cast; ring
        have hYsucc : Yv h x (k + 1) = Yv h x k + (x k : ℝ) - 1 := by
          simp only [Yv, S_succ]; push_cast; ring
        have := Φ_step_ge_sub_one (Dv Z k) (Yv h x k) (x := (x k : ℝ))
          (by exact_mod_cast hx k (by omega))
        rw [← hDsucc, ← hYsucc] at this
        push_cast
        linarith
      · rw [ite_eq_right hb]
        have := hstep k (by omega) hb
        linarith
  have hfin := htel ℓ le_rfl
  -- bound the bad-step count
  have hbadcard : (((range ℓ).filter (Bad Z h x)).card : ℝ) ≤
      ((range ℓ).filter (Useful Z h x)).card + 2 := by
    have h0 := crosses_card_le_one (Z := Z) (h := h) (x := x) (β := β₀) (by simp only [β₀]; norm_num) hx
    have h1 := crosses_card_le_one (Z := Z) (h := h) (x := x) (β := β₁) (by simp only [β₁]; norm_num) hx
    have hsub : (range ℓ).filter (Bad Z h x) ⊆ (range ℓ).filter (Useful Z h x) ∪
        ((range ℓ).filter (Crosses Z h x β₀) ∪ (range ℓ).filter (Crosses Z h x β₁)) := by
      intro j hj
      simp only [Bad, mem_filter, mem_union] at hj ⊢
      tauto
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := this.trans (Nat.add_le_add_left (card_union_le _ _) _)
    have : ((range ℓ).filter (Bad Z h x)).card ≤ ((range ℓ).filter (Useful Z h x)).card + 2 := by omega
    exact_mod_cast this
  -- initial and final potential bounds
  have hinit : pC * Z ≤ Φ (Dv Z 0) (Yv h x 0) := by
    have hp0 : 0 ≤ pC := by simp only [pC]; norm_num
    unfold Φ
    have : pC * Z ≤ pC * Dv Z 0 + pC / 2 * Yv h x 0 := by
      simp only [Dv, Yv, S]; simp; nlinarith
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
  have hfinal : Φ (Dv Z ℓ) (Yv h x ℓ) ≤ Dv Z ℓ + h := by
    have hDℓ := hD ℓ le_rfl
    have hYℓ : Yv h x ℓ ≤ Dv Z ℓ + h := by simp only [Yv, Dv]; linarith
    have hYℓ0 : 0 ≤ Yv h x ℓ := by simp only [Yv]; linarith [hSk ℓ le_rfl]
    unfold Φ
    refine max_le (max_le ?_ ?_) hYℓ
    · simp only [pC]; nlinarith
    · simp only [bC]; nlinarith
  -- counting identity: nonuseful = ℓ - useful
  have hsplit : ((range ℓ).filter fun j => ¬ Useful Z h x j).card +
      ((range ℓ).filter (Useful Z h x)).card = ℓ := by
    rw [add_comm, card_filter_add_card_filter_not, card_range]
  have hsplitR : (((range ℓ).filter fun j => ¬ Useful Z h x j).card : ℝ) =
      ℓ - ((range ℓ).filter (Useful Z h x)).card := by
    have : (((range ℓ).filter fun j => ¬ Useful Z h x j).card : ℝ) +
        ((range ℓ).filter (Useful Z h x)).card = ℓ := by exact_mod_cast hsplit
    linarith
  rw [hsplitR]
  have hDℓ : Dv Z ℓ = Z - ℓ := rfl
  have key : pC * Z - (((range ℓ).filter (Useful Z h x)).card : ℝ) - 2 ≤ Z - ℓ + h := by
    linarith [hfin, hbadcard, hinit, hfinal, hDℓ]
  have : (1 - pC) * Z = Z - pC * Z := by ring
  rw [this]
  linarith

/-- The numerical comparison in the proof of Lemma 9.7:
`(1 - p) · 201/100 + 1/1000 = 7134011/7221000 < 0.988`. -/
lemma numeric_9_7 : (1 - pC) * (201 / 100) + 1 / 1000 = 7134011 / 7221000 ∧
    (7134011 / 7221000 : ℝ) < 988 / 1000 := by
  simp only [pC]; constructor <;> norm_num

/-- **Lemma 9.7 (useful-index count).** On the concentration events (`Z ≤ 2.01 K`, the antecedents
of (19) being the usefulness test) with `K ≥ 1000`, `h = K/1000` and a positive prefix of length
`ℓ ≤ K`, at least `K/100` of the `K` indices are useful. Indices `j ≥ ℓ` (beyond the positive
prefix) have no target acceptance and count as useful. -/
theorem lemma_9_7 {K ℓ : ℕ} (hK : 1000 ≤ K) (hℓ : ℓ ≤ K) (hx : ∀ j < ℓ, 1 ≤ x j)
    (hSZ : S x ℓ ≤ Z) (hh : h = (K : ℝ) / 1000) (hZ : Z ≤ 201 / 100 * K) :
    (K : ℝ) / 100 ≤
      (((range ℓ).filter (Useful Z h x)).card + (K - ℓ) : ℕ) := by
  classical
  have hcore := nonuseful_card_le Z h x hx hSZ (by rw [hh]; positivity)
  have hsplit : ((range ℓ).filter fun j => ¬ Useful Z h x j).card +
      ((range ℓ).filter (Useful Z h x)).card = ℓ := by
    rw [add_comm, card_filter_add_card_filter_not, card_range]
  have hKR : (1000 : ℝ) ≤ K := by exact_mod_cast hK
  have hp : (1 - pC) = 10637 / 21663 := one_sub_pC
  have hcast : (((((range ℓ).filter (Useful Z h x)).card + (K - ℓ) : ℕ)) : ℝ) =
      K - ((range ℓ).filter fun j => ¬ Useful Z h x j).card := by
    have : ((range ℓ).filter (Useful Z h x)).card + (K - ℓ) +
        ((range ℓ).filter fun j => ¬ Useful Z h x j).card = K := by omega
    have : ((((range ℓ).filter (Useful Z h x)).card + (K - ℓ) : ℕ) : ℝ) +
        ((range ℓ).filter fun j => ¬ Useful Z h x j).card = K := by exact_mod_cast this
    linarith
  rw [hcast]
  rw [hp] at hcore
  linarith [hh]

end Prefix

end ExactMinCut.Section09

import Mathlib

/-!
# Range minima with blocks, bit-mask stacks and a sparse table (mathematics)

Paper reference: §5.1 (linear-time least common ancestors, [10, §5]); this is the range-minimum
half. Pure mathematics for the planned machine program (not yet written).

* `RMin f a c m`: `m` is the minimum of `f` over `[a, c]`; `RMin.single`, `RMin.combine`
  (two overlapping or adjacent ranges).
* `mask S = ∑_{r ∈ S} 2^r`: `mask_lt`, `log_mask` (the highest element is `Nat.log 2`),
  `pval_mask` (the lowest element is `padicValNat 2`), `mask_div` (shifting right), and the
  table recurrences `log_rec`, `pval_rec`.
* `stk C b j`: the relative positions `r ≤ j mod b` of the strict suffix minima of `C` on
  `[j − j mod b, j]` (the monotone stack of the block of `j`). `stk_inblock`: the minimum of `C`
  over `[i, j]` (same block) sits at the least element of `stk C b j` that is `≥ i mod b`;
  `stk_succ`, `stk_start`: the stack update from `j` to `j + 1`.
-/

namespace ExactMinCut.Model.Programs.LinLCA

open Finset Classical

noncomputable section

/-! ### Range minima -/

/-- `m` is the minimum of `f` over `[a, c]`. -/
def RMin (f : ℕ → ℕ) (a c m : ℕ) : Prop :=
  (∀ i, a ≤ i → i ≤ c → m ≤ f i) ∧ ∃ i, a ≤ i ∧ i ≤ c ∧ f i = m

lemma RMin.single (f : ℕ → ℕ) (i : ℕ) : RMin f i i (f i) :=
  ⟨fun j h1 h2 => by rw [show j = i by omega], i, le_rfl, le_rfl, rfl⟩

/-- Two ranges that overlap or touch. -/
lemma RMin.combine {f : ℕ → ℕ} {a c a' c' m1 m2 : ℕ} (h1 : RMin f a c m1) (h2 : RMin f a' c' m2)
    (ha : a ≤ a') (hm : a' ≤ c + 1) (hc : c ≤ c') : RMin f a c' (min m1 m2) := by
  obtain ⟨l1, i1, hi1, hi1', e1⟩ := h1
  obtain ⟨l2, i2, hi2, hi2', e2⟩ := h2
  refine ⟨fun i h h' => ?_, ?_⟩
  · by_cases hi : i ≤ c
    · exact le_trans (min_le_left _ _) (l1 i h hi)
    · exact le_trans (min_le_right _ _) (l2 i (by omega) h')
  · rcases le_total m1 m2 with h | h
    · exact ⟨i1, hi1, by omega, by rw [e1, min_eq_left h]⟩
    · exact ⟨i2, by omega, hi2', by rw [e2, min_eq_right h]⟩

lemma RMin.unique {f : ℕ → ℕ} {a c m m' : ℕ} (h : RMin f a c m) (h' : RMin f a c m') : m = m' := by
  obtain ⟨l, i, hi, hi', e⟩ := h
  obtain ⟨l', i', hj, hj', e'⟩ := h'
  have := l i' hj hj'; have := l' i hi hi'; omega

/-! ### Bit masks of finite sets -/

/-- The bit mask of a finite set. -/
def mask (S : Finset ℕ) : ℕ := ∑ r ∈ S, 2 ^ r

lemma sum_range_pow (k : ℕ) : ∑ r ∈ range k, 2 ^ r + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

lemma mask_lt {S : Finset ℕ} {M : ℕ} (h : ∀ r ∈ S, r < M) : mask S < 2 ^ M := by
  have hsub : S ⊆ range M := fun r hr => mem_range.2 (h r hr)
  have := sum_le_sum_of_subset (f := fun r => 2 ^ r) hsub
  have := sum_range_pow M
  unfold mask; omega

lemma mask_insert {S : Finset ℕ} {t : ℕ} (ht : t ∉ S) : mask (insert t S) = mask S + 2 ^ t := by
  unfold mask; rw [sum_insert ht, add_comm]

lemma mask_empty : mask ∅ = 0 := by simp [mask]

lemma mask_eq_zero {S : Finset ℕ} : mask S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have := single_le_sum (f := fun r => 2 ^ r) (fun _ _ => Nat.zero_le _) hr
    unfold mask at h
    have : 0 < 2 ^ r := by positivity
    omega
  · rintro rfl; exact mask_empty

lemma log_mask {S : Finset ℕ} (hS : S.Nonempty) : Nat.log 2 (mask S) = S.max' hS := by
  set M := S.max' hS
  have hM : M ∈ S := max'_mem S hS
  have hle : 2 ^ M ≤ mask S := single_le_sum (f := fun r => 2 ^ r) (fun _ _ => Nat.zero_le _) hM
  have hlt : mask S < 2 ^ (M + 1) := mask_lt fun r hr => Nat.lt_succ_of_le (le_max' S r hr)
  exact Nat.log_eq_of_pow_le_of_lt_pow hle hlt

/-- Removing the maximum. -/
lemma mask_erase_max {S : Finset ℕ} (hS : S.Nonempty) :
    mask (S.erase (S.max' hS)) + 2 ^ (S.max' hS) = mask S := by
  unfold mask
  rw [← sum_erase_add _ _ (max'_mem S hS)]

/-- Shifting a mask right. -/
lemma mask_div (S : Finset ℕ) (s : ℕ) :
    mask S / 2 ^ s = mask ((S.filter (s ≤ ·)).image (· - s)) := by
  have hsplit : mask S = mask (S.filter (· < s)) + 2 ^ s * mask ((S.filter (s ≤ ·)).image (· - s)) := by
    unfold mask
    rw [← sum_filter_add_sum_filter_not S (· < s), mul_sum, sum_image (by
      intro x hx y hy hxy
      simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only at hxy; omega)]
    congr 1
    refine sum_congr (by ext; simp) fun r hr => ?_
    simp only [mem_filter] at hr
    rw [← pow_add]; congr 1; omega
  have hlow : mask (S.filter (· < s)) < 2 ^ s := mask_lt fun r hr => (mem_filter.1 hr).2
  rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]

/-- The lowest element is the `2`-adic valuation. -/
lemma pval_mask {S : Finset ℕ} (hS : S.Nonempty) : padicValNat 2 (mask S) = S.min' hS := by
  set t := S.min' hS
  have ht : t ∈ S := min'_mem S hS
  have hrest : ∀ r ∈ S.erase t, t + 1 ≤ r := fun r hr => by
    have h1 := min'_le S r (mem_of_mem_erase hr)
    have h2 := ne_of_mem_erase hr
    omega
  have hdecomp : mask S = 2 ^ t * (1 + 2 * ∑ r ∈ S.erase t, 2 ^ (r - t - 1)) := by
    unfold mask
    rw [← add_sum_erase _ _ ht, mul_add, mul_one, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have := hrest r hr
    rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
  rw [hdecomp, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow]
  have : padicValNat 2 (1 + 2 * ∑ r ∈ S.erase t, 2 ^ (r - t - 1)) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    omega
  rw [this, add_zero]

/-- The lowest element `≥ s`, read from the shifted mask. -/
lemma pval_mask_div {S : Finset ℕ} {s : ℕ} (h : (S.filter (s ≤ ·)).Nonempty) :
    padicValNat 2 (mask S / 2 ^ s) + s = (S.filter (s ≤ ·)).min' h := by
  rw [mask_div]
  have hne : ((S.filter (s ≤ ·)).image (· - s)).Nonempty := h.image _
  rw [pval_mask hne]
  have hm := min'_mem _ hne
  obtain ⟨r, hr, hr'⟩ := mem_image.1 hm
  have hrs : s ≤ r := (mem_filter.1 hr).2
  have h1 : (S.filter (s ≤ ·)).min' h ≤ r := min'_le _ _ hr
  have h2 := min'_mem _ h
  have h3 : ((S.filter (s ≤ ·)).image (· - s)).min' hne ≤ (S.filter (s ≤ ·)).min' h - s :=
    min'_le _ _ (mem_image.2 ⟨_, h2, rfl⟩)
  have h4 : s ≤ (S.filter (s ≤ ·)).min' h := (mem_filter.1 h2).2
  omega

/-- The table recurrence of `padicValNat 2`. -/
lemma pval_rec (x : ℕ) :
    padicValNat 2 x = if x % 2 = 1 ∨ x = 0 then 0 else padicValNat 2 (x / 2) + 1 := by
  split_ifs with h
  · rcases h with h | rfl
    · exact padicValNat.eq_zero_of_not_dvd (by omega)
    · simp
  · push Not at h
    have hx : x = 2 * (x / 2) := by omega
    have hx2 : x / 2 ≠ 0 := by omega
    conv_lhs => rw [hx]
    rw [padicValNat.mul (by norm_num) hx2, padicValNat_self, add_comm]

/-- The table recurrence of `Nat.log 2`. -/
lemma log_rec (x : ℕ) : Nat.log 2 x = if x ≤ 1 then 0 else Nat.log 2 (x / 2) + 1 := by
  split_ifs with h
  · interval_cases x <;> simp
  · rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]

/-! ### The monotone stack of a block -/

variable (C : ℕ → ℕ) (b : ℕ)

/-- The relative positions `r ≤ j mod b` that are strict suffix minima of `C` on
`[j − j mod b, j]`. -/
def stk (j : ℕ) : Finset ℕ :=
  (range (j % b + 1)).filter fun r =>
    ∀ r', r < r' → r' ≤ j % b → C (j - j % b + r) < C (j - j % b + r')

variable {C b}

lemma mem_stk {j r : ℕ} : r ∈ stk C b j ↔ r ≤ j % b ∧
    ∀ r', r < r' → r' ≤ j % b → C (j - j % b + r) < C (j - j % b + r') := by
  simp [stk]

lemma stk_self (j : ℕ) : j % b ∈ stk C b j :=
  mem_stk.2 ⟨le_rfl, fun r' h1 h2 => absurd h2 (by omega)⟩

lemma stk_nonempty (j : ℕ) : (stk C b j).Nonempty := ⟨_, stk_self j⟩

lemma stk_le {j r : ℕ} (h : r ∈ stk C b j) : r ≤ j % b := (mem_stk.1 h).1

lemma stk_mono {j r r' : ℕ} (h : r ∈ stk C b j) (h' : r' ∈ stk C b j) (hr : r < r') :
    C (j - j % b + r) < C (j - j % b + r') :=
  (mem_stk.1 h).2 r' hr (stk_le h')

lemma stk_max (j : ℕ) : (stk C b j).max' (stk_nonempty j) = j % b :=
  le_antisymm (stk_le (max'_mem _ _)) (le_max' _ _ (stk_self j))

/-- **In-block minimum.** For `j − j mod b ≤ i ≤ j`, the minimum of `C` over `[i, j]` is `C` at
the least stack element `≥ i − (j − j mod b)`. -/
lemma stk_inblock {i j : ℕ} (hi1 : j - j % b ≤ i) (hi2 : i ≤ j)
    (h : ((stk C b j).filter (i - (j - j % b) ≤ ·)).Nonempty) :
    RMin C i j (C (j - j % b + ((stk C b j).filter (i - (j - j % b) ≤ ·)).min' h)) := by
  set st := j - j % b with hst
  set F := (stk C b j).filter (i - st ≤ ·) with hF
  set r0 := F.min' h
  have hr0 : r0 ∈ F := min'_mem F h
  have hr0s : r0 ∈ stk C b j := (mem_filter.1 hr0).1
  have hr0i : i - st ≤ r0 := (mem_filter.1 hr0).2
  have hr0j : r0 ≤ j % b := stk_le hr0s
  have hjst : st + j % b = j := by have := Nat.mod_le j b; omega
  -- the minimum value over `[i, j]`, attained at its last occurrence `k`
  have hne : ((Finset.Icc i j).image C).Nonempty := (nonempty_Icc.2 hi2).image C
  set m0 := ((Finset.Icc i j).image C).min' hne
  have hm0 : ∀ k, i ≤ k → k ≤ j → m0 ≤ C k := fun k h1 h2 =>
    min'_le _ _ (mem_image.2 ⟨k, mem_Icc.2 ⟨h1, h2⟩, rfl⟩)
  have hK : ((Finset.Icc i j).filter fun k => C k = m0).Nonempty := by
    obtain ⟨k, hk, hk'⟩ := mem_image.1 (min'_mem _ hne)
    exact ⟨k, mem_filter.2 ⟨hk, hk'⟩⟩
  set k := ((Finset.Icc i j).filter fun k => C k = m0).max' hK
  have hk := max'_mem _ hK
  simp only [mem_filter, mem_Icc] at hk
  obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
  have hklast : ∀ k', k < k' → k' ≤ j → m0 < C k' := by
    intro k' h1 h2
    rcases lt_or_eq_of_le (hm0 k' (by omega) h2) with h | h
    · exact h
    · have : k' ≤ k := le_max' _ _ (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, h2⟩, h.symm⟩)
      omega
  -- `k` is on the stack
  have hks : k - st ∈ stk C b j := by
    refine mem_stk.2 ⟨by omega, fun r' h1 h2 => ?_⟩
    rw [show st + (k - st) = k by omega, hk3]
    exact hklast _ (by omega) (by omega)
  have hkF : k - st ∈ F := mem_filter.2 ⟨hks, by omega⟩
  have hr0k : r0 ≤ k - st := min'_le F _ hkF
  have hval : C (st + r0) ≤ m0 := by
    rcases lt_or_eq_of_le hr0k with h' | h'
    · have := stk_mono hr0s hks h'
      rw [show st + (k - st) = k by omega, hk3] at this
      exact this.le
    · rw [h', show st + (k - st) = k by omega, hk3]
  have hge : m0 ≤ C (st + r0) := hm0 _ (by omega) (by omega)
  refine ⟨fun k' h1 h2 => le_trans hval (hm0 k' h1 h2), st + r0, by omega, by omega, rfl⟩

/-- **Stack update inside a block.** -/
lemma stk_succ {j : ℕ} (hb : 0 < b) (h : (j + 1) % b ≠ 0) :
    stk C b (j + 1) = insert ((j + 1) % b) ((stk C b j).filter fun r => C (j - j % b + r) < C (j + 1)) := by
  have hmod : (j + 1) % b = j % b + 1 := by
    have hb1 : 1 < b := by
      by_contra hb1
      have : b = 1 := by omega
      subst this; exact h (Nat.mod_one _)
    have e1 : (j + 1) % b = (j % b + 1) % b := by
      rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega)]
    rcases Nat.lt_or_ge (j % b + 1) b with h' | h'
    · rw [e1, Nat.mod_eq_of_lt h']
    · exfalso
      have : j % b + 1 = b := by have := Nat.mod_lt j hb; omega
      apply h; rw [e1, this, Nat.mod_self]
  have hst : j + 1 - (j % b + 1) = j - j % b := by have := Nat.mod_le j b; omega
  ext r
  simp only [mem_insert, mem_filter, mem_stk, hst, hmod]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_ge r (j % b + 1) with hr | hr
    · right
      refine ⟨⟨by omega, fun r' h3 h4 => h2 r' h3 (by omega)⟩, ?_⟩
      have := h2 (j % b + 1) (by omega) le_rfl
      rwa [show j - j % b + (j % b + 1) = j + 1 by have := Nat.mod_le j b; omega] at this
    · left; omega
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨le_rfl, fun r' h1 h2 => absurd h2 (by omega)⟩
    · refine ⟨by omega, fun r' h4 h5 => ?_⟩
      rcases Nat.lt_or_ge r' (j % b + 1) with hr | hr
      · exact h2 r' h4 (by omega)
      · rw [show r' = j % b + 1 by omega,
          show j - j % b + (j % b + 1) = j + 1 by have := Nat.mod_le j b; omega]
        exact h3

/-- **Stack at a block start.** -/
lemma stk_start {j : ℕ} (h : j % b = 0) : stk C b j = {0} := by
  ext r
  simp only [mem_stk, h, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, _⟩; omega
  · rintro rfl; exact ⟨le_rfl, fun r' h1 h2 => absurd h2 (by omega)⟩

lemma stk_lt (hb : 0 < b) {j r : ℕ} (h : r ∈ stk C b j) : r < b :=
  lt_of_le_of_lt (stk_le h) (Nat.mod_lt j hb)

end

end ExactMinCut.Model.Programs.LinLCA

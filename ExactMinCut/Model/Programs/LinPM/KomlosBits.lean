import Mathlib

/-!
# Bit masks of depth sets

Paper reference: §4 (linear-time tree path minima, [DRT1992, BuchsbaumEtAl2008]); the word-level
representation of Komlós's query-depth sets `A(x)` (`LinPM/Komlos.lean`): a set `S` of depths is
stored as the word `msk S = ∑_{d ∈ S} 2^d`.

* `testBit_msk`: bit `i` of `msk S` is `[i ∈ S]`; `msk_lt`: `msk S < 2^N` if `S ⊆ [0, N)`.
* `msk_insert`, `msk_union`, `msk_erase`: insertion, union and removal of one depth are the word
  operations `m ||| 2^d`, `m ||| m'` and `(m ||| 2^b) ^^^ 2^b`.
* `msk_and_pred`, `msk_low`: for nonempty `S` with least element `t`,
  `m &&& (m − 1) = msk (S \ {t})` and `m ^^^ (m &&& (m − 1)) = 2^t`, so the elements of `S` are
  enumerated in increasing order by isolating and clearing the lowest bit.
-/

namespace ExactMinCut.Model.Programs.LinPM

open Finset

/-- Adding a power of two whose bit is clear is a bitwise or. -/
lemma two_pow_add_eq_or' {a m : ℕ} (h : m.testBit a = false) : 2 ^ a + m = 2 ^ a ||| m := by
  have hP : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
  have hl : m % 2 ^ (a + 1) < 2 ^ a := by
    have h1 : m % 2 ^ (a + 1) < 2 ^ (a + 1) := Nat.mod_lt _ (by positivity)
    by_contra hc
    have : (m % 2 ^ (a + 1)).testBit a = true := by
      have e : m % 2 ^ (a + 1) = 2 ^ a * 1 + (m % 2 ^ (a + 1) - 2 ^ a) := by omega
      rw [e, Nat.testBit_two_pow_mul_add _ (by omega)]; simp
    rw [Nat.testBit_mod_two_pow] at this
    simp [h] at this
  have em : m = 2 ^ (a + 1) * (m / 2 ^ (a + 1)) + m % 2 ^ (a + 1) := (Nat.div_add_mod _ _).symm
  apply Nat.eq_of_testBit_eq; intro j
  have e2 : 2 ^ a + m = 2 ^ (a + 1) * (m / 2 ^ (a + 1)) + (2 ^ a + m % 2 ^ (a + 1)) := by
    conv_lhs => rw [em]
    ring
  have hl2 : 2 ^ a + m % 2 ^ (a + 1) < 2 ^ (a + 1) := by omega
  rw [e2, Nat.testBit_two_pow_mul_add _ hl2, Nat.testBit_or, Nat.testBit_two_pow]
  conv_rhs => rw [em, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  rcases lt_trichotomy j a with hj | rfl | hj
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.testBit_two_pow_add_gt hj]
    simp [show a ≠ j by omega]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have : (2 ^ j + m % 2 ^ (j + 1)).testBit j = true := by
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl]; rfl
    simp [this]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp [show a ≠ j by omega]

/-- The bit mask of a finite set of depths. -/
def msk (S : Finset ℕ) : ℕ := ∑ d ∈ S, 2 ^ d

theorem testBit_msk (S : Finset ℕ) : ∀ i, (msk S).testBit i = decide (i ∈ S) := by
  induction S using Finset.induction_on with
  | empty => intro i; simp [msk]
  | insert a s ha ih =>
    intro i
    unfold msk at *
    rw [sum_insert ha]
    have hb : (∑ d ∈ s, 2 ^ d).testBit a = false := by rw [ih]; simpa using ha
    rw [two_pow_add_eq_or' hb, Nat.testBit_or, ih, Nat.testBit_two_pow]
    by_cases h : i = a
    · subst h; simp
    · simp [h, Ne.symm h]

@[simp] lemma msk_empty : msk ∅ = 0 := by simp [msk]

lemma msk_eq_zero_iff {S : Finset ℕ} : msk S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    ext i
    have := testBit_msk S i
    rw [h, Nat.zero_testBit] at this
    simpa using this.symm
  · rintro rfl; exact msk_empty

lemma msk_ext {S : Finset ℕ} {m : ℕ} (h : ∀ i, m.testBit i = decide (i ∈ S)) : m = msk S :=
  Nat.eq_of_testBit_eq fun i => by rw [h, testBit_msk]

lemma msk_insert (S : Finset ℕ) (d : ℕ) : msk (insert d S) = msk S ||| 2 ^ d :=
  (msk_ext fun i => by
    simp only [Nat.testBit_or, testBit_msk, Nat.testBit_two_pow]
    by_cases h : i = d
    · subst h; simp
    · simp [h, Ne.symm h]).symm

lemma msk_union (S T : Finset ℕ) : msk (S ∪ T) = msk S ||| msk T :=
  (msk_ext fun i => by simp [Nat.testBit_or, testBit_msk]).symm

lemma msk_erase (S : Finset ℕ) (b : ℕ) : msk (S.erase b) = (msk S ||| 2 ^ b) ^^^ 2 ^ b :=
  (msk_ext fun i => by
    simp only [Nat.testBit_xor, Nat.testBit_or, testBit_msk, Nat.testBit_two_pow]
    by_cases h : b = i
    · subst h; simp
    · simp [h, Ne.symm h]).symm

lemma msk_lt {S : Finset ℕ} {N : ℕ} (h : ∀ d ∈ S, d < N) : msk S < 2 ^ N :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_msk]; simp only [decide_eq_false_iff_not]; intro hm; have := h i hm; omega

lemma msk_singleton (d : ℕ) : msk {d} = 2 ^ d := by simp [msk]

/-! ### The lowest bit -/

/-- A mask whose elements all exceed `t` is a multiple of `2^(t+1)`. -/
lemma msk_eq_mul {E : Finset ℕ} {t : ℕ} (hE : ∀ d ∈ E, t < d) :
    msk E = 2 ^ (t + 1) * (msk E / 2 ^ (t + 1)) := by
  have : msk E % 2 ^ (t + 1) = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, testBit_msk, Nat.zero_testBit]
    by_cases hj : j < t + 1
    · have : j ∉ E := fun hm => by have := hE j hm; omega
      simp [this]
    · simp [hj]
  have := Nat.div_add_mod (msk E) (2 ^ (t + 1))
  omega

theorem msk_split {S : Finset ℕ} (hS : S.Nonempty) :
    msk S = 2 ^ (S.min' hS) + msk (S.erase (S.min' hS)) := by
  conv_lhs => rw [← insert_erase (S.min'_mem hS)]
  unfold msk
  rw [sum_insert (notMem_erase _ _)]

/-- **Clearing the lowest bit.** -/
theorem msk_and_pred {S : Finset ℕ} (hS : S.Nonempty) :
    msk S &&& (msk S - 1) = msk (S.erase (S.min' hS)) := by
  set t := S.min' hS
  set E := S.erase t
  have hE : ∀ d ∈ E, t < d := fun d hd => by
    rw [mem_erase] at hd
    exact lt_of_le_of_ne (S.min'_le d hd.2) (Ne.symm hd.1)
  have hsplit := msk_split hS
  have hm := msk_eq_mul hE
  set c := msk E / 2 ^ (t + 1)
  have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hlt : 2 ^ t - 1 < 2 ^ (t + 1) := by rw [pow_succ]; omega
  have hsub : msk S - 1 = 2 ^ (t + 1) * c + (2 ^ t - 1) := by
    rw [hsplit]
    change 2 ^ t + msk E - 1 = 2 ^ (t + 1) * c + (2 ^ t - 1)
    rw [hm]; omega
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, hsub, Nat.testBit_two_pow_mul_add _ hlt, testBit_msk]
  conv_rhs => rw [hm, Nat.testBit_two_pow_mul]
  have hEsub : ∀ d, d ∈ E → d ∈ S := fun d hd => mem_of_mem_erase hd
  by_cases hj : j < t + 1
  · rw [ite_eq_left hj, Nat.testBit_two_pow_sub_one]
    by_cases hjt : j < t
    · have : j ∉ S := fun hm' => by have := S.min'_le j hm'; omega
      simp [this, show ¬ j ≥ t + 1 by omega]
    · simp [hjt, show ¬ j ≥ t + 1 by omega]
  · rw [ite_eq_right hj]
    have hb : (msk E).testBit j = c.testBit (j - (t + 1)) := by
      conv_lhs => rw [hm]
      rw [Nat.testBit_two_pow_mul]; simp [show j ≥ t + 1 by omega]
    rw [show (decide (j ≥ t + 1) && c.testBit (j - (t + 1))) = c.testBit (j - (t + 1)) by
      simp [show j ≥ t + 1 by omega], ← hb, testBit_msk]
    by_cases hjE : j ∈ E
    · simp [hjE, hEsub j hjE]
    · simp [hjE]

/-- **Isolating the lowest bit.** -/
theorem msk_low {S : Finset ℕ} (hS : S.Nonempty) :
    msk S ^^^ (msk S &&& (msk S - 1)) = 2 ^ (S.min' hS) := by
  rw [msk_and_pred hS]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_xor, testBit_msk, Nat.testBit_two_pow, mem_erase]
  by_cases h : S.min' hS = j
  · subst h; simp [S.min'_mem hS]
  · simp [h, Ne.symm h]

end ExactMinCut.Model.Programs.LinPM

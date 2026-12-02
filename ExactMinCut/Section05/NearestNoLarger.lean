import Mathlib

/-!
# Nearest previous element of no larger value: the stack scan of §5.3

Paper reference: §5.3, first paragraph ("Scan the doubled cyclic sequence in each direction with a
stack. Before processing an edge, repeatedly remove the top edge while its capacity is larger than
the current capacity. The last remaining edge is the nearest one of no larger capacity. … After
checking the answer, push the current edge. Each copy enters and leaves the stack at most once, so
the total work is linear.")

For a sequence `a : ℕ → ℝ`, `IsPrevLE a t s` says that `s < t` is the nearest index before `t`
whose value is at most `a t`. The scan processes `0, 1, 2, …`; its state after `t` steps is a
stack (head = top) and the answers so far.

* `scan_stack_spec`: the stack after `t` steps holds exactly the indices `s < t` with
  `a s ≤ a r` for all `s < r < t`, in strictly decreasing order, with nonincreasing values from the
  top.
* `scan_answer_spec`: the recorded answer at `t` is `some s` iff `IsPrevLE a t s`, and `none` iff no
  earlier index has value at most `a t`.
* `scan_pops_le`: the total number of pops in `n` steps is at most `n` (linear work).
-/

namespace ExactMinCut.Section05

/-- `s` is the nearest index before `t` with `a s ≤ a t`. -/
def IsPrevLE (a : ℕ → ℝ) (t s : ℕ) : Prop := s < t ∧ a s ≤ a t ∧ ∀ r, s < r → r < t → a t < a r

lemma IsPrevLE.unique {a : ℕ → ℝ} {t s s' : ℕ} (h : IsPrevLE a t s) (h' : IsPrevLE a t s') :
    s = s' := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · have := h.2.2 s' hlt h'.1; linarith [h'.2.1]
  · exact heq
  · have := h'.2.2 s hgt h.1; linarith [h.2.1]

/-- Pop while the top value exceeds `x`; also count the pops. -/
noncomputable def popWhile (a : ℕ → ℝ) (x : ℝ) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | s :: st => if x < a s then ((popWhile a x st).1, (popWhile a x st).2 + 1) else (s :: st, 0)

/-- Scan state after processing indices `< t`: stack, answers, and total pops. -/
noncomputable def scan (a : ℕ → ℝ) : ℕ → List ℕ × (ℕ → Option ℕ) × ℕ
  | 0 => ([], fun _ => none, 0)
  | t + 1 =>
    let st := (scan a t).1
    let p := popWhile a (a t) st
    (t :: p.1, Function.update (scan a t).2.1 t p.1.head?, (scan a t).2.2 + p.2)

/-- The stack invariant. -/
def StackInv (a : ℕ → ℝ) (t : ℕ) (st : List ℕ) : Prop :=
  st.Pairwise (· > ·) ∧ st.Pairwise (fun s s' => a s' ≤ a s) ∧
    ∀ s, s ∈ st ↔ (s < t ∧ ∀ r, s < r → r < t → a s ≤ a r)

/-- On a stack with nonincreasing values from the top, popping is filtering. -/
lemma popWhile_eq_filter (a : ℕ → ℝ) (x : ℝ) :
    ∀ st : List ℕ, st.Pairwise (fun s s' => a s' ≤ a s) →
      (popWhile a x st).1 = st.filter (fun s => decide (a s ≤ x)) ∧
        (popWhile a x st).2 + (st.filter (fun s => decide (a s ≤ x))).length = st.length
  | [], _ => by simp [popWhile]
  | s :: st, h => by
    rw [List.pairwise_cons] at h
    by_cases hs : x < a s
    · have ih := popWhile_eq_filter a x st h.2
      have hnot : ¬ a s ≤ x := not_le.2 hs
      have hfc : (s :: st).filter (fun s => decide (a s ≤ x)) =
          st.filter (fun s => decide (a s ≤ x)) := by simp [hnot]
      rw [show popWhile a x (s :: st) = ((popWhile a x st).1, (popWhile a x st).2 + 1) by
        simp [popWhile, hs], hfc]
      refine ⟨ih.1, ?_⟩
      simp only [List.length_cons]
      omega
    · have hle : a s ≤ x := not_lt.1 hs
      have hall : ∀ s' ∈ s :: st, a s' ≤ x := by
        intro s' hs'
        rw [List.mem_cons] at hs'
        rcases hs' with rfl | hs'
        · exact hle
        · exact (h.1 s' hs').trans hle
      have hf : (s :: st).filter (fun s => decide (a s ≤ x)) = s :: st :=
        List.filter_eq_self.2 fun s' hs' => by simpa using hall s' hs'
      rw [show popWhile a x (s :: st) = (s :: st, 0) by simp [popWhile, hs], hf]
      simp

lemma scan_zero (a : ℕ → ℝ) : scan a 0 = ([], fun _ => none, 0) := rfl

lemma scan_succ (a : ℕ → ℝ) (t : ℕ) :
    scan a (t + 1) = (t :: (popWhile a (a t) (scan a t).1).1,
      Function.update (scan a t).2.1 t (popWhile a (a t) (scan a t).1).1.head?,
      (scan a t).2.2 + (popWhile a (a t) (scan a t).1).2) := rfl

/-- **Stack invariant of the scan.** -/
theorem scan_stack_spec (a : ℕ → ℝ) : ∀ t, StackInv a t (scan a t).1
  | 0 => by simp [StackInv, scan_zero]
  | t + 1 => by
    obtain ⟨h1, h2, h3⟩ := scan_stack_spec a t
    rw [scan_succ]
    simp only
    rw [(popWhile_eq_filter a (a t) _ h2).1]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun s hs => ?_, h1.filter _⟩
      have := ((h3 s).1 (List.mem_filter.1 hs).1).1; omega
    · rw [List.pairwise_cons]
      refine ⟨fun s hs => by simpa using (List.mem_filter.1 hs).2, h2.filter _⟩
    · intro s
      rw [List.mem_cons, List.mem_filter, h3]
      constructor
      · rintro (rfl | ⟨⟨hs, hr⟩, hle⟩)
        · exact ⟨by omega, fun r h h' => by omega⟩
        · refine ⟨by omega, fun r hsr hrt => ?_⟩
          rcases Nat.lt_or_ge r t with h | h
          · exact hr r hsr h
          · have : r = t := by omega
            subst this; simpa using hle
      · rintro ⟨hs, hr⟩
        rcases Nat.lt_or_ge s t with h | h
        · right
          exact ⟨⟨h, fun r hsr hrt => hr r hsr (by omega)⟩, by simpa using hr t h (by omega)⟩
        · left; omega

/-- The head of a strictly decreasing list is its maximum. -/
lemma head_max {l : List ℕ} (hl : l.Pairwise (· > ·)) {s : ℕ} (hs : l.head? = some s) :
    ∀ x ∈ l, x ≤ s := by
  cases l with
  | nil => simp at hs
  | cons y l =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.1 hl).1 x hx)

/-- **Answer correctness.** For `t < n`, the answer recorded at `t` after `n` steps is the nearest
previous index of no larger value. -/
theorem scan_answer_spec (a : ℕ → ℝ) {t n : ℕ} (htn : t < n) (s : ℕ) :
    (scan a n).2.1 t = some s ↔ IsPrevLE a t s := by
  -- the answer is fixed once `t` is processed
  have hfix : ∀ m, t < m → (scan a m).2.1 t = (scan a (t + 1)).2.1 t := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge t m with h | h
      · rw [scan_succ]; simp only
        rw [Function.update_of_ne (by omega), ih h]
      · have : m = t := by omega
        subst this; rfl
  rw [hfix n htn, scan_succ]
  simp only [Function.update_self]
  obtain ⟨h1, h2, h3⟩ := scan_stack_spec a t
  rw [(popWhile_eq_filter a (a t) _ h2).1]
  set L := (scan a t).1.filter (fun s => decide (a s ≤ a t)) with hL
  have hmemL : ∀ x, x ∈ L ↔ (x < t ∧ (∀ r, x < r → r < t → a x ≤ a r) ∧ a x ≤ a t) := by
    intro x; rw [hL, List.mem_filter, h3]; simp [and_assoc]
  have hLsorted : L.Pairwise (· > ·) := h1.filter _
  constructor
  · intro hs
    have hsL : s ∈ L := List.mem_of_mem_head? hs
    obtain ⟨hst, -, hle⟩ := (hmemL s).1 hsL
    refine ⟨hst, hle, fun r hsr hrt => ?_⟩
    by_contra hcon
    push Not at hcon
    -- the largest index in `(s, t)` with value `≤ a t` lies in `L`, above `s`
    classical
    set R := (Finset.Ioo s t).filter (fun q => a q ≤ a t) with hR
    have hRne : R.Nonempty := ⟨r, by simp [hR, hsr, hrt, hcon]⟩
    set r₀ := R.max' hRne
    have hr₀ : r₀ ∈ R := R.max'_mem hRne
    simp only [hR, Finset.mem_filter, Finset.mem_Ioo] at hr₀
    have hr₀L : r₀ ∈ L := by
      rw [hmemL]
      refine ⟨hr₀.1.2, fun q hq hqt => ?_, hr₀.2⟩
      by_contra hq'
      push Not at hq'
      have hqR : q ∈ R := by
        simp only [hR, Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨by omega, hqt⟩, by linarith [hr₀.2]⟩
      have := R.le_max' q hqR
      omega
    have := head_max hLsorted hs r₀ hr₀L
    omega
  · intro hs
    have hsL : s ∈ L := by
      rw [hmemL]
      exact ⟨hs.1, fun q hq hqt => by linarith [hs.2.2 q hq hqt, hs.2.1], hs.2.1⟩
    obtain ⟨h, hh⟩ : ∃ h, L.head? = some h := by
      cases hL' : L with
      | nil => rw [hL'] at hsL; simp at hsL
      | cons y l => exact ⟨y, rfl⟩
    rw [hh]
    have hsh := head_max hLsorted hh s hsL
    have hhL : h ∈ L := List.mem_of_mem_head? hh
    obtain ⟨hht, -, hhle⟩ := (hmemL h).1 hhL
    rcases Nat.lt_or_ge s h with hlt | hge
    · have := hs.2.2 h hlt hht; linarith
    · congr 1; omega

/-- **Linear work.** The scan performs at most `n` pops in `n` steps (each index is pushed once
and popped at most once). More precisely, pops plus the final stack height equal `n`. -/
theorem scan_pops (a : ℕ → ℝ) : ∀ n, (scan a n).2.2 + (scan a n).1.length = n
  | 0 => rfl
  | n + 1 => by
    rw [scan_succ]
    simp only [List.length_cons]
    have ih := scan_pops a n
    obtain ⟨-, h2, -⟩ := scan_stack_spec a n
    have hp := popWhile_eq_filter a (a n) _ h2
    rw [hp.1] at *
    omega

theorem scan_pops_le (a : ℕ → ℝ) (n : ℕ) : (scan a n).2.2 ≤ n := by
  have := scan_pops a n; omega

/-- No answer means no earlier index has value at most `a t`. -/
theorem scan_answer_none (a : ℕ → ℝ) {t n : ℕ} (htn : t < n) :
    (scan a n).2.1 t = none ↔ ∀ s < t, a t < a s := by
  constructor
  · intro h s hs
    by_contra hcon
    push Not at hcon
    classical
    set R := (Finset.range t).filter (fun q => a q ≤ a t) with hR
    have hRne : R.Nonempty := ⟨s, by simp [hR, hs, hcon]⟩
    set r₀ := R.max' hRne
    have hr₀ : r₀ ∈ R := R.max'_mem hRne
    simp only [hR, Finset.mem_filter, Finset.mem_range] at hr₀
    have hprev : IsPrevLE a t r₀ := by
      refine ⟨hr₀.1, hr₀.2, fun q hq hqt => ?_⟩
      by_contra hq'
      push Not at hq'
      have := R.le_max' q (by simp [hR, hqt, hq'])
      omega
    rw [← scan_answer_spec a htn] at hprev
    rw [h] at hprev
    exact absurd hprev (by simp)
  · intro h
    cases hc : (scan a n).2.1 t with
    | none => rfl
    | some s =>
      have := (scan_answer_spec a htn s).1 hc
      exact absurd (h s this.1) (not_lt.2 this.2.1)

end ExactMinCut.Section05

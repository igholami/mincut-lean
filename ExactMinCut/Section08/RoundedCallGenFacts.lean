import Mathlib
import ExactMinCut.Section08.GenProgram

/-!
# Pointwise facts about the §8.2 generator's output

Paper reference: §8.2. For every stream on which the §8.2 reader `genFrom` stops, its output
`L` (one list of cells per original edge) satisfies:

* `genFrom_facts`: `L` has one entry per edge; every cell `(r, k)` has `D + 1 ≤ k ≤ 2D`; and at
  least two bits were read per occurrence (`2 · #occurrences ≤ bits`);
* `evts_facts`: hence every flat event `(edge, r, k)` of `evts 0 L` has `edge < M` and
  `D + 1 ≤ k ≤ 2D`, and `2 · |evts 0 L| ≤ bits`.

These are the facts the record builder and the recovery need about the generated list.
-/

namespace ExactMinCut.Section08.RoundedCall

open ExactMinCut.Model ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08.GenSampler
  ExactMinCut.Section08.GenProgram

/-- A uniform draw is below `D`. -/
lemma unifR_lt {b D : ℕ} {ω : ℕ → Bool} {u n : ℕ} (h : unifR b D ω = some (u, n)) : u < D := by
  obtain ⟨t, ht⟩ := untilSome_eq_some.1 h
  have key : ∀ t (ω : ℕ → Bool) (u n : ℕ), tryN (unifRound b D) t ω = some (some u, n) → u < D := by
    intro t
    induction t with
    | zero =>
      intro ω u n h
      simp only [tryN, unifRound_eq, Option.some.injEq, Prod.mk.injEq] at h
      split_ifs at h with hlt
      · simp only [Option.some.injEq] at h; rw [← h.1.symm] at hlt; omega
      · simp at h
    | succ t ih =>
      intro ω u n h
      obtain ⟨o, n1, n2, hr, hc, -⟩ := bind_eq_some.1 h
      cases o with
      | none => exact ih _ _ _ hc
      | some a =>
        simp only [cont, Reader.pure, Option.some.injEq, Prod.mk.injEq] at hc
        rw [unifRound_eq] at hr
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        split_ifs at hr with hlt
        · obtain ⟨h1, -⟩ := hr
          simp only [Option.some.injEq] at h1
          omega
        · simp at hr
  exact key t _ _ _ ht

/-- A cell has `D + 1 ≤ k ≤ 2D`. -/
lemma cellR_range {b D : ℕ} {ω : ℕ → Bool} {c : ℕ × ℕ} {n : ℕ} (h : cellR b D ω = some (c, n)) :
    D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D := by
  obtain ⟨r, n1, n2, -, hm, -⟩ := bind_eq_some.1 h
  obtain ⟨u, hu, rfl⟩ := map_eq_some.1 hm
  have := unifR_lt hu
  simp only; omega

lemma repR_cells {b D : ℕ} :
    ∀ j (ω : ℕ → Bool) (cs : List (ℕ × ℕ)) (n : ℕ), repR (cellR b D) j ω = some (cs, n) →
      ∀ c ∈ cs, D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D
  | 0, _, cs, _, h => by
    simp only [repR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | j + 1, ω, cs, n, h => by
    obtain ⟨c, n1, n2, h1, h2, rfl⟩ := bind_eq_some.1 h
    obtain ⟨cs', h3, rfl⟩ := map_eq_some.1 h2
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact cellR_range h1
    · exact repR_cells j _ _ _ h3 c' hc'

/-- One edge's cells: range, and two bits per occurrence. -/
lemma edgeR_facts {y d : ℝ} {b D : ℕ} (hb1 : 1 ≤ b) {ω : ℕ → Bool} {l : List (ℕ × ℕ)} {n : ℕ}
    (h : edgeR y d b D ω = some (l, n)) :
    (∀ c ∈ l, D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D) ∧ 2 * l.length ≤ n := by
  obtain ⟨j, n1, n2, -, h2, rfl⟩ := bind_eq_some.1 h
  refine ⟨repR_cells j _ _ _ h2, ?_⟩
  have h3 := repR_cell_le hb1 j _ _ _ h2
  rw [repR_length j _ _ _ h2]; omega

/-- **Facts about the reader's output.** -/
theorem genFrom_facts {y d : ℕ → ℝ} {b D : ℕ} (hb1 : 1 ≤ b) :
    ∀ k i (ω : ℕ → Bool) (L : List (List (ℕ × ℕ))) (n : ℕ),
      genFrom y d b D i k ω = some (L, n) →
      L.length = k ∧ (∀ l ∈ L, ∀ c ∈ l, D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D) ∧
        2 * (evts i L).length ≤ n := by
  intro k
  induction k with
  | zero =>
    intro i ω L n h
    simp only [genFrom, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [evts]
  | succ k ih =>
    intro i ω L n h
    obtain ⟨l, n1, n2, h1, h2, rfl⟩ := bind_eq_some.1 h
    obtain ⟨L', h3, rfl⟩ := map_eq_some.1 h2
    obtain ⟨e1, e2⟩ := edgeR_facts hb1 h1
    obtain ⟨f1, f2, f3⟩ := ih (i + 1) _ _ _ h3
    refine ⟨by simp [f1], fun l' hl' => ?_, ?_⟩
    · rcases List.mem_cons.1 hl' with rfl | hl'
      · exact e1
      · exact f2 l' hl'
    · rw [evts_length_cons]; omega

/-- **Facts about the flat event list.** -/
theorem evts_facts {D : ℕ} :
    ∀ (L : List (List (ℕ × ℕ))) (i : ℕ), (∀ l ∈ L, ∀ c ∈ l, D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D) →
      ∀ e ∈ evts i L, e.1 < i + L.length ∧ D + 1 ≤ e.2.2 ∧ e.2.2 ≤ 2 * D
  | [], _, _, e, he => by simp [evts] at he
  | l :: L, i, hc, e, he => by
    simp only [evts, List.mem_append, List.mem_map] at he
    rcases he with ⟨c, hc', rfl⟩ | he
    · have := hc l (by simp) c hc'
      simp only [List.length_cons]; omega
    · have := evts_facts L (i + 1) (fun l' hl' => hc l' (by simp [hl'])) e he
      simp only [List.length_cons]; omega

end ExactMinCut.Section08.RoundedCall

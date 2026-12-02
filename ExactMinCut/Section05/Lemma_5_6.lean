import Mathlib

/-!
# Lemma 5.6 (candidate cuts are noncrossing) — the non-alternation argument

Paper reference: §5.3, Lemma 5.6, first paragraph of the proof.

"Each selected pair has an open witnessing arc whose interior capacities strictly exceed both
endpoint capacities. Two selected pairs cannot alternate around a cycle. Indeed, in cyclic order
`a, b, c, d`, suppose the pairs are `{a, c}` and `{b, d}`. The witnessing arc of the first contains
`b` or `d`, making that endpoint larger than both `a` and `c`. The witnessing arc of the second
contains `a` or `c`, making that endpoint larger than both `b` and `d`. These two strict comparisons
contradict one another. Shared endpoints and ties cause no difficulty."

Positions on a cactus cycle of length `ℓ` are `0, …, ℓ-1` (after a rotation, an alternating
configuration has positions `a < b < c < d`). A pair `{x, y}` with `x < y` has two open arcs:
the inner arc `(x, y)` and the outer arc `[0, x) ∪ (y, ℓ)`.

The laminarity consequence (the cycle-to-tree replacement and preimages under the sampled
contraction) is not yet formalized.
-/

namespace ExactMinCut.Section05

/-- The pair `x < y` on a cycle of length `ℓ` has an open witnessing arc for the capacities `cap`. -/
def HasWitness (ℓ : ℕ) (cap : ℕ → ℝ) (x y : ℕ) : Prop :=
  (∀ z, x < z → z < y → cap x < cap z ∧ cap y < cap z) ∨
  (∀ z, z < ℓ → (z < x ∨ y < z) → cap x < cap z ∧ cap y < cap z)

/-- **Lemma 5.6 (non-alternation).** Two witnessed pairs cannot alternate around the cycle. -/
theorem no_alternation {ℓ : ℕ} {cap : ℕ → ℝ} {a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hdℓ : d < ℓ) (h₁ : HasWitness ℓ cap a c) (h₂ : HasWitness ℓ cap b d) :
    False := by
  -- the first witnessing arc contains `b` or `d`
  obtain ⟨u, hu, hua, huc⟩ : ∃ u, (u = b ∨ u = d) ∧ cap a < cap u ∧ cap c < cap u := by
    rcases h₁ with h | h
    · exact ⟨b, Or.inl rfl, h b hab hbc⟩
    · exact ⟨d, Or.inr rfl, h d hdℓ (Or.inr hcd)⟩
  -- the second witnessing arc contains `a` or `c`
  obtain ⟨w, hw, hwb, hwd⟩ : ∃ w, (w = a ∨ w = c) ∧ cap b < cap w ∧ cap d < cap w := by
    rcases h₂ with h | h
    · exact ⟨c, Or.inr rfl, h c hbc hcd⟩
    · exact ⟨a, Or.inl rfl, h a (by omega) (Or.inl hab)⟩
  have h1 : cap w < cap u := by rcases hw with rfl | rfl <;> assumption
  have h2 : cap u < cap w := by rcases hu with rfl | rfl <;> assumption
  linarith

end ExactMinCut.Section05

import ExactMinCut.Section05.PairCapacity

/-!
# Lemma 5.2 (optimal pair with a shortest connecting path)

Paper reference: Section 5.1, Lemma 5.2 and its proof.

**Statement.** Suppose the best two-respecting cut is strictly better than the one-respecting
fallback. Among optimal pairs, fix one with a shortest connecting path. Let `B` be the larger of its
two one-respecting capacities. Then `I(e,f) > B/2 ≥ μ/2`, and every interior tree edge has
one-respecting capacity strictly greater than `B`.

**Lean formulation.** `IsShortestOptimalPair P e f` says that `e ≠ f`, that `D(e,f)` is minimum over
all pairs of distinct tree edges, and that among pairs attaining this minimum, `(e,f)` has minimum
connecting-path length. "Strictly better than the one-respecting fallback" is the hypothesis
`∀ g, D e f < A g`, i.e. `λ₂ < μ`. The quantity `μ` appears through the hypothesis `hμ : ∀ g, μ ≤ A g`
together with `hμ' : ∃ g, A g = μ` (only the first is needed).
-/

namespace ExactMinCut.Section05

open Finset

variable {α E : Type*} [DecidableEq α] [DecidableEq E]

namespace PathSystem

variable (P : PathSystem α E)

/-- `(e,f)` is an optimal pair of distinct tree edges with a shortest connecting path. -/
def IsShortestOptimalPair (e f : E) : Prop :=
  e ≠ f ∧ (∀ e' f', e' ≠ f' → P.D e f ≤ P.D e' f') ∧
    (∀ e' f', e' ≠ f' → P.D e' f' = P.D e f → P.len e f ≤ P.len e' f')

/-- **Lemma 5.2.** Let `(e,f)` be a shortest optimal pair whose cut is strictly better than every
one-respecting cut, and let `B = max (A e) (A f)` and `μ ≤ A g` for all `g`. Then
`I(e,f) > B/2`, `B/2 ≥ μ/2`, and every interior tree edge `g` has `A g > B`. -/
theorem lemma_5_2 {e f : E} (hopt : P.IsShortestOptimalPair e f)
    (hbetter : ∀ g, P.D e f < P.A g) {μ : ℝ} (hμ : ∀ g, μ ≤ P.A g) :
    P.I e f > max (P.A e) (P.A f) / 2 ∧ max (P.A e) (P.A f) / 2 ≥ μ / 2 ∧
      ∀ g ∈ P.between e f, P.A g > max (P.A e) (P.A f) := by
  obtain ⟨hne, hmin, hlen⟩ := hopt
  refine ⟨?_, ?_, ?_⟩
  · -- strict improvement over the one-respecting cut of the smaller endpoint
    have h1 := hbetter e
    have h2 := hbetter f
    simp only [D] at h1 h2
    rcases le_total (P.A e) (P.A f) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · have := hμ e
    have : P.A e ≤ max (P.A e) (P.A f) := le_max_left _ _
    linarith
  · intro g hg
    have hge : g ≠ e := P.between_ne_left e f g hg
    have hgf : g ≠ f := P.between_ne_right e f g hg
    by_contra hcon
    push Not at hcon
    rcases le_total (P.A e) (P.A f) with h | h
    · -- `f` is the larger endpoint: compare `(e,g)` with `(e,f)`
      have hAg : P.A g ≤ P.A f := le_trans hcon (by rw [max_eq_right h])
      have hI := P.I_le_of_between_left hg
      have hle : P.D e g ≤ P.D e f := by simp only [D]; linarith
      have hge' := hmin e g (Ne.symm hge)
      have heq : P.D e g = P.D e f := le_antisymm hle hge'
      have := hlen e g (Ne.symm hge) heq
      have := P.len_lt_left e f g hg
      omega
    · -- `e` is the larger endpoint: compare `(g,f)` with `(e,f)`
      have hAg : P.A g ≤ P.A e := le_trans hcon (by rw [max_eq_left h])
      have hI := P.I_le_of_between_right hg
      have hle : P.D g f ≤ P.D e f := by simp only [D]; linarith
      have hge' := hmin g f hgf
      have heq : P.D g f = P.D e f := le_antisymm hle hge'
      have := hlen g f hgf heq
      have := P.len_lt_right e f g hg
      omega

end PathSystem

end ExactMinCut.Section05

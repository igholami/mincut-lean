import Mathlib
import ExactMinCut.Graph.Multigraph

/-!
# Definition 8.1 (three spanning-tree guarantees)

Paper reference: §8, Definition 8.1.

Let `H` be a connected undirected multigraph on at least two vertices with positive capacities and
minimum-cut value `λ_H`. A distribution on spanning trees has guarantees `(p₀, p₁, p₂)` if:
1. for every fixed set `B` of original edges with `c(B) ≤ 49 λ_H / 100`, the tree avoids `B` with
   probability at least `p₀`;
2. for every fixed set `B` with `c(B) ≤ 37 λ_H / 50`, the tree uses at most one edge of `B` with
   probability at least `p₁`;
3. for every fixed global minimum cut, the tree crosses it at most twice with probability at least
   `p₂`.

**Quantifier order.** A `TreeLaw` is a single probability measure on edge sets fixed *before* the
marked set or cut is chosen: `HasGuarantees μ p₀ p₁ p₂` quantifies `∀ B` (resp. `∀ S`) *inside*,
each with its own probability bound. There is no simultaneous event over all sets, and the measure
does not depend on `B` or `S`. The algorithm producing the law therefore receives neither.

Original-edge identities are the elements of `E`; a quotient keeps `E`, so marked sets in a
recursive call are sets of original edges.
-/

namespace ExactMinCut.Section08

open MeasureTheory ExactMinCut.Graph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Edge sets carry the discrete σ-algebra. -/
instance : MeasurableSpace (Finset E) := ⊤

instance : MeasurableSingletonClass (Finset E) := ⟨fun _ => trivial⟩

/-- A law of random spanning trees of `H`: a probability measure on edge sets that is
almost surely a spanning tree. -/
structure TreeLaw (H : Multigraph V E) where
  μ : Measure (Finset E)
  isProb : IsProbabilityMeasure μ
  spanning : ∀ᵐ T ∂μ, H.IsSpanningTree T

/-- **Definition 8.1.** -/
def HasGuarantees (H : Multigraph V E) (L : TreeLaw H) (p₀ p₁ p₂ : ℝ) : Prop :=
  (∀ B : Finset E, H.capOf B ≤ 49 / 100 * H.minCut →
      p₀ ≤ L.μ.real {T | Disjoint T B}) ∧
  (∀ B : Finset E, H.capOf B ≤ 37 / 50 * H.minCut →
      p₁ ≤ L.μ.real {T | (T ∩ B).card ≤ 1}) ∧
  (∀ S : Finset V, H.IsMinCut S →
      p₂ ≤ L.μ.real {T | (T ∩ H.boundary S).card ≤ 2})

/-- Common-probability form used in Theorem 9.9 and §10. -/
def HasCommonGuarantee (H : Multigraph V E) (L : TreeLaw H) (p : ℝ) : Prop :=
  HasGuarantees H L p p p

lemma HasGuarantees.mono {H : Multigraph V E} {L : TreeLaw H} {p₀ p₁ p₂ q₀ q₁ q₂ : ℝ}
    (h : HasGuarantees H L p₀ p₁ p₂) (h₀ : q₀ ≤ p₀) (h₁ : q₁ ≤ p₁) (h₂ : q₂ ≤ p₂) :
    HasGuarantees H L q₀ q₁ q₂ :=
  ⟨fun B hB => h₀.trans (h.1 B hB), fun B hB => h₁.trans (h.2.1 B hB),
    fun S hS => h₂.trans (h.2.2 S hS)⟩

end ExactMinCut.Section08

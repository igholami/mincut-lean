import Mathlib
import ExactMinCut.Section05.Lemma_5_5
import ExactMinCut.Section05.Lemma_5_2

/-!
# Lemma 5.5 with the cyclic order taken along an original path

Paper reference: §5.3, Lemma 5.5 and its proof: "Choose a sampled edge whose path contains both
edges of that optimum. Every edge in their equivalence class lies on this path … The order of the
class along the original path consequently agrees with the cactus order, up to rotation and
reversal. One arc between the optimal pair follows their original connecting path. All its
interior edge capacities exceed both endpoint capacities, by Lemma 5.2. Starting at the
larger-capacity endpoint, the other endpoint is therefore the nearest edge with capacity at most its
own in that direction. The algorithm selects this pair."

**Formulation.** The cyclic order of an equivalence class `C` is taken as its order along the tree
path of one sampled edge `a₀` with `C ⊆ P(a₀)` (the paper shows the cactus order agrees with it up
to rotation and reversal; the selection rule is invariant under both). `seq` lists `C` by
increasing position along `P(a₀)`; on a tree path, an edge listed strictly between two others lies
in the interior of their connecting path (`hbetween`).

* `lemma_5_5_path`: if the shortest optimal pair `{e, f}` lies in `C` and is strictly better than
  every one-respecting cut, then the nearest-no-larger selection on the cyclic sequence picks it,
  from its larger-capacity endpoint.
-/

namespace ExactMinCut.Section05

open Finset

variable {α E : Type*} [DecidableEq α] [DecidableEq E]

/-- **Lemma 5.5 (path order).** -/
theorem lemma_5_5_path (P : PathSystem α E) {ℓ : ℕ} (seq : ℕ → E)
    (hbetween : ∀ i j k, i < k → k < j → j < ℓ → seq k ∈ P.between (seq i) (seq j))
    {i j : ℕ} (hij : i < j) (hjℓ : j < ℓ)
    (hopt : P.IsShortestOptimalPair (seq i) (seq j))
    (hbetter : ∀ g, P.D (seq i) (seq j) < P.A g) {μ : ℝ} (hμ : ∀ g, μ ≤ P.A g) :
    let cap : ℤ → ℝ := fun k => P.A (seq (k % ℓ).toNat)
    (cap (j : ℤ) ≤ cap (i : ℤ) → NearestFwd cap ℓ i (j - i)) ∧
      (cap (i : ℤ) ≤ cap (j : ℤ) → NearestBack cap ℓ (j : ℤ) (j - i)) := by
  intro cap
  have h52 := (P.lemma_5_2 hopt hbetter hμ).2.2
  have hcap : ∀ k : ℕ, k < ℓ → cap (k : ℤ) = P.A (seq k) := by
    intro k hk
    simp only [cap]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk)]
    simp
  have hij' : (i : ℤ) + ((j - i : ℕ) : ℤ) = j := by push_cast [Nat.cast_sub hij.le]; ring
  have hint : ∀ k : ℕ, 1 ≤ k → k < j - i →
      cap i < cap ((i : ℤ) + k) ∧ cap ((i : ℤ) + ((j - i : ℕ) : ℤ)) < cap ((i : ℤ) + k) := by
    intro k hk1 hk2
    have hk : i + k < ℓ := by omega
    have hmem : seq (i + k) ∈ P.between (seq i) (seq j) :=
      hbetween i j (i + k) (by omega) (by omega) hjℓ
    have hA := h52 _ hmem
    have e1 : ((i : ℤ) + k) = ((i + k : ℕ) : ℤ) := by push_cast; ring
    rw [hij', e1, hcap i (by omega), hcap j hjℓ, hcap (i + k) hk]
    constructor
    · exact lt_of_le_of_lt (le_max_left _ _) hA
    · exact lt_of_le_of_lt (le_max_right _ _) hA
  have hsel := select_of_witness (cap := cap) (ℓ := ℓ) (i := (i : ℤ)) (d := j - i) (by omega)
    (by omega) hint
  rw [hij'] at hsel
  exact hsel

end ExactMinCut.Section05

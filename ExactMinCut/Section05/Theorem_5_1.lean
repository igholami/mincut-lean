import Mathlib
import ExactMinCut.Section05.PathCuts
import ExactMinCut.Section05.Lemma_5_3
import ExactMinCut.Section05.Numerics

/-!
# Theorem 5.1: the mathematical content (no running time)

Paper reference: §5.5, Algorithm 1 and the proof of Theorem 5.1: "Every selected pair specifies an
actual nontrivial cut, and every returned capacity is evaluated in the original graph. If a
one-respecting cut is locally optimal, the retained cut is already optimal. Otherwise, Lemmas 5.3
and 5.5 place an optimum in the candidate family with probability greater than `½(1 − e^{−1/4})`.
… Subtracting this failure probability from the uncapped capture probability leaves
`½(1 − e^{−1/4}) − 1/100 > 1/10`."

Proved here:

* `candidate_cut` (a): a candidate pair `e ≠ f` is a genuine nontrivial cut `T.sub2 e f` of capacity
  `D(e,f)`.
* `witness_fwd`, `witness_back`: a selection `NearestFwd`/`NearestBack` on the cyclic sequence of a
  class (positions in `ℤ` modulo `ℓ`) yields a witnessed index pair (`HasWitness`), wrapping or
  not.
* `selected_noncrossing` (b, same class): two selected pairs of one class, listed along one tree
  path, have noncrossing cuts.
* `optimum_selected` (c): if the shortest optimal pair lies in a class on the endpoint path of one
  sampled edge, it is selected (`lemma_5_5_tree`), and
* `returned_value` (c): any finite family of genuine candidate values containing the optimum has
  `min(μ, min family) = min(μ, D(e*,f*))`, which is `λ` whenever some minimum cut two-respects the
  tree (`returned_eq_minCut`).
* `theorem_5_1_probability` (d): with the sampling law (2) and any abort event of probability at
  most `1/100`, the success event (Lemma 5.3's event outside the abort) has probability `> 1/10`.

**Not proved here (stated explicitly):** noncrossing between candidates of *different* classes is
proved for the contracted-tree shores in `CrossingTwoCuts.lean` (`crossing_same_class`); its
transfer to the shores in `G` is outstanding. The abort probability is a hypothesis (the
`200(m+n)` cap and Markov's inequality over the ratio-coin iterations are not modelled here; the
arithmetic is `abort_numeric`). Running time and the cactus construction are outstanding.
-/

namespace ExactMinCut.Section05

open Finset Classical ExactMinCut.Graph MeasureTheory ExactMinCut.Probability

noncomputable section

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

variable (G : Multigraph V α) (T : RootedTree V)

/-- **(a) Candidates are real cuts.** -/
theorem candidate_cut {e f : T.TEdge} (hef : e ≠ f) :
    Multigraph.IsCut (T.sub2 e f) ∧ G.cutCap (T.sub2 e f) = (treePathSystem G T).D e f :=
  ⟨isCut_sub2 T hef, (D_eq_cutCap G T e f).symm⟩

/-! ### Selected pairs are witnessed -/

/-- The cyclic capacity attached to a listing. -/
def cycCap (A : ℕ → ℝ) (ℓ : ℕ) : ℤ → ℝ := fun k => A (k % ℓ).toNat

lemma cycCap_nat (A : ℕ → ℝ) {ℓ k : ℕ} (hk : k < ℓ) : cycCap A ℓ k = A k := by
  simp only [cycCap]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk)]
  simp

lemma cycCap_shift (A : ℕ → ℝ) {ℓ k : ℕ} (_hℓ : 0 < ℓ) (hk : ℓ ≤ k) (hk2 : k < 2 * ℓ) :
    cycCap A ℓ k = A (k - ℓ) := by
  simp only [cycCap]
  have : ((k : ℤ) % ℓ) = ((k - ℓ : ℕ) : ℤ) := by
    rw [show (k : ℤ) = ((k - ℓ : ℕ) : ℤ) + ℓ by push_cast [Nat.cast_sub hk]; ring]
    rw [Int.add_emod_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (by omega : k - ℓ < ℓ))]
  rw [this]; simp

/-- A forward selection from `i < ℓ` gives a witnessed index pair (with wrap-around). -/
theorem witness_fwd (A : ℕ → ℝ) {ℓ i d : ℕ} (hi : i < ℓ)
    (h : NearestFwd (cycCap A ℓ) ℓ i d) :
    (i + d < ℓ ∧ HasWitness ℓ A i (i + d)) ∨ (ℓ ≤ i + d ∧ HasWitness ℓ A (i + d - ℓ) i) := by
  obtain ⟨hd1, hdℓ, hle, hint⟩ := h
  have hℓ : 0 < ℓ := by omega
  rcases lt_or_ge (i + d) ℓ with hlt | hge
  · left
    refine ⟨hlt, Or.inl fun z hz1 hz2 => ?_⟩
    have := hint (z - i) (by omega) (by omega)
    have e1 : (i : ℤ) + ((z - i : ℕ) : ℤ) = (z : ℤ) := by push_cast [Nat.cast_sub hz1.le]; ring
    rw [e1, cycCap_nat A (k := z) (by omega), cycCap_nat A (k := i) hi] at this
    have e2 : (i : ℤ) + (d : ℤ) = ((i + d : ℕ) : ℤ) := by push_cast; ring
    rw [e2, cycCap_nat A (k := i + d) hlt, cycCap_nat A (k := i) hi] at hle
    exact ⟨this, lt_of_le_of_lt hle this⟩
  · right
    refine ⟨hge, Or.inr fun z hz hz' => ?_⟩
    have e2 : (i : ℤ) + (d : ℤ) = ((i + d : ℕ) : ℤ) := by push_cast; ring
    rw [e2, cycCap_shift A (k := i + d) hℓ hge (by omega), cycCap_nat A (k := i) hi] at hle
    rcases hz' with hzl | hzr
    · -- `z` before the wrapped endpoint: offset `z + ℓ − i`
      have hz3 : z + ℓ < i + d := by
        have h1 : z < i + d - ℓ := hzl
        omega
      have hk1 : 1 ≤ z + ℓ - i := by omega
      have hk2 : z + ℓ - i < d := by omega
      have := hint (z + ℓ - i) hk1 hk2
      have e1 : (i : ℤ) + ((z + ℓ - i : ℕ) : ℤ) = ((z + ℓ : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : i ≤ z + ℓ)]; ring
      rw [e1, cycCap_shift A (k := z + ℓ) hℓ (by omega) (by omega),
        cycCap_nat A (k := i) hi] at this
      rw [show z + ℓ - ℓ = z by omega] at this
      exact ⟨lt_of_le_of_lt hle this, this⟩
    · have := hint (z - i) (by omega) (by omega)
      have e1 : (i : ℤ) + ((z - i : ℕ) : ℤ) = (z : ℤ) := by push_cast [Nat.cast_sub hzr.le]; ring
      rw [e1, cycCap_nat A (k := z) hz, cycCap_nat A (k := i) hi] at this
      exact ⟨lt_of_le_of_lt hle this, this⟩

/-! ### (b) Selected pairs of one class are noncrossing -/

/-- **Same-class noncrossing.** Witnessed index pairs of a class listed along one tree path give
noncrossing cuts (`noncrossing_witnessed`). -/
theorem selected_noncrossing {u w : V} {ℓ : ℕ} (seq : ℕ → T.TEdge)
    (hon : ∀ k < ℓ, T.OnPath u w (seq k))
    (hmono : ∀ i j, i < j → j < ℓ → T.pathPos u w (seq i) < T.pathPos u w (seq j))
    (A : ℕ → ℝ) {i₁ j₁ i₂ j₂ : ℕ} (hij₁ : i₁ < j₁) (hj₁ : j₁ < ℓ) (hij₂ : i₂ < j₂) (hj₂ : j₂ < ℓ)
    (hw₁ : HasWitness ℓ A i₁ j₁) (hw₂ : HasWitness ℓ A i₂ j₂) :
    Noncrossing (T.sub2 (seq i₁) (seq j₁)) (T.sub2 (seq i₂) (seq j₂)) :=
  RootedTree.noncrossing_witnessed seq hon hmono hij₁ hj₁ hij₂ hj₂ hw₁ hw₂

/-! ### (c) The optimum is selected; the returned value -/

/-- **The optimum is selected** (Lemma 5.5, tree form). -/
theorem optimum_selected (a₀ : α) (C : Finset T.TEdge) (hC : ∀ g ∈ C, g ∈ treePath G T a₀)
    {e f : T.TEdge} (he : e ∈ C) (hf : f ∈ C)
    (hopt : (treePathSystem G T).IsShortestOptimalPair e f)
    (hbetter : ∀ g, (treePathSystem G T).D e f < (treePathSystem G T).A g) {μ : ℝ}
    (hμ : ∀ g, μ ≤ (treePathSystem G T).A g) :
    ∃ (seq : ℕ → T.TEdge) (i j : ℕ), (∀ k < C.card, seq k ∈ C) ∧ i < j ∧ j < C.card ∧
      ((seq i = e ∧ seq j = f) ∨ (seq i = f ∧ seq j = e)) ∧
      let cap : ℤ → ℝ := fun k => (treePathSystem G T).A (seq (k % C.card).toNat)
      (cap (j : ℤ) ≤ cap (i : ℤ) → NearestFwd cap C.card i (j - i)) ∧
        (cap (i : ℤ) ≤ cap (j : ℤ) → NearestBack cap C.card (j : ℤ) (j - i)) :=
  lemma_5_5_tree G T a₀ C hC he hf hopt hbetter hμ

/-- **The returned value.** A finite family of candidate values, each the capacity `D` of a pair
of distinct tree edges and containing the optimal value, has the optimal value as its minimum. -/
theorem returned_value (vals : Finset ℝ) (hne : vals.Nonempty)
    (hreal : ∀ v ∈ vals, ∃ g h : T.TEdge, g ≠ h ∧ v = (treePathSystem G T).D g h)
    {e f : T.TEdge} (hin : (treePathSystem G T).D e f ∈ vals)
    (hmin : ∀ g h : T.TEdge, g ≠ h → (treePathSystem G T).D e f ≤ (treePathSystem G T).D g h) :
    vals.min' hne = (treePathSystem G T).D e f := by
  apply le_antisymm (min'_le _ _ hin)
  refine le_min' _ _ _ fun v hv => ?_
  obtain ⟨g, h, hgh, rfl⟩ := hreal v hv
  exact hmin g h hgh

/-- **The returned cut has value `λ`** whenever some minimum cut two-respects the tree: the least
of the fallback `μ = min A` and the optimal pair value is the minimum cut. -/
theorem returned_eq_minCut {S : Finset V} (hS : G.IsMinCut S) (hB : (treeBoundary T S).card ≤ 2)
    {μ : ℝ} (hμ : ∀ g, μ ≤ (treePathSystem G T).A g) (hμa : ∃ g, (treePathSystem G T).A g = μ)
    {e f : T.TEdge} (hef : e ≠ f)
    (hmin : ∀ g h : T.TEdge, g ≠ h → (treePathSystem G T).D e f ≤ (treePathSystem G T).D g h) :
    min μ ((treePathSystem G T).D e f) = G.minCut := by
  obtain ⟨g0, hg0⟩ := hμa
  apply le_antisymm
  · rcases minCut_attained_of_two_respecting G T hS hB with ⟨g, hg⟩ | ⟨g, h, hgh, hg⟩
    · exact (min_le_left _ _).trans (hg ▸ hμ g)
    · exact (min_le_right _ _).trans (hg ▸ hmin g h hgh)
  · exact le_min (hg0 ▸ minCut_le_A G T g0) (minCut_le_D G T hef)

/-! ### (d) The success probability -/

/-- **Theorem 5.1, probability.** For the shortest optimal pair, strictly better than the
fallback `μ = min A`, under the sampling law (2): if the abort event has probability at most
`1/100`, the event of Lemma 5.3 outside the abort has probability `> 1/10`. On that event the
optimum is a candidate (`optimum_selected`) and the returned value is `λ₂` (`returned_value`). -/
theorem theorem_5_1_probability {e f : T.TEdge}
    (hopt : (treePathSystem G T).IsShortestOptimalPair e f) {μ : ℝ} (hμpos : 0 < μ)
    (hμ : ∀ g, μ ≤ (treePathSystem G T).A g) (hDμ : (treePathSystem G T).D e f < μ)
    (Abort : Set (α → Bool))
    (habort : bernoulliSample ((treePathSystem G T).samplingLaw μ hμpos) Abort ≤
      ENNReal.ofReal (1 / 100)) :
    ENNReal.ofReal (1 / 10) <
      bernoulliSample ((treePathSystem G T).samplingLaw μ hμpos)
        ((allFalse ((treePathSystem G T).cutBoundary e f) \
          allFalse ((treePathSystem G T).cutBoundary e f ∪ (treePathSystem G T).common e f)) \
            Abort) := by
  set Q := bernoulliSample ((treePathSystem G T).samplingLaw μ hμpos)
  set Ev := allFalse ((treePathSystem G T).cutBoundary e f) \
    allFalse ((treePathSystem G T).cutBoundary e f ∪ (treePathSystem G T).common e f)
  have h53 := (treePathSystem G T).lemma_5_3 hopt hμpos hμ hDμ
  -- `Q Ev ≤ Q (Ev \ Abort) + Q Abort`
  have hsplit : Q Ev ≤ Q (Ev \ Abort) + Q Abort := by
    calc Q Ev ≤ Q ((Ev \ Abort) ∪ Abort) := measure_mono (fun x hx => by
          by_cases h : x ∈ Abort
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)
      _ ≤ Q (Ev \ Abort) + Q Abort := measure_union_le _ _
  have hnum := success_numeric
  have hlt : ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 100) <
      ENNReal.ofReal ((1 - Real.exp (-(1 / 4))) / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hfin : Q Abort ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top habort
  by_contra hcon
  push Not at hcon
  have : Q Ev ≤ ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 100) :=
    hsplit.trans (add_le_add hcon habort)
  exact absurd (lt_of_lt_of_le (hlt.trans h53) this) (lt_irrefl _)

end

end ExactMinCut.Section05

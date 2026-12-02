import Mathlib
import ExactMinCut.Section05.CandidatePipeline

/-!
# Computing the candidate family of Theorem 5.1 on the machine

Paper reference: Algorithm 1, steps 3–4 (§5.3–5.5): the classes of tree edges with equal `Σ`, the
cyclic order of each class along a sampled edge's path, and the nearest-no-larger selections.

`Section05/CandidatePipeline.lean` takes the candidate family `family G T samp` as an input (an
injective listing `q`). This file computes that listing with a verified machine program.

**(A) Mathematics.**
* `sel_iff`: the index form of `Sel` (forward/backward nearest-no-larger selection, with
  wrap-around) is `SelIdx`: one of the two open arcs between `x < y` lies strictly above the
  larger-capacity endpoint.
* `selIdx_iff_selArc`: transported along any listing strictly increasing in a key, it is
  `SelArc`, which mentions no listing.
* `mem_pairsOf_iff`, `mem_family_iff`: **membership in `family` without the listing**. A pair is
  in `family` iff both edges lie in one nonempty class `Σ`, the first precedes the second along the
  class's chosen path (`pathPos` with the endpoint `uOf` of the chosen sampled edge), and `SelArc`
  holds.
* `outP_iff`: the predicate `OutP` the machine evaluates (signature bits, class bits, position
  comparisons by ancestor bits and depths, the four arc flags) is exactly membership in `family`.

**(B)–(I) The program `selProg`** (registers `20–31` hold the parameters):
1. `p1Loop`: the signature table `S[v·m + a] = [a ∈ samp ∧ v ∈ P(a)]`, by two climbs per entry
   (`Pipeline.climb`, `gstep_iter_eq_iff`).
2. `p2Loop`: the ancestor table `AN[v] = [ub v ⊒ v]`, one climb per vertex.
3. `p3Loop`: the class table `E[g·n + z] = [rows g, z equal, row g nonempty, g, z non-root]`, by
   a row comparison loop (`rowLoop`).
4. `p4Loop`: for every pair `t = g·n + h`, the pair test and an inner loop over `z` (`zLoop`)
   computing the four arc flags; the selection test; the pair is appended to the output when it
   passes.

**Main result.** `selProg_family`: from `Inp` (parent array, edge ends, sample bits, depths `dv`
with `dv v + d0 = depth v`, a table `ub` with `ub v = uOf (Σ v)`, and the capacities `A` of the
one-respecting cuts in real memory), the program halts with an **injective listing `q` of
`family G T samp`** at `OB + 2j, OB + 2j + 1`, its length in register `10`. This is exactly the
input format `Pipeline.Inp` expects. Cost `≤ selCost n m = O(n²·m + n³)`.

**Not covered / honest scope.**
* **The chosen sampled edge is an input.** `family` lists each class along the path of
  `hs.choose`, a `Classical.choice` of a sampled edge in `Σ`. A different choice can reverse the
  orientation of a class's pairs, so a program cannot reproduce `family` exactly without being
  told the choice. It is supplied as the table `ub` (`hub`). The math part (`mem_family_iff`,
  `outP_iff`) holds for the actual choice. With any other table the program lists the same
  construction for that choice, but a proof that the two families agree up to orientation is not
  written.
* **Further inputs not computed here:** the depths (e.g. `TreeDP.fwdLoop`), the capacities `A` of
  the one-respecting cuts, the rooted tree, and the sample.
* **Running time:** polynomial (`O(n²·m + n³)`), not the paper's linear time.
* **No chaining:** the program is not composed with `Pipeline.pipeline` into a single triple.
  Their register conventions differ, so glue code would be needed.
* **Layout:** the inequalities `Lay` are hypotheses.
-/

namespace ExactMinCut.Section05.Selection

open Finset Classical ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Section05

noncomputable section

/-! ### (A) Pure mathematics: a choice-free description of the selected pairs -/

/-- The selection rule in index form: one of the two open arcs between `x < y` has all its
capacities strictly above the larger-capacity endpoint. -/
def SelIdx (ℓ : ℕ) (A : ℕ → ℝ) (x y : ℕ) : Prop :=
  (A y ≤ A x ∧ ((∀ k, x < k → k < y → A x < A k) ∨ (∀ k < ℓ, (k < x ∨ y < k) → A x < A k))) ∨
  (A x ≤ A y ∧ ((∀ k, x < k → k < y → A y < A k) ∨ (∀ k < ℓ, (k < x ∨ y < k) → A y < A k)))

lemma cyc_eq (A : ℕ → ℝ) {ℓ : ℕ} {z : ℤ} {k : ℕ} (hk : k < ℓ)
    (h : z = k ∨ z = (k : ℤ) - ℓ ∨ z = (k : ℤ) + ℓ) : cycCap A ℓ z = A k := by
  simp only [cycCap]
  have hz : z % (ℓ : ℤ) = k := by
    have h0 : (k : ℤ) % ℓ = k := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk)
    rcases h with rfl | rfl | rfl
    · exact h0
    · rw [show (k : ℤ) - ℓ = k + (-1) * ℓ by ring, Int.add_mul_emod_self_right, h0]
    · rw [Int.add_emod_right, h0]
  rw [hz]; simp

lemma cAdd (A : ℕ → ℝ) {ℓ : ℕ} (i d t : ℕ) (ht : i + d = t) (h : t < ℓ) :
    cycCap A ℓ ((i : ℤ) + (d : ℤ)) = A t :=
  cyc_eq A h (Or.inl (by rw [← ht]; push_cast; ring))

lemma cAddW (A : ℕ → ℝ) {ℓ : ℕ} (i d t : ℕ) (ht : i + d = t + ℓ) (h : t < ℓ) :
    cycCap A ℓ ((i : ℤ) + (d : ℤ)) = A t :=
  cyc_eq A h (Or.inr (Or.inr (by
    have : ((i + d : ℕ) : ℤ) = ((t + ℓ : ℕ) : ℤ) := by rw [ht]
    push_cast at this; linarith)))

lemma cSub (A : ℕ → ℝ) {ℓ : ℕ} (i d t : ℕ) (ht : t + d = i) (h : t < ℓ) :
    cycCap A ℓ ((i : ℤ) - (d : ℤ)) = A t :=
  cyc_eq A h (Or.inl (by
    have : ((t + d : ℕ) : ℤ) = ((i : ℕ) : ℤ) := by rw [ht]
    push_cast at this; linarith))

lemma cSubW (A : ℕ → ℝ) {ℓ : ℕ} (i d t : ℕ) (ht : t + d = i + ℓ) (h : t < ℓ) :
    cycCap A ℓ ((i : ℤ) - (d : ℤ)) = A t :=
  cyc_eq A h (Or.inr (Or.inl (by
    have : ((t + d : ℕ) : ℤ) = ((i + ℓ : ℕ) : ℤ) := by rw [ht]
    push_cast at this; linarith)))

lemma c0 (A : ℕ → ℝ) {ℓ : ℕ} (i : ℕ) (h : i < ℓ) : cycCap A ℓ (i : ℤ) = A i :=
  cyc_eq A h (Or.inl rfl)

/-- **The index form of the selection.** For `x < y < ℓ`, the pair is selected (forward or
backward, with wrap-around) iff one of its two open arcs is strictly above its larger endpoint. -/
theorem sel_iff {ℓ : ℕ} {A : ℕ → ℝ} {x y : ℕ} (hxy : x < y) (hy : y < ℓ) :
    Sel ℓ A x y ↔ SelIdx ℓ A x y := by
  constructor
  · rintro (⟨i, d, hi, ⟨hd1, hdℓ, hcap, hall⟩, hc⟩ | ⟨i, d, hi, ⟨hd1, hdℓ, hcap, hall⟩, hc⟩)
    · rcases hc with ⟨h1, hx, hy'⟩ | ⟨h1, hx, hy'⟩
      · -- forward, no wrap
        rw [hx, hy']
        rw [cAdd A i d (i + d) rfl h1, c0 A i hi] at hcap
        refine Or.inl ⟨hcap, Or.inl fun k hk1 hk2 => ?_⟩
        have := hall (k - i) (by omega) (by omega)
        rwa [c0 A i hi, cAdd A i (k - i) k (by omega) (by omega)] at this
      · -- forward, wrap
        rw [hx, hy']
        rw [cAddW A i d (i + d - ℓ) (by omega) (by omega), c0 A i hi] at hcap
        refine Or.inr ⟨hcap, Or.inr fun k hk hk' => ?_⟩
        rcases hk' with hk' | hk'
        · have := hall (k + ℓ - i) (by omega) (by omega)
          rwa [c0 A i hi, cAddW A i (k + ℓ - i) k (by omega) hk] at this
        · have := hall (k - i) (by omega) (by omega)
          rwa [c0 A i hi, cAdd A i (k - i) k (by omega) hk] at this
    · rcases hc with ⟨h1, hx, hy'⟩ | ⟨h1, hx, hy'⟩
      · -- backward, no wrap
        rw [hx, hy']
        rw [cSub A i d (i - d) (by omega) (by omega), c0 A i hi] at hcap
        refine Or.inr ⟨hcap, Or.inl fun k hk1 hk2 => ?_⟩
        have := hall (i - k) (by omega) (by omega)
        rwa [c0 A i hi, cSub A i (i - k) k (by omega) (by omega)] at this
      · -- backward, wrap
        rw [hx, hy']
        rw [cSubW A i d (i + ℓ - d) (by omega) (by omega), c0 A i hi] at hcap
        refine Or.inl ⟨hcap, Or.inr fun k hk hk' => ?_⟩
        rcases hk' with hk' | hk'
        · have := hall (i - k) (by omega) (by omega)
          rwa [c0 A i hi, cSub A i (i - k) k (by omega) hk] at this
        · have := hall (i + ℓ - k) (by omega) (by omega)
          rwa [c0 A i hi, cSubW A i (i + ℓ - k) k (by omega) hk] at this
  · rintro (⟨hcap, hin | hout⟩ | ⟨hcap, hin | hout⟩)
    · -- forward from `x`, no wrap
      refine Or.inl ⟨x, y - x, by omega, ⟨by omega, by omega, ?_, fun k hk1 hk2 => ?_⟩,
        Or.inl ⟨by omega, rfl, by omega⟩⟩
      · rw [cAdd A x (y - x) y (by omega) hy, c0 A x (by omega)]; exact hcap
      · rw [cAdd A x k (x + k) rfl (by omega), c0 A x (by omega)]
        exact hin (x + k) (by omega) (by omega)
    · -- backward from `x`, wrap
      refine Or.inr ⟨x, x + ℓ - y, by omega, ⟨by omega, by omega, ?_, fun k hk1 hk2 => ?_⟩,
        Or.inr ⟨by omega, rfl, by omega⟩⟩
      · rw [cSubW A x (x + ℓ - y) y (by omega) hy, c0 A x (by omega)]; exact hcap
      · rw [c0 A x (by omega)]
        by_cases hkx : k ≤ x
        · rw [cSub A x k (x - k) (by omega) (by omega)]
          exact hout (x - k) (by omega) (Or.inl (by omega))
        · rw [cSubW A x k (x + ℓ - k) (by omega) (by omega)]
          exact hout (x + ℓ - k) (by omega) (Or.inr (by omega))
    · -- backward from `y`, no wrap
      refine Or.inr ⟨y, y - x, hy, ⟨by omega, by omega, ?_, fun k hk1 hk2 => ?_⟩,
        Or.inl ⟨by omega, by omega, rfl⟩⟩
      · rw [cSub A y (y - x) x (by omega) (by omega), c0 A y hy]; exact hcap
      · rw [cSub A y k (y - k) (by omega) (by omega), c0 A y hy]
        exact hin (y - k) (by omega) (by omega)
    · -- forward from `y`, wrap
      refine Or.inl ⟨y, x + ℓ - y, hy, ⟨by omega, by omega, ?_, fun k hk1 hk2 => ?_⟩,
        Or.inr ⟨by omega, by omega, rfl⟩⟩
      · rw [cAddW A y (x + ℓ - y) x (by omega) (by omega), c0 A y hy]; exact hcap
      · rw [c0 A y hy]
        by_cases hk : y + k < ℓ
        · rw [cAdd A y k (y + k) rfl hk]
          exact hout (y + k) hk (Or.inr (by omega))
        · rw [cAddW A y k (y + k - ℓ) (by omega) (by omega)]
          exact hout (y + k - ℓ) (by omega) (Or.inl (by omega))

/-- The selection rule on elements, with an order key: one of the two open arcs between `g` and
`h` (inside `C`) is strictly above the larger-capacity endpoint. -/
def SelArc {β : Type*} (C : Finset β) (key : β → ℤ) (A : β → ℝ) (g h : β) : Prop :=
  (A h ≤ A g ∧ ((∀ z ∈ C, key g < key z → key z < key h → A g < A z) ∨
      (∀ z ∈ C, (key z < key g ∨ key h < key z) → A g < A z))) ∨
  (A g ≤ A h ∧ ((∀ z ∈ C, key g < key z → key z < key h → A h < A z) ∨
      (∀ z ∈ C, (key z < key g ∨ key h < key z) → A h < A z)))

/-- Transport of the selection rule along a listing that is strictly increasing in the key. -/
theorem selIdx_iff_selArc {β : Type*} {C : Finset β} {key : β → ℤ} {A : β → ℝ} {ℓ : ℕ}
    {seq : ℕ → β} (hmem : ∀ k < ℓ, seq k ∈ C) (hsurj : ∀ g ∈ C, ∃ k < ℓ, seq k = g)
    (hmono : ∀ i j, i < j → j < ℓ → key (seq i) < key (seq j)) {x y : ℕ} (hxy : x < y)
    (hy : y < ℓ) :
    SelIdx ℓ (fun k => A (seq k)) x y ↔ SelArc C key A (seq x) (seq y) := by
  have hord : ∀ i j, i < ℓ → j < ℓ → (key (seq i) < key (seq j) ↔ i < j) := by
    intro i j hi hj
    constructor
    · intro h; by_contra hc
      rcases Nat.lt_or_ge j i with h' | h'
      · have := hmono j i h' hi; linarith
      · have : i = j := by omega
        subst this; exact lt_irrefl _ h
    · intro h; exact hmono i j h hj
  have hx : x < ℓ := by omega
  have hIn : ∀ a : ℝ, (∀ k, x < k → k < y → a < A (seq k)) ↔
      (∀ z ∈ C, key (seq x) < key z → key z < key (seq y) → a < A z) := by
    intro a
    constructor
    · intro h z hz h1 h2
      obtain ⟨k, hk, rfl⟩ := hsurj z hz
      exact h k ((hord x k hx hk).1 h1) ((hord k y hk hy).1 h2)
    · intro h k hk1 hk2
      exact h _ (hmem k (by omega)) ((hord x k hx (by omega)).2 hk1)
        ((hord k y (by omega) hy).2 hk2)
  have hOut : ∀ a : ℝ, (∀ k < ℓ, (k < x ∨ y < k) → a < A (seq k)) ↔
      (∀ z ∈ C, (key z < key (seq x) ∨ key (seq y) < key z) → a < A z) := by
    intro a
    constructor
    · intro h z hz h1
      obtain ⟨k, hk, rfl⟩ := hsurj z hz
      refine h k hk ?_
      rcases h1 with h1 | h1
      · exact Or.inl ((hord k x hk hx).1 h1)
      · exact Or.inr ((hord y k hy hk).1 h1)
    · intro h k hk h1
      refine h _ (hmem k hk) ?_
      rcases h1 with h1 | h1
      · exact Or.inl ((hord k x hk hx).2 h1)
      · exact Or.inr ((hord y k hy hk).2 h1)
  unfold SelIdx SelArc
  rw [hIn, hOut, hIn, hOut]

/-! #### The candidate family, element-wise -/

section Fam

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
variable (G : Multigraph V α) (T : RootedTree V) (samp : Finset α)

/-- The first end of the sampled edge chosen for the class `Σ = s` (the choice made in
`clsSeq`); the root if `s` is empty. -/
def uOf (s : Finset α) : V := if h : s.Nonempty then (G.ends h.choose).1 else T.root

/-- The second end of the chosen sampled edge. -/
def wOf (s : Finset α) : V := if h : s.Nonempty then (G.ends h.choose).2 else T.root

lemma uOf_pos {s : Finset α} (hs : s.Nonempty) : uOf G T s = (G.ends hs.choose).1 := by
  simp [uOf, hs]

lemma wOf_pos {s : Finset α} (hs : s.Nonempty) : wOf G T s = (G.ends hs.choose).2 := by
  simp [wOf, hs]

/-- **Membership in the selected pairs of one class**, without the listing. -/
theorem mem_pairsOf_iff {s : Finset α} (hs : s.Nonempty) (g h : T.TEdge) :
    (g, h) ∈ pairsOf G T samp s ↔
      g ∈ cls G T samp s ∧ h ∈ cls G T samp s ∧
      T.pathPos (uOf G T s) (wOf G T s) g < T.pathPos (uOf G T s) (wOf G T s) h ∧
      SelArc (cls G T samp s) (T.pathPos (uOf G T s) (wOf G T s)) (treePathSystem G T).A g h := by
  rw [uOf_pos G T hs, wOf_pos G T hs]
  by_cases hC : (cls G T samp s).Nonempty
  · have h' : s.Nonempty ∧ (cls G T samp s).Nonempty := ⟨hs, hC⟩
    obtain ⟨hmem, hsurj, hmono⟩ := clsSeq_spec G T samp s h'.1 h'.2
    set seq := clsSeq G T samp s h'.1 h'.2 with hseq
    set ℓ := (cls G T samp s).card
    set key := T.pathPos (G.ends hs.choose).1 (G.ends hs.choose).2
    have hord : ∀ i j, i < ℓ → j < ℓ → (key (seq i) < key (seq j) ↔ i < j) := by
      intro i j hi hj
      constructor
      · intro hlt; by_contra hc
        rcases Nat.lt_or_ge j i with h2 | h2
        · have := hmono j i h2 hi; exact absurd (lt_trans hlt this) (lt_irrefl _)
        · have : i = j := by omega
          subst this; exact lt_irrefl _ hlt
      · intro hlt; exact hmono i j hlt hj
    unfold pairsOf
    rw [Pipeline.diteT h']
    constructor
    · intro hp
      obtain ⟨⟨x, y⟩, hp, he⟩ := mem_image.1 hp
      obtain ⟨hxy, hxy', hsel⟩ := mem_filter.1 hp
      obtain ⟨hx, hy⟩ := mem_product.1 hxy
      simp only [mem_range] at hx hy
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨hmem x hx, hmem y hy, hmono x y hxy' hy, ?_⟩
      exact (selIdx_iff_selArc hmem hsurj hmono hxy' hy).1 ((sel_iff hxy' hy).1 hsel)
    · rintro ⟨hg, hh, hlt, harc⟩
      obtain ⟨x, hx, rfl⟩ := hsurj g hg
      obtain ⟨y, hy, rfl⟩ := hsurj h hh
      have hxy : x < y := (hord x y hx hy).1 hlt
      refine mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hx, mem_range.2 hy⟩,
        hxy, ?_⟩, rfl⟩
      exact (sel_iff hxy hy).2 ((selIdx_iff_selArc hmem hsurj hmono hxy hy).2 harc)
  · constructor
    · intro hp
      unfold pairsOf at hp
      rw [Pipeline.diteF (fun h' => hC h'.2)] at hp
      simp at hp
    · rintro ⟨hg, -⟩
      exact absurd ⟨g, hg⟩ hC

/-- **Membership in the candidate family**, element-wise: `g, h` lie in one nonempty class, `g`
precedes `h` along the chosen path, and the pair satisfies the arc form of the selection. -/
theorem mem_family_iff (g h : T.TEdge) :
    (g, h) ∈ family G T samp ↔
      (sigma G T samp g).Nonempty ∧ sigma G T samp h = sigma G T samp g ∧
      T.pathPos (uOf G T (sigma G T samp g)) (wOf G T (sigma G T samp g)) g <
        T.pathPos (uOf G T (sigma G T samp g)) (wOf G T (sigma G T samp g)) h ∧
      SelArc (cls G T samp (sigma G T samp g))
        (T.pathPos (uOf G T (sigma G T samp g)) (wOf G T (sigma G T samp g)))
        (treePathSystem G T).A g h := by
  unfold family
  rw [mem_biUnion]
  constructor
  · rintro ⟨s, -, hp⟩
    have hs : s.Nonempty := by
      by_contra hs
      unfold pairsOf at hp
      rw [Pipeline.diteF (fun h' => hs h'.1)] at hp
      simp at hp
    obtain ⟨hg, hh, hlt, harc⟩ := (mem_pairsOf_iff G T samp hs g h).1 hp
    have hgs : sigma G T samp g = s := (mem_cls G T samp).1 hg
    have hhs : sigma G T samp h = s := (mem_cls G T samp).1 hh
    subst hgs
    exact ⟨hs, hhs, hlt, harc⟩
  · rintro ⟨hs, hhs, hlt, harc⟩
    refine ⟨sigma G T samp g, mem_image_of_mem _ (mem_univ g), ?_⟩
    exact (mem_pairsOf_iff G T samp hs g h).2
      ⟨(mem_cls G T samp).2 rfl, (mem_cls G T samp).2 hhs, hlt, harc⟩

end Fam

/-! #### The predicates the machine evaluates -/

section MachinePred

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (T : RootedTree (Fin n)) (samp : Finset (Fin m))
variable (ub : Fin n → Fin n) (dv : Fin n → ℕ) (Ar : Fin n → ℝ)

/-- The bit `[a ∈ samp ∧ v on the path of a]` (signature table). -/
def sbit (v : Fin n) (a : Fin m) : ℕ :=
  if a ∈ samp ∧ ¬(T.Anc (G.ends a).1 v ↔ T.Anc (G.ends a).2 v) then 1 else 0

/-- The ancestor bit relative to the class's chosen endpoint. -/
def anb (v : Fin n) : ℕ := if T.Anc (ub v) v then 1 else 0

/-- `z` is in the (nonempty) class of the non-root `g`. -/
def EP (g z : Fin n) : Prop :=
  ((∀ a, sbit G T samp g a = sbit G T samp z a) ∧ (∃ a, sbit G T samp g a = 1)) ∧
    (g ≠ T.root ∧ z ≠ T.root)

/-- The class table. -/
def ebit (g z : Fin n) : ℕ := if EP G T samp g z then 1 else 0

/-- Position comparison from ancestor bits and depths. -/
def PL (P : Prop) (a : ℕ) (Q : Prop) (b : ℕ) : Prop :=
  (P ∧ ¬Q) ∨ (P ∧ Q ∧ b < a) ∨ (¬P ∧ ¬Q ∧ a < b)

/-- The machine's position comparison. -/
def PLp (x y : Fin n) : Prop := PL (T.Anc (ub x) x) (dv x) (T.Anc (ub y) y) (dv y)

/-- `z` lies strictly inside the arc of `g, h` (in the class of `g`). -/
def CIn (g h z : Fin n) : Prop := EP G T samp g z ∧ (PLp T ub dv g z ∧ PLp T ub dv z h)

/-- `z` lies strictly outside the arc of `g, h` (in the class of `g`). -/
def COut (g h z : Fin n) : Prop := EP G T samp g z ∧ (PLp T ub dv z g ∨ PLp T ub dv h z)

/-- The machine's selection test. -/
def SelP (g h : Fin n) : Prop :=
  (Ar h ≤ Ar g ∧ ((∀ z, ¬CIn G T samp ub dv g h z ∨ Ar g < Ar z) ∨
      (∀ z, ¬COut G T samp ub dv g h z ∨ Ar g < Ar z))) ∨
  (Ar g ≤ Ar h ∧ ((∀ z, ¬CIn G T samp ub dv g h z ∨ Ar h < Ar z) ∨
      (∀ z, ¬COut G T samp ub dv g h z ∨ Ar h < Ar z)))

/-- The machine's output test for the pair `(g, h)`. -/
def OutP (g h : Fin n) : Prop :=
  (EP G T samp g h ∧ PLp T ub dv g h) ∧ SelP G T samp ub dv Ar g h

lemma sbit_eq {v : Fin n} (hv : v ≠ T.root) (a : Fin m) :
    sbit G T samp v a = if a ∈ sigma G T samp ⟨v, hv⟩ then 1 else 0 := by
  simp only [sbit, sigma, mem_filter, treePath, mem_univ, true_and]

lemma sbit_all_iff {g z : Fin n} (hg : g ≠ T.root) (hz : z ≠ T.root) :
    (∀ a, sbit G T samp g a = sbit G T samp z a) ↔
      sigma G T samp ⟨g, hg⟩ = sigma G T samp ⟨z, hz⟩ := by
  constructor
  · intro h; ext a
    have := h a
    rw [sbit_eq G T samp hg, sbit_eq G T samp hz] at this
    by_cases h1 : a ∈ sigma G T samp ⟨g, hg⟩ <;> by_cases h2 : a ∈ sigma G T samp ⟨z, hz⟩ <;>
      simp_all
  · intro h a; rw [sbit_eq G T samp hg, sbit_eq G T samp hz, h]

lemma sbit_ex_iff {g : Fin n} (hg : g ≠ T.root) :
    (∃ a, sbit G T samp g a = 1) ↔ (sigma G T samp ⟨g, hg⟩).Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    rw [sbit_eq G T samp hg] at ha
    by_cases h : a ∈ sigma G T samp ⟨g, hg⟩
    · exact ⟨a, h⟩
    · simp [h] at ha
  · rintro ⟨a, ha⟩; exact ⟨a, by rw [sbit_eq G T samp hg, Pipeline.iteT ha]⟩

variable {G T samp ub dv Ar}

/-- `PL` is the position order of `pathPos`. -/
lemma PL_iff {u w : Fin n} {d0 : ℕ} (hd : ∀ v, dv v + d0 = T.depth v) {x y : Fin n}
    (hx : x ≠ T.root) (hy : y ≠ T.root) :
    PL (T.Anc u x) (dv x) (T.Anc u y) (dv y) ↔ T.pathPos u w ⟨x, hx⟩ < T.pathPos u w ⟨y, hy⟩ := by
  have h1 : 0 < T.depth x := RootedTree.depth_pos_of_ne_root (g := x) hx
  have h2 : 0 < T.depth y := RootedTree.depth_pos_of_ne_root (g := y) hy
  have ex := hd x; have ey := hd y
  have k1 : T.pathPos u w ⟨x, hx⟩ = if T.Anc u x then -(T.depth x : ℤ) else (T.depth x : ℤ) := rfl
  have k2 : T.pathPos u w ⟨y, hy⟩ = if T.Anc u y then -(T.depth y : ℤ) else (T.depth y : ℤ) := rfl
  rw [k1, k2]
  unfold PL
  by_cases hP : T.Anc u x <;> by_cases hQ : T.Anc u y
  · rw [Pipeline.iteT hP, Pipeline.iteT hQ]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩)
      · exact absurd hQ h
      · omega
      · exact absurd hP h
    · intro h; exact Or.inr (Or.inl ⟨hP, hQ, by omega⟩)
  · rw [Pipeline.iteT hP, Pipeline.iteF hQ]
    constructor
    · intro; omega
    · intro; exact Or.inl ⟨hP, hQ⟩
  · rw [Pipeline.iteF hP, Pipeline.iteT hQ]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩)
      · exact absurd h hP
      · exact absurd h hP
      · exact absurd hQ h
    · intro; omega
  · rw [Pipeline.iteF hP, Pipeline.iteF hQ]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩)
      · exact absurd h hP
      · exact absurd h hP
      · omega
    · intro h; exact Or.inr (Or.inr ⟨hP, hQ, by omega⟩)

/-- **The machine's output test is membership in the candidate family.** -/
theorem outP_iff (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hub : ∀ v (hv : v ≠ T.root), ub v = uOf G T (sigma G T samp ⟨v, hv⟩))
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) (g h : Fin n) :
    OutP G T samp ub dv Ar g h ↔
      ∃ (hg : g ≠ T.root) (hh : h ≠ T.root), ((⟨g, hg⟩, ⟨h, hh⟩) : T.TEdge × T.TEdge) ∈
        family G T samp := by
  -- reduction of the class test
  have hEP : ∀ {z : Fin n} (hg : g ≠ T.root), (EP G T samp g z ↔ ∃ hz : z ≠ T.root,
      (sigma G T samp ⟨g, hg⟩).Nonempty ∧ sigma G T samp ⟨z, hz⟩ = sigma G T samp ⟨g, hg⟩) := by
    intro z hg
    constructor
    · rintro ⟨⟨hall, hex⟩, -, hz⟩
      exact ⟨hz, (sbit_ex_iff G T samp hg).1 hex, ((sbit_all_iff G T samp hg hz).1 hall).symm⟩
    · rintro ⟨hz, hne, heq⟩
      exact ⟨⟨(sbit_all_iff G T samp hg hz).2 heq.symm, (sbit_ex_iff G T samp hg).2 hne⟩, hg, hz⟩
  -- positions of class members
  have hPL : ∀ {x y : Fin n} (hg : g ≠ T.root) (hx : x ≠ T.root) (hy : y ≠ T.root),
      sigma G T samp ⟨x, hx⟩ = sigma G T samp ⟨g, hg⟩ →
      sigma G T samp ⟨y, hy⟩ = sigma G T samp ⟨g, hg⟩ →
      (PLp T ub dv x y ↔
        T.pathPos (uOf G T (sigma G T samp ⟨g, hg⟩)) (wOf G T (sigma G T samp ⟨g, hg⟩)) ⟨x, hx⟩ <
        T.pathPos (uOf G T (sigma G T samp ⟨g, hg⟩)) (wOf G T (sigma G T samp ⟨g, hg⟩))
          ⟨y, hy⟩) := by
    intro x y hg hx hy hxs hys
    unfold PLp
    rw [hub x hx, hub y hy, hxs, hys]
    exact PL_iff hd hx hy
  constructor
  · rintro ⟨⟨hgh, hlt⟩, hsel⟩
    have hg : g ≠ T.root := hgh.2.1
    obtain ⟨hh, hne, hhs⟩ := (hEP hg).1 hgh
    refine ⟨hg, hh, (mem_family_iff G T samp _ _).2 ⟨hne, hhs, ?_, ?_⟩⟩
    · exact (hPL hg hg hh rfl hhs).1 hlt
    · -- the arc conditions
      set key := T.pathPos (uOf G T (sigma G T samp ⟨g, hg⟩)) (wOf G T (sigma G T samp ⟨g, hg⟩))
      have hIn : ∀ (b : ℝ), (∀ z, ¬CIn G T samp ub dv g h z ∨ b < Ar z) →
          ∀ z ∈ cls G T samp (sigma G T samp ⟨g, hg⟩), key ⟨g, hg⟩ < key z →
            key z < key ⟨h, hh⟩ → b < (treePathSystem G T).A z := by
        intro b hb z hz h1 h2
        have hzs := (mem_cls G T samp).1 hz
        rcases hb z.1 with hb | hb
        · exfalso; apply hb
          refine ⟨(hEP hg).2 ⟨z.2, hne, hzs⟩, (hPL hg hg z.2 rfl hzs).2 h1,
            (hPL hg z.2 hh hzs hhs).2 h2⟩
        · rwa [hA z.1 z.2] at hb
      have hOut : ∀ (b : ℝ), (∀ z, ¬COut G T samp ub dv g h z ∨ b < Ar z) →
          ∀ z ∈ cls G T samp (sigma G T samp ⟨g, hg⟩), (key z < key ⟨g, hg⟩ ∨
            key ⟨h, hh⟩ < key z) → b < (treePathSystem G T).A z := by
        intro b hb z hz h1
        have hzs := (mem_cls G T samp).1 hz
        rcases hb z.1 with hb | hb
        · exfalso; apply hb
          refine ⟨(hEP hg).2 ⟨z.2, hne, hzs⟩, ?_⟩
          rcases h1 with h1 | h1
          · exact Or.inl ((hPL hg z.2 hg hzs rfl).2 h1)
          · exact Or.inr ((hPL hg hh z.2 hhs hzs).2 h1)
        · rwa [hA z.1 z.2] at hb
      unfold SelArc
      rw [← hA g hg, ← hA h hh]
      rcases hsel with ⟨hc, hb | hb⟩ | ⟨hc, hb | hb⟩
      · exact Or.inl ⟨hc, Or.inl (hIn _ hb)⟩
      · exact Or.inl ⟨hc, Or.inr (hOut _ hb)⟩
      · exact Or.inr ⟨hc, Or.inl (hIn _ hb)⟩
      · exact Or.inr ⟨hc, Or.inr (hOut _ hb)⟩
  · rintro ⟨hg, hh, hmem⟩
    obtain ⟨hne, hhs, hlt, harc⟩ := (mem_family_iff G T samp _ _).1 hmem
    have hgh : EP G T samp g h := (hEP hg).2 ⟨hh, hne, hhs⟩
    refine ⟨⟨hgh, (hPL hg hg hh rfl hhs).2 hlt⟩, ?_⟩
    set key := T.pathPos (uOf G T (sigma G T samp ⟨g, hg⟩)) (wOf G T (sigma G T samp ⟨g, hg⟩))
    have hIn : ∀ (b : ℝ), (∀ z ∈ cls G T samp (sigma G T samp ⟨g, hg⟩), key ⟨g, hg⟩ < key z →
          key z < key ⟨h, hh⟩ → b < (treePathSystem G T).A z) →
        ∀ z, ¬CIn G T samp ub dv g h z ∨ b < Ar z := by
      intro b hb z
      by_cases hc : CIn G T samp ub dv g h z
      · obtain ⟨hz, h1, h2⟩ := hc
        obtain ⟨hzr, -, hzs⟩ := (hEP hg).1 hz
        right
        rw [hA z hzr]
        exact hb ⟨z, hzr⟩ ((mem_cls G T samp).2 hzs) ((hPL hg hg hzr rfl hzs).1 h1)
          ((hPL hg hzr hh hzs hhs).1 h2)
      · exact Or.inl hc
    have hOut : ∀ (b : ℝ), (∀ z ∈ cls G T samp (sigma G T samp ⟨g, hg⟩), (key z < key ⟨g, hg⟩ ∨
          key ⟨h, hh⟩ < key z) → b < (treePathSystem G T).A z) →
        ∀ z, ¬COut G T samp ub dv g h z ∨ b < Ar z := by
      intro b hb z
      by_cases hc : COut G T samp ub dv g h z
      · obtain ⟨hz, h1⟩ := hc
        obtain ⟨hzr, -, hzs⟩ := (hEP hg).1 hz
        right
        rw [hA z hzr]
        refine hb ⟨z, hzr⟩ ((mem_cls G T samp).2 hzs) ?_
        rcases h1 with h1 | h1
        · exact Or.inl ((hPL hg hzr hg hzs rfl).1 h1)
        · exact Or.inr ((hPL hg hh hzr hhs hzs).1 h1)
      · exact Or.inl hc
    unfold SelArc at harc
    unfold SelP
    rw [hA g hg, hA h hh]
    rcases harc with ⟨hc, hb | hb⟩ | ⟨hc, hb | hb⟩
    · exact Or.inl ⟨hc, Or.inl (hIn _ hb)⟩
    · exact Or.inl ⟨hc, Or.inr (hOut _ hb)⟩
    · exact Or.inr ⟨hc, Or.inl (hIn _ hb)⟩
    · exact Or.inr ⟨hc, Or.inr (hOut _ hb)⟩

end MachinePred

/-! ### (B) The program

Registers `20–31` hold the parameters and are never written: `20 = n`, `21 = m`, `22 = S0`
(signature table), `23 = PB` (parent array), `24 = EB` (edge ends), `25 = SB` (sample bits),
`26 = DB` (depths), `27 = UB` (chosen endpoints), `28 = AN0` (ancestor table), `29 = AB` (real
base of the capacities `A`), `30 = OB` (output pairs), `31 = E0` (class table). Registers below
`20` are scratch; register `10` counts the output pairs. -/

/-- `load (b + x)`. -/
def ld (b x : Expr) : Expr := .load (.bin .add b x)

/-- `[e = 0]`. -/
def notZ (e : Expr) : Expr := .bin .eq e (.const 0)

/-- The capacity `A` of the vertex `x` (real memory at `AB + x`). -/
def rA (x : Expr) : RExpr := .load (.bin .add (.reg 29) x)

/-- The position comparison from ancestor bits `ax, ay` and depths `dx, dy`. -/
def plt (ax dx ay dy : Expr) : Expr :=
  .bin .or (.bin .or (.bin .mul ax (notZ ay)) (.bin .mul (.bin .mul ax ay) (.bin .lt dy dx)))
    (.bin .mul (.bin .mul (notZ ax) (notZ ay)) (.bin .lt dx dy))

/-- Position comparison of the vertices in the expressions `x, y` (tables `AN0`, `DB`). -/
def pltV (x y : Expr) : Expr :=
  plt (ld (.reg 28) x) (ld (.reg 26) x) (ld (.reg 28) y) (ld (.reg 26) y)

/-- `[x is not the root]` via the parent array. -/
def nr (x : Expr) : Expr := notZ (.bin .eq (ld (.reg 23) x) x)

/-- Phase 1 body (`t` in register `1`, `v = t / m`, `a = t % m`): the signature bit. -/
def p1Body : Stmt :=
  .seq (.assign 2 (.bin .div (.reg 1) (.reg 21))) (.seq (.assign 3 (.bin .mod (.reg 1) (.reg 21)))
  (.seq (.assign 16 (ld (.reg 24) (.bin .add (.reg 3) (.reg 3)))) (.seq (.assign 17 (.reg 20))
  (.seq (Pipeline.climb 2) (.seq (.assign 6 (.bin .eq (.reg 16) (.reg 2)))
  (.seq (.assign 16 (ld (.reg 24) (.bin .add (.bin .add (.reg 3) (.reg 3)) (.const 1))))
  (.seq (.assign 17 (.reg 20)) (.seq (Pipeline.climb 2)
  (.seq (.assign 7 (.bin .eq (.reg 16) (.reg 2)))
  (.seq (.store (.bin .add (.reg 22) (.reg 1))
      (.bin .mul (ld (.reg 25) (.reg 3)) (.bin .xor (.reg 6) (.reg 7))))
  (.assign 1 (.bin .add (.reg 1) (.const 1)))))))))))))

def p1Loop : Stmt := .loop (.bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 21))) p1Body

/-- Phase 2 body (`v` in register `1`): the ancestor bit `[v ⊒ ub v]`. -/
def p2Body : Stmt :=
  .seq (.assign 16 (ld (.reg 27) (.reg 1))) (.seq (.assign 17 (.reg 20))
  (.seq (Pipeline.climb 1) (.seq (.store (.bin .add (.reg 28) (.reg 1)) (.bin .eq (.reg 16) (.reg 1)))
  (.assign 1 (.bin .add (.reg 1) (.const 1))))))

def p2Loop : Stmt := .loop (.bin .lt (.reg 1) (.reg 20)) p2Body

/-- The signature bit of the vertex in register `x` at the sampled edge in register `4`. -/
def sB (x : ℕ) : Expr := ld (.reg 22) (.bin .add (.bin .mul (.reg x) (.reg 21)) (.reg 4))

/-- Row comparison body (`g, z` in registers `2, 3`; counter `4`; flags `11` (equal), `12`
(row of `g` nonempty)). -/
def rowBody : Stmt :=
  .seq (.assign 11 (.bin .mul (.reg 11) (.bin .eq (sB 2) (sB 3))))
  (.seq (.assign 12 (.bin .or (.reg 12) (sB 2))) (.assign 4 (.bin .add (.reg 4) (.const 1))))

def rowLoop : Stmt := .loop (.bin .lt (.reg 4) (.reg 21)) rowBody

/-- Phase 3 body (`t` in register `1`, `g = t / n`, `z = t % n`): the class bit. -/
def p3Body : Stmt :=
  .seq (.assign 2 (.bin .div (.reg 1) (.reg 20))) (.seq (.assign 3 (.bin .mod (.reg 1) (.reg 20)))
  (.seq (.assign 4 (.const 0)) (.seq (.assign 11 (.const 1)) (.seq (.assign 12 (.const 0))
  (.seq rowLoop (.seq (.store (.bin .add (.reg 31) (.reg 1))
      (.bin .mul (.bin .mul (.reg 11) (.reg 12)) (.bin .mul (nr (.reg 2)) (nr (.reg 3)))))
  (.assign 1 (.bin .add (.reg 1) (.const 1)))))))))

def p3Loop : Stmt := .loop (.bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 20))) p3Body

/-- The `z` loop body (`g, h, z` in registers `2, 3, 5`): the four arc flags `15, 18, 19, 8`. -/
def zBody : Stmt :=
  .seq (.assign 14 (ld (.reg 31) (.bin .add (.bin .mul (.reg 2) (.reg 20)) (.reg 5))))
  (.seq (.assign 6 (.bin .mul (.reg 14) (.bin .mul (pltV (.reg 2) (.reg 5)) (pltV (.reg 5) (.reg 3)))))
  (.seq (.assign 7 (.bin .mul (.reg 14) (.bin .or (pltV (.reg 5) (.reg 2)) (pltV (.reg 3) (.reg 5)))))
  (.seq (.assign 15 (.bin .mul (.reg 15) (.bin .or (notZ (.reg 6)) (.rlt (rA (.reg 2)) (rA (.reg 5))))))
  (.seq (.assign 18 (.bin .mul (.reg 18) (.bin .or (notZ (.reg 7)) (.rlt (rA (.reg 2)) (rA (.reg 5))))))
  (.seq (.assign 19 (.bin .mul (.reg 19) (.bin .or (notZ (.reg 6)) (.rlt (rA (.reg 3)) (rA (.reg 5))))))
  (.seq (.assign 8 (.bin .mul (.reg 8) (.bin .or (notZ (.reg 7)) (.rlt (rA (.reg 3)) (rA (.reg 5))))))
  (.assign 5 (.bin .add (.reg 5) (.const 1)))))))))

def zLoop : Stmt := .loop (.bin .lt (.reg 5) (.reg 20)) zBody

/-- The selection test from the four flags. -/
def selE : Expr :=
  .bin .or (.bin .mul (.rle (rA (.reg 3)) (rA (.reg 2))) (.bin .or (.reg 15) (.reg 18)))
    (.bin .mul (.rle (rA (.reg 2)) (rA (.reg 3))) (.bin .or (.reg 19) (.reg 8)))

/-- Append the pair `(g, h)` (registers `2, 3`) to the output (count in register `10`). -/
def emit : Stmt :=
  .seq (.store (.bin .add (.reg 30) (.bin .add (.reg 10) (.reg 10))) (.reg 2))
  (.seq (.store (.bin .add (.bin .add (.reg 30) (.bin .add (.reg 10) (.reg 10))) (.const 1)) (.reg 3))
  (.assign 10 (.bin .add (.reg 10) (.const 1))))

/-- Phase 4 body (`t` in register `1`, `g = t / n`, `h = t % n`). -/
def p4Body : Stmt :=
  .seq (.assign 2 (.bin .div (.reg 1) (.reg 20))) (.seq (.assign 3 (.bin .mod (.reg 1) (.reg 20)))
  (.seq (.assign 13 (.bin .mul (ld (.reg 31) (.reg 1)) (pltV (.reg 2) (.reg 3))))
  (.seq (.assign 15 (.const 1)) (.seq (.assign 18 (.const 1)) (.seq (.assign 19 (.const 1))
  (.seq (.assign 8 (.const 1)) (.seq (.assign 5 (.const 0)) (.seq zLoop
  (.seq (.assign 9 (.bin .mul (.reg 13) selE)) (.seq (.cond (.reg 9) emit .nop)
  (.assign 1 (.bin .add (.reg 1) (.const 1)))))))))))))

def p4Loop : Stmt := .loop (.bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 20))) p4Body

/-- **The selection program.** -/
def selProg : Stmt :=
  .seq (.assign 1 (.const 0)) (.seq p1Loop (.seq (.assign 1 (.const 0)) (.seq p2Loop
  (.seq (.assign 1 (.const 0)) (.seq p3Loop (.seq (.assign 1 (.const 0))
  (.seq (.assign 10 (.const 0)) p4Loop)))))))

/-! ### (C) Evaluation helpers -/

/-- The `0/1` indicator of a proposition. -/
def ind (P : Prop) : ℕ := if P then 1 else 0

lemma ind_eq (P : Prop) [Decidable P] : (if P then 1 else 0 : ℕ) = ind P := by
  unfold ind; by_cases h : P <;> simp [h]

lemma ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

lemma ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> omega

lemma ind_one {P : Prop} : ind P = 1 ↔ P := by unfold ind; split_ifs with h <;> simp [h]

lemma ind_mul (P Q : Prop) : ind P * ind Q = ind (P ∧ Q) := by
  unfold ind; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

section Ev

open Pipeline

variable {w : ℕ} {st : State}

lemma evI {e : Expr} {P : Prop} [Decidable P] (h : e.eval w st = some (if P then 1 else 0)) :
    e.eval w st = some (ind P) := by rw [h, ind_eq]

lemma ev_div {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x) (hb : b.eval w st = some y)
    (h : x < 2 ^ w) : (Expr.bin .div a b).eval w st = some (x / y) :=
  ev_bin ha hb (lt_of_le_of_lt (Nat.div_le_self x y) h)

lemma ev_mod {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x) (hb : b.eval w st = some y)
    (hy : 0 < y) (h : y < 2 ^ w) : (Expr.bin .mod a b).eval w st = some (x % y) :=
  ev_bin ha hb (lt_trans (Nat.mod_lt x hy) h)

lemma ev_rlt {a b : RExpr} {x y : ℝ} (ha : a.eval w st = some x) (hb : b.eval w st = some y)
    (hw : 0 < w) : (Expr.rlt a b).eval w st = some (ind (x < y)) := by
  simp [Expr.eval, ha, hb, hw, ind]

lemma ev_rle {a b : RExpr} {x y : ℝ} (ha : a.eval w st = some x) (hb : b.eval w st = some y)
    (hw : 0 < w) : (Expr.rle a b).eval w st = some (ind (x ≤ y)) := by
  simp [Expr.eval, ha, hb, hw, ind]

lemma ev_andI {a b : Expr} {P Q : Prop} (ha : a.eval w st = some (ind P))
    (hb : b.eval w st = some (ind Q)) (hw : 1 < 2 ^ w) :
    (Expr.bin .mul a b).eval w st = some (ind (P ∧ Q)) := by
  rw [ev_mul ha hb (by rw [ind_mul]; exact lt_of_le_of_lt (ind_le _) hw), ind_mul]

lemma ev_orI {a b : Expr} {P Q : Prop} (ha : a.eval w st = some (ind P))
    (hb : b.eval w st = some (ind Q)) (hw : 1 < 2 ^ w) :
    (Expr.bin .or a b).eval w st = some (ind (P ∨ Q)) := by
  unfold ind at ha hb ⊢
  rw [ev_or ha hb hw, ind_eq, ind]

lemma ev_xorI {a b : Expr} {P Q : Prop} (ha : a.eval w st = some (ind P))
    (hb : b.eval w st = some (ind Q)) (hw : 1 < 2 ^ w) :
    (Expr.bin .xor a b).eval w st = some (ind ¬(P ↔ Q)) := by
  unfold ind at ha hb ⊢
  rw [ev_xor ha hb hw, ind_eq, ind]

lemma ev_notZ {e : Expr} {P : Prop} (h : e.eval w st = some (ind P)) (hw : 1 < 2 ^ w) :
    (notZ e).eval w st = some (ind ¬P) := by
  unfold notZ
  rw [ev_eq h (ev_const (by omega)) hw]
  unfold ind; by_cases hP : P <;> simp [hP]

lemma ev_ltI {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x) (hb : b.eval w st = some y)
    (hw : 1 < 2 ^ w) : (Expr.bin .lt a b).eval w st = some (ind (x < y)) :=
  evI (ev_lt ha hb hw)

lemma ev_eqI {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x) (hb : b.eval w st = some y)
    (hw : 1 < 2 ^ w) : (Expr.bin .eq a b).eval w st = some (ind (x = y)) :=
  evI (ev_eq ha hb hw)

lemma ev_plt {ax dx ay dy : Expr} {P Q : Prop} {a b : ℕ} (hax : ax.eval w st = some (ind P))
    (hdx : dx.eval w st = some a) (hay : ay.eval w st = some (ind Q))
    (hdy : dy.eval w st = some b) (hw : 1 < 2 ^ w) :
    (plt ax dx ay dy).eval w st = some (ind (PL P a Q b)) := by
  unfold plt
  rw [ev_orI (ev_orI (ev_andI hax (ev_notZ hay hw) hw)
    (ev_andI (ev_andI hax hay hw) (ev_ltI hdy hdx hw) hw) hw)
    (ev_andI (ev_andI (ev_notZ hax hw) (ev_notZ hay hw) hw) (ev_ltI hdx hdy hw) hw) hw]
  congr 1
  apply ind_congr
  unfold PL; tauto

lemma ev_ld {b x : Expr} {bv xv : ℕ} (hb : b.eval w st = some bv) (hx : x.eval w st = some xv)
    (h : bv + xv < 2 ^ w) : (ld b x).eval w st = some (st.mem (bv + xv)) :=
  ev_load (ev_add hb hx h)

lemma rev_rA {AB : ℕ} {x : Expr} {xv : ℕ} (h29 : st.regs 29 = AB) (hx : x.eval w st = some xv)
    (h : AB + xv < 2 ^ w) : (rA x).eval w st = some (st.rmem (AB + xv)) := by
  unfold rA
  rw [rev_load (ev_add (ev_reg 29) hx (by rw [h29]; exact h)), h29]

end Ev

/-! ### (D) Layout and input -/

/-- The base addresses. -/
structure Addr where
  S0 : ℕ
  PB : ℕ
  EB : ℕ
  SB : ℕ
  DB : ℕ
  UB : ℕ
  AN0 : ℕ
  AB : ℕ
  OB : ℕ
  E0 : ℕ

/-- The memory layout: inputs below `S0`; then the signature table, the ancestor table, the class
table and the output; everything fits in a word. -/
structure Lay (n m : ℕ) (L : Addr) (w : ℕ) : Prop where
  pb : L.PB + n ≤ L.S0
  eb : L.EB + 2 * m ≤ L.S0
  sb : L.SB + m ≤ L.S0
  db : L.DB + n ≤ L.S0
  ub : L.UB + n ≤ L.S0
  s0 : L.S0 + n * m ≤ L.AN0
  an : L.AN0 + n ≤ L.E0
  e0 : L.E0 + n * n ≤ L.OB
  hw : L.OB + 2 * (n * n) + n + m + 4 < 2 ^ w
  ab : L.AB + n < 2 ^ w

section Inp

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (T : RootedTree (Fin n)) (samp : Finset (Fin m))
variable (ub : Fin n → Fin n) (dv : Fin n → ℕ) (Ar : Fin n → ℝ) (L : Addr)

/-- The input: parameters in registers `20–31`; parent array, edge ends, sample bits, depths,
chosen endpoints (word memory) and capacities `A` (real memory). -/
def Inp (st : State) : Prop :=
  (st.regs 20 = n ∧ st.regs 21 = m ∧ st.regs 22 = L.S0 ∧ st.regs 23 = L.PB ∧ st.regs 24 = L.EB ∧
    st.regs 25 = L.SB ∧ st.regs 26 = L.DB ∧ st.regs 27 = L.UB ∧ st.regs 28 = L.AN0 ∧
    st.regs 29 = L.AB ∧ st.regs 30 = L.OB ∧ st.regs 31 = L.E0) ∧
  (∀ v : Fin n, st.mem (L.PB + v) = T.parent v) ∧
  (∀ a : Fin m, st.mem (L.EB + 2 * a) = (G.ends a).1 ∧ st.mem (L.EB + 2 * a + 1) = (G.ends a).2) ∧
  (∀ a : Fin m, st.mem (L.SB + a) = ind (a ∈ samp)) ∧
  (∀ v : Fin n, st.mem (L.DB + v) = dv v) ∧
  (∀ v : Fin n, st.mem (L.UB + v) = ub v) ∧
  (∀ v : Fin n, st.rmem (L.AB + v) = Ar v)

variable {G T samp ub dv Ar L}

/-- The input survives register writes below `20`, unchanged real memory and memory writes at or
above `S0`. -/
lemma Inp.frame {w : ℕ} (hl : Lay n m L w) {s s' : State} (h : Inp G T samp ub dv Ar L s)
    (hr : ∀ i, 20 ≤ i → s'.regs i = s.regs i) (hrm : s'.rmem = s.rmem)
    (hm : ∀ x, x < L.S0 → s'.mem x = s.mem x) : Inp G T samp ub dv Ar L s' := by
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩, hP, hE, hS, hD, hU, hA⟩ := h
  have pb := hl.pb; have eb := hl.eb; have sb := hl.sb; have db := hl.db; have ubb := hl.ub
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun v => ?_, fun a => ⟨?_, ?_⟩,
    fun a => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
  all_goals first
    | (rw [hr _ (by norm_num)]; assumption)
    | (rw [hm _ (by have := v.2; omega)]; first | exact hP v | exact hD v | exact hU v)
    | (rw [hm _ (by have := a.2; omega)]; first | exact (hE a).1 | exact (hE a).2 | exact hS a)
    | (rw [hrm]; exact hA v)

end Inp

/-! ### (E) Phase 1: the signature table -/

section Phase1

open Pipeline

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {samp : Finset (Fin m)}
variable {ub : Fin n → Fin n} {dv : Fin n → ℕ} {Ar : Fin n → ℝ} {L : Addr}
variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma climb_bit (T : RootedTree (Fin n)) (x e : Fin n) :
    ind ((((gstep T e)^[n - 0] x : Fin n) : ℕ) = (e : ℕ)) = ind (T.Anc x e) := by
  apply ind_congr
  rw [Nat.sub_zero, Fin.val_inj]
  have := gstep_iter_eq_iff T x e
  rwa [Fintype.card_fin] at this

lemma divmod_fin {t : ℕ} (ht : t < n * m) : t / m < n ∧ t % m < m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at ht
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt t hm⟩

variable (G T samp ub dv Ar L) in
/-- Phase 1's invariant with `r` entries remaining. -/
def I1 (r : ℕ) (s : State) : Prop :=
  r ≤ n * m ∧ s.regs 1 = n * m - r ∧ Inp G T samp ub dv Ar L s ∧
    ∀ (v : Fin n) (a : Fin m), (v : ℕ) * m + a < n * m - r →
      s.mem (L.S0 + ((v : ℕ) * m + a)) = sbit G T samp v a

theorem p1Body_triple (hl : Lay n m L w) (r : ℕ) :
    Triple w p ω (I1 G T samp ub dv Ar L (r + 1)) p1Body
      (fun o s => o = .normal ∧ I1 G T samp ub dv Ar L r s) (n * 52 + 100) := by
  have hw := hl.hw
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have pb := hl.pb; have eb := hl.eb; have sb := hl.sb; have s0 := hl.s0; have an := hl.an
  have e0 := hl.e0
  apply X_of
  rintro s ⟨hr, h1, hI, hT⟩
  have hI' := hI
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩, hP, hE, hS, hD, hU, hA⟩ :=
    hI'
  set t := n * m - (r + 1) with ht
  have htl : t < n * m := by omega
  obtain ⟨hvn, ham⟩ := divmod_fin htl
  have hm0 : 0 < m := by omega
  set vF : Fin n := ⟨t / m, hvn⟩ with hvF
  set aF : Fin m := ⟨t % m, ham⟩ with haF
  have htv : (vF : ℕ) * m + aF = t := by
    simp only [hvF, haF]; rw [Nat.mul_comm]; exact Nat.div_add_mod t m
  have hnm : n * m ≤ L.AN0 := by omega
  have bnd : L.OB + 2 * (n * n) + n + m + 4 < 2 ^ w := hw
  -- the first climb
  set x1 : Fin n := (G.ends aF).1 with hx1
  set x2 : Fin n := (G.ends aF).2 with hx2
  set s4 : State := { { { { s with regs := Function.update s.regs 2 (t / m) } with
      regs := Function.update (Function.update s.regs 2 (t / m)) 3 (t % m) } with
      regs := Function.update (Function.update (Function.update s.regs 2 (t / m)) 3 (t % m))
        16 x1 } with
      regs := Function.update (Function.update (Function.update (Function.update s.regs 2
        (t / m)) 3 (t % m)) 16 x1) 17 n } with hs4
  have c1 := climb_triple (w := w) (p := p) (ω := ω) T (PB := L.PB) (E := 2) (by omega) (by omega) x1 vF s4
    (by omega) (by simp [hs4, h23]) (by simp [hs4, hvF]) (by simp [hs4]) (by simp [hs4])
    (fun u => by simp only [hs4]; exact hP u)
  set s5 := climbSt n T s4 x1 vF 0 with hs5
  set b1 : ℕ := ind (T.Anc x1 vF) with hb1
  set s6 : State := { s5 with regs := Function.update s5.regs 6 b1 } with hs6
  set s8 : State := { { s6 with regs := Function.update s6.regs 16 x2 } with
      regs := Function.update (Function.update s6.regs 16 x2) 17 n } with hs8
  have c2 := climb_triple (w := w) (p := p) (ω := ω) T (PB := L.PB) (E := 2) (by omega) (by omega) x2 vF s8
    (by omega) (by simp [hs8, hs6, hs5, climbSt, hs4, h23])
    (by simp [hs8, hs6, hs5, climbSt, hs4, hvF]) (by simp [hs8]) (by simp [hs8])
    (fun u => by simp only [hs8, hs6, hs5, climbSt, hs4]; exact hP u)
  set s9 := climbSt n T s8 x2 vF 0 with hs9
  set b2 : ℕ := ind (T.Anc x2 vF) with hb2
  set s10 : State := { s9 with regs := Function.update s9.regs 7 b2 } with hs10
  set bit : ℕ := sbit G T samp vF aF with hbit
  -- register and memory facts along the way
  have m10 : s10.mem = s.mem := by simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4]
  have rm10 : s10.rmem = s.rmem := by simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4]
  have r10 : ∀ i, 20 ≤ i → s10.regs i = s.regs i := by
    intro i hi
    have : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 16 ∧ i ≠ 17 := by omega
    simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4, this]
  have r10_1 : s10.regs 1 = t := by simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4, h1]
  have r10_3 : s10.regs 3 = t % m := by simp [hs10, hs9, climbSt, hs8, hs6, hs5, hs4]
  have r10_6 : s10.regs 6 = b1 := by simp [hs10, hs9, climbSt, hs8, hs6]
  have r10_7 : s10.regs 7 = b2 := by simp [hs10]
  have eBit : (Expr.bin .mul (ld (.reg 25) (.reg 3)) (.bin .xor (.reg 6) (.reg 7))).eval w s10 =
      some bit := by
    have e1 : (ld (.reg 25) (.reg 3)).eval w s10 = some (ind (aF ∈ samp)) := by
      rw [ev_ld (ev_reg 25) (ev_reg 3) (by rw [r10 25 (by norm_num), h25, r10_3]; omega),
        r10 25 (by norm_num), h25, r10_3, m10]
      exact congrArg some (hS aF)
    have e2 : (Expr.bin .xor (.reg 6) (.reg 7)).eval w s10 =
        some (ind ¬(T.Anc x1 vF ↔ T.Anc x2 vF)) :=
      ev_xorI (by rw [ev_reg, r10_6]) (by rw [ev_reg, r10_7]) hw1
    rw [ev_andI e1 e2 hw1, hbit, sbit, ind_eq]
  have eAddr : (Expr.bin .add (.reg 22) (.reg 1)).eval w s10 = some (L.S0 + t) := by
    rw [ev_add (ev_reg 22) (ev_reg 1) (by rw [r10 22 (by norm_num), h22, r10_1]; omega),
      r10 22 (by norm_num), h22, r10_1]
  refine X_fin (X_seq (X_assign (r := 2) (v := t / m) ?_)
    (X_seq (X_assign (r := 3) (v := t % m) ?_)
    (X_seq (X_assign (r := 16) (v := x1) ?_)
    (X_seq (X_assign (r := 17) (v := n) ?_)
    (X_seq c1
    (X_seq (X_assign (r := 6) (v := b1) ?_)
    (X_seq (X_assign (r := 16) (v := x2) ?_)
    (X_seq (X_assign (r := 17) (v := n) ?_)
    (X_seq c2
    (X_seq (X_assign (r := 7) (v := b2) ?_)
    (X_seq (X_store eAddr eBit)
    (X_assign (r := 1) (v := t + 1) ?_)))))))))))) ?_ ?_
  · rw [ev_div (ev_reg 1) (ev_reg 21) (by rw [h1]; omega), h1, h21]
  · rw [ev_mod (ev_reg 1) (ev_reg 21) (by simp [h21]; omega) (by simp [h21]; omega)]
    simp [h1, h21]
  · dsimp only
    have : L.EB + (t % m + t % m) = L.EB + 2 * (aF : ℕ) := by simp only [haF]; ring
    rw [ev_ld (ev_reg 24) (ev_add (ev_reg 3) (ev_reg 3) (by simp; omega)) (by simp [h24]; omega)]
    simp only [Function.update_apply, show (24 : ℕ) ≠ 3 by norm_num, show (24 : ℕ) ≠ 2 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, ite_true, ite_false, h24]
    rw [this, (hE aF).1]
  · simp [ev_reg, h20]
  · show (Expr.bin .eq (.reg 16) (.reg 2)).eval w s5 = some b1
    rw [ev_eqI (ev_reg 16) (ev_reg 2) hw1]
    have r16 : s5.regs 16 = ((gstep T vF)^[n - 0] x1 : Fin n) := by simp [hs5, climbSt]
    have r2 : s5.regs 2 = vF := by simp [hs5, climbSt, hs4, hvF]
    rw [r16, r2, climb_bit]
  · show (ld (.reg 24) (.bin .add (.bin .add (.reg 3) (.reg 3)) (.const 1))).eval w s6 =
      some (x2 : ℕ)
    have r3 : s6.regs 3 = t % m := by simp [hs6, hs5, climbSt, hs4]
    have r24 : s6.regs 24 = L.EB := by simp [hs6, hs5, climbSt, hs4, h24]
    have mm : s6.mem = s.mem := by simp [hs6, hs5, climbSt, hs4]
    rw [ev_ld (ev_reg 24) (ev_add (ev_add (ev_reg 3) (ev_reg 3) (by rw [r3]; omega))
      (ev_const hw1) (by rw [r3]; omega)) (by rw [r24, r3]; omega), r24, r3, mm]
    have : L.EB + (t % m + t % m + 1) = L.EB + 2 * (aF : ℕ) + 1 := by simp only [haF]; ring
    rw [this, (hE aF).2]
  · simp [ev_reg, hs5, climbSt, hs4, h20]
  · show (Expr.bin .eq (.reg 16) (.reg 2)).eval w s9 = some b2
    rw [ev_eqI (ev_reg 16) (ev_reg 2) hw1]
    have r16 : s9.regs 16 = ((gstep T vF)^[n - 0] x2 : Fin n) := by simp [hs9, climbSt]
    have r2 : s9.regs 2 = vF := by simp [hs9, climbSt, hs8, hs6, hs5, hs4, hvF]
    rw [r16, r2, climb_bit]
  · have q : ∀ st : State, st.regs = s10.regs →
        (Expr.bin .add (.reg 1) (.const 1)).eval w st = some (t + 1) := by
      intro st hst
      rw [ev_add (ev_reg 1) (ev_const hw1) (by rw [hst, r10_1]; omega), hst, r10_1]
    exact q _ rfl
  · -- the invariant after the body
    refine ⟨rfl, by omega, by simp; omega, Inp.frame hl hI (fun i hi => ?_) rm10
      (fun x hx => ?_), fun v a hva => ?_⟩
    · show Function.update s10.regs 1 (t + 1) i = s.regs i
      rw [Function.update_of_ne (by omega)]; exact r10 i hi
    · show Function.update s10.mem (L.S0 + t) bit x = s.mem x
      rw [Function.update_of_ne (by omega), m10]
    · show Function.update s10.mem (L.S0 + t) bit (L.S0 + ((v : ℕ) * m + a)) = sbit G T samp v a
      by_cases hv : (v : ℕ) * m + a = t
      · have hvv : v = vF := by
          apply Fin.ext; simp only [hvF]
          rw [← hv, Nat.add_comm, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt a.2,
            Nat.zero_add]
        have haa : a = aF := by
          apply Fin.ext; simp only [haF]
          rw [← hv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
        subst hvv haa
        rw [hv, Function.update_self]
      · rw [Function.update_of_ne (by omega), m10]
        exact hT v a (by omega)
  · simp [Expr.size, ld]; omega

theorem p1Loop_triple (hl : Lay n m L w) (st0 : State) (hI : Inp G T samp ub dv Ar L st0)
    (h1 : st0.regs 1 = 0) :
    Triple w p ω (· = st0) p1Loop (fun o s => o = .normal ∧ I1 G T samp ub dv Ar L 0 s)
      (n * m * (n * 52 + 106) + 6) := by
  have hw := hl.hw; have s0 := hl.s0; have an := hl.an; have e0 := hl.e0
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hnm : n * m < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), I1 G T samp ub dv Ar L k s →
      (Expr.bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 21))).eval w s =
        some (ind (n * m - k < n * m)) := by
    intro k s hs
    have h20 : s.regs 20 = n := hs.2.2.1.1.1
    have h21 : s.regs 21 = m := hs.2.2.1.1.2.1
    rw [ev_ltI (ev_reg 1) (ev_mul (ev_reg 20) (ev_reg 21) (by rw [h20, h21]; exact hnm)) hw1,
      hs.2.1, h20, h21]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I1 G T samp ub dv Ar L)
    (e := .bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 21))) (b := n * 52 + 100)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; omega)], one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (p1Body_triple hl) (n * m)
  refine triple_conseq hloop (fun s hs => ?_) (fun o s h => h)
    (by simp only [Expr.size]; exact Nat.le_of_eq (by ring))
  subst hs
  exact ⟨le_rfl, by simp [h1], hI, fun v a h => by simp at h⟩

end Phase1

/-! ### (F) Phase 2: the ancestor table -/

section Phase2

open Pipeline

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {samp : Finset (Fin m)}
variable {ub : Fin n → Fin n} {dv : Fin n → ℕ} {Ar : Fin n → ℝ} {L : Addr}
variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (G T samp) in
/-- The signature table is in memory. -/
def Tab1 (L : Addr) (s : State) : Prop :=
  ∀ (v : Fin n) (a : Fin m), s.mem (L.S0 + ((v : ℕ) * m + a)) = sbit G T samp v a

variable (G T samp ub dv Ar L) in
/-- Phase 2's invariant with `r` vertices remaining. -/
def I2 (r : ℕ) (s : State) : Prop :=
  r ≤ n ∧ s.regs 1 = n - r ∧ Inp G T samp ub dv Ar L s ∧ Tab1 G T samp L s ∧
    ∀ v : Fin n, (v : ℕ) < n - r → s.mem (L.AN0 + v) = anb T ub v

lemma tab1_of_I1 {s : State} (h : I1 G T samp ub dv Ar L 0 s) : Tab1 G T samp L s := by
  intro v a
  apply h.2.2.2 v a
  have := v.2; have := a.2
  have : (v : ℕ) * m + a < n * m := by
    calc (v : ℕ) * m + a < v * m + m := by omega
      _ = (v + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m (by omega)
  omega

lemma vm_lt (v : Fin n) (a : Fin m) : (v : ℕ) * m + a < n * m := by
  have := v.2; have := a.2
  calc (v : ℕ) * m + a < v * m + m := by omega
    _ = (v + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right m (by omega)

theorem p2Body_triple (hl : Lay n m L w) (r : ℕ) :
    Triple w p ω (I2 G T samp ub dv Ar L (r + 1)) p2Body
      (fun o s => o = .normal ∧ I2 G T samp ub dv Ar L r s) (n * 26 + 40) := by
  have hw := hl.hw
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have pb := hl.pb; have ubb := hl.ub; have s0 := hl.s0; have an := hl.an; have e0 := hl.e0
  apply X_of
  rintro s ⟨hr, h1, hI, hT1, hT⟩
  have hI' := hI
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩, hP, hE, hS, hD, hU, hA⟩ :=
    hI'
  set t := n - (r + 1) with ht
  have htl : t < n := by omega
  set vF : Fin n := ⟨t, htl⟩ with hvF
  set x : Fin n := ub vF with hx
  set s2 : State := { { s with regs := Function.update s.regs 16 x } with
      regs := Function.update (Function.update s.regs 16 x) 17 n } with hs2
  have c1 := climb_triple (w := w) (p := p) (ω := ω) T (PB := L.PB) (E := 1) (by omega)
    (by omega) x vF s2 (by omega) (by simp [hs2, h23]) (by simp [hs2, h1, hvF]) (by simp [hs2])
    (by simp [hs2]) (fun u => by simp only [hs2]; exact hP u)
  set s3 := climbSt n T s2 x vF 0 with hs3
  have m3 : s3.mem = s.mem := by simp [hs3, climbSt, hs2]
  have rm3 : s3.rmem = s.rmem := by simp [hs3, climbSt, hs2]
  have r3 : ∀ i, i ≠ 16 → i ≠ 17 → s3.regs i = s.regs i := by
    intro i h16 h17; simp [hs3, climbSt, hs2, h16, h17]
  have r3_1 : s3.regs 1 = t := by rw [r3 1 (by norm_num) (by norm_num), h1]
  have r3_28 : s3.regs 28 = L.AN0 := by rw [r3 28 (by norm_num) (by norm_num), h28]
  have eA : (Expr.bin .add (.reg 28) (.reg 1)).eval w s3 = some (L.AN0 + t) := by
    rw [ev_add (ev_reg 28) (ev_reg 1) (by rw [r3_28, r3_1]; omega), r3_28, r3_1]
  have eB : (Expr.bin .eq (.reg 16) (.reg 1)).eval w s3 = some (anb T ub vF) := by
    rw [ev_eqI (ev_reg 16) (ev_reg 1) hw1]
    have r16 : s3.regs 16 = ((gstep T vF)^[n - 0] x : Fin n) := by simp [hs3, climbSt]
    rw [r16, r3_1, show t = (vF : ℕ) from rfl, climb_bit]
    simp only [anb, ind_eq, hx]
  refine X_fin (X_seq (X_assign (r := 16) (v := x) ?_)
    (X_seq (X_assign (r := 17) (v := n) ?_)
    (X_seq c1
    (X_seq (X_store eA eB)
    (X_assign (r := 1) (v := t + 1) ?_))))) ?_ ?_
  · rw [ev_ld (ev_reg 27) (ev_reg 1) (by rw [h27, h1]; omega), h27, h1]
    exact congrArg some (hU vF)
  · simp [ev_reg, h20]
  · have q : ∀ st : State, st.regs = s3.regs →
        (Expr.bin .add (.reg 1) (.const 1)).eval w st = some (t + 1) := by
      intro st hst
      rw [ev_add (ev_reg 1) (ev_const hw1) (by rw [hst, r3_1]; omega), hst, r3_1]
    exact q _ rfl
  · refine ⟨rfl, by omega, by simp; omega, Inp.frame hl hI (fun i hi => ?_) rm3
      (fun y hy => ?_), fun v a => ?_, fun v hv => ?_⟩
    · show Function.update s3.regs 1 (t + 1) i = s.regs i
      rw [Function.update_of_ne (by omega)]; exact r3 i (by omega) (by omega)
    · show Function.update s3.mem (L.AN0 + t) (anb T ub vF) y = s.mem y
      rw [Function.update_of_ne (by omega), m3]
    · show Function.update s3.mem (L.AN0 + t) (anb T ub vF) (L.S0 + ((v : ℕ) * m + a)) = _
      have := vm_lt v a
      rw [Function.update_of_ne (by omega), m3]; exact hT1 v a
    · show Function.update s3.mem (L.AN0 + t) (anb T ub vF) (L.AN0 + v) = anb T ub v
      by_cases hvt : (v : ℕ) = t
      · have : v = vF := Fin.ext hvt
        subst this
        rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), m3]
        exact hT v (by omega)
  · simp [Expr.size, ld]; omega

theorem p2Loop_triple (hl : Lay n m L w) (st0 : State) (hI : Inp G T samp ub dv Ar L st0)
    (hT1 : Tab1 G T samp L st0) (h1 : st0.regs 1 = 0) :
    Triple w p ω (· = st0) p2Loop (fun o s => o = .normal ∧ I2 G T samp ub dv Ar L 0 s)
      (n * (n * 26 + 44) + 4) := by
  have hw := hl.hw; have s0 := hl.s0; have an := hl.an; have e0 := hl.e0
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), I2 G T samp ub dv Ar L k s →
      (Expr.bin .lt (.reg 1) (.reg 20)).eval w s = some (ind (n - k < n)) := by
    intro k s hs
    rw [ev_ltI (ev_reg 1) (ev_reg 20) hw1, hs.2.1, hs.2.2.1.1.1]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I2 G T samp ub dv Ar L)
    (e := .bin .lt (.reg 1) (.reg 20)) (b := n * 26 + 40)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; omega)], one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (p2Body_triple hl) n
  refine triple_conseq hloop (fun s hs => ?_) (fun o s h => h)
    (by simp only [Expr.size]; exact Nat.le_of_eq (by ring))
  subst hs
  exact ⟨le_rfl, by simp [h1], hI, hT1, fun v h => by simp at h⟩

end Phase2

/-! ### (G) Phase 3: the class table -/

section Phase3

open Pipeline

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {samp : Finset (Fin m)}
variable {ub : Fin n → Fin n} {dv : Fin n → ℕ} {Ar : Fin n → ℝ} {L : Addr}
variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma fin_all_succ {k : ℕ} {P : Fin k → Prop} {j : ℕ} (hj : j < k) :
    (∀ a : Fin k, (a : ℕ) < j + 1 → P a) ↔ (∀ a : Fin k, (a : ℕ) < j → P a) ∧ P ⟨j, hj⟩ := by
  constructor
  · intro h; exact ⟨fun a ha => h a (by omega), h _ (by simp)⟩
  · rintro ⟨h1, h2⟩ a ha
    by_cases haj : (a : ℕ) = j
    · have : a = ⟨j, hj⟩ := Fin.ext haj
      rw [this]; exact h2
    · exact h1 a (by omega)

lemma fin_ex_succ {k : ℕ} {P : Fin k → Prop} {j : ℕ} (hj : j < k) :
    (∃ a : Fin k, (a : ℕ) < j + 1 ∧ P a) ↔ (∃ a : Fin k, (a : ℕ) < j ∧ P a) ∨ P ⟨j, hj⟩ := by
  constructor
  · rintro ⟨a, ha, hP⟩
    by_cases haj : (a : ℕ) = j
    · have : a = ⟨j, hj⟩ := Fin.ext haj
      rw [this] at hP; exact Or.inr hP
    · exact Or.inl ⟨a, by omega, hP⟩
  · rintro (⟨a, ha, hP⟩ | hP)
    · exact ⟨a, by omega, hP⟩
    · exact ⟨_, by simp, hP⟩

lemma sbit_ind (v : Fin n) (a : Fin m) : sbit G T samp v a = ind (sbit G T samp v a = 1) := by
  unfold sbit ind; split_ifs <;> simp_all

variable (G T samp) in
/-- The row loop's invariant with `k` entries remaining (vertices `g, z`, entry state `st`). -/
def RowI (st : State) (g z : Fin n) (k : ℕ) (s : State) : Prop :=
  k ≤ m ∧ s.regs 4 = m - k ∧
    s.regs 11 = ind (∀ a : Fin m, (a : ℕ) < m - k → sbit G T samp g a = sbit G T samp z a) ∧
    s.regs 12 = ind (∃ a : Fin m, (a : ℕ) < m - k ∧ sbit G T samp g a = 1) ∧
    (∀ i, i ≠ 4 → i ≠ 11 → i ≠ 12 → s.regs i = st.regs i) ∧ s.mem = st.mem ∧ s.rmem = st.rmem

theorem rowBody_triple (hl : Lay n m L w) (st : State) (g z : Fin n)
    (h21 : st.regs 21 = m) (h22 : st.regs 22 = L.S0) (h2 : st.regs 2 = g) (h3 : st.regs 3 = z)
    (hT1 : Tab1 G T samp L st) (k : ℕ) :
    Triple w p ω (RowI G T samp st g z (k + 1)) rowBody
      (fun o s => o = .normal ∧ RowI G T samp st g z k s) 40 := by
  have hw := hl.hw; have s0 := hl.s0; have an := hl.an; have e0 := hl.e0
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  apply X_of
  rintro s ⟨hk, h4, h11, h12, hfr, hm, hrm⟩
  set j := m - (k + 1) with hj
  have hjm : j < m := by omega
  set aF : Fin m := ⟨j, hjm⟩ with haF
  have s21 : s.regs 21 = m := by rw [hfr 21 (by norm_num) (by norm_num) (by norm_num), h21]
  have s22 : s.regs 22 = L.S0 := by rw [hfr 22 (by norm_num) (by norm_num) (by norm_num), h22]
  have s2 : s.regs 2 = g := by rw [hfr 2 (by norm_num) (by norm_num) (by norm_num), h2]
  have s3 : s.regs 3 = z := by rw [hfr 3 (by norm_num) (by norm_num) (by norm_num), h3]
  have evB : ∀ (st' : State) (x : ℕ) (v : Fin n), st'.regs 22 = L.S0 → st'.regs 21 = m →
      st'.regs 4 = j → st'.regs x = v → st'.mem = st.mem →
      (sB x).eval w st' = some (sbit G T samp v aF) := by
    intro st' x v e22 e21 e4 ex em
    have hlt := vm_lt v aF
    unfold sB
    rw [ev_ld (ev_reg 22) (ev_add (ev_mul (ev_reg x) (ev_reg 21) (by rw [ex, e21]; omega))
      (ev_reg 4) (by rw [ex, e21, e4]; omega)) (by rw [e22, ex, e21, e4]; omega),
      e22, ex, e21, e4, em]
    exact congrArg some (hT1 v aF)
  have hbit := sbit_ind (G := G) (T := T) (samp := samp)
  set b11 := ind ((∀ a : Fin m, (a : ℕ) < j → sbit G T samp g a = sbit G T samp z a) ∧
    sbit G T samp g aF = sbit G T samp z aF) with hb11
  set b12 := ind ((∃ a : Fin m, (a : ℕ) < j ∧ sbit G T samp g a = 1) ∨
    sbit G T samp g aF = 1) with hb12
  refine X_fin (X_seq (X_assign (r := 11) (v := b11) ?_)
    (X_seq (X_assign (r := 12) (v := b12) ?_)
    (X_assign (r := 4) (v := j + 1) ?_))) ?_ ?_
  · rw [ev_andI (by rw [ev_reg, h11]) (ev_eqI (evB s 2 g s22 s21 (by rw [h4]) s2 hm)
      (evB s 3 z s22 s21 (by rw [h4]) s3 hm) hw1) hw1]
  · rw [ev_orI (P := ∃ a : Fin m, (a : ℕ) < j ∧ sbit G T samp g a = 1) (by rw [ev_reg]; simp [h12]) (by rw [evB _ 2 g (by simp [s22]) (by simp [s21])
      (by simp [h4]) (by simp [s2]) (by simp [hm]), hbit]) hw1]
  · rw [ev_add (ev_reg 4) (ev_const hw1) (by simp [h4]; omega)]
    simp [h4]
  · refine ⟨rfl, by omega, by simp; omega, ?_, ?_, fun i i4 i11 i12 => ?_, by simp [hm],
      by simp [hrm]⟩
    · simp only [Function.update_apply, show (11 : ℕ) ≠ 4 by norm_num,
        show (11 : ℕ) ≠ 12 by norm_num, ite_true, ite_false, hb11]
      apply ind_congr
      rw [show m - k = j + 1 by omega, fin_all_succ hjm]
    · simp only [Function.update_apply, show (12 : ℕ) ≠ 4 by norm_num, ite_true, ite_false, hb12]
      apply ind_congr
      rw [show m - k = j + 1 by omega, fin_ex_succ hjm]
    · simp only [Function.update_apply, i4, i11, i12, ite_false]
      exact hfr i i4 i11 i12
  · simp [Expr.size, sB, ld]

theorem rowLoop_triple (hl : Lay n m L w) (st : State) (g z : Fin n)
    (h21 : st.regs 21 = m) (h22 : st.regs 22 = L.S0) (h2 : st.regs 2 = g) (h3 : st.regs 3 = z)
    (h4 : st.regs 4 = 0) (h11 : st.regs 11 = 1) (h12 : st.regs 12 = 0)
    (hT1 : Tab1 G T samp L st) :
    Triple w p ω (· = st) rowLoop (fun o s => o = .normal ∧ RowI G T samp st g z 0 s)
      (m * 44 + 4) := by
  have hw := hl.hw
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), RowI G T samp st g z k s →
      (Expr.bin .lt (.reg 4) (.reg 21)).eval w s = some (ind (m - k < m)) := by
    intro k s hs
    rw [ev_ltI (ev_reg 4) (ev_reg 21) hw1, hs.2.1,
      hs.2.2.2.2.1 21 (by norm_num) (by norm_num) (by norm_num), h21]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := RowI G T samp st g z)
    (e := .bin .lt (.reg 4) (.reg 21)) (b := 40)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; omega)], one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (rowBody_triple hl st g z h21 h22 h2 h3 hT1) m
  refine triple_conseq hloop (fun s hs => ?_) (fun o s h => h)
    (by simp only [Expr.size]; exact Nat.le_of_eq (by ring))
  subst hs
  refine ⟨le_rfl, by simp [h4], ?_, ?_, fun _ _ _ _ => rfl, rfl, rfl⟩
  · rw [h11]; symm; rw [ind_one]; intro a ha; simp at ha
  · rw [h12]; symm; unfold ind; split_ifs with hc
    · obtain ⟨a, ha, -⟩ := hc; simp at ha
    · rfl

variable (T ub) in
/-- The ancestor table is in memory. -/
def Tab2 (L : Addr) (s : State) : Prop := ∀ v : Fin n, s.mem (L.AN0 + v) = anb T ub v

variable (G T samp ub dv Ar L) in
/-- Phase 3's invariant with `r` pairs remaining. -/
def I3 (r : ℕ) (s : State) : Prop :=
  r ≤ n * n ∧ s.regs 1 = n * n - r ∧ Inp G T samp ub dv Ar L s ∧ Tab1 G T samp L s ∧
    Tab2 T ub L s ∧ ∀ g z : Fin n, (g : ℕ) * n + z < n * n - r →
      s.mem (L.E0 + ((g : ℕ) * n + z)) = ebit G T samp g z

lemma ev_nr {w : ℕ} {st : State} {x : Expr} {v : Fin n} (h23 : st.regs 23 = L.PB)
    (hx : x.eval w st = some (v : ℕ)) (hP : st.mem (L.PB + v) = T.parent v)
    (hb : L.PB + n < 2 ^ w) (hw1 : 1 < 2 ^ w) :
    (nr x).eval w st = some (ind (v ≠ T.root)) := by
  unfold nr
  have e1 : (ld (.reg 23) x).eval w st = some (T.parent v : ℕ) := by
    rw [ev_ld (ev_reg 23) hx (by rw [h23]; have := v.2; omega), h23, hP]
  rw [ev_notZ (ev_eqI e1 hx hw1) hw1]
  congr 1; apply ind_congr
  rw [Fin.val_inj, parent_eq_self_iff]

theorem p3Body_triple (hl : Lay n m L w) (r : ℕ) :
    Triple w p ω (I3 G T samp ub dv Ar L (r + 1)) p3Body
      (fun o s => o = .normal ∧ I3 G T samp ub dv Ar L r s) (m * 44 + 100) := by
  have hw := hl.hw; have pb := hl.pb; have s0 := hl.s0; have an := hl.an; have e0 := hl.e0
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  apply X_of
  rintro s ⟨hr, h1, hI, hT1, hT2, hT⟩
  have hI' := hI
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩, hP, hE, hS, hD, hU, hA⟩ :=
    hI'
  set t := n * n - (r + 1) with ht
  have htl : t < n * n := by omega
  obtain ⟨hgn, hzn⟩ := divmod_fin htl
  have hn0 : 0 < n := by omega
  set gF : Fin n := ⟨t / n, hgn⟩ with hgF
  set zF : Fin n := ⟨t % n, hzn⟩ with hzF
  have htv : (gF : ℕ) * n + zF = t := by
    simp only [hgF, hzF]; rw [Nat.mul_comm]; exact Nat.div_add_mod t n
  set sPre : State := { { { { { s with regs := Function.update s.regs 2 (t / n) } with
      regs := Function.update (Function.update s.regs 2 (t / n)) 3 (t % n) } with
      regs := Function.update (Function.update (Function.update s.regs 2 (t / n)) 3 (t % n))
        4 0 } with
      regs := Function.update (Function.update (Function.update (Function.update s.regs 2
        (t / n)) 3 (t % n)) 4 0) 11 1 } with
      regs := Function.update (Function.update (Function.update (Function.update
        (Function.update s.regs 2 (t / n)) 3 (t % n)) 4 0) 11 1) 12 0 } with hsPre
  have pm : sPre.mem = s.mem := rfl
  have prm : sPre.rmem = s.rmem := rfl
  have pr : ∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 11 → i ≠ 12 → sPre.regs i = s.regs i := by
    intro i a b c d e; simp [hsPre, a, b, c, d, e]
  have hrow := rowLoop_triple (w := w) (p := p) (ω := ω) hl sPre gF zF
    (by rw [pr 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h21])
    (by rw [pr 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h22])
    (by simp [hsPre, hgF]) (by simp [hsPre, hzF]) (by simp [hsPre]) (by simp [hsPre])
    (by simp [hsPre]) (fun v a => by rw [pm]; exact hT1 v a)
  -- after the row loop
  have hrest : Triple w p ω (RowI G T samp sPre gF zF 0)
      (.seq (.store (.bin .add (.reg 31) (.reg 1))
        (.bin .mul (.bin .mul (.reg 11) (.reg 12)) (.bin .mul (nr (.reg 2)) (nr (.reg 3)))))
        (.assign 1 (.bin .add (.reg 1) (.const 1))))
      (fun o s => o = .normal ∧ I3 G T samp ub dv Ar L r s) 40 := by
    apply X_of
    rintro s' ⟨-, -, h11, h12, hfr, hm, hrm⟩
    have r' : ∀ i, 20 ≤ i → s'.regs i = s.regs i := by
      intro i hi
      rw [hfr i (by omega) (by omega) (by omega),
        pr i (by omega) (by omega) (by omega) (by omega) (by omega)]
    have r1 : s'.regs 1 = t := by
      rw [hfr 1 (by norm_num) (by norm_num) (by norm_num),
        pr 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h1]
    have r2 : s'.regs 2 = gF := by
      rw [hfr 2 (by norm_num) (by norm_num) (by norm_num)]; simp [hsPre, hgF]
    have r3 : s'.regs 3 = zF := by
      rw [hfr 3 (by norm_num) (by norm_num) (by norm_num)]; simp [hsPre, hzF]
    have mm : s'.mem = s.mem := by rw [hm, pm]
    have hPs : ∀ v : Fin n, s'.mem (L.PB + v) = T.parent v := fun v => by rw [mm]; exact hP v
    have eV : (Expr.bin .mul (.bin .mul (.reg 11) (.reg 12)) (.bin .mul (nr (.reg 2))
        (nr (.reg 3)))).eval w s' = some (ebit G T samp gF zF) := by
      rw [ev_andI (ev_andI (by rw [ev_reg, h11]) (by rw [ev_reg, h12]) hw1)
        (ev_andI (ev_nr (by rw [r' 23 (by norm_num), h23]) (by rw [ev_reg, r2]) (hPs gF)
          (by omega) hw1) (ev_nr (by rw [r' 23 (by norm_num), h23]) (by rw [ev_reg, r3])
          (hPs zF) (by omega) hw1) hw1) hw1]
      unfold ebit; rw [ind_eq]
      congr 1; apply ind_congr
      unfold EP
      simp only [Nat.sub_zero]
      constructor
      · rintro ⟨⟨h1', h2'⟩, h3'⟩
        exact ⟨⟨fun a => h1' a a.2, by obtain ⟨a, -, ha⟩ := h2'; exact ⟨a, ha⟩⟩, h3'⟩
      · rintro ⟨⟨h1', h2'⟩, h3'⟩
        exact ⟨⟨fun a _ => h1' a, by obtain ⟨a, ha⟩ := h2'; exact ⟨a, a.2, ha⟩⟩, h3'⟩
    have eA : (Expr.bin .add (.reg 31) (.reg 1)).eval w s' = some (L.E0 + t) := by
      rw [ev_add (ev_reg 31) (ev_reg 1) (by rw [r' 31 (by norm_num), h31, r1]; omega),
        r' 31 (by norm_num), h31, r1]
    refine X_fin (X_seq (X_store eA eV) (X_assign (r := 1) (v := t + 1) ?_)) ?_ (by
      simp [Expr.size, nr, notZ, ld])
    · have q : ∀ st : State, st.regs = s'.regs →
          (Expr.bin .add (.reg 1) (.const 1)).eval w st = some (t + 1) := by
        intro st hst
        rw [ev_add (ev_reg 1) (ev_const hw1) (by rw [hst, r1]; omega), hst, r1]
      exact q _ rfl
    · refine ⟨rfl, by omega, by simp; omega, Inp.frame hl hI (fun i hi => ?_) (by rw [← prm, ← hrm])
        (fun y hy => ?_), fun v a => ?_, fun v => ?_, fun g z hgz => ?_⟩
      · show Function.update s'.regs 1 (t + 1) i = s.regs i
        rw [Function.update_of_ne (by omega)]; exact r' i hi
      · show Function.update s'.mem (L.E0 + t) _ y = s.mem y
        rw [Function.update_of_ne (by omega), mm]
      · show Function.update s'.mem (L.E0 + t) _ (L.S0 + ((v : ℕ) * m + a)) = _
        have := vm_lt v a
        rw [Function.update_of_ne (by omega), mm]; exact hT1 v a
      · show Function.update s'.mem (L.E0 + t) _ (L.AN0 + v) = _
        have := v.2
        rw [Function.update_of_ne (by omega), mm]; exact hT2 v
      · show Function.update s'.mem (L.E0 + t) _ (L.E0 + ((g : ℕ) * n + z)) = ebit G T samp g z
        by_cases hv : (g : ℕ) * n + z = t
        · have hgg : g = gF := by
            apply Fin.ext; simp only [hgF]
            rw [← hv, Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt z.2,
              Nat.zero_add]
          have hzz : z = zF := by
            apply Fin.ext; simp only [hzF]
            rw [← hv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.2]
          subst hgg hzz
          rw [hv, Function.update_self]
        · rw [Function.update_of_ne (by omega), mm]
          exact hT g z (by omega)
  refine triple_cost_mono (X_seq (X_assign (r := 2) (v := t / n) ?_)
    (X_seq (X_assign (r := 3) (v := t % n) ?_)
    (X_seq (X_assign (r := 4) (v := 0) (ev_const (by omega)))
    (X_seq (X_assign (r := 11) (v := 1) (ev_const hw1))
    (X_seq (X_assign (r := 12) (v := 0) (ev_const (by omega)))
    (triple_seq hrow hrest)))))) ?_
  · rw [ev_div (ev_reg 1) (ev_reg 20) (by rw [h1]; omega), h1, h20]
  · rw [ev_mod (ev_reg 1) (ev_reg 20) (by simp [h20]; omega) (by simp [h20]; omega)]
    simp [h1, h20]
  · simp [Expr.size]; omega

theorem p3Loop_triple (hl : Lay n m L w) (st0 : State) (hI : Inp G T samp ub dv Ar L st0)
    (hT1 : Tab1 G T samp L st0) (hT2 : Tab2 T ub L st0) (h1 : st0.regs 1 = 0) :
    Triple w p ω (· = st0) p3Loop (fun o s => o = .normal ∧ I3 G T samp ub dv Ar L 0 s)
      (n * n * (m * 44 + 106) + 6) := by
  have hw := hl.hw; have e0 := hl.e0
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hnn : n * n < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), I3 G T samp ub dv Ar L k s →
      (Expr.bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 20))).eval w s =
        some (ind (n * n - k < n * n)) := by
    intro k s hs
    have h20 : s.regs 20 = n := hs.2.2.1.1.1
    rw [ev_ltI (ev_reg 1) (ev_mul (ev_reg 20) (ev_reg 20) (by rw [h20]; exact hnn)) hw1,
      hs.2.1, h20]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I3 G T samp ub dv Ar L)
    (e := .bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 20))) (b := m * 44 + 100)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; omega)], one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (p3Body_triple hl) (n * n)
  refine triple_conseq hloop (fun s hs => ?_) (fun o s h => h)
    (by simp only [Expr.size]; exact Nat.le_of_eq (by ring))
  subst hs
  exact ⟨le_rfl, by simp [h1], hI, hT1, hT2, fun g z h => by simp at h⟩

end Phase3

/-! ### (H) Phase 4: the selection over all pairs -/

section Phase4

open Pipeline

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {samp : Finset (Fin m)}
variable {ub : Fin n → Fin n} {dv : Fin n → ℕ} {Ar : Fin n → ℝ} {L : Addr}
variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (G T samp) in
/-- The class table is in memory. -/
def Tab3 (L : Addr) (s : State) : Prop :=
  ∀ g z : Fin n, s.mem (L.E0 + ((g : ℕ) * n + z)) = ebit G T samp g z

lemma ev_pltV (hl : Lay n m L w) (st' : State) {x y : ℕ} {vx vy : Fin n}
    (h28 : st'.regs 28 = L.AN0) (h26 : st'.regs 26 = L.DB) (hx : st'.regs x = vx)
    (hy : st'.regs y = vy) (hT2 : Tab2 T ub L st') (hD : ∀ v : Fin n, st'.mem (L.DB + v) = dv v) :
    (pltV (.reg x) (.reg y)).eval w st' = some (ind (PLp T ub dv vx vy)) := by
  have hw := hl.hw; have db := hl.db; have s0 := hl.s0; have an := hl.an; have e0 := hl.e0
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have ea : ∀ (z : ℕ) (vz : Fin n), st'.regs z = vz →
      (ld (.reg 28) (.reg z)).eval w st' = some (ind (T.Anc (ub vz) vz)) := by
    intro z vz hz
    rw [ev_ld (ev_reg 28) (ev_reg z) (by rw [h28, hz]; have := vz.2; omega), h28, hz, hT2 vz,
      anb, ind_eq]
  have ed : ∀ (z : ℕ) (vz : Fin n), st'.regs z = vz →
      (ld (.reg 26) (.reg z)).eval w st' = some (dv vz) := by
    intro z vz hz
    rw [ev_ld (ev_reg 26) (ev_reg z) (by rw [h26, hz]; have := vz.2; omega), h26, hz, hD vz]
  unfold pltV
  rw [ev_plt (ea x vx hx) (ed x vx hx) (ea y vy hy) (ed y vy hy) hw1]
  rfl

variable (G T samp ub dv Ar) in
/-- The `z` loop's invariant with `k` vertices remaining (pair `g, h`, entry state `st`). -/
def ZI (st : State) (g h : Fin n) (k : ℕ) (s : State) : Prop :=
  k ≤ n ∧ s.regs 5 = n - k ∧
    s.regs 15 = ind (∀ z : Fin n, (z : ℕ) < n - k → ¬CIn G T samp ub dv g h z ∨ Ar g < Ar z) ∧
    s.regs 18 = ind (∀ z : Fin n, (z : ℕ) < n - k → ¬COut G T samp ub dv g h z ∨ Ar g < Ar z) ∧
    s.regs 19 = ind (∀ z : Fin n, (z : ℕ) < n - k → ¬CIn G T samp ub dv g h z ∨ Ar h < Ar z) ∧
    s.regs 8 = ind (∀ z : Fin n, (z : ℕ) < n - k → ¬COut G T samp ub dv g h z ∨ Ar h < Ar z) ∧
    (∀ i, i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 14 → i ≠ 15 → i ≠ 18 → i ≠ 19 →
      s.regs i = st.regs i) ∧ s.mem = st.mem ∧ s.rmem = st.rmem

theorem zBody_triple (hl : Lay n m L w) (st : State) (g h : Fin n)
    (hI : Inp G T samp ub dv Ar L st) (hT2 : Tab2 T ub L st) (hT3 : Tab3 G T samp L st)
    (h2 : st.regs 2 = g) (h3 : st.regs 3 = h) (k : ℕ) :
    Triple w p ω (ZI G T samp ub dv Ar st g h (k + 1)) zBody
      (fun o s => o = .normal ∧ ZI G T samp ub dv Ar st g h k s) 400 := by
  have hw := hl.hw; have s0 := hl.s0; have an := hl.an; have e0 := hl.e0; have ab := hl.ab
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at hw1
    · exact h0
  apply X_of
  rintro s ⟨hk, h5, h15, h18, h19, h8, hfr, hm, hrm⟩
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩, hP, hE, hS, hD, hU, hA⟩ :=
    hI
  set j := n - (k + 1) with hj
  have hjn : j < n := by omega
  set zF : Fin n := ⟨j, hjn⟩ with hzF
  have sr : ∀ i, (i = 2 ∨ i = 3 ∨ 20 ≤ i) → s.regs i = st.regs i := by
    intro i hi; exact hfr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have s2 : s.regs 2 = g := by rw [sr 2 (by norm_num), h2]
  have s3 : s.regs 3 = h := by rw [sr 3 (by norm_num), h3]
  -- generic evaluations
  have eP : ∀ (st' : State) {x y : ℕ} {vx vy : Fin n}, st'.regs 28 = L.AN0 → st'.regs 26 = L.DB →
      st'.regs x = vx → st'.regs y = vy → st'.mem = st.mem →
      (pltV (.reg x) (.reg y)).eval w st' = some (ind (PLp T ub dv vx vy)) := by
    intro st' x y vx vy a b c d e
    exact ev_pltV hl st' a b c d (fun v => by rw [e]; exact hT2 v) (fun v => by rw [e]; exact hD v)
  have eR : ∀ (st' : State) {x : ℕ} {vx : Fin n}, st'.regs 29 = L.AB → st'.regs x = vx →
      st'.rmem = st.rmem → (rA (.reg x)).eval w st' = some (Ar vx) := by
    intro st' x vx a b c
    rw [rev_rA a (ev_reg x) (by rw [b]; have := vx.2; omega), b, c, hA vx]
  have eF : ∀ (st' : State) (f c : ℕ) {P Q : Prop} (a b : ℝ), st'.regs f = ind P →
      st'.regs c = ind Q → (RExpr.eval w st' (rA (.reg 2))) = some a →
      (RExpr.eval w st' (rA (.reg 5))) = some b →
      (Expr.bin .mul (.reg f) (.bin .or (notZ (.reg c)) (.rlt (rA (.reg 2)) (rA (.reg 5))))).eval
        w st' = some (ind (P ∧ (¬Q ∨ a < b))) := by
    intro st' f c P Q a b hf hc ha hb
    exact ev_andI (by rw [ev_reg, hf]) (ev_orI (ev_notZ (by rw [ev_reg, hc]) hw1)
      (ev_rlt ha hb hw0) hw1) hw1
  have eF' : ∀ (st' : State) (f c : ℕ) {P Q : Prop} (a b : ℝ), st'.regs f = ind P →
      st'.regs c = ind Q → (RExpr.eval w st' (rA (.reg 3))) = some a →
      (RExpr.eval w st' (rA (.reg 5))) = some b →
      (Expr.bin .mul (.reg f) (.bin .or (notZ (.reg c)) (.rlt (rA (.reg 3)) (rA (.reg 5))))).eval
        w st' = some (ind (P ∧ (¬Q ∨ a < b))) := by
    intro st' f c P Q a b hf hc ha hb
    exact ev_andI (by rw [ev_reg, hf]) (ev_orI (ev_notZ (by rw [ev_reg, hc]) hw1)
      (ev_rlt ha hb hw0) hw1) hw1
  set b14 := ebit G T samp g zF with hb14
  set b6 := ind (CIn G T samp ub dv g h zF) with hb6
  set b7 := ind (COut G T samp ub dv g h zF) with hb7
  set P15 := ∀ z : Fin n, (z : ℕ) < j → ¬CIn G T samp ub dv g h z ∨ Ar g < Ar z
  set P18 := ∀ z : Fin n, (z : ℕ) < j → ¬COut G T samp ub dv g h z ∨ Ar g < Ar z
  set P19 := ∀ z : Fin n, (z : ℕ) < j → ¬CIn G T samp ub dv g h z ∨ Ar h < Ar z
  set P8 := ∀ z : Fin n, (z : ℕ) < j → ¬COut G T samp ub dv g h z ∨ Ar h < Ar z
  refine X_fin (X_seq (X_assign (r := 14) (v := b14) ?_)
    (X_seq (X_assign (r := 6) (v := b6) ?_)
    (X_seq (X_assign (r := 7) (v := b7) ?_)
    (X_seq (X_assign (r := 15) (v := ind (P15 ∧ (¬CIn G T samp ub dv g h zF ∨ Ar g < Ar zF))) ?_)
    (X_seq (X_assign (r := 18) (v := ind (P18 ∧ (¬COut G T samp ub dv g h zF ∨ Ar g < Ar zF))) ?_)
    (X_seq (X_assign (r := 19) (v := ind (P19 ∧ (¬CIn G T samp ub dv g h zF ∨ Ar h < Ar zF))) ?_)
    (X_seq (X_assign (r := 8) (v := ind (P8 ∧ (¬COut G T samp ub dv g h zF ∨ Ar h < Ar zF))) ?_)
    (X_assign (r := 5) (v := j + 1) ?_)))))))) ?_ ?_
  · -- the class bit
    have hlt := vm_lt (m := n) g zF
    have r20 : s.regs 20 = n := by rw [sr 20 (by norm_num), h20]
    have r31 : s.regs 31 = L.E0 := by rw [sr 31 (by norm_num), h31]
    have q1 : s.regs 2 * s.regs 20 < 2 ^ w := by rw [s2, r20]; omega
    have q2 : s.regs 2 * s.regs 20 + s.regs 5 < 2 ^ w := by rw [s2, r20, h5]; omega
    have q3 : s.regs 31 + (s.regs 2 * s.regs 20 + s.regs 5) < 2 ^ w := by
      rw [r31, s2, r20, h5]; omega
    rw [ev_ld (ev_reg 31) (ev_add (ev_mul (ev_reg 2) (ev_reg 20) q1) (ev_reg 5) q2) q3,
      r31, s2, r20, h5, hm]
    exact congrArg some (hT3 g zF)
  · rw [ev_andI (P := EP G T samp g zF) (by rw [ev_reg]; simp [hb14, ebit, ind_eq])
      (ev_andI (eP _ (vx := g) (vy := zF) (by simp [sr 28 (by norm_num), h28])
        (by simp [sr 26 (by norm_num), h26]) (by simp [s2]) (by simp [h5, hzF]) (by simp [hm]))
        (eP _ (vx := zF) (vy := h) (by simp [sr 28 (by norm_num), h28])
        (by simp [sr 26 (by norm_num), h26]) (by simp [h5, hzF]) (by simp [s3]) (by simp [hm]))
        hw1) hw1]
    rfl
  · rw [ev_andI (P := EP G T samp g zF) (by rw [ev_reg]; simp [hb14, ebit, ind_eq])
      (ev_orI (eP _ (vx := zF) (vy := g) (by simp [sr 28 (by norm_num), h28])
        (by simp [sr 26 (by norm_num), h26]) (by simp [h5, hzF]) (by simp [s2]) (by simp [hm]))
        (eP _ (vx := h) (vy := zF) (by simp [sr 28 (by norm_num), h28])
        (by simp [sr 26 (by norm_num), h26]) (by simp [s3]) (by simp [h5, hzF]) (by simp [hm]))
        hw1) hw1]
    rfl
  · exact eF _ 15 6 _ _ (by simp [h15]) (by simp [hb6])
      (eR _ (by simp [sr 29 (by norm_num), h29]) (by simp [s2]) (by simp [hrm]))
      (eR _ (by simp [sr 29 (by norm_num), h29]) (by simp [h5, hzF]) (by simp [hrm]))
  · exact eF _ 18 7 _ _ (by simp [h18]) (by simp [hb7])
      (eR _ (by simp [sr 29 (by norm_num), h29]) (by simp [s2]) (by simp [hrm]))
      (eR _ (by simp [sr 29 (by norm_num), h29]) (by simp [h5, hzF]) (by simp [hrm]))
  · exact eF' _ 19 6 _ _ (by simp [h19]) (by simp [hb6])
      (eR _ (by simp [sr 29 (by norm_num), h29]) (by simp [s3]) (by simp [hrm]))
      (eR _ (by simp [sr 29 (by norm_num), h29]) (by simp [h5, hzF]) (by simp [hrm]))
  · exact eF' _ 8 7 _ _ (by simp [h8]) (by simp [hb7])
      (eR _ (by simp [sr 29 (by norm_num), h29]) (by simp [s3]) (by simp [hrm]))
      (eR _ (by simp [sr 29 (by norm_num), h29]) (by simp [h5, hzF]) (by simp [hrm]))
  · rw [ev_add (ev_reg 5) (ev_const hw1) (by simp [h5]; omega)]
    simp [h5]
  · refine ⟨rfl, by omega, by simp; omega, ?_, ?_, ?_, ?_, fun i a b c d e f g' h' => ?_,
      by simp [hm], by simp [hrm]⟩
    · simp only [Function.update_apply]; norm_num
      apply ind_congr; rw [show n - k = j + 1 by omega, fin_all_succ hjn]
    · simp only [Function.update_apply]; norm_num
      apply ind_congr; rw [show n - k = j + 1 by omega, fin_all_succ hjn]
    · simp only [Function.update_apply]; norm_num
      apply ind_congr; rw [show n - k = j + 1 by omega, fin_all_succ hjn]
    · simp only [Function.update_apply]; norm_num
      apply ind_congr; rw [show n - k = j + 1 by omega, fin_all_succ hjn]
    · simp only [Function.update_apply, a, b, c, d, e, f, g', h', ite_false]
      exact hfr i a b c d e f g' h'
  · simp [Expr.size, RExpr.size, ld, pltV, plt, notZ, rA]

theorem zLoop_triple (hl : Lay n m L w) (st : State) (g h : Fin n)
    (hI : Inp G T samp ub dv Ar L st) (hT2 : Tab2 T ub L st) (hT3 : Tab3 G T samp L st)
    (h2 : st.regs 2 = g) (h3 : st.regs 3 = h) (h5 : st.regs 5 = 0) (h15 : st.regs 15 = 1)
    (h18 : st.regs 18 = 1) (h19 : st.regs 19 = 1) (h8 : st.regs 8 = 1) :
    Triple w p ω (· = st) zLoop (fun o s => o = .normal ∧ ZI G T samp ub dv Ar st g h 0 s)
      (n * 404 + 4) := by
  have hw := hl.hw
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have h20 : st.regs 20 = n := hI.1.1
  have hg : ∀ (k : ℕ) (s : State), ZI G T samp ub dv Ar st g h k s →
      (Expr.bin .lt (.reg 5) (.reg 20)).eval w s = some (ind (n - k < n)) := by
    intro k s hs
    rw [ev_ltI (ev_reg 5) (ev_reg 20) hw1, hs.2.1,
      hs.2.2.2.2.2.2.1 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), h20]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := ZI G T samp ub dv Ar st g h)
    (e := .bin .lt (.reg 5) (.reg 20)) (b := 400)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; omega)], one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (zBody_triple hl st g h hI hT2 hT3 h2 h3) n
  refine triple_conseq hloop (fun s hs => ?_) (fun o s h => h)
    (by simp only [Expr.size]; exact Nat.le_of_eq (by ring))
  subst hs
  have e : ∀ (Q : Fin n → Prop), 1 = ind (∀ z : Fin n, (z : ℕ) < n - n → Q z) := by
    intro Q; symm; rw [ind_one]; intro z hz; simp at hz
  exact ⟨le_rfl, by simp [h5], by rw [h15]; exact e _, by rw [h18]; exact e _,
    by rw [h19]; exact e _, by rw [h8]; exact e _, fun _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl⟩

variable (G T samp ub dv Ar) in
/-- The output test for the flattened index `t = g·n + h`. -/
def OutQ (t : ℕ) : Prop :=
  ∃ h : t / n < n ∧ t % n < n, OutP G T samp ub dv Ar ⟨t / n, h.1⟩ ⟨t % n, h.2⟩

variable (G T samp ub dv Ar) in
/-- The flattened indices of the output pairs among the first `k`. -/
def outL (k : ℕ) : List ℕ := (List.range k).filter fun t => decide (OutQ G T samp ub dv Ar t)

lemma outL_succ (k : ℕ) :
    outL G T samp ub dv Ar (k + 1) =
      outL G T samp ub dv Ar k ++ if OutQ G T samp ub dv Ar k then [k] else [] := by
  unfold outL
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : OutQ G T samp ub dv Ar k <;> simp [h]

lemma outL_length_le (k : ℕ) : (outL G T samp ub dv Ar k).length ≤ k := by
  unfold outL
  exact (List.length_filter_le _ _).trans (by simp)

variable (G T samp ub dv Ar L) in
/-- Phase 4's invariant with `r` pairs remaining. -/
def I4 (r : ℕ) (s : State) : Prop :=
  r ≤ n * n ∧ s.regs 1 = n * n - r ∧ Inp G T samp ub dv Ar L s ∧ Tab1 G T samp L s ∧
    Tab2 T ub L s ∧ Tab3 G T samp L s ∧
    s.regs 10 = (outL G T samp ub dv Ar (n * n - r)).length ∧
    ∀ j, j < (outL G T samp ub dv Ar (n * n - r)).length →
      s.mem (L.OB + 2 * j) = (outL G T samp ub dv Ar (n * n - r)).getD j 0 / n ∧
      s.mem (L.OB + 2 * j + 1) = (outL G T samp ub dv Ar (n * n - r)).getD j 0 % n

theorem p4Body_triple (hl : Lay n m L w) (r : ℕ) :
    Triple w p ω (I4 G T samp ub dv Ar L (r + 1)) p4Body
      (fun o s => o = .normal ∧ I4 G T samp ub dv Ar L r s) (n * 404 + 300) := by
  have hw := hl.hw; have pb := hl.pb; have s0 := hl.s0; have an := hl.an; have e0 := hl.e0
  have ab := hl.ab
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at hw1
    · exact h0
  apply X_of
  rintro s ⟨hr, h1, hI, hT1, hT2, hT3, h10, hout⟩
  have hI' := hI
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩, hP, hE, hS, hD, hU, hA⟩ :=
    hI'
  set t := n * n - (r + 1) with ht
  have htl : t < n * n := by omega
  obtain ⟨hgn, hhn⟩ := divmod_fin htl
  have hn0 : 0 < n := by omega
  set gF : Fin n := ⟨t / n, hgn⟩ with hgF
  set hF : Fin n := ⟨t % n, hhn⟩ with hhF
  have htv : (gF : ℕ) * n + hF = t := by
    simp only [hgF, hhF]; rw [Nat.mul_comm]; exact Nat.div_add_mod t n
  set cnt := (outL G T samp ub dv Ar t).length with hcnt
  have hcntle : cnt ≤ t := outL_length_le t
  set b13 := ind (EP G T samp gF hF ∧ PLp T ub dv gF hF) with hb13
  set sPre : State := { { { { { { { { s with regs := Function.update s.regs 2 (t / n) } with
      regs := Function.update (Function.update s.regs 2 (t / n)) 3 (t % n) } with
      regs := Function.update (Function.update (Function.update s.regs 2 (t / n)) 3 (t % n))
        13 b13 } with
      regs := Function.update (Function.update (Function.update (Function.update s.regs 2
        (t / n)) 3 (t % n)) 13 b13) 15 1 } with
      regs := Function.update (Function.update (Function.update (Function.update
        (Function.update s.regs 2 (t / n)) 3 (t % n)) 13 b13) 15 1) 18 1 } with
      regs := Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update s.regs 2 (t / n)) 3 (t % n)) 13 b13) 15 1) 18 1)
        19 1 } with
      regs := Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update s.regs 2 (t / n)) 3 (t % n)) 13 b13)
        15 1) 18 1) 19 1) 8 1 } with
      regs := Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update s.regs 2 (t / n)) 3
        (t % n)) 13 b13) 15 1) 18 1) 19 1) 8 1) 5 0 } with hsPre
  have pm : sPre.mem = s.mem := rfl
  have prm : sPre.rmem = s.rmem := rfl
  have pr : ∀ i, 20 ≤ i → sPre.regs i = s.regs i := by
    intro i hi
    have : i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 13 ∧ i ≠ 15 ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 8 ∧ i ≠ 5 := by omega
    simp [hsPre, this]
  have hIP : Inp G T samp ub dv Ar L sPre := Inp.frame hl hI pr prm (fun x _ => by rw [pm])
  have hz := zLoop_triple (w := w) (p := p) (ω := ω) hl sPre gF hF hIP
    (fun v => by rw [pm]; exact hT2 v) (fun g z => by rw [pm]; exact hT3 g z)
    (by simp [hsPre, hgF]) (by simp [hsPre, hhF]) (by simp [hsPre]) (by simp [hsPre])
    (by simp [hsPre]) (by simp [hsPre]) (by simp [hsPre])
  -- after the `z` loop
  have hrest : Triple w p ω (ZI G T samp ub dv Ar sPre gF hF 0)
      (.seq (.assign 9 (.bin .mul (.reg 13) selE)) (.seq (.cond (.reg 9) emit .nop)
        (.assign 1 (.bin .add (.reg 1) (.const 1)))))
      (fun o s => o = .normal ∧ I4 G T samp ub dv Ar L r s) 80 := by
    apply X_of
    rintro s' ⟨-, -, f15, f18, f19, f8, hfr, hm, hrm⟩
    have r' : ∀ i, (i < 5 ∨ (8 < i ∧ i < 14) ∨ i = 16 ∨ i = 17 ∨ 19 < i) →
        s'.regs i = sPre.regs i := by
      intro i hi
      exact hfr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    have s'1 : s'.regs 1 = t := by rw [r' 1 (by omega)]; simp [hsPre, h1]
    have s'2 : s'.regs 2 = gF := by rw [r' 2 (by omega)]; simp [hsPre, hgF]
    have s'3 : s'.regs 3 = hF := by rw [r' 3 (by omega)]; simp [hsPre, hhF]
    have s'10 : s'.regs 10 = cnt := by rw [r' 10 (by omega)]; simp [hsPre, h10]
    have s'13 : s'.regs 13 = b13 := by rw [r' 13 (by omega)]; simp [hsPre]
    have s'29 : s'.regs 29 = L.AB := by rw [r' 29 (by omega), pr 29 (by norm_num), h29]
    have s'30 : s'.regs 30 = L.OB := by rw [r' 30 (by omega), pr 30 (by norm_num), h30]
    have s'r : ∀ i, 20 ≤ i → s'.regs i = s.regs i := by
      intro i hi; rw [r' i (by omega), pr i hi]
    have mm : s'.mem = s.mem := by rw [hm, pm]
    have rmm : s'.rmem = s.rmem := by rw [hrm, prm]
    have eR : ∀ {x : ℕ} {vx : Fin n}, s'.regs x = vx → (rA (.reg x)).eval w s' = some (Ar vx) := by
      intro x vx hx
      rw [rev_rA s'29 (ev_reg x) (by rw [hx]; have := vx.2; omega), hx, rmm, hA vx]
    -- the selection test
    have e9 : (Expr.bin .mul (.reg 13) selE).eval w s' =
        some (ind (OutP G T samp ub dv Ar gF hF)) := by
      unfold selE
      rw [ev_andI (by rw [ev_reg, s'13])
        (ev_orI (ev_andI (ev_rle (eR s'3) (eR s'2) hw0)
          (ev_orI (by rw [ev_reg, f15]) (by rw [ev_reg, f18]) hw1) hw1)
          (ev_andI (ev_rle (eR s'2) (eR s'3) hw0)
          (ev_orI (by rw [ev_reg, f19]) (by rw [ev_reg, f8]) hw1) hw1) hw1) hw1]
      congr 1; apply ind_congr
      unfold OutP SelP
      simp only [Nat.sub_zero]
      have k : ∀ (Q : Fin n → Prop), (∀ z : Fin n, (z : ℕ) < n → Q z) ↔ ∀ z, Q z :=
        fun Q => ⟨fun h z => h z z.2, fun h z _ => h z⟩
      rw [k, k, k, k]
    have hOQ : OutQ G T samp ub dv Ar t ↔ OutP G T samp ub dv Ar gF hF :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨hgn, hhn⟩, h⟩⟩
    have e1 : ∀ st : State, st.regs 1 = t →
        (Expr.bin .add (.reg 1) (.const 1)).eval w st = some (t + 1) := by
      intro st hst
      rw [ev_add (ev_reg 1) (ev_const hw1) (by rw [hst]; omega), hst]
    have hTn : t + 1 = n * n - r := by omega
    by_cases hO : OutP G T samp ub dv Ar gF hF
    · -- the pair is output
      have hL : outL G T samp ub dv Ar (t + 1) = outL G T samp ub dv Ar t ++ [t] := by
        rw [outL_succ, iteT (hOQ.2 hO)]
      have b1 : ind (OutP G T samp ub dv Ar gF hF) = 1 := ind_one.2 hO
      set s9 : State := { s' with regs := Function.update s'.regs 9 1 } with hs9
      have q2 : s9.regs 10 + s9.regs 10 = 2 * cnt := by simp [hs9, s'10]; ring
      have eA1 : (Expr.bin .add (.reg 30) (.bin .add (.reg 10) (.reg 10))).eval w s9 =
          some (L.OB + 2 * cnt) := by
        have u1 : s9.regs 10 + s9.regs 10 < 2 ^ w := by rw [q2]; omega
        have u2 : s9.regs 30 + (s9.regs 10 + s9.regs 10) < 2 ^ w := by
          rw [q2]; simp [hs9, s'30]; omega
        rw [ev_add (ev_reg 30) (ev_add (ev_reg 10) (ev_reg 10) u1) u2, q2]
        simp [hs9, s'30]
      have eG : (Expr.reg 2).eval w s9 = some (gF : ℕ) := by simp [ev_reg, hs9, s'2]
      set s10 : State := State.mk (Function.update s9.mem (L.OB + 2 * cnt) gF) s9.rmem s9.regs
        s9.rregs s9.pos (s9.touch (L.OB + 2 * cnt)) with hs10
      have eA2 : (Expr.bin .add (.bin .add (.reg 30) (.bin .add (.reg 10) (.reg 10)))
          (.const 1)).eval w s10 = some (L.OB + 2 * cnt + 1) := by
        have q2' : s10.regs 10 + s10.regs 10 = 2 * cnt := q2
        have u1 : s10.regs 10 + s10.regs 10 < 2 ^ w := by rw [q2']; omega
        have r30 : s10.regs 30 = L.OB := by simp [hs10, hs9, s'30]
        have u2 : s10.regs 30 + (s10.regs 10 + s10.regs 10) < 2 ^ w := by
          rw [q2', r30]; omega
        rw [ev_add (ev_add (ev_reg 30) (ev_add (ev_reg 10) (ev_reg 10) u1) u2) (ev_const hw1)
          (by rw [q2', r30]; omega), q2', r30]
      have eH : (Expr.reg 3).eval w s10 = some (hF : ℕ) := by simp [ev_reg, hs10, hs9, s'3]
      set s11 : State := State.mk (Function.update s10.mem (L.OB + 2 * cnt + 1) hF) s10.rmem
        s10.regs s10.rregs s10.pos (s10.touch (L.OB + 2 * cnt + 1)) with hs11
      have eC : (Expr.bin .add (.reg 10) (.const 1)).eval w s11 = some (cnt + 1) := by
        have r10 : s11.regs 10 = cnt := by simp [hs11, hs10, hs9, s'10]
        rw [ev_add (ev_reg 10) (ev_const hw1) (by rw [r10]; omega), r10]
      set s12 : State := { s11 with regs := Function.update s11.regs 10 (cnt + 1) } with hs12
      have r12_1 : s12.regs 1 = t := by simp [hs12, hs11, hs10, hs9, s'1]
      refine X_fin (X_seq (X_assign (r := 9) (v := 1) (e9.trans (by rw [b1])))
        (X_seq (X_condT (v := 1) (by simp [ev_reg]) one_ne_zero
          (X_seq (X_store eA1 eG) (X_seq (X_store eA2 eH) (X_assign eC))))
        (X_assign (e1 s12 r12_1)))) ?_ (by simp [Expr.size, RExpr.size, selE, rA])
      have m12 : ∀ x, x ≠ L.OB + 2 * cnt → x ≠ L.OB + 2 * cnt + 1 → s12.mem x = s.mem x := by
        intro x hx1 hx2
        simp [hs12, hs11, hs10, hs9, hx1, hx2, mm]
      refine ⟨rfl, by omega, by simp; omega, Inp.frame hl hI (fun i hi => ?_) ?_
        (fun y hy => ?_), fun v a => ?_, fun v => ?_, fun g z => ?_, ?_, ?_⟩
      · have : i ≠ 1 := by omega
        have : i ≠ 10 := by omega
        have : i ≠ 9 := by omega
        simp [*, s'r i hi]
      · simp [rmm]
      · exact m12 y (by omega) (by omega)
      · have := vm_lt v a
        show s12.mem _ = _
        rw [m12 _ (by omega) (by omega)]; exact hT1 v a
      · have := v.2
        show s12.mem _ = _
        rw [m12 _ (by omega) (by omega)]; exact hT2 v
      · have := vm_lt (m := n) g z
        show s12.mem _ = _
        rw [m12 _ (by omega) (by omega)]; exact hT3 g z
      · show Function.update s12.regs 1 (t + 1) 10 = _
        rw [← hTn, hL]; simp [hs12]; exact hcnt
      · intro j hj
        rw [← hTn, hL] at hj ⊢
        show s12.mem _ = _ ∧ s12.mem _ = _
        rw [List.length_append, List.length_singleton] at hj
        by_cases hjc : j < cnt
        · rw [List.getD_append _ _ _ _ hjc, m12 _ (by omega) (by omega),
            m12 _ (by omega) (by omega)]
          exact hout j hjc
        · have hjeq : j = cnt := by omega
          subst hjeq
          rw [List.getD_append_right _ _ _ _ (by omega),
            show cnt - (outL G T samp ub dv Ar t).length = 0 by omega, List.getD_cons_zero]
          constructor
          · simp [hs12, hs11, hs10, hgF]
          · simp [hs12, hs11, hhF]
    · -- the pair is not output
      have hL : outL G T samp ub dv Ar (t + 1) = outL G T samp ub dv Ar t := by
        rw [outL_succ, iteF (fun h => hO (hOQ.1 h)), List.append_nil]
      have b0 : ind (OutP G T samp ub dv Ar gF hF) = 0 := by unfold ind; rw [iteF hO]
      set s9 : State := { s' with regs := Function.update s'.regs 9 0 } with hs9
      have r9_1 : s9.regs 1 = t := by simp [hs9, s'1]
      refine X_fin (X_seq (X_assign (r := 9) (v := 0) (e9.trans (by rw [b0])))
        (X_seq (X_condF (by simp [ev_reg]) X_nop)
        (X_assign (e1 s9 r9_1)))) ?_ (by simp [Expr.size, RExpr.size, selE, rA])
      refine ⟨rfl, by omega, by simp; omega, Inp.frame hl hI (fun i hi => ?_) ?_
        (fun y hy => ?_), fun v a => ?_, fun v => ?_, fun g z => ?_, ?_, ?_⟩
      · have : i ≠ 1 := by omega
        have : i ≠ 9 := by omega
        simp [*, s'r i hi]
      · simp [rmm]
      · simp [mm]
      · simp [mm]; exact hT1 v a
      · simp [mm]; exact hT2 v
      · simp [mm]; exact hT3 g z
      · rw [← hTn, hL]; simp [s'10]; exact hcnt
      · intro j hj
        rw [← hTn, hL] at hj ⊢
        simp only [mm]
        exact hout j hj
  refine triple_cost_mono (X_seq (X_assign (r := 2) (v := t / n) ?_)
    (X_seq (X_assign (r := 3) (v := t % n) ?_)
    (X_seq (X_assign (r := 13) (v := b13) ?_)
    (X_seq (X_assign (r := 15) (v := 1) (ev_const hw1))
    (X_seq (X_assign (r := 18) (v := 1) (ev_const hw1))
    (X_seq (X_assign (r := 19) (v := 1) (ev_const hw1))
    (X_seq (X_assign (r := 8) (v := 1) (ev_const hw1))
    (X_seq (X_assign (r := 5) (v := 0) (ev_const (by omega)))
    (triple_seq hz hrest))))))))) ?_
  · rw [ev_div (ev_reg 1) (ev_reg 20) (by rw [h1]; omega), h1, h20]
  · rw [ev_mod (ev_reg 1) (ev_reg 20) (by simp [h20]; omega) (by simp [h20]; omega)]
    simp [h1, h20]
  · have u : ∀ st : State, st.regs 1 = t → st.regs 2 = gF → st.regs 3 = hF → st.mem = s.mem →
        (∀ i, 20 ≤ i → st.regs i = s.regs i) →
        (Expr.bin .mul (ld (.reg 31) (.reg 1)) (pltV (.reg 2) (.reg 3))).eval w st = some b13 := by
      intro st a1 a2 a3 am ar
      have hlt := vm_lt (m := n) gF hF
      have r31 : st.regs 31 = L.E0 := by rw [ar 31 (by norm_num), h31]
      rw [ev_andI (P := EP G T samp gF hF)
        (by rw [ev_ld (ev_reg 31) (ev_reg 1) (by rw [r31, a1]; omega), r31, a1, am, ← htv,
          hT3 gF hF, ebit, ind_eq])
        (ev_pltV (dv := dv) hl st (by rw [ar 28 (by norm_num), h28])
          (by rw [ar 26 (by norm_num), h26]) a2 a3
          (fun v => by rw [am]; exact hT2 v) (fun v => by rw [am]; exact hD v)) hw1]
    apply u
    · simp [h1]
    · simp [hgF]
    · simp [hhF]
    · rfl
    · intro i hi
      have : i ≠ 2 ∧ i ≠ 3 := by omega
      simp [this]
  · simp [Expr.size, ld, pltV, plt, notZ]; omega

theorem p4Loop_triple (hl : Lay n m L w) (st0 : State) (hI : Inp G T samp ub dv Ar L st0)
    (hT1 : Tab1 G T samp L st0) (hT2 : Tab2 T ub L st0) (hT3 : Tab3 G T samp L st0)
    (h1 : st0.regs 1 = 0) (h10 : st0.regs 10 = 0) :
    Triple w p ω (· = st0) p4Loop (fun o s => o = .normal ∧ I4 G T samp ub dv Ar L 0 s)
      (n * n * (n * 404 + 306) + 6) := by
  have hw := hl.hw; have e0 := hl.e0
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hnn : n * n < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), I4 G T samp ub dv Ar L k s →
      (Expr.bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 20))).eval w s =
        some (ind (n * n - k < n * n)) := by
    intro k s hs
    have h20 : s.regs 20 = n := hs.2.2.1.1.1
    rw [ev_ltI (ev_reg 1) (ev_mul (ev_reg 20) (ev_reg 20) (by rw [h20]; exact hnn)) hw1,
      hs.2.1, h20]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I4 G T samp ub dv Ar L)
    (e := .bin .lt (.reg 1) (.bin .mul (.reg 20) (.reg 20))) (b := n * 404 + 300)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by have := hs.1; omega)], one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (p4Body_triple hl) (n * n)
  refine triple_conseq hloop (fun s hs => ?_) (fun o s h => h)
    (by simp only [Expr.size]; exact Nat.le_of_eq (by ring))
  subst hs
  refine ⟨le_rfl, by simp [h1], hI, hT1, hT2, hT3, ?_, fun j hj => ?_⟩
  · rw [h10, Nat.sub_self]; simp [outL]
  · rw [Nat.sub_self] at hj; simp [outL] at hj

end Phase4

/-! ### (I) The whole program -/

section Whole

open Pipeline

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {samp : Finset (Fin m)}
variable {ub : Fin n → Fin n} {dv : Fin n → ℕ} {Ar : Fin n → ℝ} {L : Addr}
variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The cost bound of the selection program: `O(n²·m + n³)`. -/
def selCost (n m : ℕ) : ℕ :=
  n * m * (n * 52 + 106) + n * (n * 26 + 44) + n * n * (m * 44 + 106) +
    n * n * (n * 404 + 306) + 40

theorem selProg_triple (hl : Lay n m L w) (st0 : State) (hI : Inp G T samp ub dv Ar L st0) :
    Triple w p ω (· = st0) selProg (fun o s => o = .normal ∧ I4 G T samp ub dv Ar L 0 s)
      (selCost n m) := by
  have hw := hl.hw
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hz : (0 : ℕ) < 2 ^ w := by omega
  have reset : ∀ (s : State) (r : ℕ), r < 20 → Inp G T samp ub dv Ar L s →
      Inp G T samp ub dv Ar L { s with regs := Function.update s.regs r 0 } := by
    intro s r hr h
    exact Inp.frame hl h (fun i hi => by simp [show i ≠ r by omega]) rfl (fun _ _ => rfl)
  -- phase 4 from the end of phase 3
  have h4 : ∀ s, I3 G T samp ub dv Ar L 0 s → Triple w p ω (· = s)
      (.seq (.assign 1 (.const 0)) (.seq (.assign 10 (.const 0)) p4Loop))
      (fun o s => o = .normal ∧ I4 G T samp ub dv Ar L 0 s)
      (2 + (2 + (n * n * (n * 404 + 306) + 6) + 1) + 1) := by
    rintro s ⟨-, -, hI3, hT1, hT2, hT3⟩
    refine X_seq (X_assign (r := 1) (v := 0) (ev_const hz))
      (X_seq (X_assign (r := 10) (v := 0) (ev_const hz)) (p4Loop_triple hl _ ?_ ?_ ?_ ?_ ?_ ?_))
    · exact reset _ 10 (by norm_num) (reset _ 1 (by norm_num) hI3)
    · exact fun v a => hT1 v a
    · exact fun v => hT2 v
    · exact fun g z => hT3 g z (by have := vm_lt (m := n) g z; omega)
    · simp
    · simp
  have h3 : ∀ s, I2 G T samp ub dv Ar L 0 s → Triple w p ω (· = s)
      (.seq (.assign 1 (.const 0)) (.seq p3Loop (.seq (.assign 1 (.const 0))
        (.seq (.assign 10 (.const 0)) p4Loop))))
      (fun o s => o = .normal ∧ I4 G T samp ub dv Ar L 0 s)
      (2 + ((n * n * (m * 44 + 106) + 6) + (2 + (2 + (n * n * (n * 404 + 306) + 6) + 1) + 1) + 1)
        + 1) := by
    rintro s ⟨-, -, hI2, hT1, hT2⟩
    exact X_seq (X_assign (r := 1) (v := 0) (ev_const hz))
      (triple_seq (p3Loop_triple hl _ (reset _ 1 (by norm_num) hI2) (fun v a => hT1 v a)
        (fun v => hT2 v (by have := v.2; omega)) (by simp)) (X_of h4))
  have h2 : ∀ s, I1 G T samp ub dv Ar L 0 s → Triple w p ω (· = s)
      (.seq (.assign 1 (.const 0)) (.seq p2Loop (.seq (.assign 1 (.const 0)) (.seq p3Loop
        (.seq (.assign 1 (.const 0)) (.seq (.assign 10 (.const 0)) p4Loop))))))
      (fun o s => o = .normal ∧ I4 G T samp ub dv Ar L 0 s)
      (2 + ((n * (n * 26 + 44) + 4) + (2 + ((n * n * (m * 44 + 106) + 6) +
        (2 + (2 + (n * n * (n * 404 + 306) + 6) + 1) + 1) + 1) + 1) + 1) + 1) := by
    intro s hs
    have hT1 := tab1_of_I1 hs
    exact X_seq (X_assign (r := 1) (v := 0) (ev_const hz))
      (triple_seq (p2Loop_triple hl _ (reset _ 1 (by norm_num) hs.2.2.1) (fun v a => hT1 v a)
        (by simp)) (X_of h3))
  refine triple_cost_mono (X_seq (X_assign (r := 1) (v := 0) (ev_const hz))
    (triple_seq (p1Loop_triple hl _ (reset _ 1 (by norm_num) hI) (by simp)) (X_of h2))) ?_
  unfold selCost; simp only [Expr.size]; ring_nf; omega

/-- The output pair of a flattened index that passes the test. -/
def pairOf (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hub : ∀ v (hv : v ≠ T.root), ub v = uOf G T (sigma G T samp ⟨v, hv⟩))
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) (t : ℕ)
    (h : OutQ G T samp ub dv Ar t) : T.TEdge × T.TEdge :=
  (⟨⟨t / n, h.1.1⟩, ((outP_iff d0 hd hub hA _ _).1 h.2).fst⟩,
    ⟨⟨t % n, h.1.2⟩, ((outP_iff d0 hd hub hA _ _).1 h.2).snd.fst⟩)

lemma pairOf_mem (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hub : ∀ v (hv : v ≠ T.root), ub v = uOf G T (sigma G T samp ⟨v, hv⟩))
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) (t : ℕ)
    (h : OutQ G T samp ub dv Ar t) : pairOf d0 hd hub hA t h ∈ family G T samp :=
  ((outP_iff d0 hd hub hA _ _).1 h.2).snd.snd

lemma mem_outL {k t : ℕ} :
    t ∈ outL G T samp ub dv Ar k ↔ t < k ∧ OutQ G T samp ub dv Ar t := by
  simp [outL]

/-- **The listing.** At the end of the program, the output region holds an injective listing of
the candidate family, and register `10` holds its length. -/
theorem listing_of_I4 (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hub : ∀ v (hv : v ≠ T.root), ub v = uOf G T (sigma G T samp ⟨v, hv⟩))
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) {s : State}
    (h : I4 G T samp ub dv Ar L 0 s) :
    ∃ (k : ℕ) (q : Fin k → T.TEdge × T.TEdge), Function.Injective q ∧
      (∀ x, x ∈ family G T samp ↔ ∃ j, q j = x) ∧ s.regs 10 = k ∧
      ∀ j : Fin k, s.mem (L.OB + 2 * j) = (q j).1.1 ∧ s.mem (L.OB + 2 * j + 1) = (q j).2.1 := by
  obtain ⟨-, -, -, -, -, -, h10, hout⟩ := h
  rw [Nat.sub_zero] at h10 hout
  set Lst := outL G T samp ub dv Ar (n * n) with hLst
  have hnd : Lst.Nodup := (List.nodup_range).filter _
  have hmemQ : ∀ (j : ℕ) (hj : j < Lst.length), OutQ G T samp ub dv Ar Lst[j] :=
    fun j hj => (mem_outL.1 (List.getElem_mem hj)).2
  let q : Fin Lst.length → T.TEdge × T.TEdge :=
    fun j => pairOf d0 hd hub hA (Lst[(j : ℕ)]'j.2) (hmemQ j j.2)
  have hn0 : ∀ t, t < n * n → 0 < n := by
    intro t ht; rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at ht
    · exact h0
  refine ⟨Lst.length, q, ?_, ?_, h10, fun j => ?_⟩
  · -- injectivity
    intro j1 j2 hq
    have e1 := congrArg (fun x => ((x.1 : Fin n) : ℕ)) hq
    have e2 := congrArg (fun x => ((x.2 : Fin n) : ℕ)) hq
    simp only [q, pairOf] at e1 e2
    have : Lst[(j1 : ℕ)] = Lst[(j2 : ℕ)] := by
      rw [← Nat.div_add_mod Lst[(j1 : ℕ)] n, ← Nat.div_add_mod Lst[(j2 : ℕ)] n, e1, e2]
    exact Fin.ext ((hnd.getElem_inj_iff).1 this)
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨g, hg⟩, ⟨hh, hhr⟩⟩ := x
      have hO : OutP G T samp ub dv Ar g hh := (outP_iff d0 hd hub hA g hh).2 ⟨hg, hhr, hx⟩
      set t := (g : ℕ) * n + hh with ht
      have hn : 0 < n := by have := g.2; omega
      have htd : t / n = g := by
        rw [ht, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hh.2, Nat.zero_add]
      have htm : t % n = hh := by
        rw [ht, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh.2]
      have htl : t < n * n := by have := vm_lt (m := n) g hh; omega
      have hQ : OutQ G T samp ub dv Ar t := by
        refine ⟨⟨by rw [htd]; exact g.2, by rw [htm]; exact hh.2⟩, ?_⟩
        have e1 : (⟨t / n, by rw [htd]; exact g.2⟩ : Fin n) = g := Fin.ext htd
        have e2 : (⟨t % n, by rw [htm]; exact hh.2⟩ : Fin n) = hh := Fin.ext htm
        rw [e1, e2]; exact hO
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem (mem_outL.2 ⟨htl, hQ⟩)
      have hjt' : Lst[j]'hj = t := hjt
      refine ⟨⟨j, hj⟩, ?_⟩
      simp only [q, pairOf]
      ext
      · dsimp only; rw [hjt', htd]
      · dsimp only; rw [hjt', htm]
    · rintro ⟨j, rfl⟩
      exact pairOf_mem d0 hd hub hA _ _
  · obtain ⟨o1, o2⟩ := hout j j.2
    rw [List.getD_eq_getElem _ _ j.2] at o1 o2
    exact ⟨o1, o2⟩

/-- **Main theorem.** From the input (`Inp`, with the depths, the chosen endpoints `ub` of the
classes and the capacities `A` in memory), the program halts with an **injective listing of the
candidate family** `family G T samp` in the output region `OB + 2j, OB + 2j + 1` (the format of
`Pipeline.Inp`), its length in register `10`, at cost `≤ selCost n m = O(n²·m + n³)`. -/
theorem selProg_family (hl : Lay n m L w) (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hub : ∀ v (hv : v ≠ T.root), ub v = uOf G T (sigma G T samp ⟨v, hv⟩))
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) :
    Triple w p ω (Inp G T samp ub dv Ar L) selProg
      (fun o s => o = .normal ∧ ∃ (k : ℕ) (q : Fin k → T.TEdge × T.TEdge),
        Function.Injective q ∧ (∀ x, x ∈ family G T samp ↔ ∃ j, q j = x) ∧ s.regs 10 = k ∧
        ∀ j : Fin k, s.mem (L.OB + 2 * j) = (q j).1.1 ∧ s.mem (L.OB + 2 * j + 1) = (q j).2.1)
      (selCost n m) :=
  X_of fun st hst => triple_conseq (selProg_triple hl st hst) (fun _ h => h)
    (fun _ _ ⟨ho, h4⟩ => ⟨ho, listing_of_I4 d0 hd hub hA h4⟩) le_rfl

end Whole

end

end ExactMinCut.Section05.Selection

import Mathlib
import ExactMinCut.Section05.Theorem_5_1
import ExactMinCut.Section05.CrossingTwoCuts

/-!
# Theorem 5.1: the candidate family (closing gaps of `Theorem_5_1.lean`)

Paper reference: §5.3, Lemma 5.6 ("The candidate cuts are pairwise noncrossing. Their shores avoiding
one fixed vertex therefore form a laminar family.") and Algorithm 1, step 4.

* `witness_back`: backward nearest-no-larger selections are witnessed (mirror of `witness_fwd`).
* `cross_class_noncrossing`: two pairs with equal nonempty `Σ` inside each pair but different `Σ`
  across the pairs have noncrossing cuts in `G` (transfer of `crossing_same_class` from the
  contracted tree `Q` to `G` through the preimage of `Q`-shores).
* `family`: the candidate family (per class `Σ = s ≠ ∅`: a chosen sampled edge, the listing of the
  class along its path, and all forward/backward nearest-no-larger selections).
* `family_noncrossing`, `family_laminar`: all candidate cuts are pairwise noncrossing, so their
  shores avoiding a vertex are laminar.
* `optimum_mem_family`: on the event `Σ(e) = Σ(f) ≠ ∅` the shortest optimal pair is a candidate.

The contraction `π` is a hypothesis (any surjection identifying exactly the sample-joined vertices).
The linear-time construction (cactus) is not addressed.
-/

namespace ExactMinCut.Section05

open Finset Classical ExactMinCut.Graph

noncomputable section

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

lemma cycCap_neg (A : ℕ → ℝ) {ℓ k : ℕ} (hk : k < ℓ) : cycCap A ℓ ((k : ℤ) - ℓ) = A k := by
  simp only [cycCap]
  have : ((k : ℤ) - ℓ) % ℓ = (k : ℤ) := by
    rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk)]
  rw [this]; simp

/-- **Backward selections are witnessed.** -/
theorem witness_back (A : ℕ → ℝ) {ℓ i d : ℕ} (hi : i < ℓ)
    (h : NearestBack (cycCap A ℓ) ℓ i d) :
    (d ≤ i ∧ HasWitness ℓ A (i - d) i) ∨ (i < d ∧ HasWitness ℓ A i (i + ℓ - d)) := by
  obtain ⟨hd1, hdℓ, hle, hint⟩ := h
  rcases le_or_gt d i with hdi | hdi
  · left
    have e2 : (i : ℤ) - (d : ℤ) = ((i - d : ℕ) : ℤ) := by push_cast [Nat.cast_sub hdi]; ring
    rw [e2, cycCap_nat A (k := i - d) (by omega), cycCap_nat A (k := i) hi] at hle
    refine ⟨hdi, Or.inl fun z hz1 hz2 => ?_⟩
    have := hint (i - z) (by omega) (by omega)
    have e1 : (i : ℤ) - ((i - z : ℕ) : ℤ) = (z : ℤ) := by push_cast [Nat.cast_sub hz2.le]; ring
    rw [e1, cycCap_nat A (k := z) (by omega), cycCap_nat A (k := i) hi] at this
    exact ⟨lt_of_le_of_lt hle this, this⟩
  · right
    have e2 : (i : ℤ) - (d : ℤ) = ((i + ℓ - d : ℕ) : ℤ) - ℓ := by
      push_cast [Nat.cast_sub (by omega : d ≤ i + ℓ)]; ring
    rw [e2, cycCap_neg A (k := i + ℓ - d) (by omega), cycCap_nat A (k := i) hi] at hle
    refine ⟨hdi, Or.inr fun z hz hz' => ?_⟩
    rcases hz' with hzl | hzr
    · have := hint (i - z) (by omega) (by omega)
      have e1 : (i : ℤ) - ((i - z : ℕ) : ℤ) = (z : ℤ) := by push_cast [Nat.cast_sub hzl.le]; ring
      rw [e1, cycCap_nat A (k := z) hz, cycCap_nat A (k := i) hi] at this
      exact ⟨this, lt_of_le_of_lt hle this⟩
    · have := hint (i + ℓ - z) (by omega) (by omega)
      have e1 : (i : ℤ) - ((i + ℓ - z : ℕ) : ℤ) = (z : ℤ) - ℓ := by
        push_cast [Nat.cast_sub (by omega : z ≤ i + ℓ)]; ring
      rw [e1, cycCap_neg A (k := z) hz, cycCap_nat A (k := i) hi] at this
      exact ⟨this, lt_of_le_of_lt hle this⟩

/-! ### Cross-class noncrossing in `G` -/

section Cross

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : Multigraph V α} {T : RootedTree V}

/-- **Pairs from different classes have noncrossing cuts in `G`.** Here `π` is the contraction of
the sampled components (`π u = π w` iff `u, w` are joined by sampled edges). -/
theorem cross_class_noncrossing (π : V → W) (hsurj : Function.Surjective π) (samp : Finset α)
    (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w) {a c b d : T.TEdge} (hac' : a ≠ c)
    (hbd' : b ≠ d)
    (hac : sigma G T samp a = sigma G T samp c) (ha : sigma G T samp a ≠ ∅)
    (hbd : sigma G T samp b = sigma G T samp d) (hb : sigma G T samp b ≠ ∅)
    (hdiff : sigma G T samp a ≠ sigma G T samp b) :
    Noncrossing (T.sub2 a c) (T.sub2 b d) := by
  have hS : ∀ x ∈ samp, ¬G.Crosses (T.sub2 a c) x := (sigma_eq_iff samp a c).1 hac
  have hS' : ∀ x ∈ samp, ¬G.Crosses (T.sub2 b d) x := (sigma_eq_iff samp b d).1 hbd
  set X := (T.sub2 a c).image π
  set Y := (T.sub2 b d).image π
  have hpX : pre π X = T.sub2 a c := pre_image_of_not_crossed π samp hπ hS
  have hpY : pre π Y = T.sub2 b d := pre_image_of_not_crossed π samp hπ hS'
  have hX : (contractedTree T π).boundary X = {a, c} := by
    rw [boundary_contractedTree, hpX, treeBoundary_sub2 T hac']
  have hY : (contractedTree T π).boundary Y = {b, d} := by
    rw [boundary_contractedTree, hpY, treeBoundary_sub2 T hbd']
  have memX : ∀ v, π v ∈ X ↔ v ∈ T.sub2 a c := fun v => by
    rw [← hpX]; simp [pre]
  have memY : ∀ v, π v ∈ Y ↔ v ∈ T.sub2 b d := fun v => by
    rw [← hpY]; simp [pre]
  unfold Noncrossing
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨v1, h1a, h1b⟩, ⟨v2, h2a, h2b⟩, ⟨v3, h3a, h3b⟩, ⟨v4, h4a, h4b⟩⟩ := hcon
  apply hdiff
  refine crossing_same_class π hsurj samp hπ hX hY hac ha hbd hb ?_ ?_ ?_ ?_
  · exact ⟨π v1, mem_inter.2 ⟨(memX v1).2 h1a, (memY v1).2 h1b⟩⟩
  · exact ⟨π v2, mem_sdiff.2 ⟨(memX v2).2 h2a, fun h => h2b ((memY v2).1 h)⟩⟩
  · exact ⟨π v3, mem_sdiff.2 ⟨(memY v3).2 h3b, fun h => h3a ((memX v3).1 h)⟩⟩
  · refine ⟨π v4, mem_compl.2 fun h => ?_⟩
    rcases mem_union.1 h with h | h
    · exact h4a ((memX v4).1 h)
    · exact h4b ((memY v4).1 h)

end Cross

/-! ### The candidate family -/

section Family

variable (G : Multigraph V α) (T : RootedTree V) (samp : Finset α)

/-- The class of tree edges with `Σ = s`. -/
def cls (s : Finset α) : Finset T.TEdge := univ.filter fun g => sigma G T samp g = s

lemma mem_cls {s : Finset α} {g : T.TEdge} : g ∈ cls G T samp s ↔ sigma G T samp g = s := by
  simp [cls]

/-- A class lies on the endpoint path of any of its sampled edges. -/
lemma cls_onPath {s : Finset α} {a₀ : α} (ha₀ : a₀ ∈ s) :
    ∀ g ∈ cls G T samp s, T.OnPath (G.ends a₀).1 (G.ends a₀).2 g := by
  intro g hg
  have hσ := (mem_cls G T samp).1 hg
  have : a₀ ∈ sigma G T samp g := hσ ▸ ha₀
  have := (mem_filter.1 this).2
  simp only [treePath, mem_filter, mem_univ, true_and] at this
  exact this

/-- The listing of a class along the path of a chosen sampled edge. -/
def clsSeq (s : Finset α) (hs : s.Nonempty) (hC : (cls G T samp s).Nonempty) : ℕ → T.TEdge :=
  (RootedTree.exists_listing (T := T) (cls G T samp s) (cls_onPath G T samp hs.choose_spec)
    hC.choose).choose

lemma clsSeq_spec (s : Finset α) (hs : s.Nonempty) (hC : (cls G T samp s).Nonempty) :
    (∀ k < (cls G T samp s).card, clsSeq G T samp s hs hC k ∈ cls G T samp s) ∧
      (∀ g ∈ cls G T samp s, ∃ k < (cls G T samp s).card, clsSeq G T samp s hs hC k = g) ∧
      (∀ i j, i < j → j < (cls G T samp s).card →
        T.pathPos (G.ends hs.choose).1 (G.ends hs.choose).2 (clsSeq G T samp s hs hC i) <
          T.pathPos (G.ends hs.choose).1 (G.ends hs.choose).2 (clsSeq G T samp s hs hC j)) :=
  (RootedTree.exists_listing (T := T) (cls G T samp s) (cls_onPath G T samp hs.choose_spec)
    hC.choose).choose_spec

/-- The index pair `x < y` is produced by a forward or backward nearest-no-larger selection. -/
def Sel (ℓ : ℕ) (A : ℕ → ℝ) (x y : ℕ) : Prop :=
  (∃ i d, i < ℓ ∧ NearestFwd (cycCap A ℓ) ℓ i d ∧
    ((i + d < ℓ ∧ x = i ∧ y = i + d) ∨ (ℓ ≤ i + d ∧ x = i + d - ℓ ∧ y = i))) ∨
  (∃ i d, i < ℓ ∧ NearestBack (cycCap A ℓ) ℓ i d ∧
    ((d ≤ i ∧ x = i - d ∧ y = i) ∨ (i < d ∧ x = i ∧ y = i + ℓ - d)))

variable {G T samp} in
/-- **Selected pairs are witnessed.** -/
lemma sel_witness {ℓ : ℕ} {A : ℕ → ℝ} {x y : ℕ} (h : Sel ℓ A x y) : HasWitness ℓ A x y := by
  rcases h with ⟨i, d, hi, hN, hc⟩ | ⟨i, d, hi, hN, hc⟩
  · rcases witness_fwd A hi hN with ⟨h1, hw⟩ | ⟨h1, hw⟩ <;>
      rcases hc with ⟨h2, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
    · exact hw
    · omega
    · omega
    · exact hw
  · rcases witness_back A hi hN with ⟨h1, hw⟩ | ⟨h1, hw⟩ <;>
      rcases hc with ⟨h2, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
    · exact hw
    · omega
    · omega
    · exact hw

/-- The candidate pairs of the class `s` (Algorithm 1, step 4). -/
def pairsOf (s : Finset α) : Finset (T.TEdge × T.TEdge) :=
  if h : s.Nonempty ∧ (cls G T samp s).Nonempty then
    (((range (cls G T samp s).card) ×ˢ (range (cls G T samp s).card)).filter fun p =>
      p.1 < p.2 ∧ Sel (cls G T samp s).card
        (fun k => (treePathSystem G T).A (clsSeq G T samp s h.1 h.2 k)) p.1 p.2).image
      fun p => (clsSeq G T samp s h.1 h.2 p.1, clsSeq G T samp s h.1 h.2 p.2)
  else ∅

/-- **The candidate family**: the selected pairs of all classes. -/
def family : Finset (T.TEdge × T.TEdge) := (univ.image (sigma G T samp)).biUnion (pairsOf G T samp)

variable {G T samp}

lemma mem_family {q : T.TEdge × T.TEdge} (hq : q ∈ family G T samp) :
    ∃ (s : Finset α) (h : s.Nonempty ∧ (cls G T samp s).Nonempty) (x y : ℕ), x < y ∧
      y < (cls G T samp s).card ∧
      HasWitness (cls G T samp s).card
        (fun k => (treePathSystem G T).A (clsSeq G T samp s h.1 h.2 k)) x y ∧
      q = (clsSeq G T samp s h.1 h.2 x, clsSeq G T samp s h.1 h.2 y) := by
  obtain ⟨s, -, hqs⟩ := mem_biUnion.1 hq
  unfold pairsOf at hqs
  split_ifs at hqs with h
  · obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.1 hqs
    obtain ⟨hxy, hy⟩ := mem_filter.1 hp
    obtain ⟨-, hyl⟩ := mem_product.1 hxy
    exact ⟨s, h, x, y, hy.1, mem_range.1 hyl, sel_witness hy.2, rfl⟩
  · simp at hqs

/-- **The candidate cuts are pairwise noncrossing** (Lemma 5.6). -/
theorem family_noncrossing {W : Type*} [Fintype W] [DecidableEq W] (π : V → W)
    (hsurj : Function.Surjective π) (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w) :
    ∀ q₁ ∈ family G T samp, ∀ q₂ ∈ family G T samp,
      Noncrossing (T.sub2 q₁.1 q₁.2) (T.sub2 q₂.1 q₂.2) := by
  intro q₁ hq₁ q₂ hq₂
  obtain ⟨s₁, h₁, x₁, y₁, hxy₁, hy₁, hw₁, rfl⟩ := mem_family hq₁
  obtain ⟨s₂, h₂, x₂, y₂, hxy₂, hy₂, hw₂, rfl⟩ := mem_family hq₂
  have spec₁ := clsSeq_spec G T samp s₁ h₁.1 h₁.2
  have spec₂ := clsSeq_spec G T samp s₂ h₂.1 h₂.2
  by_cases hs : s₁ = s₂
  · subst hs
    have : h₁ = h₂ := rfl
    subst this
    exact selected_noncrossing T (clsSeq G T samp s₁ h₁.1 h₁.2)
      (fun k hk => cls_onPath G T samp h₁.1.choose_spec _ (spec₁.1 k hk)) spec₁.2.2 _
      hxy₁ hy₁ hxy₂ hy₂ hw₁ hw₂
  · have hne₁ : ∀ x y, x < y → y < (cls G T samp s₁).card →
        clsSeq G T samp s₁ h₁.1 h₁.2 x ≠ clsSeq G T samp s₁ h₁.1 h₁.2 y := by
      intro x y hxy hy heq
      have := spec₁.2.2 x y hxy hy
      rw [heq] at this; exact lt_irrefl _ this
    have hne₂ : ∀ x y, x < y → y < (cls G T samp s₂).card →
        clsSeq G T samp s₂ h₂.1 h₂.2 x ≠ clsSeq G T samp s₂ h₂.1 h₂.2 y := by
      intro x y hxy hy heq
      have := spec₂.2.2 x y hxy hy
      rw [heq] at this; exact lt_irrefl _ this
    have ha := (mem_cls G T samp).1 (spec₁.1 x₁ (by omega))
    have hc := (mem_cls G T samp).1 (spec₁.1 y₁ hy₁)
    have hb := (mem_cls G T samp).1 (spec₂.1 x₂ (by omega))
    have hd := (mem_cls G T samp).1 (spec₂.1 y₂ hy₂)
    exact cross_class_noncrossing π hsurj samp hπ (hne₁ x₁ y₁ hxy₁ hy₁) (hne₂ x₂ y₂ hxy₂ hy₂)
      (ha.trans hc.symm) (by rw [ha]; exact h₁.1.ne_empty) (hb.trans hd.symm)
      (by rw [hb]; exact h₂.1.ne_empty) (by rw [ha, hb]; exact hs)

/-- **The candidate shores avoiding a vertex form a laminar family** (Lemma 5.6). -/
theorem family_laminar {W : Type*} [Fintype W] [DecidableEq W] (π : V → W)
    (hsurj : Function.Surjective π) (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w) (r : V) :
    Laminar (((family G T samp).image fun q => T.sub2 q.1 q.2).image (awayFrom r)) := by
  refine laminar_awayFrom _ (fun S hS S' hS' => ?_) r
  obtain ⟨q₁, hq₁, rfl⟩ := mem_image.1 hS
  obtain ⟨q₂, hq₂, rfl⟩ := mem_image.1 hS'
  exact family_noncrossing π hsurj hπ q₁ hq₁ q₂ hq₂

/-- **The optimum is a candidate** (Lemma 5.5) on the event `Σ(e) = Σ(f) ≠ ∅` of Lemma 5.3. -/
theorem optimum_mem_family {e f : T.TEdge}
    (hopt : (treePathSystem G T).IsShortestOptimalPair e f)
    (hbetter : ∀ g, (treePathSystem G T).D e f < (treePathSystem G T).A g) {μ : ℝ}
    (hμ : ∀ g, μ ≤ (treePathSystem G T).A g)
    (hSig : sigma G T samp e = sigma G T samp f) (hne : sigma G T samp e ≠ ∅) :
    (e, f) ∈ family G T samp ∨ (f, e) ∈ family G T samp := by
  set s := sigma G T samp e
  have he : e ∈ cls G T samp s := (mem_cls G T samp).2 rfl
  have hf : f ∈ cls G T samp s := (mem_cls G T samp).2 hSig.symm
  have h : s.Nonempty ∧ (cls G T samp s).Nonempty := ⟨nonempty_iff_ne_empty.2 hne, ⟨e, he⟩⟩
  have spec := clsSeq_spec G T samp s h.1 h.2
  set seq := clsSeq G T samp s h.1 h.2
  set ℓ := (cls G T samp s).card
  set A : ℕ → ℝ := fun k => (treePathSystem G T).A (seq k)
  have hon := cls_onPath G T samp h.1.choose_spec
  have hbet : ∀ i j k, i < k → k < j → j < ℓ →
      seq k ∈ (treePathSystem G T).between (seq i) (seq j) := by
    intro i j k hik hkj hj
    exact RootedTree.between_of_pos (hon _ (spec.1 i (by omega))) (hon _ (spec.1 j hj))
      (hon _ (spec.1 k (by omega))) (spec.2.2 i k hik (by omega)) (spec.2.2 k j hkj hj)
  -- a selected index pair is a member
  have hmem : ∀ i j, i < j → j < ℓ → Sel ℓ A i j → (seq i, seq j) ∈ family G T samp := by
    intro i j hij hj hsel
    refine mem_biUnion.2 ⟨s, mem_image.2 ⟨e, mem_univ _, rfl⟩, ?_⟩
    unfold pairsOf
    rw [dite_eq_left h]
    exact mem_image.2 ⟨(i, j), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega),
      mem_range.2 hj⟩, hij, hsel⟩, rfl⟩
  have hselect : ∀ i j, i < j → j < ℓ →
      (treePathSystem G T).IsShortestOptimalPair (seq i) (seq j) →
      (∀ g, (treePathSystem G T).D (seq i) (seq j) < (treePathSystem G T).A g) → Sel ℓ A i j := by
    intro i j hij hj ho hb
    have key := lemma_5_5_path (treePathSystem G T) seq hbet hij hj ho hb hμ
    by_cases hc : cycCap A ℓ j ≤ cycCap A ℓ i
    · left
      exact ⟨i, j - i, by omega, key.1 hc, Or.inl ⟨by omega, rfl, by omega⟩⟩
    · right
      exact ⟨j, j - i, hj, key.2 (le_of_lt (not_le.1 hc)), Or.inl ⟨by omega, by omega, rfl⟩⟩
  obtain ⟨ke, hke, hse⟩ := spec.2.1 e he
  obtain ⟨kf, hkf, hsf⟩ := spec.2.1 f hf
  have hk : ke ≠ kf := fun hh => hopt.1 (by rw [← hse, ← hsf, hh])
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · left
    have := hmem ke kf hlt hkf (hselect ke kf hlt hkf (by rw [hse, hsf]; exact hopt)
      (by rw [hse, hsf]; exact hbetter))
    rwa [hse, hsf] at this
  · right
    have hopt' := isShortestOptimalPair_symm G T hopt
    have hbetter' : ∀ g, (treePathSystem G T).D f e < (treePathSystem G T).A g := by
      intro g; rw [(treePathSystem G T).D_comm]; exact hbetter g
    have := hmem kf ke hgt hke (hselect kf ke hgt hke (by rw [hse, hsf]; exact hopt')
      (by rw [hse, hsf]; exact hbetter'))
    rwa [hse, hsf] at this

end Family

end

end ExactMinCut.Section05

import Mathlib
import ExactMinCut.Section05.TreeOrder
import ExactMinCut.Section05.Lemma_5_7
import ExactMinCut.Section05.Lemma_5_6

/-!
# Cuts with two boundary edges on one tree path (Lemma 5.6, same-class half)

Paper reference: §5.3, proof of Lemma 5.6: "Each pair cuts off a consecutive interval of cycle
vertices … Nonalternating pairs give nested or disjoint shores within one cycle."

For the endpoint path of `u, w` with positions `pathPos` (negative on `u`'s side, positive on `w`'s
side), the path edges above a vertex `x` form a block of positions next to the turning point `0`
(`above_neg_up`, `above_pos_down`, `above_one_side`). This file proves these block properties.
-/

namespace ExactMinCut.Graph

open Finset Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace RootedTree

variable (T : RootedTree V) (u w : V)

/-- The path edges above `x`. -/
def above (x : V) : Finset T.TEdge := univ.filter fun g => T.OnPath u w g ∧ T.Anc x g

variable {T u w}

lemma mem_above {x : V} {g : T.TEdge} : g ∈ T.above u w x ↔ T.OnPath u w g ∧ T.Anc x g := by
  unfold above; rw [Finset.mem_filter]; simp

lemma pathPos_neg {g : T.TEdge} (_hg : T.OnPath u w g) (hu : T.Anc u g) : T.pathPos u w g < 0 := by
  unfold pathPos; rw [ite_eq_left hu]; have := depth_pos_of_ne_root g.2; omega

lemma pathPos_pos {g : T.TEdge} (_hg : T.OnPath u w g) (hu : ¬T.Anc u g) : 0 < T.pathPos u w g := by
  unfold pathPos; rw [ite_eq_right hu]; have := depth_pos_of_ne_root g.2; omega

/-- **No vertex lies below path edges on both sides.** -/
theorem above_one_side {x : V} {g h : T.TEdge} (hg : g ∈ T.above u w x) (hh : h ∈ T.above u w x)
    (hgu : T.Anc u g) (hhu : ¬T.Anc u h) : False := by
  rw [mem_above] at hg hh
  unfold OnPath at hg hh
  have hwh : T.Anc w h := by tauto
  have hwg : ¬T.Anc w g := by tauto
  rcases T.anc_chain hg.2 hh.2 with hgh | hhg
  · exact hhu (T.anc_trans hgu hgh)
  · exact hwg (T.anc_trans hwh hhg)

/-- On `u`'s side the block is upward closed in position. -/
theorem above_neg_up {x : V} {g h : T.TEdge} (hg : g ∈ T.above u w x) (hgu : T.Anc u g)
    (hh : T.OnPath u w h) (hhu : T.Anc u h) (hlt : T.pathPos u w g < T.pathPos u w h) :
    h ∈ T.above u w x := by
  rw [mem_above] at hg ⊢
  refine ⟨hh, T.anc_trans hg.2 ?_⟩
  unfold pathPos at hlt
  rw [ite_eq_left hgu, ite_eq_left hhu] at hlt
  exact anc_of_depth_lt hgu hhu (by omega)

/-- On `w`'s side the block is downward closed in position. -/
theorem above_pos_down {x : V} {g h : T.TEdge} (hg : g ∈ T.above u w x) (hgu : ¬T.Anc u g)
    (hh : T.OnPath u w h) (hhu : ¬T.Anc u h) (hlt : T.pathPos u w h < T.pathPos u w g) :
    h ∈ T.above u w x := by
  rw [mem_above] at hg ⊢
  refine ⟨hh, T.anc_trans hg.2 ?_⟩
  unfold OnPath at hg hh
  have hwg : T.Anc w g := by tauto
  have hwh : T.Anc w h := by tauto
  unfold pathPos at hlt
  rw [ite_eq_right hgu, ite_eq_right hhu] at hlt
  exact anc_of_depth_lt hwg hwh (by omega)

variable (T u w)

/-- The `u`-side path edges above `x`. -/
def aboveU (x : V) : Finset T.TEdge := (T.above u w x).filter fun g : T.TEdge => T.Anc u (g : V)

/-- The boundary position of `x`: the path edges above `x` are exactly those strictly between
`β x` and the turning point `0`. -/
def beta (x : V) : ℝ :=
  if h : (T.aboveU u w x).Nonempty then
    ((T.aboveU u w x).image fun g : T.TEdge => (T.pathPos u w g : ℝ)).min' (h.image _) - 1 / 2
  else if h' : (T.above u w x).Nonempty then
    ((T.above u w x).image fun g : T.TEdge => (T.pathPos u w g : ℝ)).max' (h'.image _) + 1 / 2
  else 0

variable {T u w}

/-- A negative position means `u`'s side. -/
lemma anc_u_iff_neg {g : T.TEdge} : T.Anc u g ↔ T.pathPos u w g < 0 := by
  constructor
  · intro hu; unfold pathPos; rw [ite_eq_left hu]; have := depth_pos_of_ne_root g.2; omega
  · intro hneg; by_contra hu; unfold pathPos at hneg; rw [ite_eq_right hu] at hneg; omega

lemma pos_of_not_anc_u {g : T.TEdge} (hgu : ¬T.Anc u g) : 0 < T.pathPos u w g := by
  unfold pathPos; rw [ite_eq_right hgu]; have := depth_pos_of_ne_root g.2; omega

/-- **The block characterization.** -/
theorem mem_above_iff (x : V) {g : T.TEdge} (hg : T.OnPath u w g) :
    g ∈ T.above u w x ↔
      (T.beta u w x < T.pathPos u w g ∧ (T.pathPos u w g : ℝ) < 0) ∨
        (0 < (T.pathPos u w g : ℝ) ∧ (T.pathPos u w g : ℝ) < T.beta u w x) := by
  unfold beta
  split_ifs with h1 h2
  · -- a block on `u`'s side
    obtain ⟨g0, hg0F, hg0m⟩ := mem_image.1 (min'_mem _ (h1.image fun g : T.TEdge =>
      (T.pathPos u w g : ℝ)))
    simp only [aboveU, mem_filter] at hg0F
    obtain ⟨hg0, hg0u⟩ := hg0F
    rw [← hg0m]
    have hneg0 : (T.pathPos u w g0 : ℝ) < 0 := by exact_mod_cast anc_u_iff_neg.1 hg0u
    constructor
    · intro hga
      by_cases hgu : T.Anc u g
      · left
        have hle := min'_le ((T.aboveU u w x).image fun g : T.TEdge => (T.pathPos u w g : ℝ)) _
          (mem_image_of_mem _ (show g ∈ T.aboveU u w x by
            simp only [aboveU, mem_filter]; exact ⟨hga, hgu⟩))
        rw [← hg0m] at hle
        exact ⟨by linarith, by exact_mod_cast anc_u_iff_neg.1 hgu⟩
      · exact (above_one_side hg0 hga hg0u hgu).elim
    · rintro (⟨hlo, hneg⟩ | ⟨hpos, hhi⟩)
      · have hgu : T.Anc u g := anc_u_iff_neg.2 (by exact_mod_cast hneg)
        have hge : T.pathPos u w g0 ≤ T.pathPos u w g := by
          have : ((T.pathPos u w g0 - 1 : ℤ) : ℝ) < T.pathPos u w g := by push_cast; linarith
          have := Int.cast_lt.1 this
          omega
        rcases lt_or_eq_of_le hge with hlt | heq
        · exact above_neg_up hg0 hg0u hg hgu hlt
        · have : g0 = g := pathPos_inj (mem_above.1 hg0).1 hg heq
          rw [← this]; exact hg0
      · linarith
  · -- a block on `w`'s side
    obtain ⟨g1, hg1A, hg1M⟩ := mem_image.1 (max'_mem _ (h2.image fun g : T.TEdge =>
      (T.pathPos u w g : ℝ)))
    have hg1u : ¬T.Anc u g1 := fun h => h1 ⟨g1, by simp only [aboveU, mem_filter]; exact ⟨hg1A, h⟩⟩
    rw [← hg1M]
    have hpos1 : (0 : ℝ) < T.pathPos u w g1 := by exact_mod_cast pos_of_not_anc_u hg1u
    constructor
    · intro hga
      have hgu : ¬T.Anc u g := fun h => h1 ⟨g, by simp only [aboveU, mem_filter]; exact ⟨hga, h⟩⟩
      right
      have hle := le_max' ((T.above u w x).image fun g : T.TEdge => (T.pathPos u w g : ℝ)) _
        (mem_image_of_mem _ hga)
      rw [← hg1M] at hle
      exact ⟨by exact_mod_cast pos_of_not_anc_u hgu, by linarith⟩
    · rintro (⟨hlo, hneg⟩ | ⟨hpos, hhi⟩)
      · linarith
      · have hgu : ¬T.Anc u g := fun h => by
          have : (T.pathPos u w g : ℝ) < 0 := by exact_mod_cast anc_u_iff_neg.1 h
          linarith
        have hle : T.pathPos u w g ≤ T.pathPos u w g1 := by
          have : (T.pathPos u w g : ℝ) < ((T.pathPos u w g1 + 1 : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_lt.1 this
          omega
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact above_pos_down hg1A hg1u hg hgu hlt
        · have : g1 = g := pathPos_inj (mem_above.1 hg1A).1 hg heq.symm
          rw [← this]; exact hg1A
  · -- no path edge above `x`
    have hempty : T.above u w x = ∅ := not_nonempty_iff_eq_empty.1 h2
    rw [hempty]
    simp only [notMem_empty, false_iff, not_or, not_and, not_lt]
    exact ⟨fun h => le_of_lt h, fun h => le_of_lt h⟩

/-! ### Shores of pairs on one path -/

/-- `z` lies strictly between `a` and `b`. -/
def Btw (z a b : ℝ) : Prop := (a < z ∧ z < b) ∨ (b < z ∧ z < a)

lemma btw_iff (z a b : ℝ) : Btw z a b ↔ (z - a) * (z - b) < 0 := by
  unfold Btw
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith
  · intro h
    rcases lt_or_ge a z with h1 | h1
    · left; refine ⟨h1, ?_⟩; by_contra h2; push Not at h2; nlinarith
    · right
      refine ⟨?_, lt_of_le_of_ne h1 ?_⟩
      · by_contra h2; push Not at h2; nlinarith
      · rintro rfl; simp at h

lemma xor_neg_iff {X Y : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) : (¬(X < 0 ↔ Y < 0)) ↔ X * Y < 0 := by
  rcases lt_or_gt_of_ne hX with hx | hx <;> rcases lt_or_gt_of_ne hY with hy | hy
  · simp only [hx, hy, not_true_eq_false, false_iff, not_lt]; nlinarith
  · simp only [hx, true_iff, not_lt.2 hy.le, not_false_eq_true, true_iff]; nlinarith
  · simp only [hy, iff_true, not_lt.2 hx.le, not_false_eq_true, true_iff]; nlinarith
  · simp only [not_lt.2 hx.le, not_lt.2 hy.le, iff_self, not_true_eq_false, false_iff, not_lt]
    nlinarith

/-- Interleaving identity: for `a, b` different from `c` and `0`, exactly one of `a, b` lies
between `c` and `0` iff exactly one of `c, 0` lies between `a` and `b`. -/
lemma interleave {a b c : ℝ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hac : a ≠ c) (hbc : b ≠ c) :
    (¬(Btw a c 0 ↔ Btw b c 0)) ↔ ¬(Btw c a b ↔ Btw 0 a b) := by
  simp only [btw_iff]
  have h1 : (a - c) * (a - 0) ≠ 0 := mul_ne_zero (sub_ne_zero.2 hac) (by simpa using ha0)
  have h2 : (b - c) * (b - 0) ≠ 0 := mul_ne_zero (sub_ne_zero.2 hbc) (by simpa using hb0)
  have h3 : (c - a) * (c - b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm hac)) (sub_ne_zero.2 (Ne.symm hbc))
  have h4 : (0 - a) * (0 - b) ≠ 0 := by
    simp only [zero_sub, neg_mul_neg]; exact mul_ne_zero ha0 hb0
  rw [xor_neg_iff h1 h2, xor_neg_iff h3 h4]
  have : (a - c) * (a - 0) * ((b - c) * (b - 0)) = (c - a) * (c - b) * ((0 - a) * (0 - b)) := by
    ring
  rw [this]


/-- The boundary position is never a path position. -/
lemma beta_ne_pos (x : V) (g : T.TEdge) : (T.pathPos u w g : ℝ) ≠ T.beta u w x := by
  have hg0 : T.pathPos u w g ≠ 0 := by
    unfold pathPos; have := depth_pos_of_ne_root g.2; split_ifs <;> omega
  unfold beta
  split_ifs with h1 h2
  · obtain ⟨g0, -, hg0m⟩ := mem_image.1 (min'_mem _ (h1.image fun g : T.TEdge =>
      (T.pathPos u w g : ℝ)))
    rw [← hg0m]
    intro h
    have h' : ((2 * T.pathPos u w g : ℤ) : ℝ) = ((2 * T.pathPos u w g0 - 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_injective h'
    omega
  · obtain ⟨g1, -, hg1M⟩ := mem_image.1 (max'_mem _ (h2.image fun g : T.TEdge =>
      (T.pathPos u w g : ℝ)))
    rw [← hg1M]
    intro h
    have h' : ((2 * T.pathPos u w g : ℤ) : ℝ) = ((2 * T.pathPos u w g1 + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_injective h'
    omega
  · exact_mod_cast hg0

lemma pathPos_ne_zero (g : T.TEdge) : (T.pathPos u w g : ℝ) ≠ 0 := by
  have : T.pathPos u w g ≠ 0 := by
    unfold pathPos; have := depth_pos_of_ne_root g.2; split_ifs <;> omega
  exact_mod_cast this

lemma anc_iff_btw (x : V) {g : T.TEdge} (hg : T.OnPath u w g) :
    T.Anc x g ↔ Btw (T.pathPos u w g) (T.beta u w x) 0 := by
  have h := mem_above_iff x hg
  rw [mem_above] at h
  unfold Btw
  constructor
  · intro hx; exact h.1 ⟨hg, hx⟩
  · intro hb; exact (h.2 hb).2

/-- **Shores of a pair on the path.** -/
theorem mem_sub2_iff {e f : T.TEdge} (he : T.OnPath u w e) (hf : T.OnPath u w f) (x : V) :
    x ∈ T.sub2 e f ↔
      ¬(Btw (T.beta u w x) (T.pathPos u w e) (T.pathPos u w f) ↔
        Btw 0 (T.pathPos u w e) (T.pathPos u w f)) := by
  have hs : x ∈ T.sub2 e f ↔ ¬(T.Anc x e ↔ T.Anc x f) := by simp [sub2]
  rw [hs, anc_iff_btw x he, anc_iff_btw x hf]
  exact interleave (pathPos_ne_zero e) (pathPos_ne_zero f) (beta_ne_pos x e) (beta_ne_pos x f)

end RootedTree

/-- Generic noncrossing: shores that are nested or disjoint predicates up to complement. -/
lemma noncrossing_of {S₁ S₂ : Finset V} {P₁ P₂ : V → Prop} {K₁ K₂ : Prop}
    (h₁ : ∀ x, x ∈ S₁ ↔ ¬(P₁ x ↔ K₁)) (h₂ : ∀ x, x ∈ S₂ ↔ ¬(P₂ x ↔ K₂))
    (hrel : (∀ x, P₂ x → P₁ x) ∨ (∀ x, P₁ x → P₂ x) ∨ (∀ x, ¬(P₁ x ∧ P₂ x))) :
    Section05.Noncrossing S₁ S₂ := by
  unfold Section05.Noncrossing
  rcases hrel with h | h | h <;> by_cases hK₁ : K₁ <;> by_cases hK₂ : K₂ <;>
    first
    | exact Or.inl fun x hx => by
        have a := h₁ x; have b := h₂ x; have c := h x; tauto
    | exact Or.inr (Or.inl fun x hx => by
        have a := h₁ x; have b := h₂ x; have c := h x; tauto)
    | exact Or.inr (Or.inr (Or.inl fun x hx => by
        have a := h₁ x; have b := h₂ x; have c := h x; tauto))
    | exact Or.inr (Or.inr (Or.inr fun x hx => by
        have a := h₁ x; have b := h₂ x; have c := h x; tauto))

namespace RootedTree

variable {T : RootedTree V} {u w : V}

/-- **Same-class half of Lemma 5.6.** Two pairs of edges on one tree path whose position arcs are
nested or disjoint (shared endpoints allowed) have noncrossing two-respecting cuts. -/
theorem noncrossing_path_pairs {e₁ f₁ e₂ f₂ : T.TEdge} (he₁ : T.OnPath u w e₁)
    (hf₁ : T.OnPath u w f₁) (he₂ : T.OnPath u w e₂) (hf₂ : T.OnPath u w f₂)
    (h₁ : T.pathPos u w e₁ < T.pathPos u w f₁) (h₂ : T.pathPos u w e₂ < T.pathPos u w f₂)
    (harc : (T.pathPos u w e₁ ≤ T.pathPos u w e₂ ∧ T.pathPos u w f₂ ≤ T.pathPos u w f₁) ∨
      (T.pathPos u w e₂ ≤ T.pathPos u w e₁ ∧ T.pathPos u w f₁ ≤ T.pathPos u w f₂) ∨
      T.pathPos u w f₁ ≤ T.pathPos u w e₂ ∨ T.pathPos u w f₂ ≤ T.pathPos u w e₁) :
    Section05.Noncrossing (T.sub2 e₁ f₁) (T.sub2 e₂ f₂) := by
  have h₁' : (T.pathPos u w e₁ : ℝ) < (T.pathPos u w f₁ : ℝ) := by exact_mod_cast h₁
  have h₂' : (T.pathPos u w e₂ : ℝ) < (T.pathPos u w f₂ : ℝ) := by exact_mod_cast h₂
  have hbtw : ∀ z a b : ℝ, a < b → (Btw z a b ↔ a < z ∧ z < b) := by
    intro z a b hab; unfold Btw
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · exact absurd (h1.trans h2) (not_lt.2 hab.le)
    · exact Or.inl
  refine noncrossing_of (P₁ := fun x => Btw (T.beta u w x) (T.pathPos u w e₁ : ℝ) (T.pathPos u w f₁ : ℝ))
    (P₂ := fun x => Btw (T.beta u w x) (T.pathPos u w e₂ : ℝ) (T.pathPos u w f₂ : ℝ)) (K₁ := Btw 0 (T.pathPos u w e₁ : ℝ) (T.pathPos u w f₁ : ℝ)) (K₂ := Btw 0 (T.pathPos u w e₂ : ℝ) (T.pathPos u w f₂ : ℝ))
    (fun x => mem_sub2_iff he₁ hf₁ x) (fun x => mem_sub2_iff he₂ hf₂ x) ?_
  simp only [hbtw _ _ _ h₁', hbtw _ _ _ h₂']
  rcases harc with ⟨hl, hr⟩ | ⟨hl, hr⟩ | h | h
  · have hl' : (T.pathPos u w e₁ : ℝ) ≤ (T.pathPos u w e₂ : ℝ) := by exact_mod_cast hl
    have hr' : (T.pathPos u w f₂ : ℝ) ≤ (T.pathPos u w f₁ : ℝ) := by exact_mod_cast hr
    exact Or.inl fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hl' : (T.pathPos u w e₂ : ℝ) ≤ (T.pathPos u w e₁ : ℝ) := by exact_mod_cast hl
    have hr' : (T.pathPos u w f₁ : ℝ) ≤ (T.pathPos u w f₂ : ℝ) := by exact_mod_cast hr
    exact Or.inr (Or.inl fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · have h' : (T.pathPos u w f₁ : ℝ) ≤ (T.pathPos u w e₂ : ℝ) := by exact_mod_cast h
    exact Or.inr (Or.inr fun x hx => by linarith [hx.1.2, hx.2.1])
  · have h' : (T.pathPos u w f₂ : ℝ) ≤ (T.pathPos u w e₁ : ℝ) := by exact_mod_cast h
    exact Or.inr (Or.inr fun x hx => by linarith [hx.1.1, hx.2.2])

/-- **Lemma 5.6, same class, for witnessed pairs.** List a class along a tree path by increasing
position; two witnessed index pairs (in the sense of `Section05.HasWitness`) give noncrossing
two-respecting cuts. -/
theorem noncrossing_witnessed {ℓ : ℕ} {cap : ℕ → ℝ} (seq : ℕ → T.TEdge)
    (hon : ∀ k < ℓ, T.OnPath u w (seq k))
    (hmono : ∀ i j, i < j → j < ℓ → T.pathPos u w (seq i) < T.pathPos u w (seq j))
    {i₁ j₁ i₂ j₂ : ℕ} (hij₁ : i₁ < j₁) (hj₁ : j₁ < ℓ) (hij₂ : i₂ < j₂) (hj₂ : j₂ < ℓ)
    (hw₁ : Section05.HasWitness ℓ cap i₁ j₁) (hw₂ : Section05.HasWitness ℓ cap i₂ j₂) :
    Section05.Noncrossing (T.sub2 (seq i₁) (seq j₁)) (T.sub2 (seq i₂) (seq j₂)) := by
  have hmono' : ∀ i j, i ≤ j → j < ℓ → T.pathPos u w (seq i) ≤ T.pathPos u w (seq j) := by
    intro i j hij hj
    rcases lt_or_eq_of_le hij with h | rfl
    · exact (hmono i j h hj).le
    · exact le_rfl
  -- non-alternation of the index pairs
  have hna1 : ¬(i₁ < i₂ ∧ i₂ < j₁ ∧ j₁ < j₂) := fun ⟨a, b, c⟩ =>
    Section05.no_alternation a b c hj₂ hw₁ hw₂
  have hna2 : ¬(i₂ < i₁ ∧ i₁ < j₂ ∧ j₂ < j₁) := fun ⟨a, b, c⟩ =>
    Section05.no_alternation a b c hj₁ hw₂ hw₁
  apply noncrossing_path_pairs (hon _ (by omega)) (hon _ hj₁) (hon _ (by omega)) (hon _ hj₂)
    (hmono _ _ hij₁ hj₁) (hmono _ _ hij₂ hj₂)
  by_cases c1 : j₁ ≤ i₂
  · exact Or.inr (Or.inr (Or.inl (hmono' _ _ c1 (by omega))))
  by_cases c2 : j₂ ≤ i₁
  · exact Or.inr (Or.inr (Or.inr (hmono' _ _ c2 (by omega))))
  by_cases c3 : i₁ ≤ i₂ ∧ j₂ ≤ j₁
  · exact Or.inl ⟨hmono' _ _ c3.1 (by omega), hmono' _ _ c3.2 hj₁⟩
  · right; left
    have : i₂ ≤ i₁ ∧ j₁ ≤ j₂ := by omega
    exact ⟨hmono' _ _ this.1 (by omega), hmono' _ _ this.2 hj₂⟩

end RootedTree

end

end ExactMinCut.Graph

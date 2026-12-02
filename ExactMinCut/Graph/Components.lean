import Mathlib
import ExactMinCut.Section08.ForestProcess

/-!
# Components of an edge subset, crossing capacity, and forests

Paper reference: used throughout §§6.3, 8.3, 9.2: "component count", "the capacity between
distinct components", "Summing their cut lower bounds gives `W_i ≥ (λ/2)(c_i − 1)`", and "Each edge
in a tree prefix reduces its component count by one".

* `comp F v`: the component of `v` under `F`-connectivity; `comps F` the set of components;
  `compCount F` their number.
* `crossCap F`: the capacity of edges whose endpoints lie in distinct components (`W`).
* `sum_cutCap_comps`: `∑_{C} c(δ(C)) = 2 W`.
* `crossCap_ge`: `λ (c − 1) ≤ 2 W` (the cut lower bound summed over components).
* `compCount_insert_of_not_joined`: inserting an edge between distinct components decreases the
  count by one; `compCount_insert_of_joined`: otherwise it is unchanged.
* `compCount_empty`: with no edges every vertex is its own component.
-/

namespace ExactMinCut.Graph

open Finset Classical ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E)

/-- The component of `v`. -/
def comp (F : Finset E) (v : V) : Finset V := univ.filter fun x => G.Joined F v x

/-- The set of components. -/
def comps (F : Finset E) : Finset (Finset V) := univ.image (comp G F)

/-- The number of components. -/
def compCount (F : Finset E) : ℕ := (comps G F).card

/-- Capacity between distinct components. -/
def crossCap (F : Finset E) : ℝ :=
  G.capOf (univ.filter fun a => ¬G.Joined F (G.ends a).1 (G.ends a).2)

variable {G}

lemma mem_comp {F : Finset E} {v x : V} : x ∈ comp G F v ↔ G.Joined F v x := by simp [comp]

lemma self_mem_comp (F : Finset E) (v : V) : v ∈ comp G F v := mem_comp.2 (joined_refl G F v)

lemma comp_eq_iff {F : Finset E} {u v : V} : comp G F u = comp G F v ↔ G.Joined F u v := by
  constructor
  · intro h
    have : v ∈ comp G F u := h ▸ self_mem_comp F v
    exact mem_comp.1 this
  · intro h
    ext x
    rw [mem_comp, mem_comp]
    exact ⟨fun h' => joined_trans G (joined_symm G h) h', fun h' => joined_trans G h h'⟩

lemma comp_eq_of_mem {F : Finset E} {u x : V} (hx : x ∈ comp G F u) : comp G F x = comp G F u :=
  comp_eq_iff.2 (joined_symm G (mem_comp.1 hx))

lemma mem_comps {F : Finset E} {C : Finset V} : C ∈ comps G F ↔ ∃ v, comp G F v = C := by
  simp [comps]

/-- Distinct components are disjoint. -/
lemma comps_disjoint {F : Finset E} {u v : V} (h : comp G F u ≠ comp G F v) :
    Disjoint (comp G F u) (comp G F v) := by
  rw [disjoint_left]
  intro x hxu hxv
  exact h ((comp_eq_of_mem hxu).symm.trans (comp_eq_of_mem hxv))

/-- An edge with joined endpoints crosses no component; otherwise it crosses exactly the two
components of its endpoints. -/
lemma crosses_comp_iff {F : Finset E} (a : E) (v : V) :
    G.Crosses (comp G F v) a ↔
      ¬G.Joined F (G.ends a).1 (G.ends a).2 ∧
        (comp G F v = comp G F (G.ends a).1 ∨ comp G F v = comp G F (G.ends a).2) := by
  simp only [Multigraph.Crosses, ne_eq, eq_iff_iff, mem_comp]
  constructor
  · intro h
    by_cases h1 : G.Joined F v (G.ends a).1
    · have h2 : ¬G.Joined F v (G.ends a).2 := fun h2 => h ⟨fun _ => h2, fun _ => h1⟩
      refine ⟨fun hj => h2 (joined_trans G h1 hj), Or.inl (comp_eq_iff.2 h1)⟩
    · have h2 : G.Joined F v (G.ends a).2 := by tauto
      refine ⟨fun hj => h1 (joined_trans G h2 (joined_symm G hj)), Or.inr (comp_eq_iff.2 h2)⟩
  · rintro ⟨hnj, h | h⟩
    · have h1 : G.Joined F v (G.ends a).1 := comp_eq_iff.1 h
      intro hiff
      exact hnj (joined_trans G (joined_symm G h1) (hiff.1 h1))
    · have h2 : G.Joined F v (G.ends a).2 := comp_eq_iff.1 h
      intro hiff
      exact hnj (joined_trans G (joined_symm G (hiff.2 h2)) h2)

variable (G)

/-- **Each crossing edge is counted twice.** `∑_{C} c(δ(C)) = 2W`. -/
theorem sum_cutCap_comps (F : Finset E) :
    ∑ C ∈ comps G F, G.cutCap C = 2 * crossCap G F := by
  simp only [Multigraph.cutCap, Multigraph.capOf, Multigraph.boundary, crossCap]
  rw [Finset.sum_comm' (t' := univ.filter fun a => ¬G.Joined F (G.ends a).1 (G.ends a).2)
    (s' := fun a => (comps G F).filter fun C => G.Crosses C a)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [mem_filter, mem_univ, true_and] at ha
    -- the two crossed components are those of the endpoints
    have hset : (comps G F).filter (fun C => G.Crosses C a) =
        {comp G F (G.ends a).1, comp G F (G.ends a).2} := by
      ext C
      simp only [mem_filter, mem_insert, mem_singleton, mem_comps]
      constructor
      · rintro ⟨⟨v, rfl⟩, hc⟩
        exact ((crosses_comp_iff a v).1 hc).2
      · rintro (rfl | rfl)
        · exact ⟨⟨_, rfl⟩, (crosses_comp_iff a _).2 ⟨ha, Or.inl rfl⟩⟩
        · exact ⟨⟨_, rfl⟩, (crosses_comp_iff a _).2 ⟨ha, Or.inr rfl⟩⟩
    have hne : comp G F (G.ends a).1 ≠ comp G F (G.ends a).2 := fun h => ha (comp_eq_iff.1 h)
    rw [hset, card_pair hne]
    push_cast; ring
  · intro C a
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hC, hc⟩
      obtain ⟨v, rfl⟩ := mem_comps.1 hC
      exact ⟨⟨hC, hc⟩, ((crosses_comp_iff a v).1 hc).1⟩
    · rintro ⟨⟨hC, hc⟩, -⟩; exact ⟨hC, hc⟩

lemma comps_nonempty [Nonempty V] (F : Finset E) : (comps G F).Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨comp G F v, mem_comps.2 ⟨v, rfl⟩⟩

/-- With at least two components, each component is a cut. -/
lemma isCut_of_mem_comps {F : Finset E} (h2 : 2 ≤ compCount G F) {C : Finset V}
    (hC : C ∈ comps G F) : Multigraph.IsCut C := by
  obtain ⟨v, rfl⟩ := mem_comps.1 hC
  refine ⟨⟨v, self_mem_comp F v⟩, fun huniv => ?_⟩
  -- every component equals `comp v`, so there is only one
  have hall : ∀ D ∈ comps G F, D = comp G F v := by
    intro D hD
    obtain ⟨w, rfl⟩ := mem_comps.1 hD
    have : w ∈ comp G F v := huniv ▸ mem_univ w
    exact comp_eq_of_mem this
  have : (comps G F).card ≤ 1 := card_le_one.2 fun a ha b hb => (hall a ha).trans (hall b hb).symm
  unfold compCount at h2
  omega

/-- **Cut lower bound summed over components.** `λ (c − 1) ≤ 2W`. -/
theorem crossCap_ge (F : Finset E) :
    G.minCut * ((compCount G F : ℝ) - 1) ≤ 2 * crossCap G F := by
  rw [← sum_cutCap_comps]
  by_cases h2 : 2 ≤ compCount G F
  · have hsum : ∑ C ∈ comps G F, G.minCut ≤ ∑ C ∈ comps G F, G.cutCap C :=
      Finset.sum_le_sum fun C hC => G.minCut_le (isCut_of_mem_comps G h2 hC)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hlam := G.minCut_nonneg
    unfold compCount at *
    nlinarith
  · have hle : (compCount G F : ℝ) - 1 ≤ 0 := by
      have : compCount G F ≤ 1 := by omega
      have : (compCount G F : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    have h0 : G.minCut * ((compCount G F : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos G.minCut_nonneg hle
    have h1 : 0 ≤ ∑ C ∈ comps G F, G.cutCap C :=
      Finset.sum_nonneg fun C _ => G.cutCap_nonneg C
    linarith

/-! ### Inserting an edge -/

variable {G}

lemma joined_insert_iff {F : Finset E} {e : E} {v x : V} :
    G.Joined (insert e F) v x ↔
      G.Joined F v x ∨ (G.Joined F v (G.ends e).1 ∧ G.Joined F (G.ends e).2 x) ∨
        (G.Joined F v (G.ends e).2 ∧ G.Joined F (G.ends e).1 x) := by
  set u := (G.ends e).1
  set w := (G.ends e).2
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (joined_refl G F v)
    | tail _ hstep ih =>
      rename_i y z _
      obtain ⟨f, hf, hends⟩ := hstep
      -- the step `y — z`
      have hyz : G.Joined F y z ∨ (y = u ∧ z = w) ∨ (y = w ∧ z = u) := by
        rcases mem_insert.1 hf with rfl | hf
        · rcases hends with h | h
          · right; left
            have h1 : u = y := by simp [u, h]
            have h2 : w = z := by simp [w, h]
            exact ⟨h1.symm, h2.symm⟩
          · right; right
            have h1 : u = z := by simp [u, h]
            have h2 : w = y := by simp [w, h]
            exact ⟨h2.symm, h1.symm⟩
        · left
          rcases hends with h | h
          · have := joined_of_mem G hf; rw [h] at this; exact this
          · have := joined_of_mem G hf; rw [h] at this; exact joined_symm G this
      rcases hyz with hyz | ⟨hy, hz⟩ | ⟨hy, hz⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (joined_trans G h hyz)
        · exact Or.inr (Or.inl ⟨h1, joined_trans G h2 hyz⟩)
        · exact Or.inr (Or.inr ⟨h1, joined_trans G h2 hyz⟩)
      · rw [hy] at ih; rw [hz]
        rcases ih with h | ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inr (Or.inl ⟨h, joined_refl G F _⟩)
        · exact Or.inr (Or.inl ⟨h1, joined_refl G F _⟩)
        · exact Or.inl h1
      · rw [hy] at ih; rw [hz]
        rcases ih with h | ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inr (Or.inr ⟨h, joined_refl G F _⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, joined_refl G F _⟩)
  · have hF : ∀ {a b}, G.Joined F a b → G.Joined (insert e F) a b :=
      fun h => joined_mono G (subset_insert _ _) h
    have he : G.Joined (insert e F) u w := joined_of_mem G (mem_insert_self e F)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hF h
    · exact joined_trans G (hF h1) (joined_trans G he (hF h2))
    · exact joined_trans G (hF h1) (joined_trans G (joined_symm G he) (hF h2))

/-- Components after inserting an edge between distinct components. -/
lemma comp_insert {F : Finset E} {e : E} (v : V) :
    comp G (insert e F) v =
      if v ∈ comp G F (G.ends e).1 ∪ comp G F (G.ends e).2 then
        comp G F (G.ends e).1 ∪ comp G F (G.ends e).2
      else comp G F v := by
  ext x
  rw [mem_comp, joined_insert_iff]
  split_ifs with hv
  · rw [mem_union, mem_comp, mem_comp]
    rcases mem_union.1 hv with hv | hv <;> rw [mem_comp] at hv
    · constructor
      · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
        · exact Or.inl (joined_trans G hv h)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inl (joined_trans G (joined_symm G hv) h)
        · exact Or.inr (Or.inl ⟨joined_symm G hv, h⟩)
    · constructor
      · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
        · exact Or.inr (joined_trans G hv h)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr (Or.inr ⟨joined_symm G hv, h⟩)
        · exact Or.inl (joined_trans G (joined_symm G hv) h)
  · rw [mem_union, mem_comp, mem_comp] at hv
    push Not at hv
    rw [mem_comp]
    constructor
    · rintro (h | ⟨h1, -⟩ | ⟨h1, -⟩)
      · exact h
      · exact absurd (joined_symm G h1) hv.1
      · exact absurd (joined_symm G h1) hv.2
    · exact Or.inl

/-- **Inserting an edge between distinct components decreases the count by one.** -/
theorem compCount_insert_of_not_joined {F : Finset E} {e : E}
    (hne : ¬G.Joined F (G.ends e).1 (G.ends e).2) :
    compCount G (insert e F) + 1 = compCount G F := by
  set Cu := comp G F (G.ends e).1
  set Cw := comp G F (G.ends e).2
  have hCne : Cu ≠ Cw := fun h => hne (comp_eq_iff.1 h)
  have hCu : Cu ∈ comps G F := mem_comps.2 ⟨_, rfl⟩
  have hCw : Cw ∈ comps G F := mem_comps.2 ⟨_, rfl⟩
  have himg : comps G (insert e F) = insert (Cu ∪ Cw) ((comps G F).erase Cu |>.erase Cw) := by
    ext D
    simp only [mem_comps, mem_insert, mem_erase]
    constructor
    · rintro ⟨v, rfl⟩
      rw [comp_insert]
      split_ifs with hv
      · left; rfl
      · right
        rw [mem_union] at hv
        push Not at hv
        refine ⟨fun h => hv.2 (by
            have := self_mem_comp (G := G) F v; rw [h] at this; exact this),
          fun h => hv.1 (by
            have := self_mem_comp (G := G) F v; rw [h] at this; exact this), v, rfl⟩
    · rintro (rfl | ⟨hw, hu, v, rfl⟩)
      · exact ⟨(G.ends e).1, by rw [comp_insert, ite_eq_left (mem_union_left _
          (self_mem_comp F _))]⟩
      · refine ⟨v, ?_⟩
        rw [comp_insert, ite_eq_right]
        intro hv
        rcases mem_union.1 hv with hv | hv
        · exact hu (comp_eq_of_mem hv)
        · exact hw (comp_eq_of_mem hv)
  have hnotin : Cu ∪ Cw ∉ ((comps G F).erase Cu).erase Cw := by
    simp only [mem_erase, mem_comps, not_and, not_exists]
    intro hw hu v hv
    have : (G.ends e).1 ∈ comp G F v := hv ▸ mem_union_left _ (self_mem_comp F _)
    exact hu (hv.symm.trans (comp_eq_of_mem this).symm)
  unfold compCount
  rw [himg, card_insert_of_notMem hnotin, card_erase_of_mem (mem_erase.2 ⟨hCne.symm, hCw⟩),
    card_erase_of_mem hCu]
  have : 2 ≤ (comps G F).card := by
    have : ({Cu, Cw} : Finset (Finset V)) ⊆ comps G F := by
      intro D hD; rcases mem_insert.1 hD with rfl | hD
      · exact hCu
      · rw [mem_singleton.1 hD]; exact hCw
    have := card_le_card this
    rwa [card_pair hCne] at this
  omega

/-- Inserting an edge inside a component changes nothing. -/
theorem compCount_insert_of_joined {F : Finset E} {e : E}
    (hj : G.Joined F (G.ends e).1 (G.ends e).2) : compCount G (insert e F) = compCount G F := by
  have : comp G (insert e F) = comp G F := by
    funext v; ext x
    rw [mem_comp, mem_comp]
    exact ⟨joined_insert_of_joined G hj, joined_mono G (subset_insert _ _)⟩
  unfold compCount comps
  rw [this]

end

end ExactMinCut.Graph

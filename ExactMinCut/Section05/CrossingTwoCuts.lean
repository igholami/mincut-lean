import Mathlib
import ExactMinCut.Section05.Lemma_5_4
import ExactMinCut.Section08.ForestProcess

/-!
# Crossing two-edge cuts share a class (towards Lemma 5.6)

Paper reference: §5.3, Lemma 5.6 ("The candidate cuts are pairwise noncrossing"). The paper argues
through the cactus representation. Here we prove the graph-theoretic fact that makes cuts from
*different* cactus cycles noncrossing, directly in the contracted tree `Q`:

in a connected multigraph, let `X`, `Y` cross (all four corners nonempty), with `δX = {a, c}` and
`δY = {b, d}` (`{a,c} ∩ {b,d} = ∅`), and suppose none of `a, b, c, d` is a bridge. Then every corner
has exactly two boundary edges, and the corner `X ∩ Y` has boundary `{x, y}` with `x ∈ {a, c}` and
`y ∈ {b, d}`.

With Lemma 5.4 this places `a, b, c, d` in one equivalence class (`crossing_same_class`), so two
candidate cuts from different classes never cross; candidates within one class are handled by the
non-alternation argument (`Lemma_5_6.lean`).
-/

namespace ExactMinCut.Section05

open Finset Classical ExactMinCut.Graph

noncomputable section

variable {U F : Type*} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]

variable (H : Multigraph U F)

/-- `H` is connected. -/
def Connected : Prop := ∀ u v, H.Joined univ u v

variable {H}

lemma mem_boundary {Z : Finset U} {g : F} :
    g ∈ H.boundary Z ↔ ¬((H.ends g).1 ∈ Z ↔ (H.ends g).2 ∈ Z) := by
  simp [Multigraph.boundary, Multigraph.Crosses]

/-- In a connected multigraph a nonempty proper set has a boundary edge. -/
lemma boundary_nonempty (hH : Connected H) {Z : Finset U} (hZ : Z.Nonempty) (hZ' : Zᶜ.Nonempty) :
    (H.boundary Z).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  obtain ⟨u, hu⟩ := hZ
  obtain ⟨v, hv⟩ := hZ'
  have hside := joined_same_side (G := H) (F := univ) (S := Z) (fun e _ he => by
    have : e ∈ H.boundary Z := by simp [Multigraph.boundary, he]
    rw [h] at this; simp at this) (hH u v)
  rw [mem_compl] at hv
  exact hv (hside.1 hu)

/-- A nonbridge boundary has at least two edges. -/
lemma two_le_card_boundary (hH : Connected H) {Z : Finset U} (hZ : Z.Nonempty) (hZ' : Zᶜ.Nonempty)
    (hnb : ∀ g ∈ H.boundary Z, ¬IsBridge H g) : 2 ≤ (H.boundary Z).card := by
  have hne := boundary_nonempty hH hZ hZ'
  by_contra hlt
  push Not at hlt
  have h1 : (H.boundary Z).card = 1 := by
    have := hne.card_pos; omega
  obtain ⟨g, hg⟩ := card_eq_one.1 h1
  exact hnb g (by rw [hg]; exact mem_singleton_self g) ⟨Z, hg⟩

variable {X Y : Finset U} {a b c d : F}

section Corners

variable (X Y : Finset U) (g : F)

lemma corner_none (hX : g ∉ H.boundary X) (hY : g ∉ H.boundary Y) :
    g ∉ H.boundary (X ∩ Y) ∧ g ∉ H.boundary (X \ Y) ∧ g ∉ H.boundary (Y \ X) ∧
      g ∉ H.boundary (X ∪ Y)ᶜ := by
  simp only [mem_boundary, mem_inter, mem_sdiff, mem_compl, mem_union] at hX hY ⊢
  by_cases p1 : (H.ends g).1 ∈ X <;> by_cases p2 : (H.ends g).1 ∈ Y <;>
    by_cases q1 : (H.ends g).2 ∈ X <;> by_cases q2 : (H.ends g).2 ∈ Y <;> simp_all

lemma corner_typeX (hX : g ∈ H.boundary X) (hY : g ∉ H.boundary Y) :
    (g ∈ H.boundary (X ∩ Y) ↔ g ∈ H.boundary (Y \ X)) ∧
      (g ∈ H.boundary (X \ Y) ↔ g ∈ H.boundary (X ∪ Y)ᶜ) ∧
      (g ∈ H.boundary (X ∩ Y) ↔ g ∉ H.boundary (X \ Y)) := by
  simp only [mem_boundary, mem_inter, mem_sdiff, mem_compl, mem_union] at hX hY ⊢
  by_cases p1 : (H.ends g).1 ∈ X <;> by_cases p2 : (H.ends g).1 ∈ Y <;>
    by_cases q1 : (H.ends g).2 ∈ X <;> by_cases q2 : (H.ends g).2 ∈ Y <;> simp_all

lemma corner_typeY (hY : g ∈ H.boundary Y) (hX : g ∉ H.boundary X) :
    (g ∈ H.boundary (X ∩ Y) ↔ g ∈ H.boundary (X \ Y)) ∧
      (g ∈ H.boundary (Y \ X) ↔ g ∈ H.boundary (X ∪ Y)ᶜ) ∧
      (g ∈ H.boundary (X ∩ Y) ↔ g ∉ H.boundary (Y \ X)) := by
  simp only [mem_boundary, mem_inter, mem_sdiff, mem_compl, mem_union] at hX hY ⊢
  by_cases p1 : (H.ends g).1 ∈ X <;> by_cases p2 : (H.ends g).1 ∈ Y <;>
    by_cases q1 : (H.ends g).2 ∈ X <;> by_cases q2 : (H.ends g).2 ∈ Y <;> simp_all

end Corners

lemma ite_sum_two_X {P1 P2 P3 P4 : Prop} [Decidable P1] [Decidable P2] [Decidable P3]
    [Decidable P4] (h1 : P1 ↔ P3) (h2 : P2 ↔ P4) (h3 : P1 ↔ ¬P2) :
    (if P1 then 1 else 0) + (if P2 then 1 else 0) + (if P3 then 1 else 0) +
      (if P4 then 1 else 0) = (2 : ℕ) := by
  by_cases p : P1
  · have h2' : ¬P2 := h3.1 p
    have h3' : P3 := h1.1 p
    have h4' : ¬P4 := fun h => h2' (h2.2 h)
    simp [p, h2', h3', h4']
  · have h2' : P2 := by by_contra h; exact p (h3.2 h)
    have h3' : ¬P3 := fun h => p (h1.2 h)
    have h4' : P4 := h2.1 h2'
    simp [p, h2', h3', h4']

set_option maxHeartbeats 800000 in
/-- **Crossing two-edge cuts.** -/
theorem crossing_corner (hH : Connected H)
    (hX : H.boundary X = {a, c}) (hY : H.boundary Y = {b, d})
    (hdisj : Disjoint ({a, c} : Finset F) {b, d})
    (h1 : (X ∩ Y).Nonempty) (h2 : (X \ Y).Nonempty) (h3 : (Y \ X).Nonempty)
    (h4 : (X ∪ Y)ᶜ.Nonempty)
    (hnb : ∀ g ∈ ({a, b, c, d} : Finset F), ¬IsBridge H g) :
    ∃ x ∈ ({a, c} : Finset F), ∃ y ∈ ({b, d} : Finset F), H.boundary (X ∩ Y) = {x, y} := by
  set Bd : Finset F := {a, b, c, d}
  -- distinctness
  have hab : a ≠ b := fun h => disjoint_left.1 hdisj (by simp : a ∈ ({a, c} : Finset F)) (by simp [h])
  have had : a ≠ d := fun h => disjoint_left.1 hdisj (by simp : a ∈ ({a, c} : Finset F)) (by simp [h])
  have hbc : b ≠ c := fun h => disjoint_left.1 hdisj (by simp : c ∈ ({a, c} : Finset F)) (by simp [h])
  have hcd : c ≠ d := fun h => disjoint_left.1 hdisj (by simp : c ∈ ({a, c} : Finset F)) (by simp [h])
  have hac : a ≠ c := by
    rintro rfl
    exact hnb a (by simp [Bd]) ⟨X, by rw [hX]; simp⟩
  have hbd : b ≠ d := by
    rintro rfl
    exact hnb b (by simp [Bd]) ⟨Y, by rw [hY]; simp⟩
  have haX : a ∈ H.boundary X := by rw [hX]; simp
  have hcX : c ∈ H.boundary X := by rw [hX]; simp
  have hbY : b ∈ H.boundary Y := by rw [hY]; simp
  have hdY : d ∈ H.boundary Y := by rw [hY]; simp
  have haY : a ∉ H.boundary Y := by rw [hY]; simp [hab, had]
  have hcY : c ∉ H.boundary Y := by rw [hY]; simp [hbc.symm, hcd]
  have hbX : b ∉ H.boundary X := by rw [hX]; simp [hab.symm, hbc]
  have hdX : d ∉ H.boundary X := by rw [hX]; simp [had.symm, hcd.symm]
  have ta := corner_typeX X Y a haX haY
  have tc := corner_typeX X Y c hcX hcY
  have tb := corner_typeY X Y b hbY hbX
  have td := corner_typeY X Y d hdY hdX
  -- corner boundaries lie in `Bd`
  have hsubAll : ∀ g, g ∉ Bd → g ∉ H.boundary (X ∩ Y) ∧ g ∉ H.boundary (X \ Y) ∧
      g ∉ H.boundary (Y \ X) ∧ g ∉ H.boundary (X ∪ Y)ᶜ := by
    intro g hg
    apply corner_none X Y g
    · rw [hX]; intro h; apply hg; simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    · rw [hY]; intro h; apply hg; simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have hsub : ∀ Z ∈ [X ∩ Y, X \ Y, Y \ X, (X ∪ Y)ᶜ], H.boundary Z ⊆ Bd := by
    intro Z hZ g hg
    by_contra hgB
    have := hsubAll g hgB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
    rcases hZ with rfl | rfl | rfl | rfl
    · exact this.1 hg
    · exact this.2.1 hg
    · exact this.2.2.1 hg
    · exact this.2.2.2 hg
  have hcompl : ∀ Z : Finset U, (∃ W : Finset U, W.Nonempty ∧ Disjoint Z W) → Zᶜ.Nonempty := by
    rintro Z ⟨W, ⟨w, hw⟩, hd⟩
    exact ⟨w, mem_compl.2 fun h => disjoint_left.1 hd h hw⟩
  have hnbZ : ∀ Z ∈ [X ∩ Y, X \ Y, Y \ X, (X ∪ Y)ᶜ], ∀ g ∈ H.boundary Z, ¬IsBridge H g :=
    fun Z hZ g hg => hnb g (hsub Z hZ hg)
  have c1 := two_le_card_boundary hH h1 (hcompl _ ⟨X \ Y, h2, by
    rw [disjoint_left]; intro u hu hu'; simp at hu hu'; tauto⟩) (hnbZ _ (by simp))
  have c2 := two_le_card_boundary hH h2 (hcompl _ ⟨X ∩ Y, h1, by
    rw [disjoint_left]; intro u hu hu'; simp at hu hu'; tauto⟩) (hnbZ _ (by simp))
  have c3 := two_le_card_boundary hH h3 (hcompl _ ⟨X ∩ Y, h1, by
    rw [disjoint_left]; intro u hu hu'; simp at hu hu'; tauto⟩) (hnbZ _ (by simp))
  have c4 := two_le_card_boundary hH h4 (hcompl _ ⟨X ∩ Y, h1, by
    rw [disjoint_left]; intro u hu hu'; simp at hu hu'; tauto⟩) (hnbZ _ (by simp))
  -- counting
  have hcard : ∀ Z ∈ [X ∩ Y, X \ Y, Y \ X, (X ∪ Y)ᶜ],
      (H.boundary Z).card = ∑ g ∈ Bd, if g ∈ H.boundary Z then 1 else 0 := by
    intro Z hZ
    rw [← card_filter]
    congr 1
    ext g; simp only [mem_filter]
    exact ⟨fun h => ⟨hsub Z hZ h, h⟩, fun h => h.2⟩
  have hBd : Bd = {a, b, c, d} := rfl
  have htwo : ∀ g ∈ Bd, (if g ∈ H.boundary (X ∩ Y) then 1 else 0) +
      (if g ∈ H.boundary (X \ Y) then 1 else 0) + (if g ∈ H.boundary (Y \ X) then 1 else 0) +
      (if g ∈ H.boundary (X ∪ Y)ᶜ then 1 else 0) = (2 : ℕ) := by
    intro g hg
    simp only [hBd, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ite_sum_two_X ta.1 ta.2.1 ta.2.2
    · have := ite_sum_two_X tb.1 tb.2.1 tb.2.2
      omega
    · exact ite_sum_two_X tc.1 tc.2.1 tc.2.2
    · have := ite_sum_two_X td.1 td.2.1 td.2.2
      omega
  have hsum : (H.boundary (X ∩ Y)).card + (H.boundary (X \ Y)).card +
      (H.boundary (Y \ X)).card + (H.boundary (X ∪ Y)ᶜ).card = 2 * Bd.card := by
    rw [hcard _ (by simp), hcard (X \ Y) (by simp), hcard (Y \ X) (by simp),
      hcard ((X ∪ Y)ᶜ) (by simp), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      card_eq_sum_ones, mul_sum]
    exact sum_congr rfl fun g hg => by rw [htwo g hg]; rfl
  have hBd4 : Bd.card ≤ 4 := by
    rw [hBd]
    refine (card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
    simp
  have e1 : (H.boundary (X ∩ Y)).card = 2 := by omega
  have e2 : (H.boundary (X \ Y)).card = 2 := by omega
  have e3 : (H.boundary (Y \ X)).card = 2 := by omega
  have pair_eq : ∀ {S : Finset F} {x y : F}, S.card = 2 → x ∈ S → y ∈ S → x ≠ y → S = {x, y} := by
    intro S x y hS hx hy hxy
    symm
    apply eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [hS, card_pair hxy]
  have hsub1 := hsub (X ∩ Y) (by simp)
  have hne1 : (H.boundary (X ∩ Y)).Nonempty := by rw [← card_pos, e1]; norm_num
  have hx : a ∈ H.boundary (X ∩ Y) ∨ c ∈ H.boundary (X ∩ Y) := by
    by_contra hno
    push Not at hno
    have ha2 : a ∈ H.boundary (X \ Y) := by by_contra h; exact hno.1 (ta.2.2.2 h)
    have hc2 : c ∈ H.boundary (X \ Y) := by by_contra h; exact hno.2 (tc.2.2.2 h)
    have hZ2 := pair_eq e2 ha2 hc2 hac
    have hb2 : b ∉ H.boundary (X \ Y) := by rw [hZ2]; simp [hab.symm, hbc]
    have hd2 : d ∉ H.boundary (X \ Y) := by rw [hZ2]; simp [had.symm, hcd.symm]
    obtain ⟨g, hg⟩ := hne1
    have := hsub1 hg
    simp only [hBd, mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact hno.1 hg
    · exact hb2 (tb.1.1 hg)
    · exact hno.2 hg
    · exact hd2 (td.1.1 hg)
  have hy : b ∈ H.boundary (X ∩ Y) ∨ d ∈ H.boundary (X ∩ Y) := by
    by_contra hno
    push Not at hno
    have hb3 : b ∈ H.boundary (Y \ X) := by by_contra h; exact hno.1 (tb.2.2.2 h)
    have hd3 : d ∈ H.boundary (Y \ X) := by by_contra h; exact hno.2 (td.2.2.2 h)
    have hZ3 := pair_eq e3 hb3 hd3 hbd
    have ha3 : a ∉ H.boundary (Y \ X) := by rw [hZ3]; simp [hab, had]
    have hc3 : c ∉ H.boundary (Y \ X) := by rw [hZ3]; simp [hbc.symm, hcd]
    obtain ⟨g, hg⟩ := hne1
    have := hsub1 hg
    simp only [hBd, mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact ha3 (ta.1.1 hg)
    · exact hno.1 hg
    · exact hc3 (tc.1.1 hg)
    · exact hno.2 hg
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact ⟨a, by simp, b, by simp, pair_eq e1 hx hy hab⟩
  · exact ⟨a, by simp, d, by simp, pair_eq e1 hx hy had⟩
  · exact ⟨c, by simp, b, by simp, pair_eq e1 hx hy hbc.symm⟩
  · exact ⟨c, by simp, d, by simp, pair_eq e1 hx hy hcd⟩

/-! ### Application to the contracted tree -/

section Contracted

variable {V α W : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] [Fintype W]
  [DecidableEq W]
variable {G : Multigraph V α} {T : RootedTree V}

/-- The contracted tree is connected when `π` is surjective. -/
lemma contractedTree_connected (π : V → W) (hsurj : Function.Surjective π) :
    Connected (contractedTree T π) := by
  have hroot : ∀ n (x : V), T.depth x = n → (contractedTree T π).Joined univ (π x) (π T.root) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [T.eq_root_of_depth_zero hx]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro x hx
      by_cases hr : x = T.root
      · rw [hr]; exact Relation.ReflTransGen.refl
      · have hp : T.depth (T.parent x) = n := by have := T.depth_parent x hr; omega
        have h1 : (contractedTree T π).Joined univ (π x) (π (T.parent x)) :=
          Relation.ReflTransGen.single ⟨⟨x, hr⟩, mem_univ _, Or.inl rfl⟩
        exact Relation.ReflTransGen.trans h1 (ih _ hp)
  intro u v
  obtain ⟨x, rfl⟩ := hsurj u
  obtain ⟨y, rfl⟩ := hsurj v
  exact Section08.joined_trans _ (hroot _ x rfl)
    (Section08.joined_symm _ (hroot _ y rfl))

/-- **Crossing candidate cuts lie in one class.** If the `Q`-shores of two pairs with equal
nonempty `Σ` cross, then all four tree edges have the same `Σ`. -/
theorem crossing_same_class (π : V → W) (hsurj : Function.Surjective π) (samp : Finset α)
    (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w) {a b c d : T.TEdge} {X Y : Finset W}
    (hX : (contractedTree T π).boundary X = {a, c}) (hY : (contractedTree T π).boundary Y = {b, d})
    (hac : sigma G T samp a = sigma G T samp c) (ha : sigma G T samp a ≠ ∅)
    (hbd : sigma G T samp b = sigma G T samp d) (hb : sigma G T samp b ≠ ∅)
    (h1 : (X ∩ Y).Nonempty) (h2 : (X \ Y).Nonempty) (h3 : (Y \ X).Nonempty)
    (h4 : (X ∪ Y)ᶜ.Nonempty) :
    sigma G T samp a = sigma G T samp b := by
  by_cases hdisj : Disjoint ({a, c} : Finset T.TEdge) {b, d}
  · have hnb : ∀ g ∈ ({a, b, c, d} : Finset T.TEdge), ¬IsBridge (contractedTree T π) g := by
      intro g hg
      rw [lemma_5_4_bridge π samp hπ g]
      simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · rw [← hac]; exact ha
      · rw [← hbd]; exact hb
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      crossing_corner (contractedTree_connected π hsurj) hX hY hdisj h1 h2 h3 h4 hnb
    have hxy' : x ≠ y := fun h => disjoint_left.1 hdisj hx (h ▸ hy)
    have htwo : IsTwoCut (contractedTree T π) x y := ⟨X ∩ Y, hxy⟩
    have hx' : sigma G T samp x = sigma G T samp a := by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
      · rfl
      · exact hac.symm
    have hy' : sigma G T samp y = sigma G T samp b := by
      simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl
      · rfl
      · exact hbd.symm
    have hnbx : ¬IsBridge (contractedTree T π) x := by
      rw [lemma_5_4_bridge π samp hπ x, hx']; exact ha
    have hnby : ¬IsBridge (contractedTree T π) y := by
      rw [lemma_5_4_bridge π samp hπ y, hy']; exact hb
    have := ((lemma_5_4_twoCut π samp hπ hxy').2 ⟨htwo, hnbx, hnby⟩).1
    rw [← hx', ← hy', this]
  · -- the pairs share an edge
    rw [not_disjoint_iff] at hdisj
    obtain ⟨g, hg1, hg2⟩ := hdisj
    have e1 : sigma G T samp g = sigma G T samp a := by
      simp only [mem_insert, mem_singleton] at hg1; rcases hg1 with rfl | rfl
      · rfl
      · exact hac.symm
    have e2 : sigma G T samp g = sigma G T samp b := by
      simp only [mem_insert, mem_singleton] at hg2; rcases hg2 with rfl | rfl
      · rfl
      · exact hbd.symm
    rw [← e1, e2]

end Contracted

end

end ExactMinCut.Section05

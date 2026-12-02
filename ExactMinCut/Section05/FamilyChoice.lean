import Mathlib
import ExactMinCut.Section05.SelectionProgram
import ExactMinCut.Section05.Theorem_5_1_Final

/-!
# The candidate family does not depend on the chosen sampled edge

Paper reference: §5.3, proof of Lemma 5.5 ("The order of the class along the original path
consequently agrees with the cactus order, up to rotation and reversal"), and Algorithm 1, step 4.

`Theorem_5_1b.family` orders each class `Σ = s` along the path of `hs.choose`, a
`Classical.choice` of a sampled edge in `s`. `SelectionProgram.selProg_family` therefore needs that
choice as an input table `ub`. This file removes the dependence.

**(A) Mathematics.**
* `famU U`: the family built with an arbitrary *valid choice* `U` (for every nonempty `s`, `U s`
  is the first end of some sampled edge in `s`). `family_eq_famU`: `family = famU uOf`.
* `side_consistent`, `key_class`: on a class lying on two endpoint paths, the two position keys
  agree or are negatives of each other (tree-path convexity, by a forbidden-pattern argument).
* `selArc_congr`, `selArc_neg`: the arc form of the selection rule is invariant under such a change
  of key (reversal swaps the pair).
* `famU_unordered`: **for any two valid choices the families agree as unordered pairs.**
* `image_famU_eq`, `family_image_eq`: hence every symmetric pair value (e.g. `D(e, f)` or
  `c(δ(sub2 e f))`) has the same set of values; `family_inf_eq`: the minimum candidate cut is the
  same; `candVals_eq`, `output_eq_famU`: **Algorithm 1's output is unchanged** when `family` is
  replaced by `famU U`.

**(B) The machine.**
* `outP_iff_famU`: with *any* table `ub` coming from a valid choice `U` (only on classes that are
  nonempty), the machine's output test is membership in `famU U`.
* `listing_famU`, `selProg_famU`: `selProg` lists `famU U` injectively; with `family_inf_eq` its
  minimum candidate cut equals that of `family`.
* `uMin`: the choice "first end of the least-index sampled edge of `s`" is valid (`uMin_valid`);
  `ubLoop` is a verified machine loop that writes this table from the signature bits
  (`ubLoop_triple`), so no `Classical.choice` table has to be supplied.
-/

namespace ExactMinCut.Section05.FamilyChoice

open Finset Classical ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Section05 ExactMinCut.Section05.Selection

noncomputable section

/-! ### (A) Mathematics -/

section Math

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
variable (G : Multigraph V α) (T : RootedTree V) (samp : Finset α)

/-- A valid choice of a sampled edge per class: `U s` is the first end of some edge of `s`. -/
def ValidChoice (U : Finset α → V) : Prop :=
  ∀ s : Finset α, s.Nonempty → ∃ a ∈ s, U s = (G.ends a).1

/-- The candidate family built with the choice `U` (positions along the path of the chosen edge;
`pathPos` does not use its second argument). -/
def famU (U : Finset α → V) : Finset (T.TEdge × T.TEdge) :=
  univ.filter fun q => (sigma G T samp q.1).Nonempty ∧
    sigma G T samp q.2 = sigma G T samp q.1 ∧
    T.pathPos (U (sigma G T samp q.1)) (U (sigma G T samp q.1)) q.1 <
      T.pathPos (U (sigma G T samp q.1)) (U (sigma G T samp q.1)) q.2 ∧
    SelArc (cls G T samp (sigma G T samp q.1))
      (T.pathPos (U (sigma G T samp q.1)) (U (sigma G T samp q.1))) (treePathSystem G T).A q.1 q.2

variable {G T samp}

lemma mem_famU {U : Finset α → V} (g h : T.TEdge) :
    (g, h) ∈ famU G T samp U ↔ (sigma G T samp g).Nonempty ∧
      sigma G T samp h = sigma G T samp g ∧
      T.pathPos (U (sigma G T samp g)) (U (sigma G T samp g)) g <
        T.pathPos (U (sigma G T samp g)) (U (sigma G T samp g)) h ∧
      SelArc (cls G T samp (sigma G T samp g))
        (T.pathPos (U (sigma G T samp g)) (U (sigma G T samp g))) (treePathSystem G T).A g h := by
  simp only [famU, mem_filter, mem_univ, true_and]

variable (G T) in
/-- The choice made by `family` is valid. -/
lemma uOf_valid : ValidChoice G (uOf G T) :=
  fun _ hs => ⟨hs.choose, hs.choose_spec, uOf_pos G T hs⟩

variable (G T samp) in
/-- `family` is `famU` for its own choice. -/
theorem family_eq_famU : family G T samp = famU G T samp (uOf G T) := by
  ext ⟨g, h⟩
  rw [mem_family_iff, mem_famU]
  exact Iff.rfl

/-- **Side consistency.** If two tree edges lie on the endpoint paths of `u, w` and of `u', w'`,
then `u, u'` are on the same side of the first edge iff they are on the same side of the second. -/
lemma side_consistent {u w u' w' : V} {g₁ g₂ : T.TEdge}
    (h1 : T.OnPath u w g₁) (h2 : T.OnPath u w g₂) (h1' : T.OnPath u' w' g₁)
    (h2' : T.OnPath u' w' g₂) :
    ((T.Anc u g₁ ↔ T.Anc u' g₁) ↔ (T.Anc u g₂ ↔ T.Anc u' g₂)) := by
  unfold RootedTree.OnPath at h1 h2 h1' h2'
  by_cases hc : T.Anc (g₂ : V) g₁ ∨ T.Anc (g₁ : V) g₂
  · rcases hc with hc | hc
    · have F : ∀ x, T.Anc x g₂ → T.Anc x g₁ := fun x hx => T.anc_trans hx hc
      have f1 := F u; have f2 := F w; have f3 := F u'; have f4 := F w'
      tauto
    · have F : ∀ x, T.Anc x g₁ → T.Anc x g₂ := fun x hx => T.anc_trans hx hc
      have f1 := F u; have f2 := F w; have f3 := F u'; have f4 := F w'
      tauto
  · have F : ∀ x, T.Anc x g₁ → ¬T.Anc x g₂ := fun x a b => hc (T.anc_chain a b).symm
    have f1 := F u; have f2 := F w; have f3 := F u'; have f4 := F w'
    tauto

/-- **The keys of a class along two paths agree or are opposite.** -/
lemma key_class {C : Finset T.TEdge} {u w u' w' : V} (hC : ∀ g ∈ C, T.OnPath u w g)
    (hC' : ∀ g ∈ C, T.OnPath u' w' g) :
    (∀ g ∈ C, T.pathPos u' u' g = T.pathPos u u g) ∨
      (∀ g ∈ C, T.pathPos u' u' g = -T.pathPos u u g) := by
  by_cases hne : C.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    by_cases hs : (T.Anc u g₀ ↔ T.Anc u' g₀)
    · left
      intro g hg
      have e := (side_consistent (hC g₀ hg₀) (hC g hg) (hC' g₀ hg₀) (hC' g hg)).1 hs
      unfold RootedTree.pathPos
      split_ifs <;> first | rfl | (exfalso; tauto)
    · right
      intro g hg
      have e : ¬(T.Anc u g ↔ T.Anc u' g) := fun h =>
        hs ((side_consistent (hC g₀ hg₀) (hC g hg) (hC' g₀ hg₀) (hC' g hg)).2 h)
      unfold RootedTree.pathPos
      split_ifs <;> first | rfl | (exfalso; tauto) | simp
  · left
    intro g hg
    exact absurd ⟨g, hg⟩ hne

/-- The arc rule only sees the key on the class. -/
lemma selArc_congr {β : Type*} {C : Finset β} {key key' : β → ℤ} {A : β → ℝ} {g h : β}
    (hk : ∀ z ∈ C, key' z = key z) (hg : g ∈ C) (hh : h ∈ C) :
    SelArc C key' A g h ↔ SelArc C key A g h := by
  have H : ∀ a : ℝ,
      ((∀ z ∈ C, key' g < key' z → key' z < key' h → a < A z) ↔
        (∀ z ∈ C, key g < key z → key z < key h → a < A z)) ∧
      ((∀ z ∈ C, (key' z < key' g ∨ key' h < key' z) → a < A z) ↔
        (∀ z ∈ C, (key z < key g ∨ key h < key z) → a < A z)) := fun a =>
    ⟨forall₂_congr fun z hz => by rw [hk z hz, hk g hg, hk h hh],
      forall₂_congr fun z hz => by rw [hk z hz, hk g hg, hk h hh]⟩
  unfold SelArc
  rw [(H (A g)).1, (H (A g)).2, (H (A h)).1, (H (A h)).2]

/-- **Reversal** of the key swaps the pair. -/
lemma selArc_neg {β : Type*} {C : Finset β} {key : β → ℤ} {A : β → ℝ} {g h : β} :
    SelArc C (fun z => -key z) A g h ↔ SelArc C key A h g := by
  have H : ∀ a : ℝ,
      ((∀ z ∈ C, -key g < -key z → -key z < -key h → a < A z) ↔
        (∀ z ∈ C, key h < key z → key z < key g → a < A z)) ∧
      ((∀ z ∈ C, (-key z < -key g ∨ -key h < -key z) → a < A z) ↔
        (∀ z ∈ C, (key z < key h ∨ key g < key z) → a < A z)) := fun a =>
    ⟨forall₂_congr fun z _ =>
        ⟨fun H1 H2 H3 => H1 (by omega) (by omega), fun H1 H2 H3 => H1 (by omega) (by omega)⟩,
      forall₂_congr fun z _ => ⟨fun H1 H2 => H1 (by omega), fun H1 H2 => H1 (by omega)⟩⟩
  unfold SelArc
  rw [(H (A g)).1, (H (A g)).2, (H (A h)).1, (H (A h)).2]
  exact or_comm

/-- One direction of `famU_unordered`. -/
lemma famU_swap {U U' : Finset α → V} (hv : ValidChoice G U) (hv' : ValidChoice G U')
    {g h : T.TEdge} (hm : (g, h) ∈ famU G T samp U) :
    (g, h) ∈ famU G T samp U' ∨ (h, g) ∈ famU G T samp U' := by
  rw [mem_famU] at hm
  obtain ⟨hne, hhs, hlt, harc⟩ := hm
  obtain ⟨a, ha, hUa⟩ := hv _ hne
  obtain ⟨a', ha', hUa'⟩ := hv' _ hne
  have hC := cls_onPath G T samp ha
  have hC' := cls_onPath G T samp ha'
  rw [← hUa] at hC
  rw [← hUa'] at hC'
  have hg : g ∈ cls G T samp (sigma G T samp g) := (mem_cls G T samp).2 rfl
  have hh : h ∈ cls G T samp (sigma G T samp g) := (mem_cls G T samp).2 hhs
  rcases key_class hC hC' with hk | hk
  · left
    rw [mem_famU]
    refine ⟨hne, hhs, ?_, (selArc_congr hk hg hh).2 harc⟩
    rw [hk g hg, hk h hh]; exact hlt
  · right
    rw [mem_famU, hhs]
    refine ⟨hne, rfl, ?_, ?_⟩
    · rw [hk g hg, hk h hh]; exact neg_lt_neg hlt
    · exact (selArc_congr (key := fun z => -T.pathPos (U (sigma G T samp g))
        (U (sigma G T samp g)) z) hk hh hg).2 (selArc_neg.2 harc)

/-- **For any two valid choices the families agree as unordered pairs.** -/
theorem famU_unordered {U U' : Finset α → V} (hv : ValidChoice G U) (hv' : ValidChoice G U')
    (g h : T.TEdge) :
    ((g, h) ∈ famU G T samp U ∨ (h, g) ∈ famU G T samp U) ↔
      ((g, h) ∈ famU G T samp U' ∨ (h, g) ∈ famU G T samp U') := by
  constructor
  · rintro (hm | hm)
    · exact famU_swap hv hv' hm
    · exact (famU_swap hv hv' hm).symm
  · rintro (hm | hm)
    · exact famU_swap hv' hv hm
    · exact (famU_swap hv' hv hm).symm

lemma image_famU_sub {β : Type*} [DecidableEq β] (F : T.TEdge → T.TEdge → β)
    (hF : ∀ g h, F g h = F h g) {U U' : Finset α → V} (hv : ValidChoice G U)
    (hv' : ValidChoice G U') :
    (famU G T samp U).image (fun q => F q.1 q.2) ⊆
      (famU G T samp U').image (fun q => F q.1 q.2) := by
  intro b hb
  obtain ⟨⟨g, h⟩, hq, rfl⟩ := mem_image.1 hb
  rcases famU_swap hv hv' hq with h' | h'
  · exact mem_image.2 ⟨(g, h), h', rfl⟩
  · exact mem_image.2 ⟨(h, g), h', hF h g⟩

/-- **Every symmetric pair value has the same set of values for any valid choice.** -/
theorem image_famU_eq {β : Type*} [DecidableEq β] (F : T.TEdge → T.TEdge → β)
    (hF : ∀ g h, F g h = F h g) {U U' : Finset α → V} (hv : ValidChoice G U)
    (hv' : ValidChoice G U') :
    (famU G T samp U).image (fun q => F q.1 q.2) =
      (famU G T samp U').image (fun q => F q.1 q.2) :=
  Subset.antisymm (image_famU_sub F hF hv hv') (image_famU_sub F hF hv' hv)

/-- The same, comparing with `family`. -/
theorem family_image_eq {β : Type*} [DecidableEq β] (F : T.TEdge → T.TEdge → β)
    (hF : ∀ g h, F g h = F h g) {U : Finset α → V} (hv : ValidChoice G U) :
    (family G T samp).image (fun q => F q.1 q.2) =
      (famU G T samp U).image (fun q => F q.1 q.2) := by
  rw [family_eq_famU]
  exact image_famU_eq F hF (uOf_valid G T) hv

variable (T) in
lemma sub2_symm (e f : V) : T.sub2 e f = T.sub2 f e := by
  ext x; simp only [RootedTree.sub2, mem_filter, mem_univ, true_and]; tauto

variable (G T) in
/-- The pair value `D(e, f)` is symmetric. -/
lemma D_symm (g h : T.TEdge) : (treePathSystem G T).D g h = (treePathSystem G T).D h g := by
  rw [D_eq_cutCap, D_eq_cutCap, sub2_symm]

/-- **The minimum candidate cut does not depend on the choice.** -/
theorem family_inf_eq {U : Finset α → V} (hv : ValidChoice G U)
    (hne : (family G T samp).Nonempty) :
    ∃ hne' : (famU G T samp U).Nonempty,
      (family G T samp).inf' hne (fun q => G.cutCap (T.sub2 q.1 q.2)) =
        (famU G T samp U).inf' hne' (fun q => G.cutCap (T.sub2 q.1 q.2)) := by
  have e := family_image_eq (samp := samp) (fun (g h : T.TEdge) => G.cutCap (T.sub2 g h))
    (fun g h => by rw [sub2_symm]) hv
  have hne' : (famU G T samp U).Nonempty := by
    have := hne.image (fun q => G.cutCap (T.sub2 q.1 q.2))
    rw [e] at this
    exact Finset.image_nonempty.1 this
  refine ⟨hne', le_antisymm ?_ ?_⟩
  · refine le_inf' _ _ fun q hq => ?_
    have hb : G.cutCap (T.sub2 q.1 q.2) ∈
        (family G T samp).image (fun q => G.cutCap (T.sub2 q.1 q.2)) := by
      rw [e]; exact mem_image_of_mem _ hq
    obtain ⟨q', hq', he⟩ := mem_image.1 hb
    rw [← he]; exact inf'_le _ hq'
  · refine le_inf' _ _ fun q hq => ?_
    have hb : G.cutCap (T.sub2 q.1 q.2) ∈
        (famU G T samp U).image (fun q => G.cutCap (T.sub2 q.1 q.2)) := by
      rw [← e]; exact mem_image_of_mem _ hq
    obtain ⟨q', hq', he⟩ := mem_image.1 hb
    rw [← he]; exact inf'_le _ hq'

/-- **The values compared by Algorithm 1 do not depend on the choice.** -/
theorem candVals_eq {U : Finset α → V} (hv : ValidChoice G U) (μ : ℝ) :
    candVals G T μ samp =
      insert μ ((famU G T samp U).image fun q => (treePathSystem G T).D q.1 q.2) := by
  unfold candVals
  rw [family_image_eq (fun g h => (treePathSystem G T).D g h) (D_symm G T) hv]

/-- **Algorithm 1's output is unchanged** when `family` is replaced by `famU U` for any valid
choice `U` (which may depend on the sample). -/
theorem output_eq_famU (hT : (univ : Finset T.TEdge).Nonempty) (ω : α → ℕ → Bool)
    (U : Finset α → Finset α → V) (hv : ∀ samp, ValidChoice G (U samp)) :
    output G T hT ω =
      if ω ∈ (treePathSystem G T).capAbort (retained G T hT) (Fintype.card V) then
        retained G T hT
      else (insert (retained G T hT) ((famU G T (sampleSet G T (retained G T hT) ω)
        (U (sampleSet G T (retained G T hT) ω))).image
          fun q => (treePathSystem G T).D q.1 q.2)).min' (insert_nonempty _ _) := by
  unfold output
  split_ifs
  · rfl
  · simp only [candVals_eq (hv (sampleSet G T (retained G T hT) ω))]

/-- **A listing of `famU U` has the same minimum candidate cut as `family`.** -/
theorem listing_inf_eq {U : Finset α → V} (hv : ValidChoice G U) {k : ℕ}
    (q : Fin k → T.TEdge × T.TEdge) (hq : ∀ x, x ∈ famU G T samp U ↔ ∃ j, q j = x)
    (hne : (family G T samp).Nonempty) :
    ∃ hk : (univ : Finset (Fin k)).Nonempty,
      univ.inf' hk (fun j => G.cutCap (T.sub2 (q j).1 (q j).2)) =
        (family G T samp).inf' hne (fun q => G.cutCap (T.sub2 q.1 q.2)) := by
  obtain ⟨hne', he⟩ := family_inf_eq hv hne
  have ⟨x, hx⟩ := hne'
  obtain ⟨j₀, -⟩ := (hq x).1 hx
  refine ⟨⟨j₀, mem_univ _⟩, ?_⟩
  rw [he]
  refine le_antisymm ?_ ?_
  · refine le_inf' _ _ fun y hy => ?_
    obtain ⟨j, rfl⟩ := (hq y).1 hy
    exact inf'_le _ (mem_univ j)
  · refine le_inf' _ _ fun j _ => ?_
    have hmem : q j ∈ famU G T samp U := (hq (q j)).2 ⟨j, rfl⟩
    exact inf'_le _ hmem

end Math

/-! ### (B) The machine with any valid table -/

section Machine

open Pipeline

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {samp : Finset (Fin m)}
variable {ub : Fin n → Fin n} {dv : Fin n → ℕ} {Ar : Fin n → ℝ} {L : Addr}
variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {U : Finset (Fin m) → Fin n}

variable (G T samp ub) in
/-- The table `ub` holds the choice `U` on every tree edge with a nonempty class. -/
def UbOf (U : Finset (Fin m) → Fin n) : Prop :=
  ∀ v (hv : v ≠ T.root), (sigma G T samp ⟨v, hv⟩).Nonempty → ub v = U (sigma G T samp ⟨v, hv⟩)

/-- **The machine's output test is membership in the candidate family.** -/
theorem outP_iff_famU (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hub : UbOf G T samp ub U)
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) (g h : Fin n) :
    OutP G T samp ub dv Ar g h ↔
      ∃ (hg : g ≠ T.root) (hh : h ≠ T.root), ((⟨g, hg⟩, ⟨h, hh⟩) : T.TEdge × T.TEdge) ∈
        famU G T samp U := by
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
  have hPL : ∀ {x y : Fin n} (hg : g ≠ T.root) (hne : (sigma G T samp ⟨g, hg⟩).Nonempty)
      (hx : x ≠ T.root) (hy : y ≠ T.root),
      sigma G T samp ⟨x, hx⟩ = sigma G T samp ⟨g, hg⟩ →
      sigma G T samp ⟨y, hy⟩ = sigma G T samp ⟨g, hg⟩ →
      (PLp T ub dv x y ↔
        T.pathPos (U (sigma G T samp ⟨g, hg⟩)) (U (sigma G T samp ⟨g, hg⟩)) ⟨x, hx⟩ <
        T.pathPos (U (sigma G T samp ⟨g, hg⟩)) (U (sigma G T samp ⟨g, hg⟩))
          ⟨y, hy⟩) := by
    intro x y hg hne hx hy hxs hys
    unfold PLp
    rw [hub x hx (by rw [hxs]; exact hne), hub y hy (by rw [hys]; exact hne), hxs, hys]
    exact PL_iff hd hx hy
  constructor
  · rintro ⟨⟨hgh, hlt⟩, hsel⟩
    have hg : g ≠ T.root := hgh.2.1
    obtain ⟨hh, hne, hhs⟩ := (hEP hg).1 hgh
    refine ⟨hg, hh, (mem_famU (U := U) _ _).2 ⟨hne, hhs, ?_, ?_⟩⟩
    · exact (hPL hg hne hg hh rfl hhs).1 hlt
    · -- the arc conditions
      set key := T.pathPos (U (sigma G T samp ⟨g, hg⟩)) (U (sigma G T samp ⟨g, hg⟩))
      have hIn : ∀ (b : ℝ), (∀ z, ¬CIn G T samp ub dv g h z ∨ b < Ar z) →
          ∀ z ∈ cls G T samp (sigma G T samp ⟨g, hg⟩), key ⟨g, hg⟩ < key z →
            key z < key ⟨h, hh⟩ → b < (treePathSystem G T).A z := by
        intro b hb z hz h1 h2
        have hzs := (mem_cls G T samp).1 hz
        rcases hb z.1 with hb | hb
        · exfalso; apply hb
          refine ⟨(hEP hg).2 ⟨z.2, hne, hzs⟩, (hPL hg hne hg z.2 rfl hzs).2 h1,
            (hPL hg hne z.2 hh hzs hhs).2 h2⟩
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
          · exact Or.inl ((hPL hg hne z.2 hg hzs rfl).2 h1)
          · exact Or.inr ((hPL hg hne hh z.2 hhs hzs).2 h1)
        · rwa [hA z.1 z.2] at hb
      unfold SelArc
      rw [← hA g hg, ← hA h hh]
      rcases hsel with ⟨hc, hb | hb⟩ | ⟨hc, hb | hb⟩
      · exact Or.inl ⟨hc, Or.inl (hIn _ hb)⟩
      · exact Or.inl ⟨hc, Or.inr (hOut _ hb)⟩
      · exact Or.inr ⟨hc, Or.inl (hIn _ hb)⟩
      · exact Or.inr ⟨hc, Or.inr (hOut _ hb)⟩
  · rintro ⟨hg, hh, hmem⟩
    obtain ⟨hne, hhs, hlt, harc⟩ := (mem_famU (U := U) _ _).1 hmem
    have hgh : EP G T samp g h := (hEP hg).2 ⟨hh, hne, hhs⟩
    refine ⟨⟨hgh, (hPL hg hne hg hh rfl hhs).2 hlt⟩, ?_⟩
    set key := T.pathPos (U (sigma G T samp ⟨g, hg⟩)) (U (sigma G T samp ⟨g, hg⟩))
    have hIn : ∀ (b : ℝ), (∀ z ∈ cls G T samp (sigma G T samp ⟨g, hg⟩), key ⟨g, hg⟩ < key z →
          key z < key ⟨h, hh⟩ → b < (treePathSystem G T).A z) →
        ∀ z, ¬CIn G T samp ub dv g h z ∨ b < Ar z := by
      intro b hb z
      by_cases hc : CIn G T samp ub dv g h z
      · obtain ⟨hz, h1, h2⟩ := hc
        obtain ⟨hzr, -, hzs⟩ := (hEP hg).1 hz
        right
        rw [hA z hzr]
        exact hb ⟨z, hzr⟩ ((mem_cls G T samp).2 hzs) ((hPL hg hne hg hzr rfl hzs).1 h1)
          ((hPL hg hne hzr hh hzs hhs).1 h2)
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
        · exact Or.inl ((hPL hg hne hzr hg hzs rfl).1 h1)
        · exact Or.inr ((hPL hg hne hh hzr hhs hzs).1 h1)
      · exact Or.inl hc
    unfold SelArc at harc
    unfold SelP
    rw [hA g hg, hA h hh]
    rcases harc with ⟨hc, hb | hb⟩ | ⟨hc, hb | hb⟩
    · exact Or.inl ⟨hc, Or.inl (hIn _ hb)⟩
    · exact Or.inl ⟨hc, Or.inr (hOut _ hb)⟩
    · exact Or.inr ⟨hc, Or.inl (hIn _ hb)⟩
    · exact Or.inr ⟨hc, Or.inr (hOut _ hb)⟩


/-- The output pair of a flattened index that passes the test. -/
def pairOfU (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hub : UbOf G T samp ub U)
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) (t : ℕ)
    (h : OutQ G T samp ub dv Ar t) : T.TEdge × T.TEdge :=
  (⟨⟨t / n, h.1.1⟩, ((outP_iff_famU d0 hd hub hA _ _).1 h.2).fst⟩,
    ⟨⟨t % n, h.1.2⟩, ((outP_iff_famU d0 hd hub hA _ _).1 h.2).snd.fst⟩)

lemma pairOfU_mem (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hub : UbOf G T samp ub U)
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) (t : ℕ)
    (h : OutQ G T samp ub dv Ar t) : pairOfU d0 hd hub hA t h ∈ famU G T samp U :=
  ((outP_iff_famU d0 hd hub hA _ _).1 h.2).snd.snd

/-- **The listing.** At the end of the program, the output region holds an injective listing of
`famU G T samp U`, and register `10` holds its length. -/
theorem listing_famU (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hub : UbOf G T samp ub U)
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) {s : State}
    (h : I4 G T samp ub dv Ar L 0 s) :
    ∃ (k : ℕ) (q : Fin k → T.TEdge × T.TEdge), Function.Injective q ∧
      (∀ x, x ∈ famU G T samp U ↔ ∃ j, q j = x) ∧ s.regs 10 = k ∧
      ∀ j : Fin k, s.mem (L.OB + 2 * j) = (q j).1.1 ∧ s.mem (L.OB + 2 * j + 1) = (q j).2.1 := by
  obtain ⟨-, -, -, -, -, -, h10, hout⟩ := h
  rw [Nat.sub_zero] at h10 hout
  set Lst := outL G T samp ub dv Ar (n * n) with hLst
  have hnd : Lst.Nodup := (List.nodup_range).filter _
  have hmemQ : ∀ (j : ℕ) (hj : j < Lst.length), OutQ G T samp ub dv Ar Lst[j] :=
    fun j hj => (mem_outL.1 (List.getElem_mem hj)).2
  let q : Fin Lst.length → T.TEdge × T.TEdge :=
    fun j => pairOfU d0 hd hub hA (Lst[(j : ℕ)]'j.2) (hmemQ j j.2)
  have hn0 : ∀ t, t < n * n → 0 < n := by
    intro t ht; rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at ht
    · exact h0
  refine ⟨Lst.length, q, ?_, ?_, h10, fun j => ?_⟩
  · -- injectivity
    intro j1 j2 hq
    have e1 := congrArg (fun x => ((x.1 : Fin n) : ℕ)) hq
    have e2 := congrArg (fun x => ((x.2 : Fin n) : ℕ)) hq
    simp only [q, pairOfU] at e1 e2
    have : Lst[(j1 : ℕ)] = Lst[(j2 : ℕ)] := by
      rw [← Nat.div_add_mod Lst[(j1 : ℕ)] n, ← Nat.div_add_mod Lst[(j2 : ℕ)] n, e1, e2]
    exact Fin.ext ((hnd.getElem_inj_iff).1 this)
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨g, hg⟩, ⟨hh, hhr⟩⟩ := x
      have hO : OutP G T samp ub dv Ar g hh := (outP_iff_famU d0 hd hub hA g hh).2 ⟨hg, hhr, hx⟩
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
      simp only [q, pairOfU]
      ext
      · dsimp only; rw [hjt', htd]
      · dsimp only; rw [hjt', htm]
    · rintro ⟨j, rfl⟩
      exact pairOfU_mem d0 hd hub hA _ _
  · obtain ⟨o1, o2⟩ := hout j j.2
    rw [List.getD_eq_getElem _ _ j.2] at o1 o2
    exact ⟨o1, o2⟩


/-- **Main theorem.** From the input (`Inp`, with the depths, the chosen endpoints `ub` of the
classes and the capacities `A` in memory), the program halts with an **injective listing of the
candidate family** `famU G T samp U` in the output region `OB + 2j, OB + 2j + 1` (the format of
`Pipeline.Inp`), its length in register `10`, at cost `≤ selCost n m = O(n²·m + n³)`. -/
theorem selProg_famU (hl : Lay n m L w) (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hub : UbOf G T samp ub U)
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩) :
    Triple w p ω (Inp G T samp ub dv Ar L) selProg
      (fun o s => o = .normal ∧ ∃ (k : ℕ) (q : Fin k → T.TEdge × T.TEdge),
        Function.Injective q ∧ (∀ x, x ∈ famU G T samp U ↔ ∃ j, q j = x) ∧ s.regs 10 = k ∧
        ∀ j : Fin k, s.mem (L.OB + 2 * j) = (q j).1.1 ∧ s.mem (L.OB + 2 * j + 1) = (q j).2.1)
      (selCost n m) :=
  X_of fun st hst => triple_conseq (selProg_triple hl st hst) (fun _ h => h)
    (fun _ _ ⟨ho, h4⟩ => ⟨ho, listing_famU d0 hd hub hA h4⟩) le_rfl


end Machine

/-! ### (C) Computing a valid table on the machine: the least-index sampled edge -/

section MinChoice

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
variable (G : Multigraph V (Fin m)) (T : RootedTree V)

/-- The choice "first end of the least-index sampled edge of `s`" (the root for `s = ∅`). -/
def uMin (s : Finset (Fin m)) : V := if hs : s.Nonempty then (G.ends (s.min' hs)).1 else T.root

/-- The least-index choice is valid. -/
lemma uMin_valid : ValidChoice G (uMin G T) :=
  fun s hs => ⟨s.min' hs, min'_mem s hs, by simp [uMin, hs]⟩

end MinChoice

section UbLoop

open Pipeline

variable {n m : ℕ} {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The sampled edges `a` of row `v` of a bit table `sb` with flattened index `≥ k`. -/
def setAbove (sb : Fin n → Fin m → ℕ) (k : ℕ) (v : Fin n) : Finset (Fin m) :=
  univ.filter fun a => k ≤ (v : ℕ) * m + a ∧ sb v a ≠ 0

variable (G : Multigraph (Fin n) (Fin m)) in
/-- The table after processing all flattened indices `≥ k`. -/
def cur (sb : Fin n → Fin m → ℕ) (ub₀ : Fin n → Fin n) (k : ℕ) (v : Fin n) : Fin n :=
  if h : (setAbove sb k v).Nonempty then (G.ends ((setAbove sb k v).min' h)).1 else ub₀ v

lemma divmod_eq {v a : ℕ} (ha : a < m) : (v * m + a) / m = v ∧ (v * m + a) % m = a := by
  have hm : 0 < m := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt ha, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

lemma setAbove_succ {sb : Fin n → Fin m → ℕ} {k : ℕ} {v : Fin n}
    (hv : ∀ a : Fin m, (v : ℕ) * m + a = k → sb v a = 0) :
    setAbove sb k v = setAbove sb (k + 1) v := by
  ext a
  simp only [setAbove, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hc
    exact h2 (hv a (by omega))
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma cur_succ {G : Multigraph (Fin n) (Fin m)} {sb : Fin n → Fin m → ℕ} {ub₀ : Fin n → Fin n}
    {k : ℕ} {v : Fin n} (hv : ∀ a : Fin m, (v : ℕ) * m + a = k → sb v a = 0) :
    cur G sb ub₀ k v = cur G sb ub₀ (k + 1) v := by
  unfold cur
  rw [setAbove_succ hv]

lemma cur_at {G : Multigraph (Fin n) (Fin m)} {sb : Fin n → Fin m → ℕ} {ub₀ : Fin n → Fin n}
    {k : ℕ} {v₀ : Fin n} {a₀ : Fin m} (hk : (v₀ : ℕ) * m + a₀ = k) (hb : sb v₀ a₀ ≠ 0) :
    cur G sb ub₀ k v₀ = (G.ends a₀).1 := by
  have hmem : a₀ ∈ setAbove sb k v₀ := by
    simp only [setAbove, mem_filter, mem_univ, true_and]; exact ⟨by omega, hb⟩
  have hne : (setAbove sb k v₀).Nonempty := ⟨a₀, hmem⟩
  have hmin : (setAbove sb k v₀).min' hne = a₀ := by
    refine le_antisymm (min'_le _ _ hmem) (le_min' _ _ _ fun a ha => ?_)
    simp only [setAbove, mem_filter, mem_univ, true_and] at ha
    exact Fin.le_iff_val_le_val.2 (by omega)
  unfold cur
  rw [dite_eq_left hne, hmin]

lemma cur_top {G : Multigraph (Fin n) (Fin m)} {sb : Fin n → Fin m → ℕ} {ub₀ : Fin n → Fin n}
    (v : Fin n) : cur G sb ub₀ (n * m) v = ub₀ v := by
  have : ¬(setAbove sb (n * m) v).Nonempty := by
    rintro ⟨a, ha⟩
    simp only [setAbove, mem_filter, mem_univ, true_and] at ha
    have := vm_lt v a; omega
  unfold cur
  rw [dite_eq_right this]

/-- The table loop: for `t = n·m − 1, …, 0` (with `v = t / m`, `a = t mod m`), if the bit
`S[t]` is set, write the first end of edge `a` into `UB + v`. Processing in decreasing `t`, the
last write to row `v` is by its least-index set bit. Registers: `20 = n`, `21 = m`, `22 = S0`,
`24 = EB`, `27 = UB` (as in `Selection.Inp`); register `1` is the counter. -/
def ubBody : Stmt :=
  .seq (.assign 1 (.bin .sub (.reg 1) (.const 1)))
    (.cond (ld (.reg 22) (.reg 1))
      (.store (.bin .add (.reg 27) (.bin .div (.reg 1) (.reg 21)))
        (ld (.reg 24) (.bin .add (.bin .mod (.reg 1) (.reg 21)) (.bin .mod (.reg 1) (.reg 21)))))
      .nop)

/-- The whole table loop. -/
def ubLoop : Stmt :=
  .seq (.assign 1 (.bin .mul (.reg 20) (.reg 21))) (.loop (.bin .lt (.const 0) (.reg 1)) ubBody)

/-- Input of the table loop. -/
structure UbIn (G : Multigraph (Fin n) (Fin m)) (sb : Fin n → Fin m → ℕ) (ub₀ : Fin n → Fin n)
    (S0 EB UB w : ℕ) (st0 : State) : Prop where
  r20 : st0.regs 20 = n
  r21 : st0.regs 21 = m
  r22 : st0.regs 22 = S0
  r24 : st0.regs 24 = EB
  r27 : st0.regs 27 = UB
  tab : ∀ (v : Fin n) (a : Fin m), st0.mem (S0 + ((v : ℕ) * m + a)) = sb v a
  ends : ∀ a : Fin m, st0.mem (EB + 2 * a) = (G.ends a).1
  ub0 : ∀ v : Fin n, st0.mem (UB + v) = ub₀ v
  dS : S0 + n * m ≤ UB ∨ UB + n ≤ S0
  dE : EB + 2 * m ≤ UB ∨ UB + n ≤ EB
  hS : S0 + n * m < 2 ^ w
  hE : EB + 2 * m < 2 ^ w
  hU : UB + n < 2 ^ w
  h1 : 1 < 2 ^ w

variable (G : Multigraph (Fin n) (Fin m)) in
/-- The loop invariant with `k` indices remaining. -/
def UI (sb : Fin n → Fin m → ℕ) (ub₀ : Fin n → Fin n) (UB : ℕ) (st0 : State) (k : ℕ)
    (s : State) : Prop :=
  k ≤ n * m ∧ s.regs 1 = k ∧ (∀ i, i ≠ 1 → s.regs i = st0.regs i) ∧ s.rmem = st0.rmem ∧
    (∀ x, (x < UB ∨ UB + n ≤ x) → s.mem x = st0.mem x) ∧
    ∀ v : Fin n, s.mem (UB + v) = cur G sb ub₀ k v

theorem ubBody_triple {G : Multigraph (Fin n) (Fin m)} {sb : Fin n → Fin m → ℕ}
    {ub₀ : Fin n → Fin n} {S0 EB UB : ℕ} {st0 : State} (hin : UbIn G sb ub₀ S0 EB UB w st0)
    (k : ℕ) :
    Triple w p ω (UI G sb ub₀ UB st0 (k + 1)) ubBody
      (fun o s => o = .normal ∧ UI G sb ub₀ UB st0 k s) 30 := by
  have hw1 := hin.h1
  apply X_of
  rintro s ⟨hk, h1, hr, hrm, hm, hu⟩
  have hkm : k < n * m := by omega
  obtain ⟨hvn, ham⟩ := divmod_fin hkm
  have hm0 : 0 < m := by omega
  set v₀ : Fin n := ⟨k / m, hvn⟩ with hv₀
  set a₀ : Fin m := ⟨k % m, ham⟩ with ha₀
  have hk0 : (v₀ : ℕ) * m + a₀ = k := by
    simp only [hv₀, ha₀]; rw [Nat.mul_comm]; exact Nat.div_add_mod k m
  have huniq : ∀ (v : Fin n) (a : Fin m), (v : ℕ) * m + a = k → v = v₀ ∧ a = a₀ := by
    intro v a hva
    obtain ⟨d1, d2⟩ := divmod_eq (v := (v : ℕ)) a.2
    rw [hva] at d1 d2
    exact ⟨Fin.ext (by simp only [hv₀]; omega), Fin.ext (by simp only [ha₀]; omega)⟩
  have r22 : s.regs 22 = S0 := by rw [hr 22 (by norm_num), hin.r22]
  have r21 : s.regs 21 = m := by rw [hr 21 (by norm_num), hin.r21]
  have r24 : s.regs 24 = EB := by rw [hr 24 (by norm_num), hin.r24]
  have r27 : s.regs 27 = UB := by rw [hr 27 (by norm_num), hin.r27]
  have hS := hin.hS; have hE := hin.hE; have hU := hin.hU; have dS := hin.dS; have dE := hin.dE
  have e1 : (Expr.bin .sub (.reg 1) (.const 1)).eval w s = some k := by
    rw [ev_sub (ev_reg 1) (ev_const hw1) (by rw [h1]; omega), h1]; simp
  set s1 : State := { s with regs := Function.update s.regs 1 k } with hs1
  have s1r : ∀ i, i ≠ 1 → s1.regs i = s.regs i := fun i hi => by
    simp only [hs1]; rw [Function.update_of_ne hi]
  have s1r1 : s1.regs 1 = k := by simp [hs1]
  have s1m : s1.mem = s.mem := rfl
  have hbit : (ld (.reg 22) (.reg 1)).eval w s1 = some (sb v₀ a₀) := by
    rw [ev_ld (ev_reg 22) (ev_reg 1) (by rw [s1r 22 (by norm_num), r22, s1r1]; omega),
      s1r 22 (by norm_num), r22, s1r1, s1m, hm _ (by omega), ← hk0]
    exact congrArg some (hin.tab v₀ a₀)
  by_cases hb : sb v₀ a₀ = 0
  · -- no write
    refine X_fin (X_seq (X_assign e1) (X_condF (hb ▸ hbit) X_nop)) ?_ (by simp [Expr.size, ld])
    refine ⟨rfl, by omega, s1r1, fun i hi => by rw [s1r i hi, hr i hi], hrm, fun x hx => hm x hx,
      fun v => ?_⟩
    rw [s1m, hu v]
    refine congrArg Fin.val (cur_succ fun a hva => ?_).symm
    obtain ⟨rfl, rfl⟩ := huniq v a hva
    exact hb
  · -- write the first end of `a₀` into row `v₀`
    have hA : (Expr.bin .add (.reg 27) (.bin .div (.reg 1) (.reg 21))).eval w s1 =
        some (UB + k / m) := by
      rw [ev_add (ev_reg 27) (ev_div (ev_reg 1) (ev_reg 21) (by rw [s1r1]; omega))
        (by rw [s1r 27 (by norm_num), r27, s1r1, s1r 21 (by norm_num), r21]; omega),
        s1r 27 (by norm_num), r27, s1r1, s1r 21 (by norm_num), r21]
    have hV : (ld (.reg 24) (.bin .add (.bin .mod (.reg 1) (.reg 21))
        (.bin .mod (.reg 1) (.reg 21)))).eval w s1 = some ((G.ends a₀).1 : ℕ) := by
      have em : (Expr.bin .mod (.reg 1) (.reg 21)).eval w s1 = some (k % m) := by
        rw [ev_mod (ev_reg 1) (ev_reg 21) (by rw [s1r 21 (by norm_num), r21]; exact hm0)
          (by rw [s1r 21 (by norm_num), r21]; omega), s1r1, s1r 21 (by norm_num), r21]
      rw [ev_ld (ev_reg 24) (ev_add em em (by omega))
        (by rw [s1r 24 (by norm_num), r24]; omega), s1r 24 (by norm_num), r24, s1m,
        hm _ (by omega)]
      have : EB + (k % m + k % m) = EB + 2 * (a₀ : ℕ) := by simp only [ha₀]; ring
      rw [this, hin.ends a₀]
    refine X_fin (X_seq (X_assign e1) (X_condT hbit hb (X_store hA hV))) ?_
      (by simp [Expr.size, ld])
    have hkv : k / m = (v₀ : ℕ) := rfl
    refine ⟨rfl, by omega, by simp, fun i hi => ?_, hrm, fun x hx => ?_,
      fun v => ?_⟩
    · show s1.regs i = st0.regs i
      rw [s1r i hi, hr i hi]
    · show Function.update s1.mem (UB + k / m) _ x = st0.mem x
      rw [Function.update_of_ne (by omega), s1m, hm x hx]
    · show Function.update s1.mem (UB + k / m) _ (UB + v) = _
      by_cases hvv : v = v₀
      · subst hvv
        rw [hkv, Function.update_self, cur_at hk0 hb]
      · have hne : UB + (v : ℕ) ≠ UB + k / m := by
          rw [hkv]; intro h; exact hvv (Fin.ext (by omega))
        rw [Function.update_of_ne hne, s1m, hu v]
        refine congrArg Fin.val (cur_succ fun a hva => ?_).symm
        exact absurd (huniq v a hva).1 hvv

/-- **The table loop** writes, into row `v`, the first end of the least-index edge `a` with a set
bit `sb v a` (and keeps the old entry if there is none); cost `≤ 34·n·m + 9`. -/
theorem ubLoop_triple {G : Multigraph (Fin n) (Fin m)} {sb : Fin n → Fin m → ℕ}
    {ub₀ : Fin n → Fin n} {S0 EB UB : ℕ} {st0 : State} (hin : UbIn G sb ub₀ S0 EB UB w st0) :
    Triple w p ω (· = st0) ubLoop (fun o s => o = .normal ∧ UI G sb ub₀ UB st0 0 s)
      (n * m * 34 + 9) := by
  have hw1 := hin.h1
  have hS := hin.hS
  have hnm : n * m < 2 ^ w := by omega
  have hg : ∀ (k : ℕ) (s : State), UI G sb ub₀ UB st0 k s →
      (Expr.bin .lt (.const 0) (.reg 1)).eval w s = some (ind (0 < k)) := by
    intro k s hs
    rw [ev_ltI (ev_const (by omega)) (ev_reg 1) hw1, hs.2.1]
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := UI G sb ub₀ UB st0)
    (e := .bin .lt (.const 0) (.reg 1)) (b := 30)
    (fun k s hs => ⟨1, by rw [hg _ s hs, ind_one.2 (by omega)], one_ne_zero⟩)
    (fun s hs => by rw [hg _ s hs]; simp [ind])
    (ubBody_triple hin) (n * m)
  have e0 : (Expr.bin .mul (.reg 20) (.reg 21)).eval w st0 = some (n * m) := by
    rw [ev_mul (ev_reg 20) (ev_reg 21) (by rw [hin.r20, hin.r21]; exact hnm), hin.r20, hin.r21]
  refine triple_conseq (triple_seq (M := UI G sb ub₀ UB st0 (n * m))
    (triple_conseq (X_assign (p := p) (ω := ω) (r := 1) e0) (fun _ h => h)
      (fun o s ⟨ho, hs⟩ => ⟨ho, ?_⟩) le_rfl) hloop) (fun _ h => h) (fun _ _ h => h) ?_
  · subst hs
    refine ⟨le_rfl, by simp, fun i hi => by simp [hi], rfl, fun x _ => rfl, fun v => ?_⟩
    rw [cur_top, hin.ub0]
  · simp only [Expr.size]; nlinarith

end UbLoop

/-! ### (D) The whole computation: no `Classical.choice` table needed -/

section Whole

open Pipeline

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {samp : Finset (Fin m)}
variable {dv : Fin n → ℕ} {Ar : Fin n → ℝ} {L : Addr}
variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- With the signature bits, the computed table at a nonempty class is the least-index choice. -/
lemma cur_sbit (ub₀ : Fin n → Fin n) :
    UbOf G T samp (cur G (sbit G T samp) ub₀ 0) (uMin G T) := by
  intro v hv hne
  have e : setAbove (sbit G T samp) 0 v = sigma G T samp ⟨v, hv⟩ := by
    ext a
    simp only [setAbove, mem_filter, mem_univ, true_and, sbit_eq G T samp hv]
    by_cases ha : a ∈ sigma G T samp ⟨v, hv⟩ <;> simp [ha]
  have h1 : (setAbove (sbit G T samp) 0 v).Nonempty := by rw [e]; exact hne
  have hmin : (setAbove (sbit G T samp) 0 v).min' h1 = (sigma G T samp ⟨v, hv⟩).min' hne :=
    le_antisymm (min'_le _ _ (by rw [e]; exact min'_mem _ _))
      (min'_le _ _ (by rw [← e]; exact min'_mem _ _))
  unfold cur uMin
  rw [dite_eq_left h1, dite_eq_left hne, hmin]

/-- **Main theorem (no chosen table).** Starting from `Selection.Inp` with *any* table `ub₀`,
the program `selProg; ubLoop; selProg` computes the least-index table itself and halts with an
injective listing of `famU G T samp (uMin G T)` — the candidate family for a valid choice, which
by `listing_inf_eq` has the same minimum candidate cut as `family G T samp`. The table region
`[UB, UB + n)` must be disjoint from the other input regions. -/
theorem selTwice_famU (hl : Lay n m L w) (d0 : ℕ) (hd : ∀ v, dv v + d0 = T.depth v)
    (hA : ∀ v (hv : v ≠ T.root), Ar v = (treePathSystem G T).A ⟨v, hv⟩)
    (dP : L.PB + n ≤ L.UB ∨ L.UB + n ≤ L.PB) (dE : L.EB + 2 * m ≤ L.UB ∨ L.UB + n ≤ L.EB)
    (dS : L.SB + m ≤ L.UB ∨ L.UB + n ≤ L.SB) (dD : L.DB + n ≤ L.UB ∨ L.UB + n ≤ L.DB)
    (ub₀ : Fin n → Fin n) :
    Triple w p ω (Inp G T samp ub₀ dv Ar L) (.seq selProg (.seq ubLoop selProg))
      (fun o s => o = .normal ∧ ∃ (k : ℕ) (q : Fin k → T.TEdge × T.TEdge),
        Function.Injective q ∧ (∀ x, x ∈ famU G T samp (uMin G T) ↔ ∃ j, q j = x) ∧
        s.regs 10 = k ∧
        ∀ j : Fin k, s.mem (L.OB + 2 * j) = (q j).1.1 ∧ s.mem (L.OB + 2 * j + 1) = (q j).2.1)
      (selCost n m + (n * m * 34 + 9 + selCost n m + 1) + 1) := by
  have hw := hl.hw; have pb := hl.pb; have eb := hl.eb; have sb := hl.sb; have db := hl.db
  have ubb := hl.ub; have s0 := hl.s0; have an := hl.an; have e0 := hl.e0
  refine triple_seq (X_of fun st hst => selProg_triple hl st hst) (X_of fun s hs => ?_)
  obtain ⟨-, -, hI, hT1, -⟩ := hs
  have hI' := hI
  obtain ⟨⟨h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩, hP, hE, hS, hD, hU, hAr⟩ :=
    hI'
  have hin : UbIn G (sbit G T samp) ub₀ L.S0 L.EB L.UB w s :=
    { r20 := h20, r21 := h21, r22 := h22, r24 := h24, r27 := h27, tab := hT1,
      ends := fun a => (hE a).1, ub0 := hU, dS := Or.inr ubb, dE := dE,
      hS := by omega, hE := by omega, hU := by omega, h1 := by omega }
  refine triple_seq (ubLoop_triple hin) (triple_conseq (selProg_famU hl d0 hd (cur_sbit ub₀) hA)
    (fun s' hs' => ?_) (fun _ _ h => h) le_rfl)
  obtain ⟨-, -, hr, hrm, hm, hu⟩ := hs'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun v => ?_, fun a => ⟨?_, ?_⟩,
    fun a => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
  all_goals first
    | rwa [hr _ (by norm_num)]
    | (rw [hm _ (by have := v.2; omega)]; first | exact hP v | exact hD v)
    | (rw [hm _ (by have := a.2; omega)]; first | exact (hE a).1 | exact (hE a).2 | exact hS a)
    | (rw [hrm]; exact hAr v)
    | exact hu v

end Whole

end

end ExactMinCut.Section05.FamilyChoice

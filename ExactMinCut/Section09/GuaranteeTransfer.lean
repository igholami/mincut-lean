import Mathlib
import ExactMinCut.Section09.Theorem_9_9_Slot
import ExactMinCut.Section09.SlotTarget
import ExactMinCut.Section08.Definition_8_1
import ExactMinCut.Section08.Lemma_8_5

/-!
# Theorem 9.9: transfer of the predecessor's guarantee from a good index

Paper reference: §9.6, proof of Theorem 9.9: "Conditional on an outer history and a useful index,
the fresh predecessor succeeds with probability at least `p`." The predecessor runs on the quotient
`H = G/F` of the selected prefix forest `F` of index `I`; the output tree is `F ∪ T'` for the
predecessor's tree `T'` (Lemma 8.5, validity). Contraction does not lower the minimum cut (10),
and an edge of `G` whose endpoints `F` already joins is a loop of `H`, hence in no spanning tree of
`H`. So only the residual (separated) target / marked edges can enter `T'`.

**Deterministic transfer** (any forest `F`, any contraction `π` onto its components, any tree law
`L` of `H` with common guarantee `p ≤ 1`, Definition 8.1):
* `cut_transfer`: for a minimum cut `C` of `G`, if `F` has no edge of `δC`, or `≤ 1` edge and the
  separated part of `δC` has capacity `≤ .74λ`, or `≤ 2` edges and that part has capacity
  `≤ .49λ`, then `p ≤ P_L[|(F ∪ T) ∩ δC| ≤ 2]`;
* `marked49_transfer`: if `c(B) ≤ .49λ` and `F ∩ B = ∅` then `p ≤ P_L[(F ∪ T) ∩ B = ∅]`;
* `marked74_transfer`: if `c(B) ≤ .74λ` and either `F ∩ B = ∅`, or `|F ∩ B| ≤ 1` and the separated
  part of `B` has capacity `≤ .49λ`, then `p ≤ P_L[|(F ∪ T) ∩ B| ≤ 1]`;
* `liftLaw`: `F ∪ T` is almost surely a spanning tree of `G` (the output law is a `TreeLaw G`), and
  `liftLaw_real` expresses its probabilities through `L`.
The degenerate quotient with one vertex is handled (its only spanning tree is `∅`).

**Slot instantiation.** For a history `h` with selected boundary `b₀ h`, the prefix forest of
index `i` is `forest G i (evsOf S (h.take ((b₀ h + 1)|E|)))`, contracted onto its components
(`CQ`). `cut_hgood`, `marked49_hgood`, `marked74_hgood` prove exactly the `hgood` hypotheses of
`cut_closure`, `marked49_closure`, `marked74_closure` (`Theorem_9_9_Slot.lean`) for
`q h i :=` the probability that the lifted predecessor tree meets the target, given *any*
predecessor kernel with common guarantee `p` on every such quotient.

**Remaining hypotheses (explicit):** the predecessor kernel itself (the induction hypothesis of
§10); `C` a minimum cut of `G` and the initial-tree edges of the schedule not crossing `C` (as in
`cut_closure`); for marked sets, the initial-tree edges of the schedule avoiding `B` — this is the
conditioning on the avoidance event (12) that `theorem_9_9_total` accounts for.
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability MeasureTheory
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

section Generic

variable {W : Type*} [Fintype W] [DecidableEq W] (G : Multigraph V E)

omit [Fintype E] [DecidableEq E] [DecidableEq W] in
/-- Comparing probabilities through spanning trees. -/
lemma real_le_of_spanning {H : Multigraph W E} (L : TreeLaw H) {P Q : Finset E → Prop}
    (h : ∀ T, H.IsSpanningTree T → P T → Q T) :
    L.μ.real {T | P T} ≤ L.μ.real {T | Q T} := by
  have := L.isProb
  unfold Measure.real
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (L.spanning.mono fun T hT hP => h T hT hP))

/-- If every spanning tree has a property, it has probability at least `p ≤ 1`. -/
lemma le_real_of_all {H : Multigraph W E} (L : TreeLaw H) {Q : Finset E → Prop}
    (h : ∀ T, H.IsSpanningTree T → Q T) {p : ℝ} (hp1 : p ≤ 1) :
    p ≤ L.μ.real {T | Q T} := by
  have := L.isProb
  have h1 := real_le_of_spanning L (P := fun _ => True) (Q := Q) fun T hT _ => h T hT
  have hu : L.μ.real {T : Finset E | True} = 1 := by simp
  linarith

omit [Fintype E] [DecidableEq E] [DecidableEq W] in
/-- On a quotient with at most one vertex, the only spanning tree is empty. -/
lemma spanning_eq_empty {H : Multigraph W E} (hW : ¬1 < Fintype.card W) {T : Finset E}
    (hT : H.IsSpanningTree T) : T = ∅ := by
  have := hT.2.2
  exact card_eq_zero.1 (by omega)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq W] in
/-- An edge whose endpoints `F` joins is a loop of the quotient, hence in no spanning tree. -/
lemma not_mem_of_joined {F T : Finset E} {π : V → W} (hπ : ∀ u v, π u = π v ↔ G.Joined F u v)
    (hT : (G.quotient π).IsSpanningTree T) {e : E} (he : G.Joined F (G.ends e).1 (G.ends e).2) :
    e ∉ T := by
  intro heT
  apply hT.2.1 e heT
  show π (G.ends e).1 = π (G.ends e).2
  exact (hπ _ _).2 he

/-- The part of `X` met by a quotient spanning tree is separated by `F`. -/
lemma inter_subset_sep {F T : Finset E} {π : V → W} (hπ : ∀ u v, π u = π v ↔ G.Joined F u v)
    (hT : (G.quotient π).IsSpanningTree T) (X : Finset E) :
    T ∩ X ⊆ X.filter fun a => ¬G.Joined F (G.ends a).1 (G.ends a).2 := by
  intro e he
  rw [mem_inter] at he
  rw [mem_filter]
  exact ⟨he.2, fun hj => not_mem_of_joined G hπ hT hj he.1⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- `F`-paths do not cross a cut that no edge of `F` crosses. -/
lemma mem_iff_of_joined {F : Finset E} {C : Finset V} (hF : ∀ e ∈ F, ¬G.Crosses C e) {u v : V}
    (h : G.Joined F u v) : (u ∈ C ↔ v ∈ C) := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hbc ih =>
    obtain ⟨e, he, h1 | h1⟩ := hbc
    · have := hF e he
      simp only [Multigraph.Crosses, h1, ne_eq, not_not] at this
      exact ih.trans (Iff.of_eq this)
    · have := hF e he
      simp only [Multigraph.Crosses, h1, ne_eq, not_not] at this
      exact ih.trans (Iff.of_eq this).symm

variable {G}

/-- **Transfer for a fixed minimum cut.** -/
theorem cut_transfer {F : Finset E} {π : V → W} (hsurj : Function.Surjective π)
    (hπ : ∀ u v, π u = π v ↔ G.Joined F u v) (L : TreeLaw (G.quotient π)) {p : ℝ} (hp1 : p ≤ 1)
    (hL : HasCommonGuarantee (G.quotient π) L p) {C : Finset V} (hC : G.IsMinCut C)
    (hgood : (F ∩ G.boundary C).card = 0 ∨
      ((F ∩ G.boundary C).card ≤ 1 ∧ G.capOf ((G.boundary C).filter
        fun a => ¬G.Joined F (G.ends a).1 (G.ends a).2) ≤ 74 / 100 * G.minCut) ∨
      ((F ∩ G.boundary C).card ≤ 2 ∧ G.capOf ((G.boundary C).filter
        fun a => ¬G.Joined F (G.ends a).1 (G.ends a).2) ≤ 49 / 100 * G.minCut)) :
    p ≤ L.μ.real {T | ((F ∪ T) ∩ G.boundary C).card ≤ 2} := by
  set X := (G.boundary C).filter fun a => ¬G.Joined F (G.ends a).1 (G.ends a).2 with hX
  have hk2 : (F ∩ G.boundary C).card ≤ 2 := by omega
  by_cases hW : 1 < Fintype.card W
  swap
  · refine le_real_of_all L (fun T hT => ?_) hp1
    rw [spanning_eq_empty hW hT, union_empty]
    exact hk2
  have hlam : G.minCut ≤ (G.quotient π).minCut := G.minCut_le_minCut_quotient hsurj hW
  have hlam0 : 0 ≤ G.minCut := G.minCut_nonneg
  have hcapX : (G.quotient π).capOf X = G.capOf X := rfl
  -- the main inclusion for spanning trees of the quotient
  have hsub : ∀ T, (G.quotient π).IsSpanningTree T →
      ((F ∪ T) ∩ G.boundary C).card ≤ (F ∩ G.boundary C).card + (T ∩ X).card := by
    intro T hT
    rw [union_inter_distrib_right]
    refine (card_union_le _ _).trans (add_le_add le_rfl (card_le_card ?_))
    intro e he
    have h1 := inter_subset_sep G hπ hT (G.boundary C) he
    rw [mem_inter] at he ⊢
    exact ⟨he.1, h1⟩
  rcases hgood with h0 | ⟨h1, hc⟩ | ⟨h2, hc⟩
  · -- no target edge in `F`: `C` descends to a minimum cut of the quotient
    have hF : ∀ e ∈ F, ¬G.Crosses C e := by
      intro e he hc
      have : e ∈ F ∩ G.boundary C := mem_inter.2 ⟨he, by simp [Multigraph.boundary, hc]⟩
      rw [card_eq_zero.1 h0] at this
      exact absurd this (notMem_empty e)
    have hS : ∀ u v, π u = π v → (u ∈ C ↔ v ∈ C) := fun u v huv =>
      mem_iff_of_joined G hF ((hπ u v).1 huv)
    obtain ⟨hmin, hbd⟩ := G.isMinCut_quotient_of_descends hsurj hW hC hS
    have hg := hL.2.2 _ hmin
    rw [hbd] at hg
    refine hg.trans (real_le_of_spanning L fun T _ hT => ?_)
    rw [union_inter_distrib_right, card_eq_zero.1 h0, empty_union]
    exact hT
  · have hg := hL.2.1 X (by rw [hcapX]; nlinarith)
    refine hg.trans (real_le_of_spanning L fun T hT hT1 => ?_)
    have := hsub T hT
    omega
  · have hg := hL.1 X (by rw [hcapX]; nlinarith)
    refine hg.trans (real_le_of_spanning L fun T hT hT1 => ?_)
    have := hsub T hT
    rw [disjoint_iff_inter_eq_empty.1 hT1, card_empty] at this
    omega

/-- **Transfer for a marked set of capacity `≤ .49λ`.** -/
theorem marked49_transfer {F : Finset E} {π : V → W} (hsurj : Function.Surjective π)
    (L : TreeLaw (G.quotient π)) {p : ℝ} (hp1 : p ≤ 1)
    (hL : HasCommonGuarantee (G.quotient π) L p) {B : Finset E}
    (hB : G.capOf B ≤ 49 / 100 * G.minCut) (hFB : Disjoint F B) :
    p ≤ L.μ.real {T | Disjoint (F ∪ T) B} := by
  by_cases hW : 1 < Fintype.card W
  swap
  · refine le_real_of_all L (fun T hT => ?_) hp1
    rw [spanning_eq_empty hW hT, union_empty]
    exact hFB
  have hlam : G.minCut ≤ (G.quotient π).minCut := G.minCut_le_minCut_quotient hsurj hW
  have hcap : (G.quotient π).capOf B = G.capOf B := rfl
  have hg := hL.1 B (by rw [hcap]; nlinarith [G.minCut_nonneg])
  exact hg.trans (real_le_of_spanning L fun T _ hT => disjoint_union_left.2 ⟨hFB, hT⟩)

/-- **Transfer for a marked set of capacity `≤ .74λ`.** -/
theorem marked74_transfer {F : Finset E} {π : V → W} (hsurj : Function.Surjective π)
    (hπ : ∀ u v, π u = π v ↔ G.Joined F u v) (L : TreeLaw (G.quotient π)) {p : ℝ} (hp1 : p ≤ 1)
    (hL : HasCommonGuarantee (G.quotient π) L p) {B : Finset E}
    (hB : G.capOf B ≤ 74 / 100 * G.minCut)
    (hgood : Disjoint F B ∨ ((F ∩ B).card ≤ 1 ∧ G.capOf (B.filter
        fun a => ¬G.Joined F (G.ends a).1 (G.ends a).2) ≤ 49 / 100 * G.minCut)) :
    p ≤ L.μ.real {T | ((F ∪ T) ∩ B).card ≤ 1} := by
  set Y := B.filter fun a => ¬G.Joined F (G.ends a).1 (G.ends a).2 with hY
  have hk1 : (F ∩ B).card ≤ 1 := by
    rcases hgood with h | h
    · rw [disjoint_iff_inter_eq_empty.1 h]; simp
    · exact h.1
  by_cases hW : 1 < Fintype.card W
  swap
  · refine le_real_of_all L (fun T hT => ?_) hp1
    rw [spanning_eq_empty hW hT, union_empty]
    exact hk1
  have hlam : G.minCut ≤ (G.quotient π).minCut := G.minCut_le_minCut_quotient hsurj hW
  have hlam0 : 0 ≤ G.minCut := G.minCut_nonneg
  rcases hgood with hFB | ⟨-, hc⟩
  · have hcap : (G.quotient π).capOf B = G.capOf B := rfl
    have hg := hL.2.1 B (by rw [hcap]; nlinarith)
    refine hg.trans (real_le_of_spanning L fun T _ hT => ?_)
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hFB, empty_union]
    exact hT
  · have hcap : (G.quotient π).capOf Y = G.capOf Y := rfl
    have hg := hL.1 Y (by rw [hcap]; nlinarith)
    refine hg.trans (real_le_of_spanning L fun T hT hTY => ?_)
    have hTB : T ∩ B = ∅ := by
      have h1 := inter_subset_sep G hπ hT B
      rw [← hY] at h1
      exact subset_empty.1 fun e he =>
        absurd (h1 he) (disjoint_left.1 hTY (mem_inter.1 he).1)
    rw [union_inter_distrib_right, hTB, union_empty]
    exact hk1

variable (G)

/-- **Lemma 8.5 (validity), law form.** The output law `F ∪ T'` of a quotient tree law is a tree
law of `G`. -/
def liftLaw {F : Finset E} {π : V → W} (hsurj : Function.Surjective π)
    (hπ : ∀ u v, π u = π v ↔ G.Joined F u v) (hloop : ∀ e ∈ F, (G.ends e).1 ≠ (G.ends e).2)
    (hforest : F.card + compCount G F = Fintype.card V) (L : TreeLaw (G.quotient π)) :
    TreeLaw G where
  μ := L.μ.map (F ∪ ·)
  isProb := by
    have := L.isProb
    infer_instance
  spanning := by
    rw [ae_map_iff (measurable_from_top (f := (F ∪ ·))).aemeasurable
      (MeasurableSpace.measurableSet_top)]
    exact L.spanning.mono fun T hT => lift_isSpanningTree hsurj hπ hloop hforest hT

lemma liftLaw_real {F : Finset E} {π : V → W} (hsurj : Function.Surjective π)
    (hπ : ∀ u v, π u = π v ↔ G.Joined F u v) (hloop : ∀ e ∈ F, (G.ends e).1 ≠ (G.ends e).2)
    (hforest : F.card + compCount G F = Fintype.card V) (L : TreeLaw (G.quotient π))
    (Q : Finset E → Prop) :
    (liftLaw G hsurj hπ hloop hforest L).μ.real {T | Q T} = L.μ.real {T | Q (F ∪ T)} := by
  unfold Measure.real liftLaw
  simp only
  rw [Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  rfl

end Generic

/-! ### Components as a quotient type -/

section Components

variable (G : Multigraph V E)

/-- Connectivity by `F` as a setoid. -/
def jSetoid (F : Finset E) : Setoid V :=
  ⟨G.Joined F, ⟨joined_refl G F, joined_symm G, joined_trans G⟩⟩

/-- The components of `F`. -/
abbrev CQ (F : Finset E) := Quotient (jSetoid G F)

instance (F : Finset E) : Fintype (CQ G F) := Quotient.fintype _

instance (F : Finset E) : DecidableEq (CQ G F) := Classical.decEq _

lemma cq_surj (F : Finset E) : Function.Surjective (Quotient.mk (jSetoid G F)) :=
  Quotient.mk_surjective

lemma cq_fib (F : Finset E) (u v : V) :
    Quotient.mk (jSetoid G F) u = Quotient.mk (jSetoid G F) v ↔ G.Joined F u v :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := jSetoid G F) h⟩

end Components

/-! ### The slot instantiation -/

section Slot

variable [Nonempty E] (G : Multigraph V E) (K : ℕ) (S : Schedule E)

/-- Initial-tree edges of a run come from the starting state or from tree events. -/
lemma tree_runEvents (st : PState E) (l : List (Event E)) :
    ∀ e ∈ (runEvents G K st l).tree, e ∈ st.tree ∨ Event.tree e ∈ l := by
  induction l using List.reverseRecOn with
  | nil => intro e he; exact Or.inl he
  | append_singleton l ev ih =>
    intro e he
    rw [runEvents_append] at he
    have hstep : ∀ (s : PState E), e ∈ (step G K s ev).tree →
        e ∈ s.tree ∨ ev = Event.tree e := by
      intro s hs
      cases ev with
      | tree f =>
        simp only [step, mem_insert] at hs
        rcases hs with rfl | hs
        · exact Or.inr rfl
        · exact Or.inl hs
      | occ f =>
        simp only [step] at hs
        split_ifs at hs
        · exact Or.inl hs
        · exact Or.inl hs
    have hev : runEvents G K (runEvents G K st l) [ev] = step G K (runEvents G K st l) ev := rfl
    rw [hev] at he
    rcases hstep _ he with h | h
    · rcases ih e h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_append.2 (Or.inl h'))
    · exact Or.inr (List.mem_append.2 (Or.inr (by rw [h]; exact List.mem_singleton_self _)))

/-- Tree events of a slot history come from the schedule's initial trees. -/
lemma evsOf_tree (h : List ℕ) {e : E} (he : Event.tree e ∈ evsOf S h) : ∃ b, e ∈ S.trees b := by
  induction h using List.reverseRecOn with
  | nil => simp [evsOf] at he
  | append_singleton h x ih =>
    rw [evsOf_snoc, List.mem_append] at he
    rcases he with he | he
    · exact ih he
    · unfold slotEvents at he
      rw [List.mem_append] at he
      rcases he with he | he
      · split_ifs at he
        · obtain ⟨e', he', heq⟩ := List.mem_map.1 he
          injection heq with heq'
          subst heq'
          exact ⟨_, he'⟩
        · simp at he
      · simp [List.mem_replicate] at he

lemma tree_stOf (h : List ℕ) {e : E} (he : e ∈ (stOf G K S h).tree) : ∃ b, e ∈ S.trees b := by
  rw [stOf_eq_run] at he
  rcases tree_runEvents G K _ _ e he with h' | h'
  · simp [PState.empty] at h'
  · exact evsOf_tree S h h'

/-- The selected prefix forest of index `i` at boundary `b`. -/
def selF (h : List ℕ) (b i : ℕ) : Finset E :=
  forest G i (evsOf S (h.take ((b + 1) * Fintype.card E)))

/-- The state at boundary `b`. -/
abbrev stB (h : List ℕ) (b : ℕ) : PState E := stOf G K S (h.take ((b + 1) * Fintype.card E))

lemma selF_joined (h : List ℕ) (b : ℕ) {i : ℕ} (hi : i < K) (u v : V) :
    G.Joined (selF G S h b i) u v ↔ joinedAt G (stB G K S h b) i u v := by
  unfold selF stB
  rw [stOf_eq_run]
  exact passes_prefix G K _ i hi u v

lemma selF_sub (h : List ℕ) (b : ℕ) {i : ℕ} (hi : i < K) :
    selF G S h b i ⊆ (stB G K S h b).tree ∪ (stB G K S h b).acc i := by
  unfold selF stB
  rw [stOf_eq_run]
  exact forest_subset G K _ i hi

lemma selF_loop (h : List ℕ) (b i : ℕ) : ∀ e ∈ selF G S h b i, (G.ends e).1 ≠ (G.ends e).2 :=
  pass_loopless G _

lemma selF_card (h : List ℕ) (b i : ℕ) :
    (selF G S h b i).card + compCount G (selF G S h b i) = Fintype.card V :=
  forest_card_add_compCount G i _

/-- The separated part of an edge set at index `i`, read in `F` or in the state. -/
lemma sep_eq (h : List ℕ) (b : ℕ) {i : ℕ} (hi : i < K) (X : Finset E) :
    X.filter (fun a => SepAt G (stB G K S h b) a i) =
      X.filter (fun a => ¬G.Joined (selF G S h b i) (G.ends a).1 (G.ends a).2) := by
  ext a
  simp only [mem_filter, SepAt, selF_joined G K S h b hi]

/-- A predecessor kernel: a tree law with common guarantee `p` on every selected quotient. -/
structure PredKernel (p : ℝ) where
  law : ∀ (h : List ℕ) (b i : ℕ), TreeLaw (G.quotient (Quotient.mk (jSetoid G (selF G S h b i))))
  guar : ∀ h b i, HasCommonGuarantee _ (law h b i) p

variable {G K S}

/-- **`hgood` for a fixed minimum cut.** With `q h i` the probability that the lifted predecessor
tree crosses `C` at most twice, every good index gives `q ≥ p`. -/
theorem cut_hgood {p : ℝ} (hp1 : p ≤ 1) (P : PredKernel G S p) {C : Finset V}
    (hC : G.IsMinCut C) (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e) (b₀ : List ℕ → ℕ) :
    ∀ h (i : Fin K),
      (targetCount G C (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 0 ∨
        (targetCount G C (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 1 ∧
          ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
            (h.take ((b₀ h + 1) * Fintype.card E))) a i), G.cap a ≤ 74 / 100 * G.minCut) ∨
        (targetCount G C (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 2 ∧
          ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
            (h.take ((b₀ h + 1) * Fintype.card E))) a i), G.cap a ≤ 49 / 100 * G.minCut)) →
      p ≤ (P.law h (b₀ h) i).μ.real
        {T | ((selF G S h (b₀ h) i ∪ T) ∩ G.boundary C).card ≤ 2} := by
  intro h i hg
  set F := selF G S h (b₀ h) i with hFdef
  have hi : (i : ℕ) < K := i.isLt
  have hcnt : (F ∩ G.boundary C).card ≤
      targetCount G C (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i := by
    unfold targetCount
    refine card_le_card fun e he => ?_
    rw [mem_inter] at he
    have hcr : G.Crosses C e := by simpa [Multigraph.boundary] using he.2
    rw [mem_filter]
    refine ⟨?_, hcr⟩
    rcases mem_union.1 (selF_sub G K S h (b₀ h) hi he.1) with ht | ha
    · obtain ⟨b, hb⟩ := tree_stOf G K S _ ht
      exact absurd hcr (htrees b e hb)
    · exact ha
  have hsum : ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
      (h.take ((b₀ h + 1) * Fintype.card E))) a i), G.cap a =
      G.capOf ((G.boundary C).filter fun a => ¬G.Joined F (G.ends a).1 (G.ends a).2) := by
    have := sep_eq G K S h (b₀ h) hi (univ.filter (G.Crosses C))
    simp only [stB] at this
    rw [this]
    unfold Multigraph.capOf
    apply sum_congr _ (fun _ _ => rfl)
    ext a
    simp [Multigraph.boundary, hFdef]
  rw [hsum] at hg
  refine cut_transfer (cq_surj G F) (cq_fib G F) _ hp1 (P.guar h (b₀ h) i) hC ?_
  rcases hg with h0 | ⟨h1, hc⟩ | ⟨h2, hc⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, hc⟩)
  · exact Or.inr (Or.inr ⟨by omega, hc⟩)

/-- The marked edges of the selected forest are marked accepted occurrences, when the schedule's
initial trees avoid `B`. -/
lemma mark_le (B : Finset E) (htB : ∀ b, ∀ e ∈ S.trees b, e ∉ B) (h : List ℕ) (b : ℕ) {i : ℕ}
    (hi : i < K) :
    (selF G S h b i ∩ B).card ≤ markCount B (stB G K S h b) i := by
  unfold markCount
  refine card_le_card fun e he => ?_
  rw [mem_inter] at he
  rw [mem_filter]
  refine ⟨?_, he.2⟩
  rcases mem_union.1 (selF_sub G K S h b hi he.1) with ht | ha
  · obtain ⟨b', hb⟩ := tree_stOf G K S _ ht
    exact absurd he.2 (htB b' e hb)
  · exact ha

/-- **`hgood` for a marked set of capacity `≤ .49λ`.** -/
theorem marked49_hgood {p : ℝ} (hp1 : p ≤ 1) (P : PredKernel G S p) {B : Finset E}
    (hBcap : ∑ b ∈ B, G.cap b ≤ 49 / 100 * G.minCut) (htB : ∀ b, ∀ e ∈ S.trees b, e ∉ B)
    (b₀ : List ℕ → ℕ) :
    ∀ h (i : Fin K),
      markCount B (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 0 →
      p ≤ (P.law h (b₀ h) i).μ.real {T | Disjoint (selF G S h (b₀ h) i ∪ T) B} := by
  intro h i hg
  have hle := mark_le (G := G) (K := K) B htB h (b₀ h) i.isLt
  have h0 : (selF G S h (b₀ h) i ∩ B).card = 0 := by simp only [stB] at hle; omega
  exact marked49_transfer (cq_surj G (selF G S h (b₀ h) i)) _ hp1 (P.guar h (b₀ h) i) hBcap
    (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h0))

/-- **`hgood` for a marked set of capacity `≤ .74λ`.** -/
theorem marked74_hgood {p : ℝ} (hp1 : p ≤ 1) (P : PredKernel G S p) {B : Finset E}
    (hBcap : ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut) (htB : ∀ b, ∀ e ∈ S.trees b, e ∉ B)
    (b₀ : List ℕ → ℕ) :
    ∀ h (i : Fin K),
      (markCount B (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 0 ∨
        (markCount B (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 1 ∧
          bext G K S B i h (b₀ h) ≤ 49 / 100 * G.minCut)) →
      p ≤ (P.law h (b₀ h) i).μ.real {T | ((selF G S h (b₀ h) i ∪ T) ∩ B).card ≤ 1} := by
  intro h i hg
  have hi : (i : ℕ) < K := i.isLt
  have hle := mark_le (G := G) (K := K) B htB h (b₀ h) hi
  simp only [stB] at hle
  refine marked74_transfer (cq_surj G (selF G S h (b₀ h) i)) (cq_fib G (selF G S h (b₀ h) i)) _ hp1 (P.guar h (b₀ h) i) hBcap ?_
  rcases hg with h0 | ⟨h1, hc⟩
  · exact Or.inl (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (by omega)))
  · refine Or.inr ⟨by omega, ?_⟩
    have := sep_eq G K S h (b₀ h) hi B
    simp only [stB] at this
    unfold bext at hc
    rw [this] at hc
    exact hc

end Slot

end

end ExactMinCut.Section09

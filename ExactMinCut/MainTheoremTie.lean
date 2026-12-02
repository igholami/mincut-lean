import Mathlib
import ExactMinCut.Section09.TieBreak
import ExactMinCut.MainTheoremFaithful

/-!
# The faithful main theorem with the paper's tie-break among simultaneous tree insertions

Paper reference: §8.2 (events are processed in time order; simultaneous initial-tree insertions
are ordered by edge identifier), §9, §10, Theorems 1.1/1.2 (correctness part).

The faithful chain (`Section10/AlgStep.lean`, `AlgStepFinal.lean`, `Section06/CompletedPrefix.lean`,
`MainTheoremFaithful.lean`) is stated for the algorithm's event list `evAlg`, whose simultaneous
tree insertions are listed by `Finset.toList` (an arbitrary fixed order). `Section09/TieBreak.lean`
shows that the order matters for the selected forest and introduces `evAlgL lst`, the event list
with ties broken by an arbitrary listing `lst` (the paper's rule is the edge-identifier order,
`TieBreak.idL` on `Fin m`). This file re-derives the whole chain for `evAlgL lst`, for **every**
listing `lst` with `a ∈ lst s ↔ a ∈ s`.

**Key observation** (`run_evAlgL`): the *state* reached by the event list does not depend on the
tie-break, because at each time the simultaneous tree insertions form one block, and a block of tree
insertions only adds its edge set (`runEvents_trees_congr`). Only the selected forest
`forest G i l` depends on the order. The guarantee proof uses the state only through the
good-index fraction (`transfer_good`) and the event list only through the generic list lemmas
(`cut_good_alg`, `m49_good_alg`, `m74_good_alg`, which hold for every list whose tree events lie in
`Tr`). Hence:

* `aem_listL`: functions of `evAlgL lst` are a.e.-measurable (via `lowEvsL_split`).
* `algStepLawL`, `algStepLawL_lower`, `alg_cutL`, `alg_49L`, `alg_74L`: the step for a fixed
  initial-tree configuration, with the tie-break `lst`.
* `algOuterFullL_guarantee`: Theorem 9.9 for the step with uncapped priorities and all initial
  trees (late trees never enter, `evAlgL_filter`).
* The tower `lawAtTie` (completed-prefix Section 6 base, faithful step with tie-break `lst`) and
  the main theorems `main_faithful_all_tie`, `main_faithful_whp_tie`, `main_faithful_depth_tie`,
  with the same single hypothesis as `MainTheoremFaithful.lean` (the expected-work bound).
* `main_faithful_all_id`: the instance with the paper's edge-identifier order on `Fin m`.
-/

namespace ExactMinCut.TieMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Probability
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStep ExactMinCut.Section10.AlgStepFinal Real
open scoped ENNReal NNReal

noncomputable section

/-! ### The state does not depend on the tie-break -/

section State

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

lemma run_append (G : Multigraph V E) (K : ℕ) (st : PState E) (l₁ l₂ : List (Event E)) :
    runEvents G K st (l₁ ++ l₂) = runEvents G K (runEvents G K st l₁) l₂ := by
  unfold runEvents; rw [List.foldl_append]

lemma run_flatMap_congr (G : Multigraph V E) (K : ℕ) {β : Type} (ts : List β)
    (f g : β → List (Event E)) (h : ∀ p st, runEvents G K st (f p) = runEvents G K st (g p))
    (st : PState E) : runEvents G K st (ts.flatMap f) = runEvents G K st (ts.flatMap g) := by
  induction ts generalizing st with
  | nil => rfl
  | cons p ts ih =>
    rw [List.flatMap_cons, List.flatMap_cons, run_append, run_append, h p st, ih]

include hlst in
/-- **The state reached by the event list does not depend on the tie-break.** -/
lemma run_evAlgL (G : Multigraph V E) (K : ℕ) (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ)
    (c : E × ℝ → ℕ) (x : ℝ) (st : PState E) :
    runEvents G K st (evAlgL lst Γ Tr τ c x) = runEvents G K st (evAlg Γ Tr τ c x) := by
  unfold evAlgL evAlg
  refine run_flatMap_congr G K _ _ _ (fun p st => ?_) st
  unfold evAtL evAt
  rw [run_append, run_append]
  congr 1
  apply runEvents_trees_congr
  ext a
  simp [hlst]

include hlst in
/-- The tree events of `evAlgL` are initial-tree insertions. -/
lemma evAlgL_tree_mem {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} (c : E × ℝ → ℕ)
    (x : ℝ) {e : E} (he : Event.tree e ∈ evAlgL lst Γ Tr τ c x) : e ∈ Tr := by
  unfold evAlgL at he
  rw [List.mem_flatMap] at he
  obtain ⟨q, -, hq⟩ := he
  unfold evAtL at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · simp only [List.mem_map, Event.tree.injEq] at hq
    obtain ⟨f, hf, rfl⟩ := hq
    rw [hlst, Finset.mem_filter] at hf
    exact hf.1
  · simp [List.mem_flatMap, List.mem_replicate] at hq

/-- **Late trees never enter**, for any tie-break. -/
lemma evAlgL_filter (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (c : E × ℝ → ℕ) (x : ℝ) :
    evAlgL lst Γ Tr τ c x = evAlgL lst Γ (Tr.filter fun f => τ f ≤ x) τ c x := by
  have ht : times Γ Tr τ c x = times Γ (Tr.filter fun f => τ f ≤ x) τ c x := by
    unfold times
    congr 2
    ext f
    simp only [Finset.mem_filter]
    tauto
  unfold evAlgL
  rw [← ht]
  refine List.flatMap_congr fun p hp => ?_
  have hpx := times_le ((Finset.mem_sort _).1 hp)
  unfold evAtL
  have hF : (Tr.filter fun f => τ f = p) =
      ((Tr.filter fun f => τ f ≤ x).filter fun f => τ f = p) := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hpx⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  rw [hF]

end State

/-! ### Measurability and the step law for a fixed configuration -/

section AlgLaw

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {δ : ℝ}
variable (lst : Finset E → List E)
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

include hΓ hδ in
/-- **Every function of `evAlgL lst` up to `x` is a.e.-measurable.** -/
lemma aem_listL (hcap : ∀ a, 0 ≤ cap a) {x : ℝ} (hx : 0 < x) (g : List (Event E) → ℝ≥0∞) :
    AEMeasurable (fun ω => g (evAlgL lst Γ Tr τ ω x)) (cellLaw Γ cap) := by
  have heq : (fun ω => g (evAlgL lst Γ Tr τ ω x)) =
      (fun ωL => g (lowEvsL lst Γ Tr τ x ωL)) ∘ (fun ω => (split Γ Tr τ x 0 ω).1) := by
    funext ω
    simp only [Function.comp, lowEvsL_split hΓ hδ hx 0 ω]
  rw [heq]
  refine AEMeasurable.comp_measurable ?_ (measurable_fst.comp (measurable_split x 0))
  rw [map_low hΓ hδ hcap hx]
  exact aemeasurable_of_countable finSupp_countable (lowLaw_finSupp_compl hΓ hδ hcap hx) _

variable {G : Multigraph V E} {p : ℝ}

/-- The step measure with tie-break `lst`. -/
def algMeasureL (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (x : ℝ) (K : ℕ)
    (P : ForestKernel G p) : Measure (Finset E) :=
  Measure.sum fun T : Finset E =>
    (∫⁻ ω, kerL K P (evAlgL lst Γ Tr τ ω x) {T} ∂(cellLaw Γ G.cap)) • Measure.dirac T

include hΓ hδ in
lemma algMeasureL_apply {x : ℝ} (hx : 0 < x) (K : ℕ) (P : ForestKernel G p)
    (A : Set (Finset E)) :
    algMeasureL lst Γ Tr τ x K P A =
      ∫⁻ ω, kerL K P (evAlgL lst Γ Tr τ ω x) A ∂(cellLaw Γ G.cap) := by
  unfold algMeasureL
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top), tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _
    (MeasurableSpace.measurableSet_top)]
  simp_rw [kerL_eq_sum K P _ A]
  rw [lintegral_finsetSum' _ (fun T _ => (aem_listL lst hΓ hδ G.cap_nonneg hx
    (fun l => kerL K P l {T} * A.indicator 1 T)))]
  refine sum_congr rfl fun T _ => ?_
  rw [lintegral_mul_const' _ _ (by
    by_cases h : T ∈ A <;> simp [h])]

include hΓ hδ in
/-- **The algorithm's step law with tie-break `lst`** (fixed initial-tree configuration). -/
def algStepLawL {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 0 < K) (P : ForestKernel G p) :
    TreeLaw G where
  μ := algMeasureL lst Γ Tr τ x K P
  isProb := by
    constructor
    rw [algMeasureL_apply lst hΓ hδ hx K P,
      show (fun ω => kerL K P (evAlgL lst Γ Tr τ ω x) Set.univ) =
        fun _ => 1 from funext fun ω => kerL_univ hK P _]
    simp
  spanning := by
    rw [ae_iff, algMeasureL_apply lst hΓ hδ hx K P]
    simp [kerL_spanning]

include hΓ hδ in
lemma algStepLawL_lower {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 0 < K) (P : ForestKernel G p)
    (hp : 0 ≤ p) (Good : PState E → ℕ → Prop) (A : Set (Finset E))
    (hgood : ∀ l : List (Event E), (∀ e, Event.tree e ∈ l → e ∈ Tr) →
      ∀ i, i < K → Good (runEvents G K PState.empty l) i → ENNReal.ofReal p ≤ (liftF P l i).μ A)
    (htree : ∀ ω e, Event.tree e ∈ evAlgL lst Γ Tr τ ω x → e ∈ Tr) {c : ℝ}
    (hfrac : ENNReal.ofReal c ≤
      ∫⁻ ω, avgI K Good (runEvents G K PState.empty (evAlgL lst Γ Tr τ ω x))
        ∂(cellLaw Γ G.cap)) :
    p * c ≤ (algStepLawL lst hΓ hδ hx hK P (Tr := Tr) (τ := τ)).μ.real A := by
  have hle : ENNReal.ofReal (p * c) ≤
      (algStepLawL lst hΓ hδ hx hK P (Tr := Tr) (τ := τ)).μ A := by
    show _ ≤ algMeasureL lst Γ Tr τ x K P A
    rw [algMeasureL_apply lst hΓ hδ hx K P, ENNReal.ofReal_mul hp]
    calc ENNReal.ofReal p * ENNReal.ofReal c
        ≤ ENNReal.ofReal p * ∫⁻ ω, avgI K Good
            (runEvents G K PState.empty (evAlgL lst Γ Tr τ ω x)) ∂(cellLaw Γ G.cap) := by gcongr
      _ = ∫⁻ ω, ENNReal.ofReal p * avgI K Good
            (runEvents G K PState.empty (evAlgL lst Γ Tr τ ω x)) ∂(cellLaw Γ G.cap) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := lintegral_mono fun ω => kerL_lower hK P Good A _ (hgood _ (htree ω))
  have := (algStepLawL lst hΓ hδ hx hK P (Tr := Tr) (τ := τ)).isProb
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hle

end AlgLaw

/-! ### The three targets for a fixed configuration -/

section Fixed

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ}
variable (lst : Finset E → List E)

/-- The algorithm's step law with tie-break `lst` and the paper's parameters. -/
abbrev algLawL (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hlam : 0 < G.minCut) (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) : TreeLaw G :=
  algStepLawL lst hΓ (mesh_lt_one hK) (xT_pos hK hlam) (by omega : 0 < K) P (Tr := Tr) (τ := τ)

variable {lst} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
variable [Nonempty V] (hK : 1 ≤ K) (hKn : 1000 ≤ K)
  (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
  (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR : 1 ≤ R)
  (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)

include hlst in
/-- The good-index fraction of `evAlgL` equals that of `evAlg` (same state). -/
lemma frac_eq (Good : PState E → ℕ → Prop) (x : ℝ) (cap : E → ℝ) :
    ∫⁻ ω, avgI K Good (runEvents G K PState.empty (evAlgL lst Γ Tr τ ω x)) ∂(cellLaw Γ cap) =
      ∫⁻ ω, avgI K Good (runEvents G K PState.empty (evAlg Γ Tr τ ω x)) ∂(cellLaw Γ cap) := by
  congr 1
  funext ω
  rw [run_evAlgL hlst]

include hlst hKn hp hp1 hR hbudget in
theorem alg_cutL {C : Finset V} (hC : G.IsMinCut C) (hTr : ∀ e ∈ Tr, ¬G.Crosses C e) :
    p / 200 - p / 10000 ≤
      (algLawL lst hK hΓ hlam Tr τ P).μ.real {T | (T ∩ G.boundary C).card ≤ 2} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hfrac := transfer_good (Tr := Tr) (τ := τ) hΓ hδ G K hK0 (GoodC G C) G.cap_nonneg
    (x := xT K G.minCut) (epsT_pos hK hlam) (min_le_left _ _) (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => slot_to_grid G (GoodC G C)
      (cut_good_slot (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htε)
        (htε.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hC
        (fun b e he => hTr e (mem_grid_trees _ b he))))
  rw [← frac_eq hlst] at hfrac
  have h := algStepLawL_lower lst hΓ hδ (xT_pos hK hlam) hK0 P hp (GoodC G C) _
    (fun l hl i hi hg => cut_good_alg P hp1 hC l (fun e he => hTr e (hl e he)) hi hg)
    (fun ω e he => evAlgL_tree_mem hlst ω _ he) hfrac
  calc p / 200 - p / 10000 = p * (1 / 200 - 1 / 10000) := by ring
    _ ≤ _ := h

include hlst hKn hp hp1 hR hbudget in
theorem alg_49L {B : Finset E} (hB : G.capOf B ≤ 49 / 100 * G.minCut)
    (hTr : ∀ e ∈ Tr, e ∉ B) :
    p / 200 - p / 10000 ≤ (algLawL lst hK hΓ hlam Tr τ P).μ.real {T | Disjoint T B} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hfrac := transfer_good (Tr := Tr) (τ := τ) hΓ hδ G K hK0 (Good49 B) G.cap_nonneg
    (x := xT K G.minCut) (epsT_pos hK hlam) (min_le_left _ _) (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => slot_to_grid G (Good49 B)
      (m49_good_slot (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htε)
        (htε.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hB))
  rw [← frac_eq hlst] at hfrac
  have h := algStepLawL_lower lst hΓ hδ (xT_pos hK hlam) hK0 P hp (Good49 B) _
    (fun l hl i hi hg => m49_good_alg P hp1 hB l (fun e he => hTr e (hl e he)) hi hg)
    (fun ω e he => evAlgL_tree_mem hlst ω _ he) hfrac
  calc p / 200 - p / 10000 = p * (1 / 200 - 1 / 10000) := by ring
    _ ≤ _ := h

include hlst hKn hp hp1 hR hbudget in
theorem alg_74L {B : Finset E} (hB : G.capOf B ≤ 74 / 100 * G.minCut)
    (hTr : ∀ e ∈ Tr, e ∉ B) :
    p / 200 - p / 10000 ≤ (algLawL lst hK hΓ hlam Tr τ P).μ.real {T | (T ∩ B).card ≤ 1} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hfrac := transfer_good (Tr := Tr) (τ := τ) hΓ hδ G K hK0 (Good74 G B) G.cap_nonneg
    (x := xT K G.minCut) (epsT_pos hK hlam) (min_le_left _ _) (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => slot_to_grid G (Good74 G B)
      (m74_good_slot (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htε)
        (htε.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hB))
  rw [← frac_eq hlst] at hfrac
  have h := algStepLawL_lower lst hΓ hδ (xT_pos hK hlam) hK0 P hp (Good74 G B) _
    (fun l hl i hi hg => m74_good_alg P hp1 hB l (fun e he => hTr e (hl e he)) hi hg)
    (fun ω e he => evAlgL_tree_mem hlst ω _ he) hfrac
  calc p / 200 - p / 10000 = p * (1 / 200 - 1 / 10000) := by ring
    _ ≤ _ := h

end Fixed

/-! ### The step with all initial trees and uncapped priorities -/

section Outer

variable {V : Type} {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Nonempty E]
variable {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ} (lst : Finset E → List E)

lemma algLawL_filter (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hlam : 0 < G.minCut) (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) :
    algLawL lst hK hΓ hlam Tr τ P =
      algLawL lst hK hΓ hlam (Tr.filter fun f => τ f ≤ xT K G.minCut) τ P := by
  refine treeLaw_ext ?_
  show algMeasureL lst Γ Tr τ (xT K G.minCut) K P =
    algMeasureL lst Γ (Tr.filter fun f => τ f ≤ xT K G.minCut) τ (xT K G.minCut) K P
  unfold algMeasureL
  congr 1
  funext T
  congr 2
  funext c
  rw [evAlgL_filter Γ Tr τ c]

/-- **The algorithm's recursive step with tie-break `lst`**, all predecessor tree edges `T₀` as
initial trees, priorities from (12)'s law. -/
def algOuterFullL (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hlam : 0 < G.minCut) (hpos : ∀ a, 0 < G.cap a) (T₀ : Finset E) (P : ForestKernel G p) :
    TreeLaw G :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  pmfMix (nuU G.cap hpos) (fun ω => algLawL lst hK hΓ hlam T₀ (timesU G.cap K ω) P)

variable {lst} in
/-- **Theorem 9.9 for the step with tie-break `lst`.** -/
theorem algOuterFullL_guarantee (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) [Nonempty V] (hK : 1 ≤ K)
    (hKn : 1000 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
    (hpos : ∀ a, 0 < G.cap a) (T₀ : Finset E) (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000) :
    HasCommonGuarantee G (algOuterFullL lst hK hΓ hlam hpos T₀ P) (p / 1000) := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  have hnum := closure_numeric hp
  have hK0 : 0 < K := by omega
  have hfil : ∀ ω, algLawL lst hK hΓ hlam T₀ (timesU G.cap K ω) P =
      algLawL lst hK hΓ hlam (introU G.cap K G.minCut T₀ ω) (timesU G.cap K ω) P :=
    fun ω => algLawL_filter lst hK hΓ hlam T₀ _ P
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun C hC => ?_⟩
  · have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) B)
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ B hBl).trans (ite_conv _ _ _ _)))
    rw [hfil ω]
    exact alg_49L hlst hK hKn hΓ hlam P hp hp1 hR hbudget hB
      (fun e he heB => Finset.disjoint_left.1 hg he heB)
  · have hB' : G.capOf B ≤ 74 / 100 * G.minCut := by
      rw [show (74 : ℝ) / 100 = 37 / 50 by norm_num]; exact hB
    have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) B)
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ B hBl).trans (ite_conv _ _ _ _)))
    rw [hfil ω]
    exact alg_74L hlst hK hKn hΓ hlam P hp hp1 hR hbudget hB'
      (fun e he heB => Finset.disjoint_left.1 hg he heB)
  · have hBC : ∑ b ∈ univ.filter (G.Crosses C), G.cap b ≤ G.minCut := le_of_eq hC.2
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) (univ.filter (G.Crosses C)))
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ _ hBC).trans (ite_conv _ _ _ _)))
    rw [hfil ω]
    exact alg_cutL hlst hK hKn hΓ hlam P hp hp1 hR hbudget hC
      (fun e he hcr => Finset.disjoint_left.1 hg he (by simp [hcr]))

end Outer

/-! ### The tower -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- The step at depth `r`, tie-break `lst`. -/
def algStepFullL (lst : Finset E → List E) (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E)
    (hH : Good H) (hlam : 0 < H.minCut) : TreeLaw H :=
  algOuterFullL lst (one_le_Kof s r v) (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v))
    (fun _ => grid_ok _ (one_le_Kof s r v)) hlam hH.2.1 T₀ (kernelOf prev hH)

include hlst in
lemma algStepFullL_guarantee (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H (algStepFullL lst T₀ s r v prev H hH hlam) (targetProb (r + 1)) := by
  have hb := step_budget.choose_spec.2 s r (v r) hrs (targetProb r) le_rfl
  have hg := algOuterFullL_guarantee hlst (one_le_Kof s r v) (Kof_ge s r v)
    (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v)) (fun _ => grid_ok _ (one_le_Kof s r v))
    hlam hH.2.1 T₀ (kernelOf prev hH) (targetProb_pos r).le (targetProb_le_one r)
    (one_le_Rof v hrs) (by unfold Kof Rof; exact hb)
  rw [targetProb_succ]
  exact hg

/-- One recursive step on families, tie-break `lst`. -/
def stepFamFullL (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨mixLaw (prev W H hH).1 (fun T₀ => algStepFullL lst T₀ s r v prev H hH hlam),
      mixLaw_guarantee _ _ fun T₀ => algStepFullL_guarantee hlst T₀ s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam),
      diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

/-- **The algorithm's laws by depth with the tie-break `lst`**: completed-prefix Section 6 base,
the faithful step at every level. -/
def lawAtTie (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFamLitAlg
  | r + 1, _ => stepFamFullL hlst s r v (by omega) (lawAtTie s v r (by omega))

theorem lawAtTie_succ_of_pos (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAtTie hlst s v (r + 1) h W H hH).1 =
      mixLaw (lawAtTie hlst s v r (by omega) W H hH).1
        (fun T₀ => algStepFullL lst T₀ s r v (lawAtTie hlst s v r (by omega)) H hH hlam) := by
  show (stepFamFullL hlst s r v _ (lawAtTie hlst s v r _) W H hH).1 = _
  unfold stepFamFullL
  simp only [hlam, ↓reduceDIte]

end Tower

/-! ### The main theorems -/

section Main

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- The tree law at depth `s`, tie-break `lst`. -/
def mainLawTie (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtTie hlst s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawTie_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawTie hlst s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact (lawAtTie hlst s v s le_rfl V G _).2

theorem main_correctness_tie (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawTie hlst s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawTie hlst s v G hpos hlam) (mainLawTie_guarantee hlst s v G hpos hlam) hmin hlam
    (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  exact ⟨h1, h2, h5⟩

theorem main_correctness_tie_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawTie hlst s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawTie hlst s v G hpos hlam) (trialsCount s)) ≤ W) :
    2 / 3 < (trials G (mainLawTie hlst s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨-, -, h5⟩ := main_correctness_tie hlst s v G hpos hlam r
  set μ := trials G (mainLawTie hlst s v G hpos hlam) (trialsCount s)
  set A := {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
    (trialsCount_pos s) ω = G.minCut}
  set C := {ω | 6 * W ≤ work ω}
  set P := {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
    (trialsCount_pos s) work W ω = G.minCut}
  have hsub : A ⊆ P ∪ C := by
    intro ω hω
    by_cases hc : 6 * W ≤ work ω
    · exact Or.inr hc
    · left
      show cappedOut _ _ _ _ _ _ _ ω = _
      unfold cappedOut
      simp only [hc, ite_false]
      exact hω
  have hA : μ.real A ≤ μ.real P + μ.real C :=
    (measureReal_mono hsub).trans (measureReal_union_le P C)
  have hC := cap_prob_le μ work hwm hW0 hWt hW
  linarith

/-- The complete procedure's law with tie-break `lst`. -/
noncomputable def finalLawTie (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLawTie hlst s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (finalLawTie hlst s v G hpos hV) := by
  unfold finalLawTie; split_ifs <;> infer_instance

/-- **Main correctness theorem, faithful law, tie-break `lst`.** For every multigraph with positive
capacities and at least two vertices, the complete capped procedure always returns the capacity of
a nontrivial cut (hence `≥ λ`) and returns `λ` with probability `> 2/3`, given only the
expected-work bound. -/
theorem main_faithful_all_tie (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawTie hlst s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawTie hlst s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawTie hlst s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} := by
  refine ⟨finalOut_isCut G hV r s work W, minCut_le_finalOut G hV r s work W, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hL : finalLawTie hlst s v G hpos hV =
        trials G (mainLawTie hlst s v G hpos hlam) (trialsCount s) := by
      rw [finalLawTie, dite_eq_left h]
    rw [hL] at hwm hW
    have hm := main_correctness_tie_cap hlst s v G hpos hlam r work W hwm hW0 hWt hW
    have hset : {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} =
        {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) work W ω = G.minCut} := by
      ext ω; simp [finalOut, dite_eq_left h]
    rw [hset, hL]
    exact hm
  · have : {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} = Set.univ := by
      ext ω
      simp [finalOut, dite_eq_right h, minCut_eq_zero_of_not_spans G h]
    rw [this, probReal_univ]
    norm_num

/-- `R` independent repetitions, tie-break `lst`. -/
noncomputable def tieRepLaw (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (R : ℕ) : Measure (Fin R → RunΩ E s) :=
  Measure.pi fun _ => finalLawTie hlst s v G hpos hV

/-- **High-probability version, tie-break `lst`.** -/
theorem main_faithful_whp_tie (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : Measurable work) (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawTie hlst s v G hpos hV) ≤ W) (d : ℝ) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      (∀ ω, G.minCut ≤ finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      1 - (Fintype.card V : ℝ) ^ (-d) ≤
        (tieRepLaw hlst s v G hpos hV (repCount d (Fintype.card V))).real
          {ω | finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω = G.minCut} := by
  set R := repCount d (Fintype.card V)
  have hR := repCount_pos d (Fintype.card V)
  refine ⟨fun ω => ?_, fun ω => le_inf' _ _ fun j _ => minCut_le_finalOut G hV r s work W (ω j),
    ?_⟩
  · obtain ⟨j, -, hj⟩ := exists_mem_eq_inf'
      (⟨⟨0, hR⟩, mem_univ _⟩ : (univ : Finset (Fin R)).Nonempty)
      fun j => finalOut G hV r s work W (ω j)
    rw [finalRepOut, hj]
    exact finalOut_isCut G hV r s work W (ω j)
  · have hset : {ω : Fin R → RunΩ E s | finalRepOut G hV r s work W hR ω = G.minCut} =
        {ω | ∃ j, ω j ∈ {ω' : RunΩ E s | finalOut G hV r s work W ω' = G.minCut}} := by
      ext ω; simp only [Set.mem_ofPred_eq]; exact finalRepOut_eq_iff G hV r s work W hR ω
    rw [hset, tieRepLaw]
    have h1 := pi_some_success_third (finalLawTie hlst s v G hpos hV)
      (measurableSet_finalOut_eq G hV r s work W hwm)
      (main_faithful_all_tie hlst s v G hpos hV r work W hwm.aemeasurable hW0 hWt hW).2.2 R
    have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV.le
    have h2 := third_pow_le_rpow hn (le_repCount d (Fintype.card V))
    linarith

/-- **At the paper's depth** `s = s(n) ≤ log* n + 1`, tie-break `lst`. -/
theorem main_faithful_depth_tie (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E (depth (Fintype.card V)) → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawTie hlst (depth (Fintype.card V)) v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawTie hlst (depth (Fintype.card V)) v G hpos hV) ≤ W) :
    depth (Fintype.card V) ≤ logStar (Fintype.card V) + 1 ∧
      (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      2 / 3 < (finalLawTie hlst (depth (Fintype.card V)) v G hpos hV).real
        {ω | finalOut G hV r (depth (Fintype.card V)) work W ω = G.minCut} :=
  ⟨depth_le_logStar_add_one _,
    main_faithful_all_tie hlst (depth (Fintype.card V)) v G hpos hV r work W hwm hW0 hWt hW⟩

end Main

/-! ### The paper's tie-break: edge identifiers -/

section EdgeId

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **Main correctness theorem with the paper's tie-break** (simultaneous initial-tree insertions
ordered by edge identifier, `idL`), on graphs with edges `Fin m`. -/
theorem main_faithful_all_id (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ (Fin m) s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLawTie (mem_idL (m := m)) s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawTie (mem_idL (m := m)) s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawTie (mem_idL (m := m)) s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_faithful_all_tie mem_idL s v G hpos hV r work W hwm hW0 hWt hW

end EdgeId

end

end ExactMinCut.TieMain

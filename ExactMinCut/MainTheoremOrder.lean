import Mathlib
import ExactMinCut.MainTheoremStopExact
import ExactMinCut.Section10.LevelStopE4

/-!
# The faithful main theorem with the paper's edge-identifier order for simultaneous occurrences

`MainTheoremStopExact` proves the faithful main theorem for the algorithm whose step lists the
occurrences at one physical time edge by edge in the order `slotEdge`, defined through
`Fintype.equivFin` (a choice). Occurrences of different edges at one time do not commute, so this
order is part of the process. The paper breaks such ties deterministically by edge identifier.

This file proves the same main theorems for the step with an arbitrary occurrence order of the
form `σ ∘ slotEdge` (`σ : E ≃ E`), and in particular, on graphs with edges `Fin m`, for the
edge-identifier order `r ↦ r mod m` (`σ = sigmaOf eId`, `ord_eId`), with simultaneous tree
insertions also ordered by edge identifier (`TieBreak.idL`), both in the returned list and in the
stopping test.

**Method (transport by relabelling).** For `G' = relabelG G σ` (edge `a` of `G'` is edge `σ a` of
`G`):

* `relK σ P`: a forest kernel of `G` is turned into a forest kernel of `G'` (quotient laws
  relabelled along `σ⁻¹`, same guarantee), and `kerL_relK`: the kernel of `G'` on a list `l'`
  evaluated at `(Finset.map σ)⁻¹' A` equals the kernel of `G` on `l'.map (evMap σ)` at `A`.
* `selListAllO`: the uncapped selection rule with an explicit occurrence order; `selListAllO_lst`:
  the stopping test does not depend on the tree-tie listing; `selListAllO_relabel`: the selection
  on `G'` (relabelled grids, trees, times, counts), mapped by `evMap σ`, is the selection on `G`
  with occurrence order `σ ∘ ord`.
* `algLawSO`: the step law, a tree law of `G`; **`algLawSO_eq`**: its measure is exactly
  `algMeasureSO`, the algorithm's step with occurrence order `σ ∘ slotEdge` and tie listing `lst`
  written directly on `G` (cell law of `G`, selection on `G`, kernel of `G`).
* The three per-configuration bounds (`alg_cutSO`, `alg_49SO`, `alg_74SO`) are transported from
  `StopExact`'s bounds on `G'`; `algOuterSO_guarantee` is Theorem 9.9 for the step; the tower
  `lawAtOrd`; the main theorems `main_faithful_order_all`, `main_faithful_order_whp`,
  `main_faithful_order_depth`, and **`main_faithful_order_id`** (edge-identifier order for
  occurrences and for tree ties, edges `Fin m`).

As before, the sole remaining hypothesis of the main theorems is the expected-work bound.
-/

namespace ExactMinCut.OrderMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Probability
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStep ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.TieMain ExactMinCut.StopMain ExactMinCut.StopExact
  ExactMinCut.Section09.CompSched ExactMinCut.Section10.LevelStopE4 Real
open scoped ENNReal NNReal

noncomputable section

/-! ### Relabelling graphs, kernels and lifted laws -/

section Kernel

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E)

/-- `G` is the relabelling of `relabelG G σ` along `σ`. -/
lemma relabel_rel (H : Multigraph V E) : Relabel H (relabelG H σ) σ.toEmbedding :=
  ⟨fun _ => Or.inl rfl, fun _ => rfl, fun a ha => absurd (by simp) (ha (σ.symm a))⟩

variable {G : Multigraph V E} {p : ℝ}

/-- The two component setoids agree. -/
lemma jSetoid_relabel (F : Finset E) :
    jSetoid G (F.image σ) = jSetoid (relabelG G σ) F :=
  Setoid.ext fun u v => (joined_relabel G σ F u v).symm

/-- Spanning trees of a quotient depend only on the setoid. -/
lemma spanning_congr {s₁ s₂ : Setoid V} (h : s₁ = s₂) [i₁ : Fintype (Quotient s₁)]
    [i₂ : Fintype (Quotient s₂)] (T : Finset E) :
    (G.quotient (Quotient.mk s₁)).IsSpanningTree T ↔
      (G.quotient (Quotient.mk s₂)).IsSpanningTree T := by
  subst h
  obtain rfl := Subsingleton.elim i₁ i₂
  exact Iff.rfl

/-- Guarantees of a quotient law depend only on the setoid and the measure. -/
lemma guar_congr {s₁ s₂ : Setoid V} (h : s₁ = s₂) [i₁ : Fintype (Quotient s₁)]
    [d₁ : DecidableEq (Quotient s₁)] [i₂ : Fintype (Quotient s₂)] [d₂ : DecidableEq (Quotient s₂)]
    (L₁ : TreeLaw (G.quotient (Quotient.mk s₁))) (L₂ : TreeLaw (G.quotient (Quotient.mk s₂)))
    (hμ : L₁.μ = L₂.μ) (hg : HasCommonGuarantee _ L₁ p) : HasCommonGuarantee _ L₂ p := by
  subst h
  obtain rfl := Subsingleton.elim i₁ i₂
  obtain rfl := Subsingleton.elim d₁ d₂
  unfold HasCommonGuarantee HasGuarantees at hg ⊢
  rw [← hμ]
  exact hg

/-- The quotient of `G'` is the relabelling of the quotient of `G` (same setoid). -/
lemma relQ (s : Setoid V) [Fintype (Quotient s)] [DecidableEq (Quotient s)] :
    Relabel ((relabelG G σ).quotient (Quotient.mk s)) (G.quotient (Quotient.mk s))
      σ.symm.toEmbedding :=
  ⟨fun e => Or.inl (by simp [Multigraph.quotient, relabelG]),
    fun e => by simp [Multigraph.quotient, relabelG],
    fun a ha => absurd (by simp) (ha (σ a))⟩

/-- The kernel's law at `F.image σ`, read on the setoid of `G'`. -/
def castL (P : ForestKernel G p) (F : Finset E) :
    TreeLaw (G.quotient (Quotient.mk (jSetoid (relabelG G σ) F))) where
  μ := (P.law (F.image σ)).μ
  isProb := (P.law (F.image σ)).isProb
  spanning := (P.law (F.image σ)).spanning.mono fun T hT =>
    (spanning_congr (jSetoid_relabel σ F) T).1 hT

/-- **The forest kernel of `G` read on `relabelG G σ`.** -/
def relK (P : ForestKernel G p) : ForestKernel (relabelG G σ) p where
  law F := (relQ σ (G := G) (jSetoid (relabelG G σ) F)).law (castL σ P F)
  guar F := Relabel.guarantee (relQ σ (G := G) (jSetoid (relabelG G σ) F)) (castL σ P F)
    (guar_congr (jSetoid_relabel σ F) (P.law (F.image σ)) (castL σ P F) rfl (P.guar _))

lemma relK_mu (P : ForestKernel G p) (F : Finset E) :
    ((relK σ P).law F).μ = (P.law (F.image σ)).μ.map (Finset.map σ.symm.toEmbedding) := by
  rfl

/-- **Lifted laws under relabelling.** -/
lemma liftF_relK (P : ForestKernel G p) (l' : List (Event E)) (i : ℕ) (A : Set (Finset E)) :
    (liftF (relK σ P) l' i).μ ((Finset.map σ.toEmbedding) ⁻¹' A) =
      (liftF P (l'.map (evMap σ)) i).μ A := by
  set F' := forest (relabelG G σ) i l' with hF'
  have hF : F'.image σ = forest G i (l'.map (evMap σ)) := forest_relabel G σ i l'
  show (((relK σ P).law F').μ.map (F' ∪ ·)) _ =
    ((P.law (forest G i (l'.map (evMap σ)))).μ.map (forest G i (l'.map (evMap σ)) ∪ ·)) A
  rw [relK_mu, Measure.map_apply (measurable_finset_fun _) trivial,
    Measure.map_apply (measurable_finset_fun _) trivial,
    Measure.map_apply (measurable_finset_fun _) trivial, hF]
  congr 1
  ext T
  simp only [Set.mem_preimage]
  have : (F' ∪ T.map σ.symm.toEmbedding).map σ.toEmbedding =
      forest G i (l'.map (evMap σ)) ∪ T := by
    rw [← hF, Finset.map_union, Finset.map_eq_image]
    congr 1
    ext a; simp
  rw [this]

/-- **The step kernel under relabelling.** -/
lemma kerL_relK (K : ℕ) (P : ForestKernel G p) (l' : List (Event E)) (A : Set (Finset E)) :
    kerL K (relK σ P) l' ((Finset.map σ.toEmbedding) ⁻¹' A) = kerL K P (l'.map (evMap σ)) A := by
  unfold kerL
  simp only [liftF_relK]

end Kernel

/-! ### The uncapped selection with an explicit occurrence order -/

section Sel

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- **The algorithm's uncapped selection with occurrence order `ord`**, returned tie listing
`lst`, stopping-test tie listing `lstM`. -/
def selListAllO (ord : ℕ → E) (lst lstM : Finset E → List E) (G : Multigraph V E) (K : ℕ)
    (qc : ℝ) (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (c : E × ℝ → ℕ) : List (Event E) :=
  if h : ∃ n : ℕ, (meetTO ord lstM Γ Tr τ G K qc c ((n : ℝ) + 1)).Nonempty then
    selListO ord lst Γ Tr τ lstM G K qc c (((Nat.find h : ℕ) : ℝ) + 1)
  else []

/-- The existing uncapped selection is the case `ord = slotEdge`, stopping listing `toList`. -/
lemma selListAll_eq_O (lst : Finset E → List E) (G : Multigraph V E) (K : ℕ) (qc : ℝ)
    (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (c : E × ℝ → ℕ) :
    selListAll lst G K qc Γ Tr τ c =
      selListAllO slotEdge lst (fun s => s.toList) G K qc Γ Tr τ c := rfl

variable {ord : ℕ → E} {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ}

/-- **The state does not depend on the tree-tie listing.** -/
lemma stAtO_lst {lA lB : Finset E → List E} (hA : ∀ s a, a ∈ lA s ↔ a ∈ s)
    (hB : ∀ s a, a ∈ lB s ↔ a ∈ s) (G : Multigraph V E) (K : ℕ) (c : E × ℝ → ℕ) (p : ℝ) :
    stAtO ord lA Γ Tr τ G K c p = stAtO ord lB Γ Tr τ G K c p := by
  unfold stAtO evAlgO
  refine run_flatMap_congr G K _ _ _ (fun q st => ?_) _
  unfold evAtO
  rw [run_append, run_append]
  congr 1
  apply runEvents_trees_congr
  ext a
  simp [hA, hB]

lemma meetTO_lst {lA lB : Finset E → List E} (hA : ∀ s a, a ∈ lA s ↔ a ∈ s)
    (hB : ∀ s a, a ∈ lB s ↔ a ∈ s) (G : Multigraph V E) (K : ℕ) (qc : ℝ) (c : E × ℝ → ℕ) :
    meetTO ord lA Γ Tr τ G K qc c = meetTO ord lB Γ Tr τ G K qc c := by
  funext x
  unfold meetTO
  refine Finset.filter_congr fun p _ => ?_
  rw [stAtO_lst hA hB]

/-- **The selection does not depend on the stopping test's tie listing.** -/
lemma selListAllO_lst (lst : Finset E → List E) {lA lB : Finset E → List E}
    (hA : ∀ s a, a ∈ lA s ↔ a ∈ s) (hB : ∀ s a, a ∈ lB s ↔ a ∈ s) (G : Multigraph V E) (K : ℕ)
    (qc : ℝ) (c : E × ℝ → ℕ) :
    selListAllO ord lst lA G K qc Γ Tr τ c = selListAllO ord lst lB G K qc Γ Tr τ c := by
  have h := meetTO_lst (ord := ord) (Γ := Γ) (Tr := Tr) (τ := τ) hA hB G K qc c
  unfold selListAllO selListO
  rw [h]

/-- **The uncapped selection commutes with relabelling.** -/
theorem selListAllO_relabel (σ : E ≃ E) (G : Multigraph V E) (K : ℕ) (ord : ℕ → E)
    (lst lstM : Finset E → List E) (qc : ℝ) (c : E × ℝ → ℕ) :
    (selListAllO ord (lstr σ lst) (lstr σ lstM) (relabelG G σ) K qc (fun b => Γ (σ b))
        (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b)) (permC σ c)).map (evMap σ) =
      selListAllO (fun r => σ (ord r)) lst lstM G K qc Γ Tr τ c := by
  have hT : ∀ x, meetTO ord (lstr σ lstM) (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
      (fun b => τ (σ b)) (relabelG G σ) K qc (permC σ c) x =
        meetTO (fun r => σ (ord r)) lstM Γ Tr τ G K qc c x :=
    fun x => meetTO_relabel σ G K ord lstM qc c x
  unfold selListAllO
  by_cases h : ∃ n : ℕ, (meetTO (fun r => σ (ord r)) lstM Γ Tr τ G K qc c ((n : ℝ) + 1)).Nonempty
  · have h' : ∃ n : ℕ, (meetTO ord (lstr σ lstM) (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
        (fun b => τ (σ b)) (relabelG G σ) K qc (permC σ c) ((n : ℝ) + 1)).Nonempty := by
      obtain ⟨n, hn⟩ := h; exact ⟨n, by rw [hT]; exact hn⟩
    rw [dite_eq_left h', dite_eq_left h]
    have hfind : Nat.find h' = Nat.find h := Nat.find_congr' (fun {n} => by rw [hT])
    rw [hfind, selListO_relabel]
  · have h' : ¬ ∃ n : ℕ, (meetTO ord (lstr σ lstM) (fun b => Γ (σ b))
        (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b)) (relabelG G σ) K qc (permC σ c)
        ((n : ℝ) + 1)).Nonempty := by
      rintro ⟨n, hn⟩; exact h ⟨n, by rw [← hT]; exact hn⟩
    rw [dite_eq_right h', dite_eq_right h]
    rfl

end Sel

/-! ### The step with occurrence order `σ ∘ slotEdge` -/

section Step

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ}

/-- **The algorithm's step measure with occurrence order `ord`** (tie listing `lst` for the
returned list and the stopping test), written directly on `G`: cell law of `G`, selection on `G`,
predecessor kernel of `G`. -/
def algMeasureSO (ord : ℕ → E) (lst : Finset E → List E) (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ)
    (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) : Measure (Finset E) :=
  Measure.sum fun T : Finset E =>
    (∫⁻ ω, kerL K P (selListAllO ord lst lst G K qc Γ Tr τ ω) {T} ∂(cellLaw Γ G.cap)) •
      Measure.dirac T

lemma algMeasureSO_single (ord : ℕ → E) (lst : Finset E → List E) (K : ℕ) (qc : ℝ)
    (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) (T : Finset E) :
    algMeasureSO ord lst K qc Γ Tr τ P {T} =
      ∫⁻ ω, kerL K P (selListAllO ord lst lst G K qc Γ Tr τ ω) {T} ∂(cellLaw Γ G.cap) := by
  unfold algMeasureSO
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top), tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _
    (MeasurableSpace.measurableSet_top)]
  rw [Finset.sum_eq_single T]
  · simp
  · intro b _ hb; simp [Set.indicator, hb]
  · intro h; exact absurd (Finset.mem_univ T) h

/-- **The step law with occurrence order `σ ∘ slotEdge`**, a tree law of `G` (constructed through
the relabelled graph; `algLawSO_eq` identifies its measure with `algMeasureSO`). -/
def algLawSO (lst : Finset E → List E) (hK : 1 ≤ K)
    (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (qc : ℝ) (Tr : Finset E) (τ : E → ℝ)
    (P : ForestKernel G p) : TreeLaw G :=
  (relabel_rel σ G).law (algLawSA (lstr σ lst) (G := relabelG G σ) hK
    (Γ := fun b => Γ (σ b)) (fun a => hΓ (σ a)) qc (Tr.map σ.symm.toEmbedding)
    (fun b => τ (σ b)) (relK σ P))

variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

include hlst in
/-- **The step law is the algorithm's step with occurrence order `σ ∘ slotEdge`**, on every set. -/
theorem algLawSO_apply (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (qc : ℝ)
    (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) (A : Set (Finset E)) :
    (algLawSO σ lst hK hΓ qc Tr τ P).μ A =
      ∫⁻ c, kerL K P (selListAllO (fun r => σ (slotEdge r)) lst lst G K qc Γ Tr τ c) A
        ∂(cellLaw Γ G.cap) := by
  show ((algLawSA (lstr σ lst) (G := relabelG G σ) hK (Γ := fun b => Γ (σ b))
    (fun a => hΓ (σ a)) qc (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b)) (relK σ P)).μ.map
      (Finset.map σ.toEmbedding)) A = _
  rw [Measure.map_apply (measurable_finset_fun _) trivial]
  show algMeasureSA (lstr σ lst) K qc (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
    (fun b => τ (σ b)) (relK σ P) _ = _
  rw [algMeasureSA_apply (lstr σ lst) (fun a => hΓ (σ a)) (mesh_lt_one hK) K qc (relK σ P)]
  have hcap : (relabelG G σ).cap = fun b => G.cap (σ b) := rfl
  rw [hcap, ← cellLaw_relabel σ, lintegral_map_equiv]
  refine lintegral_congr fun c => ?_
  rw [permCEquiv_apply, kerL_relK, selListAll_eq_O]
  conv_lhs => rw [← lstr_lstr_symm σ (fun s : Finset E => s.toList)]
  rw [selListAllO_relabel σ G K slotEdge lst,
    selListAllO_lst lst (mem_lstr σ.symm (lst := fun s : Finset E => s.toList)
      (fun s a => Finset.mem_toList)) hlst]

include hlst in
/-- **The step law's measure is `algMeasureSO`.** -/
theorem algLawSO_eq (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (qc : ℝ)
    (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) :
    (algLawSO σ lst hK hΓ qc Tr τ P).μ =
      algMeasureSO (fun r => σ (slotEdge r)) lst K qc Γ Tr τ P := by
  refine Measure.ext_iff_singleton.2 fun T => ?_
  rw [algLawSO_apply σ hlst, algMeasureSO_single]

lemma map_inter_rel (T B : Finset E) :
    T.map σ.toEmbedding ∩ B = (T ∩ B.map σ.symm.toEmbedding).map σ.toEmbedding := by
  ext a; simp [Finset.mem_map_equiv]

lemma capOf_rel (B : Finset E) :
    (relabelG G σ).capOf (B.map σ.symm.toEmbedding) = G.capOf B := by
  unfold Multigraph.capOf
  rw [Finset.sum_map]
  simp [relabelG]

variable [Nonempty V] (hK : 1 ≤ K) (hKn : 1000 ≤ K)
  (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
  (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR : 1 ≤ R)
  (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
  {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) {Tr : Finset E} {τ : E → ℝ}
  (hτ : ∀ f ∈ Tr, 0 < τ f)

omit [Nonempty V] in
lemma hlam_rel (hlam : 0 < G.minCut) : 0 < (relabelG G σ).minCut := by
  rw [minCut_relabel]; exact hlam

omit [Nonempty V] in
lemma hτ_rel (hτ : ∀ f ∈ Tr, 0 < τ f) :
    ∀ f ∈ Tr.map σ.symm.toEmbedding, 0 < τ (σ f) := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hf
  simpa using hτ g hg

omit [Nonempty V] in
lemma mem_filter_rel {x : ℝ} {e : E}
    (he : e ∈ (Tr.map σ.symm.toEmbedding).filter fun f => τ (σ f) ≤ x) :
    σ e ∈ Tr.filter fun f => τ f ≤ x := by
  obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 he1
  simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at he2 ⊢
  exact Finset.mem_filter.2 ⟨hg, he2⟩

include hlst hKn hlam hp hp1 hR hbudget hq hτ in
theorem alg_cutSO {C : Finset V} (hC : G.IsMinCut C)
    (hTr : ∀ e ∈ Tr.filter (fun f => τ f ≤ xT K G.minCut), ¬G.Crosses C e) :
    p / 200 - 2 * (p / 10000) ≤
      (algLawSO σ lst hK hΓ qc Tr τ P).μ.real {T | (T ∩ G.boundary C).card ≤ 2} := by
  have h := alg_cutSA (G := relabelG G σ) (mem_lstr σ hlst) hK hKn (fun a => hΓ (σ a))
    (hlam_rel σ hlam) (relK σ P) hp hp1 hR hbudget hq (hτ_rel σ hτ)
    ((relabel_rel σ G).isMinCut hC) (fun e he hcr => hTr (σ e)
      (by rw [← minCut_relabel G σ]; exact mem_filter_rel σ he) hcr)
  unfold algLawSO
  rw [Relabel.law_real]
  convert h using 2
  ext T
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [(relabel_rel σ G).boundary, ← Finset.map_inter, Finset.card_map]

include hlst hKn hlam hp hp1 hR hbudget hq hτ in
theorem alg_49SO {B : Finset E} (hB : G.capOf B ≤ 49 / 100 * G.minCut)
    (hTr : ∀ e ∈ Tr.filter (fun f => τ f ≤ xT K G.minCut), e ∉ B) :
    p / 200 - 2 * (p / 10000) ≤ (algLawSO σ lst hK hΓ qc Tr τ P).μ.real {T | Disjoint T B} := by
  have h := alg_49SA (G := relabelG G σ) (mem_lstr σ hlst) hK hKn (fun a => hΓ (σ a))
    (hlam_rel σ hlam) (relK σ P) hp hp1 hR hbudget hq (hτ_rel σ hτ)
    (B := B.map σ.symm.toEmbedding) (by rw [capOf_rel, minCut_relabel]; exact hB)
    (fun e he heB => hTr (σ e) (by rw [← minCut_relabel G σ]; exact mem_filter_rel σ he)
      (by simpa [Finset.mem_map_equiv] using heB))
  unfold algLawSO
  rw [Relabel.law_real]
  convert h using 2
  ext T
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, map_inter_rel,
    Finset.map_eq_empty]

include hlst hKn hlam hp hp1 hR hbudget hq hτ in
theorem alg_74SO {B : Finset E} (hB : G.capOf B ≤ 74 / 100 * G.minCut)
    (hTr : ∀ e ∈ Tr.filter (fun f => τ f ≤ xT K G.minCut), e ∉ B) :
    p / 200 - 2 * (p / 10000) ≤
      (algLawSO σ lst hK hΓ qc Tr τ P).μ.real {T | (T ∩ B).card ≤ 1} := by
  have h := alg_74SA (G := relabelG G σ) (mem_lstr σ hlst) hK hKn (fun a => hΓ (σ a))
    (hlam_rel σ hlam) (relK σ P) hp hp1 hR hbudget hq (hτ_rel σ hτ)
    (B := B.map σ.symm.toEmbedding) (by rw [capOf_rel, minCut_relabel]; exact hB)
    (fun e he heB => hTr (σ e) (by rw [← minCut_relabel G σ]; exact mem_filter_rel σ he)
      (by simpa [Finset.mem_map_equiv] using heB))
  unfold algLawSO
  rw [Relabel.law_real]
  convert h using 2
  ext T
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [map_inter_rel, Finset.card_map]

end Step

/-! ### The step with all initial trees and uncapped priorities -/

section Outer

variable {V : Type} {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Nonempty E]
variable (σ : E ≃ E) {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ}
  (lst : Finset E → List E)

/-- **The recursive step with occurrence order `σ ∘ slotEdge`**: all predecessor tree edges `T₀`
as initial trees at their priority times, priorities from (12)'s law. -/
def algOuterSO (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hpos : ∀ a, 0 < G.cap a) (qc : ℝ) (T₀ : Finset E) (P : ForestKernel G p) : TreeLaw G :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  pmfMix (nuU G.cap hpos) (fun ω => algLawSO σ lst hK hΓ qc T₀ (timesU G.cap K ω) P)

variable {lst} in
/-- **Theorem 9.9 for the step with occurrence order `σ ∘ slotEdge`.** -/
theorem algOuterSO_guarantee (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) [Nonempty V] (hK : 1 ≤ K)
    (hKn : 1000 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
    (hpos : ∀ a, 0 < G.cap a) (T₀ : Finset E) (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) :
    HasCommonGuarantee G (algOuterSO σ lst hK hΓ hpos qc T₀ P) (p / 1000) := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  have hnum : p / 1000 ≤ 998 / 1000 * (p / 200 - 2 * (p / 10000)) := by nlinarith
  have hK0 : 0 < K := by omega
  have hτ : ∀ ω, ∀ f ∈ T₀, 0 < timesU G.cap K ω f := fun ω f _ => timesU_pos hK hpos ω f
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun C hC => ?_⟩
  · have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) B)
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ B hBl).trans (ite_conv _ _ _ _)))
    exact alg_49SO σ hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hB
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
    exact alg_74SO σ hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hB'
      (fun e he heB => Finset.disjoint_left.1 hg he heB)
  · have hBC : ∑ b ∈ univ.filter (G.Crosses C), G.cap b ≤ G.minCut := le_of_eq hC.2
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) (univ.filter (G.Crosses C)))
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ _ hBC).trans (ite_conv _ _ _ _)))
    exact alg_cutSO σ hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hC
      (fun e he hcr => Finset.disjoint_left.1 hg he (by simp [hcr]))

end Outer

/-! ### The tower -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (σ : E ≃ E)
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- The step at depth `r` with occurrence order `σ ∘ slotEdge` and tie listing `lst`. -/
def algStepSO (lst : Finset E → List E) (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E)
    (hH : Good H) : TreeLaw H :=
  algOuterSO σ lst (one_le_Kof s r v) (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v))
    (fun _ => grid_ok _ (one_le_Kof s r v)) hH.2.1 (qcOf W s r v) T₀ (kernelOf prev hH)

include hlst in
lemma algStepSO_guarantee (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H (algStepSO σ lst T₀ s r v prev H hH) (targetProb (r + 1)) := by
  have hb := step_budget.choose_spec.2 s r (v r) hrs (targetProb r) le_rfl
  have hg := algOuterSO_guarantee σ hlst (one_le_Kof s r v) (Kof_ge s r v)
    (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v)) (fun _ => grid_ok _ (one_le_Kof s r v))
    hlam hH.2.1 T₀ (kernelOf prev hH) (targetProb_pos r).le (targetProb_le_one r)
    (one_le_Rof v hrs) (by unfold Kof Rof; exact hb) (qc := qcOf W s r v) le_rfl
  rw [targetProb_succ]
  exact hg

/-- One recursive step on families, occurrence order `σ ∘ slotEdge`. -/
def stepFamSO (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨mixLaw (prev W H hH).1 (fun T₀ => algStepSO σ lst T₀ s r v prev H hH),
      mixLaw_guarantee _ _ fun T₀ => algStepSO_guarantee σ hlst T₀ s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam),
      diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

/-- **The algorithm's laws by depth with occurrence order `σ ∘ slotEdge`**: completed-prefix
Section 6 base, then the faithful step at every level. -/
def lawAtOrd (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFamLitAlg
  | r + 1, _ => stepFamSO σ hlst s r v (by omega) (lawAtOrd s v r (by omega))

theorem lawAtOrd_succ_of_pos (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAtOrd σ hlst s v (r + 1) h W H hH).1 =
      mixLaw (lawAtOrd σ hlst s v r (by omega) W H hH).1
        (fun T₀ => algStepSO σ lst T₀ s r v (lawAtOrd σ hlst s v r (by omega)) H hH) := by
  show (stepFamSO σ hlst s r v _ (lawAtOrd σ hlst s v r _) W H hH).1 = _
  unfold stepFamSO
  simp only [hlam, ↓reduceDIte]

end Tower

/-! ### The main theorems -/

section Main

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable (σ : E ≃ E) {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- The tree law at depth `s`, occurrence order `σ ∘ slotEdge`, tie listing `lst`. -/
def mainLawOrd (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtOrd σ hlst s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawOrd_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawOrd σ hlst s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact (lawAtOrd σ hlst s v s le_rfl V G _).2

theorem main_correctness_order (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawOrd σ hlst s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawOrd σ hlst s v G hpos hlam) (mainLawOrd_guarantee σ hlst s v G hpos hlam)
    hmin hlam (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  exact ⟨h1, h2, h5⟩

theorem main_correctness_order_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawOrd σ hlst s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawOrd σ hlst s v G hpos hlam) (trialsCount s)) ≤ W) :
    2 / 3 < (trials G (mainLawOrd σ hlst s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨-, -, h5⟩ := main_correctness_order σ hlst s v G hpos hlam r
  set μ := trials G (mainLawOrd σ hlst s v G hpos hlam) (trialsCount s)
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

/-- The complete procedure's law, occurrence order `σ ∘ slotEdge`, tie listing `lst`. -/
noncomputable def finalLawOrd (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (finalLawOrd σ hlst s v G hpos hV) := by
  unfold finalLawOrd; split_ifs <;> infer_instance

/-- **Main correctness theorem with occurrence order `σ ∘ slotEdge`.** For every multigraph with
positive capacities and at least two vertices, the complete capped procedure always returns the
capacity of a nontrivial cut (hence `≥ λ`) and returns `λ` with probability `> 2/3`, given only the
expected-work bound. -/
theorem main_faithful_order_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawOrd σ hlst s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawOrd σ hlst s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawOrd σ hlst s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} := by
  refine ⟨finalOut_isCut G hV r s work W, minCut_le_finalOut G hV r s work W, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hL : finalLawOrd σ hlst s v G hpos hV =
        trials G (mainLawOrd σ hlst s v G hpos hlam) (trialsCount s) := by
      rw [finalLawOrd, dite_eq_left h]
    rw [hL] at hwm hW
    have hm := main_correctness_order_cap σ hlst s v G hpos hlam r work W hwm hW0 hWt hW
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

/-- `R` independent repetitions, occurrence order `σ ∘ slotEdge`. -/
noncomputable def orderRepLaw (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (R : ℕ) : Measure (Fin R → RunΩ E s) :=
  Measure.pi fun _ => finalLawOrd σ hlst s v G hpos hV

/-- **High-probability version** with occurrence order `σ ∘ slotEdge`. -/
theorem main_faithful_order_whp (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : Measurable work) (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawOrd σ hlst s v G hpos hV) ≤ W) (d : ℝ) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      (∀ ω, G.minCut ≤ finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      1 - (Fintype.card V : ℝ) ^ (-d) ≤
        (orderRepLaw σ hlst s v G hpos hV (repCount d (Fintype.card V))).real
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
    rw [hset, orderRepLaw]
    have h1 := pi_some_success_third (finalLawOrd σ hlst s v G hpos hV)
      (measurableSet_finalOut_eq G hV r s work W hwm)
      (main_faithful_order_all σ hlst s v G hpos hV r work W hwm.aemeasurable hW0 hWt
        hW).2.2 R
    have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV.le
    have h2 := third_pow_le_rpow hn (le_repCount d (Fintype.card V))
    linarith

/-- **At the paper's depth** `s = s(n) ≤ log* n + 1`, occurrence order `σ ∘ slotEdge`. -/
theorem main_faithful_order_depth (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ E (depth (Fintype.card V)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLawOrd σ hlst (depth (Fintype.card V)) v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawOrd σ hlst (depth (Fintype.card V)) v G hpos hV) ≤ W) :
    depth (Fintype.card V) ≤ logStar (Fintype.card V) + 1 ∧
      (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      2 / 3 < (finalLawOrd σ hlst (depth (Fintype.card V)) v G hpos hV).real
        {ω | finalOut G hV r (depth (Fintype.card V)) work W ω = G.minCut} :=
  ⟨depth_le_logStar_add_one _,
    main_faithful_order_all σ hlst (depth (Fintype.card V)) v G hpos hV r work W hwm hW0 hWt
      hW⟩

end Main

/-! ### The paper's order: edge identifiers for occurrences and for tree ties -/

section EdgeId

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- The occurrence order of `σ = sigmaOf eId` is the edge-identifier order `r ↦ r mod m`. -/
theorem ord_eId (r : ℕ) :
    ((sigmaOf (LevelStopE.eId (m := m)) (slotEdge r) : Fin m) : ℕ) = r % m := by
  rw [sigma_slotEdge]
  exact LevelStopE.slotEdgeE_eId r

/-- **Main correctness theorem in the paper's deterministic order**: simultaneous occurrences
listed by edge identifier (`ord_eId`) and simultaneous tree insertions ordered by edge identifier
(`idL`), in the returned list and in the stopping test; edges `Fin m`. The step's measure is the
algorithm's (`algLawSO_eq`). -/
theorem main_faithful_order_id (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ (Fin m) s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work
      (finalLawOrd (sigmaOf LevelStopE.eId) (mem_idL (m := m)) s v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawOrd (sigmaOf LevelStopE.eId) (mem_idL (m := m)) s v G hpos hV)
      ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 <
        (finalLawOrd (sigmaOf LevelStopE.eId) (mem_idL (m := m)) s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_faithful_order_all (sigmaOf LevelStopE.eId) mem_idL s v G hpos hV r work W hwm hW0 hWt
    hW

end EdgeId

end

end ExactMinCut.OrderMain

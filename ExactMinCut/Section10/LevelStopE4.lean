import Mathlib
import ExactMinCut.Section10.LevelStopE3

/-!
# The explicit-order machine level against the faithful step on `G` itself

`LevelStopE3.levelStopE_close` compares the explicit-order machine level (slot-edge table the
identity, or any computable enumeration `e`) with the slot level of the *relabelled* schedule
`relabelS σ S` (`σ = sigmaOf e`), and `LevelStopProg.levelStop_faithful` compares such a level with
the faithful stop-exact step of the graph it runs on. This file transports the comparison back to
the original graph `G`.

**The order of simultaneous events.** In the faithful step `selListL lst G …`
(`MainTheoremStop`), the occurrences at one time are listed edge by edge in the order
`slotEdge`, which is defined through `Fintype.equivFin` (a choice), and ties among simultaneous
tree insertions are broken by `lst`. Within one time, occurrences of different edges do not
commute, so this order is part of the definition of the process. Relabelling by `σ` turns the
order `slotEdge` into `σ ∘ slotEdge = slotEdgeE e`; for the identity enumeration `eId` this is the
edge-identifier order `r ↦ r mod m` (`LevelStopE.slotEdgeE_eId`). So the explicit-order machine is
compared with the faithful step on `G` whose occurrence order is the edge-identifier order — the
paper's "deterministic tie order" — and whose tree-tie listing is any prescribed `lst` (for
example the edge-identifier order `TieBreak.idL`).

**Contents.**

* `evAtO`, `evAlgO`, `stAtO`, `meetTO`, `selListO`: the faithful step with an explicit occurrence
  order `ord` (and separate tree-tie listings for the stopping test and for the returned list);
  `selListL_eq_O`: the existing `selListL` is the case `ord = slotEdge`, test listing `toList`.
* `permC σ`: the coordinate permutation `c ↦ c ∘ (σ × id)` of the cell counts, a measurable
  equivalence (`permCEquiv`); `cellLaw_relabel`: the cell law of the relabelled grids and
  capacities is the image of the cell law under it.
* `selListO_relabel`: the faithful selection on `relabelG G σ` with relabelled parameters and
  permuted counts is mapped by `evMap σ` to the faithful selection on `G` with occurrence order
  `σ ∘ ord`; with `forest_relabel` the selected forests correspond.
* `faithful_transport`: the faithful step's expectation on `relabelG G σ` equals the faithful
  step's expectation on `G` (occurrence order `σ ∘ slotEdge`), for every functional of the index and
  the selected forest.
* **`levelStopE_faithful`**: the explicit-order machine level (its output law, the reader map of
  `levelStopE_close` / `levelStopE_gOut_run`) is within `P[Bad] + P[¬Fits] + Σ_a cap a · t` of the
  faithful stop-exact step on `G` with occurrence order `slotEdgeE e` and tree-tie listing `lst`, in
  both directions, for every `[0,1]`-valued functional of (index, selected forest). The machine's
  schedule is the relabelled lumped schedule `relabelS σ⁻¹ (lumpSL …)`; its flags are the
  `σ`-images of the relabelled `selF` (`levelStopE_gOut_run`), which is what the functional reads.
-/

namespace ExactMinCut.Section10.LevelStopE4

open MeasureTheory Finset ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability
open ExactMinCut.Section09 ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak
open ExactMinCut.Section09.CompSched ExactMinCut.StopMain
open scoped NNReal ENNReal

noncomputable section

/-! ### The faithful step with an explicit occurrence order -/

section Order

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (ord : ℕ → E) (lst : Finset E → List E)
variable (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ)

/-- The events at time `p`, occurrences listed by `ord`, tree ties by `lst`. -/
def evAtO (c : E × ℝ → ℕ) (p : ℝ) : List (Event E) :=
  (lst (Tr.filter fun f => τ f = p)).map Event.tree ++
    (List.range (Fintype.card E)).flatMap fun r =>
      List.replicate (cv Γ c (ord r) p) (Event.occ (ord r))

/-- The event list up to `x` with occurrence order `ord` and tree ties `lst`. -/
def evAlgO (c : E × ℝ → ℕ) (x : ℝ) : List (Event E) :=
  (times Γ Tr τ c x).sort.flatMap (evAtO ord lst Γ Tr τ c)

/-- The state at time `p`. -/
def stAtO (G : Multigraph V E) (K : ℕ) (c : E × ℝ → ℕ) (p : ℝ) : PState E :=
  runEvents G K PState.empty (evAlgO ord lst Γ Tr τ c p)

open Classical in
/-- The event times `≤ x` meeting the bound. -/
def meetTO (G : Multigraph V E) (K : ℕ) (qc : ℝ) (c : E × ℝ → ℕ) (x : ℝ) : Finset ℝ :=
  (times Γ Tr τ c x).filter fun p => Meet G K qc (stAtO ord lst Γ Tr τ G K c p)

open Classical in
/-- The selected list with occurrence order `ord`, stopping-test listing `lstM` and returned
listing `lst`. -/
def selListO (lstM : Finset E → List E) (G : Multigraph V E) (K : ℕ) (qc : ℝ)
    (c : E × ℝ → ℕ) (x : ℝ) : List (Event E) :=
  if Meet G K qc PState.empty then []
  else if h : (meetTO ord lstM Γ Tr τ G K qc c x).Nonempty then
    evAlgO ord lst Γ Tr τ c ((meetTO ord lstM Γ Tr τ G K qc c x).min' h)
  else evAlgO ord lst Γ Tr τ c x

lemma evAlgL_eq_O (c : E × ℝ → ℕ) (x : ℝ) :
    evAlgL lst Γ Tr τ c x = evAlgO slotEdge lst Γ Tr τ c x := rfl

lemma evAlg_eq_O (c : E × ℝ → ℕ) (x : ℝ) :
    evAlg Γ Tr τ c x = evAlgO slotEdge (fun s => s.toList) Γ Tr τ c x := rfl

/-- **The existing selection is the case `ord = slotEdge`, stopping-test listing `toList`.** -/
lemma selListL_eq_O (G : Multigraph V E) (K : ℕ) (qc : ℝ) (c : E × ℝ → ℕ) (x : ℝ) :
    selListL lst G K qc Γ Tr τ c x =
      selListO slotEdge lst Γ Tr τ (fun s => s.toList) G K qc c x := by
  rfl

end Order

/-! ### Relabelling -/

section Relabel

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E)

/-- The coordinate permutation of the cell counts. -/
def permC (c : E × ℝ → ℕ) : E × ℝ → ℕ := fun q => c (σ q.1, q.2)

/-- Relabelled tree-tie listing. -/
def lstr (lst : Finset E → List E) (s : Finset E) : List E :=
  (lst (s.map σ.toEmbedding)).map σ.symm

lemma lstr_map (lst : Finset E → List E) (s : Finset E) :
    (lstr σ lst s).map σ = lst (s.map σ.toEmbedding) := by
  simp [lstr, List.map_map]

lemma mem_lstr {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (s : Finset E)
    (a : E) : a ∈ lstr σ lst s ↔ a ∈ s := by
  simp only [lstr, List.mem_map, hlst, Finset.mem_map_equiv]
  constructor
  · rintro ⟨b, hb, rfl⟩; simpa using hb
  · intro h; exact ⟨σ a, by simpa using h, by simp⟩

lemma lstr_lstr_symm (lst : Finset E → List E) :
    lstr σ (lstr σ.symm lst) = lst := by
  funext s
  simp only [lstr, List.map_map]
  have : (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by
    ext a; simp
  rw [this]
  have hc : (⇑σ.symm ∘ ⇑σ.symm.symm) = id := by funext a; simp
  rw [hc, List.map_id]

variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ}

lemma cv_relabel (c : E × ℝ → ℕ) (a : E) (p : ℝ) :
    cv (fun b => Γ (σ b)) (permC σ c) a p = cv Γ c (σ a) p := by
  simp [cv, permC]

lemma filter_relabel (p : ℝ) :
    ((Tr.map σ.symm.toEmbedding).filter fun f => τ (σ f) = p).map σ.toEmbedding =
      Tr.filter fun f => τ f = p := by
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨b, ⟨⟨c, hc, rfl⟩, hb⟩, rfl⟩
    simp only [Equiv.apply_symm_apply] at hb ⊢
    exact ⟨hc, hb⟩
  · rintro ⟨ha, hp⟩
    exact ⟨σ.symm a, ⟨⟨a, ha, rfl⟩, by simpa using hp⟩, by simp⟩

lemma evAtO_relabel (ord : ℕ → E) (lst : Finset E → List E) (c : E × ℝ → ℕ) (p : ℝ) :
    (evAtO ord (lstr σ lst) (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b))
        (permC σ c) p).map (evMap σ) =
      evAtO (fun r => σ (ord r)) lst Γ Tr τ c p := by
  simp only [evAtO, List.map_append, List.map_map, List.map_flatMap, List.map_replicate]
  congr 1
  · have : (evMap σ ∘ Event.tree) = (Event.tree ∘ σ) := by funext a; rfl
    rw [this, ← List.map_map, lstr_map, filter_relabel]

lemma occSet_relabel (c : E × ℝ → ℕ) (x : ℝ) :
    occSet (fun b => Γ (σ b)) (permC σ c) x = occSet Γ c x := by
  ext p
  simp only [occSet, Set.mem_ofPred_eq, permC]
  constructor
  · rintro ⟨hp, a, ha, hc⟩; exact ⟨hp, σ a, ha, hc⟩
  · rintro ⟨hp, a, ha, hc⟩; exact ⟨hp, σ.symm a, by simpa using ha, by simpa using hc⟩

lemma times_relabel (c : E × ℝ → ℕ) (x : ℝ) :
    times (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b)) (permC σ c) x =
      times Γ Tr τ c x := by
  unfold times
  congr 1
  · ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨b, ⟨⟨a, ha, rfl⟩, hb⟩, rfl⟩
      simp only [Equiv.apply_symm_apply] at hb ⊢
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      exact ⟨σ.symm a, ⟨⟨a, ha, rfl⟩, by simpa using hb⟩, by simp⟩
  · have h := occSet_relabel (Γ := Γ) σ c x
    split_ifs with h1 h2 h2
    · ext p; simp [Set.Finite.mem_toFinset, h]
    · exact absurd (h ▸ h1) h2
    · exact absurd (h.symm ▸ h2) h1
    · rfl

lemma evAlgO_relabel (ord : ℕ → E) (lst : Finset E → List E) (c : E × ℝ → ℕ) (x : ℝ) :
    (evAlgO ord (lstr σ lst) (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b))
        (permC σ c) x).map (evMap σ) =
      evAlgO (fun r => σ (ord r)) lst Γ Tr τ c x := by
  unfold evAlgO
  rw [times_relabel, List.map_flatMap]
  congr 1
  funext p
  exact evAtO_relabel σ ord lst c p

variable (G : Multigraph V E) (K : ℕ)

lemma stAtO_relabel (ord : ℕ → E) (lst : Finset E → List E) (c : E × ℝ → ℕ) (p : ℝ) :
    relabelSt σ (stAtO ord (lstr σ lst) (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
        (fun b => τ (σ b)) (relabelG G σ) K (permC σ c) p) =
      stAtO (fun r => σ (ord r)) lst Γ Tr τ G K c p := by
  unfold stAtO
  rw [runEvents_relabel, relabelSt_empty, evAlgO_relabel]

lemma meet_rel (qc : ℝ) (st : PState E) :
    Meet (relabelG G σ) K qc st ↔ Meet G K qc (relabelSt σ st) :=
  LevelStopE.meet_relabel G K σ qc st

lemma meetTO_relabel (ord : ℕ → E) (lst : Finset E → List E) (qc : ℝ) (c : E × ℝ → ℕ)
    (x : ℝ) :
    meetTO ord (lstr σ lst) (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b))
        (relabelG G σ) K qc (permC σ c) x =
      meetTO (fun r => σ (ord r)) lst Γ Tr τ G K qc c x := by
  classical
  unfold meetTO
  rw [times_relabel]
  apply Finset.filter_congr
  intro p _
  rw [meet_rel, stAtO_relabel]

/-- **The faithful selection commutes with relabelling.** -/
theorem selListO_relabel (ord : ℕ → E) (lstM lst : Finset E → List E) (qc : ℝ)
    (c : E × ℝ → ℕ) (x : ℝ) :
    (selListO ord (lstr σ lst) (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
        (fun b => τ (σ b)) (lstr σ lstM) (relabelG G σ) K qc (permC σ c) x).map (evMap σ) =
      selListO (fun r => σ (ord r)) lst Γ Tr τ lstM G K qc c x := by
  have hM : Meet (relabelG G σ) K qc PState.empty ↔ Meet G K qc PState.empty := by
    rw [meet_rel, relabelSt_empty]
  have hT := meetTO_relabel (Γ := Γ) (Tr := Tr) (τ := τ) σ G K ord lstM qc c x
  unfold selListO
  by_cases h0 : Meet G K qc PState.empty
  · rw [ite_eq_left (hM.2 h0), ite_eq_left h0]; rfl
  · rw [ite_eq_right (fun h => h0 (hM.1 h)), ite_eq_right h0]
    by_cases h1 : (meetTO (fun r => σ (ord r)) lstM Γ Tr τ G K qc c x).Nonempty
    · have h1' : (meetTO ord (lstr σ lstM) (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
          (fun b => τ (σ b)) (relabelG G σ) K qc (permC σ c) x).Nonempty := hT ▸ h1
      rw [dite_eq_left h1', dite_eq_left h1, evAlgO_relabel]
      congr 1
      simp only [hT]
    · have h1' : ¬ (meetTO ord (lstr σ lstM) (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
          (fun b => τ (σ b)) (relabelG G σ) K qc (permC σ c) x).Nonempty := hT ▸ h1
      rw [dite_eq_right h1', dite_eq_right h1, evAlgO_relabel]

end Relabel

/-! ### The cell law under the coordinate permutation -/

section Measure

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E)

/-- The coordinate permutation as a measurable equivalence. -/
def permCEquiv : (E × ℝ → ℕ) ≃ᵐ (E × ℝ → ℕ) where
  toFun := permC σ
  invFun := permC σ.symm
  left_inv c := by funext q; simp [permC]
  right_inv c := by funext q; simp [permC]
  measurable_toFun := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_pi_apply _

lemma permCEquiv_apply (c : E × ℝ → ℕ) : permCEquiv σ c = permC σ c := rfl

variable {Γ : E → Set ℝ} {cap : E → ℝ}

lemma cellMean_relabel (q : E × ℝ) :
    cellMean (fun b => Γ (σ b)) (fun b => cap (σ b)) q = cellMean Γ cap (σ q.1, q.2) := by
  simp [cellMean]

/-- **The cell law of the relabelled grids and capacities is the image of the cell law under the
coordinate permutation.** -/
theorem cellLaw_relabel :
    (cellLaw Γ cap).map (permCEquiv σ) = cellLaw (fun b => Γ (σ b)) (fun b => cap (σ b)) := by
  classical
  let πE : E × ℝ ≃ E × ℝ :=
    ⟨fun q => (σ q.1, q.2), fun q => (σ.symm q.1, q.2), fun q => by simp, fun q => by simp⟩
  unfold cellLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (permCEquiv σ).measurable
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : (permCEquiv σ) ⁻¹' Set.pi (s : Set (E × ℝ)) t =
      Set.pi ((s.map πE.toEmbedding : Finset (E × ℝ)) : Set (E × ℝ))
        (fun j => t (πE.symm j)) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map_equiv,
      permCEquiv_apply, permC]
    constructor
    · intro h j hj
      have h1 := h (πE.symm j) hj
      change c (πE (πE.symm j)) ∈ _ at h1
      rwa [Equiv.apply_symm_apply] at h1
    · intro h i hi
      have h1 := h (πE i) (by simpa using hi)
      rw [Equiv.symm_apply_apply] at h1
      exact h1
  have hpi := Measure.infinitePi_pi (μ := fun q => (poisPMF (cellMean Γ cap q)).toMeasure)
    (s := s.map πE.toEmbedding) (t := fun j => t (πE.symm j)) (fun j _ => ht _)
  rw [hpre]
  erw [hpi]
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  congr 2

end Measure

/-! ### Transport of the faithful step and the main comparison -/

section Main

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Section10.LevelProgram
  ExactMinCut.Section10.DepthProgram ExactMinCut.Section10.RecursionProgram
  ExactMinCut.Section10.LevelStopProg ExactMinCut.Section09.CountSampler
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section09.ProcessProgram

variable {n m : ℕ} [Nonempty (Fin m)]

lemma relabelS_symm (σ : Fin m ≃ Fin m) (S : Schedule (Fin m)) :
    relabelS σ (relabelS σ.symm S) = S := by
  cases S
  simp only [relabelS, List.map_map, Schedule.mk.injEq, true_and]
  constructor
  · funext b
    have : (σ.symm ∘ σ.symm.symm) = id := by funext a; simp
    rw [this, List.map_id]
  · funext b a
    simp

/-- **Transport of the faithful step.** For every functional of the index and the selected
forest, the faithful step's expectation on the relabelled graph (relabelled grids, trees, times,
capacities, tie listing; stopping-test listing `toList`) equals the faithful step's expectation on
`G` with occurrence order `σ ∘ slotEdge` and stopping-test listing `lstr σ.symm toList`. -/
theorem faithful_transport (σ : Fin m ≃ Fin m) (lst : Finset (Fin m) → List (Fin m))
    (Γ : Fin m → Set ℝ) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) (cap : Fin m → ℝ)
    (G : Multigraph (Fin n) (Fin m)) (K : ℕ) (qc x : ℝ)
    (φ : ℕ × Finset (Fin m) → ℝ≥0∞) :
    ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
        φ (i, (forest (relabelG G σ) i (selListL (lstr σ lst) (relabelG G σ) K qc
          (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b)) ω x)).image σ)
        ∂(cellLaw (fun b => Γ (σ b)) (fun b => cap (σ b))) =
      ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
        φ (i, forest G i (selListO (fun r => σ (slotEdge r)) lst Γ Tr τ
          (lstr σ.symm (fun s => s.toList)) G K qc c x)) ∂(cellLaw Γ cap) := by
  rw [← cellLaw_relabel σ, MeasureTheory.lintegral_map_equiv]
  refine lintegral_congr fun c => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [permCEquiv_apply, forest_relabel, selListL_eq_O]
  conv_lhs => rw [← lstr_lstr_symm σ (fun s : Finset (Fin m) => s.toList)]
  rw [selListO_relabel]

/-- **The explicit-order machine level against the faithful step on `G`.**

Let `σ = sigmaOf e` and let the machine run (in the order `e`, e.g. the identity table) with the
schedule `SG = relabelS σ⁻¹ S'`, where `S'` is the lumped schedule of the relabelled parameters;
`hm` is the machine's mean hypothesis in the order `e`. Then for every `[0,1]`-valued functional `φ`
of (index, selected forest), the machine's output law — read through the flags it writes, which are
the `σ`-images of `selF` of the relabelled data (`LevelStopE3.levelStopE_gOut_run`) — is within
`P[Bad] + P[¬Fits] + Σ_a cap a · t` of the faithful stop-exact step **on `G`** with occurrence order
`slotEdgeE e` and tree-tie listing `lst`, in both directions. -/
theorem levelStopE_faithful (e : Fin m ≃ Fin (Fintype.card (Fin m)))
    {lst : Finset (Fin m) → List (Fin m)} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
    {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {cap : Fin m → ℝ} {δ : ℝ}
    (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (G : Multigraph (Fin n) (Fin m)) (qc : ℝ)
    (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f)
    {K B Ev OB : ℕ} {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, ((relabelS (sigmaOf e).symm (lumpSL (lstr (sigmaOf e) lst)
        (fun b => Γ (sigmaOf e b)) (Tr.map (sigmaOf e).symm.toEmbedding)
        (fun b => τ (sigmaOf e b)) (fun b => cap (sigmaOf e b)) t)).mean
          (slotBatch (E := Fin m) k) (slotEdgeE e k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) (pos : ℕ) {w : ℕ} (hw2 : 2 < 2 ^ w)
    (φ : ℕ × Finset (Fin m) → ℝ≥0∞) (hφ : ∀ q, φ q ≤ 1) :
    let σ := sigmaOf e
    let Γ' : Fin m → Set ℝ := fun b => Γ (σ b)
    let Tr' := Tr.map σ.symm.toEmbedding
    let τ' : Fin m → ℝ := fun b => τ (σ b)
    let S' := lumpSL (lstr σ lst) Γ' Tr' τ' (fun b => cap (σ b)) t
    let G' := relabelG G σ
    let M := jx Γ' Tr' τ' t x
    let L := Fintype.card (Fin m) + M * Fintype.card (Fin m)
    let r := levelR K B y d L
    let ν := coins.map (gOut r pos (2 ^ w - 2)
      (fun z => Fits (relabelS σ (relabelS σ.symm S')) Ev OB z.2))
    let ε := coins (Bad r pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw S' K hK0 L)
        (fun z => ({z | ¬ Fits S' Ev OB z.2} : Set _).indicator 1 z)
    let g : Option (ℕ × List ℕ) → ℝ≥0∞ := fun o => o.elim 0 fun q =>
      φ (q.1, (selF G' S' q.2 (StopMain.bselS G' K qc S' M q.2) q.1).image σ)
    let algY := ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      φ (i, forest G i (selListO (slotEdgeE e) lst Γ Tr τ
        (lstr σ.symm (fun s => s.toList)) G K qc c x)) ∂(cellLaw Γ cap)
    ∫⁻ o, g o ∂ν ≤ algY + (ε + ENNReal.ofReal (∑ a, cap a * t)) ∧
      algY ≤ ∫⁻ o, g o ∂ν + (ε + ENNReal.ofReal (∑ a, cap a * t)) := by
  intro σ Γ' Tr' τ' S' G' M L r ν ε g algY
  have hσ : (fun r => σ (slotEdge r)) = slotEdgeE e := by
    funext k; exact sigma_slotEdge e k
  have hm' : ∀ k, (S'.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k := by
    intro k
    have h := hm k
    simp only [relabelS] at h
    rw [← sigma_slotEdge e k] at h
    simpa using h
  have hτ' : ∀ f ∈ Tr', t < τ' f := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hf
    simpa [τ'] using hτ g hg
  have hf : ∀ q : ℕ × List (Event (Fin m)), (fun q : ℕ × List (Event (Fin m)) =>
      φ (q.1, (forest G' q.1 q.2).image σ)) q ≤ 1 := fun q => hφ _
  obtain ⟨h1, h2⟩ := levelStop_faithful (w := w) (mem_lstr σ hlst) (fun a => hΓ (σ a)) hδ G' qc
    (fun a => hcap (σ a)) ht htx hτ' (K := K) (B := B) (Ev := Ev) (OB := OB) hy hd hm' hK0 hK
    pos hw2 (fun q => φ (q.1, (forest G' q.1 q.2).image σ)) hf
  have hsum : (∑ a, cap (σ a) * t) = ∑ a, cap a * t :=
    Equiv.sum_comp σ (fun a => cap a * t)
  have hν : ν = coins.map (gOut r pos (2 ^ w - 2) (fun z => Fits S' Ev OB z.2)) := by
    simp only [ν, relabelS_symm]
  have hY : algY = ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      φ (i, (forest G' i (selListL (lstr σ lst) G' K qc Γ' Tr' τ' ω x)).image σ)
        ∂(cellLaw Γ' (fun b => cap (σ b))) := by
    rw [faithful_transport σ lst Γ Tr τ cap G K qc x φ, hσ]
  rw [hν, hY, ← hsum]
  exact ⟨h1, h2⟩

end Main

end

end ExactMinCut.Section10.LevelStopE4

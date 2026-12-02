import Mathlib
import ExactMinCut.Section10.LevelFaith
import ExactMinCut.MainTheoremOrder

/-!
# The horizon gap: the faithful level at a fixed horizon against the all-time selection

`LevelFaith.levelStepM_close_faithful` compares the machine level with `stepFaith`, whose per-draw
law `faithLaw` selects with the stop-exact rule *capped at the horizon* `x = gIdx 1 D zx`
(`LevelStopE4.selListO … x`). The faithful step of the tower (`TowerMST.stepRef`,
`MSTMain.algStepMST`, `MSTMain.algOuterSel`, `OrderMain.algLawSO`) uses the *all-time* selection
`OrderMain.selListAllO`. This file closes that gap.

## Results

* Horizons with an explicit occurrence order (any `ord`, any stopping listing `lstM`):
  `meetTO_filter`, `min'_meetTO_eq`, **`meetTO_mono`** (met by `y` ⇒ met by every `x ≥ y`), and
  **`selListAllO_eq_selListO`** (the `O`-version of `StopExact.selListAll_eq_selListL`: the
  all-time selection equals the capped one whenever the bound is met by `x`). `selListO_lstM`: the
  capped selection does not depend on the stopping test's tie listing.
* **`sel_agree`** (the meeting event in the edge-identifier order): if the standard-order selected
  state of the relabelled graph `relabelG Gr σ` (`σ = sigmaOf eId`, trees filtered at `y`) meets the
  bound at horizon `y`, then for every `x ≥ y` the all-time selection of `Gr` in the edge-identifier
  order equals the capped one at `x` (the one `faithLaw` reads). The transfer goes through the
  relabelling identity `LevelStopE4.meetTO_relabel`, not through a commutation of simultaneous
  occurrences (those do not commute in general).
* `selA`, `allW`, **`allLaw`**: the all-time faithful level law of one draw, as a measure on
  `Option (index, forest)`; `aem_selA` (measurability via `StopExact.aem_selListAll` on the
  relabelled graph), `lintegral_allLaw`, `allLaw_prob`.
* `innerK`, **`algLawSO_eq_bind`**: the step law `algLawSO (sigmaOf eId) idL` (the law inside
  `algOuterSel`/`algStepMST`/`stepRef`, fixed initial trees and times) is *exactly*
  `allLaw.bind (innerK P)`: the all-time level law followed by the inner call (the predecessor's
  tree on the quotient by the forest, lifted). So `allLaw` is the level part of `algLawSO`.
* **`sel_gap`** (any grids `Γ` of mesh `1/(1024K+1)`, e.g. `gridSet 1 (1024K)` or the per-edge
  paper grids `gridSet (L/τ_e) (1024K)` of `Bridge82.algOuterPaper`): for every `[0,1]`-valued
  function `g` of the selected list, its integrals under the cell law for the capped selection at
  `x ≥ xT K λ` and for the all-time selection differ by at most `4010 (R+1) K e^{-a₀K}`.
* **`faithLaw_close_all`**: `sel_gap` for `Γ = gridSet 1 (1024K)` as a law statement: for `D = 1024K`, `1000 ≤ K`, `λ > 0`, positive tree times,
  `n/(2R) ≤ qc`, `1 ≤ R` and `xT K λ ≤ x`,
  `Close (faithLaw … x) (allLaw …) (ofReal (4010 (R+1) K e^{-a₀K}))`. The bound is
  `StopExact.alg_meet` (with `p = 10000·q`) applied to the relabelled graph and transported along
  `cellLaw_relabel`.
* `κFA`, **`stepFaithAll`**: priorities from `priR m`, then `allLaw` of that draw (no horizon).
  **`stepFaith_close_all`**: `Close (stepFaith … zx) (stepFaithAll …) (ofReal q)` when
  `xT K λ ≤ gIdx 1 (1024K) zx`.
* **`levelStepM_close_all`**: the machine level (MST stage) is close to `stepFaithAll` with error
  `2·P[badPriH] + errSupF + ofReal (4010 (R+1) K e^{-a₀K})`, under the hypotheses of
  `levelStepM_close_faithful` with `D = 1024K`, plus `1000 ≤ K`, `λ > 0`, `1 ≤ R`, `n/(2R) ≤ qc`
  and the horizon condition `xT K Gr.minCut ≤ gIdx 1 (1024K) zx`.
-/

namespace ExactMinCut.Section10.HorizonGap

open Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
  ExactMinCut.StopMain ExactMinCut.StopExact ExactMinCut.OrderMain ExactMinCut.Section10.LevelStopE4
  ExactMinCut.Section10.AlgStep ExactMinCut.Section10.LevelFaith
open ExactMinCut.Section10.RecursionProgram (Close close_refl)
open scoped ENNReal

noncomputable section

/-! ## Horizons with an explicit occurrence order -/

section Horizon

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {ord : ℕ → E} {lstM : Finset E → List E} {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ}

/-- The meeting times up to `x` are those up to `X ≥ x` that are `≤ x`. -/
lemma meetTO_filter (G : Multigraph V E) (K : ℕ) (qc : ℝ) {c : E × ℝ → ℕ} {x X : ℝ}
    (hX : (occSet Γ c X).Finite) (hxX : x ≤ X) :
    meetTO ord lstM Γ Tr τ G K qc c x = (meetTO ord lstM Γ Tr τ G K qc c X).filter (· ≤ x) := by
  unfold meetTO
  rw [times_filter hX hxX, Finset.filter_comm]

/-- **Monotonicity in the horizon**: met by `y` implies met by every `x ≥ y`. -/
lemma meetTO_mono (G : Multigraph V E) (K : ℕ) (qc : ℝ) {c : E × ℝ → ℕ} {y x : ℝ}
    (hx : (occSet Γ c x).Finite) (hyx : y ≤ x)
    (h : (meetTO ord lstM Γ Tr τ G K qc c y).Nonempty) :
    (meetTO ord lstM Γ Tr τ G K qc c x).Nonempty := by
  obtain ⟨p, hp⟩ := h
  rw [meetTO_filter G K qc hx hyx] at hp
  exact ⟨p, (Finset.mem_filter.1 hp).1⟩

/-- The first meeting time does not depend on the horizon, once it is met. -/
lemma min'_meetTO_eq (G : Multigraph V E) (K : ℕ) (qc : ℝ) {c : E × ℝ → ℕ} {y X : ℝ}
    (hX : (occSet Γ c X).Finite) (hyX : y ≤ X) (h : (meetTO ord lstM Γ Tr τ G K qc c y).Nonempty) :
    (meetTO ord lstM Γ Tr τ G K qc c y).min' h =
      (meetTO ord lstM Γ Tr τ G K qc c X).min' (meetTO_mono G K qc hX hyX h) := by
  have he := meetTO_filter (ord := ord) (lstM := lstM) (Tr := Tr) (τ := τ) G K qc hX hyX
  have hsub : ∀ q, q ∈ meetTO ord lstM Γ Tr τ G K qc c y → q ∈ meetTO ord lstM Γ Tr τ G K qc c X :=
    by intro q hq; rw [he] at hq; exact (Finset.mem_filter.1 hq).1
  have hback : ∀ q, q ∈ meetTO ord lstM Γ Tr τ G K qc c X → q ≤ y →
      q ∈ meetTO ord lstM Γ Tr τ G K qc c y := by
    intro q hq hqy; rw [he]; exact Finset.mem_filter.2 ⟨hq, hqy⟩
  have hmy := Finset.min'_mem _ h
  have hy : (meetTO ord lstM Γ Tr τ G K qc c y).min' h ≤ y :=
    times_le (Finset.mem_filter.1 hmy).1
  have hmX := hsub _ hmy
  refine le_antisymm ?_ (Finset.min'_le _ _ hmX)
  exact Finset.min'_le _ _ (hback _ (Finset.min'_mem _ _) ((Finset.min'_le _ _ hmX).trans hy))

/-- **The all-time selection agrees with the capped one** (explicit occurrence order) whenever the
bound is met by `x` (or by the empty state). -/
theorem selListAllO_eq_selListO (lst : Finset E → List E) (G : Multigraph V E) (K : ℕ) (qc : ℝ)
    {c : E × ℝ → ℕ} (hf : ∀ n : ℕ, (occSet Γ c ((n : ℝ) + 1)).Finite) {x : ℝ}
    (hor : Meet G K qc PState.empty ∨ (meetTO ord lstM Γ Tr τ G K qc c x).Nonempty) :
    selListAllO ord lst lstM G K qc Γ Tr τ c = selListO ord lst Γ Tr τ lstM G K qc c x := by
  have hfin := occSet_finite_of_nat hf
  by_cases h0 : Meet G K qc PState.empty
  · unfold selListAllO selListO
    split_ifs <;> rfl
  have hne : (meetTO ord lstM Γ Tr τ G K qc c x).Nonempty := hor.resolve_left h0
  have hex : ∃ n : ℕ, (meetTO ord lstM Γ Tr τ G K qc c ((n : ℝ) + 1)).Nonempty := by
    refine ⟨⌈x⌉₊, meetTO_mono G K qc (hfin _) ?_ hne⟩
    have := Nat.le_ceil x; linarith
  unfold selListAllO
  rw [dite_eq_left hex]
  set y : ℝ := ((Nat.find hex : ℕ) : ℝ) + 1 with hy
  have hny : (meetTO ord lstM Γ Tr τ G K qc c y).Nonempty := Nat.find_spec hex
  set X : ℝ := max x y with hX
  have h1 := min'_meetTO_eq G K qc (hfin X) (le_max_right x y) hny
  have h2 := min'_meetTO_eq G K qc (hfin X) (le_max_left x y) hne
  unfold selListO
  rw [ite_eq_right h0, ite_eq_right h0, dite_eq_left hny, dite_eq_left hne, h1, h2]

/-- The capped selection does not depend on the stopping test's tie listing. -/
lemma selListO_lstM (lst : Finset E → List E) {lA lB : Finset E → List E}
    (hA : ∀ s a, a ∈ lA s ↔ a ∈ s) (hB : ∀ s a, a ∈ lB s ↔ a ∈ s) (G : Multigraph V E) (K : ℕ)
    (qc : ℝ) (c : E × ℝ → ℕ) (x : ℝ) :
    selListO ord lst Γ Tr τ lA G K qc c x = selListO ord lst Γ Tr τ lB G K qc c x := by
  unfold selListO
  rw [meetTO_lst hA hB G K qc c]

end Horizon

/-! ## The all-time selection in the edge-identifier order -/

section Agree

variable {n m : ℕ} [Nonempty (Fin m)]

/-- The edge-identifier relabelling. -/
abbrev σI (m : ℕ) : Fin m ≃ Fin m := sigmaOf (LevelStopE.eId (m := m))

lemma ordI : (fun r => σI m (slotEdge r)) = slotEdgeE (LevelStopE.eId (m := m)) :=
  funext fun r => sigma_slotEdge _ r

/-- **The meeting event transferred to the edge-identifier order.** If the standard-order selected
state of the relabelled graph (trees filtered at `y`) meets the bound at `y`, then for every
`x ≥ y` the all-time selection of `Gr` (edge-identifier occurrences, `idL` tie listings) is the
capped selection at `x` read by `faithLaw`. -/
theorem sel_agree (Gr : Multigraph (Fin n) (Fin m)) (K : ℕ) (qc : ℝ) (Γ : Fin m → Set ℝ)
    (Tr : Finset (Fin m)) (τ : Fin m → ℝ) (c : Fin m × ℝ → ℕ)
    (hf : ∀ n : ℕ, (occSet Γ c ((n : ℝ) + 1)).Finite) {x y : ℝ} (hyx : y ≤ x)
    (hM : Meet (relabelG Gr (σI m)) K qc (selStA (relabelG Gr (σI m)) K qc (fun b => Γ (σI m b))
      ((Tr.map (σI m).symm.toEmbedding).filter fun f => τ (σI m f) ≤ y) (fun b => τ (σI m b))
      (permC (σI m) c) y)) :
    selListAllO (slotEdgeE (LevelStopE.eId (m := m))) idL idL Gr K qc Γ Tr τ c =
      selListO (slotEdgeE (LevelStopE.eId (m := m))) idL Γ Tr τ
        (lstr (σI m).symm (fun s => s.toList)) Gr K qc c x := by
  set σ := σI m with hσ
  set G' := relabelG Gr σ
  set Γ' : Fin m → Set ℝ := fun b => Γ (σ b)
  set Tr' := Tr.map σ.symm.toEmbedding
  set τ' : Fin m → ℝ := fun b => τ (σ b)
  set c' := permC σ c
  have hfin := occSet_finite_of_nat hf
  have hocc : ∀ z, occSet Γ' c' z = occSet Γ c z := fun z => occSet_relabel σ c z
  have htl : ∀ s a, a ∈ (fun s : Finset (Fin m) => s.toList) s ↔ a ∈ s :=
    fun s a => Finset.mem_toList
  have hsel : selStA G' K qc Γ' Tr' τ' c' y =
      selStA G' K qc Γ' (Tr'.filter fun f => τ' f ≤ y) τ' c' y := by
    rw [← run_selListL htl, ← run_selListL htl, selListL_filter]
  have hor' := meet_of_selStA G' K qc (by rw [hocc]; exact hfin y) (hsel ▸ hM)
  have hT : meetT G' K qc Γ' Tr' τ' c' y =
      meetTO (slotEdgeE (LevelStopE.eId (m := m))) idL Γ Tr τ Gr K qc c y := by
    have h1 : meetT G' K qc Γ' Tr' τ' c' y =
        meetTO slotEdge (fun s => s.toList) Γ' Tr' τ' G' K qc c' y := rfl
    rw [h1, meetTO_lst htl (mem_lstr σ (fun s a => mem_idL s a)) G' K qc c',
      meetTO_relabel σ Gr K slotEdge idL qc c y, ordI]
  have hM0 : Meet G' K qc PState.empty ↔ Meet Gr K qc PState.empty := by
    rw [meet_rel, relabelSt_empty]
  have hor : Meet Gr K qc PState.empty ∨
      (meetTO (slotEdgeE (LevelStopE.eId (m := m))) idL Γ Tr τ Gr K qc c x).Nonempty := by
    rcases hor' with h | h
    · exact Or.inl (hM0.1 h)
    · rw [hT] at h
      exact Or.inr (meetTO_mono Gr K qc (hfin x) hyx h)
  rw [selListAllO_eq_selListO idL Gr K qc hf hor]
  exact selListO_lstM idL (fun s a => mem_idL s a)
    (mem_lstr σ.symm (lst := fun s : Finset (Fin m) => s.toList) htl) Gr K qc c x

end Agree

/-! ## The all-time faithful level law of one draw -/

section AllLaw

variable {n m : ℕ} [Nonempty (Fin m)]

/-- The all-time selected list (edge-identifier occurrences, `idL` tie listings): `algLawSO`'s. -/
def selA (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ) (qc : ℝ) (Tr : Finset (Fin m))
    (τ : Fin m → ℝ) (c : Fin m × ℝ → ℕ) : List (Event (Fin m)) :=
  selListAllO (slotEdgeE (LevelStopE.eId (m := m))) idL idL Gr K qc
    (fun _ : Fin m => gridSet 1 D) Tr τ c

variable {Gr : Multigraph (Fin n) (Fin m)} {D K : ℕ} {qc : ℝ} {Tr : Finset (Fin m)}
  {τ : Fin m → ℝ} {cap : Fin m → ℝ}

lemma selA_relabel (c : Fin m × ℝ → ℕ) :
    selA Gr D K qc Tr τ c =
      (selListAll (lstr (σI m) idL) (relabelG Gr (σI m)) K qc (fun _ : Fin m => gridSet 1 D)
        (Tr.map (σI m).symm.toEmbedding) (fun b => τ (σI m b)) (permC (σI m) c)).map
          (evMap (σI m)) := by
  have h := selListAllO_relabel (Γ := fun _ : Fin m => gridSet 1 D) (Tr := Tr) (τ := τ) (σI m) Gr
    K slotEdge idL idL qc c
  rw [ordI] at h
  unfold selA
  rw [← h, selListAll_eq_O]
  congr 1
  exact selListAllO_lst _ (mem_lstr (σI m) (fun s a => mem_idL s a))
    (fun s a => Finset.mem_toList) _ _ _ _

/-- **Every function of the all-time selection is a.e.-measurable.** -/
lemma aem_selA (hD : 1 ≤ D) (hcap : ∀ a, 0 ≤ cap a) (g : List (Event (Fin m)) → ℝ≥0∞) :
    AEMeasurable (fun c => g (selA Gr D K qc Tr τ c))
      (cellLaw (fun _ : Fin m => gridSet 1 D) cap) := by
  have hΓ : ∀ a : Fin m, IsGrid (1 / ((D : ℝ) + 1)) ((fun _ : Fin m => gridSet 1 D) a) :=
    fun _ => isGrid_gridSet one_pos hD
  have hδ : 1 / ((D : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have h1 := aem_selListAll (lst := lstr (σI m) idL) hΓ hδ (relabelG Gr (σI m)) K qc
    (Tr := Tr.map (σI m).symm.toEmbedding) (τ := fun b => τ (σI m b))
    (cap := fun b => cap (σI m b)) (fun a => hcap _) (fun l => g (l.map (evMap (σI m))))
  have e : cellLaw (fun _ : Fin m => gridSet 1 D) (fun b => cap (σI m b)) =
      (cellLaw (fun _ : Fin m => gridSet 1 D) cap).map (permCEquiv (σI m)) :=
    (cellLaw_relabel (Γ := fun _ : Fin m => gridSet 1 D) (cap := cap) (σI m)).symm
  rw [e, aemeasurable_map_equiv_iff] at h1
  have hfun : (fun c => g (selA Gr D K qc Tr τ c)) = (fun c' => g ((selListAll (lstr (σI m) idL)
      (relabelG Gr (σI m)) K qc (fun _ : Fin m => gridSet 1 D) (Tr.map (σI m).symm.toEmbedding)
      (fun b => τ (σI m b)) c').map (evMap (σI m)))) ∘ permCEquiv (σI m) :=
    funext fun c => by rw [Function.comp_apply, permCEquiv_apply, selA_relabel]
  rw [hfun]
  exact h1

/-- The weight of an outcome under the all-time law. -/
def allW (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ) (qc : ℝ) (Tr : Finset (Fin m))
    (τ : Fin m → ℝ) (cap : Fin m → ℝ) (o : Option (ℕ × Finset (Fin m))) : ℝ≥0∞ :=
  ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
    (if some (i, forest Gr i (selA Gr D K qc Tr τ c)) = o then (1 : ℝ≥0∞) else 0)
      ∂(cellLaw (fun _ : Fin m => gridSet 1 D) cap)

/-- **The all-time faithful level law** (index uniform in `K`, forest of the all-time stop-exact
selection, edge-identifier order), as a measure on `Option (index, forest)`. -/
def allLaw (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ) (qc : ℝ) (Tr : Finset (Fin m))
    (τ : Fin m → ℝ) (cap : Fin m → ℝ) : Measure (Option (ℕ × Finset (Fin m))) :=
  Measure.sum fun o => allW Gr D K qc Tr τ cap o • Measure.dirac o

/-- **Integrals against the all-time level law.** -/
theorem lintegral_allLaw (hD : 1 ≤ D) (hcap : ∀ a, 0 ≤ cap a)
    (F : Option (ℕ × Finset (Fin m)) → ℝ≥0∞) :
    ∫⁻ o, F o ∂(allLaw Gr D K qc Tr τ cap) =
      ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K, F (some (i, forest Gr i (selA Gr D K qc Tr τ c)))
        ∂(cellLaw (fun _ : Fin m => gridSet 1 D) cap) := by
  have haem : ∀ o, AEMeasurable (fun c => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      (if some (i, forest Gr i (selA Gr D K qc Tr τ c)) = o then (1 : ℝ≥0∞) else 0))
      (cellLaw (fun _ : Fin m => gridSet 1 D) cap) := fun o =>
    aem_selA hD hcap (fun L => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      (if some (i, forest Gr i L) = o then (1 : ℝ≥0∞) else 0))
  unfold allLaw
  rw [lintegral_sum_measure]
  have h1 : ∀ o, ∫⁻ a, F a ∂(allW Gr D K qc Tr τ cap o • Measure.dirac o) =
      ∫⁻ c, F o * ((K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
        (if some (i, forest Gr i (selA Gr D K qc Tr τ c)) = o then (1 : ℝ≥0∞) else 0))
          ∂(cellLaw (fun _ : Fin m => gridSet 1 D) cap) := by
    intro o
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm, allW,
      ← lintegral_const_mul'' _ (haem o)]
  simp_rw [h1]
  rw [← lintegral_tsum (fun o => (haem o).const_mul _)]
  refine lintegral_congr fun c => ?_
  have hpt : ∀ o, F o * ((K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      (if some (i, forest Gr i (selA Gr D K qc Tr τ c)) = o then (1 : ℝ≥0∞) else 0)) =
      (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
        (if some (i, forest Gr i (selA Gr D K qc Tr τ c)) = o then F o else 0) := by
    intro o
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hpt]
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_eq_single (some (i, forest Gr i (selA Gr D K qc Tr τ c)))
    (fun o ho => by simp [Ne.symm ho])]
  simp

lemma allLaw_prob (hD : 1 ≤ D) (hcap : ∀ a, 0 ≤ cap a) (hK : 0 < K) :
    IsProbabilityMeasure (allLaw Gr D K qc Tr τ cap) := by
  constructor
  have h := lintegral_allLaw (Gr := Gr) (qc := qc) (Tr := Tr) (τ := τ) (K := K) hD hcap
    (fun _ => 1)
  rw [lintegral_one] at h
  rw [h]
  have : IsProbabilityMeasure (cellLaw (fun _ : Fin m => gridSet 1 D) cap) := by infer_instance
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)]
  simp

/-! ### `allLaw` is the level part of `algLawSO` -/

/-- **The inner call as a kernel on level outcomes**: the predecessor's tree law on the quotient by
the forest `F`, lifted (`F ∪ ·`); the index is not read. (`none` never carries mass.) -/
def innerK {p : ℝ} (Gr : Multigraph (Fin n) (Fin m)) (P : ForestKernel Gr p) :
    Option (ℕ × Finset (Fin m)) → Measure (Finset (Fin m))
  | none => Measure.dirac ∅
  | some (_, F) => (P.law F).μ.map (F ∪ ·)

/-- **The step law `algLawSO` (edge-identifier order, `idL`) is the all-time level law followed by
the inner call**, on every set. -/
theorem algLawSO_apply_allLaw {p : ℝ} (hK : 1 ≤ K) (P : ForestKernel Gr p)
    (A : Set (Finset (Fin m))) :
    (algLawSO (σI m) idL hK (Γ := fun _ : Fin m => gridSet 1 (1024 * K))
      (fun _ => grid_ok K hK) qc Tr τ P).μ A =
      ∫⁻ o, innerK Gr P o A ∂(allLaw Gr (1024 * K) K qc Tr τ Gr.cap) := by
  rw [algLawSO_apply (σI m) (fun s a => mem_idL s a), lintegral_allLaw (by omega) Gr.cap_nonneg]
  refine lintegral_congr fun c => ?_
  rw [ordI]
  unfold kerL
  exact congrArg _ (Fin.sum_univ_eq_sum_range
    (fun i => (liftF P (selA Gr (1024 * K) K qc Tr τ c) i).μ A) K)

/-- **The step law as a bind**: `algLawSO = allLaw.bind innerK`. -/
theorem algLawSO_eq_bind {p : ℝ} (hK : 1 ≤ K) (P : ForestKernel Gr p) :
    (algLawSO (σI m) idL hK (Γ := fun _ : Fin m => gridSet 1 (1024 * K))
      (fun _ => grid_ok K hK) qc Tr τ P).μ =
      (allLaw Gr (1024 * K) K qc Tr τ Gr.cap).bind (innerK Gr P) := by
  ext A hA
  rw [Measure.bind_apply hA (Measurable.of_discrete).aemeasurable, algLawSO_apply_allLaw hK P A]

end AllLaw

/-! ## The horizon gap for one draw -/

section Gap

variable {n m : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- The explicit failure bound: `4010 (R+1) K e^{-a₀K}`. -/
def gapErr (K : ℕ) (R : ℝ) : ℝ := 4010 * (R + 1) * K * Real.exp (-(Section09.a₀ * K))

/-- **The horizon gap for the selection, in any grid.** Let `Γ` be any grids with mesh
`1/(1024K+1)` (`gridSet 1 (1024K)` or the per-edge paper grids alike). For `1000 ≤ K`, `λ > 0`,
positive tree times, `n/(2R) ≤ qc`, `1 ≤ R` and every horizon `x ≥ xT K λ`, every `[0,1]`-valued
function `g` of the selected list has integrals under the cell law within
`4010 (R+1) K e^{-a₀K}` for the capped selection at `x` (`faithLaw`'s, edge-identifier order) and
the all-time selection (`algLawSO`'s). -/
theorem sel_gap (Gr : Multigraph (Fin n) (Fin m)) {K : ℕ} (hKn : 1000 ≤ K) (qc : ℝ)
    {R : ℝ} (hR : 1 ≤ R) (hq : (n : ℝ) / (2 * R) ≤ qc) (hlam : 0 < Gr.minCut)
    (Γ : Fin m → Set ℝ) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (Tr : Finset (Fin m)) (τ : Fin m → ℝ) (hτ : ∀ f ∈ Tr, 0 < τ f)
    {x : ℝ} (hx : xT K Gr.minCut ≤ x) (g : List (Event (Fin m)) → ℝ≥0∞) (hg1 : ∀ l, g l ≤ 1) :
    ∫⁻ c, g (selListO (slotEdgeE (LevelStopE.eId (m := m))) idL Γ Tr τ
        (lstr (σI m).symm (fun s => s.toList)) Gr K qc c x) ∂(cellLaw Γ Gr.cap) ≤
      ∫⁻ c, g (selListAllO (slotEdgeE (LevelStopE.eId (m := m))) idL idL Gr K qc Γ Tr τ c)
        ∂(cellLaw Γ Gr.cap) + ENNReal.ofReal (gapErr K R) ∧
    ∫⁻ c, g (selListAllO (slotEdgeE (LevelStopE.eId (m := m))) idL idL Gr K qc Γ Tr τ c)
        ∂(cellLaw Γ Gr.cap) ≤
      ∫⁻ c, g (selListO (slotEdgeE (LevelStopE.eId (m := m))) idL Γ Tr τ
        (lstr (σI m).symm (fun s => s.toList)) Gr K qc c x) ∂(cellLaw Γ Gr.cap) +
        ENNReal.ofReal (gapErr K R) := by
  have hK : 1 ≤ K := by omega
  have hK0 : 0 < K := by omega
  have hcap : ∀ a, 0 ≤ Gr.cap a := Gr.cap_nonneg
  set σ := σI m with hσ
  set G' := relabelG Gr σ with hG'
  set Γ' : Fin m → Set ℝ := fun b => Γ (σ b) with hΓ'def
  have hΓ' : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ' a) := fun a => hΓ (σ a)
  set Tr' := Tr.map σ.symm.toEmbedding
  set τ' : Fin m → ℝ := fun b => τ (σ b)
  set y := xT K G'.minCut with hy
  have hyx : y ≤ x := by rw [hy, hG', minCut_relabel]; exact hx
  have hδ := mesh_lt_one hK
  set q := gapErr K R with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef, gapErr]; have : (0 : ℝ) ≤ R := by linarith
                         positivity
  -- the meeting estimate on the relabelled graph
  have hmeet := alg_meet (G := G') (Γ := Γ') (Tr := Tr') (τ := τ') (p := 10000 * q) hK hΓ'
    (hlam_rel σ hlam) (hτ_rel σ hτ) (qc := qc) hKn hR (by rw [hqdef, gapErr]; linarith)
    (by simpa using hq)
  rw [show 10000 * q / 10000 = q by ring] at hmeet
  set mF : (Fin m × ℝ → ℕ) → ℝ≥0∞ := fun c' => avgI K (fun st _ => Meet G' K qc st)
    (selStA G' K qc Γ' (Tr'.filter fun f => τ' f ≤ y) τ' c' y) with hmF
  have hmm : AEMeasurable mF (cellLaw Γ' G'.cap) :=
    aem_selStA hΓ' hδ G' K qc G'.cap_nonneg (xT_pos hK (hlam_rel σ hlam)) _
  have hm1 : ∀ c', mF c' ≤ 1 := fun c' => avgI_le_one hK0 _ _
  have hint1 : ∫⁻ c', mF c' ∂(cellLaw Γ' G'.cap) ≤ 1 :=
    (lintegral_mono fun c' => hm1 c').trans (by simp)
  have hsub : ∫⁻ c', (1 - mF c') ∂(cellLaw Γ' G'.cap) ≤ ENNReal.ofReal q := by
    rw [lintegral_sub' hmm (ne_top_of_le_ne_top ENNReal.one_ne_top hint1)
      (Filter.Eventually.of_forall fun c' => hm1 c')]
    simp only [lintegral_const, measure_univ, mul_one]
    by_cases hq1 : q ≤ 1
    · have hq1' : ENNReal.ofReal q ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
      calc 1 - ∫⁻ c', mF c' ∂(cellLaw Γ' G'.cap) ≤ 1 - ENNReal.ofReal (1 - q) :=
            tsub_le_tsub_left hmeet _
        _ = ENNReal.ofReal q := by
          rw [ENNReal.ofReal_sub 1 hq0, ENNReal.ofReal_one,
            ENNReal.sub_sub_cancel ENNReal.one_ne_top hq1']
    · calc 1 - ∫⁻ c', mF c' ∂(cellLaw Γ' G'.cap) ≤ 1 := tsub_le_self
        _ ≤ ENNReal.ofReal q := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the bad indicator on `Gr`'s cells
  set b : (Fin m × ℝ → ℕ) → ℝ≥0∞ := fun c => 1 - mF (permC σ c) with hb
  have hcl : cellLaw Γ' G'.cap = (cellLaw Γ Gr.cap).map (permCEquiv σ) :=
    (cellLaw_relabel (Γ := Γ) (cap := Gr.cap) σ).symm
  have hbm : AEMeasurable b (cellLaw Γ Gr.cap) := by
    have h := (aemeasurable_const (b := (1 : ℝ≥0∞))).sub hmm
    rw [hcl, aemeasurable_map_equiv_iff] at h
    exact h
  have hbint : ∫⁻ c, b c ∂(cellLaw Γ Gr.cap) ≤ ENNReal.ofReal q := by
    have h := lintegral_map_equiv (fun c' => 1 - mF c') (permCEquiv σ) (μ := cellLaw Γ Gr.cap)
    rw [← hcl] at h
    calc ∫⁻ c, b c ∂(cellLaw Γ Gr.cap) = ∫⁻ c', (1 - mF c') ∂(cellLaw Γ' G'.cap) := by
          rw [h]; rfl
      _ ≤ _ := hsub
  -- pointwise comparison
  have hae : ∀ᵐ c ∂(cellLaw Γ Gr.cap), ∀ k : ℕ, (occSet Γ c ((k : ℝ) + 1)).Finite :=
    ae_all_iff.2 fun k => ae_occSet_finite hΓ hδ hcap (by positivity)
  have hagree : ∀ c, (∀ k : ℕ, (occSet Γ c ((k : ℝ) + 1)).Finite) → b c = 0 →
      selListAllO (slotEdgeE (LevelStopE.eId (m := m))) idL idL Gr K qc Γ Tr τ c =
        selListO (slotEdgeE (LevelStopE.eId (m := m))) idL Γ Tr τ
          (lstr σ.symm (fun s => s.toList)) Gr K qc c x := by
    intro c hf hb0
    have hM : Meet G' K qc (selStA G' K qc Γ' (Tr'.filter fun f => τ' f ≤ y) τ' (permC σ c) y) := by
      by_contra hn
      have : mF (permC σ c) = 0 := by
        simp only [hmF]; rw [avgI_meet hK0, ite_eq_right hn]
      simp [hb, this] at hb0
    exact sel_agree Gr K qc Γ Tr τ c hf hyx hM
  have hb01 : ∀ c, b c = 0 ∨ b c = 1 := by
    intro c
    simp only [hb, hmF]
    rw [avgI_meet hK0]
    split_ifs <;> simp
  set gx : (Fin m × ℝ → ℕ) → ℝ≥0∞ := fun c => g (selListO (slotEdgeE LevelStopE.eId) idL Γ Tr τ
      (lstr (σI m).symm (fun s => s.toList)) Gr K qc c x) with hgx
  set ga : (Fin m × ℝ → ℕ) → ℝ≥0∞ := fun c =>
    g (selListAllO (slotEdgeE (LevelStopE.eId (m := m))) idL idL Gr K qc Γ Tr τ c) with hga
  have hpt : ∀ c, (∀ k : ℕ, (occSet Γ c ((k : ℝ) + 1)).Finite) →
      gx c ≤ ga c + b c ∧ ga c ≤ gx c + b c := by
    intro c hf
    rcases hb01 c with h0 | h1
    · have he := hagree c hf h0
      have : gx c = ga c := by simp only [hgx, hga, he, hσ]
      rw [h0, add_zero, add_zero, this]; exact ⟨le_rfl, le_rfl⟩
    · rw [h1]
      exact ⟨(hg1 _).trans le_add_self, (hg1 _).trans le_add_self⟩
  constructor
  · calc ∫⁻ c, gx c ∂(cellLaw Γ Gr.cap) ≤ ∫⁻ c, (ga c + b c) ∂(cellLaw Γ Gr.cap) :=
          lintegral_mono_ae (hae.mono fun c hc => (hpt c hc).1)
      _ = ∫⁻ c, ga c ∂(cellLaw Γ Gr.cap) + ∫⁻ c, b c ∂(cellLaw Γ Gr.cap) :=
          lintegral_add_right' _ hbm
      _ ≤ _ := by gcongr
  · calc ∫⁻ c, ga c ∂(cellLaw Γ Gr.cap) ≤ ∫⁻ c, (gx c + b c) ∂(cellLaw Γ Gr.cap) :=
          lintegral_mono_ae (hae.mono fun c hc => (hpt c hc).2)
      _ = ∫⁻ c, gx c ∂(cellLaw Γ Gr.cap) + ∫⁻ c, b c ∂(cellLaw Γ Gr.cap) :=
          lintegral_add_right' _ hbm
      _ ≤ _ := by gcongr

/-- **The fixed-horizon faithful level law is close to the all-time one.** For `D = 1024K`,
`1000 ≤ K`, `λ > 0`, positive tree times, `n/(2R) ≤ qc`, `1 ≤ R` and every horizon
`x ≥ xT K λ`, the two laws are within `4010 (R+1) K e^{-a₀K}` (the probability that the bound is
not met by `xT`, from `StopExact.alg_meet`). -/
theorem faithLaw_close_all (Gr : Multigraph (Fin n) (Fin m)) {K : ℕ} (hKn : 1000 ≤ K) (qc : ℝ)
    {R : ℝ} (hR : 1 ≤ R) (hq : (n : ℝ) / (2 * R) ≤ qc) (hlam : 0 < Gr.minCut)
    (hcap : ∀ a, 0 ≤ Gr.cap a) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) (hτ : ∀ f ∈ Tr, 0 < τ f)
    {x : ℝ} (hx : xT K Gr.minCut ≤ x) :
    Close (faithLaw Gr (1024 * K) K qc Tr τ Gr.cap x) (allLaw Gr (1024 * K) K qc Tr τ Gr.cap)
      (ENNReal.ofReal (gapErr K R)) := by
  have hK : 1 ≤ K := by omega
  have hK0 : 0 < K := by omega
  have hD : 1 ≤ 1024 * K := by omega
  have hxpos : 0 < x := lt_of_lt_of_le (xT_pos hK hlam) hx
  intro F _ hF1
  rw [lintegral_faithLaw_alg hD hcap hxpos, lintegral_allLaw hD hcap]
  have hle1 : ∀ l : List (Event (Fin m)), (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K,
      F (some (i, forest Gr i l)) ≤ 1 := by
    intro l
    calc (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K, F (some (i, forest Gr i l))
        ≤ (K : ℝ≥0∞)⁻¹ * ∑ _i ∈ Finset.range K, 1 := by
          gcongr with i; exact hF1 _
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact ENNReal.inv_mul_cancel (by exact_mod_cast hK0.ne') (ENNReal.natCast_ne_top K)
  exact sel_gap Gr hKn qc hR hq hlam (fun _ => gridSet 1 (1024 * K)) (fun _ => grid_ok K hK) Tr τ
    hτ hx (fun l => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K, F (some (i, forest Gr i l))) hle1

end Gap

/-! ## Integrated over the priorities, and composed with the machine level -/

section Integrated

open ExactMinCut.Section10.LevelStep ExactMinCut.Section10.LevelStepLaw
open ExactMinCut.Model ExactMinCut.Model.Programs
  ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section10.LevelProgram ExactMinCut.Section10.DepthProgram ExactMinCut.Section05
  ExactMinCut.Section10.RecursionProgram
  ExactMinCut.Section10.LevelStopProg
  ExactMinCut.Section10.LevelStopE3 ExactMinCut.Section10.LevelCost
  ExactMinCut.Section10.LevelContract
  ExactMinCut.Section08.RunProgram ExactMinCut.Section09.EventGen
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section10.LevelForest
  ExactMinCut.Section10.LevelFull ExactMinCut.Section10.LevelStopLoop
  ExactMinCut.Section10.LevelStopE2 ExactMinCut.Section10.DepthConcrete
  ExactMinCut.Section10.DepthRun
open ExactMinCut.Section10.LevelInputs (priR)
open ExactMinCut.Section10.LevelStepH ExactMinCut.Section10.LevelStepM

variable {w : ℕ} {p : Program}

open Classical in
/-- The all-time faithful level law of the draw `l` (tree set `TrL l`, tree times of `l`); a point
mass on `none` for draws violating the level's hypothesis (as in `κF`). -/
def κFA {n m : ℕ} [Nonempty (Fin m)] (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ) (qc : ℝ)
    (cap : Fin m → ℝ) (TrL : List ℕ → Finset (Fin m)) (t₀ : ℝ) (l : List ℕ) :
    Measure (Option (ℕ × Finset (Fin m))) :=
  if GoodH K cap TrL t₀ l then allLaw Gr D K qc (TrL l) (τL K cap l) cap
  else Measure.dirac none

lemma κFA_prob {n m : ℕ} [Nonempty (Fin m)] {Gr : Multigraph (Fin n) (Fin m)} {D K : ℕ} {qc : ℝ}
    {cap : Fin m → ℝ} {TrL : List ℕ → Finset (Fin m)} {t₀ : ℝ} (hD : 1 ≤ D)
    (hcap : ∀ a, 0 ≤ cap a) (hK : 0 < K) (l : List ℕ) :
    IsProbabilityMeasure (κFA Gr D K qc cap TrL t₀ l) := by
  unfold κFA
  split_ifs
  · exact allLaw_prob hD hcap hK
  · exact Measure.dirac.isProbabilityMeasure

/-- **The all-time faithful level law integrated over the priorities**: priorities `l` from
`priR m` (law `priLaw m`), then the all-time level law of `l`. No horizon enters. -/
def stepFaithAll {n m : ℕ} [Nonempty (Fin m)] (Gr : Multigraph (Fin n) (Fin m)) (D K : ℕ)
    (qc : ℝ) (cap : Fin m → ℝ) (TrL : List ℕ → Finset (Fin m)) (t₀ : ℝ) (pos : ℕ) :
    Measure (Option (ℕ × Finset (Fin m))) :=
  (coins.map (rOut (priR m) pos)).bind fun o =>
    o.elim (Measure.dirac none) (κFA Gr D K qc cap TrL t₀)

/-- The horizon gap for one priority draw (point masses on `none` for bad draws). -/
lemma κF_close_κFA {n m : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (Gr : Multigraph (Fin n) (Fin m)) {K : ℕ} (hKn : 1000 ≤ K) (qc : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (hq : (n : ℝ) / (2 * R) ≤ qc) (hlam : 0 < Gr.minCut) (hcap : ∀ a, 0 ≤ Gr.cap a)
    (TrL : List ℕ → Finset (Fin m)) {t₀ : ℝ} (ht₀ : 0 < t₀) {zx : ℤ}
    (hzx : xT K Gr.minCut ≤ gIdx 1 (1024 * K) zx) (l : List ℕ) :
    Close (κF Gr (1024 * K) K qc Gr.cap TrL t₀ zx l) (κFA Gr (1024 * K) K qc Gr.cap TrL t₀ l)
      (ENNReal.ofReal (gapErr K R)) := by
  by_cases hG : GoodH K Gr.cap TrL t₀ l
  · have e1 : κF Gr (1024 * K) K qc Gr.cap TrL t₀ zx l =
        faithLaw Gr (1024 * K) K qc (TrL l) (τL K Gr.cap l) Gr.cap (gIdx 1 (1024 * K) zx) := by
      simp [κF, hG]
    have e2 : κFA Gr (1024 * K) K qc Gr.cap TrL t₀ l =
        allLaw Gr (1024 * K) K qc (TrL l) (τL K Gr.cap l) Gr.cap := by
      simp [κFA, hG]
    rw [e1, e2]
    exact faithLaw_close_all Gr hKn qc hR hq hlam hcap (TrL l) (τL K Gr.cap l)
      (fun f hf => ht₀.trans (hG f hf)) hzx
  · have e1 : κF Gr (1024 * K) K qc Gr.cap TrL t₀ zx l = Measure.dirac none := by
      simp [κF, hG]
    have e2 : κFA Gr (1024 * K) K qc Gr.cap TrL t₀ l = Measure.dirac none := by
      simp [κFA, hG]
    rw [e1, e2]
    exact (close_refl _).mono bot_le

/-- **The horizon gap, integrated over the priorities.** If `xT K λ ≤ gIdx 1 (1024K) zx`, the
fixed-horizon faithful level (`stepFaith … zx`) is within `4010 (R+1) K e^{-a₀K}` of the all-time
one (`stepFaithAll`). -/
theorem stepFaith_close_all {n m : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (Gr : Multigraph (Fin n) (Fin m)) {K : ℕ} (hKn : 1000 ≤ K) (qc : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (hq : (n : ℝ) / (2 * R) ≤ qc) (hlam : 0 < Gr.minCut) (hcappos : ∀ a, 0 < Gr.cap a)
    (TrL : List ℕ → Finset (Fin m)) {t₀ : ℝ} (ht₀ : 0 < t₀) {zx : ℤ}
    (hzx : xT K Gr.minCut ≤ gIdx 1 (1024 * K) zx) (pos : ℕ) :
    Close (stepFaith Gr (1024 * K) K qc Gr.cap TrL t₀ zx pos)
      (stepFaithAll Gr (1024 * K) K qc Gr.cap TrL t₀ pos) (ENNReal.ofReal (gapErr K R)) := by
  have hK0 : 0 < K := by omega
  have hD : 1 ≤ 1024 * K := by omega
  have hcap : ∀ a, 0 ≤ Gr.cap a := fun a => (hcappos a).le
  have hxpos : 0 < gIdx 1 (1024 * K) zx := lt_of_lt_of_le (xT_pos (by omega) hlam) hzx
  have := coins_isProb
  have : IsProbabilityMeasure (coins.map (rOut (priR m) pos)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_rOut (LevelInputs.hasLaw_priR m).1 pos).aemeasurable).2 inferInstance
  have hp1 : ∀ o : Option (List ℕ), IsProbabilityMeasure
      (o.elim (Measure.dirac none) (κF Gr (1024 * K) K qc Gr.cap TrL t₀ zx)) := by
    intro o
    cases o with
    | none => exact Measure.dirac.isProbabilityMeasure
    | some l => exact κF_prob hD hcap hK0 hxpos l
  have hp2 : ∀ o : Option (List ℕ), IsProbabilityMeasure
      (o.elim (Measure.dirac none) (κFA Gr (1024 * K) K qc Gr.cap TrL t₀)) := by
    intro o
    cases o with
    | none => exact Measure.dirac.isProbabilityMeasure
    | some l => exact κFA_prob hD hcap hK0 l
  have hc : ∀ o : Option (List ℕ),
      Close (o.elim (Measure.dirac none) (κF Gr (1024 * K) K qc Gr.cap TrL t₀ zx))
        (o.elim (Measure.dirac none) (κFA Gr (1024 * K) K qc Gr.cap TrL t₀))
        (ENNReal.ofReal (gapErr K R)) := by
    intro o
    cases o with
    | none =>
      rw [Option.elim_none, Option.elim_none]
      exact (close_refl _).mono bot_le
    | some l =>
      rw [Option.elim_some, Option.elim_some]
      exact κF_close_κFA Gr hKn qc hR hq hlam hcap TrL ht₀ hzx l
  have h := RecursionProgram.Close.bind (μ := coins.map (rOut (priR m) pos))
    (ν := coins.map (rOut (priR m) pos)) Measurable.of_discrete Measurable.of_discrete
    hp1 hp2 (close_refl _) hc
  rw [zero_add] at h
  exact h

set_option maxHeartbeats 800000 in
/-- **The machine level against the all-time faithful level law.** The output law (index, forest)
of `levelStepH` with the MST stage is close to the all-time faithful level law (initial tree
`mstSel` of the sampled priorities, tree times of the priorities, all-time stop-exact selection in
the edge-identifier order: the level part of `algLawSO`, `algLawSO_eq_bind`), integrated over the
priority law, with error `2·P[badPriH] + errSupF + 4010 (R+1) K e^{-a₀K}`. Here `D = 1024K` and
the machine's horizon `zx` must satisfy `xT K λ ≤ gIdx 1 (1024K) zx`. -/
theorem levelStepM_close_all (hw : 2 ≤ w) {n m : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (Gr : Multigraph (Fin n) (Fin m))
    {FB CB PB B RB E0 K M ONE Y DVA Ev H ORD Bk : ℕ} {z₀ zx : ℤ} {t₀ : ℝ}
    (st : State)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = Gr.cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv (1024 * K) E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    (hcappos : ∀ a, 0 < Gr.cap a)
    (hK : 0 < K) (ht₀ : 0 < t₀)
    (hz₀ : t₀ < gIdx 1 (1024 * K) z₀) (hz₀' : gIdx 1 (1024 * K) (z₀ - 1) ≤ t₀)
    (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / (1024 * K : ℕ))
    (hzx : z₀ ≤ zx) (hMx : (zx - z₀).toNat + m + 1 ≤ M)
    (hN : 1024 * K * (2 * (1024 * K)) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : (1024 * K) * (((E0 : ℤ) + (z₀ + M) / (1024 * K : ℕ)).toNat + 1) + (1024 * K) < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + ((M + 1) * m + (M + 1) * m) + 1 < 2 ^ w) (hHw : H < 2 ^ w) (hBk : Bk < 2 ^ w)
    (hEO : 2 * m ≤ ORD) (hLw : B + m + n < 2 ^ w) (h2F : 2 * m ≤ FB) (hOF : ORD + m ≤ FB)
    (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * ((M + 1) * m) + 9 ≤ H) (hHE : H + (M + 1) * m ≤ Ev)
    {P Z A T OB REC Lab Mp Nl Q : ℕ} {qc : ℝ}
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ J, J ≤ M → ∀ x ∈ procRegsU n m K P Z A T Ev ((J + 1) * m) H
      (B + 5 * m + 3 * M + 2 * ((M + 1) * m) + 7) (B + 4 * m + 3 * M + 2 * ((M + 1) * m) + 7) ORD,
      x.2 < 2 ^ w)
    (hsmallS : ∀ J, J ≤ M → ∀ x ∈ stopRegs n K P T J (Nat.ceil qc + 1), x.2 < 2 ^ w)
    (hKB : K ≤ 2 ^ Bk) (hBw : 2 ^ Bk < 2 ^ w) (hB1 : 1 ≤ Bk) (hZL : Z + K * n ≤ Lab)
    (hCL : CLay w n m Lab Mp Nl Q) (hOR : OB + (M + 1) * m ≤ REC) (hRT : REC + m ≤ T)
    (hn1 : n + 1 < 2 ^ w) (hM2 : M + 2 < 2 ^ w) (hqc : 0 ≤ qc) (h2T : 2 * T < 2 ^ w)
    (hHL : H + (M + 1) * m < 2 ^ w)
    (hKn : 1000 ≤ K) {R : ℝ} (hR : 1 ≤ R) (hq : (n : ℝ) / (2 * R) ≤ qc)
    (hlam : 0 < Gr.minCut) (hxT : xT K Gr.minCut ≤ gIdx 1 (1024 * K) zx) :
    Close (coins.map (outMap w p (levelStepH n m FB CB PB B RB (1024 * K) E0 K M ONE Y DVA H Bk
        P Z A T Ev ORD OB REC Lab Mp Nl Q (Nat.ceil qc + 1) z₀ zx
        (MSTStage.mstStage n m FB CB PB ORD B (B + m) RB)) st (selAbs m REC)))
      (stepFaithAll Gr (1024 * K) K qc Gr.cap (trM Gr K) t₀ st.pos)
      ((coins (badPriH w m K Gr.cap (trM Gr K) t₀ st.pos) +
        errSupF w (1024 * K) K M Bk Ev OB hK Gr.cap (trM Gr K) t₀ zx +
        coins (badPriH w m K Gr.cap (trM Gr K) t₀ st.pos)) + ENNReal.ofReal (gapErr K R)) := by
  have hD : 1 ≤ 1024 * K := by omega
  have h1 := levelStepM_close_faithful (p := p) (D := 1024 * K) hw Gr st hcapm hONE hdv edges ord
    hcappos hD hK ht₀ hz₀ hz₀' hE hzx hMx hN hE0w hSw hTop hRBw hY hHw hBk hEO hLw h2F hOF hFP hPB
    hCB hRY hONEc hDVc hH hHE hLay hsmall hsmallS hKB hBw hB1 hZL hCL hOR hRT hn1 hM2 hqc h2T hHL
  exact DepthConcrete.Close.trans h1
    (stepFaith_close_all Gr hKn qc hR hq hlam hcappos (trM Gr K) ht₀ hxT st.pos)

end Integrated

end

end ExactMinCut.Section10.HorizonGap

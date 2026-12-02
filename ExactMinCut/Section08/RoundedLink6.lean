import Mathlib
import ExactMinCut.Section08.RoundedLink5
import ExactMinCut.Section08.RoundedPostExp
import ExactMinCut.Section08.RoundedCallGenFacts
import ExactMinCut.Section10.LevelStopE

/-!
# The machine's rounded call has the faithful aggregated step's law (fixed initial-tree history)

Paper reference: §8.2–8.3 (Algorithm "Recursive tree construction", steps 1–4), §7–§8.2 (the
aggregated step `AggStep.algOuterAgg`).

The machine's rounded call through the choice of `F` (`RoundedPostRun.selProgF`) outputs, for the
generated lists `L ∼ genLaw` and the uniform index `I` (`RoundedPostExp.selLaw`), the forest
`selF G K qcap D T L tl d kap I` (`selProgF_law`). The faithful step (`AggStep.algOuterAgg_apply`)
is, for a fixed initial-tree history `ω` (pair priorities and representatives, hence the tree `Tr`,
the times `τ` and the deadlines `A`), the expectation over the paper counts `n ∼
lowLaw (paperMean G.cap A D)` (loops' rows deleted, placed on the paper cells) of the kernel
`kerL K P (selListAllO (σ ∘ slotEdge) lst lst G K qc …)`, i.e. of `K⁻¹ ∑_{i<K}` of a functional of
`(i, forest G i (selListAllO …))`.

* `InstR`: the machine's registers encode the faithful deadlines and tree times (`RoundedLink.Inst`
  without the per-run cell condition, which holds on the support of `genLaw`, `genLaw_cells`).
* `tsum_selLaw`: expectations under `selLaw` average the index uniformly.
* `ordI_eq`: the machine's occurrence order is the faithful order `σ ∘ slotEdge` for
  `σ = sigmaOf eId` (`LevelStopE.eId`), the edge-identifier order.
* **`rounded_call_law`**: for every functional `Φ` of the index and the forest,
  `E_machine[Φ(I, F)] = ∫ K⁻¹ ∑_{i<K} Φ(i, forest G i (selListAllO ordI lstS lstS G K qc Γ Tr τ
  (embP A D (dropRows (loops G) n)))) d lowLaw(paperMean G.cap A D)` — exactly the integrand of
  `algOuterAgg_apply` (with `Φ i F = (lifted predecessor law on the quotient by F).μ S`, the kernel
  `kerL`), for the edge-identifier occurrence order and identifier tree ties.
-/

namespace ExactMinCut.Section08.RoundedLink

open Classical Finset MeasureTheory ExactMinCut.Graph ExactMinCut.Section08
  ExactMinCut.Section08.Recover ExactMinCut.Section09 ExactMinCut.Section09.AllCells
  ExactMinCut.Section08.RoundedCall ExactMinCut.Section08.GenSampler ExactMinCut.Section08.RoundedLaw
  ExactMinCut.StopMain ExactMinCut.OrderMain
open scoped ENNReal NNReal

noncomputable section

variable {n m : ℕ} [NeZero m]

/-- The occurrence order of the machine is the faithful order `σ ∘ slotEdge` for the identity
enumeration. -/
lemma ordI_eq : (ordI : ℕ → Fin m) =
    fun r => CompSched.sigmaOf (Section10.LevelStopE.eId (m := m)) (slotEdge r) := by
  funext r
  rw [CompSched.sigma_slotEdge]
  ext
  rw [Section10.LevelStopE.slotEdgeE_eId]
  simp [ordI, fm]

/-- The registers encode the faithful deadlines and tree times (no per-run cell condition). -/
structure InstR (A τ : Fin m → ℝ) (D T : ℕ) (tl : ℕ → ℕ) (d kap : ℕ → ℝ) (κ0 : ℝ) : Prop where
  hD : 0 < D
  hA : ∀ a, 0 < A a
  hd : ∀ j < m, d j = 2 * D / (κ0 * A (fm m j))
  htl : ∀ t < T, tl t < m
  hinj : ∀ t < T, ∀ t' < T, tl t = tl t' → t = t'
  hτ : ∀ t < T, 0 < τ (fm m (tl t))
  hkap : ∀ t < T, kap t = 2 * D / (κ0 * τ (fm m (tl t)))

variable (D : ℕ) [NeZero D]

/-- On the support of the generation, every generated cell is valid and every edge exists. -/
lemma genLaw_cells (mm : ℕ → ℝ≥0) {L : List (List (ℕ × ℕ))} (hL : genLaw mm D 0 m L ≠ 0) :
    ∀ e ∈ evts 0 L, e.1 < m ∧ D < e.2.2 ∧ e.2.2 ≤ 2 * D := by
  rw [genLaw_apply] at hL
  split_ifs at hL with hlen
  · have hval : ∀ l ∈ L, ∀ c ∈ l, D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D := by
      intro l hl c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      have hjm : j ∈ range m := mem_range.2 (hlen ▸ hj)
      have hne := (Finset.prod_ne_zero_iff.1 hL) j hjm
      simp only [zero_add, List.getD_eq_getElem _ _ hj] at hne
      rw [edgeLaw_apply] at hne
      have hc0 : cellPMF D c ≠ 0 := by
        intro h0; apply hne
        rw [List.prod_eq_zero (List.mem_map.2 ⟨c, hc, h0⟩), mul_zero]
      by_contra hk
      rw [cellPMF_apply, ite_eq_right hk] at hc0
      exact hc0 rfl
    intro e he
    have := RoundedCall.evts_facts L 0 hval e he
    rw [zero_add, hlen] at this
    exact ⟨this.1, by omega, this.2.2⟩
  · exact absurd rfl hL

/-- Expectations under `selLaw` average the uniform index. -/
lemma tsum_selLaw (mm : ℕ → ℝ≥0) (K : ℕ) (hK0 : 0 < K)
    (Φ : List (List (ℕ × ℕ)) → ℕ → ℝ≥0∞) :
    ∑' x, RoundedCall.selLaw mm D m K hK0 x * Φ x.1 x.2 =
      ∑' L, genLaw mm D 0 m L * ((K : ℝ≥0∞)⁻¹ * ∑ i : Fin K, Φ L i) := by
  have hpt : ∀ x : List (List (ℕ × ℕ)) × ℕ, RoundedCall.selLaw mm D m K hK0 x =
      genLaw mm D 0 m x.1 * Section10.LevelProgram.unifPMF K hK0 x.2 := by
    rintro ⟨L', I⟩
    unfold RoundedCall.selLaw
    rw [PMF.bind_apply, tsum_eq_single L']
    · congr 1
      rw [PMF.map_apply, tsum_eq_single I]
      · rw [ite_eq_left rfl]
      · intro J hJ; rw [ite_eq_right]; intro h; exact hJ (Prod.mk.inj h).2.symm
    · intro L hL
      rw [PMF.map_apply, ENNReal.tsum_eq_zero.2 fun J => ?_, mul_zero]
      rw [ite_eq_right]; intro h; exact hL (Prod.mk.inj h).1.symm
  simp_rw [hpt]
  refine (ENNReal.tsum_prod (f := fun L I => genLaw mm D 0 m L *
    Section10.LevelProgram.unifPMF K hK0 I * Φ L I)).trans ?_
  refine tsum_congr fun L => ?_
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_eq_sum (s := range K)]
  · rw [Finset.mul_sum, ← Finset.sum_range (fun i => (K : ℝ≥0∞)⁻¹ * Φ L i)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Section10.LevelProgram.unifPMF_apply, ite_eq_left (mem_range.1 hi)]
  · intro i hi
    rw [Section10.LevelProgram.unifPMF_apply, ite_eq_right (by simpa using hi), zero_mul]

variable (G : Multigraph (Fin n) (Fin m)) (K qcap : ℕ) (qc : ℝ)

/-- **The machine's rounded call has the faithful step's law (fixed initial-tree history).** For
every functional `Φ` of the index and the selected forest, the machine's expectation (generated
lists `L`, uniform index `I`, output `selF … L I`) equals the faithful step's expectation over the
paper counts (loops deleted) of the uniform average over the index of `Φ (i, forest G i
(selListAllO …))`. With `Φ i F` the lifted predecessor law on the quotient by `F` this is
`AggStep.algOuterAgg_apply`'s integrand (occurrence order `ordI = sigmaOf eId ∘ slotEdge`, tree ties
`lstS`). -/
theorem rounded_call_law [Nonempty (Fin n)] (hK : 1 ≤ K)
    (hq : ∀ k : ℕ, ((k : ℝ) - 1 < qc ↔ k ≤ qcap)) (hq1 : 1 ≤ qcap)
    {A τ : Fin m → ℝ} {T : ℕ} {tl : ℕ → ℕ} {d kap : ℕ → ℝ} {κ0 : ℝ} (hκ : 0 < κ0)
    (hI : InstR A τ D T tl d kap κ0) (hspan : ∀ u v, G.Joined (TrOf T tl) u v)
    (hcap : ∀ a, 0 ≤ G.cap a) (mm : ℕ → ℝ≥0)
    (hmm : ∀ a : Fin m, mm a = if a ∈ AggStep.loops G then 0 else Real.toNNReal (G.cap a * A a))
    (Φ : ℕ → Finset (Fin m) → ℝ≥0∞) :
    ∑' x, RoundedCall.selLaw mm D m K (by omega) x * Φ x.2 (selF G K qcap D T x.1 tl d kap x.2) =
      ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i : Fin K, Φ i (forest G i (selListAllO ordI lstS lstS G K qc
          (ΓOf A D) (TrOf T tl) τ (Bridge82.embP A D (AggStep.dropRows (AggStep.loops G) c))))
        ∂(TZero.lowLaw (Bridge82.paperMean G.cap A D)) := by
  rw [tsum_selLaw D mm K (by omega) (fun L I => Φ I (selF G K qcap D T L tl d kap I))]
  have hL : ∀ L, genLaw mm D 0 m L * ((K : ℝ≥0∞)⁻¹ *
      ∑ i : Fin K, Φ i (selF G K qcap D T L tl d kap i)) =
      genLaw mm D 0 m L * (fun c => (K : ℝ≥0∞)⁻¹ * ∑ i : Fin K, Φ i (forest G i
        (selListAllO ordI lstS lstS G K qc (ΓOf A D) (TrOf T tl) τ c))) (cOf A D L) := by
    intro L
    by_cases h : genLaw mm D 0 m L = 0
    · rw [h, zero_mul, zero_mul]
    · have hInst : Inst A τ D T L tl d kap κ0 :=
        ⟨genLaw_cells D mm h, hI.hD, hI.hA, hI.hd, hI.htl, hI.hinj, hI.hτ, hI.hkap⟩
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [selF_eq_faithful_span G K qcap qc hK hq hq1 hκ hInst hspan i]
  rw [tsum_congr hL]
  exact rounded_counts_law D G hI.hA hcap mm hmm (fun c => (K : ℝ≥0∞)⁻¹ * ∑ i : Fin K,
    Φ i (forest G i (selListAllO ordI lstS lstS G K qc (ΓOf A D) (TrOf T tl) τ c)))

end

end ExactMinCut.Section08.RoundedLink

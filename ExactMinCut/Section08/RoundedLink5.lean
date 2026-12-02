import Mathlib
import ExactMinCut.Section08.RoundedLink4
import ExactMinCut.Section08.RoundedLink2
import ExactMinCut.Section08.AggStep

/-!
# The machine's §8.2 generation has the faithful step's cell-count law

Paper reference: §8.2 (for each group `E_f`, Lemma 8.2 with denominator `κ_f` gives every original
edge an independent count `Pois(L c_a/κ_f)`, each occurrence an independent cell), Lemma 8.3
(independent Poisson cell counts), and the step law `AggStep.algOuterAgg_apply` (the faithful
step reads the paper cells of every edge, independent Poisson counts with means `paperMean`,
loops' counts deleted).

* `nOf D m L`: the machine's per-edge index counts (`cntI`) of the generated lists `L`.
* `genLaw_map_prod`: the generated edges are independent (product of the per-edge laws).
* `machine_counts_law`: for every finitely supported count array `Y`, the machine's probability
  of `nOf L = Y` is `lowLaw (pm-means) {Y}` (`RoundedLaw.edge_law` per edge).
* `tsum_genLaw_eq`: `∑_L genLaw L · Ψ(nOf L) = ∫ Ψ d lowLaw(pm-means)` for every `Ψ`.
* `cOf_eq_embP`: the faithful counts read off the machine's cells (`RoundedLink.cOf`) are the
  paper counts placed on the paper cells (`Bridge82.embP`).
* `lowLaw_map_drop`: deleting the loops' rows of `lowLaw (paperMean)` gives the law with zero means
  on the loops.
* **`rounded_counts_law`**: for every functional `Φ` of the cell configuration,
  `∑_L genLaw mm D 0 m L · Φ(cOf A D L) = ∫ Φ(embP A D (dropRows (loops G) n)) d lowLaw(paperMean
  G.cap A D)` when the machine's means are `c_a A_a` (loops `0`) — exactly the integral of
  `AggStep.algOuterAgg_apply` for a fixed initial-tree history.
-/

namespace ExactMinCut.Section08.RoundedLaw

open Finset MeasureTheory ProbabilityTheory ExactMinCut.Section08 ExactMinCut.Section08.GenSampler
  ExactMinCut.Probability ExactMinCut.Section09 ExactMinCut.Section09.AllCells ExactMinCut.Graph
open scoped ENNReal NNReal
open Classical

noncomputable section

variable (D : ℕ) [NeZero D]

/-! ### Independent edges -/

lemma map_fin_cons {β : Type} {k : ℕ} (q : PMF (Fin k → β)) (v : β) (Y : Fin (k + 1) → β) :
    (q.map (Fin.cons v)) Y = if Y 0 = v then q (Fin.tail Y) else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · rw [tsum_eq_single (Fin.tail Y)]
    · rw [ite_eq_left]; rw [← h, Fin.cons_self_tail]
    · intro w hw; rw [ite_eq_right]; rintro rfl; exact hw (by funext j; simp [Fin.tail])
  · refine ENNReal.tsum_eq_zero.2 fun w => ?_
    rw [ite_eq_right]; rintro rfl; exact h (Fin.cons_zero _ _)

/-- **The generated edges are independent.** -/
theorem genLaw_map_prod {β : Type} (mm : ℕ → ℝ≥0) (f : List (ℕ × ℕ) → β) :
    ∀ (k i : ℕ) (Y : Fin k → β),
      ((genLaw mm D i k).map fun L => fun j : Fin k => f (L.getD j [])) Y =
        ∏ j : Fin k, ((edgeLaw (mm (i + j)) D).map f) (Y j)
  | 0, i, Y => by
    simp only [genLaw, PMF.pure_map, PMF.pure_apply, univ_eq_empty, prod_empty]
    rw [ite_eq_left (Subsingleton.elim _ _)]
  | k + 1, i, Y => by
    have hstep : (genLaw mm D i (k + 1)).map (fun L => fun j : Fin (k + 1) => f (L.getD j [])) =
        (edgeLaw (mm i) D).bind fun l =>
          ((genLaw mm D (i + 1) k).map fun L => fun j : Fin k => f (L.getD j [])).map
            (Fin.cons (f l)) := by
      rw [genLaw, PMF.map_bind]
      congr 1
      funext l
      rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext L
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp
    rw [hstep, PMF.bind_apply]
    simp_rw [map_fin_cons, genLaw_map_prod mm f k (i + 1)]
    rw [Fin.prod_univ_succ, PMF.map_apply]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, Fin.tail]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun l => ?_
    by_cases h : Y 0 = f l
    · rw [ite_eq_left h, ite_eq_left h]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show i + 1 + (j : ℕ) = i + ((j : ℕ) + 1) by ring]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]

/-! ### All edges: the cell-count law -/

/-- The machine's per-edge index counts. -/
def nOf (m : ℕ) (L : List (List (ℕ × ℕ))) : Fin m → ℕ → ℕ := fun a => cntI D (L.getD a [])

/-- **Cell-count law of the machine's generation.** -/
theorem machine_counts_law {m : ℕ} [NeZero m] (mm : ℕ → ℝ≥0) (Y : Fin m → ℕ → ℕ) (hY : Y ∈ FinSupp) :
    ((genLaw mm D 0 m).map (nOf D m)) Y = TZero.lowLaw (fun a : Fin m => pm D (mm a)) {Y} := by
  obtain ⟨N, hN⟩ := hY
  have hD : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
  have h := genLaw_map_prod D mm (cntI D) m 0 Y
  simp only [zero_add] at h
  unfold nOf
  rw [h]
  have hs : ({Y} : Set (Fin m → ℕ → ℕ)) = Set.pi Set.univ fun a => {Y a} := by
    ext Z; simp [funext_iff]
  rw [hs, TZero.lowLaw, Measure.pi_pi]
  refine Finset.prod_congr rfl fun a _ => ?_
  exact edge_law D (mm a) (Y a) N fun i hi => hN a i (le_trans (Nat.le_mul_of_pos_right N hD) hi)

/-- The machine's counts are finitely supported. -/
lemma nOf_finSupp {m : ℕ} [NeZero m] (L : List (List (ℕ × ℕ))) : nOf D m L ∈ FinSupp := by
  refine ⟨(L.map fun l => (l.map (idx D)).sum).sum + 1, fun a i hi => ?_⟩
  unfold nOf cntI
  rw [List.countP_eq_zero]
  intro c hc hci
  simp only [decide_eq_true_eq] at hci
  have hmem : L.getD a [] ∈ L ∨ L.getD a [] = [] := by
    by_cases ha : (a : ℕ) < L.length
    · left; rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem _
    · right; rw [List.getD_eq_default _ _ (by omega)]
  rcases hmem with hmem | hmem
  · have h1 : idx D c ≤ ((L.getD a []).map (idx D)).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)
    have h2 : ((L.getD a []).map (idx D)).sum ≤ (L.map fun l => (l.map (idx D)).sum).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨_, hmem, rfl⟩)
    omega
  · rw [hmem] at hc; simp at hc

lemma tsum_map_mul {α β : Type} (p : PMF α) (g : α → β) (Ψ : β → ℝ≥0∞) :
    ∑' x, p x * Ψ (g x) = ∑' y, (p.map g) y * Ψ y := by
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (g x)]
  · rw [ite_eq_left rfl]
  · intro y hy; rw [ite_eq_right hy, zero_mul]

lemma pm_finSupp_compl {m : ℕ} [NeZero m] (mm : ℕ → ℝ≥0) :
    TZero.lowLaw (fun a : Fin m => pm D (mm a)) (FinSuppᶜ) = 0 := by
  have h := Bridge82.lowLaw_paper_finSupp_compl (E := Fin m) (D := D) (fun a => (mm a : ℝ))
    (fun _ => 1) (Nat.pos_of_ne_zero (NeZero.ne D)) (fun a => by simp)
  convert h using 3
  funext a i
  simp [pm, Bridge82.paperMean]

/-- **Expectations under the machine's generation.** -/
theorem tsum_genLaw_eq {m : ℕ} [NeZero m] (mm : ℕ → ℝ≥0) (Ψ : (Fin m → ℕ → ℕ) → ℝ≥0∞) :
    ∑' L, genLaw mm D 0 m L * Ψ (nOf D m L) =
      ∫⁻ n, Ψ n ∂(TZero.lowLaw (fun a : Fin m => pm D (mm a))) := by
  set μ := TZero.lowLaw (fun a : Fin m => pm D (mm a)) with hμ
  have hc := pm_finSupp_compl D (m := m) mm
  have hae : ∀ᵐ x ∂μ, x ∈ (FinSupp : Set (Fin m → ℕ → ℕ)) := by
    rw [ae_iff]; exact hc
  rw [← Measure.restrict_eq_self_of_ae_mem hae, lintegral_countable _ finSupp_countable,
    tsum_map_mul]
  rw [← tsum_subtype_eq_of_support_subset (s := (FinSupp : Set (Fin m → ℕ → ℕ)))]
  · refine tsum_congr fun Y => ?_
    rw [machine_counts_law D mm (Y : Fin m → ℕ → ℕ) Y.2, mul_comm]
  · intro Y hY
    by_contra hYs
    apply hY
    dsimp only
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.2 fun L => ?_, zero_mul]
    rw [ite_eq_right]
    rintro rfl
    exact hYs (nOf_finSupp D L)

/-! ### Placing the counts on the paper cells -/

lemma gridPt_idx {A : ℝ} {c : ℕ × ℕ} (hc : D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D) :
    gridPt A D ((c.1 : ℕ) : ℤ) c.2 = Bridge82.paperPt A D (idx D c) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  unfold Bridge82.paperPt
  have h1 : idx D c / D = c.1 := idx_div D hc
  have h2 : idx D c % D = 2 * D - c.2 := by
    unfold idx
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  congr 1
  omega

lemma evts_filter_edge (P : ℕ × ℕ → Prop) (a : ℕ) :
    ∀ (L : List (List (ℕ × ℕ))) (i : ℕ),
      ((evts i L).filter fun e => decide (e.1 = a ∧ P e.2)).length =
        if i ≤ a then ((L.getD (a - i) []).filter fun c => decide (P c)).length else 0
  | [], i => by simp [evts]
  | l :: L, i => by
    rw [evts, List.filter_append, List.length_append, evts_filter_edge P a L (i + 1)]
    have hmap : ((l.map fun c => (i, c.1, c.2)).filter fun e => decide (e.1 = a ∧ P e.2)).length =
        if i = a then (l.filter fun c => decide (P c)).length else 0 := by
      rw [List.filter_map, List.length_map]
      split_ifs with h
      · subst h; congr 1; apply List.filter_congr; intro c _; simp
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro c _; simp [h]
    rw [hmap]
    by_cases h : i = a
    · subst h; simp
    · by_cases h2 : i ≤ a
      · have h3 : i + 1 ≤ a := by omega
        rw [ite_eq_right h, zero_add, ite_eq_left h2, ite_eq_left h3]
        obtain ⟨d, rfl⟩ : ∃ d, a = i + 1 + d := ⟨a - (i + 1), by omega⟩
        rw [show i + 1 + d - i = d + 1 by omega, show i + 1 + d - (i + 1) = d by omega]
        rfl
      · rw [ite_eq_right h, ite_eq_right h2, ite_eq_right (by omega)]

/-- **The faithful counts of a machine run are the paper counts on the paper cells.** -/
theorem cOf_eq_embP {m : ℕ} [NeZero m] {A : Fin m → ℝ} (hA : ∀ a, 0 < A a)
    {L : List (List (ℕ × ℕ))} (hL : ∀ a : Fin m, ValidL D (L.getD a [])) :
    RoundedLink.cOf A D L = Bridge82.embP A D (nOf D m L) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  funext x
  obtain ⟨a, p⟩ := x
  unfold RoundedLink.cOf
  have h := evts_filter_edge (fun c => gridPt (A a) D ((c.1 : ℕ) : ℤ) c.2 = p) a L 0
  simp only [Nat.zero_le, ite_true, Nat.sub_zero] at h
  rw [show ((evts 0 L).filter fun e => decide (e.1 = ((a, p).1 : ℕ) ∧
      gridPt (A (a, p).1) D ((e.2.1 : ℕ) : ℤ) e.2.2 = (a, p).2)) =
      ((evts 0 L).filter fun e => decide (e.1 = (a : ℕ) ∧
        gridPt (A a) D ((e.2.1 : ℕ) : ℤ) e.2.2 = p)) from rfl, h]
  unfold Bridge82.embP nOf cntI
  simp only
  have hiff : ∀ c ∈ L.getD a [], (gridPt (A a) D ((c.1 : ℕ) : ℤ) c.2 = p ↔
      Bridge82.paperPt (A a) D (idx D c) = p) := fun c hc => by
    rw [gridPt_idx D (hL a c hc)]
  split_ifs with hex
  · rw [← List.countP_eq_length_filter]
    refine List.countP_congr fun c hc => ?_
    simp only [decide_eq_true_eq]
    rw [hiff c hc]
    have hinj := (Bridge82.paperPt_strictAnti (hA a) hD).injective
    constructor
    · intro h1
      exact hinj (h1.trans (Nat.find_spec hex).symm)
    · intro h1; rw [h1]; exact Nat.find_spec hex
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro c hc h1
    simp only [decide_eq_true_eq] at h1
    exact hex ⟨_, (hiff c hc).1 h1⟩

/-! ### Deleting the loops' rows -/

lemma poisProd_zero : LowCell.poisProd (0 : ℕ → ℝ≥0) = Measure.dirac (fun _ => 0) := by
  unfold LowCell.poisProd
  simp only [Pi.zero_apply, CountSampler.poisPMF_zero, PMF.toMeasure_pure]
  exact Measure.infinitePi_dirac _

/-- **Deleting the loops' rows of the paper counts.** -/
theorem lowLaw_map_drop {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (cap A : E → ℝ)
    (Lp : Finset E) :
    (TZero.lowLaw (Bridge82.paperMean cap A D)).map (AggStep.dropRows Lp) =
      TZero.lowLaw fun a => if a ∈ Lp then 0 else Bridge82.paperMean cap A D a := by
  have hf : ∀ a : E, Measurable (fun x : ℕ → ℕ => if a ∈ Lp then (fun _ : ℕ => 0) else x) := by
    intro a; split_ifs
    · exact measurable_const
    · exact measurable_id
  have hdrop : AggStep.dropRows Lp =
      fun (x : E → ℕ → ℕ) (a : E) => (fun x : ℕ → ℕ => if a ∈ Lp then (fun _ : ℕ => 0) else x) (x a) := by
    funext x a i
    unfold AggStep.dropRows
    split_ifs <;> rfl
  rw [hdrop, TZero.lowLaw, Measure.pi_map_pi (fun a => (hf a).aemeasurable), TZero.lowLaw]
  congr 1
  funext a
  split_ifs with ha
  · rw [Measure.map_const, measure_univ, one_smul, poisProd_zero]
  · exact Measure.map_id

/-! ### The rounded call's cell configuration has the faithful law -/

/-- **The machine's §8.2 generation has the faithful step's cell-count law.** For a fixed
initial-tree history (deadlines `A`), when the machine's per-edge means are `c_a A_a` (loops `0`),
every functional of the faithful configuration `cOf A D L` read off the machine's cells has the
expectation of the faithful step (`AggStep.algOuterAgg_apply`): the paper counts `n` with law
`lowLaw (paperMean G.cap A D)`, loops' rows deleted, placed on the paper cells. -/
theorem rounded_counts_law {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m)) {A : Fin m → ℝ}
    (hA : ∀ a, 0 < A a) (hcap : ∀ a, 0 ≤ G.cap a) (mm : ℕ → ℝ≥0)
    (hmm : ∀ a : Fin m, mm a = if a ∈ AggStep.loops G then 0 else Real.toNNReal (G.cap a * A a))
    (Φ : (Fin m × ℝ → ℕ) → ℝ≥0∞) :
    ∑' L, genLaw mm D 0 m L * Φ (RoundedLink.cOf A D L) =
      ∫⁻ x, Φ (Bridge82.embP A D (AggStep.dropRows (AggStep.loops G) x))
        ∂(TZero.lowLaw (Bridge82.paperMean G.cap A D)) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  -- on the support, the cells are valid
  have hsupp : ∀ L, genLaw mm D 0 m L ≠ 0 → ∀ a : Fin m, ValidL D (L.getD a []) := by
    intro L hL a c hc
    rw [genLaw_apply] at hL
    split_ifs at hL with hlen
    · have ha : (a : ℕ) ∈ range m := mem_range.2 a.isLt
      have hne := (Finset.prod_ne_zero_iff.1 hL) a ha
      simp only [zero_add] at hne
      rw [edgeLaw_apply] at hne
      have hc0 : cellPMF D c ≠ 0 := by
        intro h0; apply hne
        rw [List.prod_eq_zero (List.mem_map.2 ⟨c, hc, h0⟩), mul_zero]
      by_contra hk
      rw [cellPMF_apply, ite_eq_right hk] at hc0
      exact hc0 rfl
    · exact absurd rfl hL
  have hL : ∑' L, genLaw mm D 0 m L * Φ (RoundedLink.cOf A D L) =
      ∑' L, genLaw mm D 0 m L * (Φ ∘ Bridge82.embP A D) (nOf D m L) := by
    refine tsum_congr fun L => ?_
    by_cases h : genLaw mm D 0 m L = 0
    · rw [h, zero_mul, zero_mul]
    · rw [cOf_eq_embP D hA (hsupp L h)]; rfl
  rw [hL, tsum_genLaw_eq D mm]
  -- the faithful side
  have hmeans : (fun a : Fin m => pm D (mm a)) =
      fun a => if a ∈ AggStep.loops G then 0 else Bridge82.paperMean G.cap A D a := by
    funext a i
    rw [hmm a]
    split_ifs with ha
    · simp [pm]
    · unfold pm Bridge82.paperMean
      rw [Real.coe_toNNReal _ (mul_nonneg (hcap a) (hA a).le)]
  rw [hmeans, ← lowLaw_map_drop D G.cap A (AggStep.loops G)]
  have hmeas : Measurable (AggStep.dropRows (AggStep.loops G) : (Fin m → ℕ → ℕ) → _) := by
    rw [measurable_pi_iff]; intro a; rw [measurable_pi_iff]; intro i
    by_cases ha : a ∈ AggStep.loops G
    · simp only [AggStep.dropRows, ha, ↓reduceIte]; exact measurable_const
    · simp only [AggStep.dropRows, ha, ↓reduceIte]
      exact (measurable_pi_apply i).comp (measurable_pi_apply a)
  have hc := pm_finSupp_compl D (m := m) mm
  rw [hmeans, ← lowLaw_map_drop D G.cap A (AggStep.loops G)] at hc
  rw [lintegral_map' (aemeasurable_of_countable finSupp_countable hc _) hmeas.aemeasurable]
  rfl

end

end ExactMinCut.Section08.RoundedLaw

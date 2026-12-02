import Mathlib
import ExactMinCut.Section09.SlotCoupling2
import ExactMinCut.Section10.Step_Data

/-!
# Removing the two §9 modelling caveats

**(1) Frozen horizon.** The §9/§10 analysis runs the slot process on the schedule frozen after the
horizon batch `M` (`Section10.truncS`), dropping every later cell and every initial tree introduced
after the horizon. This file shows the frozen and the full schedule give the *same* law for every
quantity that depends only on the first `(M+1)·|E|` slots (that is, on batches `0, …, M`):

* `Ex_hist_congr`: two sequential laws that agree on all histories shorter than `n` have the same
  `n`-step law.
* `Ex_hist_take`: the law of the first `n` outcomes of an `N`-step history (`n ≤ N`) is the `n`-step
  law (marginalisation).
* `AgreeUpTo S S' M`: two schedules with the same tree lists and means in batches `≤ M`.
  `agreeUpTo_truncS`: the frozen schedule agrees with the full one.
* `stOf_agree`: agreeing schedules give identical process states on histories of length
  `≤ (M+1)·|E|`.
* **`horizon_irrelevant`**: for agreeing schedules, every functional of the state after the first
  `n ≤ (M+1)·|E|` slots has the same expectation, for any history lengths `N, N' ≥ n`.
  **`truncS_irrelevant`** specialises it to the frozen schedule. In particular, the initial trees
  introduced after the horizon (dropped by `truncS` and by `Section10.treesOf`) and all cells after
  batch `M` do not affect the selected forests (batches `≤ M`) or the stopping event (which is read
  at the horizon index `M`), so the guarantees proved for the frozen schedule hold for the full one.

**(2) Cells before `t₀`.** The grid of an edge accumulates at `0` (`gridSet`), so there are
*infinitely many* cells ending before `t₀`; a finite list of low cells, as `coupling_grid` allows,
cannot enumerate them. The paper avoids this ("the potential grid points accumulating at zero cause
no problem", §9.1) because only the total low length `≤ c(E)t` matters. We model the low part as
**one lumped Poisson count per edge**, the occurrences of edge `a` at times `≤ t₀`, with mean equal
to batch `0`'s mean. This is justified by Poisson colouring (`Section08.poisson_colouring`,
`cell_counts_poisson`, which already lumps all deep cells `r ≥ R` into one cell): an edge's total
`Po(m)` count assigned independently to cells splits into independent Poisson counts per colour
class, and the low class is one colour.

* `lowEvsL`, `lowMeanL`: the lumped low events (batch-0 tree insertions, then the low occurrences)
  and means.
* `algQ_lumped`: with the lumped low part, the algorithm's draw sequence *is* the slot law.
* `algSt_lumped`: the algorithm's batch-boundary states are the slot model's.
* **`coupling_lumped_eq`**: hence `E_alg[F] = E_slot[F]` exactly for every functional `F` of the
  batch-boundary states — no `t₀` error term and no hypothesis on low cells.
* **`coupling_grid_lumped`**: `coupling_grid` with its two low-cell hypotheses (`hlowZ`, `hlow`)
  discharged for the lumped model.

**What is not proved here.** That the lumped mean equals the grid's total low length times `c_a`
(`c_a ×` the last grid point `≤ t₀`, by telescoping over the infinitely many low cells), i.e. the
countable-additivity identity linking the cell-level colouring to the lumped mean, is not
formalized; the lumped mean is *taken* to be batch `0`'s mean of the grid schedule, which is how
`gridSchedule` defines it.
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

/-! ### (1) Sequential laws agreeing on short histories -/

/-- One step of the sequential law, as an expectation. -/
lemma Ex_hist_succ' (P : List ℕ → PMF ℕ) (n : ℕ) (f : List ℕ → ℝ≥0∞) :
    Ex (hist P (n + 1)) f = Ex (hist P n) (fun h => Ex (P h) (fun x => f (h ++ [x]))) := by
  rw [hist, Ex_bind]
  simp only [Ex_map]
  rfl

/-- **Laws agreeing on short histories.** -/
theorem Ex_hist_congr (P P' : List ℕ → PMF ℕ) (n : ℕ)
    (hP : ∀ h : List ℕ, h.length < n → P h = P' h) (f : List ℕ → ℝ≥0∞) :
    Ex (hist P n) f = Ex (hist P' n) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Ex_hist_succ', Ex_hist_succ']
    rw [Ex_congr_supp (hist P n) (g := fun h => Ex (P' h) (fun x => f (h ++ [x])))
      (fun h hh => by rw [hP h (by rw [hist_length P n h hh]; omega)])]
    exact ih (fun h hh => hP h (by omega)) _

/-- **Marginalisation.** The first `n` outcomes of an `N`-step history have the `n`-step law. -/
theorem Ex_hist_take (P : List ℕ → PMF ℕ) {n N : ℕ} (hnN : n ≤ N) (f : List ℕ → ℝ≥0∞) :
    Ex (hist P N) (fun h => f (h.take n)) = Ex (hist P n) f := by
  induction N, hnN using Nat.le_induction with
  | base =>
    exact Ex_congr_supp _ fun h hh => by
      rw [List.take_of_length_le (by rw [hist_length P n h hh])]
  | succ N hN ih =>
    rw [Ex_hist_succ', ← ih]
    refine Ex_congr_supp _ fun h hh => ?_
    have hl := hist_length P N h hh
    have hrw : ∀ x : ℕ, (h ++ [x]).take n = h.take n :=
      fun x => List.take_append_of_le_length (by omega)
    simp only [hrw]
    exact Ex_const _ _

/-! ### Schedules agreeing up to the horizon -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- Two schedules with the same initial trees and means in batches `≤ M`. -/
def AgreeUpTo (S S' : Schedule E) (M : ℕ) : Prop :=
  ∀ j ≤ M, S.trees j = S'.trees j ∧ S.mean j = S'.mean j

lemma agreeUpTo_truncS (S : Schedule E) (M : ℕ) : AgreeUpTo S (Section10.truncS S M) M := by
  intro j hj
  refine ⟨?_, ?_⟩
  · show S.trees j = if j ≤ M then S.trees j else []
    simp [hj]
  · funext a
    show S.mean j a = if j ≤ M then S.mean j a else 0
    simp [hj]

lemma slotBatch_le_of_lt {k M : ℕ} (hk : k < (M + 1) * Fintype.card E) :
    slotBatch (E := E) k ≤ M := by
  unfold slotBatch
  have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)
  omega

lemma slotLawS_agree {S S' : Schedule E} {M : ℕ} (hS : AgreeUpTo S S' M) (h : List ℕ)
    (hh : h.length < (M + 1) * Fintype.card E) : slotLawS S h = slotLawS S' h := by
  unfold slotLawS
  rw [(hS _ (slotBatch_le_of_lt hh)).2]

variable (G : Multigraph V E) (K : ℕ)

/-- **Agreeing schedules give the same states** on histories within the horizon. -/
theorem stOf_agree {S S' : Schedule E} {M : ℕ} (hS : AgreeUpTo S S' M) (h : List ℕ)
    (hh : h.length ≤ (M + 1) * Fintype.card E) : stOf G K S h = stOf G K S' h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih =>
    rw [List.length_append, List.length_singleton] at hh
    rw [stOf_snoc, stOf_snoc, ih (by omega)]
    unfold slotStep pre
    rw [(hS _ (slotBatch_le_of_lt (by omega))).1]

/-- **(1) The horizon is irrelevant.** For schedules agreeing in batches `≤ M`, every functional of
the state after the first `n ≤ (M+1)·|E|` slots has the same expectation, for any history lengths
`N, N' ≥ n`. -/
theorem horizon_irrelevant {S S' : Schedule E} {M : ℕ} (hS : AgreeUpTo S S' M) {n N N' : ℕ}
    (hn : n ≤ (M + 1) * Fintype.card E) (hN : n ≤ N) (hN' : n ≤ N')
    (F : PState E → ℝ≥0∞) :
    Ex (hist (slotLawS S) N) (fun h => F (stOf G K S (h.take n))) =
      Ex (hist (slotLawS S') N') (fun h => F (stOf G K S' (h.take n))) := by
  rw [Ex_hist_take _ hN (fun h => F (stOf G K S h)),
    Ex_hist_take _ hN' (fun h => F (stOf G K S' h))]
  rw [Ex_hist_congr (slotLawS S) (slotLawS S') n
    (fun h hh => slotLawS_agree hS h (by omega))]
  exact Ex_congr_supp _ fun h hh => by
    rw [stOf_agree G K hS h (by rw [hist_length _ n h hh]; exact hn)]

/-- **(1) for the frozen schedule.** Freezing after batch `M` (dropping later cells and the initial
trees introduced after the horizon) changes no expectation of a functional of batches `≤ M`. -/
theorem truncS_irrelevant (S : Schedule E) (M : ℕ) {n N N' : ℕ}
    (hn : n ≤ (M + 1) * Fintype.card E) (hN : n ≤ N) (hN' : n ≤ N') (F : PState E → ℝ≥0∞) :
    Ex (hist (slotLawS S) N) (fun h => F (stOf G K S (h.take n))) =
      Ex (hist (slotLawS (Section10.truncS S M)) N')
        (fun h => F (stOf G K (Section10.truncS S M) (h.take n))) :=
  horizon_irrelevant G K (agreeUpTo_truncS S M) hn hN hN' F

/-! ### (2) Lumped low cells -/

variable (S : Schedule E)

/-- The lumped low means: one Poisson count per edge, with batch `0`'s mean. -/
noncomputable def lowMeanL (k : ℕ) : ℝ≥0 := S.mean (slotBatch (E := E) k) (slotEdge k)

/-- The lumped low events: batch-0 tree insertions, then the low occurrences. -/
noncomputable def lowEvsL (l : List ℕ) : List (Event E) := evsOf S l

/-- With the lumped low part, the algorithm's draws are exactly the slot law. -/
theorem algQ_lumped :
    (fun h : List ℕ => algQ S (Fintype.card E) (lowMeanL S) h.length) = slotLawS S := by
  funext h
  unfold algQ slotLawS lowMeanL slotQ
  split_ifs with hk
  · rfl
  · congr 2 <;> congr 1 <;> omega

/-- The algorithm's batch-boundary states are the slot model's. -/
theorem algSt_lumped (g : List ℕ) (hg : Fintype.card E ≤ g.length) (j : ℕ) :
    algSt G K S (Fintype.card E) (lowEvsL S) g j = slotSt G K S g j := by
  unfold algSt slotSt lowEvsL
  rw [stOf_eq_run, Nat.succ_mul, Nat.add_comm (j * _), List.take_add, evsOf_append,
    List.length_take, min_eq_left hg]

/-- **(2) Exact coupling with lumped low cells.** For every functional of the batch-boundary
states, the algorithm and the slot model have the same expectation. -/
theorem coupling_lumped_eq (nT : ℕ) (F : (ℕ → PState E) → ℝ≥0∞) :
    Ex (histQ (algQ S (Fintype.card E) (lowMeanL S)) (Fintype.card E + nT))
        (fun g => F (algSt G K S (Fintype.card E) (lowEvsL S) g)) =
      Ex (hist (slotLawS S) (Fintype.card E + nT)) (fun h => F (slotSt G K S h)) := by
  unfold histQ
  rw [algQ_lumped]
  refine Ex_congr_supp _ fun g hg => ?_
  have hl := hist_length _ _ g hg
  congr 1
  funext j
  exact algSt_lumped G K S g (by omega) j

/-- The lumped low part satisfies `coupling_le`'s low-cell hypotheses. -/
lemma lumped_hlowZ (l : List ℕ) (hl : l.length = Fintype.card E) (hZ : AllZero l) :
    ∃ tl : List E, lowEvsL S l = tl.map Event.tree ∧ tl.toFinset = (S.trees 0).toFinset := by
  refine ⟨S.trees 0, ?_, rfl⟩
  have hrep : l = List.replicate (Fintype.card E - 1 + 1) 0 := by
    rw [Nat.sub_add_cancel Fintype.card_pos]
    exact List.eq_replicate_iff.2 ⟨hl, hZ⟩
  unfold lowEvsL
  rw [hrep, evsOf_replicate_zero S _ (by have := Fintype.card_pos (α := E); omega)]

lemma lumped_hlow :
    ∑ k ∈ range (Fintype.card E), (lowMeanL S k : ℝ) ≤ ∑ a, (S.mean 0 a : ℝ) :=
  le_of_eq (sum_slot0 S)

variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {t₀ : ℝ} {cap : E → ℝ} {δ : ℝ}

/-- **`coupling_grid` with no low-cell hypotheses** (lumped model). -/
theorem coupling_grid_lumped (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
    (hcap : ∀ a, 0 ≤ cap a) (nT : ℕ) (F : (ℕ → PState E) → ℝ≥0∞) (hF : ∀ s, F s ≤ 1) :
    Ex (histQ (algQ (gridSchedule Γ Tr τ t₀ cap) (Fintype.card E)
          (lowMeanL (gridSchedule Γ Tr τ t₀ cap))) (Fintype.card E + nT))
        (fun g => F (algSt G K (gridSchedule Γ Tr τ t₀ cap) (Fintype.card E)
          (lowEvsL (gridSchedule Γ Tr τ t₀ cap)) g)) ≤
      Ex (hist (slotLawS (gridSchedule Γ Tr τ t₀ cap)) (Fintype.card E + nT))
          (fun h => F (slotSt G K (gridSchedule Γ Tr τ t₀ cap) h)) +
        ENNReal.ofReal (∑ a, cap a * t₀) :=
  coupling_grid G K hΓ hδ ht₀ hcap (Fintype.card E) _ _
    (lumped_hlowZ _) (lumped_hlow _) nT F hF

end ExactMinCut.Section09

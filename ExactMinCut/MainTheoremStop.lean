import Mathlib
import ExactMinCut.MainTheoremTie

/-!
# The faithful main theorem with the paper's data-dependent selection time

Paper reference: §8.3–§8.4 (Algorithm 2, step 4), §9, §10.

The faithful chain of `MainTheoremTie.lean` reads the selected forest at the fixed analysis time
`x = T_max = 2.004K/λ`. The algorithm does not know `λ`; it selects its prefix by a stopping rule
(paper, Algorithm 2, step 4): *"If the initial partition meets the threshold, select the empty
prefix. Otherwise … take the first complete physical time meeting the component bound in the last
partition. Choose an index `I` uniformly and take its MST prefix as `F`."*

This file formalizes that rule and re-derives the chain for it.

* `Meet G K qc st`: the last partition (index `K − 1`) has fewer than `qc + 1` components.
* `selListL lst … c x`: the algorithm's selected event list. The empty list if the empty state
  meets the bound; otherwise the event list through the first event time `p ≤ x` whose state meets
  the bound; if no event time `≤ x` meets it, the list through `x` (a failure event of small
  probability; the bound `x = T_max` is only an analysis cut-off and enters the law only on that
  event).
* Slot side: the closures of `Theorem_9_9_Slot.lean` accept any stopping rule `b₀` with
  `b₀ ≤ M` off the stopping-failure event; `cut_good_slotS`, `m49_good_slotS`, `m74_good_slotS`
  instantiate them with the slot model's first meeting batch `bselS`.
* Transfer (`transfer_sel`): the algorithm's expected good-index fraction at its own selected state
  is at least the slot model's at every split `t`, by an explicit coupling at `t` (identical
  selections when no low cell is occupied, `run_selList_eq`), the countable coupling
  (`coupling_grid_countable`), and the limit `t → 0` (`tzero_limit`).
* The step law `algLawS`, its guarantee for the three targets, the outer mixture, the tower
  `lawAtStop` and the main theorems `main_faithful_stop_all`, `main_faithful_stop_whp`,
  `main_faithful_stop_depth`, and `main_faithful_stop_id` for the paper's edge-identifier
  tie-break. The sole remaining hypothesis is, as before, the expected-work bound.
-/

namespace ExactMinCut.StopMain

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Probability
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStep ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.TieMain Real
open scoped ENNReal NNReal

noncomputable section

/-! ### The selection rule -/

section Select

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The component bound is met** in the last partition: fewer than `qc + 1` components. -/
def Meet (G : Multigraph V E) (K : ℕ) (qc : ℝ) (st : PState E) : Prop :=
  (cnt G st (K - 1) : ℝ) - 1 < qc

/-- The first index `b ≤ M` satisfying `P`, or `M` if there is none. -/
def firstB (P : ℕ → Prop) (M : ℕ) : ℕ :=
  if h : ∃ b, b ≤ M ∧ P b then Nat.find h else M

lemma firstB_le (P : ℕ → Prop) (M : ℕ) : firstB P M ≤ M := by
  unfold firstB
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

lemma firstB_spec {P : ℕ → Prop} {M : ℕ} (h : ∃ b, b ≤ M ∧ P b) :
    P (firstB P M) ∧ ∀ b, b < firstB P M → ¬P b := by
  unfold firstB
  rw [dif_pos' h]
  refine ⟨(Nat.find_spec h).2, fun b hb hP => Nat.find_min h hb ⟨?_, hP⟩⟩
  exact (hb.trans_le (Nat.find_spec h).1).le

lemma firstB_none {P : ℕ → Prop} {M : ℕ} (h : ¬∃ b, b ≤ M ∧ P b) : firstB P M = M := by
  unfold firstB; simp only [h, ↓reduceDIte]

lemma firstB_congr {P Q : ℕ → Prop} {M : ℕ} (h : ∀ b, b ≤ M → (P b ↔ Q b)) :
    firstB P M = firstB Q M := by
  by_cases hP : ∃ b, b ≤ M ∧ P b
  · have hQ : ∃ b, b ≤ M ∧ Q b := let ⟨b, hb, hb'⟩ := hP; ⟨b, hb, (h b hb).1 hb'⟩
    have h1 := firstB_spec hP
    have h2 := firstB_spec hQ
    have hle1 := firstB_le P M
    have hle2 := firstB_le Q M
    refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
    · exact h1.2 _ hlt ((h _ hle2).2 h2.1)
    · exact h2.2 _ hlt ((h _ hle1).1 h1.1)
  · have hQ : ¬∃ b, b ≤ M ∧ Q b := fun ⟨b, hb, hb'⟩ => hP ⟨b, hb, (h b hb).2 hb'⟩
    rw [firstB_none hP, firstB_none hQ]

variable [Nonempty E]

/-- The slot model's selected batch: the first batch `b ≤ M` whose boundary state meets the
bound. -/
def bselS (G : Multigraph V E) (K : ℕ) (qc : ℝ) (S : Schedule E) (M : ℕ) (h : List ℕ) : ℕ :=
  firstB (fun b => Meet G K qc (stOf G K S (h.take ((b + 1) * Fintype.card E)))) M

/-- The slot model's selected state. -/
def selSt (G : Multigraph V E) (K : ℕ) (qc : ℝ) (S : Schedule E) (M : ℕ) (h : List ℕ) :
    PState E :=
  stOf G K S (h.take ((bselS G K qc S M h + 1) * Fintype.card E))

/-- The selection read on a sequence of batch-boundary states. -/
def selSeq (G : Multigraph V E) (K : ℕ) (qc : ℝ) (M : ℕ) (s : ℕ → PState E) : PState E :=
  s (firstB (fun j => Meet G K qc (s j)) M)

lemma selSeq_slotSt (G : Multigraph V E) (K : ℕ) (qc : ℝ) (S : Schedule E) (M : ℕ)
    (h : List ℕ) : selSeq G K qc M (slotSt G K S h) = selSt G K qc S M h := rfl

end Select

/-! ### The slot side with the selection rule as stopping index -/

section SlotSide

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {K : ℕ} {S : Schedule E} {M : ℕ} [Nonempty V]

omit [Nonempty V] in
lemma bselS_le (G : Multigraph V E) (K : ℕ) (qc : ℝ) (S : Schedule E) (M : ℕ) (h : List ℕ) :
    bselS G K qc S M h ≤ M := firstB_le _ _

omit [Nonempty V] in
lemma stopdef_sel (hS : SlotOK G K S M) {qc : ℝ} (h : List ℕ)
    (hh : ¬StopEv G K S ((M + 1) * Fintype.card E) qc h) :
    (bselS G K qc S M h + 1) * Fintype.card E ≤ h.length ∧
      S.t (bselS G K qc S M h) ≤ 2004 / 1000 * K / G.minCut := by
  unfold StopEv at hh
  push Not at hh
  have hb := bselS_le G K qc S M h
  refine ⟨le_trans (Nat.mul_le_mul_right _ (by omega)) hh.1, ?_⟩
  exact (monotone_nat_of_le_succ hS.hmono hb).trans hS.hThi

/-- **Slot side, minimum cut, at the selected batch.** -/
theorem cut_good_slotS (hS : SlotOK G K S M) {p : ℝ} (hp1 : p ≤ 1) (hKn : 1000 ≤ K)
    (hlam : 0 < G.minCut) {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    {C : Finset V} (hC : G.IsMinCut C) (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e) :
    ENNReal.ofReal (1 / 200 - 1 / 10000) ≤ Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
      (fun h => avgI K (GoodC G C) (selSt G K qc S M h)) := by
  have hK1 : 1 ≤ K := by omega
  set δ : ℝ := 1 / (1024 * (K : ℝ) + 1) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hM0 : 0 ≤ S.t M := le_trans (by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    positivity) hS.hTlo
  have hε := eps_cond hKn hlam hM0 hS.hThi hδ
  set E0 := exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) with hE0def
  have hE0 : 0 ≤ E0 := (exp_pos _).le
  have hE0' : E0 ≤ 2 := exp_factor_le_two hlam hS.ht0 hS.ht0small
  have hstop := stop_bound (G := G) (K := K) S hK1 hlam hδ0 hS.ht0 hS.hmono hS.hmesh hS.hlo
    hS.hhi hε hS.hTlo (by linarith) (qc := qc) hq
  have hp10 : p / 10000 ≤ 1 / 10000 := by linarith
  have hsum := ((cut_fail_le hK1 hR hE0 hE0' (Es := ENNReal.ofReal
    (2002 * R * E0 * exp (-(K / 3000000)))) le_rfl).trans
      (ENNReal.ofReal_le_ofReal hbudget)).trans (ENNReal.ofReal_le_ofReal hp10)
  have hcut : ∑ a ∈ univ.filter (G.Crosses C), G.cap a ≤ G.minCut := by
    have := hC.2
    unfold Multigraph.cutCap Multigraph.capOf Multigraph.boundary at this
    rw [this]
  have hmain := cut_closure G K S C hKn hδ hlam hcut htrees hS.hlo hS.hhi hS.hmesh hS.ht0
    hS.hmono hS.ht0small (hS.hvC C hC) ((M + 1) * Fintype.card E) (bselS G K qc S M)
    (StopEv G K S ((M + 1) * Fintype.card E) qc) (stopdef_sel hS) hstop (p := 1) zero_le_one
    le_rfl hsum
    (fun h i => if GoodC G C (selSt G K qc S M h) i then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num)
    (fun h i hg => le_of_eq (by rw [eq_comm, ite_eq_left_iff]; intro hn; exact absurd hg hn))
  exact hmain

/-- **Slot side, marked set `≤ .49λ`, at the selected batch.** -/
theorem m49_good_slotS (hS : SlotOK G K S M) {p : ℝ} (hp1 : p ≤ 1) (hKn : 1000 ≤ K)
    (hlam : 0 < G.minCut) {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    {B : Finset E} (hBcap : ∑ b ∈ B, G.cap b ≤ 49 / 100 * G.minCut) :
    ENNReal.ofReal (1 / 200 - 1 / 10000) ≤ Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
      (fun h => avgI K (Good49 B) (selSt G K qc S M h)) := by
  have hK1 : 1 ≤ K := by omega
  set δ : ℝ := 1 / (1024 * (K : ℝ) + 1) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hM0 : 0 ≤ S.t M := le_trans (by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    positivity) hS.hTlo
  have hε := eps_cond hKn hlam hM0 hS.hThi hδ
  set E0 := exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) with hE0def
  have hE0 : 0 ≤ E0 := (exp_pos _).le
  have hE0' : E0 ≤ 2 := exp_factor_le_two hlam hS.ht0 hS.ht0small
  have hstop := stop_bound (G := G) (K := K) S hK1 hlam hδ0 hS.ht0 hS.hmono hS.hmesh hS.hlo
    hS.hhi hε hS.hTlo (by linarith) (qc := qc) hq
  have hp10 : p / 10000 ≤ 1 / 10000 := by linarith
  have hsum := ((marked49_fail_le hK1 hR hE0 hE0' (Es := ENNReal.ofReal
    (2002 * R * E0 * exp (-(K / 3000000)))) le_rfl).trans
      (ENNReal.ofReal_le_ofReal hbudget)).trans (ENNReal.ofReal_le_ofReal hp10)
  have hKr : (1000 : ℝ) ≤ K := by exact_mod_cast hKn
  have hB74 : G.capOf B ≤ 74 / 100 * G.minCut := by
    unfold Multigraph.capOf; nlinarith
  have hmain := marked49_closure G K S B hlam hKr hBcap hS.hhi (hS.hvB B hB74)
    ((M + 1) * Fintype.card E) (bselS G K qc S M)
    (StopEv G K S ((M + 1) * Fintype.card E) qc) (stopdef_sel hS) hstop (p := 1) zero_le_one
    le_rfl hsum
    (fun h i => if Good49 B (selSt G K qc S M h) i then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num)
    (fun h i hg => le_of_eq (by rw [eq_comm, ite_eq_left_iff]; intro hn; exact absurd hg hn))
  exact hmain

/-- **Slot side, marked set `≤ .74λ`, at the selected batch.** -/
theorem m74_good_slotS (hS : SlotOK G K S M) {p : ℝ} (hp1 : p ≤ 1) (hKn : 1000 ≤ K)
    (hlam : 0 < G.minCut) {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    {B : Finset E} (hBcap : ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut) :
    ENNReal.ofReal (1 / 200 - 1 / 10000) ≤ Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
      (fun h => avgI K (Good74 G B) (selSt G K qc S M h)) := by
  have hK1 : 1 ≤ K := by omega
  set δ : ℝ := 1 / (1024 * (K : ℝ) + 1) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hM0 : 0 ≤ S.t M := le_trans (by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    positivity) hS.hTlo
  have hε := eps_cond hKn hlam hM0 hS.hThi hδ
  set E0 := exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) with hE0def
  have hE0 : 0 ≤ E0 := (exp_pos _).le
  have hE0' : E0 ≤ 2 := exp_factor_le_two hlam hS.ht0 hS.ht0small
  have hstop := stop_bound (G := G) (K := K) S hK1 hlam hδ0 hS.ht0 hS.hmono hS.hmesh hS.hlo
    hS.hhi hε hS.hTlo (by linarith) (qc := qc) hq
  have hp10 : p / 10000 ≤ 1 / 10000 := by linarith
  have hsum := ((marked74_fail_le hK1 hR hE0 hE0' (Es := ENNReal.ofReal
    (2002 * R * E0 * exp (-(K / 3000000)))) le_rfl).trans
      (ENNReal.ofReal_le_ofReal hbudget)).trans (ENNReal.ofReal_le_ofReal hp10)
  have hmain := marked74_closure G K S B hlam hKn hδ hBcap hS.hlo hS.hhi (hS.hvB B hBcap)
    ((M + 1) * Fintype.card E) (bselS G K qc S M)
    (StopEv G K S ((M + 1) * Fintype.card E) qc) (stopdef_sel hS) hstop (p := 1) zero_le_one
    le_rfl hsum
    (fun h i => if Good74 G B (selSt G K qc S M h) i then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num)
    (fun h i hg => le_of_eq (by rw [eq_comm, ite_eq_left_iff]; intro hn; exact absurd hg hn))
  exact hmain

omit [Nonempty V] in
/-- The selected state only reads batches `≤ M`: agreeing schedules select the same state. -/
lemma selSt_agree {S S' : Schedule E} (hSS : AgreeUpTo S S' M) (qc : ℝ) (h : List ℕ)
    (hh : h.length ≤ (M + 1) * Fintype.card E) :
    selSt G K qc S M h = selSt G K qc S' M h := by
  have hpre : ∀ b, b ≤ M → stOf G K S (h.take ((b + 1) * Fintype.card E)) =
      stOf G K S' (h.take ((b + 1) * Fintype.card E)) := fun b _ =>
    stOf_agree G K hSS _ ((List.length_take_le' _ _).trans hh)
  have hb : bselS G K qc S M h = bselS G K qc S' M h :=
    firstB_congr fun b hb => by rw [hpre b hb]
  unfold selSt
  rw [hb]
  exact hpre _ (bselS_le G K qc S' M h)

omit [Nonempty V] in
/-- The selected state depends only on the first `(M + 1)|E|` entries. -/
lemma selSt_take (qc : ℝ) (h : List ℕ) :
    selSt G K qc S M (h.take ((M + 1) * Fintype.card E)) = selSt G K qc S M h := by
  have hk : ∀ b, b ≤ M → (h.take ((M + 1) * Fintype.card E)).take ((b + 1) * Fintype.card E) =
      h.take ((b + 1) * Fintype.card E) := fun b hb => by
    rw [List.take_take]
    congr 1
    exact min_eq_left (Nat.mul_le_mul_right _ (by omega))
  have hb : bselS G K qc S M (h.take ((M + 1) * Fintype.card E)) = bselS G K qc S M h :=
    firstB_congr fun b hb => by rw [hk b hb]
  unfold selSt
  rw [hb, hk _ (bselS_le G K qc S M h)]

omit [Nonempty V] in
/-- **From the frozen schedule to the unfrozen one**, for the selected state. -/
lemma sel_trunc (Good : PState E → ℕ → Prop) (qc : ℝ) (S : Schedule E) (M : ℕ) :
    Ex (hist (slotLawS (truncS S M)) ((M + 1) * Fintype.card E))
        (fun h => avgI K Good (selSt G K qc (truncS S M) M h)) =
      Ex (hist (slotLawS S) (Fintype.card E + M * Fintype.card E))
        (fun h => avgI K Good (selSt G K qc S M h)) := by
  have hn : Fintype.card E + M * Fintype.card E = (M + 1) * Fintype.card E := by ring
  rw [hn]
  have hag := agreeUpTo_truncS S M
  rw [Ex_hist_congr (slotLawS (truncS S M)) (slotLawS S) ((M + 1) * Fintype.card E)
    (fun h hh => (slotLawS_agree hag h hh).symm)]
  refine Ex_congr_supp _ fun h hh => ?_
  rw [selSt_agree hag qc h (le_of_eq (hist_length _ _ h hh))]

end SlotSide

/-! ### The algorithm's selection -/

section AlgSel

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- The algorithm's state at time `p` (all events at times `≤ p`). -/
def stAt (G : Multigraph V E) (K : ℕ) (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ)
    (c : E × ℝ → ℕ) (p : ℝ) : PState E :=
  runEvents G K PState.empty (evAlg Γ Tr τ c p)

/-- The event times `≤ x` at which the bound is met. -/
def meetT (G : Multigraph V E) (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ)
    (c : E × ℝ → ℕ) (x : ℝ) : Finset ℝ :=
  (times Γ Tr τ c x).filter fun p => Meet G K qc (stAt G K Γ Tr τ c p)

/-- **The algorithm's selected event list** (Algorithm 2, step 4): the empty prefix if the
initial partition meets the bound; otherwise the events through the first complete event time
meeting the bound; the events through `x` if no event time `≤ x` meets it. -/
def selListL (lst : Finset E → List E) (G : Multigraph V E) (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ)
    (Tr : Finset E) (τ : E → ℝ) (c : E × ℝ → ℕ) (x : ℝ) : List (Event E) :=
  if Meet G K qc PState.empty then []
  else if h : (meetT G K qc Γ Tr τ c x).Nonempty then
    evAlgL lst Γ Tr τ c ((meetT G K qc Γ Tr τ c x).min' h)
  else evAlgL lst Γ Tr τ c x

/-- The algorithm's selected state. -/
def selStA (G : Multigraph V E) (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ)
    (c : E × ℝ → ℕ) (x : ℝ) : PState E :=
  if Meet G K qc PState.empty then PState.empty
  else if h : (meetT G K qc Γ Tr τ c x).Nonempty then
    stAt G K Γ Tr τ c ((meetT G K qc Γ Tr τ c x).min' h)
  else stAt G K Γ Tr τ c x

variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

include hlst in
/-- The selected list reaches the selected state (the tie-break does not change states). -/
lemma run_selListL (G : Multigraph V E) (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ) (Tr : Finset E)
    (τ : E → ℝ) (c : E × ℝ → ℕ) (x : ℝ) :
    runEvents G K PState.empty (selListL lst G K qc Γ Tr τ c x) =
      selStA G K qc Γ Tr τ c x := by
  unfold selListL selStA stAt
  split_ifs
  · rfl
  · exact run_evAlgL hlst G K Γ Tr τ c _ _
  · exact run_evAlgL hlst G K Γ Tr τ c _ _

include hlst in
/-- The tree events of the selected list are initial-tree insertions. -/
lemma selListL_tree_mem (G : Multigraph V E) (K : ℕ) (qc : ℝ) {Γ : E → Set ℝ} {Tr : Finset E}
    {τ : E → ℝ} (c : E × ℝ → ℕ) (x : ℝ) {e : E}
    (he : Event.tree e ∈ selListL lst G K qc Γ Tr τ c x) : e ∈ Tr := by
  unfold selListL at he
  split_ifs at he
  · simp at he
  · exact evAlgL_tree_mem hlst c _ he
  · exact evAlgL_tree_mem hlst c _ he

lemma times_congr {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {c c' : E × ℝ → ℕ} {x : ℝ}
    (h : ∀ a p, p ∈ Γ a → p ≤ x → c (a, p) = c' (a, p)) :
    times Γ Tr τ c x = times Γ Tr τ c' x := by
  have hocc : occSet Γ c x = occSet Γ c' x := by
    ext p
    simp only [occSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hpx, a, ha, hc⟩; exact ⟨hpx, a, ha, (h a p ha hpx) ▸ hc⟩
    · rintro ⟨hpx, a, ha, hc⟩; exact ⟨hpx, a, ha, (h a p ha hpx).symm ▸ hc⟩
  by_cases hfin : (occSet Γ c x).Finite
  · have hfin' : (occSet Γ c' x).Finite := hocc ▸ hfin
    ext p; rw [mem_times hfin, mem_times hfin', hocc]
  · have hfin' : ¬ (occSet Γ c' x).Finite := hocc ▸ hfin
    unfold times; simp only [hfin, hfin', ↓reduceDIte]

lemma meetT_congr (G : Multigraph V E) (K : ℕ) (qc : ℝ) {Γ : E → Set ℝ} {Tr : Finset E}
    {τ : E → ℝ} {c c' : E × ℝ → ℕ} {x : ℝ}
    (h : ∀ a p, p ∈ Γ a → p ≤ x → c (a, p) = c' (a, p)) :
    meetT G K qc Γ Tr τ c x = meetT G K qc Γ Tr τ c' x := by
  unfold meetT
  rw [times_congr h]
  refine Finset.filter_congr fun p hp => ?_
  have hpx := times_le hp
  unfold stAt
  rw [evAlg_congr fun a q hq hqp => h a q hq (hqp.trans hpx)]

lemma selListL_congr (G : Multigraph V E) (K : ℕ) (qc : ℝ) {Γ : E → Set ℝ} {Tr : Finset E}
    {τ : E → ℝ} {c c' : E × ℝ → ℕ} {x : ℝ}
    (h : ∀ a p, p ∈ Γ a → p ≤ x → c (a, p) = c' (a, p)) :
    selListL lst G K qc Γ Tr τ c x = selListL lst G K qc Γ Tr τ c' x := by
  have hm := meetT_congr G K qc (Tr := Tr) (τ := τ) h
  have hev : ∀ p, p ≤ x → evAlgL lst Γ Tr τ c p = evAlgL lst Γ Tr τ c' p := fun p hpx =>
    evAlgL_congr (lst := lst) fun a q hq hqp => h a q hq (hqp.trans hpx)
  unfold selListL
  rw [← hm]
  split_ifs with h1 h2
  · rfl
  · have hmem := Finset.min'_mem _ h2
    exact hev _ (times_le (Finset.mem_filter.1 hmem).1)
  · exact hev x le_rfl

lemma selStA_congr (G : Multigraph V E) (K : ℕ) (qc : ℝ) {Γ : E → Set ℝ} {Tr : Finset E}
    {τ : E → ℝ} {c c' : E × ℝ → ℕ} {x : ℝ}
    (h : ∀ a p, p ∈ Γ a → p ≤ x → c (a, p) = c' (a, p)) :
    selStA G K qc Γ Tr τ c x = selStA G K qc Γ Tr τ c' x := by
  have hm := meetT_congr G K qc (Tr := Tr) (τ := τ) h
  have hev : ∀ p, p ≤ x → stAt G K Γ Tr τ c p = stAt G K Γ Tr τ c' p := fun p hpx => by
    unfold stAt; rw [evAlg_congr fun a q hq hqp => h a q hq (hqp.trans hpx)]
  unfold selStA
  rw [← hm]
  split_ifs with h1 h2
  · rfl
  · have hmem := Finset.min'_mem _ h2
    exact hev _ (times_le (Finset.mem_filter.1 hmem).1)
  · exact hev x le_rfl

variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

include hΓ hδ in
/-- The lifted low counts of the split agree with the configuration on the cells `≤ t`. -/
lemma lift_agree {t : ℝ} (ht : 0 < t) (nT : ℕ) (ω : E × ℝ → ℕ) :
    ∀ a p, p ∈ Γ a → p ≤ t → liftL Γ t (split Γ Tr τ t nT ω).1 (a, p) = ω (a, p) := by
  intro a p hp hpt
  have hex : ∃ i, LowCell.cellPt Γ t a i = p := LowCell.cellPt_cover hΓ hδ ht a hp hpt
  classical
  simp only [liftL]
  rw [dif_pos' hex]
  have := hex.choose_spec
  simp only [split, Function.curry_apply, gate, idx, id]
  rw [this]

include hΓ hδ in
/-- **Every function of the selected list is a.e.-measurable.** -/
lemma aem_selListL (G : Multigraph V E) (K : ℕ) (qc : ℝ) (hcap : ∀ a, 0 ≤ cap a) {x : ℝ}
    (hx : 0 < x) (g : List (Event E) → ℝ≥0∞) :
    AEMeasurable (fun ω => g (selListL lst G K qc Γ Tr τ ω x)) (cellLaw Γ cap) := by
  have heq : (fun ω => g (selListL lst G K qc Γ Tr τ ω x)) =
      (fun ωL => g (selListL lst G K qc Γ Tr τ (liftL Γ x ωL) x)) ∘
        (fun ω => (split Γ Tr τ x 0 ω).1) := by
    funext ω
    simp only [Function.comp]
    rw [selListL_congr G K qc (lift_agree hΓ hδ hx 0 ω)]
  rw [heq]
  refine AEMeasurable.comp_measurable ?_ (measurable_fst.comp (measurable_split x 0))
  rw [map_low hΓ hδ hcap hx]
  exact aemeasurable_of_countable finSupp_countable (lowLaw_finSupp_compl hΓ hδ hcap hx) _

include hΓ hδ in
/-- **Every function of the selected state is a.e.-measurable.** -/
lemma aem_selStA (G : Multigraph V E) (K : ℕ) (qc : ℝ) (hcap : ∀ a, 0 ≤ cap a) {x : ℝ}
    (hx : 0 < x) (g : PState E → ℝ≥0∞) :
    AEMeasurable (fun ω => g (selStA G K qc Γ Tr τ ω x)) (cellLaw Γ cap) := by
  have heq : (fun ω => g (selStA G K qc Γ Tr τ ω x)) =
      (fun ωL => g (selStA G K qc Γ Tr τ (liftL Γ x ωL) x)) ∘
        (fun ω => (split Γ Tr τ x 0 ω).1) := by
    funext ω
    simp only [Function.comp]
    rw [selStA_congr G K qc (lift_agree hΓ hδ hx 0 ω)]
  rw [heq]
  refine AEMeasurable.comp_measurable ?_ (measurable_fst.comp (measurable_split x 0))
  rw [map_low hΓ hδ hcap hx]
  exact aemeasurable_of_countable finSupp_countable (lowLaw_finSupp_compl hΓ hδ hcap hx) _

end AlgSel

/-! ### The selection identity on configurations with empty low cells -/

section Identity

/-- **Abstract selection identity.** The first time (in `T`) whose state meets `P`, read through
the batch index `J`, is the first batch whose state meets `P`, provided states change only at
batch times in `T`. -/
lemma sel_abstract {α : Type*} (P : α → Prop) (e : α) (T : Finset ℝ) (st : ℝ → α) (s : ℕ → α)
    (J : ℝ → ℕ) (bt : ℕ → ℝ) (x : ℝ) (M : ℕ)
    (h0 : s 0 = e) (hx : st x = s M)
    (h1 : ∀ p ∈ T, st p = s (J p) ∧ J p ≤ M)
    (h2 : ∀ b, 1 ≤ b → b ≤ M → s b ≠ s (b - 1) → bt b ∈ T ∧ J (bt b) = b)
    (h3 : ∀ p ∈ T, ∀ q ∈ T, p ≤ q → J p ≤ J q) :
    (if P e then e else if h : (T.filter fun p => P (st p)).Nonempty then
        st ((T.filter fun p => P (st p)).min' h) else st x) =
      s (firstB (fun j => P (s j)) M) := by
  by_cases he : P e
  · simp only [he, ↓reduceIte]
    have hw : ∃ b, b ≤ M ∧ P (s b) := ⟨0, Nat.zero_le _, h0 ▸ he⟩
    have hs := firstB_spec hw
    have hb0 : firstB (fun j => P (s j)) M = 0 := by
      by_contra hne
      exact hs.2 0 (Nat.pos_of_ne_zero hne) (h0 ▸ he)
    rw [hb0, h0]
  · simp only [he, ↓reduceIte]
    have key : ∀ b, b ≤ M → P (s b) → (∀ b', b' < b → ¬P (s b')) →
        bt b ∈ T.filter (fun p => P (st p)) ∧ J (bt b) = b := by
      intro b hbM hPb hmin
      have hb1 : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · exact absurd (h0 ▸ hPb) he
        · exact hpos
      have hne : s b ≠ s (b - 1) := fun heq => hmin (b - 1) (by omega) (heq ▸ hPb)
      obtain ⟨hT, hJ⟩ := h2 b hb1 hbM hne
      refine ⟨Finset.mem_filter.2 ⟨hT, ?_⟩, hJ⟩
      rw [(h1 _ hT).1, hJ]
      exact hPb
    split_ifs with hne
    · have hpT := Finset.min'_mem _ hne
      obtain ⟨hpT', hPp⟩ := Finset.mem_filter.1 hpT
      obtain ⟨hstp, hJp⟩ := h1 _ hpT'
      have hw : ∃ b, b ≤ M ∧ P (s b) := ⟨_, hJp, hstp ▸ hPp⟩
      obtain ⟨hPb, hmin⟩ := firstB_spec hw
      obtain ⟨hbt, hJb⟩ := key _ (firstB_le _ M) hPb hmin
      have hle := Finset.min'_le _ _ hbt
      have h1' := h3 _ hpT' _ (Finset.mem_filter.1 hbt).1 hle
      rw [hJb] at h1'
      have h2' : firstB (fun j => P (s j)) M ≤ J ((T.filter fun p => P (st p)).min' hne) := by
        by_contra hlt
        push Not at hlt
        exact hmin _ hlt (hstp ▸ hPp)
      rw [hstp, le_antisymm h1' h2']
    · have hnone : ¬∃ b, b ≤ M ∧ P (s b) := by
        rintro hw
        obtain ⟨hPb, hmin⟩ := firstB_spec hw
        obtain ⟨hbt, -⟩ := key _ (firstB_le _ M) hPb hmin
        exact hne ⟨_, hbt⟩
      rw [firstB_none hnone, hx]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

/-- The events of batches `1, …, j` of the split at `t`. -/
def batchList (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (t : ℝ) (c : E × ℝ → ℕ) (j : ℕ) :
    List (Event E) :=
  ((List.range j).map fun i => batchT Γ Tr τ t (i + 1)).flatMap (evAt Γ Tr τ c)

lemma batchList_succ (t : ℝ) (c : E × ℝ → ℕ) (j : ℕ) :
    batchList Γ Tr τ t c (j + 1) = batchList Γ Tr τ t c j ++ evAt Γ Tr τ c (batchT Γ Tr τ t (j + 1)) := by
  unfold batchList
  rw [List.range_succ, List.map_append, List.flatMap_append]
  simp

/-- A nonempty cell at `p` gives an occurrence at `p`. -/
lemma evAt_ne_nil_of_occ {c : E × ℝ → ℕ} {a : E} {p : ℝ} (ha : p ∈ Γ a) (hc : c (a, p) ≠ 0) :
    evAt Γ Tr τ c p ≠ [] := by
  intro hnil
  have hmem : Event.occ a ∈ evAt Γ Tr τ c p := by
    unfold evAt
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(Fintype.equivFin E a : ℕ),
      List.mem_range.2 (Fintype.equivFin E a).isLt, ?_⟩)
    have hse : slotEdge (E := E) (Fintype.equivFin E a : ℕ) = a := by
      have hfin : (⟨(Fintype.equivFin E a : ℕ) % Fintype.card E,
          Nat.mod_lt _ Fintype.card_pos⟩ : Fin (Fintype.card E)) = Fintype.equivFin E a :=
        Fin.ext (Nat.mod_eq_of_lt (Fintype.equivFin E a).isLt)
      unfold slotEdge
      rw [hfin]
      simp
    rw [hse]
    refine List.mem_replicate.2 ⟨?_, rfl⟩
    unfold cv
    simp only [ha, ↓reduceIte]
    exact hc
  rw [hnil] at hmem
  simp at hmem

/-- A nonempty event block at a time of `times` makes the event list nonempty. -/
lemma evAlg_ne_nil {c : E × ℝ → ℕ} {x p : ℝ} (hp : p ∈ times Γ Tr τ c x)
    (hne : evAt Γ Tr τ c p ≠ []) : evAlg Γ Tr τ c x ≠ [] := by
  intro hnil
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
  have : y ∈ evAlg Γ Tr τ c x := by
    unfold evAlg
    exact List.mem_flatMap.2 ⟨p, (Finset.mem_sort _).2 hp, hy⟩
  rw [hnil] at this
  simp at this

/-- A nonempty event block at `p ≤ x` puts `p` in `times`. -/
lemma mem_times_of_evAt {c : E × ℝ → ℕ} {x p : ℝ} (hfin : (occSet Γ c x).Finite) (hpx : p ≤ x)
    (hne : evAt Γ Tr τ c p ≠ []) : p ∈ times Γ Tr τ c x := by
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
  rw [mem_times hfin]
  unfold evAt at hy
  rcases List.mem_append.1 hy with hy | hy
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter] at hy
    obtain ⟨f, ⟨hf, hfp⟩, -⟩ := hy
    exact Or.inl ⟨f, hf, hfp ▸ hpx, hfp⟩
  · obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hy
    have hcv : cv Γ c (slotEdge r) p ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    unfold cv at hcv
    split_ifs at hcv with hg
    · exact Or.inr ⟨hpx, slotEdge r, hg, hcv⟩
    · exact absurd rfl hcv

include hΓ hδ in
lemma jx_batchT {t : ℝ} (ht : 0 < t) (j : ℕ) : jx Γ Tr τ t (batchT Γ Tr τ t j) = j := by
  have hex : ∃ j', batchT Γ Tr τ t j < batchT Γ Tr τ t (j' + 1) :=
    ⟨j, batchT_lt hΓ hδ ht j⟩
  unfold jx
  rw [dif_pos' hex, Nat.find_eq_iff]
  refine ⟨batchT_lt hΓ hδ ht j, fun n hn h => ?_⟩
  have hmono := (batchT_strictMono (Tr := Tr) (τ := τ) hΓ hδ ht).monotone
    (show n + 1 ≤ j by omega)
  linarith

include hΓ hδ in
lemma jx_mono {t p q : ℝ} (ht : 0 < t) (htp : t ≤ p) (hpq : p ≤ q) :
    jx Γ Tr τ t p ≤ jx Γ Tr τ t q := by
  have h1 := (jx_spec (Tr := Tr) (τ := τ) hΓ hδ ht htp).1
  have h2 := (jx_spec (Tr := Tr) (τ := τ) hΓ hδ ht (htp.trans hpq)).2
  have := (batchT_strictMono (Tr := Tr) (τ := τ) hΓ hδ ht).lt_iff_lt.1
    (lt_of_le_of_lt (h1.trans hpq) h2)
  omega

lemma gridTrees_zero_nil {t : ℝ} (cap : E → ℝ) (hτ : ∀ f ∈ Tr, t < τ f) :
    (gridSchedule Γ Tr τ t cap).trees 0 = [] := by
  show (Tr.filter fun f => τ f ≤ t).toList = []
  rw [Finset.toList_eq_nil, Finset.filter_eq_empty_iff]
  intro f hf
  exact not_le.2 (hτ f hf)

include hΓ hδ in
/-- With empty low cells and no initial tree before `t`, nothing happens by time `t`. -/
lemma evAlg_t_nil {t : ℝ} (ht : 0 < t) (hτ : ∀ f ∈ Tr, t < τ f) (nT : ℕ) (ω : E × ℝ → ℕ)
    (hZ : (split Γ Tr τ t nT ω).1 ∈ TZero.LowZero) : evAlg Γ Tr τ ω t = [] := by
  rw [← lowEvs_split hΓ hδ ht nT ω]
  obtain ⟨tl, htl, hset⟩ := lowEvs_zero (cap := fun _ => (0 : ℝ)) hΓ hδ (Tr := Tr) (τ := τ) (t := t) _ hZ
  rw [gridTrees_zero_nil (fun _ => (0 : ℝ)) hτ, List.toFinset_nil, List.toFinset_eq_empty_iff] at hset
  rw [htl, hset]
  rfl

lemma ofFn_split (t : ℝ) (nT : ℕ) (ω : E × ℝ → ℕ) :
    List.ofFn (split Γ Tr τ t nT ω).2 = (List.range nT).map (slotVal Γ Tr τ t ω) := by
  rw [← ofFn_eq_map_range]
  rfl

include hΓ hδ in
/-- The batch-boundary states of the split, on configurations with empty low cells and no initial
tree before `t`, are the states of the batch event lists. -/
lemma algSeq_eq (G : Multigraph V E) (K : ℕ) {t x : ℝ} (ht : 0 < t) (hτ : ∀ f ∈ Tr, t < τ f)
    (ω : E × ℝ → ℕ)
    (hZ : (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1 ∈ TZero.LowZero) {j : ℕ}
    (hj : j ≤ jx Γ Tr τ t x) :
    algSt G K (gridSchedule Γ Tr τ t cap) 0
        (fun _ => lowEvs Γ Tr τ t (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1)
        (List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2) j =
      runEvents G K PState.empty (batchList Γ Tr τ t ω j) := by
  unfold algSt
  simp only [List.drop_zero]
  rw [lowEvs_split hΓ hδ ht _ ω, evAlg_t_nil hΓ hδ ht hτ _ ω hZ, List.nil_append, ofFn_split,
    ← List.map_take, List.take_range, min_eq_left (Nat.mul_le_mul_right _ hj),
    batches_eq (cap := cap) hΓ hδ ht ω j]
  rfl

include hΓ hδ in
/-- **The selection identity.** On configurations with finitely many nonempty cells up to `x`,
empty low cells at the split `t`, and no initial tree at a time `≤ t`, the algorithm's selected
state is the state at the slot model's first meeting batch. -/
theorem selStA_eq_seq (G : Multigraph V E) (K : ℕ) (qc : ℝ) {t x : ℝ} (ht : 0 < t)
    (htx : t ≤ x) (hτ : ∀ f ∈ Tr, t < τ f) (ω : E × ℝ → ℕ) (hfin : (occSet Γ ω x).Finite)
    (hZ : (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1 ∈ TZero.LowZero) :
    selStA G K qc Γ Tr τ ω x = selSeq G K qc (jx Γ Tr τ t x)
      (algSt G K (gridSchedule Γ Tr τ t cap) 0
        (fun _ => lowEvs Γ Tr τ t (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1)
        (List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2)) := by
  set M := jx Γ Tr τ t x with hM
  set s := algSt G K (gridSchedule Γ Tr τ t cap) 0
    (fun _ => lowEvs Γ Tr τ t (split Γ Tr τ t (M * Fintype.card E) ω).1)
    (List.ofFn (split Γ Tr τ t (M * Fintype.card E) ω).2) with hs
  have hseq : ∀ j, j ≤ M → s j = runEvents G K PState.empty (batchList Γ Tr τ t ω j) :=
    fun j hj => algSeq_eq hΓ hδ G K ht hτ ω hZ hj
  have hnil := evAlg_t_nil hΓ hδ ht hτ _ ω hZ
  have hfin_p : ∀ p, p ≤ x → (occSet Γ ω p).Finite := fun p hp =>
    hfin.subset fun q hq => ⟨hq.1.trans hp, hq.2⟩
  have hst : ∀ p, t ≤ p → p ≤ x → stAt G K Γ Tr τ ω p = s (jx Γ Tr τ t p) := by
    intro p htp hpx
    unfold stAt
    rw [evAlg_split hΓ hδ ht htp ω (hfin_p p hpx), hnil, List.nil_append,
      hseq _ (jx_mono hΓ hδ ht htp hpx)]
    rfl
  have hgt : ∀ p ∈ times Γ Tr τ ω x, t < p := by
    intro p hp
    rcases (mem_times hfin).1 hp with ⟨f, hf, -, rfl⟩ | hocc
    · exact hτ f hf
    · by_contra hle
      push Not at hle
      obtain ⟨-, a, ha, hc⟩ := hocc
      have hpt : p ∈ times Γ Tr τ ω t := (mem_times (hfin_p t htx)).2 (Or.inr ⟨hle, a, ha, hc⟩)
      exact evAlg_ne_nil hpt (evAt_ne_nil_of_occ ha hc) hnil
  unfold selStA selSeq meetT
  refine sel_abstract (Meet G K qc) PState.empty (times Γ Tr τ ω x) (stAt G K Γ Tr τ ω) s
    (jx Γ Tr τ t) (batchT Γ Tr τ t) x M ?_ ?_ ?_ ?_ ?_
  · rw [hseq 0 (Nat.zero_le _)]
    rfl
  · exact hst x htx le_rfl
  · intro p hp
    exact ⟨hst p (hgt p hp).le (times_le hp), jx_mono hΓ hδ ht (hgt p hp).le (times_le hp)⟩
  · intro b hb1 hbM hne
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hev : evAt Γ Tr τ ω (batchT Γ Tr τ t (b' + 1)) ≠ [] := by
      intro hnil'
      apply hne
      rw [hseq _ hbM, hseq _ (by omega), Nat.add_sub_cancel, batchList_succ, hnil',
        List.append_nil]
    have hbx : batchT Γ Tr τ t (b' + 1) ≤ x :=
      ((batchT_strictMono (Tr := Tr) (τ := τ) hΓ hδ ht).monotone hbM).trans
        (jx_spec (Tr := Tr) (τ := τ) hΓ hδ ht htx).1
    exact ⟨mem_times_of_evAt hfin hbx hev, jx_batchT hΓ hδ ht _⟩
  · intro p hp q _ hpq
    exact jx_mono hΓ hδ ht (hgt p hp).le hpq

include hΓ hδ in
/-- Some low cell is occupied with probability at most `∑_a c_a t`. -/
lemma lowZero_compl_le (hcap : ∀ a, 0 ≤ cap a) {t : ℝ} (ht : 0 < t) :
    TZero.lowLaw (LowCell.lowCellMean Γ t cap) TZero.LowZeroᶜ ≤
      ENNReal.ofReal (∑ a, cap a * t) := by
  have hμ : ∀ a, HasSum (LowCell.lowCellMean Γ t cap a)
      ((gridSchedule Γ (∅ : Finset E) (fun _ => (0 : ℝ)) t cap).mean 0 a) := fun a => by
    rw [LowCell.gridSchedule_mean_zero_eq]
    exact LowCell.hasSum_lowCellMean hΓ hδ ht a (hcap a)
  rw [prob_compl_eq_one_sub TZero.measurableSet_lowZero, TZero.lowLaw_zero _ _ hμ]
  simp only [pois_zero]
  rw [TZero.prod_ofReal_exp_univ]
  set y := ∑ a, ((gridSchedule Γ (∅ : Finset E) (fun _ => (0 : ℝ)) t cap).mean 0 a : ℝ)
  have hy : y ≤ ∑ a, cap a * t :=
    sum_le_sum fun a _ => gridSchedule_mean_zero hΓ hδ ht hcap a
  have hy0 : 0 ≤ y := sum_nonneg fun a _ => NNReal.coe_nonneg _
  calc 1 - ENNReal.ofReal (exp (-y)) ≤ ENNReal.ofReal y := by
        rw [tsub_le_iff_right, ← ENNReal.ofReal_add hy0 (exp_pos _).le, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (-y)])
    _ ≤ _ := ENNReal.ofReal_le_ofReal hy

include hΓ hδ in
/-- **Transfer of the good-index fraction at the selected state** from the slot model (at every
split `t ∈ (0, ε]`, below every initial-tree time) to the algorithm. -/
theorem transfer_sel (G : Multigraph V E) (K : ℕ) (hK : 0 < K) (qc : ℝ)
    (Good : PState E → ℕ → Prop) (hcap : ∀ a, 0 ≤ cap a) {x ε : ℝ} (hε : 0 < ε) (hεx : ε ≤ x)
    (hτ : ∀ f ∈ Tr, ε < τ f) {c : ℝ}
    (hslot : ∀ t, 0 < t → t ≤ ε →
      ENNReal.ofReal c ≤ Ex (hist (slotLawS (gridSchedule Γ Tr τ t cap))
          (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
        (fun h => avgI K Good (selSt G K qc (gridSchedule Γ Tr τ t cap) (jx Γ Tr τ t x) h))) :
    ENNReal.ofReal c ≤ ∫⁻ ω, avgI K Good (selStA G K qc Γ Tr τ ω x) ∂(cellLaw Γ cap) := by
  set Φ : PState E → ℝ≥0∞ := fun st => 1 - avgI K Good st with hΦ
  have hΦ1 : ∀ st, Φ st ≤ 1 := fun _ => tsub_le_self
  have hx : 0 < x := lt_of_lt_of_le hε hεx
  have hc1 : ENNReal.ofReal c ≤ 1 :=
    (hslot ε hε le_rfl).trans (Ex_le_one _ fun h => avgI_le_one hK Good _)
  have hA : ∫⁻ ω, Φ (selStA G K qc Γ Tr τ ω x) ∂(cellLaw Γ cap) ≤ 1 - ENNReal.ofReal c := by
    refine TZero.tzero_limit (C := 2 * ∑ a, cap a) hε fun t ht htε => ?_
    have htx : t ≤ x := htε.trans hεx
    have hτt : ∀ f ∈ Tr, t < τ f := fun f hf => lt_of_le_of_lt htε (hτ f hf)
    set nT := jx Γ Tr τ t x * Fintype.card E with hnT
    set S := gridSchedule Γ Tr τ t cap with hS
    set F : (ℕ → PState E) → ℝ≥0∞ := fun s => Φ (selSeq G K qc (jx Γ Tr τ t x) s) with hF
    set gfun : (E → ℕ → ℕ) × (Fin nT → ℕ) → ℝ≥0∞ := fun z =>
      F (algSt G K S 0 (fun _ => lowEvs Γ Tr τ t z.1) (List.ofFn z.2)) with hg
    set ind : (E → ℕ → ℕ) × (Fin nT → ℕ) → ℝ≥0∞ := fun z =>
      TZero.LowZeroᶜ.indicator 1 z.1 with hind
    have hpt : (fun ω => Φ (selStA G K qc Γ Tr τ ω x)) ≤ᵐ[cellLaw Γ cap]
        fun ω => gfun (split Γ Tr τ t nT ω) + ind (split Γ Tr τ t nT ω) := by
      filter_upwards [ae_occSet_finite hΓ hδ hcap hx] with ω hω
      by_cases hZ : (split Γ Tr τ t nT ω).1 ∈ TZero.LowZero
      · have heq := selStA_eq_seq hΓ hδ (cap := cap) G K qc ht htx hτt ω hω hZ
        have hi : ind (split Γ Tr τ t nT ω) = 0 :=
          Set.indicator_of_notMem (by simpa using hZ) _
        rw [hi, add_zero]
        exact le_of_eq (congrArg Φ heq)
      · have hi : ind (split Γ Tr τ t nT ω) = 1 := Set.indicator_of_mem hZ _
        rw [hi]
        exact (hΦ1 _).trans le_add_self
    have hmeasG : AEMeasurable gfun ((cellLaw Γ cap).map (split Γ Tr τ t nT)) := by
      rw [split_map hΓ hδ hcap ht]
      refine aemeasurable_of_countable (finSupp_countable.prod Set.countable_univ) ?_ gfun
      refine measure_mono_null (t := FinSuppᶜ ×ˢ Set.univ) (fun z hz => ?_) ?_
      · simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true] at hz ⊢
        exact hz
      · rw [Measure.prod_prod, lowLaw_finSupp_compl hΓ hδ hcap ht, zero_mul]
    have hmeasI : Measurable ind :=
      (measurable_const.indicator TZero.measurableSet_lowZero.compl).comp measurable_fst
    have hintG : ∫⁻ ω, gfun (split Γ Tr τ t nT ω) ∂(cellLaw Γ cap) =
        TZero.algExp G K S (LowCell.lowCellMean Γ t cap) (lowEvs Γ Tr τ t) nT F := by
      rw [← lintegral_map' hmeasG (measurable_split t nT).aemeasurable]
      rw [split_map hΓ hδ hcap ht] at hmeasG ⊢
      rw [lintegral_prod _ hmeasG]
      unfold TZero.algExp
      refine lintegral_congr fun ωL => ?_
      rw [Ex_histQ_pi]
    have hintI : ∫⁻ ω, ind (split Γ Tr τ t nT ω) ∂(cellLaw Γ cap) =
        TZero.lowLaw (LowCell.lowCellMean Γ t cap) TZero.LowZeroᶜ := by
      rw [← lintegral_map hmeasI (measurable_split t nT), split_map hΓ hδ hcap ht]
      have hind : ind = (TZero.LowZeroᶜ ×ˢ (Set.univ : Set (Fin nT → ℕ))).indicator 1 := by
        funext z
        simp only [hind, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, Pi.one_apply]
      rw [hind, lintegral_indicator_one (TZero.measurableSet_lowZero.compl.prod MeasurableSet.univ),
        Measure.prod_prod, measure_univ, mul_one]
    have hcoup := TZero.coupling_grid_countable G K hΓ hδ ht hcap (lowEvs Γ Tr τ t)
      (fun ωL hω => lowEvs_zero (cap := cap) hΓ hδ ωL hω) nT F (fun s => hΦ1 _)
    have hslotF : Ex (hist (slotLawS S) (Fintype.card E + nT))
        (fun h => F (slotSt G K S h)) ≤ 1 - ENNReal.ofReal c := by
      set μ := hist (slotLawS S) (Fintype.card E + nT)
      set f := fun h => avgI K Good (selSt G K qc S (jx Γ Tr τ t x) h)
      have hsum : Ex μ f + Ex μ (fun h => F (slotSt G K S h)) = 1 := by
        rw [← Ex_add]
        have : ∀ h, f h + F (slotSt G K S h) = 1 := fun h =>
          add_tsub_cancel_of_le (avgI_le_one hK Good _)
        simp only [this]
        exact Ex_const _ 1
      have hf1 : Ex μ f ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (Ex_le_one _ fun h => avgI_le_one hK Good _)
      calc _ ≤ 1 - Ex μ f := ENNReal.le_sub_of_add_le_left hf1 hsum.le
        _ ≤ 1 - ENNReal.ofReal c := tsub_le_tsub_left (hslot t ht htε) _
    have hlow := lowZero_compl_le hΓ hδ hcap ht
    have h0 : 0 ≤ ∑ a, cap a * t := sum_nonneg fun a _ => mul_nonneg (hcap a) ht.le
    calc ∫⁻ ω, Φ (selStA G K qc Γ Tr τ ω x) ∂(cellLaw Γ cap)
        ≤ ∫⁻ ω, gfun (split Γ Tr τ t nT ω) + ind (split Γ Tr τ t nT ω) ∂(cellLaw Γ cap) :=
          lintegral_mono_ae hpt
      _ = TZero.algExp G K S (LowCell.lowCellMean Γ t cap) (lowEvs Γ Tr τ t) nT F +
          TZero.lowLaw (LowCell.lowCellMean Γ t cap) TZero.LowZeroᶜ := by
          rw [lintegral_add_left' (f := fun ω => gfun (split Γ Tr τ t nT ω))
            (hmeasG.comp_measurable (measurable_split t nT)), hintG, hintI]
      _ ≤ (1 - ENNReal.ofReal c + ENNReal.ofReal (∑ a, cap a * t)) +
          ENNReal.ofReal (∑ a, cap a * t) :=
          add_le_add (hcoup.trans (add_le_add hslotF le_rfl)) hlow
      _ = 1 - ENNReal.ofReal c + ENNReal.ofReal (2 * ∑ a, cap a * t) := by
          rw [add_assoc, ← ENNReal.ofReal_add h0 h0, two_mul]
      _ = 1 - ENNReal.ofReal c + ENNReal.ofReal ((2 * ∑ a, cap a) * t) := by
          rw [mul_assoc, Finset.sum_mul]
  have hadd : ∫⁻ ω, avgI K Good (selStA G K qc Γ Tr τ ω x) ∂(cellLaw Γ cap) +
      ∫⁻ ω, Φ (selStA G K qc Γ Tr τ ω x) ∂(cellLaw Γ cap) = 1 := by
    rw [← lintegral_add_left' (aem_selStA hΓ hδ G K qc hcap hx (avgI K Good))]
    have : ∀ ω, avgI K Good (selStA G K qc Γ Tr τ ω x) + Φ (selStA G K qc Γ Tr τ ω x) = 1 :=
      fun ω => add_tsub_cancel_of_le (avgI_le_one hK Good _)
    simp only [this, lintegral_const, measure_univ, mul_one]
  have hΦt : ∫⁻ ω, Φ (selStA G K qc Γ Tr τ ω x) ∂(cellLaw Γ cap) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hA.trans tsub_le_self)
  rw [ENNReal.eq_sub_of_add_eq hΦt hadd]
  calc ENNReal.ofReal c = 1 - (1 - ENNReal.ofReal c) :=
        (ENNReal.sub_sub_cancel ENNReal.one_ne_top hc1).symm
    _ ≤ _ := tsub_le_tsub_left hA _

end Identity

/-! ### The step law with the selection rule -/

section AlgLaw

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {δ : ℝ}
variable (lst : Finset E → List E)
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)
variable {G : Multigraph V E} {p : ℝ}

/-- The step measure with the selection rule and tie-break `lst`. -/
def algMeasureS (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (x : ℝ)
    (P : ForestKernel G p) : Measure (Finset E) :=
  Measure.sum fun T : Finset E =>
    (∫⁻ ω, kerL K P (selListL lst G K qc Γ Tr τ ω x) {T} ∂(cellLaw Γ G.cap)) • Measure.dirac T

include hΓ hδ in
lemma algMeasureS_apply {x : ℝ} (hx : 0 < x) (K : ℕ) (qc : ℝ) (P : ForestKernel G p)
    (A : Set (Finset E)) :
    algMeasureS lst K qc Γ Tr τ x P A =
      ∫⁻ ω, kerL K P (selListL lst G K qc Γ Tr τ ω x) A ∂(cellLaw Γ G.cap) := by
  unfold algMeasureS
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top), tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _
    (MeasurableSpace.measurableSet_top)]
  simp_rw [kerL_eq_sum K P _ A]
  rw [lintegral_finsetSum' _ (fun T _ => (aem_selListL (lst := lst) hΓ hδ G K qc G.cap_nonneg hx
    (fun l => kerL K P l {T} * A.indicator 1 T)))]
  refine sum_congr rfl fun T _ => ?_
  rw [lintegral_mul_const' _ _ (by
    by_cases h : T ∈ A <;> simp [h])]

include hΓ hδ in
/-- **The algorithm's step law with the selection rule** (fixed initial-tree configuration). -/
def algStepLawS {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 0 < K) (qc : ℝ) (P : ForestKernel G p) :
    TreeLaw G where
  μ := algMeasureS lst K qc Γ Tr τ x P
  isProb := by
    constructor
    rw [algMeasureS_apply lst hΓ hδ hx K qc P,
      show (fun ω => kerL K P (selListL lst G K qc Γ Tr τ ω x) Set.univ) =
        fun _ => 1 from funext fun ω => kerL_univ hK P _]
    simp
  spanning := by
    rw [ae_iff, algMeasureS_apply lst hΓ hδ hx K qc P]
    simp [kerL_spanning]

include hΓ hδ in
lemma algStepLawS_lower {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 0 < K) (qc : ℝ)
    (P : ForestKernel G p) (hp : 0 ≤ p) (Good : PState E → ℕ → Prop) (A : Set (Finset E))
    (hgood : ∀ l : List (Event E), (∀ e, Event.tree e ∈ l → e ∈ Tr) →
      ∀ i, i < K → Good (runEvents G K PState.empty l) i → ENNReal.ofReal p ≤ (liftF P l i).μ A)
    (htree : ∀ ω e, Event.tree e ∈ selListL lst G K qc Γ Tr τ ω x → e ∈ Tr) {c : ℝ}
    (hfrac : ENNReal.ofReal c ≤
      ∫⁻ ω, avgI K Good (runEvents G K PState.empty (selListL lst G K qc Γ Tr τ ω x))
        ∂(cellLaw Γ G.cap)) :
    p * c ≤ (algStepLawS lst hΓ hδ hx hK qc P (Tr := Tr) (τ := τ)).μ.real A := by
  have hle : ENNReal.ofReal (p * c) ≤
      (algStepLawS lst hΓ hδ hx hK qc P (Tr := Tr) (τ := τ)).μ A := by
    show _ ≤ algMeasureS lst K qc Γ Tr τ x P A
    rw [algMeasureS_apply lst hΓ hδ hx K qc P, ENNReal.ofReal_mul hp]
    calc ENNReal.ofReal p * ENNReal.ofReal c
        ≤ ENNReal.ofReal p * ∫⁻ ω, avgI K Good
            (runEvents G K PState.empty (selListL lst G K qc Γ Tr τ ω x)) ∂(cellLaw Γ G.cap) := by
          gcongr
      _ = ∫⁻ ω, ENNReal.ofReal p * avgI K Good
            (runEvents G K PState.empty (selListL lst G K qc Γ Tr τ ω x)) ∂(cellLaw Γ G.cap) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := lintegral_mono fun ω => kerL_lower hK P Good A _ (hgood _ (htree ω))
  have := (algStepLawS lst hΓ hδ hx hK qc P (Tr := Tr) (τ := τ)).isProb
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hle

end AlgLaw

/-! ### The three targets for a fixed configuration -/

section Fixed

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ}
variable (lst : Finset E → List E)

/-- The algorithm's step law with the selection rule (analysis cut-off `x = T_max`). -/
abbrev algLawS (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hlam : 0 < G.minCut) (qc : ℝ) (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) :
    TreeLaw G :=
  algStepLawS lst hΓ (mesh_lt_one hK) (xT_pos hK hlam) (by omega : 0 < K) qc P (Tr := Tr)
    (τ := τ)

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Nonempty E] in
/-- The coupling range: below `epsT` and below half of every initial-tree time. -/
def epsS (K : ℕ) (lam : ℝ) (Tr : Finset E) (τ : E → ℝ) : ℝ :=
  min (epsT K lam) ((insert (2 * epsT K lam) (Tr.image τ)).min' (Finset.insert_nonempty _ _) / 2)

lemma epsS_pos (hK : 1 ≤ K) (hlam : 0 < G.minCut) (hτ : ∀ f ∈ Tr, 0 < τ f) :
    0 < epsS K G.minCut Tr τ := by
  have he := epsT_pos (G := G) hK hlam
  refine lt_min he (half_pos ((Finset.lt_min'_iff _ _).2 fun y hy => ?_))
  rcases Finset.mem_insert.1 hy with rfl | hy
  · linarith
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hy
    exact hτ f hf

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Nonempty E] in
lemma epsS_le (lam : ℝ) : epsS K lam Tr τ ≤ epsT K lam := min_le_left _ _

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Nonempty E] in
lemma epsS_lt (lam : ℝ) (hτ : ∀ f ∈ Tr, 0 < τ f) {f : E} (hf : f ∈ Tr) :
    epsS K lam Tr τ < τ f := by
  have h1 : (insert (2 * epsT K lam) (Tr.image τ)).min' (Finset.insert_nonempty _ _) ≤ τ f :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ hf))
  have h2 := hτ f hf
  calc epsS K lam Tr τ ≤ _ / 2 := min_le_right _ _
    _ < τ f := by linarith

variable {lst} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
variable [Nonempty V] (hK : 1 ≤ K) (hKn : 1000 ≤ K)
  (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
  (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR : 1 ≤ R)
  (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
  {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) (hτ : ∀ f ∈ Tr, 0 < τ f)

include hlst in
lemma frac_selL (Good : PState E → ℕ → Prop) (x : ℝ) (cap : E → ℝ) :
    ∫⁻ ω, avgI K Good (runEvents G K PState.empty (selListL lst G K qc Γ Tr τ ω x))
        ∂(cellLaw Γ cap) =
      ∫⁻ ω, avgI K Good (selStA G K qc Γ Tr τ ω x) ∂(cellLaw Γ cap) := by
  congr 1
  funext ω
  rw [run_selListL hlst]

include hlst hKn hp hp1 hR hbudget hq hτ in
theorem alg_cutS {C : Finset V} (hC : G.IsMinCut C) (hTr : ∀ e ∈ Tr, ¬G.Crosses C e) :
    p / 200 - p / 10000 ≤
      (algLawS lst hK hΓ hlam qc Tr τ P).μ.real {T | (T ∩ G.boundary C).card ≤ 2} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hfrac := transfer_sel (Tr := Tr) (τ := τ) hΓ hδ G K hK0 qc (GoodC G C) G.cap_nonneg
    (x := xT K G.minCut) (epsS_pos hK hlam hτ) ((epsS_le _).trans (min_le_left _ _))
    (fun f hf => epsS_lt _ hτ hf) (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => by
      have htE := htε.trans (epsS_le _)
      rw [← sel_trunc (G := G) (K := K) (GoodC G C) qc _ _]
      exact cut_good_slotS (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htE)
        (htE.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hq hC
        (fun b e he => hTr e (mem_grid_trees _ b he)))
  rw [← frac_selL hlst] at hfrac
  have h := algStepLawS_lower lst hΓ hδ (xT_pos hK hlam) hK0 qc P hp (GoodC G C) _
    (fun l hl i hi hg => cut_good_alg P hp1 hC l (fun e he => hTr e (hl e he)) hi hg)
    (fun ω e he => selListL_tree_mem hlst G K qc ω _ he) hfrac
  calc p / 200 - p / 10000 = p * (1 / 200 - 1 / 10000) := by ring
    _ ≤ _ := h

include hlst hKn hp hp1 hR hbudget hq hτ in
theorem alg_49S {B : Finset E} (hB : G.capOf B ≤ 49 / 100 * G.minCut)
    (hTr : ∀ e ∈ Tr, e ∉ B) :
    p / 200 - p / 10000 ≤ (algLawS lst hK hΓ hlam qc Tr τ P).μ.real {T | Disjoint T B} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hfrac := transfer_sel (Tr := Tr) (τ := τ) hΓ hδ G K hK0 qc (Good49 B) G.cap_nonneg
    (x := xT K G.minCut) (epsS_pos hK hlam hτ) ((epsS_le _).trans (min_le_left _ _))
    (fun f hf => epsS_lt _ hτ hf) (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => by
      have htE := htε.trans (epsS_le _)
      rw [← sel_trunc (G := G) (K := K) (Good49 B) qc _ _]
      exact m49_good_slotS (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htE)
        (htE.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hq hB)
  rw [← frac_selL hlst] at hfrac
  have h := algStepLawS_lower lst hΓ hδ (xT_pos hK hlam) hK0 qc P hp (Good49 B) _
    (fun l hl i hi hg => m49_good_alg P hp1 hB l (fun e he => hTr e (hl e he)) hi hg)
    (fun ω e he => selListL_tree_mem hlst G K qc ω _ he) hfrac
  calc p / 200 - p / 10000 = p * (1 / 200 - 1 / 10000) := by ring
    _ ≤ _ := h

include hlst hKn hp hp1 hR hbudget hq hτ in
theorem alg_74S {B : Finset E} (hB : G.capOf B ≤ 74 / 100 * G.minCut)
    (hTr : ∀ e ∈ Tr, e ∉ B) :
    p / 200 - p / 10000 ≤ (algLawS lst hK hΓ hlam qc Tr τ P).μ.real {T | (T ∩ B).card ≤ 1} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hfrac := transfer_sel (Tr := Tr) (τ := τ) hΓ hδ G K hK0 qc (Good74 G B) G.cap_nonneg
    (x := xT K G.minCut) (epsS_pos hK hlam hτ) ((epsS_le _).trans (min_le_left _ _))
    (fun f hf => epsS_lt _ hτ hf) (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => by
      have htE := htε.trans (epsS_le _)
      rw [← sel_trunc (G := G) (K := K) (Good74 G B) qc _ _]
      exact m74_good_slotS (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htE)
        (htE.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hq hB)
  rw [← frac_selL hlst] at hfrac
  have h := algStepLawS_lower lst hΓ hδ (xT_pos hK hlam) hK0 qc P hp (Good74 G B) _
    (fun l hl i hi hg => m74_good_alg P hp1 hB l (fun e he => hTr e (hl e he)) hi hg)
    (fun ω e he => selListL_tree_mem hlst G K qc ω _ he) hfrac
  calc p / 200 - p / 10000 = p * (1 / 200 - 1 / 10000) := by ring
    _ ≤ _ := h

end Fixed

/-! ### The step with all initial trees and uncapped priorities -/

section Outer

variable {V : Type} {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Nonempty E]
variable {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ} (lst : Finset E → List E)

/-- **Late trees never enter the selection**: the selected list only reads initial trees
introduced by `x`. -/
lemma selListL_filter (G : Multigraph V E) (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ) (Tr : Finset E)
    (τ : E → ℝ) (c : E × ℝ → ℕ) (x : ℝ) :
    selListL lst G K qc Γ Tr τ c x =
      selListL lst G K qc Γ (Tr.filter fun f => τ f ≤ x) τ c x := by
  set Tr' := Tr.filter fun f => τ f ≤ x with hTr'
  have hfilt : ∀ q, q ≤ x → Tr'.filter (fun f => τ f ≤ q) = Tr.filter fun f => τ f ≤ q := by
    intro q hq
    ext f
    simp only [hTr', Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hq⟩, h2⟩
  have hev : ∀ q, q ≤ x → evAlg Γ Tr τ c q = evAlg Γ Tr' τ c q := fun q hq => by
    rw [evAlg_filter Γ Tr τ c q, evAlg_filter Γ Tr' τ c q, hfilt q hq]
  have hevL : ∀ q, q ≤ x → evAlgL lst Γ Tr τ c q = evAlgL lst Γ Tr' τ c q := fun q hq => by
    rw [evAlgL_filter Γ Tr τ c q, evAlgL_filter Γ Tr' τ c q, hfilt q hq]
  have ht : times Γ Tr τ c x = times Γ Tr' τ c x := by
    unfold times
    congr 2
    ext f
    simp only [hTr', Finset.mem_filter]
    tauto
  have hm : meetT G K qc Γ Tr τ c x = meetT G K qc Γ Tr' τ c x := by
    unfold meetT
    rw [← ht]
    refine Finset.filter_congr fun q hq => ?_
    unfold stAt
    rw [hev q (times_le hq)]
  unfold selListL
  rw [← hm]
  split_ifs with h1 h2
  · rfl
  · exact hevL _ (times_le (Finset.mem_filter.1 (Finset.min'_mem _ h2)).1)
  · exact hevL x le_rfl

lemma algLawS_filter (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hlam : 0 < G.minCut) (qc : ℝ) (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) :
    algLawS lst hK hΓ hlam qc Tr τ P =
      algLawS lst hK hΓ hlam qc (Tr.filter fun f => τ f ≤ xT K G.minCut) τ P := by
  refine treeLaw_ext ?_
  show algMeasureS lst K qc Γ Tr τ (xT K G.minCut) P =
    algMeasureS lst K qc Γ (Tr.filter fun f => τ f ≤ xT K G.minCut) τ (xT K G.minCut) P
  unfold algMeasureS
  congr 1
  funext T
  congr 2
  funext c
  rw [selListL_filter lst G K qc Γ Tr τ c]

/-- **The algorithm's recursive step with the selection rule**, all predecessor tree edges `T₀`
as initial trees, priorities from (12)'s law. -/
def algOuterS (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hlam : 0 < G.minCut) (hpos : ∀ a, 0 < G.cap a) (qc : ℝ) (T₀ : Finset E)
    (P : ForestKernel G p) : TreeLaw G :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  pmfMix (nuU G.cap hpos) (fun ω => algLawS lst hK hΓ hlam qc T₀ (timesU G.cap K ω) P)

lemma timesU_pos (hK : 1 ≤ K) (hpos : ∀ a, 0 < G.cap a) (ω : (E → ℕ) × (E → E)) (f : E) :
    0 < timesU G.cap K ω f := by
  unfold timesU
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have := hpos f
  positivity

variable {lst} in
/-- **Theorem 9.9 for the step with the selection rule.** -/
theorem algOuterS_guarantee (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) [Nonempty V] (hK : 1 ≤ K)
    (hKn : 1000 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
    (hpos : ∀ a, 0 < G.cap a) (T₀ : Finset E) (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) :
    HasCommonGuarantee G (algOuterS lst hK hΓ hlam hpos qc T₀ P) (p / 1000) := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  have hnum := closure_numeric hp
  have hK0 : 0 < K := by omega
  have hfil : ∀ ω, algLawS lst hK hΓ hlam qc T₀ (timesU G.cap K ω) P =
      algLawS lst hK hΓ hlam qc (introU G.cap K G.minCut T₀ ω) (timesU G.cap K ω) P :=
    fun ω => algLawS_filter lst hK hΓ hlam qc T₀ _ P
  have hτ : ∀ ω, ∀ f ∈ introU G.cap K G.minCut T₀ ω, 0 < timesU G.cap K ω f :=
    fun ω f _ => timesU_pos hK hpos ω f
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun C hC => ?_⟩
  · have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) B)
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ B hBl).trans (ite_conv _ _ _ _)))
    rw [hfil ω]
    exact alg_49S hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hB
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
    exact alg_74S hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hB'
      (fun e he heB => Finset.disjoint_left.1 hg he heB)
  · have hBC : ∑ b ∈ univ.filter (G.Crosses C), G.cap b ≤ G.minCut := le_of_eq hC.2
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) (univ.filter (G.Crosses C)))
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ _ hBC).trans (ite_conv _ _ _ _)))
    rw [hfil ω]
    exact alg_cutS hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hC
      (fun e he hcr => Finset.disjoint_left.1 hg he (by simp [hcr]))

end Outer

/-! ### The tower -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- The component bound at depth `r` on a graph with vertex type `W`: `q_cap = n/(2R)`. -/
def qcOf (W : Type) [Fintype W] (s r : ℕ) (v : ℕ → ℕ) : ℝ :=
  (Fintype.card W : ℝ) / (2 * Rof s r v)

/-- The step at depth `r`, with the selection rule and tie-break `lst`. -/
def algStepS (lst : Finset E → List E) (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E)
    (hH : Good H) (hlam : 0 < H.minCut) : TreeLaw H :=
  algOuterS lst (one_le_Kof s r v) (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v))
    (fun _ => grid_ok _ (one_le_Kof s r v)) hlam hH.2.1 (qcOf W s r v) T₀ (kernelOf prev hH)

include hlst in
lemma algStepS_guarantee (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H (algStepS lst T₀ s r v prev H hH hlam) (targetProb (r + 1)) := by
  have hb := step_budget.choose_spec.2 s r (v r) hrs (targetProb r) le_rfl
  have hg := algOuterS_guarantee hlst (one_le_Kof s r v) (Kof_ge s r v)
    (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v)) (fun _ => grid_ok _ (one_le_Kof s r v))
    hlam hH.2.1 T₀ (kernelOf prev hH) (targetProb_pos r).le (targetProb_le_one r)
    (one_le_Rof v hrs) (by unfold Kof Rof; exact hb) (qc := qcOf W s r v) le_rfl
  rw [targetProb_succ]
  exact hg

/-- One recursive step on families, with the selection rule. -/
def stepFamS (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨mixLaw (prev W H hH).1 (fun T₀ => algStepS lst T₀ s r v prev H hH hlam),
      mixLaw_guarantee _ _ fun T₀ => algStepS_guarantee hlst T₀ s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam),
      diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

/-- **The algorithm's laws by depth with the selection rule**: completed-prefix Section 6 base,
the faithful step with the paper's stopping rule at every level. -/
def lawAtStop (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFamLitAlg
  | r + 1, _ => stepFamS hlst s r v (by omega) (lawAtStop s v r (by omega))

theorem lawAtStop_succ_of_pos (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAtStop hlst s v (r + 1) h W H hH).1 =
      mixLaw (lawAtStop hlst s v r (by omega) W H hH).1
        (fun T₀ => algStepS lst T₀ s r v (lawAtStop hlst s v r (by omega)) H hH hlam) := by
  show (stepFamS hlst s r v _ (lawAtStop hlst s v r _) W H hH).1 = _
  unfold stepFamS
  simp only [hlam, ↓reduceDIte]

end Tower

/-! ### The main theorems -/

section Main

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- The tree law at depth `s`, selection rule and tie-break `lst`. -/
def mainLawStop (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtStop hlst s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawStop_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawStop hlst s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact (lawAtStop hlst s v s le_rfl V G _).2

theorem main_correctness_stop (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawStop hlst s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawStop hlst s v G hpos hlam) (mainLawStop_guarantee hlst s v G hpos hlam) hmin hlam
    (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  exact ⟨h1, h2, h5⟩

theorem main_correctness_stop_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawStop hlst s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawStop hlst s v G hpos hlam) (trialsCount s)) ≤ W) :
    2 / 3 < (trials G (mainLawStop hlst s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨-, -, h5⟩ := main_correctness_stop hlst s v G hpos hlam r
  set μ := trials G (mainLawStop hlst s v G hpos hlam) (trialsCount s)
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

/-- The complete procedure's law with the selection rule and tie-break `lst`. -/
noncomputable def finalLawStop (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLawStop hlst s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (finalLawStop hlst s v G hpos hV) := by
  unfold finalLawStop; split_ifs <;> infer_instance

/-- **Main correctness theorem, faithful law with the paper's selection rule.** For every
multigraph with positive capacities and at least two vertices, the complete capped procedure
always returns the capacity of a nontrivial cut (hence `≥ λ`) and returns `λ` with probability
`> 2/3`, given only the expected-work bound. -/
theorem main_faithful_stop_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawStop hlst s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawStop hlst s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawStop hlst s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} := by
  refine ⟨finalOut_isCut G hV r s work W, minCut_le_finalOut G hV r s work W, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hL : finalLawStop hlst s v G hpos hV =
        trials G (mainLawStop hlst s v G hpos hlam) (trialsCount s) := by
      rw [finalLawStop, dite_eq_left h]
    rw [hL] at hwm hW
    have hm := main_correctness_stop_cap hlst s v G hpos hlam r work W hwm hW0 hWt hW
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

/-- `R` independent repetitions, selection rule and tie-break `lst`. -/
noncomputable def stopRepLaw (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (R : ℕ) : Measure (Fin R → RunΩ E s) :=
  Measure.pi fun _ => finalLawStop hlst s v G hpos hV

/-- **High-probability version** with the selection rule. -/
theorem main_faithful_stop_whp (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : Measurable work) (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawStop hlst s v G hpos hV) ≤ W) (d : ℝ) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      (∀ ω, G.minCut ≤ finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      1 - (Fintype.card V : ℝ) ^ (-d) ≤
        (stopRepLaw hlst s v G hpos hV (repCount d (Fintype.card V))).real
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
    rw [hset, stopRepLaw]
    have h1 := pi_some_success_third (finalLawStop hlst s v G hpos hV)
      (measurableSet_finalOut_eq G hV r s work W hwm)
      (main_faithful_stop_all hlst s v G hpos hV r work W hwm.aemeasurable hW0 hWt hW).2.2 R
    have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV.le
    have h2 := third_pow_le_rpow hn (le_repCount d (Fintype.card V))
    linarith

/-- **At the paper's depth** `s = s(n) ≤ log* n + 1`, with the selection rule. -/
theorem main_faithful_stop_depth (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E (depth (Fintype.card V)) → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawStop hlst (depth (Fintype.card V)) v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawStop hlst (depth (Fintype.card V)) v G hpos hV) ≤ W) :
    depth (Fintype.card V) ≤ logStar (Fintype.card V) + 1 ∧
      (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      2 / 3 < (finalLawStop hlst (depth (Fintype.card V)) v G hpos hV).real
        {ω | finalOut G hV r (depth (Fintype.card V)) work W ω = G.minCut} :=
  ⟨depth_le_logStar_add_one _,
    main_faithful_stop_all hlst (depth (Fintype.card V)) v G hpos hV r work W hwm hW0 hWt hW⟩

end Main

/-! ### The paper's tie-break: edge identifiers -/

section EdgeId

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **Main correctness theorem with the paper's selection rule and tie-break** (simultaneous
initial-tree insertions ordered by edge identifier), on graphs with edges `Fin m`. -/
theorem main_faithful_stop_id (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ (Fin m) s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLawStop (mem_idL (m := m)) s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawStop (mem_idL (m := m)) s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawStop (mem_idL (m := m)) s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_faithful_stop_all mem_idL s v G hpos hV r work W hwm hW0 hWt hW

end EdgeId

end

end ExactMinCut.StopMain

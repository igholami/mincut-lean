import Mathlib
import ExactMinCut.Section09.AllCellsLaw
import ExactMinCut.Section09.Caveats
import ExactMinCut.MainTheoremR

/-!
# The recursive step on the algorithm's own law

Paper reference: §8.2 (the algorithm's randomness: independent Poisson counts on all cells, events
processed in time order), §9 (the closure argument, run in the slot model at an analysis split
`t₀`), §9.6 Theorem 9.9, §10.

The closure files prove Theorem 9.9 in the *slot model* of a grid schedule frozen at a horizon
index. `Section09/AllCellsLaw.lean` constructs the algorithm's law over all cells (`cellLaw`) and
its event list `evAlg` (no analysis parameter), and transfers bounds on functionals of the state at
a fixed time `x` from the slot model at every small split `t` (`alg_le_of_slot_allCells`). This
file wires that transfer into the recursive step, so that the step's law is the **algorithm's**
process law.

**The algorithm's step** (`algStepLaw`), for a fixed initial-tree configuration `(Tr, τ)`:
the cell counts `ω ∼ cellLaw`, the event list `evAlg ω x` up to the fixed time
`x = 2.004K/λ` (`T_max`), a uniform index `i ∈ [0,K)`, the selected forest
`forest G i (evAlg ω x)` (Lemma 8.4's pass forest of the algorithm's own events), the predecessor
law on the quotient by that forest, lifted (`F ∪ T`). `algOuterLaw` mixes this over the initial
trees and times drawn from `schedLaw` (the representatives of (12), as in `Avoidance.lean`).

**How the guarantee is proved.**
* `aem_list`: every function of the algorithm's event list is a.e.-measurable (it factors through
  the measurable low split at `x`, whose law is concentrated on a countable set).
* `transfer_good`: for any notion of a *good index* of a state, a lower bound `c` on the slot
  model's average fraction of good indices at batch `jx t x`, valid for every small `t`, holds for
  the algorithm's state at time `x` (apply `alg_le_of_slot_allCells` to `1 − fraction`).
* `cut_good_slot`, `m49_good_slot`, `m74_good_slot`: the slot closures with the predecessor
  replaced by the indicator of a good index (`p = 1`) give `c = 1/200 − 1/10000` on the frozen grid
  schedule; `truncS_irrelevant` moves this to the unfrozen grid schedule read at batch `jx t x`.
* `cut_good_alg`, `m49_good_alg`, `m74_good_alg`: from a good index of the algorithm's state the
  lifted predecessor meets the target with probability `≥ p` (the list versions of `cut_hgood`
  etc., via `passes_prefix` and `forest_subset` for the algorithm's event list).
* `algStepLaw_lower`, `algOuterLaw_guarantee`: the step's law has the common guarantee `p/1000`.

**The horizon.** The slot closures freeze the schedule at an index `M` with
`t_M ∈ [2.002K/λ, 2.004K/λ]`. Here the algorithm's state is read at the fixed time
`x = 2.004K/λ`; on the slot side at split `t` this is batch `jx t x` (the last batch time `≤ x`),
and `jx_window` shows its time lies in the window for every `t ≤ x` (mesh `1/(1024K+1)`). So the
horizon index is chosen per split, as `jx t x`, and no mismatch remains.

**The initial trees.** As in `stepData_of_jointLaw`, the initial-tree set of the configuration
`ω'` is `treesOf ω'`: the representatives introduced by `T_max` (priority at least the threshold),
with times `timesOf ω'`. Representatives introduced after `T_max` are not inserted; since the state
is read at `x = T_max`, they could only enter after time `x`. (That their introduction times are
indeed `> x` is the priority–time correspondence `L/κ ≤ T_max ⟺ κ ≥ thr`, which is not restated
here.)
-/

namespace ExactMinCut.Section10.AlgStep

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Probability Real
open scoped ENNReal NNReal

noncomputable section

/-! ### Measurability of functions of the algorithm's event list, and the transfer -/

section Transfer

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

include hΓ hδ in
/-- The law of the low part of the split at `x`. -/
lemma map_low (hcap : ∀ a, 0 ≤ cap a) {x : ℝ} (hx : 0 < x) :
    (cellLaw Γ cap).map (fun ω => (split Γ Tr τ x 0 ω).1) =
      TZero.lowLaw (LowCell.lowCellMean Γ x cap) := by
  have hm := measurable_split (Γ := Γ) (Tr := Tr) (τ := τ) x 0
  rw [show (fun ω => (split Γ Tr τ x 0 ω).1) = Prod.fst ∘ split Γ Tr τ x 0 from rfl,
    ← Measure.map_map measurable_fst hm, split_map hΓ hδ hcap hx 0, Measure.map_fst_prod]
  simp

include hΓ hδ in
/-- **Every function of the algorithm's event list up to `x` is a.e.-measurable.** -/
lemma aem_list (hcap : ∀ a, 0 ≤ cap a) {x : ℝ} (hx : 0 < x) (g : List (Event E) → ℝ≥0∞) :
    AEMeasurable (fun ω => g (evAlg Γ Tr τ ω x)) (cellLaw Γ cap) := by
  have heq : (fun ω => g (evAlg Γ Tr τ ω x)) =
      (fun ωL => g (lowEvs Γ Tr τ x ωL)) ∘ (fun ω => (split Γ Tr τ x 0 ω).1) := by
    funext ω
    simp only [Function.comp, lowEvs_split hΓ hδ hx 0 ω]
  rw [heq]
  refine AEMeasurable.comp_measurable ?_ (measurable_fst.comp (measurable_split x 0))
  rw [map_low hΓ hδ hcap hx]
  exact aemeasurable_of_countable finSupp_countable (lowLaw_finSupp_compl hΓ hδ hcap hx) _

/-- The fraction of good indices `i < K` of a state. -/
def avgI (K : ℕ) (Good : PState E → ℕ → Prop) (st : PState E) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ i : Fin K, if Good st i then (1 : ℝ) else 0) / K)

omit [Nonempty E] in
lemma avgI_le_one {K : ℕ} (hK : 0 < K) (Good : PState E → ℕ → Prop) (st : PState E) :
    avgI K Good st ≤ 1 := by
  unfold avgI
  apply ENNReal.ofReal_le_one.2
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_le_one hKpos]
  calc ∑ i : Fin K, (if Good st i then (1 : ℝ) else 0) ≤ ∑ _i : Fin K, (1 : ℝ) :=
        sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = K := by simp

include hΓ hδ in
/-- **Transfer of a good-index fraction from the slot model to the algorithm.** If at every split
`t ∈ (0, ε]` the slot model's expected fraction of good indices at batch `jx t x` is at least
`c`, then so is the algorithm's expected fraction at time `x`. -/
theorem transfer_good (G : Multigraph V E) (K : ℕ) (hK : 0 < K) (Good : PState E → ℕ → Prop)
    (hcap : ∀ a, 0 ≤ cap a) {x ε : ℝ} (hε : 0 < ε) (hεx : ε ≤ x) {c : ℝ}
    (hslot : ∀ t, 0 < t → t ≤ ε →
      ENNReal.ofReal c ≤ Ex (hist (slotLawS (gridSchedule Γ Tr τ t cap))
          (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
        (fun h => avgI K Good (slotSt G K (gridSchedule Γ Tr τ t cap) h (jx Γ Tr τ t x)))) :
    ENNReal.ofReal c ≤
      ∫⁻ ω, avgI K Good (runEvents G K PState.empty (evAlg Γ Tr τ ω x)) ∂(cellLaw Γ cap) := by
  set Φ : PState E → ℝ≥0∞ := fun st => 1 - avgI K Good st with hΦ
  have hslot' : ∀ t, 0 < t → t ≤ ε →
      Ex (hist (slotLawS (gridSchedule Γ Tr τ t cap))
          (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
        (fun h => Φ (slotSt G K (gridSchedule Γ Tr τ t cap) h (jx Γ Tr τ t x))) ≤
        1 - ENNReal.ofReal c := by
    intro t ht htε
    set μ := hist (slotLawS (gridSchedule Γ Tr τ t cap))
      (Fintype.card E + jx Γ Tr τ t x * Fintype.card E)
    set f := fun h => avgI K Good (slotSt G K (gridSchedule Γ Tr τ t cap) h (jx Γ Tr τ t x))
    have hsum : Ex μ f + Ex μ (fun h => Φ (slotSt G K (gridSchedule Γ Tr τ t cap) h
        (jx Γ Tr τ t x))) = 1 := by
      rw [← Ex_add]
      have : ∀ h, f h + Φ (slotSt G K (gridSchedule Γ Tr τ t cap) h (jx Γ Tr τ t x)) = 1 :=
        fun h => add_tsub_cancel_of_le (avgI_le_one hK Good _)
      simp only [this]
      exact Ex_const _ 1
    have hf1 : Ex μ f ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (Ex_le_one _ fun h => avgI_le_one hK Good _)
    calc _ ≤ 1 - Ex μ f := ENNReal.le_sub_of_add_le_left hf1 hsum.le
      _ ≤ 1 - ENNReal.ofReal c := tsub_le_tsub_left (hslot t ht htε) _
  have halg := alg_le_of_slot_allCells hΓ hδ G K hcap Φ (fun s => tsub_le_self) hε hεx
    (1 - ENNReal.ofReal c) hslot'
  unfold algX at halg
  have hc1 : ENNReal.ofReal c ≤ 1 :=
    (hslot ε hε le_rfl).trans (Ex_le_one _ fun h => avgI_le_one hK Good _)
  have hadd : ∫⁻ ω, avgI K Good (runEvents G K PState.empty (evAlg Γ Tr τ ω x)) ∂(cellLaw Γ cap)
      + ∫⁻ ω, Φ (runEvents G K PState.empty (evAlg Γ Tr τ ω x)) ∂(cellLaw Γ cap) = 1 := by
    rw [← lintegral_add_left' (aem_list hΓ hδ hcap (lt_of_lt_of_le hε hεx)
      (fun l => avgI K Good (runEvents G K PState.empty l)))]
    have : ∀ ω, avgI K Good (runEvents G K PState.empty (evAlg Γ Tr τ ω x)) +
        Φ (runEvents G K PState.empty (evAlg Γ Tr τ ω x)) = 1 :=
      fun ω => add_tsub_cancel_of_le (avgI_le_one hK Good _)
    simp only [this, lintegral_const, measure_univ, mul_one]
  have hΦt : ∫⁻ ω, Φ (runEvents G K PState.empty (evAlg Γ Tr τ ω x)) ∂(cellLaw Γ cap) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (halg.trans tsub_le_self)
  rw [ENNReal.eq_sub_of_add_eq hΦt hadd]
  calc ENNReal.ofReal c = 1 - (1 - ENNReal.ofReal c) :=
        (ENNReal.sub_sub_cancel ENNReal.one_ne_top hc1).symm
    _ ≤ _ := tsub_le_tsub_left halg _

end Transfer

/-! ### The slot side: good-index fractions from the closures -/

section SlotSide

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- The schedule conditions of the slot closures, for a schedule frozen at `M`. -/
structure SlotOK (G : Multigraph V E) (K : ℕ) (S : Schedule E) (M : ℕ) : Prop where
  hlo : ∀ a j, (1 - 1 / (1024 * (K : ℝ) + 1)) * G.cap a * S.t j ≤ cumMean S a (j + 1)
  hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j
  hmesh : ∀ j, S.t (j + 1) - S.t j ≤ 1 / (1024 * (K : ℝ) + 1) * S.t (j + 1)
  ht0 : 0 ≤ S.t 0
  hmono : ∀ j, S.t j ≤ S.t (j + 1)
  ht0small : G.minCut * S.t 0 ≤ 1 / 1000
  hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M
  hThi : S.t M ≤ 2004 / 1000 * K / G.minCut
  hvB : ∀ B : Finset E, G.capOf B ≤ 74 / 100 * G.minCut → ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K
  hvC : ∀ C : Finset V, G.IsMinCut C →
    ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB S a h ≤ 3 * K

/-- Good index for a fixed minimum cut (the closure's notion, read in the state). -/
def GoodC (G : Multigraph V E) (C : Finset V) (st : PState E) (j : ℕ) : Prop :=
  targetCount G C st j = 0 ∨
    (targetCount G C st j = 1 ∧
      ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G st a j), G.cap a ≤
        74 / 100 * G.minCut) ∨
    (targetCount G C st j = 2 ∧
      ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G st a j), G.cap a ≤
        49 / 100 * G.minCut)

/-- Good index for a marked set of capacity `≤ .49λ`. -/
def Good49 (B : Finset E) (st : PState E) (j : ℕ) : Prop := markCount B st j = 0

/-- Good index for a marked set of capacity `≤ .74λ`. -/
def Good74 (G : Multigraph V E) (B : Finset E) (st : PState E) (j : ℕ) : Prop :=
  markCount B st j = 0 ∨
    (markCount B st j = 1 ∧ ∑ b ∈ B.filter (fun b => SepAt G st b j), G.cap b ≤
      49 / 100 * G.minCut)

variable {G : Multigraph V E} {K : ℕ} {S : Schedule E} {M : ℕ} [Nonempty V]

/-- **Slot side, minimum cut**: the fraction of good indices at the horizon is at least
`1/200 − 1/10000`. -/
theorem cut_good_slot (hS : SlotOK G K S M) {p : ℝ} (hp1 : p ≤ 1) (hKn : 1000 ≤ K)
    (hlam : 0 < G.minCut) {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {C : Finset V} (hC : G.IsMinCut C) (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e) :
    ENNReal.ofReal (1 / 200 - 1 / 10000) ≤ Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
      (fun h => avgI K (GoodC G C) (stOf G K S (h.take ((M + 1) * Fintype.card E)))) := by
  have hK1 : 1 ≤ K := by omega
  set δ : ℝ := 1 / (1024 * (K : ℝ) + 1) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hM0 : 0 ≤ S.t M := le_trans (by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    positivity) hS.hTlo
  have hε := eps_cond hKn hlam hM0 hS.hThi hδ
  set qc : ℝ := (Fintype.card V : ℝ) / (2 * R)
  set E0 := exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) with hE0def
  have hE0 : 0 ≤ E0 := (exp_pos _).le
  have hE0' : E0 ≤ 2 := exp_factor_le_two hlam hS.ht0 hS.ht0small
  have hstop := stop_bound (G := G) (K := K) S hK1 hlam hδ0 hS.ht0 hS.hmono hS.hmesh hS.hlo
    hS.hhi hε hS.hTlo (by linarith) (qc := qc) le_rfl
  have hp10 : p / 10000 ≤ 1 / 10000 := by linarith
  have hsum := ((cut_fail_le hK1 hR hE0 hE0' (Es := ENNReal.ofReal
    (2002 * R * E0 * exp (-(K / 3000000)))) le_rfl).trans
      (ENNReal.ofReal_le_ofReal hbudget)).trans (ENNReal.ofReal_le_ofReal hp10)
  have hcut : ∑ a ∈ univ.filter (G.Crosses C), G.cap a ≤ G.minCut := by
    have := hC.2
    unfold Multigraph.cutCap Multigraph.capOf Multigraph.boundary at this
    rw [this]
  have hstopdef : ∀ h, ¬StopEv G K S ((M + 1) * Fintype.card E) qc h →
      ((fun _ : List ℕ => M) h + 1) * Fintype.card E ≤ h.length ∧
        S.t ((fun _ : List ℕ => M) h) ≤ 2004 / 1000 * K / G.minCut := by
    intro h hh
    unfold StopEv at hh
    push Not at hh
    exact ⟨hh.1, hS.hThi⟩
  have hmain := cut_closure G K S C hKn hδ hlam hcut htrees hS.hlo hS.hhi hS.hmesh hS.ht0
    hS.hmono hS.ht0small (hS.hvC C hC) ((M + 1) * Fintype.card E) (fun _ => M)
    (StopEv G K S ((M + 1) * Fintype.card E) qc) hstopdef hstop (p := 1) zero_le_one le_rfl
    hsum
    (fun h i => if GoodC G C (stOf G K S (h.take ((M + 1) * Fintype.card E))) i then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num)
    (fun h i hg => le_of_eq (by rw [eq_comm, ite_eq_left_iff]; intro hn; exact absurd hg hn))
  exact hmain

/-- **Slot side, marked set `≤ .49λ`.** -/
theorem m49_good_slot (hS : SlotOK G K S M) {p : ℝ} (hp1 : p ≤ 1) (hKn : 1000 ≤ K)
    (hlam : 0 < G.minCut) {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {B : Finset E} (hBcap : ∑ b ∈ B, G.cap b ≤ 49 / 100 * G.minCut) :
    ENNReal.ofReal (1 / 200 - 1 / 10000) ≤ Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
      (fun h => avgI K (Good49 B) (stOf G K S (h.take ((M + 1) * Fintype.card E)))) := by
  have hK1 : 1 ≤ K := by omega
  set δ : ℝ := 1 / (1024 * (K : ℝ) + 1) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hM0 : 0 ≤ S.t M := le_trans (by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    positivity) hS.hTlo
  have hε := eps_cond hKn hlam hM0 hS.hThi hδ
  set qc : ℝ := (Fintype.card V : ℝ) / (2 * R)
  set E0 := exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) with hE0def
  have hE0 : 0 ≤ E0 := (exp_pos _).le
  have hE0' : E0 ≤ 2 := exp_factor_le_two hlam hS.ht0 hS.ht0small
  have hstop := stop_bound (G := G) (K := K) S hK1 hlam hδ0 hS.ht0 hS.hmono hS.hmesh hS.hlo
    hS.hhi hε hS.hTlo (by linarith) (qc := qc) le_rfl
  have hp10 : p / 10000 ≤ 1 / 10000 := by linarith
  have hsum := ((marked49_fail_le hK1 hR hE0 hE0' (Es := ENNReal.ofReal
    (2002 * R * E0 * exp (-(K / 3000000)))) le_rfl).trans
      (ENNReal.ofReal_le_ofReal hbudget)).trans (ENNReal.ofReal_le_ofReal hp10)
  have hstopdef : ∀ h, ¬StopEv G K S ((M + 1) * Fintype.card E) qc h →
      ((fun _ : List ℕ => M) h + 1) * Fintype.card E ≤ h.length ∧
        S.t ((fun _ : List ℕ => M) h) ≤ 2004 / 1000 * K / G.minCut := by
    intro h hh
    unfold StopEv at hh
    push Not at hh
    exact ⟨hh.1, hS.hThi⟩
  have hKr : (1000 : ℝ) ≤ K := by exact_mod_cast hKn
  have hB74 : G.capOf B ≤ 74 / 100 * G.minCut := by
    unfold Multigraph.capOf; nlinarith
  have hmain := marked49_closure G K S B hlam hKr hBcap hS.hhi (hS.hvB B hB74)
    ((M + 1) * Fintype.card E) (fun _ => M)
    (StopEv G K S ((M + 1) * Fintype.card E) qc) hstopdef hstop (p := 1) zero_le_one le_rfl
    hsum
    (fun h i => if Good49 B (stOf G K S (h.take ((M + 1) * Fintype.card E))) i then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num)
    (fun h i hg => le_of_eq (by rw [eq_comm, ite_eq_left_iff]; intro hn; exact absurd hg hn))
  exact hmain

/-- **Slot side, marked set `≤ .74λ`.** -/
theorem m74_good_slot (hS : SlotOK G K S M) {p : ℝ} (hp1 : p ≤ 1) (hKn : 1000 ≤ K)
    (hlam : 0 < G.minCut) {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {B : Finset E} (hBcap : ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut) :
    ENNReal.ofReal (1 / 200 - 1 / 10000) ≤ Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
      (fun h => avgI K (Good74 G B) (stOf G K S (h.take ((M + 1) * Fintype.card E)))) := by
  have hK1 : 1 ≤ K := by omega
  set δ : ℝ := 1 / (1024 * (K : ℝ) + 1) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hM0 : 0 ≤ S.t M := le_trans (by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    positivity) hS.hTlo
  have hε := eps_cond hKn hlam hM0 hS.hThi hδ
  set qc : ℝ := (Fintype.card V : ℝ) / (2 * R)
  set E0 := exp ((1 - 1 / 10 ^ 5) * (G.minCut / 2002) * S.t 0) with hE0def
  have hE0 : 0 ≤ E0 := (exp_pos _).le
  have hE0' : E0 ≤ 2 := exp_factor_le_two hlam hS.ht0 hS.ht0small
  have hstop := stop_bound (G := G) (K := K) S hK1 hlam hδ0 hS.ht0 hS.hmono hS.hmesh hS.hlo
    hS.hhi hε hS.hTlo (by linarith) (qc := qc) le_rfl
  have hp10 : p / 10000 ≤ 1 / 10000 := by linarith
  have hsum := ((marked74_fail_le hK1 hR hE0 hE0' (Es := ENNReal.ofReal
    (2002 * R * E0 * exp (-(K / 3000000)))) le_rfl).trans
      (ENNReal.ofReal_le_ofReal hbudget)).trans (ENNReal.ofReal_le_ofReal hp10)
  have hstopdef : ∀ h, ¬StopEv G K S ((M + 1) * Fintype.card E) qc h →
      ((fun _ : List ℕ => M) h + 1) * Fintype.card E ≤ h.length ∧
        S.t ((fun _ : List ℕ => M) h) ≤ 2004 / 1000 * K / G.minCut := by
    intro h hh
    unfold StopEv at hh
    push Not at hh
    exact ⟨hh.1, hS.hThi⟩
  have hmain := marked74_closure G K S B hlam hKn hδ hBcap hS.hlo hS.hhi (hS.hvB B hBcap)
    ((M + 1) * Fintype.card E) (fun _ => M)
    (StopEv G K S ((M + 1) * Fintype.card E) qc) hstopdef hstop (p := 1) zero_le_one le_rfl
    hsum
    (fun h i => if Good74 G B (stOf G K S (h.take ((M + 1) * Fintype.card E))) i then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num)
    (fun h i hg => le_of_eq (by rw [eq_comm, ite_eq_left_iff]; intro hn; exact absurd hg hn))
  exact hmain

end SlotSide

/-! ### The grid schedule read at the fixed time `x = 2.004K/λ` -/

section Grid

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- The fixed reading time `T_max = 2.004K/λ`. -/
def xT (K : ℕ) (lam : ℝ) : ℝ := 2004 / 1000 * K / lam

variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {K : ℕ}
variable (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))

include hK hΓ in
/-- **The horizon window at every split**: the last batch time `≤ x = 2.004K/λ` lies in
`[2.002K/λ, 2.004K/λ]`. -/
lemma jx_window {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) (htx : t ≤ xT K lam) :
    2002 / 1000 * (K : ℝ) / lam ≤ batchT Γ Tr τ t (jx Γ Tr τ t (xT K lam)) ∧
      batchT Γ Tr τ t (jx Γ Tr τ t (xT K lam)) ≤ xT K lam := by
  have hδ := mesh_lt_one hK
  obtain ⟨h1, h2⟩ := jx_spec (Tr := Tr) (τ := τ) hΓ hδ ht htx
  refine ⟨?_, h1⟩
  have hm := batchT_mesh (Tr := Tr) (τ := τ) hΓ hδ ht (jx Γ Tr τ t (xT K lam))
  set δ := 1 / (1024 * (K : ℝ) + 1) with hδdef
  set b0 := batchT Γ Tr τ t (jx Γ Tr τ t (xT K lam))
  set b1 := batchT Γ Tr τ t (jx Γ Tr τ t (xT K lam) + 1)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpos : (0 : ℝ) < 1024 * K + 1 := by positivity
  have hδ2 : δ * 2004 ≤ 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ hpos]; nlinarith
  have hδ1 : δ < 1 := hδ
  have hKl : 0 < (K : ℝ) / lam := by positivity
  have hx : xT K lam = 2004 / 1000 * ((K : ℝ) / lam) := by unfold xT; ring
  have hlow : (1 - δ) * b1 ≤ b0 := by linarith
  have hY : 2002 / 1000 * (K : ℝ) / lam ≤ (1 - δ) * xT K lam := by
    rw [hx, ← sub_nonneg]
    have : (1 - δ) * (2004 / 1000 * ((K : ℝ) / lam)) - 2002 / 1000 * K / lam =
        ((K : ℝ) / lam) * (2 / 1000 - δ * 2004 / 1000) := by ring
    rw [this]
    exact mul_nonneg hKl.le (by linarith)
  have h3 : (1 - δ) * xT K lam ≤ (1 - δ) * b1 :=
    mul_le_mul_of_nonneg_left h2.le (by linarith)
  linarith

omit hK hΓ in
lemma mem_grid_trees {t : ℝ} (M j : ℕ) {e : E}
    (he : e ∈ (truncS (gridSchedule Γ Tr τ t cap) M).trees j) : e ∈ Tr := by
  have := mem_truncS_trees _ _ _ he
  simp only [gridSchedule, gridTrees] at this
  cases j <;> simp_all

include hK hΓ in
/-- **The closures' schedule conditions** for the grid schedule at split `t`, frozen at
`jx t x`. -/
lemma grid_slotOK (G : Multigraph V E) (hlam : 0 < G.minCut) {t : ℝ} (ht : 0 < t)
    (htsmall : G.minCut * t ≤ 1 / 1000) (htx : t ≤ xT K G.minCut) :
    SlotOK G K (truncS (gridSchedule Γ Tr τ t G.cap) (jx Γ Tr τ t (xT K G.minCut)))
      (jx Γ Tr τ t (xT K G.minCut)) := by
  have hδ := mesh_lt_one hK
  set M := jx Γ Tr τ t (xT K G.minCut) with hM
  set S := gridSchedule Γ Tr τ t G.cap with hS
  have hw := jx_window (Tr := Tr) (τ := τ) hK hΓ hlam ht htx
  have hSM : (truncS S M).t M = batchT Γ Tr τ t M := by
    rw [truncS_t_of_le _ le_rfl]; rfl
  have hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j :=
    fun a j => gridSchedule_hhi hΓ hδ ht G.cap_nonneg a j
  have h3 : G.minCut * S.t M ≤ 2004 / 1000 * K := by
    have := (le_div_iff₀ hlam).1 (hw.2.trans_eq rfl : batchT Γ Tr τ t M ≤ 2004 / 1000 * K / G.minCut)
    show G.minCut * batchT Γ Tr τ t M ≤ _
    linarith
  have hT0 : 0 ≤ S.t M := (batchT_pos hΓ hδ ht M).le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨fun a j => truncS_hlo _ _ _ (fun a j => gridSchedule_hlo hΓ hδ ht G.cap_nonneg a j) a j,
    fun a j => truncS_hhi _ _ _ hhi a j,
    fun j => truncS_hmesh _ _ (by positivity) (fun j => (batchT_pos hΓ hδ ht j).le)
      (gridSchedule_hmesh hΓ hδ ht) j,
    by simp only [truncS_t, Nat.zero_min, hS, gridSchedule_t0]; exact ht.le,
    fun j => truncS_mono _ _ (gridSchedule_mono hΓ hδ ht) j,
    by simp only [truncS_t, Nat.zero_min, hS, gridSchedule_t0]; exact htsmall,
    by rw [hSM]; exact hw.1,
    by rw [hSM]; exact hw.2,
    fun B hB h => ?_, fun C hC h => ?_⟩
  · have h1 := sum_cumB_trunc_le S M G.cap hhi B h
    have h2 : (∑ a ∈ B, G.cap a) * S.t M ≤ 74 / 100 * G.minCut * S.t M :=
      mul_le_mul_of_nonneg_right hB hT0
    nlinarith
  · have h1 := sum_cumB_trunc_le S M G.cap hhi (univ.filter (G.Crosses C)) h
    have hcut : ∑ a ∈ univ.filter (G.Crosses C), G.cap a = G.minCut := hC.2
    rw [hcut] at h1
    linarith

/-- From the frozen schedule to the transfer's form (unfrozen grid schedule, batch `jx t x`). -/
lemma slot_to_grid (G : Multigraph V E) (Good : PState E → ℕ → Prop) {t : ℝ} {x : ℝ} {c : ℝ}
    (h : ENNReal.ofReal c ≤
      Ex (hist (slotLawS (truncS (gridSchedule Γ Tr τ t cap) (jx Γ Tr τ t x)))
          ((jx Γ Tr τ t x + 1) * Fintype.card E))
        (fun h => avgI K Good (stOf G K (truncS (gridSchedule Γ Tr τ t cap) (jx Γ Tr τ t x))
          (h.take ((jx Γ Tr τ t x + 1) * Fintype.card E))))) :
    ENNReal.ofReal c ≤ Ex (hist (slotLawS (gridSchedule Γ Tr τ t cap))
          (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
        (fun h => avgI K Good (slotSt G K (gridSchedule Γ Tr τ t cap) h (jx Γ Tr τ t x))) := by
  have hn : (jx Γ Tr τ t x + 1) * Fintype.card E =
      Fintype.card E + jx Γ Tr τ t x * Fintype.card E := by ring
  exact h.trans (le_of_eq (truncS_irrelevant G K (gridSchedule Γ Tr τ t cap) (jx Γ Tr τ t x)
    (n := (jx Γ Tr τ t x + 1) * Fintype.card E) le_rfl hn.le le_rfl (avgI K Good)).symm)

end Grid

/-! ### The algorithm's step law for a fixed initial-tree configuration -/

section AlgLaw

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- A predecessor kernel indexed by forests: a tree law with common guarantee `p` on the quotient
by every edge set. -/
structure ForestKernel (G : Multigraph V E) (p : ℝ) where
  law : ∀ F : Finset E, TreeLaw (G.quotient (Quotient.mk (jSetoid G F)))
  guar : ∀ F, HasCommonGuarantee _ (law F) p

variable {G : Multigraph V E} {p : ℝ}

/-- The predecessor's tree on the quotient by the pass forest `i` of the event list `l`, lifted. -/
def liftF (P : ForestKernel G p) (l : List (Event E)) (i : ℕ) : TreeLaw G :=
  liftLaw G (cq_surj G (forest G i l)) (cq_fib G (forest G i l)) (pass_loopless G _)
    (forest_card_add_compCount G i l) (P.law (forest G i l))

/-- The step's kernel from the event list: uniform index, lifted predecessor tree. -/
def kerL (K : ℕ) (P : ForestKernel G p) (l : List (Event E)) (A : Set (Finset E)) : ℝ≥0∞ :=
  (K : ℝ≥0∞)⁻¹ * ∑ i : Fin K, (liftF P l i).μ A

omit [Nonempty E] in
/-- On the finite type `Finset E`, a measure is the sum of its point masses. -/
lemma measure_eq_sum (ν : Measure (Finset E)) (A : Set (Finset E)) :
    ν A = ∑ T, ν {T} * A.indicator 1 T := by
  have hA : A = ↑(univ.filter (· ∈ A)) := by ext; simp
  conv_lhs => rw [hA]
  rw [← sum_measure_singleton, Finset.sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : T ∈ A <;> simp [h]

omit [Nonempty E] in
lemma kerL_eq_sum (K : ℕ) (P : ForestKernel G p) (l : List (Event E)) (A : Set (Finset E)) :
    kerL K P l A = ∑ T, kerL K P l {T} * A.indicator 1 T := by
  unfold kerL
  simp_rw [measure_eq_sum (liftF P l _).μ A, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun T _ => sum_congr rfl fun i _ => by ring

omit [Nonempty E] in
lemma kerL_univ {K : ℕ} (hK : 0 < K) (P : ForestKernel G p) (l : List (Event E)) :
    kerL K P l Set.univ = 1 := by
  unfold kerL
  have : ∀ i : Fin K, (liftF P l i).μ Set.univ = 1 := fun i => by
    have := (liftF P l i).isProb; exact measure_univ
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)

omit [Nonempty E] in
lemma kerL_spanning (K : ℕ) (P : ForestKernel G p) (l : List (Event E)) :
    kerL K P l {T | ¬G.IsSpanningTree T} = 0 := by
  unfold kerL
  have : ∀ i : Fin K, (liftF P l i).μ {T | ¬G.IsSpanningTree T} = 0 :=
    fun i => ae_iff.1 (liftF P l i).spanning
  simp [this]

variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {δ : ℝ}

/-- **The algorithm's step measure** for the initial-tree configuration `(Tr, τ)`: cell counts
from `cellLaw`, the event list up to `x`, a uniform index, the lifted predecessor tree. -/
def algMeasure (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (x : ℝ) (K : ℕ)
    (P : ForestKernel G p) : Measure (Finset E) :=
  Measure.sum fun T : Finset E =>
    (∫⁻ ω, kerL K P (evAlg Γ Tr τ ω x) {T} ∂(cellLaw Γ G.cap)) • Measure.dirac T

variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

include hΓ hδ in
/-- **The step measure of a set** is the expected kernel. -/
lemma algMeasure_apply {x : ℝ} (hx : 0 < x) (K : ℕ) (P : ForestKernel G p)
    (A : Set (Finset E)) :
    algMeasure Γ Tr τ x K P A = ∫⁻ ω, kerL K P (evAlg Γ Tr τ ω x) A ∂(cellLaw Γ G.cap) := by
  unfold algMeasure
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top), tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _
    (MeasurableSpace.measurableSet_top)]
  simp_rw [kerL_eq_sum K P _ A]
  rw [lintegral_finsetSum' _ (fun T _ => (aem_list hΓ hδ G.cap_nonneg hx
    (fun l => kerL K P l {T} * A.indicator 1 T)))]
  refine sum_congr rfl fun T _ => ?_
  rw [lintegral_mul_const' _ _ (by
    by_cases h : T ∈ A <;> simp [h])]

include hΓ hδ in
/-- **The algorithm's step law** (fixed initial-tree configuration). -/
def algStepLaw {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 0 < K) (P : ForestKernel G p) : TreeLaw G where
  μ := algMeasure Γ Tr τ x K P
  isProb := by
    constructor
    rw [algMeasure_apply hΓ hδ hx K P, show (fun ω => kerL K P (evAlg Γ Tr τ ω x) Set.univ) =
      fun _ => 1 from funext fun ω => kerL_univ hK P _]
    simp
  spanning := by
    rw [ae_iff, algMeasure_apply hΓ hδ hx K P]
    simp [kerL_spanning]

omit [Nonempty E] in
/-- The kernel dominates `p` times the fraction of good indices. -/
lemma kerL_lower {K : ℕ} (hK : 0 < K) (P : ForestKernel G p)
    (Good : PState E → ℕ → Prop) (A : Set (Finset E)) (l : List (Event E))
    (hgood : ∀ i, i < K → Good (runEvents G K PState.empty l) i →
      ENNReal.ofReal p ≤ (liftF P l i).μ A) :
    ENNReal.ofReal p * avgI K Good (runEvents G K PState.empty l) ≤ kerL K P l A := by
  unfold avgI kerL
  rw [ofReal_avg hK _ (fun i => by split_ifs <;> norm_num), ← mul_assoc,
    mul_comm (ENNReal.ofReal p), mul_assoc, Finset.mul_sum]
  gcongr with i
  split_ifs with hg
  · rw [ENNReal.ofReal_one, mul_one]; exact hgood i i.isLt hg
  · simp

include hΓ hδ in
/-- **Lower bound for the algorithm's step**: if from every good index the lifted predecessor meets
the target with probability `≥ p`, and the expected fraction of good indices is `≥ c`, the step
meets the target with probability `≥ p c`. -/
lemma algStepLaw_lower {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 0 < K) (P : ForestKernel G p)
    (hp : 0 ≤ p) (Good : PState E → ℕ → Prop) (A : Set (Finset E))
    (hgood : ∀ l : List (Event E), (∀ e, Event.tree e ∈ l → e ∈ Tr) →
      ∀ i, i < K → Good (runEvents G K PState.empty l) i → ENNReal.ofReal p ≤ (liftF P l i).μ A)
    (htree : ∀ ω e, Event.tree e ∈ evAlg Γ Tr τ ω x → e ∈ Tr) {c : ℝ}
    (hfrac : ENNReal.ofReal c ≤
      ∫⁻ ω, avgI K Good (runEvents G K PState.empty (evAlg Γ Tr τ ω x)) ∂(cellLaw Γ G.cap)) :
    p * c ≤ (algStepLaw hΓ hδ hx hK P (Tr := Tr) (τ := τ)).μ.real A := by
  have hle : ENNReal.ofReal (p * c) ≤ (algStepLaw hΓ hδ hx hK P (Tr := Tr) (τ := τ)).μ A := by
    show _ ≤ algMeasure Γ Tr τ x K P A
    rw [algMeasure_apply hΓ hδ hx K P, ENNReal.ofReal_mul hp]
    calc ENNReal.ofReal p * ENNReal.ofReal c
        ≤ ENNReal.ofReal p * ∫⁻ ω, avgI K Good (runEvents G K PState.empty (evAlg Γ Tr τ ω x))
            ∂(cellLaw Γ G.cap) := by gcongr
      _ = ∫⁻ ω, ENNReal.ofReal p * avgI K Good (runEvents G K PState.empty (evAlg Γ Tr τ ω x))
            ∂(cellLaw Γ G.cap) := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := lintegral_mono fun ω => kerL_lower hK P Good A _
            (hgood _ (htree ω))
  have := (algStepLaw hΓ hδ hx hK P (Tr := Tr) (τ := τ)).isProb
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hle

end AlgLaw

/-! ### Good indices of the algorithm's own state -/

section AlgGood

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {p : ℝ} {K : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- The tree events of the algorithm's list are initial-tree insertions of `Tr`. -/
lemma evAlg_tree_mem {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} (c : E × ℝ → ℕ) (x : ℝ)
    {e : E} (he : Event.tree e ∈ evAlg Γ Tr τ c x) : e ∈ Tr := by
  unfold evAlg at he
  rw [List.mem_flatMap] at he
  obtain ⟨q, -, hq⟩ := he
  unfold evAt at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Event.tree.injEq] at hq
    obtain ⟨f, ⟨hf, -⟩, rfl⟩ := hq
    exact hf
  · simp [List.mem_flatMap, List.mem_replicate] at hq

/-- The forest's edges among the target are accepted occurrences when the tree events avoid it. -/
lemma forest_inter_le (l : List (Event E)) {i : ℕ} (hi : i < K) (X : Finset E)
    (hl : ∀ e, Event.tree e ∈ l → e ∉ X) :
    (forest G i l ∩ X).card ≤ ((runEvents G K PState.empty l).acc i ∩ X).card := by
  refine card_le_card fun e he => ?_
  rw [mem_inter] at he ⊢
  refine ⟨?_, he.2⟩
  rcases mem_union.1 (forest_subset G K l i hi he.1) with ht | ha
  · rcases tree_runEvents G K PState.empty l e ht with h0 | h1
    · simp [PState.empty] at h0
    · exact absurd he.2 (hl e h1)
  · exact ha

lemma sep_forest (l : List (Event E)) {i : ℕ} (hi : i < K) (X : Finset E) :
    X.filter (fun a => SepAt G (runEvents G K PState.empty l) a i) =
      X.filter (fun a => ¬G.Joined (forest G i l) (G.ends a).1 (G.ends a).2) := by
  ext a
  simp only [mem_filter, SepAt, passes_prefix G K l i hi]

lemma liftF_real (P : ForestKernel G p) (l : List (Event E)) (i : ℕ) (Q : Finset E → Prop) :
    (liftF P l i).μ.real {T | Q T} = (P.law (forest G i l)).μ.real {T | Q (forest G i l ∪ T)} :=
  liftLaw_real G _ _ _ _ _ Q

lemma ofReal_le_liftF (P : ForestKernel G p) (l : List (Event E)) (i : ℕ) (Q : Finset E → Prop)
    (h : p ≤ (P.law (forest G i l)).μ.real {T | Q (forest G i l ∪ T)}) :
    ENNReal.ofReal p ≤ (liftF P l i).μ {T | Q T} := by
  have := (liftF P l i).isProb
  rw [measure_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (h.trans_eq (liftF_real P l i Q).symm)

/-- **Good index ⇒ the lifted predecessor meets the minimum cut** (list form of `cut_hgood`). -/
lemma cut_good_alg (P : ForestKernel G p) (hp1 : p ≤ 1) {C : Finset V} (hC : G.IsMinCut C)
    (l : List (Event E)) (hl : ∀ e, Event.tree e ∈ l → ¬G.Crosses C e) {i : ℕ} (hi : i < K)
    (hg : GoodC G C (runEvents G K PState.empty l) i) :
    ENNReal.ofReal p ≤ (liftF P l i).μ {T | (T ∩ G.boundary C).card ≤ 2} := by
  set F := forest G i l with hFdef
  set st := runEvents G K PState.empty l
  have hcnt : (F ∩ G.boundary C).card ≤ targetCount G C st i := by
    have h1 := forest_inter_le (G := G) (K := K) l hi (G.boundary C)
      (fun e he hb => hl e he (by simpa [Multigraph.boundary] using hb))
    refine h1.trans (card_le_card fun e he => ?_)
    rw [mem_inter] at he
    rw [mem_filter]
    exact ⟨he.1, by simpa [Multigraph.boundary] using he.2⟩
  have hsum : ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G st a i), G.cap a =
      G.capOf ((G.boundary C).filter fun a => ¬G.Joined F (G.ends a).1 (G.ends a).2) := by
    rw [sep_forest (G := G) (K := K) l hi]
    unfold Multigraph.capOf
    apply sum_congr _ (fun _ _ => rfl)
    ext a
    simp [Multigraph.boundary, hFdef]
  unfold GoodC at hg
  rw [hsum] at hg
  refine ofReal_le_liftF P l i _ (cut_transfer (cq_surj G F) (cq_fib G F) _ hp1 (P.guar F) hC ?_)
  rcases hg with h0 | ⟨h1, hc⟩ | ⟨h2, hc⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, hc⟩)
  · exact Or.inr (Or.inr ⟨by omega, hc⟩)

/-- **Good index ⇒ the lifted predecessor avoids a marked set of capacity `≤ .49λ`.** -/
lemma m49_good_alg (P : ForestKernel G p) (hp1 : p ≤ 1) {B : Finset E}
    (hBcap : G.capOf B ≤ 49 / 100 * G.minCut)
    (l : List (Event E)) (hl : ∀ e, Event.tree e ∈ l → e ∉ B) {i : ℕ} (hi : i < K)
    (hg : Good49 B (runEvents G K PState.empty l) i) :
    ENNReal.ofReal p ≤ (liftF P l i).μ {T | Disjoint T B} := by
  have hle := forest_inter_le (G := G) (K := K) l hi B hl
  have hm : ((runEvents G K PState.empty l).acc i ∩ B).card = 0 := by
    unfold Good49 markCount at hg
    rw [← hg, ← filter_mem_eq_inter]
  have h0 : (forest G i l ∩ B).card = 0 := by omega
  exact ofReal_le_liftF P l i _ (marked49_transfer (cq_surj G (forest G i l)) _ hp1
    (P.guar _) hBcap (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h0)))

/-- **Good index ⇒ the lifted predecessor meets a marked set of capacity `≤ .74λ` at most once.** -/
lemma m74_good_alg (P : ForestKernel G p) (hp1 : p ≤ 1) {B : Finset E}
    (hBcap : G.capOf B ≤ 74 / 100 * G.minCut)
    (l : List (Event E)) (hl : ∀ e, Event.tree e ∈ l → e ∉ B) {i : ℕ} (hi : i < K)
    (hg : Good74 G B (runEvents G K PState.empty l) i) :
    ENNReal.ofReal p ≤ (liftF P l i).μ {T | (T ∩ B).card ≤ 1} := by
  have hle := forest_inter_le (G := G) (K := K) l hi B hl
  have hmc : markCount B (runEvents G K PState.empty l) i =
      ((runEvents G K PState.empty l).acc i ∩ B).card := by
    unfold markCount; rw [filter_mem_eq_inter]
  refine ofReal_le_liftF P l i _ (marked74_transfer (cq_surj G (forest G i l))
    (cq_fib G (forest G i l)) _ hp1 (P.guar _) hBcap ?_)
  unfold Good74 at hg
  rcases hg with h0 | ⟨h1, hc⟩
  · exact Or.inl (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (by omega)))
  · refine Or.inr ⟨by omega, ?_⟩
    rw [sep_forest (G := G) (K := K) l hi] at hc
    exact hc

end AlgGood

/-! ### The step for a fixed initial-tree configuration: the three targets -/

section Fixed

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ}

lemma xT_pos (hK : 1 ≤ K) (hlam : 0 < G.minCut) : 0 < xT K G.minCut := by
  unfold xT
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  positivity

/-- The split range `(0, ε]` used for the transfer: `ε = min(x, 1/(1000λ))`. -/
def epsT (K : ℕ) (lam : ℝ) : ℝ := min (xT K lam) (1 / (1000 * lam))

lemma epsT_pos (hK : 1 ≤ K) (hlam : 0 < G.minCut) : 0 < epsT K G.minCut :=
  lt_min (xT_pos hK hlam) (by positivity)

lemma small_of_le_epsT (hlam : 0 < G.minCut) {t : ℝ} (htε : t ≤ epsT K G.minCut) :
    G.minCut * t ≤ 1 / 1000 := by
  have h := htε.trans (min_le_right _ _)
  have : G.minCut * t ≤ G.minCut * (1 / (1000 * G.minCut)) :=
    mul_le_mul_of_nonneg_left h hlam.le
  calc G.minCut * t ≤ G.minCut * (1 / (1000 * G.minCut)) := this
    _ = 1 / 1000 := by field_simp

/-- The algorithm's step law with the paper's parameters (`x = T_max`). -/
abbrev algLaw (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hlam : 0 < G.minCut) (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) : TreeLaw G :=
  algStepLaw hΓ (mesh_lt_one hK) (xT_pos hK hlam) (by omega : 0 < K) P (Tr := Tr) (τ := τ)

variable [Nonempty V] (hK : 1 ≤ K) (hKn : 1000 ≤ K)
  (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
  (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR : 1 ≤ R)
  (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)

include hKn hp hp1 hR hbudget in
/-- **Algorithm's step, minimum cut, initial trees not crossing `C`.** -/
theorem alg_cut {C : Finset V} (hC : G.IsMinCut C) (hTr : ∀ e ∈ Tr, ¬G.Crosses C e) :
    p / 200 - p / 10000 ≤ (algLaw hK hΓ hlam Tr τ P).μ.real {T | (T ∩ G.boundary C).card ≤ 2} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hfrac := transfer_good (Tr := Tr) (τ := τ) hΓ hδ G K hK0 (GoodC G C) G.cap_nonneg
    (x := xT K G.minCut) (epsT_pos hK hlam) (min_le_left _ _) (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => slot_to_grid G (GoodC G C)
      (cut_good_slot (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htε)
        (htε.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hC
        (fun b e he => hTr e (mem_grid_trees _ b he))))
  have h := algStepLaw_lower hΓ hδ (xT_pos hK hlam) hK0 P hp (GoodC G C) _
    (fun l hl i hi hg => cut_good_alg P hp1 hC l (fun e he => hTr e (hl e he)) hi hg)
    (fun ω e he => evAlg_tree_mem ω _ he) hfrac
  calc p / 200 - p / 10000 = p * (1 / 200 - 1 / 10000) := by ring
    _ ≤ _ := h

include hKn hp hp1 hR hbudget in
/-- **Algorithm's step, marked set `≤ .49λ`, initial trees avoiding `B`.** -/
theorem alg_49 {B : Finset E} (hB : G.capOf B ≤ 49 / 100 * G.minCut) (hTr : ∀ e ∈ Tr, e ∉ B) :
    p / 200 - p / 10000 ≤ (algLaw hK hΓ hlam Tr τ P).μ.real {T | Disjoint T B} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hfrac := transfer_good (Tr := Tr) (τ := τ) hΓ hδ G K hK0 (Good49 B) G.cap_nonneg
    (x := xT K G.minCut) (epsT_pos hK hlam) (min_le_left _ _) (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => slot_to_grid G (Good49 B)
      (m49_good_slot (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htε)
        (htε.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hB))
  have h := algStepLaw_lower hΓ hδ (xT_pos hK hlam) hK0 P hp (Good49 B) _
    (fun l hl i hi hg => m49_good_alg P hp1 hB l (fun e he => hTr e (hl e he)) hi hg)
    (fun ω e he => evAlg_tree_mem ω _ he) hfrac
  calc p / 200 - p / 10000 = p * (1 / 200 - 1 / 10000) := by ring
    _ ≤ _ := h

include hKn hp hp1 hR hbudget in
/-- **Algorithm's step, marked set `≤ .74λ`, initial trees avoiding `B`.** -/
theorem alg_74 {B : Finset E} (hB : G.capOf B ≤ 74 / 100 * G.minCut) (hTr : ∀ e ∈ Tr, e ∉ B) :
    p / 200 - p / 10000 ≤ (algLaw hK hΓ hlam Tr τ P).μ.real {T | (T ∩ B).card ≤ 1} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hfrac := transfer_good (Tr := Tr) (τ := τ) hΓ hδ G K hK0 (Good74 G B) G.cap_nonneg
    (x := xT K G.minCut) (epsT_pos hK hlam) (min_le_left _ _) (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => slot_to_grid G (Good74 G B)
      (m74_good_slot (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htε)
        (htε.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hB))
  have h := algStepLaw_lower hΓ hδ (xT_pos hK hlam) hK0 P hp (Good74 G B) _
    (fun l hl i hi hg => m74_good_alg P hp1 hB l (fun e he => hTr e (hl e he)) hi hg)
    (fun ω e he => evAlg_tree_mem ω _ he) hfrac
  calc p / 200 - p / 10000 = p * (1 / 200 - 1 / 10000) := by ring
    _ ≤ _ := h

end Fixed

/-! ### Mixing over the initial-tree configurations of (12) -/

section Outer

variable {V : Type*} {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E}

/-- A mixture of tree laws over a PMF. -/
def pmfMix {Ω : Type*} (ν : PMF Ω) (L : Ω → TreeLaw G) : TreeLaw G where
  μ := Measure.sum fun ω => ν ω • (L ω).μ
  isProb := by
    constructor
    rw [sum_smul_apply]
    have : ∀ ω, (L ω).μ Set.univ = 1 := fun ω => by have := (L ω).isProb; exact measure_univ
    simp only [this, mul_one]
    exact ν.tsum_coe
  spanning := by
    rw [ae_iff, sum_smul_apply]
    have : ∀ ω, (L ω).μ {T | ¬G.IsSpanningTree T} = 0 := fun ω => ae_iff.1 (L ω).spanning
    simp [this]

lemma pmfMix_apply {Ω : Type*} (ν : PMF Ω) (L : Ω → TreeLaw G) (A : Set (Finset E)) :
    (pmfMix ν L).μ A = Ex ν (fun ω => (L ω).μ A) := by
  show Measure.sum (fun ω => ν ω • (L ω).μ) A = _
  rw [sum_smul_apply]
  rfl

/-- Averaging a conditional bound over the configurations whose initial trees avoid the target. -/
lemma pmfMix_lower {Ω : Type*} (ν : PMF Ω) (L : Ω → TreeLaw G) (A : Set (Finset E))
    (Good : Ω → Prop) {c : ℝ} (hcond : ∀ ω, Good ω → c ≤ (L ω).μ.real A)
    (havoid : ENNReal.ofReal (998 / 1000) ≤ Ex ν (fun ω => if Good ω then 1 else 0)) :
    998 / 1000 * c ≤ (pmfMix ν L).μ.real A := by
  have hle : Ex ν (fun ω => (if Good ω then 1 else 0) * ENNReal.ofReal c) ≤ (pmfMix ν L).μ A := by
    rw [pmfMix_apply]
    refine Ex_mono _ fun ω => ?_
    split_ifs with hg
    · have := (L ω).isProb
      rw [one_mul, measure_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (hcond ω hg)
    · simp
  rw [Ex_mul_const] at hle
  have h2 : ENNReal.ofReal (998 / 1000 * c) ≤ (pmfMix ν L).μ A := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    calc ENNReal.ofReal (998 / 1000) * ENNReal.ofReal c
        ≤ Ex ν (fun ω => if Good ω then 1 else 0) * ENNReal.ofReal c := by gcongr
      _ ≤ _ := hle
  have := (pmfMix ν L).isProb
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2

variable {p : ℝ} {K : ℕ} {Γ : E → Set ℝ}

/-- **The algorithm's recursive step** with initial-tree set `T₀`: the configuration
`ω ∼ schedLaw` (priorities and representatives of (12)) gives the initial trees introduced by
`T_max` and their times; then the algorithm's step law. -/
def algOuterLaw (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hlam : 0 < G.minCut) (hpos : ∀ a, 0 < G.cap a) (T₀ : Finset E) (P : ForestKernel G p) :
    TreeLaw G :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  pmfMix (schedLaw (pr := (id : E → E)) (cap := G.cap) hpos (fun f => ⟨f, rfl⟩) 0)
    (fun ω => algLaw hK hΓ hlam (treesOf id G.cap T₀ G.minCut ω) (timesOf id G.cap K ω) P)

lemma ite_conv {Ω : Type*} (ν : PMF Ω) (Q : Ω → Prop) (d₁ d₂ : ∀ ω, Decidable (Q ω)) :
    Ex ν (fun ω => @ite _ (Q ω) (d₁ ω) (1 : ℝ≥0∞) 0) ≤
      Ex ν (fun ω => @ite _ (Q ω) (d₂ ω) (1 : ℝ≥0∞) 0) :=
  Ex_mono _ fun ω => by split_ifs <;> simp_all

/-- **Theorem 9.9 for the algorithm's step**: from a forest kernel with common guarantee `p`, the
algorithm's recursive step has common guarantee `p/1000`. -/
theorem algOuter_guarantee [Nonempty V] (hK : 1 ≤ K) (hKn : 1000 ≤ K)
    (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
    (hpos : ∀ a, 0 < G.cap a) (T₀ : Finset E) (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000) :
    HasCommonGuarantee G (algOuterLaw hK hΓ hlam hpos T₀ P) (p / 1000) := by
  let _ : MeasurableSpace E := ⊤
  have _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  have hnum := closure_numeric hp
  have hne : ∀ f : E, ∃ a, (id : E → E) a = f := fun f => ⟨f, rfl⟩
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun C hC => ?_⟩
  · have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (treesOf id G.cap T₀ G.minCut ω) B)
      (fun ω hg => alg_49 hK hKn hΓ hlam P hp hp1 hR hbudget hB
        (fun e he heB => Finset.disjoint_left.1 hg he heB))
      ((avoidB_of_eq_12 hpos hne 0 T₀ hlam B hBl).trans (ite_conv _ _ _ _)))
  · have hB' : G.capOf B ≤ 74 / 100 * G.minCut := by
      rw [show (74 : ℝ) / 100 = 37 / 50 by norm_num]; exact hB
    have hBl : ∑ b ∈ B, G.cap b ≤ G.minCut := by
      have : G.capOf B ≤ G.minCut := by nlinarith
      exact this
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (treesOf id G.cap T₀ G.minCut ω) B)
      (fun ω hg => alg_74 hK hKn hΓ hlam P hp hp1 hR hbudget hB'
        (fun e he heB => Finset.disjoint_left.1 hg he heB))
      ((avoidB_of_eq_12 hpos hne 0 T₀ hlam B hBl).trans (ite_conv _ _ _ _)))
  · refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => ∀ f ∈ treesOf id G.cap T₀ G.minCut ω, ¬G.Crosses C f)
      (fun ω hg => alg_cut hK hKn hΓ hlam P hp hp1 hR hbudget hC hg)
      ((avoidC_of_eq_12 G hpos hne 0 T₀ hlam C hC).trans (ite_conv _ _ _ _)))

end Outer

/-! ### The tower on the algorithm's law, and the main theorem -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- The forest kernel of a family: its law on the quotient by every edge set. -/
def kernelOf {p : ℝ} (prev : Family E p) {W : Type} [Fintype W] [DecidableEq W]
    {H : Multigraph W E} (hH : Good H) : ForestKernel H p where
  law F := (prev _ (H.quotient (Quotient.mk (jSetoid H F)))
    (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩))).1
  guar F := (prev _ (H.quotient (Quotient.mk (jSetoid H F)))
    (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩))).2

lemma Kof_ge (s r : ℕ) (v : ℕ → ℕ) : 1000 ≤ Kof towerC s r v := by
  unfold Kof; have := towerC_ge; nlinarith

/-- The algorithm's step at depth `r` with initial-tree set `T₀`. -/
def algStepAt (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ) (prev : Family E (targetProb r))
    {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H)
    (hlam : 0 < H.minCut) : TreeLaw H :=
  algOuterLaw (one_le_Kof s r v) (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v))
    (fun _ => grid_ok _ (one_le_Kof s r v)) hlam hH.2.1 T₀ (kernelOf prev hH)

lemma algStepAt_guarantee (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H (algStepAt T₀ s r v prev H hH hlam) (targetProb (r + 1)) := by
  have hb := step_budget.choose_spec.2 s r (v r) hrs (targetProb r) le_rfl
  have hg := algOuter_guarantee (one_le_Kof s r v) (Kof_ge s r v)
    (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v)) (fun _ => grid_ok _ (one_le_Kof s r v))
    hlam hH.2.1 T₀ (kernelOf prev hH) (targetProb_pos r).le (targetProb_le_one r)
    (one_le_Rof v hrs) (by unfold Kof Rof; exact hb)
  rw [targetProb_succ]
  exact hg

/-- **One recursive step of the algorithm on families**: the initial-tree set is drawn from the
predecessor law on the same graph, then the algorithm's step runs. -/
def stepFamAlg (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨mixLaw (prev W H hH).1 (fun T₀ => algStepAt T₀ s r v prev H hH hlam),
      mixLaw_guarantee _ _ fun T₀ => algStepAt_guarantee T₀ s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam),
      diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

/-- **The algorithm's laws by depth**: depth `0` is the literal Section 6 base; depth `r+1` is the
algorithm's step on its own cell law. -/
def lawAtAlg (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFamLit
  | r + 1, h => stepFamAlg s r v (by omega) (lawAtAlg s v r (by omega))

/-- **Theorem 10.1 on the algorithm's law.** -/
theorem theorem_10_1_alg (s : ℕ) (v : ℕ → ℕ) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hpos : ∀ e, 0 < H.cap e) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H
      (lawAtAlg s v s le_rfl W H
        ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
          Or.inr hlam⟩).1
      (targetProb s) :=
  (lawAtAlg s v s le_rfl W H _).2

/-- At depth `r+1` with `λ > 0` the law is the mixture, over the predecessor's trees `T₀`, of the
algorithm's step (cell law, events up to `T_max`, uniform index, pass forest, lift). -/
theorem lawAtAlg_succ_of_pos (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAtAlg s v (r + 1) h W H hH).1 =
      mixLaw (lawAtAlg s v r (by omega) W H hH).1
        (fun T₀ => algStepAt T₀ s r v (lawAtAlg s v r (by omega)) H hH hlam) := by
  show (stepFamAlg s r v _ (lawAtAlg s v r _) W H hH).1 = _
  unfold stepFamAlg
  simp only [hlam, ↓reduceDIte]

end Tower

section MainAlg

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]

/-- The tree law at depth `s` on the algorithm's own process law. -/
def mainLawAlg (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtAlg s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawAlg_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawAlg s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact theorem_10_1_alg s v G hpos hlam

/-- **Main correctness theorem on the algorithm's law**: with the tree law `mainLawAlg` (literal
Section 6 base; every recursive step on the algorithm's own cell law, events up to `T_max`,
initial trees drawn from the predecessor law and introduced by priority), `4000·1000^s`
independent trials, minimum of the outputs:
* always the capacity of a nontrivial cut, hence `≥ λ`;
* equal to `λ` with probability `> 5/6`;
* for any abort probability `≤ 1/6`, success `> 2/3`. -/
theorem main_correctness_alg (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawAlg s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} ∧
      ∀ abort : ℝ, abort ≤ 1 / 6 →
        2 / 3 < (trials G (mainLawAlg s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} - abort := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawAlg s v G hpos hlam) (mainLawAlg_guarantee s v G hpos hlam) hmin hlam
    (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  refine ⟨h1, h2, h5, fun abort ha => ?_⟩
  unfold trialsCount
  linarith

end MainAlg

end

end ExactMinCut.Section10.AlgStep

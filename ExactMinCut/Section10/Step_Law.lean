import Mathlib
import ExactMinCut.Section10.Step_Closure_Marked

/-!
# One recursive step as a tree law with a common guarantee

Paper reference: §9.6, Theorem 9.9 ("the recursive step maps a distribution with common guarantee
`p` to one with common guarantee `p/1000`"), and the induction of §10.

The previous files state the step as real-number success bounds. Here the step's output is built
as one probability measure on `Finset E` (a `TreeLaw G`), and the bounds become Definition 8.1's
guarantees for that measure.

**Fixed initial-tree schedule.**
* `liftAt P M h i`: the predecessor's tree law on the quotient by index `i`'s selected forest,
  lifted to `G` (`F ∪ T`, Lemma 8.5 as laws).
* `stepLaw P M hK`: the mixture over the slot history `h ~ hist (slotLawS S)` (horizon
  `(M+1)|E|`), a uniform index `i ∈ [0,K)`, and `liftAt P M h i`. It is a `TreeLaw G`.
* `stepLaw_apply`, `stepLaw_real`: its probabilities are exactly the averages
  `Ex hist (avg_i P_{law h M i}[Q(selF ∪ T)])` used by `step_closure*_cond`.
* `stepLaw_cond_cut`, `stepLaw_cond_49`, `stepLaw_cond_74`: conditional on the schedule (whose
  initial trees avoid the target), each target event has probability `≥ p/200 − p/10000`.

**Mixture over initial-tree schedules.**
* `outerLaw ν P M hK`: a law `ν` (a PMF) over outcomes `ω` choosing schedules `S ω`, each with
  its own predecessor kernel `P ω`; the output is the mixture of the `stepLaw`s. It is a
  `TreeLaw G`.
* `outerLaw_guarantee`: if, for every target, the initial trees avoid it with `ν`-probability
  `≥ .998` (this is where (12) enters), and the schedule conditions hold for every `ω`, then
  `HasCommonGuarantee G (outerLaw …) (p/1000)`.
* `step_targetProb`: along the chain, with `K = C(s+1+L_{s−r+1}(v))`, `R = L_{s−r}(v)^4` and the
  constant `C` of `step_budget`, a predecessor guarantee `p ≥ targetProb r` gives the guarantee
  `targetProb (r+1)` at the next level. This is the induction step of Theorem 10.1, for tree laws.

**What is modelled, and what is assumed.**
* The work cap (abort) is not part of the law: the law describes the uncapped procedure. In the
  paper the cap failure is subtracted from the success; here it does not arise.
* The avoidance hypothesis `havoidB`/`havoidC` is stated directly on `ν`. `avoid_of_eq_12` proves
  the `.998` bound on the priority space `jointLaw`; identifying `ν` with that space (initial
  trees as the representatives drawn under `jointLaw`) is not formalized.
* The schedule conditions (envelope, mesh, horizon, crossing-mean budget `hv`) are hypotheses for
  every `ω`; `SlotCoupling.lean` proves the envelope and mesh for the grid schedule.
* The predecessor kernels `P ω` are the induction hypothesis.
-/

namespace ExactMinCut.Section10

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Probability Real MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-! ### Generic helpers -/

lemma ofReal_avg {K : ℕ} (hK : 0 < K) (r : Fin K → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ENNReal.ofReal ((∑ i, r i) / K) = (K : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (r i) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  rw [ENNReal.ofReal_div_of_pos hKr, ENNReal.ofReal_sum_of_nonneg (fun i _ => hr i),
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

lemma Ex_mul_const {α : Type*} (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    Ex μ (fun a => f a * c) = Ex μ f * c := by
  unfold Ex
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun a => by ring

lemma measure_eq_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (A : Set α) : μ A = ENNReal.ofReal (μ.real A) :=
  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- A countable mixture of probability measures on `Finset E`, evaluated on any set. -/
lemma sum_smul_apply {ι : Type*} (w : ι → ℝ≥0∞) (μ : ι → Measure (Finset E)) (A : Set (Finset E)) :
    Measure.sum (fun i => w i • μ i) A = ∑' i, w i * μ i A := by
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top)]
  rfl

/-! ### One step for a fixed schedule -/

section Fixed

variable {G : Multigraph V E} {K : ℕ} {S : Schedule E} {p : ℝ}

/-- The predecessor's tree on the quotient by index `i`'s selected forest, lifted to `G`. -/
def liftAt (P : PredKernel G S p) (M : ℕ) (h : List ℕ) (i : ℕ) : TreeLaw G :=
  liftLaw G (cq_surj G (selF G S h M i)) (cq_fib G (selF G S h M i))
    (selF_loop G S h M i) (selF_card G S h M i) (P.law h M i)

lemma liftAt_real (P : PredKernel G S p) (M : ℕ) (h : List ℕ) (i : ℕ) (Q : Finset E → Prop) :
    (liftAt P M h i).μ.real {T | Q T} = (P.law h M i).μ.real {T | Q (selF G S h M i ∪ T)} :=
  liftLaw_real G _ _ _ _ _ Q

/-- The measure of one step: slot history, uniform index, lifted predecessor tree. -/
def stepMeasure (P : PredKernel G S p) (M : ℕ) : Measure (Finset E) :=
  Measure.sum fun h : List ℕ => hist (slotLawS S) ((M + 1) * Fintype.card E) h •
    ((K : ℝ≥0∞)⁻¹ • ∑ i : Fin K, (liftAt P M h i).μ)

lemma stepMeasure_apply (P : PredKernel G S p) (M : ℕ) (A : Set (Finset E)) :
    stepMeasure (K := K) P M A = Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
      (fun h => (K : ℝ≥0∞)⁻¹ * ∑ i : Fin K, (liftAt P M h i).μ A) := by
  unfold stepMeasure Ex
  rw [sum_smul_apply]
  refine tsum_congr fun h => ?_
  congr 1
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]

/-- **The step's output is a tree law.** -/
def stepLaw (P : PredKernel G S p) (M : ℕ) (hK : 0 < K) : TreeLaw G where
  μ := stepMeasure (K := K) P M
  isProb := by
    constructor
    rw [stepMeasure_apply]
    have h1 : ∀ h : List ℕ, (K : ℝ≥0∞)⁻¹ * ∑ i : Fin K, (liftAt P M h i).μ Set.univ = 1 := by
      intro h
      have : ∀ i : Fin K, (liftAt P M h i).μ Set.univ = 1 := fun i => by
        have := (liftAt P M h i).isProb
        exact measure_univ
      simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)
    simp only [h1]
    exact Ex_const _ 1
  spanning := by
    rw [ae_iff, stepMeasure_apply]
    have h0 : ∀ h : List ℕ, (K : ℝ≥0∞)⁻¹ * ∑ i : Fin K,
        (liftAt P M h i).μ {T | ¬G.IsSpanningTree T} = 0 := by
      intro h
      have : ∀ i : Fin K, (liftAt P M h i).μ {T | ¬G.IsSpanningTree T} = 0 :=
        fun i => ae_iff.1 (liftAt P M h i).spanning
      simp [this]
    simp only [h0]
    exact Ex_const _ 0

/-- **The step's probabilities are the averages of the closure statements.** -/
theorem stepLaw_real (P : PredKernel G S p) (M : ℕ) (hK : 0 < K) (Q : Finset E → Prop) :
    (stepLaw P M hK).μ.real {T | Q T} =
      (Ex (hist (slotLawS S) ((M + 1) * Fintype.card E)) (fun h => ENNReal.ofReal
        ((∑ i : Fin K, (P.law h M i).μ.real {T | Q (selF G S h M i ∪ T)}) / K))).toReal := by
  have key : ∀ h : List ℕ, ∀ i : Fin K, (liftAt P M h i).μ {T | Q T} =
      ENNReal.ofReal ((P.law h M i).μ.real {T | Q (selF G S h M i ∪ T)}) := by
    intro h i
    have := (liftAt P M h i).isProb
    rw [measure_eq_ofReal, liftAt_real]
  rw [measureReal_def]
  change (stepMeasure (K := K) P M {T | Q T}).toReal = _
  rw [stepMeasure_apply]
  congr 2
  funext h
  rw [ofReal_avg hK _ (fun _ => measureReal_nonneg)]
  simp only [key]

variable [Nonempty V]

/-- Conditional on the schedule: the minimum-cut target. -/
theorem stepLaw_cond_cut (hp : 0 ≤ p) (hp1 : p ≤ 1) (P : PredKernel G S p)
    {C : Finset V} (hC : G.IsMinCut C) (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB S a h ≤ 3 * K)
    {M : ℕ} (hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M)
    (hThi : S.t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000) :
    p / 200 - p / 10000 ≤
      (stepLaw (K := K) P M (by omega)).μ.real {T | (T ∩ G.boundary C).card ≤ 2} := by
  rw [stepLaw_real]
  exact step_closure_cond hp hp1 P hC htrees hKn hδ hlam hlo hhi hmesh ht0 hmono ht0small hv
    hTlo hThi hR hq hbudget

/-- Conditional on the schedule: a marked set of capacity `≤ .49λ`. -/
theorem stepLaw_cond_49 (hp : 0 ≤ p) (hp1 : p ≤ 1) (P : PredKernel G S p)
    {B : Finset E} (hBcap : ∑ b ∈ B, G.cap b ≤ 49 / 100 * G.minCut)
    (htB : ∀ b, ∀ e ∈ S.trees b, e ∉ B)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K)
    {M : ℕ} (hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M)
    (hThi : S.t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000) :
    p / 200 - p / 10000 ≤ (stepLaw (K := K) P M (by omega)).μ.real {T | Disjoint T B} := by
  rw [stepLaw_real]
  exact step_closure_49_cond hp hp1 P hBcap htB hKn hδ hlam hlo hhi hmesh ht0 hmono ht0small hv
    hTlo hThi hR hq hbudget

/-- Conditional on the schedule: a marked set of capacity `≤ .74λ`. -/
theorem stepLaw_cond_74 (hp : 0 ≤ p) (hp1 : p ≤ 1) (P : PredKernel G S p)
    {B : Finset E} (hBcap : ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut)
    (htB : ∀ b, ∀ e ∈ S.trees b, e ∉ B)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K)
    {M : ℕ} (hTlo : 2002 / 1000 * K / G.minCut ≤ S.t M)
    (hThi : S.t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000) :
    p / 200 - p / 10000 ≤ (stepLaw (K := K) P M (by omega)).μ.real {T | (T ∩ B).card ≤ 1} := by
  rw [stepLaw_real]
  exact step_closure_74_cond hp hp1 P hBcap htB hKn hδ hlam hlo hhi hmesh ht0 hmono ht0small hv
    hTlo hThi hR hq hbudget

end Fixed

/-! ### The mixture over initial-tree schedules -/

section Outer

variable {G : Multigraph V E} {K : ℕ} {Ω : Type*} {S : Ω → Schedule E} {p : ℝ}

/-- The schedule's initial trees avoid the edge set `B`. -/
def TreesAvoid (S : Schedule E) (B : Finset E) : Prop := ∀ b, ∀ e ∈ S.trees b, e ∉ B

/-- The schedule's initial trees do not cross `C`. -/
def TreesNoCross (G : Multigraph V E) (S : Schedule E) (C : Finset V) : Prop :=
  ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e

/-- The measure of the whole step: a schedule `ω ~ ν`, then the step for that schedule. -/
def outerMeasure (ν : PMF Ω) (P : ∀ ω, PredKernel G (S ω) p) (M : ℕ) (hK : 0 < K) :
    Measure (Finset E) :=
  Measure.sum fun ω => ν ω • (stepLaw (K := K) (P ω) M hK).μ

lemma outerMeasure_apply (ν : PMF Ω) (P : ∀ ω, PredKernel G (S ω) p) (M : ℕ) (hK : 0 < K)
    (A : Set (Finset E)) :
    outerMeasure ν P M hK A = Ex ν (fun ω => (stepLaw (K := K) (P ω) M hK).μ A) := by
  unfold outerMeasure Ex
  rw [sum_smul_apply]

/-- **The whole step's output is a tree law.** -/
def outerLaw (ν : PMF Ω) (P : ∀ ω, PredKernel G (S ω) p) (M : ℕ) (hK : 0 < K) : TreeLaw G where
  μ := outerMeasure ν P M hK
  isProb := by
    constructor
    rw [outerMeasure_apply]
    have : ∀ ω, (stepLaw (K := K) (P ω) M hK).μ Set.univ = 1 := fun ω => by
      have := (stepLaw (K := K) (P ω) M hK).isProb
      exact measure_univ
    simp only [this]
    exact Ex_const _ 1
  spanning := by
    rw [ae_iff, outerMeasure_apply]
    have : ∀ ω, (stepLaw (K := K) (P ω) M hK).μ {T | ¬G.IsSpanningTree T} = 0 :=
      fun ω => ae_iff.1 (stepLaw (K := K) (P ω) M hK).spanning
    simp only [this]
    exact Ex_const _ 0

/-- Averaging a conditional bound over the schedules that avoid the target. -/
lemma outer_lower (ν : PMF Ω) (P : ∀ ω, PredKernel G (S ω) p) (M : ℕ) (hK : 0 < K)
    (A : Set (Finset E)) (Good : Ω → Prop) {c : ℝ}
    (hcond : ∀ ω, Good ω → c ≤ (stepLaw (K := K) (P ω) M hK).μ.real A)
    (havoid : ENNReal.ofReal (998 / 1000) ≤ Ex ν (fun ω => if Good ω then 1 else 0)) :
    998 / 1000 * c ≤ (outerLaw ν P M hK).μ.real A := by
  have hle : Ex ν (fun ω => (if Good ω then 1 else 0) * ENNReal.ofReal c) ≤
      outerMeasure ν P M hK A := by
    rw [outerMeasure_apply]
    refine Ex_mono _ fun ω => ?_
    split_ifs with hg
    · have := (stepLaw (K := K) (P ω) M hK).isProb
      rw [one_mul, measure_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (hcond ω hg)
    · simp
  rw [Ex_mul_const] at hle
  have h2 : ENNReal.ofReal (998 / 1000 * c) ≤ outerMeasure ν P M hK A := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    calc ENNReal.ofReal (998 / 1000) * ENNReal.ofReal c
        ≤ Ex ν (fun ω => if Good ω then 1 else 0) * ENNReal.ofReal c := by gcongr
      _ ≤ _ := hle
  have := (outerLaw ν P M hK).isProb
  change 998 / 1000 * c ≤ (outerMeasure ν P M hK A).toReal
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (outerLaw ν P M hK).μ A)).1 h2

lemma closure_numeric {p : ℝ} (hp : 0 ≤ p) : p / 1000 ≤ 998 / 1000 * (p / 200 - p / 10000) := by
  nlinarith

variable [Nonempty V]

/-- **One recursive step as a tree law (Theorem 9.9).** Suppose every schedule `ω` meets the
schedule conditions and carries a predecessor kernel with common guarantee `p`, and that for every
target the initial trees avoid it with `ν`-probability `≥ .998`. Then the output law of the step
has common guarantee `p/1000`. -/
theorem outerLaw_guarantee (hp : 0 ≤ p) (hp1 : p ≤ 1) (ν : PMF Ω) (P : ∀ ω, PredKernel G (S ω) p)
    (hKn : 1000 ≤ K) {δ : ℝ} (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hlo : ∀ ω a j, (1 - δ) * G.cap a * (S ω).t j ≤ cumMean (S ω) a (j + 1))
    (hhi : ∀ ω a j, cumMean (S ω) a (j + 1) ≤ G.cap a * (S ω).t j)
    (hmesh : ∀ ω j, (S ω).t (j + 1) - (S ω).t j ≤ δ * (S ω).t (j + 1))
    (ht0 : ∀ ω, 0 ≤ (S ω).t 0)
    (hmono : ∀ ω j, (S ω).t j ≤ (S ω).t (j + 1))
    (ht0small : ∀ ω, G.minCut * (S ω).t 0 ≤ 1 / 1000)
    {M : ℕ} (hTlo : ∀ ω, 2002 / 1000 * K / G.minCut ≤ (S ω).t M)
    (hThi : ∀ ω, (S ω).t M ≤ 2004 / 1000 * K / G.minCut)
    {qc R : ℝ} (hR : 1 ≤ R) (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    (hvB : ∀ ω (B : Finset E), G.capOf B ≤ 74 / 100 * G.minCut →
      ∀ h, ∑ b ∈ B, cumB (S ω) b h ≤ 3 * K)
    (hvC : ∀ ω (C : Finset V), G.IsMinCut C →
      ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB (S ω) a h ≤ 3 * K)
    (havoidB : ∀ B : Finset E, G.capOf B ≤ 74 / 100 * G.minCut →
      ENNReal.ofReal (998 / 1000) ≤ Ex ν (fun ω => if TreesAvoid (S ω) B then 1 else 0))
    (havoidC : ∀ C : Finset V, G.IsMinCut C →
      ENNReal.ofReal (998 / 1000) ≤ Ex ν (fun ω => if TreesNoCross G (S ω) C then 1 else 0)) :
    HasCommonGuarantee G (outerLaw (K := K) ν P M (by omega)) (p / 1000) := by
  have hnum := closure_numeric hp
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun C hC => ?_⟩
  · have hB74 : G.capOf B ≤ 74 / 100 * G.minCut := by nlinarith
    refine hnum.trans (outer_lower ν P M _ _ (fun ω => TreesAvoid (S ω) B)
      (fun ω hg => ?_) (havoidB B hB74))
    exact stepLaw_cond_49 hp hp1 (P ω) hB hg hKn hδ hlam (hlo ω) (hhi ω) (hmesh ω) (ht0 ω)
      (hmono ω) (ht0small ω) (hvB ω B hB74) (hTlo ω) (hThi ω) hR hq hbudget
  · replace hB : G.capOf B ≤ 74 / 100 * G.minCut := by
      rw [show (74 : ℝ) / 100 = 37 / 50 by norm_num]; exact hB
    refine hnum.trans (outer_lower ν P M _ _ (fun ω => TreesAvoid (S ω) B)
      (fun ω hg => ?_) (havoidB B hB))
    exact stepLaw_cond_74 hp hp1 (P ω) hB hg hKn hδ hlam (hlo ω) (hhi ω) (hmesh ω) (ht0 ω)
      (hmono ω) (ht0small ω) (hvB ω B hB) (hTlo ω) (hThi ω) hR hq hbudget
  · refine hnum.trans (outer_lower ν P M _ _ (fun ω => TreesNoCross G (S ω) C)
      (fun ω hg => ?_) (havoidC C hC))
    exact stepLaw_cond_cut hp hp1 (P ω) hC hg hKn hδ hlam (hlo ω) (hhi ω) (hmesh ω) (ht0 ω)
      (hmono ω) (ht0small ω) (hvC ω C hC) (hTlo ω) (hThi ω) hR hq hbudget

/-- **The induction step of Theorem 10.1, for tree laws.** With the constant `C` of
`step_budget`, at depth `r < s` with `K = C(s+1+L_{s−r+1}(v))` and `R = L_{s−r}(v)^4`: a
predecessor guarantee `p ≥ targetProb r` gives the next level the guarantee `targetProb (r+1)`. -/
theorem step_targetProb :
    ∃ Cst : ℕ, 1000 ≤ Cst ∧ ∀ (s r v : ℕ), r < s →
      ∀ (ν : PMF Ω) (p : ℝ) (P : ∀ ω, PredKernel G (S ω) p), targetProb r ≤ p → p ≤ 1 →
      ∀ (δ : ℝ), δ = 1 / (1024 * (Cst * (s + 1 + iterLog (s - r + 1) v) : ℕ) + 1) →
      0 < G.minCut →
      ∀ (K : ℕ), K = Cst * (s + 1 + iterLog (s - r + 1) v) → ∀ (hK : 0 < K) (M : ℕ) (qc : ℝ),
      (1 : ℝ) ≤ (iterLog (s - r) v : ℝ) ^ 4 →
      (Fintype.card V : ℝ) / (2 * (iterLog (s - r) v : ℝ) ^ 4) ≤ qc →
      (∀ ω a j, (1 - δ) * G.cap a * (S ω).t j ≤ cumMean (S ω) a (j + 1)) →
      (∀ ω a j, cumMean (S ω) a (j + 1) ≤ G.cap a * (S ω).t j) →
      (∀ ω j, (S ω).t (j + 1) - (S ω).t j ≤ δ * (S ω).t (j + 1)) →
      (∀ ω, 0 ≤ (S ω).t 0) →
      (∀ ω j, (S ω).t j ≤ (S ω).t (j + 1)) →
      (∀ ω, G.minCut * (S ω).t 0 ≤ 1 / 1000) →
      (∀ ω, 2002 / 1000 * K / G.minCut ≤ (S ω).t M) →
      (∀ ω, (S ω).t M ≤ 2004 / 1000 * K / G.minCut) →
      (∀ ω (B : Finset E), G.capOf B ≤ 74 / 100 * G.minCut →
        ∀ h, ∑ b ∈ B, cumB (S ω) b h ≤ 3 * K) →
      (∀ ω (C : Finset V), G.IsMinCut C →
        ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB (S ω) a h ≤ 3 * K) →
      (∀ B : Finset E, G.capOf B ≤ 74 / 100 * G.minCut →
        ENNReal.ofReal (998 / 1000) ≤ Ex ν (fun ω => if TreesAvoid (S ω) B then 1 else 0)) →
      (∀ C : Finset V, G.IsMinCut C →
        ENNReal.ofReal (998 / 1000) ≤ Ex ν (fun ω => if TreesNoCross G (S ω) C then 1 else 0)) →
      HasCommonGuarantee G (outerLaw ν P M hK) (targetProb (r + 1)) := by
  obtain ⟨Cst, hC, hb⟩ := step_budget
  refine ⟨Cst, hC, fun s r v hrs ν p P hpr hp1 δ hδ hlam K hKdef hK M qc hR hq hlo hhi hmesh ht0
    hmono ht0small hTlo hThi hvB hvC havB havC => ?_⟩
  have hp : 0 ≤ p := (targetProb_pos r).le.trans hpr
  subst hKdef
  have hKn : 1000 ≤ Cst * (s + 1 + iterLog (s - r + 1) v) := by nlinarith
  have hg := outerLaw_guarantee (S := S) (K := Cst * (s + 1 + iterLog (s - r + 1) v)) hp hp1 ν P hKn hδ hlam hlo hhi hmesh ht0 hmono ht0small
    hTlo hThi hR hq (hb s r v hrs p hpr) hvB hvC havB havC
  refine hg.mono ?_ ?_ ?_ <;>
  · have : targetProb (r + 1) = targetProb r / 1000 := by
      unfold targetProb; rw [pow_succ]; ring
    rw [this]
    linarith

end Outer

end

end ExactMinCut.Section10

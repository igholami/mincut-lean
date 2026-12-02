import Mathlib
import ExactMinCut.Section10.Theorem_10_1
import ExactMinCut.Section09.SlotCoupling

/-!
# Step data from the algorithm's grid schedule

Paper reference: §8.2 (rounded grids, horizon `T_max`), §9 (the slot schedule and its hypotheses),
§10 (the parameters `K`, `t₀`).

`Theorem_10_1.lean` takes a `StepData` record: the schedule law, the envelope (13), the mesh, the
small first batch, the horizon window `t_M ∈ [2.002K/λ, 2.004K/λ]`, the crossing-mean budgets and the
avoidance bounds. Here every field except the avoidance bounds is **derived** from the algorithm's
rounded grids (`gridSchedule` of `Section09/SlotCoupling.lean`):

* `truncS S M` freezes a schedule after batch `M` (time constant, no further means or trees). It
  keeps the envelope, mesh and monotonicity (`truncS_hlo`, `truncS_hhi`, `truncS_hmesh`,
  `truncS_mono`).
* `exists_window` / `horizonIdx_spec`: with mesh `1/(1024K+1)`, `K ≥ 1`, `λt₀ ≤ 1/1000` and unbounded
  batch times, the first batch time `≥ 2.002K/λ` is `≤ 2.004K/λ`.
* `cumB_le_cumMean`: an edge's accumulated mean along any history is at most its cumulative mean
  over that many batches (each batch has one slot per edge). Hence, for the frozen schedule,
  `∑_{a∈A} μ_a(h) ≤ c(A)·t_M` for every history (`sum_cumB_trunc_le`), which gives the budgets
  `≤ 2.004K ≤ 3K` for a minimum cut and `≤ .74·2.004K ≤ 3K` for a marked set of capacity `≤ .74λ`.
* `stepData_of_grid` assembles a `StepData`.

**Hypotheses that remain** (genuinely outside the grid construction):
* the schedule randomness is a PMF `ν` on a finite type `Ω` carrying the initial trees `Tr ω` and
  their insertion times `τ ω` (finiteness gives one common horizon index);
* avoidance `≥ .998`: `P_ν[Tr ω ∩ B = ∅]` for marked sets and `P_ν[Tr ω crosses no edge of δC]` for
  minimum cuts. (12) proves this for `jointLaw` (`avoid_of_eq_12`); identifying `ν` with that law is
  not formalized;
* the parameters: `λ > 0`, `K ≥ 1`, `R ≥ 1`, `0 < t₀`, `λt₀ ≤ 1/1000`, and grids of relative mesh
  `1/(1024K+1)` (the §8.2 grids with `D = 1024K`, `isGrid_gridSet`).

**Modelling note.** The schedule is frozen after the horizon batch: tree insertions and cells after
`t_M` are dropped. The slot statements only inspect the process up to batch `M`.
-/

namespace ExactMinCut.Section10

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09 ExactMinCut.Probability
open scoped NNReal ENNReal

noncomputable section

section Trunc

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

/-- Freeze a schedule after batch `M`. -/
def truncS (S : Schedule E) (M : ℕ) : Schedule E :=
  ⟨fun j => S.t (min j M), fun j => if j ≤ M then S.trees j else [],
    fun j a => if j ≤ M then S.mean j a else 0⟩

lemma truncS_t (S : Schedule E) (M j : ℕ) : (truncS S M).t j = S.t (min j M) := rfl

lemma cumMean_truncS (S : Schedule E) (M : ℕ) (a : E) (n : ℕ) :
    cumMean (truncS S M) a n = cumMean S a (min n (M + 1)) := by
  induction n with
  | zero => simp [cumMean]
  | succ n ih =>
    rw [cumMean_succ', ih]
    by_cases hn : n ≤ M
    · rw [min_eq_left (by omega : n ≤ M + 1), min_eq_left (by omega : n + 1 ≤ M + 1),
        cumMean_succ']
      simp [truncS, hn]
    · rw [min_eq_right (by omega : M + 1 ≤ n), min_eq_right (by omega : M + 1 ≤ n + 1)]
      simp [truncS, hn]

lemma cumMean_mono (S : Schedule E) (a : E) {m n : ℕ} (h : m ≤ n) :
    cumMean S a m ≤ cumMean S a n :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [mem_range] at hx ⊢; omega)
    (fun _ _ _ => NNReal.coe_nonneg _)

lemma truncS_hlo (S : Schedule E) (M : ℕ) {δ : ℝ} (cap : E → ℝ)
    (hlo : ∀ a j, (1 - δ) * cap a * S.t j ≤ cumMean S a (j + 1)) (a : E) (j : ℕ) :
    (1 - δ) * cap a * (truncS S M).t j ≤ cumMean (truncS S M) a (j + 1) := by
  rw [cumMean_truncS, truncS_t, show min (j + 1) (M + 1) = min j M + 1 by omega]
  exact hlo a _

lemma truncS_hhi (S : Schedule E) (M : ℕ) (cap : E → ℝ)
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ cap a * S.t j) (a : E) (j : ℕ) :
    cumMean (truncS S M) a (j + 1) ≤ cap a * (truncS S M).t j := by
  rw [cumMean_truncS, truncS_t, show min (j + 1) (M + 1) = min j M + 1 by omega]
  exact hhi a _

lemma truncS_hmesh (S : Schedule E) (M : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (ht : ∀ j, 0 ≤ S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (j : ℕ) :
    (truncS S M).t (j + 1) - (truncS S M).t j ≤ δ * (truncS S M).t (j + 1) := by
  rw [truncS_t, truncS_t]
  by_cases hj : j < M
  · rw [min_eq_left (by omega : j + 1 ≤ M), min_eq_left hj.le]
    exact hmesh j
  · rw [min_eq_right (by omega : M ≤ j + 1), min_eq_right (by omega : M ≤ j), sub_self]
    exact mul_nonneg hδ (ht M)

lemma truncS_mono (S : Schedule E) (M : ℕ) (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (j : ℕ) :
    (truncS S M).t j ≤ (truncS S M).t (j + 1) := by
  rw [truncS_t, truncS_t]
  exact (monotone_nat_of_le_succ hmono) (by omega)

lemma truncS_t_of_le (S : Schedule E) {M N : ℕ} (h : M ≤ N) : (truncS S M).t N = S.t M := by
  rw [truncS_t, min_eq_right h]

lemma mem_truncS_trees (S : Schedule E) (M j : ℕ) {e : E} (he : e ∈ (truncS S M).trees j) :
    e ∈ S.trees j := by
  simp only [truncS] at he
  split_ifs at he
  · exact he
  · simp at he

/-! ### Accumulated means along a history -/

lemma cumB_eq (S : Schedule E) (b : E) (h : List ℕ) :
    cumB S b h = ∑ k ∈ (range h.length).filter (fun k => slotEdge (E := E) k = b),
      (S.mean (slotBatch (E := E) k) b : ℝ) := by
  induction h using List.reverseRecOn with
  | nil => simp [cumB, Acc_nil]
  | append_singleton h x ih =>
    simp only [cumB] at ih ⊢
    rw [Acc_snoc, ih, List.length_append, List.length_singleton, range_add_one, filter_insert]
    split_ifs with hb
    · rw [sum_insert (by simp), hb, add_comm]
    · simp

/-- An edge's accumulated mean along a history of length `ℓ` is at most its cumulative mean over
the first `ℓ` batches: its slots lie in distinct batches, each below `ℓ`. -/
lemma cumB_le_cumMean (S : Schedule E) (b : E) (h : List ℕ) :
    cumB S b h ≤ cumMean S b h.length := by
  rw [cumB_eq]
  unfold cumMean
  set F := (range h.length).filter (fun k => slotEdge (E := E) k = b)
  have hinj : Set.InjOn (slotBatch (E := E)) (F : Set ℕ) := by
    intro k hk k' hk' hkk
    simp only [F, coe_filter, mem_range, Set.mem_ofPred_eq] at hk hk'
    have h1 : k % Fintype.card E = k' % Fintype.card E := by
      have h2 := hk.2.trans hk'.2.symm
      unfold slotEdge at h2
      have h3 := (Fintype.equivFin E).symm.injective h2
      simpa using congrArg Fin.val h3
    unfold slotBatch at hkk
    rw [← Nat.div_add_mod k (Fintype.card E), ← Nat.div_add_mod k' (Fintype.card E), hkk, h1]
  rw [← sum_image (f := fun j => (S.mean j b : ℝ)) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [F, mem_image, mem_filter, mem_range] at hj ⊢
    obtain ⟨k, ⟨hk, -⟩, rfl⟩ := hj
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hk
  · intros; exact NNReal.coe_nonneg _

/-- **Budget for a frozen schedule.** For every history, `∑_{a∈A} μ_a(h) ≤ c(A)·t_M`. -/
lemma sum_cumB_trunc_le (S : Schedule E) (M : ℕ) (cap : E → ℝ)
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ cap a * S.t j) (A : Finset E) (h : List ℕ) :
    ∑ a ∈ A, cumB (truncS S M) a h ≤ (∑ a ∈ A, cap a) * S.t M := by
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  calc cumB (truncS S M) a h ≤ cumMean (truncS S M) a h.length := cumB_le_cumMean _ _ _
    _ = cumMean S a (min h.length (M + 1)) := cumMean_truncS _ _ _ _
    _ ≤ cumMean S a (M + 1) := cumMean_mono _ _ (min_le_right _ _)
    _ ≤ cap a * S.t M := hhi a M

/-! ### The horizon window -/

/-- The horizon index: the first batch time `≥ 2.002K/λ`. -/
def horizonIdx (S : Schedule E) (K : ℕ) (lam : ℝ) : ℕ :=
  if h : ∃ j, 2002 / 1000 * (K : ℝ) / lam ≤ S.t j then Nat.find h else 0

/-- **The horizon window.** With relative mesh `1/(1024K+1)`, `K ≥ 1`, `λt₀ ≤ 1/1000` and unbounded
batch times, `t_M ∈ [2.002K/λ, 2.004K/λ]` for `M = horizonIdx`. -/
theorem horizonIdx_spec (S : Schedule E) {K : ℕ} (hK : 1 ≤ K) {lam : ℝ} (hlam : 0 < lam)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ 1 / (1024 * (K : ℝ) + 1) * S.t (j + 1))
    (ht0 : lam * S.t 0 ≤ 1 / 1000) (hunb : ∀ y, ∃ j, y < S.t j) :
    2002 / 1000 * (K : ℝ) / lam ≤ S.t (horizonIdx S K lam) ∧
      S.t (horizonIdx S K lam) ≤ 2004 / 1000 * (K : ℝ) / lam := by
  set X := 2002 / 1000 * (K : ℝ) / lam with hXdef
  have hex : ∃ j, X ≤ S.t j := by obtain ⟨j, hj⟩ := hunb X; exact ⟨j, hj.le⟩
  have hM : horizonIdx S K lam = Nat.find hex := by
    unfold horizonIdx; exact dif_pos' hex
  rw [hM]
  refine ⟨Nat.find_spec hex, ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hX : lam * X = 2002 / 1000 * K := by rw [hXdef]; field_simp
  have h0 : Nat.find hex ≠ 0 := by
    intro h0
    have h1 := Nat.find_spec hex
    rw [h0] at h1
    have : lam * X ≤ lam * S.t 0 := mul_le_mul_of_nonneg_left h1 hlam.le
    linarith
  obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hlt : S.t M' < X := not_le.1 (Nat.find_min hex (by omega))
  have hm := hmesh M'
  rw [show M' + 1 = Nat.find hex by omega] at hm
  set T := S.t (Nat.find hex)
  set δ := 1 / (1024 * (K : ℝ) + 1) with hδdef
  have hpos : (0 : ℝ) < 1024 * K + 1 := by positivity
  have hδ2 : δ * 2004 ≤ 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ hpos]; nlinarith
  have hδ1 : δ < 1 := by
    rw [hδdef, div_lt_one hpos]; nlinarith
  by_contra hcon
  push Not at hcon
  have hKl : 0 < (K : ℝ) / lam := by positivity
  have hY : X ≤ (1 - δ) * (2004 / 1000 * K / lam) := by
    rw [hXdef, ← sub_nonneg]
    have : (1 - δ) * (2004 / 1000 * K / lam) - 2002 / 1000 * K / lam =
        ((K : ℝ) / lam) * (2 / 1000 - δ * 2004 / 1000) := by ring
    rw [this]
    exact mul_nonneg hKl.le (by linarith)
  have h2 : (1 - δ) * (2004 / 1000 * K / lam) < (1 - δ) * T :=
    mul_lt_mul_of_pos_left hcon (by linarith)
  linarith

end Trunc

/-! ### The step data of the grid schedule -/

section Grid

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- The step's schedule: the grid schedule, frozen at its horizon index. -/
def gridStepS (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (t₀ : ℝ) (cap : E → ℝ) (K : ℕ)
    (lam : ℝ) : Schedule E :=
  truncS (gridSchedule Γ Tr τ t₀ cap) (horizonIdx (gridSchedule Γ Tr τ t₀ cap) K lam)

lemma mesh_lt_one {K : ℕ} (hK : 1 ≤ K) : 1 / (1024 * (K : ℝ) + 1) < 1 := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [div_lt_one (by positivity)]; linarith

lemma grid_window {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {t₀ : ℝ} {cap : E → ℝ} {K : ℕ}
    {lam : ℝ} (hK : 1 ≤ K) (hlam : 0 < lam) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (ht₀ : 0 < t₀) (ht0small : lam * t₀ ≤ 1 / 1000) :
    2002 / 1000 * (K : ℝ) / lam ≤
        (gridSchedule Γ Tr τ t₀ cap).t (horizonIdx (gridSchedule Γ Tr τ t₀ cap) K lam) ∧
      (gridSchedule Γ Tr τ t₀ cap).t (horizonIdx (gridSchedule Γ Tr τ t₀ cap) K lam) ≤
        2004 / 1000 * (K : ℝ) / lam :=
  horizonIdx_spec _ hK hlam (gridSchedule_hmesh hΓ (mesh_lt_one hK) ht₀) ht0small
    (fun y => batchT_unbounded hΓ (mesh_lt_one hK) ht₀ y)

/-- **Step data from the grids.** All fields of `StepData` except avoidance are derived from the
rounded grids; avoidance is assumed for the random initial trees `Tr ω`. -/
def stepData_of_grid (G : Multigraph V E) (K : ℕ) (R : ℝ) {Ω : Type} [Fintype Ω] (ν : PMF Ω)
    (Γ : E → Set ℝ) (Tr : Ω → Finset E) (τ : Ω → E → ℝ) (t₀ : ℝ)
    (hlam : 0 < G.minCut) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (ht₀ : 0 < t₀)
    (ht0small : G.minCut * t₀ ≤ 1 / 1000)
    (havoidB : ∀ B : Finset E, G.capOf B ≤ 74 / 100 * G.minCut →
      ENNReal.ofReal (998 / 1000) ≤ Ex ν (fun ω => if Disjoint (Tr ω) B then 1 else 0))
    (havoidC : ∀ C : Finset V, G.IsMinCut C →
      ENNReal.ofReal (998 / 1000) ≤ Ex ν (fun ω => if ∀ f ∈ Tr ω, ¬G.Crosses C f then 1 else 0)) :
    StepData G K R where
  Ω := Ω
  ν := ν
  S := fun ω => gridStepS Γ (Tr ω) (τ ω) t₀ G.cap K G.minCut
  M := univ.sup fun ω => horizonIdx (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap) K G.minCut
  qc := (Fintype.card V : ℝ) / (2 * R)
  hlam := hlam
  hR := hR
  hq := le_rfl
  hlo := fun ω a j => truncS_hlo _ _ _
    (fun a j => gridSchedule_hlo hΓ (mesh_lt_one hK) ht₀ G.cap_nonneg a j) a j
  hhi := fun ω a j => truncS_hhi _ _ _
    (fun a j => gridSchedule_hhi hΓ (mesh_lt_one hK) ht₀ G.cap_nonneg a j) a j
  hmesh := fun ω j => truncS_hmesh _ _ (by positivity)
    (fun j => (batchT_pos hΓ (mesh_lt_one hK) ht₀ j).le)
    (gridSchedule_hmesh hΓ (mesh_lt_one hK) ht₀) j
  ht0 := fun ω => by
    simp only [gridStepS, truncS_t, Nat.zero_min, gridSchedule_t0]; exact ht₀.le
  hmono := fun ω j => truncS_mono _ _ (gridSchedule_mono hΓ (mesh_lt_one hK) ht₀) j
  ht0small := fun ω => by
    simp only [gridStepS, truncS_t, Nat.zero_min, gridSchedule_t0]; exact ht0small
  hTlo := fun ω => by
    simp only [gridStepS]
    rw [truncS_t_of_le _ (le_sup (f := fun ω => horizonIdx (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap)
      K G.minCut) (mem_univ ω))]
    exact (grid_window hK hlam hΓ ht₀ ht0small).1
  hThi := fun ω => by
    simp only [gridStepS]
    rw [truncS_t_of_le _ (le_sup (f := fun ω => horizonIdx (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap)
      K G.minCut) (mem_univ ω))]
    exact (grid_window hK hlam hΓ ht₀ ht0small).2
  hvB := fun ω B hB h => by
    have hw := grid_window (Tr := Tr ω) (τ := τ ω) (cap := G.cap) hK hlam hΓ ht₀ ht0small
    set T := (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap).t
      (horizonIdx (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap) K G.minCut)
    have hT0 : 0 ≤ T := (batchT_pos hΓ (mesh_lt_one hK) ht₀ _).le
    have h1 := sum_cumB_trunc_le (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap)
      (horizonIdx (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap) K G.minCut) G.cap
      (fun a j => gridSchedule_hhi hΓ (mesh_lt_one hK) ht₀ G.cap_nonneg a j) B h
    have h2 : (∑ a ∈ B, G.cap a) * T ≤ 74 / 100 * G.minCut * T :=
      mul_le_mul_of_nonneg_right hB hT0
    have h3 : G.minCut * T ≤ 2004 / 1000 * K := by
      have := (le_div_iff₀ hlam).1 hw.2
      linarith
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    show ∑ a ∈ B, cumB (gridStepS Γ (Tr ω) (τ ω) t₀ G.cap K G.minCut) a h ≤ 3 * K
    unfold gridStepS
    nlinarith
  hvC := fun ω C hC h => by
    have hw := grid_window (Tr := Tr ω) (τ := τ ω) (cap := G.cap) hK hlam hΓ ht₀ ht0small
    set T := (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap).t
      (horizonIdx (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap) K G.minCut)
    have h1 := sum_cumB_trunc_le (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap)
      (horizonIdx (gridSchedule Γ (Tr ω) (τ ω) t₀ G.cap) K G.minCut) G.cap
      (fun a j => gridSchedule_hhi hΓ (mesh_lt_one hK) ht₀ G.cap_nonneg a j)
      (univ.filter (G.Crosses C)) h
    have hcut : ∑ a ∈ univ.filter (G.Crosses C), G.cap a = G.minCut := hC.2
    rw [hcut] at h1
    have h3 : G.minCut * T ≤ 2004 / 1000 * K := by
      have := (le_div_iff₀ hlam).1 hw.2
      linarith
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    show ∑ a ∈ univ.filter (G.Crosses C),
      cumB (gridStepS Γ (Tr ω) (τ ω) t₀ G.cap K G.minCut) a h ≤ 3 * K
    unfold gridStepS
    linarith
  havoidB := fun B hB => (havoidB B hB).trans (Ex_mono ν fun ω => by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      intro j e he heB
      exact Finset.disjoint_left.1 h1 (by
        have := mem_truncS_trees _ _ _ he
        simp only [gridSchedule, gridTrees] at this
        cases j <;> simp_all) heB
    · exact zero_le
    · exact le_rfl)
  havoidC := fun C hC => (havoidC C hC).trans (Ex_mono ν fun ω => by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      intro j e he
      apply h1 e
      have := mem_truncS_trees _ _ _ he
      simp only [gridSchedule, gridTrees] at this
      cases j <;> simp_all
    · exact zero_le
    · exact le_rfl)

end Grid

end

end ExactMinCut.Section10

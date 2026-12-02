import Mathlib
import ExactMinCut.MainTheoremStop

/-!
# The faithful main theorem with a `λ`-free selection rule

Paper reference: §8.3–§8.4 (Algorithm 2, step 4), §9, §10.

`MainTheoremStop.lean` formalizes the paper's selection rule (the first complete event time at
which the last partition meets the component bound) but caps the search at the analysis time
`x = T_max = 2.004K/λ`: if no event time `≤ x` meets the bound, `selListL` returns the list through
`x`. That cap uses `λ`, which the algorithm does not know.

This file removes the cap.

* `selListAll lst G K qc Γ Tr τ c`: the empty prefix if the empty state meets the bound; otherwise
  the events through the first event time meeting the bound, searched over the horizons
  `1, 2, 3, …` (any horizon past the first meeting time gives the same answer,
  `selListAll_eq_selListL`); the empty list if no event time ever meets the bound. No `λ` and no
  analysis parameter enters.
* `selListAll_eq_selListL`: whenever the bound is met by time `x` (or by the empty state), the
  uncapped selection equals the capped one `selListL … x`, for every `x`.
* `aem_selListAll`: every function of the uncapped selection is a.e.-measurable (it is a countable
  combination of functions of the cells up to `n + 1`).
* The step law `algStepLawSA` uses `selListAll`; its guarantee is derived from the capped analysis
  at `x = T_max` (the selections agree off the event "no meeting by `T_max`"), plus a bound on that
  event: by the slot model's stopping estimate (`meet_good_slotS`, from `stop_bound` and the budget)
  and the transfer `transfer_sel`, the algorithm meets the bound by `T_max` with probability at least
  `1 − p/10000`. The per-target lower bound becomes `p/200 − 2p/10000`, still `≥ p/1000` after the
  `.998` avoidance factor.
* The tower `lawAtStopExact` and the main theorems `main_faithful_stop_exact_all`,
  `main_faithful_stop_exact_whp`, `main_faithful_stop_exact_depth`, `main_faithful_stop_exact_id`.
  As before, the sole remaining hypothesis is the expected-work bound.
-/

namespace ExactMinCut.StopExact

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section09.AllCells ExactMinCut.Section09.TieBreak ExactMinCut.Probability
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStep ExactMinCut.Section10.AlgStepFinal
  ExactMinCut.TieMain ExactMinCut.StopMain Real
open scoped ENNReal NNReal

noncomputable section

/-! ### Event times and meeting times across horizons -/

section Horizons

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ}

lemma occSet_mono {c : E × ℝ → ℕ} {x y : ℝ} (hxy : x ≤ y) : occSet Γ c x ⊆ occSet Γ c y := by
  rintro p ⟨hpx, h⟩
  exact ⟨hpx.trans hxy, h⟩

/-- Finite occupied sets at the integer horizons give finite occupied sets at every horizon. -/
lemma occSet_finite_of_nat {c : E × ℝ → ℕ} (hf : ∀ n : ℕ, (occSet Γ c ((n : ℝ) + 1)).Finite)
    (y : ℝ) : (occSet Γ c y).Finite := by
  refine (hf ⌈y⌉₊).subset (occSet_mono ?_)
  have := Nat.le_ceil y
  linarith

/-- The event times up to `x` are those up to `X ≥ x` that are `≤ x`. -/
lemma times_filter {c : E × ℝ → ℕ} {x X : ℝ} (hX : (occSet Γ c X).Finite) (hxX : x ≤ X) :
    times Γ Tr τ c x = (times Γ Tr τ c X).filter (· ≤ x) := by
  have hx : (occSet Γ c x).Finite := hX.subset (occSet_mono hxX)
  ext p
  rw [Finset.mem_filter, mem_times hx, mem_times hX]
  simp only [occSet, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨f, hf, hfx, rfl⟩ | ⟨hpx, h⟩)
    · exact ⟨Or.inl ⟨f, hf, hfx.trans hxX, rfl⟩, hfx⟩
    · exact ⟨Or.inr ⟨hpx.trans hxX, h⟩, hpx⟩
  · rintro ⟨(⟨f, hf, -, rfl⟩ | ⟨-, h⟩), hpx⟩
    · exact Or.inl ⟨f, hf, hpx, rfl⟩
    · exact Or.inr ⟨hpx, h⟩

/-- The meeting times up to `x` are those up to `X ≥ x` that are `≤ x`. -/
lemma meetT_filter (G : Multigraph V E) (K : ℕ) (qc : ℝ) {c : E × ℝ → ℕ} {x X : ℝ}
    (hX : (occSet Γ c X).Finite) (hxX : x ≤ X) :
    meetT G K qc Γ Tr τ c x = (meetT G K qc Γ Tr τ c X).filter (· ≤ x) := by
  unfold meetT
  rw [times_filter hX hxX, Finset.filter_comm]

/-- The first meeting time does not depend on the horizon, once it is met. -/
lemma min'_meetT_eq (G : Multigraph V E) (K : ℕ) (qc : ℝ) {c : E × ℝ → ℕ} {y X : ℝ}
    (hX : (occSet Γ c X).Finite) (hyX : y ≤ X) (h : (meetT G K qc Γ Tr τ c y).Nonempty) :
    (meetT G K qc Γ Tr τ c y).min' h =
      (meetT G K qc Γ Tr τ c X).min' (by
        obtain ⟨p, hp⟩ := h
        rw [meetT_filter G K qc hX hyX] at hp
        exact ⟨p, (Finset.mem_filter.1 hp).1⟩) := by
  have he := meetT_filter (Tr := Tr) (τ := τ) G K qc hX hyX
  have hsub : ∀ q, q ∈ meetT G K qc Γ Tr τ c y → q ∈ meetT G K qc Γ Tr τ c X := by
    intro q hq; rw [he] at hq; exact (Finset.mem_filter.1 hq).1
  have hback : ∀ q, q ∈ meetT G K qc Γ Tr τ c X → q ≤ y → q ∈ meetT G K qc Γ Tr τ c y := by
    intro q hq hqy; rw [he]; exact Finset.mem_filter.2 ⟨hq, hqy⟩
  have hmy := Finset.min'_mem _ h
  have hy : (meetT G K qc Γ Tr τ c y).min' h ≤ y :=
    times_le (Finset.mem_filter.1 hmy).1
  have hmX : (meetT G K qc Γ Tr τ c y).min' h ∈ meetT G K qc Γ Tr τ c X := hsub _ hmy
  refine le_antisymm ?_ (Finset.min'_le _ _ hmX)
  exact Finset.min'_le _ _ (hback _ (Finset.min'_mem _ _) ((Finset.min'_le _ _ hmX).trans hy))

/-- The state at the last event time `≤ x` is the state at `x`. -/
lemma evAlg_max' {c : E × ℝ → ℕ} {x : ℝ} (hfin : (occSet Γ c x).Finite)
    (ht : (times Γ Tr τ c x).Nonempty) :
    evAlg Γ Tr τ c ((times Γ Tr τ c x).max' ht) = evAlg Γ Tr τ c x := by
  have hle : (times Γ Tr τ c x).max' ht ≤ x := times_le (Finset.max'_mem _ ht)
  have htt : times Γ Tr τ c ((times Γ Tr τ c x).max' ht) = times Γ Tr τ c x := by
    rw [times_filter hfin hle]
    exact Finset.filter_true_of_mem fun p hp => Finset.le_max' _ _ hp
  unfold evAlg
  rw [htt]

/-- If the state at `x` meets the bound and the empty state does not, some event time `≤ x` meets
it. -/
lemma meet_by (G : Multigraph V E) (K : ℕ) (qc : ℝ) {c : E × ℝ → ℕ} {x : ℝ}
    (hfin : (occSet Γ c x).Finite) (h0 : ¬Meet G K qc PState.empty)
    (hm : Meet G K qc (stAt G K Γ Tr τ c x)) : (meetT G K qc Γ Tr τ c x).Nonempty := by
  by_cases ht : (times Γ Tr τ c x).Nonempty
  · refine ⟨(times Γ Tr τ c x).max' ht, Finset.mem_filter.2 ⟨Finset.max'_mem _ _, ?_⟩⟩
    unfold stAt at hm ⊢
    rw [evAlg_max' hfin ht]
    exact hm
  · rw [Finset.not_nonempty_iff_eq_empty] at ht
    have : stAt G K Γ Tr τ c x = PState.empty := by
      unfold stAt evAlg; rw [ht]; simp [runEvents]
    rw [this] at hm
    exact absurd hm h0

/-- The capped selected state meets the bound only if the bound is met by time `x`. -/
lemma meet_of_selStA (G : Multigraph V E) (K : ℕ) (qc : ℝ) {c : E × ℝ → ℕ} {x : ℝ}
    (hfin : (occSet Γ c x).Finite) (hm : Meet G K qc (selStA G K qc Γ Tr τ c x)) :
    Meet G K qc PState.empty ∨ (meetT G K qc Γ Tr τ c x).Nonempty := by
  unfold selStA at hm
  split_ifs at hm with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact Or.inr (meet_by G K qc hfin h1 hm)

end Horizons

/-! ### The uncapped selection rule -/

section Select

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

/-- **The algorithm's selected event list, without any analysis cut-off** (Algorithm 2, step 4):
the empty prefix if the empty state meets the bound; otherwise the events through the first event
time meeting the bound, found by searching the horizons `1, 2, 3, …`; the empty list if the bound
is never met. -/
def selListAll (lst : Finset E → List E) (G : Multigraph V E) (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ)
    (Tr : Finset E) (τ : E → ℝ) (c : E × ℝ → ℕ) : List (Event E) :=
  if h : ∃ n : ℕ, (meetT G K qc Γ Tr τ c ((n : ℝ) + 1)).Nonempty then
    selListL lst G K qc Γ Tr τ c (((Nat.find h : ℕ) : ℝ) + 1)
  else []

variable {lst : Finset E → List E} {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ}

/-- **The uncapped selection agrees with the capped one** whenever the bound is met by `x` (or by
the empty state). -/
theorem selListAll_eq_selListL (G : Multigraph V E) (K : ℕ) (qc : ℝ) {c : E × ℝ → ℕ}
    (hf : ∀ n : ℕ, (occSet Γ c ((n : ℝ) + 1)).Finite) {x : ℝ}
    (hor : Meet G K qc PState.empty ∨ (meetT G K qc Γ Tr τ c x).Nonempty) :
    selListAll lst G K qc Γ Tr τ c = selListL lst G K qc Γ Tr τ c x := by
  have hfin := occSet_finite_of_nat hf
  by_cases h0 : Meet G K qc PState.empty
  · unfold selListAll selListL
    split_ifs <;> rfl
  have hne : (meetT G K qc Γ Tr τ c x).Nonempty := hor.resolve_left h0
  have hex : ∃ n : ℕ, (meetT G K qc Γ Tr τ c ((n : ℝ) + 1)).Nonempty := by
    refine ⟨⌈x⌉₊, ?_⟩
    have hxX : x ≤ (⌈x⌉₊ : ℝ) + 1 := by have := Nat.le_ceil x; linarith
    obtain ⟨p, hp⟩ := hne
    rw [meetT_filter G K qc (hfin _) hxX] at hp
    exact ⟨p, (Finset.mem_filter.1 hp).1⟩
  unfold selListAll
  rw [dite_eq_left hex]
  set y : ℝ := ((Nat.find hex : ℕ) : ℝ) + 1 with hy
  have hny : (meetT G K qc Γ Tr τ c y).Nonempty := Nat.find_spec hex
  set X : ℝ := max x y with hX
  have h1 := min'_meetT_eq (Tr := Tr) (τ := τ) G K qc (hfin X) (le_max_right x y) hny
  have h2 := min'_meetT_eq (Tr := Tr) (τ := τ) G K qc (hfin X) (le_max_left x y) hne
  unfold selListL
  rw [ite_eq_right h0, ite_eq_right h0, dite_eq_left hny, dite_eq_left hne, h1, h2]

/-- The indicator that `n` is the first horizon meeting the bound. -/
def firstI (G : Multigraph V E) (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ)
    (c : E × ℝ → ℕ) (n : ℕ) : ℝ≥0∞ :=
  if (meetT G K qc Γ Tr τ c ((n : ℝ) + 1)).Nonempty ∧
      ∀ k < n, ¬(meetT G K qc Γ Tr τ c ((k : ℝ) + 1)).Nonempty then 1 else 0

/-- **The uncapped selection as a countable combination** of the capped selections at the integer
horizons. -/
lemma selListAll_decomp (G : Multigraph V E) (K : ℕ) (qc : ℝ) (c : E × ℝ → ℕ)
    (g : List (Event E) → ℝ≥0∞) :
    g (selListAll lst G K qc Γ Tr τ c) =
      (∑' n, firstI G K qc Γ Tr τ c n * g (selListL lst G K qc Γ Tr τ c ((n : ℝ) + 1))) +
        (1 - ∑' n, firstI G K qc Γ Tr τ c n) * g [] := by
  by_cases hex : ∃ n : ℕ, (meetT G K qc Γ Tr τ c ((n : ℝ) + 1)).Nonempty
  · set n0 := Nat.find hex with hn0
    have hI : ∀ n, firstI G K qc Γ Tr τ c n = if n = n0 then 1 else 0 := by
      intro n
      unfold firstI
      by_cases hn : n = n0
      · rw [ite_eq_left hn, ite_eq_left]
        rw [hn]
        exact ⟨Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
      · rw [ite_eq_right hn, ite_eq_right]
        rintro ⟨hQ, hmin⟩
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · exact Nat.find_min hex hlt hQ
        · exact hmin n0 hgt (Nat.find_spec hex)
    have hs1 : ∑' n, firstI G K qc Γ Tr τ c n *
        g (selListL lst G K qc Γ Tr τ c ((n : ℝ) + 1)) =
        g (selListL lst G K qc Γ Tr τ c ((n0 : ℝ) + 1)) := by
      rw [tsum_eq_single n0 (fun n hn => by rw [hI n, ite_eq_right hn, zero_mul]), hI n0, ite_eq_left rfl,
        one_mul]
    have hs2 : ∑' n, firstI G K qc Γ Tr τ c n = 1 := by
      rw [tsum_eq_single n0 (fun n hn => by rw [hI n, ite_eq_right hn]), hI n0, ite_eq_left rfl]
    rw [hs1, hs2, tsub_self, zero_mul, add_zero]
    unfold selListAll
    rw [dite_eq_left hex]
  · have hI : ∀ n, firstI G K qc Γ Tr τ c n = 0 := fun n => by
      unfold firstI
      rw [ite_eq_right]
      rintro ⟨hQ, -⟩
      exact hex ⟨n, hQ⟩
    simp only [hI, zero_mul, tsum_zero, tsub_zero, one_mul, zero_add]
    unfold selListAll
    rw [dite_eq_right hex]

variable {cap : E → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

include hΓ hδ in
/-- **Functions of the cells up to `x` are a.e.-measurable.** -/
lemma aem_local (hcap : ∀ a, 0 ≤ cap a) {x : ℝ} (hx : 0 < x) (Φ : (E × ℝ → ℕ) → ℝ≥0∞)
    (hloc : ∀ c c', (∀ a p, p ∈ Γ a → p ≤ x → c (a, p) = c' (a, p)) → Φ c = Φ c') :
    AEMeasurable Φ (cellLaw Γ cap) := by
  have heq : Φ = (fun ωL => Φ (liftL Γ x ωL)) ∘
      (fun ω => (split Γ (∅ : Finset E) (fun _ => (0 : ℝ)) x 0 ω).1) := by
    funext ω
    simp only [Function.comp]
    exact hloc _ _ fun a p hp hpx =>
      (lift_agree (Tr := (∅ : Finset E)) (τ := fun _ => (0 : ℝ)) hΓ hδ hx 0 ω a p hp hpx).symm
  rw [heq]
  refine AEMeasurable.comp_measurable ?_ (measurable_fst.comp (measurable_split x 0))
  rw [map_low (Tr := (∅ : Finset E)) (τ := fun _ => (0 : ℝ)) hΓ hδ hcap hx]
  exact aemeasurable_of_countable finSupp_countable (lowLaw_finSupp_compl hΓ hδ hcap hx) _

include hΓ hδ in
/-- **Every function of the uncapped selection is a.e.-measurable.** -/
lemma aem_selListAll (G : Multigraph V E) (K : ℕ) (qc : ℝ) (hcap : ∀ a, 0 ≤ cap a)
    (g : List (Event E) → ℝ≥0∞) :
    AEMeasurable (fun ω => g (selListAll lst G K qc Γ Tr τ ω)) (cellLaw Γ cap) := by
  have hloc : ∀ n : ℕ, ∀ c c' : E × ℝ → ℕ,
      (∀ a p, p ∈ Γ a → p ≤ (n : ℝ) + 1 → c (a, p) = c' (a, p)) →
      ∀ k, k ≤ n → meetT G K qc Γ Tr τ c ((k : ℝ) + 1) =
        meetT G K qc Γ Tr τ c' ((k : ℝ) + 1) := by
    intro n c c' h k hk
    refine meetT_congr G K qc fun a p hp hpk => h a p hp (hpk.trans ?_)
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have hI : ∀ n, AEMeasurable (fun ω => firstI G K qc Γ Tr τ ω n) (cellLaw Γ cap) := by
    intro n
    refine aem_local hΓ hδ hcap (x := (n : ℝ) + 1) (by positivity) _ fun c c' h => ?_
    unfold firstI
    have hm := hloc n c c' h
    rw [hm n le_rfl]
    congr 1
    refine propext (and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun hk => ?_)
    rw [hm k hk.le]
  have hT : ∀ n, AEMeasurable (fun ω => firstI G K qc Γ Tr τ ω n *
      g (selListL lst G K qc Γ Tr τ ω ((n : ℝ) + 1))) (cellLaw Γ cap) := by
    intro n
    refine aem_local hΓ hδ hcap (x := (n : ℝ) + 1) (by positivity) _ fun c c' h => ?_
    unfold firstI
    have hm := hloc n c c' h
    rw [hm n le_rfl, selListL_congr G K qc h]
    congr 2
    refine propext (and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun hk => ?_)
    rw [hm k hk.le]
  have heq : (fun ω => g (selListAll lst G K qc Γ Tr τ ω)) = fun ω =>
      (∑' n, firstI G K qc Γ Tr τ ω n * g (selListL lst G K qc Γ Tr τ ω ((n : ℝ) + 1))) +
        (1 - ∑' n, firstI G K qc Γ Tr τ ω n) * g [] :=
    funext fun ω => selListAll_decomp G K qc ω g
  rw [heq]
  exact (AEMeasurable.tsum hT).add
    ((aemeasurable_const.sub (AEMeasurable.tsum hI)).mul aemeasurable_const)

end Select

/-! ### The uncapped step law -/

section AlgLaw

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {δ : ℝ}
variable (lst : Finset E → List E)
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)
variable {G : Multigraph V E} {p : ℝ}

/-- The step measure with the uncapped selection rule and tie-break `lst`. -/
def algMeasureSA (K : ℕ) (qc : ℝ) (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ)
    (P : ForestKernel G p) : Measure (Finset E) :=
  Measure.sum fun T : Finset E =>
    (∫⁻ ω, kerL K P (selListAll lst G K qc Γ Tr τ ω) {T} ∂(cellLaw Γ G.cap)) • Measure.dirac T

include hΓ hδ in
lemma algMeasureSA_apply (K : ℕ) (qc : ℝ) (P : ForestKernel G p) (A : Set (Finset E)) :
    algMeasureSA lst K qc Γ Tr τ P A =
      ∫⁻ ω, kerL K P (selListAll lst G K qc Γ Tr τ ω) A ∂(cellLaw Γ G.cap) := by
  unfold algMeasureSA
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top), tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _
    (MeasurableSpace.measurableSet_top)]
  simp_rw [kerL_eq_sum K P _ A]
  rw [lintegral_finsetSum' _ (fun T _ => (aem_selListAll (lst := lst) hΓ hδ G K qc G.cap_nonneg
    (fun l => kerL K P l {T} * A.indicator 1 T)))]
  refine sum_congr rfl fun T _ => ?_
  rw [lintegral_mul_const' _ _ (by
    by_cases h : T ∈ A <;> simp [h])]

include hΓ hδ in
/-- **The algorithm's step law with the uncapped selection rule** (fixed initial-tree
configuration). No `λ` enters. -/
def algStepLawSA {K : ℕ} (hK : 0 < K) (qc : ℝ) (P : ForestKernel G p) : TreeLaw G where
  μ := algMeasureSA lst K qc Γ Tr τ P
  isProb := by
    constructor
    rw [algMeasureSA_apply lst hΓ hδ K qc P,
      show (fun ω => kerL K P (selListAll lst G K qc Γ Tr τ ω) Set.univ) =
        fun _ => 1 from funext fun ω => kerL_univ hK P _]
    simp
  spanning := by
    rw [ae_iff, algMeasureSA_apply lst hΓ hδ K qc P]
    simp [kerL_spanning]

lemma avgI_meet {K : ℕ} (hK : 0 < K) (G : Multigraph V E) (qc : ℝ) (st : PState E) :
    avgI K (fun st _ => Meet G K qc st) st = if Meet G K qc st then 1 else 0 := by
  unfold avgI
  by_cases h : Meet G K qc st
  · simp only [h, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [div_self (by exact_mod_cast hK.ne'), ENNReal.ofReal_one]
  · simp [h]

variable {lst} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

include hΓ hδ hlst in
/-- **Lower bound for the uncapped step from the capped analysis at `x`.** The selections agree
whenever the bound is met by `x`; the probability that it is not is at most `q`. -/
theorem algStepLawSA_lower {K : ℕ} (hK : 0 < K) (qc : ℝ) (P : ForestKernel G p) (hp : 0 ≤ p)
    (Good : PState E → ℕ → Prop) (A : Set (Finset E)) {x : ℝ} (hx : 0 < x)
    (hgood : ∀ l : List (Event E), (∀ e, Event.tree e ∈ l → e ∈ Tr.filter fun f => τ f ≤ x) →
      ∀ i, i < K → Good (runEvents G K PState.empty l) i → ENNReal.ofReal p ≤ (liftF P l i).μ A)
    {c q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hfrac : ENNReal.ofReal c ≤ ∫⁻ ω, avgI K Good
      (selStA G K qc Γ (Tr.filter fun f => τ f ≤ x) τ ω x) ∂(cellLaw Γ G.cap))
    (hmeet : ENNReal.ofReal (1 - q) ≤ ∫⁻ ω, avgI K (fun st _ => Meet G K qc st)
      (selStA G K qc Γ (Tr.filter fun f => τ f ≤ x) τ ω x) ∂(cellLaw Γ G.cap)) :
    p * c - p * q ≤ (algStepLawSA lst hΓ hδ hK qc P (Tr := Tr) (τ := τ)).μ.real A := by
  set Tr' := Tr.filter fun f => τ f ≤ x with hTr'
  have hsel : ∀ ω, selStA G K qc Γ Tr τ ω x = selStA G K qc Γ Tr' τ ω x := fun ω => by
    rw [← run_selListL hlst G K qc Γ Tr τ ω x, ← run_selListL hlst G K qc Γ Tr' τ ω x,
      selListL_filter lst]
  set m : (E × ℝ → ℕ) → ℝ≥0∞ := fun ω =>
    avgI K (fun st _ => Meet G K qc st) (selStA G K qc Γ Tr' τ ω x) with hm
  have hpt : ∀ ω, (∀ n : ℕ, (occSet Γ ω ((n : ℝ) + 1)).Finite) →
      ENNReal.ofReal p * avgI K Good (selStA G K qc Γ Tr' τ ω x) ≤
        kerL K P (selListAll lst G K qc Γ Tr τ ω) A + ENNReal.ofReal p * (1 - m ω) := by
    intro ω hf
    by_cases hM : Meet G K qc (selStA G K qc Γ Tr' τ ω x)
    · have hm1 : m ω = 1 := by
        show avgI K (fun st _ => Meet G K qc st) (selStA G K qc Γ Tr' τ ω x) = 1
        rw [avgI_meet hK, ite_eq_left hM]
      rw [hm1, tsub_self, mul_zero, add_zero]
      have hM' : Meet G K qc (selStA G K qc Γ Tr τ ω x) := by rw [hsel]; exact hM
      have hor := meet_of_selStA G K qc (occSet_finite_of_nat hf x) hM'
      rw [selListAll_eq_selListL G K qc hf hor, selListL_filter lst]
      have hk := kerL_lower hK P Good A (selListL lst G K qc Γ Tr' τ ω x)
        (fun i hi hg => hgood _ (fun e he => selListL_tree_mem hlst G K qc ω x he) i hi hg)
      rwa [run_selListL hlst] at hk
    · have hm0 : m ω = 0 := by
        show avgI K (fun st _ => Meet G K qc st) (selStA G K qc Γ Tr' τ ω x) = 0
        rw [avgI_meet hK, ite_eq_right hM]
      rw [hm0, tsub_zero, mul_one]
      calc ENNReal.ofReal p * avgI K Good (selStA G K qc Γ Tr' τ ω x)
          ≤ ENNReal.ofReal p * 1 := by gcongr; exact avgI_le_one hK Good _
        _ = ENNReal.ofReal p := mul_one _
        _ ≤ _ := le_add_self
  have hae : ∀ᵐ ω ∂(cellLaw Γ G.cap), ∀ n : ℕ, (occSet Γ ω ((n : ℝ) + 1)).Finite :=
    ae_all_iff.2 fun n => ae_occSet_finite hΓ hδ G.cap_nonneg (by positivity)
  have hmA : AEMeasurable (fun ω => kerL K P (selListAll lst G K qc Γ Tr τ ω) A)
      (cellLaw Γ G.cap) := aem_selListAll hΓ hδ G K qc G.cap_nonneg (fun l => kerL K P l A)
  have hmm : AEMeasurable m (cellLaw Γ G.cap) :=
    aem_selStA hΓ hδ G K qc G.cap_nonneg hx (avgI K fun st _ => Meet G K qc st)
  have hm1 : ∀ ω, m ω ≤ 1 := fun ω => avgI_le_one hK _ _
  have hint1 : ∫⁻ ω, m ω ∂(cellLaw Γ G.cap) ≤ 1 :=
    (lintegral_mono fun ω => hm1 ω).trans (by simp)
  have hsub : ∫⁻ ω, (1 - m ω) ∂(cellLaw Γ G.cap) ≤ ENNReal.ofReal q := by
    rw [lintegral_sub' hmm (ne_top_of_le_ne_top ENNReal.one_ne_top hint1)
      (Filter.Eventually.of_forall fun ω => hm1 ω)]
    simp only [lintegral_const, measure_univ, mul_one]
    have hq1' : ENNReal.ofReal q ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
    calc 1 - ∫⁻ ω, m ω ∂(cellLaw Γ G.cap) ≤ 1 - ENNReal.ofReal (1 - q) := tsub_le_tsub_left hmeet _
      _ = ENNReal.ofReal q := by
        rw [ENNReal.ofReal_sub 1 hq0, ENNReal.ofReal_one, ENNReal.sub_sub_cancel ENNReal.one_ne_top hq1']
  have hlow : ENNReal.ofReal p * ENNReal.ofReal c ≤
      (algStepLawSA lst hΓ hδ hK qc P (Tr := Tr) (τ := τ)).μ A +
        ENNReal.ofReal p * ENNReal.ofReal q := by
    show _ ≤ algMeasureSA lst K qc Γ Tr τ P A + _
    rw [algMeasureSA_apply lst hΓ hδ K qc P]
    calc ENNReal.ofReal p * ENNReal.ofReal c
        ≤ ENNReal.ofReal p * ∫⁻ ω, avgI K Good (selStA G K qc Γ Tr' τ ω x)
            ∂(cellLaw Γ G.cap) := by gcongr
      _ = ∫⁻ ω, ENNReal.ofReal p * avgI K Good (selStA G K qc Γ Tr' τ ω x)
            ∂(cellLaw Γ G.cap) := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ω, (kerL K P (selListAll lst G K qc Γ Tr τ ω) A +
            ENNReal.ofReal p * (1 - m ω)) ∂(cellLaw Γ G.cap) :=
          lintegral_mono_ae (hae.mono fun ω hω => hpt ω hω)
      _ = ∫⁻ ω, kerL K P (selListAll lst G K qc Γ Tr τ ω) A ∂(cellLaw Γ G.cap) +
            ∫⁻ ω, ENNReal.ofReal p * (1 - m ω) ∂(cellLaw Γ G.cap) :=
          lintegral_add_left' hmA _
      _ = ∫⁻ ω, kerL K P (selListAll lst G K qc Γ Tr τ ω) A ∂(cellLaw Γ G.cap) +
            ENNReal.ofReal p * ∫⁻ ω, (1 - m ω) ∂(cellLaw Γ G.cap) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by gcongr
  have hpq : 0 ≤ p * q := mul_nonneg hp hq0
  have hle : ENNReal.ofReal (p * c - p * q) ≤
      (algStepLawSA lst hΓ hδ hK qc P (Tr := Tr) (τ := τ)).μ A := by
    rw [ENNReal.ofReal_sub _ hpq, tsub_le_iff_right, ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hp]
    exact hlow
  have := (algStepLawSA lst hΓ hδ hK qc P (Tr := Tr) (τ := τ)).isProb
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hle

end AlgLaw

/-! ### The slot model meets the bound by the horizon -/

section SlotMeet

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {K : ℕ} {S : Schedule E} {M : ℕ} [Nonempty V]

/-- **The slot model meets the component bound by batch `M`** except on the stopping-failure event,
whose probability is at most `p/10000` under the budget. -/
theorem meet_good_slotS (hS : SlotOK G K S M) {p : ℝ} (hKn : 1000 ≤ K)
    (hlam : 0 < G.minCut) {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) :
    ENNReal.ofReal (1 - p / 10000) ≤ Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
      (fun h => avgI K (fun st _ => Meet G K qc st) (selSt G K qc S M h)) := by
  have hK1 : 1 ≤ K := by omega
  have hK0 : 0 < K := by omega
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
  have hEs : ENNReal.ofReal (2002 * R * E0 * exp (-(K / 3000000))) ≤ ENNReal.ofReal (p / 10000) :=
    (le_self_add.trans (cut_fail_le hK1 hR hE0 hE0' (Es := ENNReal.ofReal
      (2002 * R * E0 * exp (-(K / 3000000)))) le_rfl)).trans (ENNReal.ofReal_le_ofReal hbudget)
  have hp0 : 0 ≤ p / 10000 := le_trans (by positivity) hbudget
  set n := (M + 1) * Fintype.card E with hn
  have hpt : ∀ h, hist (slotLawS S) n h ≠ 0 →
      (fun _ => (1 : ℝ≥0∞)) h ≤ (fun h => avgI K (fun st _ => Meet G K qc st) (selSt G K qc S M h) +
        (if StopEv G K S n qc h then 1 else 0)) h := by
    intro h hh
    have hlen := hist_length _ _ h hh
    by_cases hs : StopEv G K S n qc h
    · simp only [hs, ite_true]; exact le_add_self
    · simp only [hs, ite_false, add_zero]
      rw [avgI_meet hK0, ite_eq_left]
      unfold StopEv at hs
      simp only [not_or, not_le] at hs
      have hmeetM : Meet G K qc (stOf G K S (h.take ((M + 1) * Fintype.card E))) := by
        rw [List.take_of_length_le (by omega)]
        exact hs.2
      have hex : ∃ b, b ≤ M ∧ Meet G K qc (stOf G K S (h.take ((b + 1) * Fintype.card E))) :=
        ⟨M, le_rfl, hmeetM⟩
      exact (firstB_spec hex).1
  have h1 : (1 : ℝ≥0∞) ≤ Ex (hist (slotLawS S) n)
      (fun h => avgI K (fun st _ => Meet G K qc st) (selSt G K qc S M h)) +
        ENNReal.ofReal (p / 10000) :=
    calc (1 : ℝ≥0∞) = Ex (hist (slotLawS S) n) (fun _ => 1) := (Ex_const _ 1).symm
      _ ≤ Ex (hist (slotLawS S) n) (fun h => avgI K (fun st _ => Meet G K qc st)
            (selSt G K qc S M h) + (if StopEv G K S n qc h then 1 else 0)) :=
          Ex_mono_support _ hpt
      _ = _ + _ := Ex_add _ _ _
      _ ≤ _ := add_le_add le_rfl (hstop.trans hEs)
  rw [ENNReal.ofReal_sub 1 hp0, ENNReal.ofReal_one, tsub_le_iff_right]
  exact h1

end SlotMeet

/-! ### The three targets for a fixed configuration -/

section Fixed

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ}
variable (lst : Finset E → List E)

/-- The algorithm's step law with the uncapped selection rule. -/
abbrev algLawSA (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (qc : ℝ)
    (Tr : Finset E) (τ : E → ℝ) (P : ForestKernel G p) : TreeLaw G :=
  algStepLawSA lst hΓ (mesh_lt_one hK) (by omega : 0 < K) qc P (Tr := Tr) (τ := τ)

variable {lst} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
variable [Nonempty V] (hK : 1 ≤ K) (hKn : 1000 ≤ K)
  (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
  (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR : 1 ≤ R)
  (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
  {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) (hτ : ∀ f ∈ Tr, 0 < τ f)

include hK hΓ hlam hτ in
/-- The meeting estimate transferred to the algorithm at the analysis time. -/
lemma alg_meet (hKn : 1000 ≤ K) (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) :
    ENNReal.ofReal (1 - p / 10000) ≤ ∫⁻ ω, avgI K (fun st _ => Meet G K qc st)
      (selStA G K qc Γ (Tr.filter fun f => τ f ≤ xT K G.minCut) τ ω (xT K G.minCut))
        ∂(cellLaw Γ G.cap) := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hτ' : ∀ f ∈ Tr.filter (fun f => τ f ≤ xT K G.minCut), 0 < τ f :=
    fun f hf => hτ f (Finset.mem_filter.1 hf).1
  exact transfer_sel (Tr := Tr.filter fun f => τ f ≤ xT K G.minCut) (τ := τ) hΓ hδ G K hK0 qc
    (fun st _ => Meet G K qc st) G.cap_nonneg (x := xT K G.minCut) (epsS_pos hK hlam hτ')
    ((epsS_le _).trans (min_le_left _ _)) (fun f hf => epsS_lt _ hτ' hf) (c := 1 - p / 10000)
    (fun t ht htε => by
      have htE := htε.trans (epsS_le _)
      rw [← sel_trunc (G := G) (K := K) _ qc _ _]
      exact meet_good_slotS (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htE)
        (htE.trans (min_le_left _ _))) hKn hlam hR hbudget hq)

include hlst hKn hlam hp hp1 hR hbudget hq hτ in
theorem alg_cutSA {C : Finset V} (hC : G.IsMinCut C)
    (hTr : ∀ e ∈ Tr.filter (fun f => τ f ≤ xT K G.minCut), ¬G.Crosses C e) :
    p / 200 - 2 * (p / 10000) ≤
      (algLawSA lst hK hΓ qc Tr τ P).μ.real {T | (T ∩ G.boundary C).card ≤ 2} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hτ' : ∀ f ∈ Tr.filter (fun f => τ f ≤ xT K G.minCut), 0 < τ f :=
    fun f hf => hτ f (Finset.mem_filter.1 hf).1
  have hfrac := transfer_sel (Tr := Tr.filter fun f => τ f ≤ xT K G.minCut) (τ := τ) hΓ hδ G K
    hK0 qc (GoodC G C) G.cap_nonneg (x := xT K G.minCut) (epsS_pos hK hlam hτ')
    ((epsS_le _).trans (min_le_left _ _)) (fun f hf => epsS_lt _ hτ' hf)
    (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => by
      have htE := htε.trans (epsS_le _)
      rw [← sel_trunc (G := G) (K := K) (GoodC G C) qc _ _]
      exact cut_good_slotS (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htE)
        (htE.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hq hC
        (fun b e he => hTr e (mem_grid_trees _ b he)))
  have hmeet := alg_meet hK hΓ hlam hτ (qc := qc) hKn hR hbudget hq
  have h := algStepLawSA_lower hΓ hδ hlst hK0 qc P hp (GoodC G C) _ (xT_pos hK hlam)
    (fun l hl i hi hg => cut_good_alg P hp1 hC l (fun e he => hTr e (hl e he)) hi hg)
    (by positivity) (by linarith) hfrac hmeet
  have : p / 200 - 2 * (p / 10000) ≤ p * (1 / 200 - 1 / 10000) - p * (p / 10000) := by nlinarith
  linarith

include hlst hKn hlam hp hp1 hR hbudget hq hτ in
theorem alg_49SA {B : Finset E} (hB : G.capOf B ≤ 49 / 100 * G.minCut)
    (hTr : ∀ e ∈ Tr.filter (fun f => τ f ≤ xT K G.minCut), e ∉ B) :
    p / 200 - 2 * (p / 10000) ≤ (algLawSA lst hK hΓ qc Tr τ P).μ.real {T | Disjoint T B} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hτ' : ∀ f ∈ Tr.filter (fun f => τ f ≤ xT K G.minCut), 0 < τ f :=
    fun f hf => hτ f (Finset.mem_filter.1 hf).1
  have hfrac := transfer_sel (Tr := Tr.filter fun f => τ f ≤ xT K G.minCut) (τ := τ) hΓ hδ G K
    hK0 qc (Good49 B) G.cap_nonneg (x := xT K G.minCut) (epsS_pos hK hlam hτ')
    ((epsS_le _).trans (min_le_left _ _)) (fun f hf => epsS_lt _ hτ' hf)
    (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => by
      have htE := htε.trans (epsS_le _)
      rw [← sel_trunc (G := G) (K := K) (Good49 B) qc _ _]
      exact m49_good_slotS (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htE)
        (htE.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hq hB)
  have hmeet := alg_meet hK hΓ hlam hτ (qc := qc) hKn hR hbudget hq
  have h := algStepLawSA_lower hΓ hδ hlst hK0 qc P hp (Good49 B) _ (xT_pos hK hlam)
    (fun l hl i hi hg => m49_good_alg P hp1 hB l (fun e he => hTr e (hl e he)) hi hg)
    (by positivity) (by linarith) hfrac hmeet
  have : p / 200 - 2 * (p / 10000) ≤ p * (1 / 200 - 1 / 10000) - p * (p / 10000) := by nlinarith
  linarith

include hlst hKn hlam hp hp1 hR hbudget hq hτ in
theorem alg_74SA {B : Finset E} (hB : G.capOf B ≤ 74 / 100 * G.minCut)
    (hTr : ∀ e ∈ Tr.filter (fun f => τ f ≤ xT K G.minCut), e ∉ B) :
    p / 200 - 2 * (p / 10000) ≤
      (algLawSA lst hK hΓ qc Tr τ P).μ.real {T | (T ∩ B).card ≤ 1} := by
  have hδ := mesh_lt_one hK
  have hK0 : 0 < K := by omega
  have hτ' : ∀ f ∈ Tr.filter (fun f => τ f ≤ xT K G.minCut), 0 < τ f :=
    fun f hf => hτ f (Finset.mem_filter.1 hf).1
  have hfrac := transfer_sel (Tr := Tr.filter fun f => τ f ≤ xT K G.minCut) (τ := τ) hΓ hδ G K
    hK0 qc (Good74 G B) G.cap_nonneg (x := xT K G.minCut) (epsS_pos hK hlam hτ')
    ((epsS_le _).trans (min_le_left _ _)) (fun f hf => epsS_lt _ hτ' hf)
    (c := 1 / 200 - 1 / 10000)
    (fun t ht htε => by
      have htE := htε.trans (epsS_le _)
      rw [← sel_trunc (G := G) (K := K) (Good74 G B) qc _ _]
      exact m74_good_slotS (grid_slotOK hK hΓ G hlam ht (small_of_le_epsT hlam htE)
        (htE.trans (min_le_left _ _))) hp1 hKn hlam hR hbudget hq hB)
  have hmeet := alg_meet hK hΓ hlam hτ (qc := qc) hKn hR hbudget hq
  have h := algStepLawSA_lower hΓ hδ hlst hK0 qc P hp (Good74 G B) _ (xT_pos hK hlam)
    (fun l hl i hi hg => m74_good_alg P hp1 hB l (fun e he => hTr e (hl e he)) hi hg)
    (by positivity) (by linarith) hfrac hmeet
  have : p / 200 - 2 * (p / 10000) ≤ p * (1 / 200 - 1 / 10000) - p * (p / 10000) := by nlinarith
  linarith

end Fixed

/-! ### The step with all initial trees and uncapped priorities -/

section Outer

variable {V : Type} {E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Nonempty E]
variable {G : Multigraph V E} {p : ℝ} {K : ℕ} {Γ : E → Set ℝ} (lst : Finset E → List E)

/-- **The algorithm's recursive step with the uncapped selection rule**, all predecessor tree edges
`T₀` as initial trees at their priority times, priorities from (12)'s law. No `λ` enters. -/
def algOuterSA (hK : 1 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a))
    (hpos : ∀ a, 0 < G.cap a) (qc : ℝ) (T₀ : Finset E) (P : ForestKernel G p) : TreeLaw G :=
  letI : MeasurableSpace E := ⊤
  haveI : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  pmfMix (nuU G.cap hpos) (fun ω => algLawSA lst hK hΓ qc T₀ (timesU G.cap K ω) P)

variable {lst} in
/-- **Theorem 9.9 for the step with the uncapped selection rule.** -/
theorem algOuterSA_guarantee (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) [Nonempty V] (hK : 1 ≤ K)
    (hKn : 1000 ≤ K) (hΓ : ∀ a, IsGrid (1 / (1024 * (K : ℝ) + 1)) (Γ a)) (hlam : 0 < G.minCut)
    (hpos : ∀ a, 0 < G.cap a) (T₀ : Finset E) (P : ForestKernel G p) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {R : ℝ} (hR : 1 ≤ R)
    (hbudget : 4010 * (R + 1) * K * exp (-(Section09.a₀ * K)) ≤ p / 10000)
    {qc : ℝ} (hq : (Fintype.card V : ℝ) / (2 * R) ≤ qc) :
    HasCommonGuarantee G (algOuterSA lst hK hΓ hpos qc T₀ P) (p / 1000) := by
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
    exact alg_49SA hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hB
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
    exact alg_74SA hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hB'
      (fun e he heB => Finset.disjoint_left.1 hg he heB)
  · have hBC : ∑ b ∈ univ.filter (G.Crosses C), G.cap b ≤ G.minCut := le_of_eq hC.2
    refine hnum.trans (pmfMix_lower _ _ _
      (fun ω => Disjoint (introU G.cap K G.minCut T₀ ω) (univ.filter (G.Crosses C)))
      (fun ω hg => ?_)
      ((avoidU_B G.cap hpos hK0 hlam T₀ _ hBC).trans (ite_conv _ _ _ _)))
    exact alg_cutSA hlst hK hKn hΓ hlam P hp hp1 hR hbudget hq (hτ ω) hC
      (fun e he hcr => Finset.disjoint_left.1 hg he (by simp [hcr]))

end Outer

/-! ### The tower -/

section Tower

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- The step at depth `r`, with the uncapped selection rule and tie-break `lst`. -/
def algStepSA (lst : Finset E → List E) (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E)
    (hH : Good H) : TreeLaw H :=
  algOuterSA lst (one_le_Kof s r v) (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v))
    (fun _ => grid_ok _ (one_le_Kof s r v)) hH.2.1 (qcOf W s r v) T₀ (kernelOf prev hH)

include hlst in
lemma algStepSA_guarantee (T₀ : Finset E) (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s)
    (prev : Family E (targetProb r)) {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H (algStepSA lst T₀ s r v prev H hH) (targetProb (r + 1)) := by
  have hb := step_budget.choose_spec.2 s r (v r) hrs (targetProb r) le_rfl
  have hg := algOuterSA_guarantee hlst (one_le_Kof s r v) (Kof_ge s r v)
    (Γ := fun _ => gridSet 1 (1024 * Kof towerC s r v)) (fun _ => grid_ok _ (one_le_Kof s r v))
    hlam hH.2.1 T₀ (kernelOf prev hH) (targetProb_pos r).le (targetProb_le_one r)
    (one_le_Rof v hrs) (by unfold Kof Rof; exact hb) (qc := qcOf W s r v) le_rfl
  rw [targetProb_succ]
  exact hg

/-- One recursive step on families, with the uncapped selection rule. -/
def stepFamSA (s r : ℕ) (v : ℕ → ℕ) (hrs : r < s) (prev : Family E (targetProb r)) :
    Family E (targetProb (r + 1)) := fun W _ _ H hH =>
  if hlam : 0 < H.minCut then
    haveI : Nonempty W := hH.1
    ⟨mixLaw (prev W H hH).1 (fun T₀ => algStepSA lst T₀ s r v prev H hH),
      mixLaw_guarantee _ _ fun T₀ => algStepSA_guarantee hlst T₀ s r v hrs prev H hH hlam⟩
  else
    ⟨diracLaw H (card_one_of_good hH hlam),
      diracLaw_guarantee H _ (targetProb_le_one (r + 1))⟩

/-- **The algorithm's laws by depth with the uncapped selection rule**: completed-prefix Section 6
base, then the faithful step with the paper's stopping rule (no analysis cut-off) at every level. -/
def lawAtStopExact (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFamLitAlg
  | r + 1, _ => stepFamSA hlst s r v (by omega) (lawAtStopExact s v r (by omega))

theorem lawAtStopExact_succ_of_pos (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAtStopExact hlst s v (r + 1) h W H hH).1 =
      mixLaw (lawAtStopExact hlst s v r (by omega) W H hH).1
        (fun T₀ => algStepSA lst T₀ s r v (lawAtStopExact hlst s v r (by omega)) H hH) := by
  show (stepFamSA hlst s r v _ (lawAtStopExact hlst s v r _) W H hH).1 = _
  unfold stepFamSA
  simp only [hlam, ↓reduceDIte]

end Tower

/-! ### The main theorems -/

section Main

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- The tree law at depth `s`, uncapped selection rule and tie-break `lst`. -/
def mainLawStopExact (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtStopExact hlst s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawStopExact_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawStopExact hlst s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact (lawAtStopExact hlst s v s le_rfl V G _).2

theorem main_correctness_stop_exact (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawStopExact hlst s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawStopExact hlst s v G hpos hlam) (mainLawStopExact_guarantee hlst s v G hpos hlam)
    hmin hlam (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  exact ⟨h1, h2, h5⟩

theorem main_correctness_stop_exact_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawStopExact hlst s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawStopExact hlst s v G hpos hlam) (trialsCount s)) ≤ W) :
    2 / 3 < (trials G (mainLawStopExact hlst s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨-, -, h5⟩ := main_correctness_stop_exact hlst s v G hpos hlam r
  set μ := trials G (mainLawStopExact hlst s v G hpos hlam) (trialsCount s)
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

/-- The complete procedure's law with the uncapped selection rule and tie-break `lst`. -/
noncomputable def finalLawStopExact (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLawStopExact hlst s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (finalLawStopExact hlst s v G hpos hV) := by
  unfold finalLawStopExact; split_ifs <;> infer_instance

/-- **Main correctness theorem, faithful law with the paper's selection rule and no analysis
cut-off.** For every multigraph with positive capacities and at least two vertices, the complete
capped procedure always returns the capacity of a nontrivial cut (hence `≥ λ`) and returns `λ` with
probability `> 2/3`, given only the expected-work bound. -/
theorem main_faithful_stop_exact_all (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : AEMeasurable work (finalLawStopExact hlst s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤) (hW : ∫⁻ ω, work ω ∂(finalLawStopExact hlst s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawStopExact hlst s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} := by
  refine ⟨finalOut_isCut G hV r s work W, minCut_le_finalOut G hV r s work W, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hL : finalLawStopExact hlst s v G hpos hV =
        trials G (mainLawStopExact hlst s v G hpos hlam) (trialsCount s) := by
      rw [finalLawStopExact, dite_eq_left h]
    rw [hL] at hwm hW
    have hm := main_correctness_stop_exact_cap hlst s v G hpos hlam r work W hwm hW0 hWt hW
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

/-- `R` independent repetitions, uncapped selection rule and tie-break `lst`. -/
noncomputable def stopExactRepLaw (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (R : ℕ) : Measure (Fin R → RunΩ E s) :=
  Measure.pi fun _ => finalLawStopExact hlst s v G hpos hV

/-- **High-probability version** with the uncapped selection rule. -/
theorem main_faithful_stop_exact_whp (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞)
    (W : ℝ≥0∞) (hwm : Measurable work) (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawStopExact hlst s v G hpos hV) ≤ W) (d : ℝ) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      (∀ ω, G.minCut ≤ finalRepOut G hV r s work W (repCount_pos d (Fintype.card V)) ω) ∧
      1 - (Fintype.card V : ℝ) ^ (-d) ≤
        (stopExactRepLaw hlst s v G hpos hV (repCount d (Fintype.card V))).real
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
    rw [hset, stopExactRepLaw]
    have h1 := pi_some_success_third (finalLawStopExact hlst s v G hpos hV)
      (measurableSet_finalOut_eq G hV r s work W hwm)
      (main_faithful_stop_exact_all hlst s v G hpos hV r work W hwm.aemeasurable hW0 hWt
        hW).2.2 R
    have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV.le
    have h2 := third_pow_le_rpow hn (le_repCount d (Fintype.card V))
    linarith

/-- **At the paper's depth** `s = s(n) ≤ log* n + 1`, with the uncapped selection rule. -/
theorem main_faithful_stop_exact_depth (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ E (depth (Fintype.card V)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLawStopExact hlst (depth (Fintype.card V)) v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawStopExact hlst (depth (Fintype.card V)) v G hpos hV) ≤ W) :
    depth (Fintype.card V) ≤ logStar (Fintype.card V) + 1 ∧
      (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r (depth (Fintype.card V)) work W ω) ∧
      2 / 3 < (finalLawStopExact hlst (depth (Fintype.card V)) v G hpos hV).real
        {ω | finalOut G hV r (depth (Fintype.card V)) work W ω = G.minCut} :=
  ⟨depth_le_logStar_add_one _,
    main_faithful_stop_exact_all hlst (depth (Fintype.card V)) v G hpos hV r work W hwm hW0 hWt
      hW⟩

end Main

/-! ### The paper's tie-break: edge identifiers -/

section EdgeId

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **Main correctness theorem with the paper's selection rule (no analysis cut-off) and
tie-break** (simultaneous initial-tree insertions ordered by edge identifier), on graphs with edges
`Fin m`. -/
theorem main_faithful_stop_exact_id (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ (Fin m) s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLawStopExact (mem_idL (m := m)) s v G hpos hV)) (hW0 : W ≠ 0)
    (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawStopExact (mem_idL (m := m)) s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawStopExact (mem_idL (m := m)) s v G hpos hV).real
        {ω | finalOut G hV r s work W ω = G.minCut} :=
  main_faithful_stop_exact_all mem_idL s v G hpos hV r work W hwm hW0 hWt hW

end EdgeId

end

end ExactMinCut.StopExact

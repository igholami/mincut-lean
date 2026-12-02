import Mathlib
import ExactMinCut.Section07.GeometricRace
import ExactMinCut.Section08.ForestCount

/-!
# Lemma 7.1 (an expected sum of ratios)

Paper reference: §7, Lemma 7.1: priorities `κ_e = 2^{R_e} c_e` with independent `R_e`,
`P[R_e = j] = 2^{-j-1}`; `τ_e` is the minimum priority on the tree path of `e` in a maximum
spanning tree; `Z = ∑_e c_e/τ_e`. Claims: `E Z ≤ 2(n − 1)`, and for every threshold `q`,
`W_q = ∑_{e : τ_e < q} c_e` and `W_q/q ≤ Z`, where `W_q` is the capacity between the components
formed by the pairs of priority at least `q`.

**Formulation.** With reciprocal priorities `D_e = 1/κ_e`, the *connection time* of `e` is
`t_e = min_{F joins the endpoints of e} max_{f ∈ F} D_f` (the time its endpoints first become
connected when every pair `f` arrives at time `D_f`). By the threshold connectivity property of a
maximum spanning tree (the paper's justification of `t^D_e = 1/τ_e`), `1/τ_e = t_e`; we take this
min–max form as the definition and record the identification with tree path minima as part of
Lemma 7.2. Thus `Z = ∑_e c_e t_e`.

**Proof (different from the paper's exponential coupling, same constant).** Let `S_e` be the
connection time avoiding `e`; then `t_e = min(D_e, S_e)` (`connTime_eq_min`) and `S_e` does not
depend on `R_e`. For each fixed `S_e`, the one-dimensional inequality `c E[min(D,S)] ≤ 2 P[D < S]`
holds (`GeometricRace.lean`). The pairs with `D_e < S_e` always form a forest (`race_forest`), so
there are at most `n − 1` of them. Hence `E Z ≤ 2(n − 1)`.

* `lemma_7_1_expectation`: `E Z ≤ 2(n − 1)`.
* `joined_iff_connTime_le`: the endpoints are joined by pairs of priority `≥ q` iff `t_e ≤ 1/q`;
  hence `W_q = ∑_{e : t_e > 1/q} c_e` (`crossCap_eq`), i.e. the paper's `∑_{τ_e < q} c_e`.
* `lemma_7_1_threshold`: `W_q / q ≤ Z` for every realization and every `q > 0`.
-/

namespace ExactMinCut.Section07

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08
open scoped ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E)

/-! ### Connection times -/

/-- Bottleneck connection time of `u, w` using edges of `A` with arrival times `D`. -/
def btime (A : Finset E) (D : E → ℝ≥0∞) (u w : V) : ℝ≥0∞ :=
  (A.powerset.filter fun F => G.Joined F u w).inf fun F => F.sup D

/-- The connection time `t_e` of the endpoints of `e`. -/
def connTime (D : E → ℝ≥0∞) (e : E) : ℝ≥0∞ := btime G univ D (G.ends e).1 (G.ends e).2

/-- The connection time `S_e` avoiding `e`. -/
def avoidTime (D : E → ℝ≥0∞) (e : E) : ℝ≥0∞ :=
  btime G (univ.erase e) D (G.ends e).1 (G.ends e).2

variable {G}

lemma btime_le {A F : Finset E} {D : E → ℝ≥0∞} {u w : V} (hFA : F ⊆ A) (hF : G.Joined F u w) :
    btime G A D u w ≤ F.sup D :=
  Finset.inf_le (mem_filter.2 ⟨mem_powerset.2 hFA, hF⟩)

lemma le_btime {A : Finset E} {D : E → ℝ≥0∞} {u w : V} {x : ℝ≥0∞}
    (h : ∀ F ⊆ A, G.Joined F u w → x ≤ F.sup D) : x ≤ btime G A D u w :=
  Finset.le_inf fun F hF => by rw [mem_filter, mem_powerset] at hF; exact h F hF.1 hF.2

lemma subset_erase_of_notMem {F : Finset E} {e : E} (he : e ∉ F) : F ⊆ univ.erase e :=
  fun _ hf => mem_erase.2 ⟨fun h => he (h ▸ hf), mem_univ _⟩

variable (G)

/-- `t_e = min(D_e, S_e)`. -/
theorem connTime_eq_min (D : E → ℝ≥0∞) (e : E) :
    connTime G D e = min (D e) (avoidTime G D e) := by
  apply le_antisymm
  · apply le_min
    · calc connTime G D e ≤ ({e} : Finset E).sup D :=
            btime_le (subset_univ _) (joined_of_mem G (mem_singleton_self e))
        _ = D e := sup_singleton
    · exact le_btime fun F hF hj => btime_le (hF.trans (erase_subset _ _)) hj
  · apply le_btime
    intro F _ hj
    by_cases he : e ∈ F
    · exact (min_le_left _ _).trans (le_sup he)
    · exact (min_le_right _ _).trans (btime_le (subset_erase_of_notMem he) hj)

/-- `S_e` does not depend on `D_e`. -/
lemma avoidTime_congr {D D' : E → ℝ≥0∞} {e : E} (h : ∀ f, f ≠ e → D f = D' f) :
    avoidTime G D e = avoidTime G D' e := by
  unfold avoidTime btime
  refine Finset.inf_congr rfl fun F hF => Finset.sup_congr rfl fun f hf => h f ?_
  rw [mem_filter, mem_powerset] at hF
  exact (mem_erase.1 (hF.1 hf)).1

/-! ### The pairs winning their race form a forest -/

/-- Pairs arriving strictly before their endpoints are otherwise connected. -/
def raceSet (D : E → ℝ≥0∞) : Finset E := univ.filter fun e => D e < avoidTime G D e

lemma not_joined_of_race {D : E → ℝ≥0∞} {e : E} (he : D e < avoidTime G D e) (N : Finset E)
    (hN : ∀ f ∈ N, D f ≤ D e) (heN : e ∉ N) : ¬G.Joined N (G.ends e).1 (G.ends e).2 := by
  intro hj
  have h1 : avoidTime G D e ≤ N.sup D := btime_le (subset_erase_of_notMem heN) hj
  have h2 : N.sup D ≤ D e := Finset.sup_le hN
  exact absurd (h1.trans h2) (not_le.2 he)

/-- **The race set is a forest**: every subset `N` of it has `|N| + c(N) = n`. -/
theorem race_forest (D : E → ℝ≥0∞) :
    ∀ N : Finset E, N ⊆ raceSet G D → N.card + compCount G N = Fintype.card V := by
  intro N
  induction N using Finset.strongInduction with
  | H N ih =>
    intro hN
    rcases N.eq_empty_or_nonempty with rfl | hne
    · simp [compCount_empty]
    · obtain ⟨e, heN, hmax⟩ := N.exists_max_image D hne
      have ih' := ih _ (erase_ssubset heN) ((erase_subset _ _).trans hN)
      have he : D e < avoidTime G D e := (mem_filter.1 (hN heN)).2
      have hnj := not_joined_of_race G he (N.erase e)
        (fun f hf => hmax f (mem_of_mem_erase hf)) (notMem_erase e N)
      have hc := compCount_insert_of_not_joined (G := G) hnj
      rw [insert_erase heN] at hc
      have hcard := card_erase_of_mem heN
      have hpos : 0 < N.card := card_pos.2 hne
      omega

theorem card_raceSet_le [Nonempty V] (D : E → ℝ≥0∞) :
    (raceSet G D).card + 1 ≤ Fintype.card V := by
  have h := race_forest G D _ le_rfl
  have : 1 ≤ compCount G (raceSet G D) := card_pos.2 (comps_nonempty G _)
  omega

/-! ### The probability space of priorities -/

/-- The law of the head count before the first tail: `P[R = j] = 2^{-(j+1)}`. -/
def geomHalf : Measure ℕ := Measure.sum fun j => ((2⁻¹ : ℝ≥0∞) ^ (j + 1)) • Measure.dirac j

lemma lintegral_geomHalf (f : ℕ → ℝ≥0∞) :
    ∫⁻ j, f j ∂geomHalf = ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * f j := by
  simp [geomHalf, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac]

instance : IsProbabilityMeasure geomHalf := by
  constructor
  have := lintegral_geomHalf (fun _ => 1)
  simp only [lintegral_const, one_mul, mul_one] at this
  rw [this]
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Independent priorities: the product law on `E → ℕ`. -/
def priorityLaw : Measure (E → ℕ) := Measure.pi fun _ => geomHalf

instance : IsProbabilityMeasure (priorityLaw (E := E)) := by
  unfold priorityLaw; infer_instance

/-- Peel off the coordinate `e`: pointwise inner-integral domination implies domination. -/
lemma lintegral_le_of_inner (e : E) {f g : (E → ℕ) → ℝ≥0∞}
    (h : ∀ x : E → ℕ, ∫⁻ y, f (Function.update x e y) ∂geomHalf ≤
      ∫⁻ y, g (Function.update x e y) ∂geomHalf) :
    ∫⁻ x, f x ∂(priorityLaw (E := E)) ≤ ∫⁻ x, g x ∂(priorityLaw (E := E)) := by
  unfold priorityLaw
  rw [lintegral_eq_lmarginal_univ (fun _ => 0), lintegral_eq_lmarginal_univ (fun _ => 0)]
  have hu : (univ : Finset E) = insert e (univ.erase e) := (insert_erase (mem_univ e)).symm
  rw [hu, lmarginal_insert' _ Measurable.of_discrete (notMem_erase e univ),
    lmarginal_insert' _ Measurable.of_discrete (notMem_erase e univ)]
  exact lmarginal_mono (fun x => h x) _

/-! ### Priorities and reciprocal priorities -/

variable (c : E → ℝ)

/-- Priorities `κ_e = 2^{R_e} c_e`. -/
def kappa (R : E → ℕ) (e : E) : ℝ≥0∞ := 2 ^ (R e) * ENNReal.ofReal (c e)

/-- Reciprocal priorities `D_e = 1/κ_e`. -/
def recip (R : E → ℕ) (e : E) : ℝ≥0∞ := (kappa c R e)⁻¹

/-- The analytical sum `Z = ∑_e c_e / τ_e = ∑_e c_e t_e`. -/
def Zsum (R : E → ℕ) : ℝ≥0∞ := ∑ e, ENNReal.ofReal (c e) * connTime G (recip c R) e

variable {c}

lemma recip_eq (_hc : ∀ e, 0 < c e) (R : E → ℕ) (e : E) :
    recip c R e = (2⁻¹ : ℝ≥0∞) ^ (R e) / ENNReal.ofReal (c e) := by
  unfold recip kappa
  rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ENNReal.inv_pow, div_eq_mul_inv]

/-- **Per-pair estimate.** `E[c_e t_e] ≤ 2 P[e wins its race]`. -/
theorem per_pair (hc : ∀ e, 0 < c e) (e : E) :
    ∫⁻ R, ENNReal.ofReal (c e) * connTime G (recip c R) e ∂(priorityLaw (E := E)) ≤
      ∫⁻ R, 2 * (if recip c R e < avoidTime G (recip c R) e then 1 else 0)
        ∂(priorityLaw (E := E)) := by
  apply lintegral_le_of_inner e
  intro x
  set S := avoidTime G (recip c x) e
  set C := ENNReal.ofReal (c e)
  have hC0 : C ≠ 0 := by simp [C, hc e]
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hS : ∀ y : ℕ, avoidTime G (recip c (Function.update x e y)) e = S := by
    intro y
    apply avoidTime_congr G
    intro f hf
    simp only [recip, kappa, Function.update_of_ne hf]
  have hD : ∀ y : ℕ, recip c (Function.update x e y) e = (2⁻¹ : ℝ≥0∞) ^ y / C := by
    intro y; rw [recip_eq hc, Function.update_self]
  rw [lintegral_geomHalf, lintegral_geomHalf]
  simp_rw [connTime_eq_min, hS, hD]
  -- reduce to the normalized threshold `T = C S`
  have hmin : ∀ y : ℕ, C * min ((2⁻¹ : ℝ≥0∞) ^ y / C) S = min ((2⁻¹ : ℝ≥0∞) ^ y) (C * S) := by
    intro y
    have hmono : Monotone fun z : ℝ≥0∞ => C * z := fun a b h => mul_le_mul_right h C
    rw [hmono.map_min,
      ENNReal.mul_div_cancel hC0 hCt]
  have hlt : ∀ y : ℕ, ((2⁻¹ : ℝ≥0∞) ^ y / C < S ↔ (2⁻¹ : ℝ≥0∞) ^ y < C * S) := by
    intro y
    rw [ENNReal.div_lt_iff (Or.inl hC0) (Or.inl hCt), mul_comm]
  simp_rw [hmin, hlt]
  calc ∑' y : ℕ, (2⁻¹ : ℝ≥0∞) ^ (y + 1) * min ((2⁻¹ : ℝ≥0∞) ^ y) (C * S)
      ≤ 2 * ∑' y : ℕ, (2⁻¹ : ℝ≥0∞) ^ (y + 1) * (if (2⁻¹ : ℝ≥0∞) ^ y < C * S then 1 else 0) :=
        geom_race_norm (C * S)
    _ = ∑' y : ℕ, (2⁻¹ : ℝ≥0∞) ^ (y + 1) * (2 * if (2⁻¹ : ℝ≥0∞) ^ y < C * S then 1 else 0) := by
        rw [← ENNReal.tsum_mul_left]; congr 1; funext y; ring

/-- **Lemma 7.1 (expectation).** `E Z ≤ 2(n − 1)`. -/
theorem lemma_7_1_expectation [Nonempty V] (hc : ∀ e, 0 < c e) :
    ∫⁻ R, Zsum G c R ∂(priorityLaw (E := E)) ≤ 2 * ((Fintype.card V : ℝ≥0∞) - 1) := by
  unfold Zsum
  rw [lintegral_finsetSum _ fun e _ => Measurable.of_discrete]
  calc ∑ e, ∫⁻ R, ENNReal.ofReal (c e) * connTime G (recip c R) e ∂priorityLaw
      ≤ ∑ e, ∫⁻ R, 2 * (if recip c R e < avoidTime G (recip c R) e then 1 else 0)
          ∂priorityLaw := Finset.sum_le_sum fun e _ => per_pair G hc e
    _ = ∫⁻ R, 2 * ((raceSet G (recip c R)).card : ℝ≥0∞) ∂priorityLaw := by
        rw [← lintegral_finsetSum _ fun e _ => Measurable.of_discrete]
        congr 1; funext R
        rw [← Finset.mul_sum]
        congr 1
        rw [raceSet, card_filter]
        push_cast; rfl
    _ ≤ ∫⁻ _, 2 * ((Fintype.card V : ℝ≥0∞) - 1) ∂(priorityLaw (E := E)) := by
        refine lintegral_mono fun R => ?_
        gcongr
        have h := card_raceSet_le G (recip c R)
        have : ((raceSet G (recip c R)).card : ℝ≥0∞) ≤ ((Fintype.card V - 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (by omega : (raceSet G (recip c R)).card ≤ Fintype.card V - 1)
        refine this.trans (le_of_eq ?_)
        rw [ENNReal.natCast_sub]
        simp
    _ = 2 * ((Fintype.card V : ℝ≥0∞) - 1) := by
        rw [lintegral_const, measure_univ, mul_one]

/-! ### Threshold statements -/

/-- Pairs of priority at least `q`. -/
def heavy (R : E → ℕ) (q : ℝ≥0∞) : Finset E := univ.filter fun f => q ≤ kappa c R f

/-- **Threshold connectivity.** The endpoints of `e` are joined by pairs of priority at least `q`
iff the connection time is at most `1/q`. -/
theorem joined_iff_connTime_le (_hc : ∀ e, 0 < c e) (R : E → ℕ) (q : ℝ≥0∞) (hq : q ≠ 0)
    (e : E) :
    G.Joined (heavy (c := c) R q) (G.ends e).1 (G.ends e).2 ↔ connTime G (recip c R) e ≤ q⁻¹ := by
  constructor
  · intro hj
    refine (btime_le (subset_univ _) hj).trans (Finset.sup_le fun f hf => ?_)
    rw [heavy, mem_filter] at hf
    exact ENNReal.inv_le_inv.2 hf.2
  · intro h
    by_contra hnot
    -- every connecting set contains a light pair, whose reciprocal priority exceeds `1/q`
    have hlow : q⁻¹ < connTime G (recip c R) e := by
      unfold connTime btime
      rw [Finset.lt_inf_iff (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hq))]
      intro F hF
      rw [mem_filter] at hF
      by_contra hle
      push Not at hle
      apply hnot
      refine joined_mono G (fun f hf => ?_) hF.2
      rw [heavy, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have : recip c R f ≤ q⁻¹ := (le_sup hf).trans hle
      exact ENNReal.inv_le_inv.1 this
    exact absurd h (not_le.2 hlow)

/-- The capacity `W_q` between the components formed by the pairs of priority at least `q`. -/
def Wq (R : E → ℕ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ e, if G.Joined (heavy (c := c) R q) (G.ends e).1 (G.ends e).2 then 0 else ENNReal.ofReal (c e)

/-- `W_q = ∑_{e : t_e > 1/q} c_e`, i.e. the paper's `∑_{τ_e < q} c_e` with `τ_e = 1/t_e`. -/
theorem Wq_eq (hc : ∀ e, 0 < c e) (R : E → ℕ) (q : ℝ≥0∞) (hq : q ≠ 0) :
    Wq G (c := c) R q =
      ∑ e, if q⁻¹ < connTime G (recip c R) e then ENNReal.ofReal (c e) else 0 := by
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hj : G.Joined (heavy (c := c) R q) (G.ends e).1 (G.ends e).2
  · rw [ite_eq_left hj, ite_eq_right]
    exact not_lt.2 ((joined_iff_connTime_le G hc R q hq e).1 hj)
  · rw [ite_eq_right hj, ite_eq_left]
    have := (joined_iff_connTime_le G hc R q hq e).not.1 hj
    exact not_le.1 this

/-- **Lemma 7.1 (thresholds).** `W_q / q ≤ Z` simultaneously for all `q > 0`. -/
theorem lemma_7_1_threshold (hc : ∀ e, 0 < c e) (R : E → ℕ) (q : ℝ≥0∞) (hq : q ≠ 0) :
    Wq G (c := c) R q * q⁻¹ ≤ Zsum G c R := by
  unfold Wq Zsum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs with hj
  · simp
  · have := (joined_iff_connTime_le G hc R q hq e).not.1 hj
    push Not at this
    gcongr

end

end ExactMinCut.Section07

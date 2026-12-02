import Mathlib
import ExactMinCut.Section06.PrefixBound

/-!
# Labels on the completed prefix (§6.4) — the moment bound of Lemma 6.1 at a fixed good scale

Paper reference: §6.4: "On the event that the first `k` forests span, the average label cost in
the completed prefix is at most the total label cost of all sampled arrivals divided by `k`.
Conditional on any good scale history, its expectation is at most
`(L/(Uk)) ∑ c_U(e) z_e ≤ (101/(50λ)) ∑ c_e z_e`."

**Formulation.** Labels `z_e ∈ [0, ∞)` on aggregate pairs. The label potential `Φ` of a state is
the total label of the first `L` forests; one choice raises it by at most the label of the chosen
pair (`labelPot_choose`). The returned tree is a uniform member of the first `k` forests, so its
conditional expected label is their average `avgLabel`.

* `expect_labelPot`: after `t` choices, `E Φ ≤ t ∑_e q(e) z_e`.
* `label_bound_6_4` (**the display**): for the certificate sampler at a scale `U ≥ λ`, after
  `(n−1)L` choices, `E[avgLabel] ≤ (L/(U k)) ∑_e c_e z_e`; with `A = Lλ/U ≥ 1000` and
  `k = ⌊199A/400⌋` this is at most `(101/(50λ)) ∑_e c_e z_e` (`label_bound_6_4'`).

The spanning event only restricts a nonnegative quantity, so the same bound holds with `1_E`.
Scale selection (4) and the work cap of Lemma 6.1 are outstanding.
-/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08
open scoped ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]

variable (G : Multigraph V E) (L : ℕ) (z : E → ℝ)

/-- Expectation of an `ℝ≥0∞`-valued function under a PMF. -/
def expectE {β : Type*} (μ : PMF β) (f : β → ℝ≥0∞) : ℝ≥0∞ := ∑' b, μ b * f b

/-- Total label of the first `L` forests. -/
def labelPot (st : PState E) : ℝ≥0∞ := ∑ j ∈ range L, ∑ e ∈ st.acc j, ENNReal.ofReal (z e)

/-- Average label of the first `k` forests (the conditional label of a uniform member). -/
def avgLabel (k : ℕ) (st : PState E) : ℝ≥0∞ :=
  (∑ j ∈ range k, ∑ e ∈ st.acc j, ENNReal.ofReal (z e)) / k

lemma sum_insert_le (A : Finset E) (e : E) :
    ∑ f ∈ insert e A, ENNReal.ofReal (z f) ≤ ∑ f ∈ A, ENNReal.ofReal (z f) + ENNReal.ofReal (z e) := by
  by_cases h : e ∈ A
  · rw [insert_eq_of_mem h]; exact le_self_add
  · rw [sum_insert h, add_comm]

lemma labelPot_choose (st : PState E) (o : Option E) :
    labelPot L z (choose G L st o) ≤
      labelPot L z st + (match o with | none => 0 | some e => ENNReal.ofReal (z e)) := by
  cases o with
  | none => simp [choose]
  | some e =>
    simp only [choose]
    by_cases hex : ∃ j, j < L ∧ ¬joinedAt G st j (G.ends e).1 (G.ends e).2
    · rw [step_occ_of_exists G L hex]
      set j₀ := Nat.find hex
      have hj₀ : j₀ < L := (Nat.find_spec hex).1
      unfold labelPot
      rw [← Finset.sum_erase_add _ _ (mem_range.2 hj₀),
        ← Finset.sum_erase_add (range L) _ (mem_range.2 hj₀)]
      simp only
      have hrest : ∑ j ∈ (range L).erase j₀, ∑ f ∈ Function.update st.acc j₀
          (insert e (st.acc j₀)) j, ENNReal.ofReal (z f) =
          ∑ j ∈ (range L).erase j₀, ∑ f ∈ st.acc j, ENNReal.ofReal (z f) :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [hrest, Function.update_self, add_assoc]
      gcongr
      exact sum_insert_le z _ e
    · rw [step_occ_of_not_exists G L hex]; exact le_self_add

lemma expectE_map {α β : Type*} [Fintype α] (q : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    expectE (q.map g) f = ∑ a, q a * f (g a) := by
  unfold expectE
  simp only [PMF.map_apply]
  simp_rw [ENNReal.tsum_mul_right.symm]
  rw [ENNReal.tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb; simp [hb]

lemma expectE_bind {α β : Type*} (μ : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    expectE (μ.bind k) f = ∑' a, μ a * expectE (k a) f := by
  unfold expectE
  simp only [PMF.bind_apply]
  simp_rw [ENNReal.tsum_mul_right.symm]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => by ring

/-- **Expected label potential.** -/
theorem expect_labelPot (q : PMF (Option E)) (t : ℕ) :
    expectE (lawAt G L q t) (labelPot L z) ≤ t * ∑ e, q (some e) * ENNReal.ofReal (z e) := by
  induction t with
  | zero =>
    simp [expectE, lawAt, labelPot, PState.empty, PMF.pure_apply]
  | succ t ih =>
    rw [show lawAt G L q (t + 1) = (lawAt G L q t).bind (nextLaw G L q) from rfl, expectE_bind]
    set m := ∑ e, q (some e) * ENNReal.ofReal (z e)
    have hstep : ∀ st, expectE (nextLaw G L q st) (labelPot L z) ≤ labelPot L z st + m := by
      intro st
      unfold nextLaw
      rw [expectE_map, Fintype.sum_option]
      calc q none * labelPot L z (choose G L st none) +
            ∑ e, q (some e) * labelPot L z (choose G L st (some e))
          ≤ q none * labelPot L z st + ∑ e, q (some e) * (labelPot L z st + ENNReal.ofReal (z e)) := by
            gcongr with e
            · simp [choose]
            · exact labelPot_choose G L z st (some e)
        _ = (q none + ∑ e, q (some e)) * labelPot L z st + m := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
        _ = labelPot L z st + m := by
            have := PMF.tsum_coe q
            rw [tsum_fintype, Fintype.sum_option] at this
            rw [this, one_mul]
    calc ∑' st, lawAt G L q t st * expectE (nextLaw G L q st) (labelPot L z)
        ≤ ∑' st, lawAt G L q t st * (labelPot L z st + m) :=
          ENNReal.tsum_le_tsum fun st => mul_le_mul_right (hstep st) _
      _ = expectE (lawAt G L q t) (labelPot L z) + m := by
          unfold expectE
          simp_rw [mul_add]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ t * m + m := by gcongr
      _ = ((t + 1 : ℕ) : ℝ≥0∞) * m := by push_cast; ring

/-- The average of the first `k ≤ L` forests is at most `Φ/k`. -/
lemma avgLabel_le {k : ℕ} (hk : k ≤ L) (st : PState E) :
    avgLabel z k st ≤ labelPot L z st / k := by
  unfold avgLabel labelPot
  gcongr

variable {G}

lemma clipped_le_cap {ord : V → ℕ} (k : ℝ) (e : E) : clipped G ord k e ≤ G.cap e := by
  refine max_le (G.cap_nonneg e) ?_
  have h1 : min k (hi G ord e) ≤ hi G ord e := min_le_right _ _
  have h2 : hi G ord e = lo G ord e + G.cap e := rfl
  linarith

/-- **The label bound of §6.4** at a fixed scale `U ≥ λ`. -/
theorem label_bound_6_4 {ord : V → ℕ} (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hV : 1 < Fintype.card V)
    {U : ℝ} (hU : 0 < U) (hz : ∀ e, 0 ≤ z e) {k : ℕ} (hk0 : 0 < k) (hkL : k ≤ L) :
    expectE (lawAt G L (certPMF hinj hloop hsimple hV hU) ((Fintype.card V - 1) * L))
        (avgLabel z k) ≤
      ENNReal.ofReal (L / (U * k) * ∑ e, G.cap e * z e) := by
  have hn1 : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hn : (0 : ℝ) < ((Fintype.card V : ℝ) - 1) * U := by nlinarith
  set q := certPMF hinj hloop hsimple hV hU
  set t := (Fintype.card V - 1) * L
  -- average ≤ potential / k
  have h1 : expectE (lawAt G L q t) (avgLabel z k) ≤ expectE (lawAt G L q t) (labelPot L z) / k := by
    unfold expectE
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun st => ?_
    rw [mul_assoc]
    gcongr
    rw [← div_eq_mul_inv]
    exact avgLabel_le L z hkL st
  -- per-choice mean label
  have hm : ∑ e, q (some e) * ENNReal.ofReal (z e) ≤
      ENNReal.ofReal ((∑ e, G.cap e * z e) / (((Fintype.card V : ℝ) - 1) * U)) := by
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun e _ =>
      div_nonneg (mul_nonneg (G.cap_nonneg e) (hz e)) hn.le)]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [q, certPMF, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (clipped_nonneg U e) hn.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (clipped_le_cap (G := G) (ord := ord) U e) (hz e)) hn.le
  have h2 := expect_labelPot G L z q t
  calc expectE (lawAt G L q t) (avgLabel z k)
      ≤ expectE (lawAt G L q t) (labelPot L z) / k := h1
    _ ≤ (t * ENNReal.ofReal ((∑ e, G.cap e * z e) / (((Fintype.card V : ℝ) - 1) * U))) / k := by
        gcongr; exact h2.trans (by gcongr)
    _ = ENNReal.ofReal (L / (U * k) * ∑ e, G.cap e * z e) := by
        have hS : 0 ≤ ∑ e, G.cap e * z e := Finset.sum_nonneg fun e _ => mul_nonneg (G.cap_nonneg e) (hz e)
        rw [show ((t : ℕ) : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) from (ENNReal.ofReal_natCast t).symm,
          show ((k : ℕ) : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) from (ENNReal.ofReal_natCast k).symm,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hk0)]
        congr 1
        have h1' : 1 ≤ Fintype.card V := by omega
        simp only [t]
        push_cast [Nat.cast_sub h1']
        have hne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
        have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
        field_simp

/-- **The label bound with the paper's prefix length**: `≤ (101/(50λ)) ∑ c_e z_e`. -/
theorem label_bound_6_4' {ord : V → ℕ} (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hV : 1 < Fintype.card V)
    {U : ℝ} (hU : 0 < U) (hlam : 0 < G.minCut) (hz : ∀ e, 0 ≤ z e)
    (hA : 1000 ≤ L * G.minCut / U) (hkL : ⌊199 * (L * G.minCut / U) / 400⌋₊ ≤ L) :
    expectE (lawAt G L (certPMF hinj hloop hsimple hV hU) ((Fintype.card V - 1) * L))
        (avgLabel z ⌊199 * (L * G.minCut / U) / 400⌋₊) ≤
      ENNReal.ofReal (101 / (50 * G.minCut) * ∑ e, G.cap e * z e) := by
  set A := L * G.minCut / U
  set k := ⌊199 * A / 400⌋₊
  have hkpos : 0 < k := by
    have : (1 : ℝ) ≤ 199 * A / 400 := by linarith
    exact Nat.floor_pos.2 this
  refine (label_bound_6_4 L z hinj hloop hsimple hV hU hz hkpos hkL).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hS : 0 ≤ ∑ e, G.cap e * z e := Finset.sum_nonneg fun e _ => mul_nonneg (G.cap_nonneg e) (hz e)
  apply mul_le_mul_of_nonneg_right _ hS
  have h6 := ratio_6 hA
  have hk : (0 : ℝ) < k := by exact_mod_cast hkpos
  -- `L/(Uk) = A/(λ k)`
  have : (L : ℝ) / (U * k) = A / k / G.minCut := by
    simp only [A]; field_simp
  rw [this, div_le_div_iff₀ hlam (by positivity)]
  nlinarith

end

end ExactMinCut.Section06

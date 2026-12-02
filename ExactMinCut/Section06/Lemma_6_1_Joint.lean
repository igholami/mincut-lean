import Mathlib
import ExactMinCut.Section06.Lemma_6_1
import ExactMinCut.Probability.Ville

/-!
# Lemma 6.1 on the joint probability space (scale, then forest process)

Paper reference: §6, Lemma 6.1 and §6.2–6.4: the scale `U` is selected first; conditional on a good
scale (`λ < U < 32λ`) the certificate choices are made at `U`, and the label and prefix bounds of
`Lemma_6_1.lean` hold at that fixed scale. Here the two stages are composed as a PMF.

* `joint`: a scale `s` from an arbitrary PMF `μS` (the outcome of scale selection; `Uof s > 0` is its
  threshold), then the forest-completion law `lawAt` at `certPMF` for `Uof s`, for `(n−1)L` choices.
* `joint_bad`: if `P[scale not good] ≤ δ₁` and `L ≥ 32000`, then
  `P[scale not good ∨ prefix incomplete] ≤ δ₁ + (n−1) L e^{−L/5120000}`
  (the prefix bound applied conditionally on each good scale; `A = Lλ/U > L/32`, `k ≤ L`).
* `joint_label`: `E[1_{good} · average label] ≤ 101/(50λ) ∑ c_a z_a` (labels via original
  representatives), by averaging the fixed-scale bound over good scales.
* `L_choice`: an explicit sufficient condition on `L`, namely
  `L ≥ 2c · log(2c(n−1)/δ₂)` with `c = 5120000`, gives `(n−1) L e^{−L/c} ≤ δ₂`.
* `joint_bad_le`: with that choice, `P[bad] ≤ δ₁ + δ₂`.

**Remaining hypotheses.** The scale law `μS` is arbitrary; the bound `P[scale not good] ≤ δ₁` is a
hypothesis standing for `scale_selection` (whose own per-test sampler hypotheses are listed in
`ScaleSelection.lean`). The uniform prefix index and the representatives enter through the
averaged label (`avgLabel_reps`), not as further sampled coordinates. Corollary 6.2 is not
re-instantiated here (it is stated for measures; the PMF ↔ measure bridge is not built).
-/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability
open scoped ENNReal

noncomputable section

lemma Ex_indicator_eq {β : Type*} (p : PMF β) (A : Set β) [DecidablePred (· ∈ A)] :
    Ex p (fun x => if x ∈ A then 1 else 0) = p.toOuterMeasure A := by
  unfold Ex
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

lemma Ex_le_const {β : Type*} (p : PMF β) {f : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, f x ≤ c) :
    Ex p f ≤ c :=
  (Ex_mono p h).trans (le_of_eq (Ex_const p c))

/-- `x e^{−x} ≤ 1`. -/
lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h := Real.add_one_le_exp x
  have hp := Real.exp_pos (-x)
  have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- **Choice of `L`.** With `c > 0`, `n ≥ 1`, `δ₂ > 0` and
`L ≥ 2c · log(2c(n−1)/δ₂)` (and `L ≥ 0`), `(n − 1) L e^{−L/c} ≤ δ₂`. -/
theorem L_choice {c n δ₂ L : ℝ} (hc : 0 < c) (hn : 1 ≤ n) (hδ : 0 < δ₂) (_hL0 : 0 ≤ L)
    (hL : 2 * c * Real.log (2 * c * (n - 1) / δ₂) ≤ L) :
    (n - 1) * L * Real.exp (-(L / c)) ≤ δ₂ := by
  rcases eq_or_lt_of_le hn with heq | hlt
  · rw [← heq]; simp; linarith
  have hn1 : 0 < n - 1 := by linarith
  -- `e^{−L/(2c)} ≤ δ₂ / (2c(n−1))`
  have hpos : 0 < 2 * c * (n - 1) / δ₂ := by positivity
  have h1 : Real.exp (-(L / (2 * c))) ≤ δ₂ / (2 * c * (n - 1)) := by
    have hlog : Real.log (2 * c * (n - 1) / δ₂) ≤ L / (2 * c) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc Real.exp (-(L / (2 * c))) ≤ Real.exp (-Real.log (2 * c * (n - 1) / δ₂)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = δ₂ / (2 * c * (n - 1)) := by
          rw [Real.exp_neg, Real.exp_log hpos, inv_div]
  -- `L e^{−L/(2c)} ≤ 2c`
  have h2 : L * Real.exp (-(L / (2 * c))) ≤ 2 * c := by
    have := mul_exp_neg_le_one (L / (2 * c))
    have e : L * Real.exp (-(L / (2 * c))) = 2 * c * (L / (2 * c) * Real.exp (-(L / (2 * c)))) := by
      field_simp
    rw [e]; nlinarith
  have hsplit : Real.exp (-(L / c)) = Real.exp (-(L / (2 * c))) * Real.exp (-(L / (2 * c))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [hsplit]
  have he := Real.exp_pos (-(L / (2 * c)))
  calc (n - 1) * L * (Real.exp (-(L / (2 * c))) * Real.exp (-(L / (2 * c))))
      = (n - 1) * (L * Real.exp (-(L / (2 * c)))) * Real.exp (-(L / (2 * c))) := by ring
    _ ≤ (n - 1) * (2 * c) * (δ₂ / (2 * c * (n - 1))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hn1.le) h1 he.le (by positivity)
    _ = δ₂ := by field_simp

variable {V E O S : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]

variable (G : Multigraph V E) (L : ℕ) {ord : V → ℕ} (hinj : Function.Injective ord)
  (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hV : 1 < Fintype.card V)
  (μS : PMF S) (Uof : S → ℝ) (hpos : ∀ s, 0 < Uof s)

/-- A good scale: `λ < U < 32λ`. -/
def GoodScale (s : S) : Prop := G.minCut < Uof s ∧ Uof s < 32 * G.minCut

/-- The prefix length at scale `s`. -/
def kOf (s : S) : ℕ := ⌊199 * (L * G.minCut / Uof s) / 400⌋₊

/-- **The joint law**: scale, then the forest-completion process at that scale. -/
def joint : PMF (S × PState E) :=
  μS.bind fun s => (lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
    ((Fintype.card V - 1) * L)).map fun st => (s, st)

/-- The bad event: the scale is not good, or the prefix of `k` forests is incomplete. -/
def Bad (p : S × PState E) : Prop :=
  ¬GoodScale G Uof p.1 ∨ 0 < deficit G p.2 (kOf G L Uof p.1)

/-- **Error bound on the joint space.** -/
theorem joint_bad (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L) {δ₁ : ℝ}
    (hδ1 : Ex μS (fun s => if GoodScale G Uof s then 0 else 1) ≤ ENNReal.ofReal δ₁) :
    Ex (joint G L hinj hloop hsimple hV μS Uof hpos)
        (fun p => if Bad G L Uof p then 1 else 0) ≤
      ENNReal.ofReal δ₁ + ENNReal.ofReal (((Fintype.card V : ℝ) - 1) * L *
        Real.exp (-(L / 5120000))) := by
  set β : ℝ := ((Fintype.card V : ℝ) - 1) * L * Real.exp (-(L / 5120000))
  have hn1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
    linarith
  -- the conditional bound at each scale
  have hinner : ∀ s, Ex (lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
      ((Fintype.card V - 1) * L)) (fun st => if Bad G L Uof (s, st) then 1 else 0) ≤
      (if GoodScale G Uof s then 0 else 1) + ENNReal.ofReal β := by
    intro s
    by_cases hg : GoodScale G Uof s
    · simp only [hg, ite_true, zero_add]
      have hle : Ex (lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
          ((Fintype.card V - 1) * L)) (fun st => if Bad G L Uof (s, st) then 1 else 0) ≤
          Ex (lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
          ((Fintype.card V - 1) * L))
            (fun st => if st ∈ {st | 0 < deficit G st (kOf G L Uof s)} then 1 else 0) := by
        refine Ex_mono _ fun st => ?_
        by_cases hb : 0 < deficit G st (kOf G L Uof s)
        · have hm : st ∈ {st | 0 < deficit G st (kOf G L Uof s)} := hb
          rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
          split_ifs <;> simp
        · have h1 : ¬Bad G L Uof (s, st) := by simp [Bad, hg, hb]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
          exact zero_le
      refine hle.trans ?_
      rw [Ex_indicator_eq]
      obtain ⟨hA, hkL⟩ := scale_window hlam hg.1 hg.2 hL
      have hpb := prefix_bound_6_3 hinj hloop hsimple hMA hV (hpos s) hg.1.le L hkL
      refine hpb.trans (ENNReal.ofReal_le_ofReal ?_)
      -- `k ≤ L` and `A ≥ L/32`
      have hk : ((⌊199 * (L * G.minCut / Uof s) / 400⌋₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast hkL
      have hU := hpos s
      have hAL : (L : ℝ) / 5120000 ≤ (L * G.minCut / Uof s) / 160000 := by
        have : (L : ℝ) / 32 ≤ L * G.minCut / Uof s := by
          rw [le_div_iff₀ hU]
          have := hg.2
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          nlinarith
        linarith
      have hexp : Real.exp (-((L * G.minCut / Uof s) / 160000)) ≤ Real.exp (-(L / 5120000)) :=
        Real.exp_le_exp.2 (by linarith)
      have he := Real.exp_pos (-((L * G.minCut / Uof s) / 160000))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hk hn1) hexp he.le
        (mul_nonneg hn1 (Nat.cast_nonneg _))
    · simp only [hg, ite_false]
      have h1 : ∀ st : PState E, (if Bad G L Uof (s, st) then (1 : ℝ≥0∞) else 0) ≤ 1 := by
        intro st; split_ifs <;> simp
      exact (Ex_le_const _ h1).trans le_self_add
  unfold joint
  rw [Ex_bind]
  calc ∑' s, μS s * Ex ((lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
        ((Fintype.card V - 1) * L)).map fun st => (s, st)) (fun p => if Bad G L Uof p then 1 else 0)
      ≤ ∑' s, μS s * ((if GoodScale G Uof s then 0 else 1) + ENNReal.ofReal β) := by
        refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
        rw [Ex_map]; exact hinner s
    _ = Ex μS (fun s => if GoodScale G Uof s then 0 else 1) + ENNReal.ofReal β := by
        unfold Ex; simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ENNReal.ofReal δ₁ + ENNReal.ofReal β := add_le_add hδ1 le_rfl

/-- **Label bound on the joint space**: `E[1_{good} · average label] ≤ 101/(50λ) ∑ c_a z_a`. -/
theorem joint_label (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (pair : O → E) (c z : O → ℝ) [Fintype O] [DecidableEq O]
    (hc : ∀ a, 0 < c a) (hz0 : ∀ a, 0 ≤ z a) (hz1 : ∀ a, z a ≤ 1)
    (hcap : ∀ e, G.cap e = pcap pair c e) :
    Ex (joint G L hinj hloop hsimple hV μS Uof hpos)
        (fun p => if GoodScale G Uof p.1 then
          (∑ j ∈ range (kOf G L Uof p.1), ∑ e ∈ p.2.acc j,
            ENNReal.ofReal (∑ a, repProb pair c e a * z a)) / (kOf G L Uof p.1) else 0) ≤
      ENNReal.ofReal (101 / (50 * G.minCut) * ∑ a, c a * z a) := by
  set B := ENNReal.ofReal (101 / (50 * G.minCut) * ∑ a, c a * z a)
  have hinner : ∀ s, Ex (lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
      ((Fintype.card V - 1) * L)) (fun st => if GoodScale G Uof s then
        (∑ j ∈ range (kOf G L Uof s), ∑ e ∈ st.acc j,
          ENNReal.ofReal (∑ a, repProb pair c e a * z a)) / (kOf G L Uof s) else 0) ≤ B := by
    intro s
    by_cases hg : GoodScale G Uof s
    · simp only [hg, ite_true]
      obtain ⟨hA, hkL⟩ := scale_window hlam hg.1 hg.2 hL
      exact (lemma_6_1_fixed_scale G L pair c z hc hz0 hz1 hcap hinj hloop hsimple hMA hV
        (hpos s) hg.1.le hlam hA hkL).1
    · simp only [hg, ite_false]
      exact (Ex_le_const _ fun _ => le_rfl).trans (zero_le)
  unfold joint
  rw [Ex_bind]
  calc ∑' s, μS s * Ex ((lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
        ((Fintype.card V - 1) * L)).map fun st => (s, st)) _
      ≤ ∑' s, μS s * B := by
        refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
        rw [Ex_map]; exact hinner s
    _ = B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Lemma 6.1's error with the explicit choice of `L`.** -/
theorem joint_bad_le (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    {δ₁ δ₂ : ℝ} (hδ2 : 0 < δ₂)
    (hδ1 : Ex μS (fun s => if GoodScale G Uof s then 0 else 1) ≤ ENNReal.ofReal δ₁)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / δ₂) ≤ L) :
    Ex (joint G L hinj hloop hsimple hV μS Uof hpos)
        (fun p => if Bad G L Uof p then 1 else 0) ≤ ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ := by
  refine (joint_bad G L hinj hloop hsimple hV μS Uof hpos hMA hlam hL hδ1).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV.le
  exact L_choice (by norm_num) hn hδ2 (Nat.cast_nonneg L) hLc

end

end ExactMinCut.Section06

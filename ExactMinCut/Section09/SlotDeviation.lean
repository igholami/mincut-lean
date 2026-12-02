import Mathlib
import ExactMinCut.Probability.StoppedPoisson
import ExactMinCut.Section09.Numerics

/-!
# Lemma 9.4 in slot form: uniform count deviations

Paper reference: §9.3, Lemma 9.4: "Let `N` be a counting process whose jumps have size one, and let
`A` be the continuous integral of its conditional arrival rate … Suppose `A` remains at most `v`
through the remaining horizon. For a positive `u` at most `2v`,
`P[∃s : N(s) − A(s) ≥ u] ≤ e^{−u²/(4v)}`, `P[∃s : N(s) − A(s) ≤ −u] ≤ e^{−u²/(4v)}`."

**Slot form.** The occurrences are generated slot by slot (a slot = one original edge in one grid
cell, in processing order); slot outcomes are Poisson counts whose means and acceptance budgets
may depend on the revealed history (`SlotSpec`).

* Lower deviation of an accepted count (`slot_lower_deviation`): with `S = ∑ min(X, κ)` and the
  credited compensator `A = ∑ m · 1[X < κ]` (the mean of slots whose edge is still external
  afterwards, as used in (16) and (21)), if `A ≤ v` along every history then
  `P[∃ prefix, S ≤ A − u] ≤ e^{−u²/(4v)}`.
* Upper deviation of a plain count (`slot_upper_deviation`): with `Z = ∑_{counted} X` and
  `M = ∑_{counted} m`, if `M ≤ v` then `P[∃ prefix, Z ≥ M + u] ≤ e^{−u²/(4v)}`.

Both follow from Ville's inequality (`Probability/Ville.lean`) applied to the exponential
factors of `Probability/StoppedPoisson.lean`, with `θ = u/(2v)` and the Taylor bounds of
`Section09/Numerics.lean`.
-/

namespace ExactMinCut.Section09

open Real ExactMinCut.Probability ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

/-- History-dependent slot means, acceptance budgets, and counted-slot flags. -/
structure SlotSpec where
  mean : List ℕ → ℝ≥0
  budget : List ℕ → ℕ
  counted : List ℕ → Prop

/-- The law of the next slot outcome. -/
def slotLaw (σ : SlotSpec) : List ℕ → PMF ℕ := fun h => poisPMF (σ.mean h)

/-- Accumulate a per-step quantity along a history. -/
def Acc (g : List ℕ → ℕ → ℝ) (h : List ℕ) : ℝ :=
  (h.foldl (fun (s : List ℕ × ℝ) x => (s.1 ++ [x], s.2 + g s.1 x)) ([], 0)).2

lemma Acc_fst (g : List ℕ → ℕ → ℝ) (h : List ℕ) :
    (h.foldl (fun (s : List ℕ × ℝ) x => (s.1 ++ [x], s.2 + g s.1 x)) ([], 0)).1 = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih => rw [List.foldl_append]; simp [ih]

lemma Acc_nil (g : List ℕ → ℕ → ℝ) : Acc g [] = 0 := rfl

lemma Acc_snoc (g : List ℕ → ℕ → ℝ) (h : List ℕ) (x : ℕ) : Acc g (h ++ [x]) = Acc g h + g h x := by
  unfold Acc; rw [List.foldl_append]; simp [Acc_fst]

lemma Acc_nonneg {g : List ℕ → ℕ → ℝ} (hg : ∀ h x, 0 ≤ g h x) (h : List ℕ) : 0 ≤ Acc g h := by
  induction h using List.reverseRecOn with
  | nil => rw [Acc_nil]
  | append_singleton h x ih => rw [Acc_snoc]; linarith [hg h x]

/-- The running product of `exp ∘ g` is `exp` of the accumulated sum. -/
lemma Mof_exp (g : List ℕ → ℕ → ℝ) (h : List ℕ) :
    Mof (fun h x => ENNReal.ofReal (exp (g h x))) h = ENNReal.ofReal (exp (Acc g h)) := by
  induction h using List.reverseRecOn with
  | nil => simp [Mof_nil, Acc_nil]
  | append_singleton h x ih =>
    rw [Mof_snoc, ih, Acc_snoc, exp_add, ENNReal.ofReal_mul (exp_pos _).le]

/-- Expectation of `ofReal ∘ f` under a Poisson law, from a real `HasSum`. -/
lemma Ex_poisson_ofReal {m : ℝ≥0} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) {T : ℝ}
    (hT : HasSum (fun x => pp m x * f x) T) :
    Ex (poisPMF m) (fun x => ENNReal.ofReal (f x)) = ENNReal.ofReal T := by
  unfold Ex
  have hx : ∀ x, poisPMF m x * ENNReal.ofReal (f x) = ENNReal.ofReal (pp m x * f x) := fun x => by
    rw [poisPMF_apply, ENNReal.ofReal_mul (pp_nonneg m.coe_nonneg x)]
  rw [tsum_congr hx, ← ENNReal.ofReal_tsum_of_nonneg
    (fun x => mul_nonneg (pp_nonneg m.coe_nonneg x) (hf x)) hT.summable, hT.tsum_eq]

/-- `ofReal (e^a) * P ≤ 1` gives `P ≤ e^{−a}`. -/
lemma le_exp_neg_of_mul_le {a : ℝ} {P : ℝ≥0∞} (h : ENNReal.ofReal (exp a) * P ≤ 1) :
    P ≤ ENNReal.ofReal (exp (-a)) := by
  have hpos : ENNReal.ofReal (exp a) ≠ 0 := by simp [exp_pos]
  have hfin : ENNReal.ofReal (exp a) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [exp_neg, ENNReal.ofReal_inv_of_pos (exp_pos a)]
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact h

variable (σ : SlotSpec)

open Classical in
/-- Accepted count `S = ∑ min(X, κ)`. -/
def Scount : List ℕ → ℝ := Acc fun h x => (min x (σ.budget h) : ℕ)

open Classical in
/-- Credited compensator `A = ∑ m · 1[X < κ]`. -/
def Acred : List ℕ → ℝ := Acc fun h x => (σ.mean h : ℝ) * (if x < σ.budget h then 1 else 0)

open Classical in
/-- Plain count of counted slots. -/
def Zcount : List ℕ → ℝ := Acc fun h x => if σ.counted h then (x : ℝ) else 0

open Classical in
/-- Its mean. -/
def Mmean : List ℕ → ℝ := Acc fun h _ => if σ.counted h then (σ.mean h : ℝ) else 0

open Classical in
/-- **Lemma 9.4, lower deviation (slot form).** -/
theorem slot_lower_deviation {u v : ℝ} (hu : 0 < u) (huv : u ≤ 2 * v)
    (hA : ∀ h, Acred σ h ≤ v) (n : ℕ) :
    Ex (hist (slotLaw σ) n)
        (fun h => if ∃ j ≤ h.length, Scount σ (h.take j) ≤ Acred σ (h.take j) - u then 1 else 0) ≤
      ENNReal.ofReal (exp (-(u ^ 2 / (4 * v)))) := by
  have hv : 0 < v := by linarith
  set θ := u / (2 * v)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one (by positivity)]; exact huv
  set g : List ℕ → ℕ → ℝ := fun h x => -θ * ((min x (σ.budget h) : ℕ) : ℝ) +
    (1 - exp (-θ)) * (σ.mean h : ℝ) * (if x < σ.budget h then 1 else 0)
  have hgAcc : ∀ h, Acc g h = -θ * Scount σ h + (1 - exp (-θ)) * Acred σ h := by
    intro h
    induction h using List.reverseRecOn with
    | nil => simp [Acc_nil, Scount, Acred]
    | append_singleton h x ih =>
      simp only [Scount, Acred] at ih ⊢
      rw [Acc_snoc, Acc_snoc, Acc_snoc, ih]; simp only [g]; ring
  set F : List ℕ → ℕ → ℝ≥0∞ := fun h x => ENNReal.ofReal (exp (g h x))
  have hF : ∀ h, Ex (slotLaw σ h) (F h) ≤ 1 := by
    intro h
    have hs := stopped_lower_factor hθ0 (σ.mean h).coe_nonneg (σ.budget h)
    have hE := Ex_poisson_ofReal (m := σ.mean h) (f := lowerFac θ (σ.mean h) (σ.budget h))
      (fun x => by unfold lowerFac; positivity) hs.1
    have hFeq : F h = fun x => ENNReal.ofReal (lowerFac θ (σ.mean h) (σ.budget h) x) := rfl
    rw [show slotLaw σ h = poisPMF (σ.mean h) from rfl, hFeq, hE]
    exact ENNReal.ofReal_le_one.2 hs.2
  set c := ENNReal.ofReal (exp (u ^ 2 / (4 * v)))
  have hville := ville F hF c n
  have hsub : ∀ h : List ℕ, (if ∃ j ≤ h.length, Scount σ (h.take j) ≤ Acred σ (h.take j) - u
      then (1 : ℝ≥0∞) else 0) ≤ if Reached F c h then 1 else 0 := by
    intro h
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      obtain ⟨j, hj, hS⟩ := h1
      refine ⟨j, hj, ?_⟩
      simp only [F]
      rw [Mof_exp, hgAcc]
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.2
      have hA0 : 0 ≤ Acred σ (h.take j) := Acc_nonneg (fun h x => by
        split_ifs <;> simp) _
      have hAv := hA (h.take j)
      have hq1 := exp_neg_sub_one_add_le_sq hθ0 hθ1
      have hq0 : 0 ≤ exp (-θ) - 1 + θ := by have := add_one_le_exp (-θ); linarith
      have hkey := lemma_9_4_exponent (u := u) hv
      have h1 : -θ * Scount σ (h.take j) ≥ -θ * (Acred σ (h.take j) - u) :=
        by nlinarith
      have h2 : (exp (-θ) - 1 + θ) * Acred σ (h.take j) ≤ θ ^ 2 * v := by
        calc (exp (-θ) - 1 + θ) * Acred σ (h.take j) ≤ θ ^ 2 * Acred σ (h.take j) :=
              mul_le_mul_of_nonneg_right hq1 hA0
          _ ≤ θ ^ 2 * v := mul_le_mul_of_nonneg_left hAv (by positivity)
      have : θ * u - θ ^ 2 * v = u ^ 2 / (4 * v) := hkey
      nlinarith
    · exact zero_le
    · exact le_rfl
  have hle := Ex_mono (hist (slotLaw σ) n) hsub
  refine le_trans hle (le_exp_neg_of_mul_le ?_)
  exact hville

open Classical in
/-- **Lemma 9.4, upper deviation of a plain count (slot form).** -/
theorem slot_upper_deviation {u v : ℝ} (hu : 0 < u) (huv : u ≤ 2 * v)
    (hM : ∀ h, Mmean σ h ≤ v) (n : ℕ) :
    Ex (hist (slotLaw σ) n)
        (fun h => if ∃ j ≤ h.length, Mmean σ (h.take j) + u ≤ Zcount σ (h.take j) then 1 else 0) ≤
      ENNReal.ofReal (exp (-(u ^ 2 / (4 * v)))) := by
  have hv : 0 < v := by linarith
  set θ := u / (2 * v)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one (by positivity)]; exact huv
  set g : List ℕ → ℕ → ℝ := fun h x =>
    if σ.counted h then θ * (x : ℝ) - (exp θ - 1) * (σ.mean h : ℝ) else 0
  have hgAcc : ∀ h, Acc g h = θ * Zcount σ h - (exp θ - 1) * Mmean σ h := by
    intro h
    induction h using List.reverseRecOn with
    | nil => simp [Acc_nil, Zcount, Mmean]
    | append_singleton h x ih =>
      simp only [Zcount, Mmean] at ih ⊢
      rw [Acc_snoc, Acc_snoc, Acc_snoc, ih]; simp only [g]; split_ifs <;> ring
  set F : List ℕ → ℕ → ℝ≥0∞ := fun h x => ENNReal.ofReal (exp (g h x))
  have hF : ∀ h, Ex (slotLaw σ h) (F h) ≤ 1 := by
    intro h
    simp only [F, slotLaw, g]
    split_ifs with hc
    · set m : ℝ := (σ.mean h : ℝ) with hmdef
      have hm0 : 0 ≤ m := (σ.mean h).coe_nonneg
      have hs := poisson_mgf hm0 (exp_pos θ).le
      have hs' : HasSum (fun x : ℕ => pp m x * exp (θ * (x : ℝ) - (exp θ - 1) * m)) 1 := by
        have h2 := hs.mul_right (exp (-((exp θ - 1) * m)))
        have h3 : exp ((exp θ - 1) * m) * exp (-((exp θ - 1) * m)) = 1 := by
          rw [← exp_add]; simp
        rw [h3] at h2
        convert h2 using 1
        funext x
        rw [show θ * (x : ℝ) - (exp θ - 1) * m = (x : ℝ) * θ + -((exp θ - 1) * m) by ring,
          exp_add, exp_nat_mul]
        ring
      have hE := Ex_poisson_ofReal (m := σ.mean h)
        (f := fun x : ℕ => exp (θ * (x : ℝ) - (exp θ - 1) * m)) (fun x => (exp_pos _).le) hs'
      rw [hE]; simp
    · simp only [exp_zero, ENNReal.ofReal_one, Ex_const, le_refl]
  set c := ENNReal.ofReal (exp (u ^ 2 / (4 * v)))
  have hville := ville F hF c n
  have hsub : ∀ h : List ℕ, (if ∃ j ≤ h.length, Mmean σ (h.take j) + u ≤ Zcount σ (h.take j)
      then (1 : ℝ≥0∞) else 0) ≤ if Reached F c h then 1 else 0 := by
    intro h
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      obtain ⟨j, hj, hZ⟩ := h1
      refine ⟨j, hj, ?_⟩
      simp only [F]
      rw [Mof_exp, hgAcc]
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.2
      have hM0 : 0 ≤ Mmean σ (h.take j) := Acc_nonneg (fun h x => by
        split_ifs <;> simp) _
      have hMv := hM (h.take j)
      have hq1 := exp_sub_one_sub_le_sq hθ0 hθ1
      have hkey := lemma_9_4_exponent (u := u) hv
      have h2 : (exp θ - 1 - θ) * Mmean σ (h.take j) ≤ θ ^ 2 * v := by
        calc (exp θ - 1 - θ) * Mmean σ (h.take j) ≤ θ ^ 2 * Mmean σ (h.take j) :=
              mul_le_mul_of_nonneg_right hq1 hM0
          _ ≤ θ ^ 2 * v := mul_le_mul_of_nonneg_left hMv (by positivity)
      have : θ * u - θ ^ 2 * v = u ^ 2 / (4 * v) := hkey
      nlinarith
    · exact zero_le
    · exact le_rfl
  have hle := Ex_mono (hist (slotLaw σ) n) hsub
  exact le_trans hle (le_exp_neg_of_mul_le hville)

end

end ExactMinCut.Section09

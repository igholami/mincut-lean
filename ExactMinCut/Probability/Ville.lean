import Mathlib

/-!
# A maximal inequality for products of predictable factors (Ville)

Paper reference: §9.3, proof of Lemma 9.4: "Each process is nonnegative and has conditional expected
future value at most its present value … Stop the relevant process when it first reaches the
displayed threshold, and also at a bounded horizon. Its stopped expectation is at most one … Nonneg-
ativity therefore bounds the probability of reaching the threshold by its reciprocal."

**Setting.** A sequential process: given the history `h : List X`, the next outcome has law
`P h : PMF X`. A nonnegative factor `F h x` is attached to each step, with conditional mean at most
one: `∑ₓ P h x · F h x ≤ 1`. The running product along a history is `Mof F h`.

* `ville`: for every `c` and horizon `n`, `c · P[∃ j ≤ n, Mof F (h.take j) ≥ c] ≤ 1`.
-/

namespace ExactMinCut.Probability

open scoped ENNReal

noncomputable section

variable {X : Type*}

/-- Expectation of an `ℝ≥0∞`-valued function under a PMF. -/
def Ex {β : Type*} (μ : PMF β) (f : β → ℝ≥0∞) : ℝ≥0∞ := ∑' b, μ b * f b

lemma Ex_bind {α β : Type*} (μ : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    Ex (μ.bind k) f = ∑' a, μ a * Ex (k a) f := by
  unfold Ex
  simp only [PMF.bind_apply]
  simp_rw [ENNReal.tsum_mul_right.symm]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => by ring

lemma Ex_map {α β : Type*} (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    Ex (μ.map g) f = Ex μ (f ∘ g) := by
  unfold Ex
  simp only [PMF.map_apply]
  simp_rw [ENNReal.tsum_mul_right.symm]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb
    simp [hb]

lemma Ex_pure {α : Type*} (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  unfold Ex
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hb]

lemma Ex_mono {α : Type*} (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : Ex μ f ≤ Ex μ g :=
  ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _

lemma Ex_const {α : Type*} (μ : PMF α) (c : ℝ≥0∞) : Ex μ (fun _ => c) = c := by
  unfold Ex; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

variable (P : List X → PMF X)

/-- The law of the first `n` outcomes. -/
def hist : ℕ → PMF (List X)
  | 0 => PMF.pure []
  | n + 1 => (hist n).bind fun h => (P h).map fun x => h ++ [x]

/-- Running product of the factors along a history. -/
def Mof (F : List X → X → ℝ≥0∞) (h : List X) : ℝ≥0∞ :=
  (h.foldl (fun (s : List X × ℝ≥0∞) x => (s.1 ++ [x], s.2 * F s.1 x)) ([], 1)).2

lemma foldl_fst (F : List X → X → ℝ≥0∞) (h : List X) :
    (h.foldl (fun (s : List X × ℝ≥0∞) x => (s.1 ++ [x], s.2 * F s.1 x)) ([], 1)).1 = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih => rw [List.foldl_append]; simp [ih]

lemma Mof_nil (F : List X → X → ℝ≥0∞) : Mof F [] = 1 := rfl

lemma Mof_snoc (F : List X → X → ℝ≥0∞) (h : List X) (x : X) :
    Mof F (h ++ [x]) = Mof F h * F h x := by
  unfold Mof
  rw [List.foldl_append]
  simp [foldl_fst]

/-- The threshold has been reached along `h`. -/
def Reached (F : List X → X → ℝ≥0∞) (c : ℝ≥0∞) (h : List X) : Prop :=
  ∃ j ≤ h.length, c ≤ Mof F (h.take j)

lemma reached_snoc (F : List X → X → ℝ≥0∞) (c : ℝ≥0∞) (h : List X) (x : X) :
    Reached F c (h ++ [x]) ↔ Reached F c h ∨ c ≤ Mof F (h ++ [x]) := by
  constructor
  · rintro ⟨j, hj, hc⟩
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j (h.length + 1) with hlt | hge
    · left
      refine ⟨j, by omega, ?_⟩
      rwa [List.take_append_of_le_length (by omega)] at hc
    · right
      have : j = h.length + 1 := by omega
      subst this
      rwa [List.take_of_length_le (by simp)] at hc
  · rintro (⟨j, hj, hc⟩ | hc)
    · refine ⟨j, by simp; omega, ?_⟩
      rwa [List.take_append_of_le_length hj]
    · exact ⟨h.length + 1, by simp, by rwa [List.take_of_length_le (by simp)]⟩

variable {P}

open Classical in
/-- **Ville's maximal inequality** for products of predictable factors with conditional mean at
most one: `c · P[the product reaches c by step n] ≤ 1`. -/
theorem ville (F : List X → X → ℝ≥0∞) (hF : ∀ h, Ex (P h) (F h) ≤ 1) (c : ℝ≥0∞) (n : ℕ) :
    c * Ex (hist P n) (fun h => if Reached F c h then 1 else 0) ≤ 1 := by
  -- the stopped quantity `G = c` on the event, `M` otherwise, has expectation at most one
  set G : List X → ℝ≥0∞ := fun h => if Reached F c h then c else Mof F h
  have hG : ∀ n, Ex (hist P n) G ≤ 1 := by
    intro n
    induction n with
    | zero =>
      simp only [hist, Ex_pure, G]
      by_cases hc : c ≤ 1
      · split_ifs <;> simp [Mof_nil, hc]
      · have : ¬Reached F c [] := by
          rintro ⟨j, hj, hcj⟩
          simp at hj; subst hj; simp [Mof_nil] at hcj; exact hc hcj
        simp [this, Mof_nil]
    | succ n ih =>
      rw [hist, Ex_bind]
      refine le_trans (ENNReal.tsum_le_tsum fun h => mul_le_mul_right ?_ _) ih
      rw [Ex_map]
      by_cases hr : Reached F c h
      · have : ∀ x, G (h ++ [x]) = c := fun x => by
          simp only [G]; rw [ite_eq_left ((reached_snoc F c h x).2 (Or.inl hr))]
        simp only [Function.comp_def, this, Ex_const, G, ite_eq_left hr, le_refl]
      · have hle : ∀ x, G (h ++ [x]) ≤ Mof F h * F h x := by
          intro x
          simp only [G]
          split_ifs with hx
          · rcases (reached_snoc F c h x).1 hx with h1 | h1
            · exact absurd h1 hr
            · rwa [Mof_snoc] at h1
          · rw [Mof_snoc]
        calc Ex (P h) (G ∘ fun x => h ++ [x]) ≤ Ex (P h) (fun x => Mof F h * F h x) :=
              Ex_mono _ hle
          _ = Mof F h * Ex (P h) (F h) := by
              unfold Ex; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun x => by ring
          _ ≤ Mof F h * 1 := mul_le_mul_right (hF h) _
          _ = G h := by simp [G, hr]
  calc c * Ex (hist P n) (fun h => if Reached F c h then 1 else 0)
      = Ex (hist P n) (fun h => if Reached F c h then c else 0) := by
        unfold Ex; rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun h => by simp only; split_ifs <;> ring
    _ ≤ Ex (hist P n) G := Ex_mono _ fun h => by simp only [G]; split_ifs <;> simp
    _ ≤ 1 := hG n

end

end ExactMinCut.Probability

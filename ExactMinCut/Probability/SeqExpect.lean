import Mathlib
import ExactMinCut.Probability.Ville

/-!
# Expectations of accumulated per-step quantities in a sequential process

Used for the integrated drift in the proof of Lemma 9.3 (§9.2): "Apply Lemma 9.2 to every `g_a` and
take expectations in the evolution of the exponentially weighted potential."

* `AccE f h = ∑_k f (h.take k) (h k)` (in `ℝ≥0∞`), with `AccE_snoc`.
* `Ex_hist_succ_AccE`: `E_{n+1}[AccE f] = E_n[AccE f] + E_n[E_{P h}[f h]]`.
* `Ex_AccE_mono`: if every step has `E[f h] ≤ E[g h]`, then `E[AccE f] ≤ E[AccE g]`.
-/

namespace ExactMinCut.Probability

open scoped ENNReal

noncomputable section

variable {X : Type*}

/-- Accumulated sum of per-step quantities. -/
def AccE (f : List X → X → ℝ≥0∞) (h : List X) : ℝ≥0∞ :=
  (h.foldl (fun (s : List X × ℝ≥0∞) x => (s.1 ++ [x], s.2 + f s.1 x)) ([], 0)).2

lemma AccE_fst (f : List X → X → ℝ≥0∞) (h : List X) :
    (h.foldl (fun (s : List X × ℝ≥0∞) x => (s.1 ++ [x], s.2 + f s.1 x)) ([], 0)).1 = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih => rw [List.foldl_append]; simp [ih]

lemma AccE_nil (f : List X → X → ℝ≥0∞) : AccE f [] = 0 := rfl

lemma AccE_snoc (f : List X → X → ℝ≥0∞) (h : List X) (x : X) :
    AccE f (h ++ [x]) = AccE f h + f h x := by
  unfold AccE; rw [List.foldl_append]; simp [AccE_fst]

lemma Ex_add {β : Type*} (μ : PMF β) (f g : β → ℝ≥0∞) :
    Ex μ (fun b => f b + g b) = Ex μ f + Ex μ g := by
  unfold Ex; simp_rw [mul_add]; exact ENNReal.tsum_add

variable (P : List X → PMF X)

theorem Ex_hist_succ_AccE (f : List X → X → ℝ≥0∞) (n : ℕ) :
    Ex (hist P (n + 1)) (AccE f) =
      Ex (hist P n) (AccE f) + Ex (hist P n) (fun h => Ex (P h) (f h)) := by
  rw [hist, Ex_bind, ← Ex_add]
  refine tsum_congr fun h => ?_
  congr 1
  rw [Ex_map]
  simp only [Function.comp_def, AccE_snoc]
  rw [Ex_add, Ex_const]

/-- **Monotonicity of accumulated expectations.** -/
theorem Ex_AccE_mono (f g : List X → X → ℝ≥0∞) (hfg : ∀ h, Ex (P h) (f h) ≤ Ex (P h) (g h))
    (n : ℕ) : Ex (hist P n) (AccE f) ≤ Ex (hist P n) (AccE g) := by
  induction n with
  | zero => simp [hist, Ex_pure, AccE_nil]
  | succ n ih =>
    rw [Ex_hist_succ_AccE, Ex_hist_succ_AccE]
    exact add_le_add ih (Ex_mono _ hfg)

end

end ExactMinCut.Probability

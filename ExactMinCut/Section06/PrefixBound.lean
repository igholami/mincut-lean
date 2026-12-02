import Mathlib
import ExactMinCut.Section06.Certificate
import ExactMinCut.Section06.ForestCompletion
import ExactMinCut.Section06.Numerics

/-!
# The incomplete-prefix bound of §6.3 for the certificate sampler

Paper reference: §6.3: "Use the clipped capacities at `U` and pad their total to `(n−1)U` with a
dummy. … make exactly `(n−1)L` fresh independent choices … `p = λ/(2(n−1)U)` … `A = Lλ/U`,
`k = ⌊199A/400⌋` … `P[D_k((n−1)L) > 0] ≤ (n−1) k e^{−A/160000}`."

* `certPMF`: the choice law `c_U(e)/((n−1)U)` per pair, the rest on the dummy; a probability law by
  the total bound of (3).
* `certPMF_cut`: every cut has mass at least `λ/((n−1)U)` when `U ≥ λ` (the lower bound of (3)).
* `prefix_bound_6_3` (**the display of §6.3**): conditional on a scale `U ≥ λ`, after `(n−1)L`
  choices the first `k = ⌊199A/400⌋` forests span except with probability at most
  `(n−1) k e^{−A/160000}`.
-/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph
open scoped ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]

variable {G : Multigraph V E} {ord : V → ℕ}

/-- The certificate choice law at scale `U`. -/
def certPMF (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Simple G) (hV : 1 < Fintype.card V) {U : ℝ} (hU : 0 < U) : PMF (Option E) :=
  PMF.ofFintype (fun o => match o with
    | some e => ENNReal.ofReal (clipped G ord U e / (((Fintype.card V : ℝ) - 1) * U))
    | none => ENNReal.ofReal (1 - ∑ e, clipped G ord U e / (((Fintype.card V : ℝ) - 1) * U))) (by
    have hn : (0 : ℝ) < ((Fintype.card V : ℝ) - 1) * U := by
      have : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
      nlinarith
    have hsum : ∑ e, clipped G ord U e / (((Fintype.card V : ℝ) - 1) * U) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hn]
      exact total_le hinj hloop hsimple hU.le
    rw [Fintype.sum_option]
    simp only
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => div_nonneg (clipped_nonneg U e) hn.le),
      ← ENNReal.ofReal_add (by linarith) (Finset.sum_nonneg fun e _ =>
        div_nonneg (clipped_nonneg U e) hn.le)]
    rw [sub_add_cancel, ENNReal.ofReal_one])

lemma certPMF_some (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Simple G) (hV : 1 < Fintype.card V) {U : ℝ} (hU : 0 < U) (e : E) :
    (certPMF hinj hloop hsimple hV hU (some e)).toReal =
      clipped G ord U e / (((Fintype.card V : ℝ) - 1) * U) := by
  have hn : (0 : ℝ) < ((Fintype.card V : ℝ) - 1) * U := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
    nlinarith
  simp only [certPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (clipped_nonneg U e) hn.le)

/-- **Cut mass of the certificate law.** -/
theorem certPMF_cut (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Simple G) (hMA : MAOrder G ord) (hV : 1 < Fintype.card V) {U : ℝ} (hU : 0 < U)
    (hUl : G.minCut ≤ U) (S : Finset V) (hS : Multigraph.IsCut S) :
    G.minCut / (((Fintype.card V : ℝ) - 1) * U) ≤
      (weighted (G := G) (certPMF hinj hloop hsimple hV hU)).cutCap S := by
  have hn : (0 : ℝ) < ((Fintype.card V : ℝ) - 1) * U := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
    nlinarith
  have hb : (weighted (G := G) (certPMF hinj hloop hsimple hV hU)).boundary S = G.boundary S := rfl
  unfold Multigraph.cutCap Multigraph.capOf
  rw [hb]
  simp only [weighted]
  simp_rw [certPMF_some hinj hloop hsimple hV hU]
  rw [← Finset.sum_div, div_le_div_iff_of_pos_right hn]
  have h1 := cut_lower hinj hloop hsimple hMA S hU
  have h2 : G.minCut ≤ min U (G.cutCap S) := le_min hUl (G.minCut_le hS)
  linarith

/-- **The incomplete-prefix display of §6.3.** -/
theorem prefix_bound_6_3 (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Simple G) (hMA : MAOrder G ord) (hV : 1 < Fintype.card V) {U : ℝ} (hU : 0 < U)
    (hUl : G.minCut ≤ U) (L : ℕ) (hL : ⌊199 * (L * G.minCut / U) / 400⌋₊ ≤ L) :
    (lawAt G L (certPMF hinj hloop hsimple hV hU) ((Fintype.card V - 1) * L)).toOuterMeasure
        {st | 0 < deficit G st ⌊199 * (L * G.minCut / U) / 400⌋₊} ≤
      ENNReal.ofReal (((Fintype.card V : ℝ) - 1) * ⌊199 * (L * G.minCut / U) / 400⌋₊ *
        Real.exp (-((L * G.minCut / U) / 160000))) := by
  set A := L * G.minCut / U with hA
  set lam' := G.minCut / (((Fintype.card V : ℝ) - 1) * U) with hlam'
  have hn1 : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hn : (0 : ℝ) < ((Fintype.card V : ℝ) - 1) * U := by nlinarith
  have hlam0 : 0 ≤ lam' := div_nonneg G.minCut_nonneg hn.le
  have hp1 : lam' / 2 ≤ 1 := by
    have : lam' ≤ 1 := by
      rw [hlam', div_le_one hn]
      have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
      have : U ≤ ((Fintype.card V : ℝ) - 1) * U := by nlinarith
      linarith
    linarith
  -- `t p = A/2`
  have htp : (((Fintype.card V - 1) * L : ℕ) : ℝ) * (lam' / 2) = A / 2 := by
    have h1 : 1 ≤ Fintype.card V := by omega
    push_cast [Nat.cast_sub h1]
    rw [hlam', hA]
    have hne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
    have hUne : U ≠ 0 := hU.ne'
    field_simp
  have hk : (⌊199 * A / 400⌋₊ : ℝ) ≤ (1 - 1 / 200) *
      ((((Fintype.card V - 1) * L : ℕ) : ℝ) * (lam' / 2)) := by
    rw [htp, ← prefix_below_mean]
    exact Nat.floor_le (by
      have : 0 ≤ A := div_nonneg (mul_nonneg (Nat.cast_nonneg _) G.minCut_nonneg) hU.le
      positivity)
  have h := incomplete_prefix_process hV (certPMF hinj hloop hsimple hV hU) hlam0 hp1
    (certPMF_cut hinj hloop hsimple hMA hV hU hUl) (by norm_num) (by norm_num) hL hk
  rw [htp, chernoff_exponent] at h
  exact h

end

end ExactMinCut.Section06

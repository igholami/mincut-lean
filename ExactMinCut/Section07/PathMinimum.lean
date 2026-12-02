import Mathlib
import ExactMinCut.Section07.Lemma_7_1
import ExactMinCut.Graph.MaxSpanningTree

/-!
# Path minima in a maximum spanning tree (§7, the identity `t^D_e = 1/τ_e`)

Paper reference: §7: "Let `T` be a maximum spanning tree for these priorities … `τ_e = min_{f ∈
T[u,v]} κ_f`, `Z = ∑_e c_e/τ_e` … The equality uses the threshold connectivity property of `T`"
and, in the proof of Lemma 7.1, "`t^D_e = 1/τ_e` … the threshold connectivity property of the
maximum spanning tree".

`Lemma_7_1.lean` stated Lemma 7.1 with the min–max connection time `t_e`. This file discharges the
identification for **every** maximum spanning tree `T` of the real priorities
`w_f = 2^{R_f} c_f` (`priorityWeight`), with `τ_e` the minimum priority over the tree path
`pathSet T u v` (`tau`):

* `joined_heavy_iff_tau`: the endpoints of `e` are joined by pairs of priority `≥ q` iff
  `q ≤ τ_e`;
* `connTime_eq_inv_tau`: `t_e = 1/τ_e`;
* `Zsum_eq_tau`: `Z = ∑_e c_e/τ_e`;
* `Wq_eq_tau`: `W_q = ∑_{e : τ_e < q} c_e` (the paper's display);
* `lemma_7_1_tau`: **Lemma 7.1 in the paper's form**: `E ∑_e c_e/τ_e ≤ 2(n−1)` for any (measurable
  or not) choice of maximum spanning tree `T(R)`, and `W_q/q ≤ ∑_e c_e/τ_e` for all `q > 0`.

The tie-breaking by identifiers in the paper only selects one maximum spanning tree; the
statements here hold for all of them.
-/

namespace ExactMinCut.Section07

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08
open scoped ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E) (c : E → ℝ)

/-- Real priorities `w_f = 2^{R_f} c_f`. -/
def priorityWeight (R : E → ℕ) (f : E) : ℝ := 2 ^ (R f) * c f

/-- The path minimum `τ_e = min_{f ∈ T[u,v]} κ_f`. -/
def tau (T : Finset E) (R : E → ℕ) (e : E) : ℝ≥0∞ :=
  (pathSet (G := G) T (G.ends e).1 (G.ends e).2).inf (kappa c R)

variable {G c}

lemma kappa_eq (R : E → ℕ) (f : E) :
    kappa c R f = ENNReal.ofReal (priorityWeight c R f) := by
  unfold kappa priorityWeight
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

/-- **Threshold connectivity, path-minimum form.** -/
theorem joined_heavy_iff_tau (_hc : ∀ e, 0 < c e) (R : E → ℕ) {T : Finset E}
    (hT : G.IsMaxST (priorityWeight c R) T) (q : ℝ≥0∞) (e : E) :
    G.Joined (heavy (c := c) R q) (G.ends e).1 (G.ends e).2 ↔ q ≤ tau G c T R e := by
  rw [tau, Finset.le_inf_iff, heavy]
  convert threshold_connectivity_path hT (fun f => q ≤ kappa c R f) (fun a b hab ha => ?_) _ _
    using 3
  rw [kappa_eq] at ha ⊢
  exact ha.trans (ENNReal.ofReal_le_ofReal hab)

/-- **`t_e = 1/τ_e`.** -/
theorem connTime_eq_inv_tau (hc : ∀ e, 0 < c e) (R : E → ℕ) {T : Finset E}
    (hT : G.IsMaxST (priorityWeight c R) T) (e : E) :
    connTime G (recip c R) e = (tau G c T R e)⁻¹ := by
  have key : ∀ q : ℝ≥0∞, q ≠ 0 → (connTime G (recip c R) e ≤ q⁻¹ ↔ q ≤ tau G c T R e) :=
    fun q hq => (joined_iff_connTime_le G hc R q hq e).symm.trans
      (joined_heavy_iff_tau hc R hT q e)
  apply le_antisymm
  · by_cases hτ : tau G c T R e = 0
    · rw [hτ, ENNReal.inv_zero]; exact le_top
    · exact (key _ hτ).2 le_rfl
  · by_cases ht : connTime G (recip c R) e = ⊤
    · rw [ht]; exact le_top
    · have h := (key _ (ENNReal.inv_ne_zero.2 ht)).1 (by rw [inv_inv])
      calc (tau G c T R e)⁻¹ ≤ (connTime G (recip c R) e)⁻¹⁻¹ := ENNReal.inv_le_inv.2 h
        _ = connTime G (recip c R) e := inv_inv _

/-- `Z = ∑_e c_e / τ_e`. -/
theorem Zsum_eq_tau (hc : ∀ e, 0 < c e) (R : E → ℕ) {T : Finset E}
    (hT : G.IsMaxST (priorityWeight c R) T) :
    Zsum G c R = ∑ e, ENNReal.ofReal (c e) / tau G c T R e := by
  unfold Zsum
  refine sum_congr rfl fun e _ => ?_
  rw [connTime_eq_inv_tau hc R hT e, div_eq_mul_inv]

/-- **The paper's display** `W_q = ∑_{e : τ_e < q} c_e`. -/
theorem Wq_eq_tau (hc : ∀ e, 0 < c e) (R : E → ℕ) {T : Finset E}
    (hT : G.IsMaxST (priorityWeight c R) T) (q : ℝ≥0∞) :
    Wq G (c := c) R q = ∑ e, if tau G c T R e < q then ENNReal.ofReal (c e) else 0 := by
  refine sum_congr rfl fun e _ => ?_
  by_cases hj : G.Joined (heavy (c := c) R q) (G.ends e).1 (G.ends e).2
  · rw [ite_eq_left hj, ite_eq_right]
    exact not_lt.2 ((joined_heavy_iff_tau hc R hT q e).1 hj)
  · rw [ite_eq_right hj, ite_eq_left]
    exact not_le.1 ((joined_heavy_iff_tau hc R hT q e).not.1 hj)

/-- **Lemma 7.1, in the paper's form.** For any choice `T(R)` of maximum spanning tree of the
priorities: `E ∑_e c_e/τ_e ≤ 2(n−1)`, and for every realization and every `q > 0`,
`W_q = ∑_{τ_e<q} c_e` and `W_q / q ≤ ∑_e c_e/τ_e`. -/
theorem lemma_7_1_tau [Nonempty V] (hc : ∀ e, 0 < c e) (T : (E → ℕ) → Finset E)
    (hT : ∀ R, G.IsMaxST (priorityWeight c R) (T R)) :
    (∫⁻ R, ∑ e, ENNReal.ofReal (c e) / tau G c (T R) R e ∂(priorityLaw (E := E)) ≤
        2 * ((Fintype.card V : ℝ≥0∞) - 1)) ∧
      ∀ R (q : ℝ≥0∞), q ≠ 0 →
        Wq G (c := c) R q = (∑ e, if tau G c (T R) R e < q then ENNReal.ofReal (c e) else 0) ∧
        Wq G (c := c) R q * q⁻¹ ≤ ∑ e, ENNReal.ofReal (c e) / tau G c (T R) R e := by
  refine ⟨?_, fun R q hq => ⟨Wq_eq_tau hc R (hT R) q, ?_⟩⟩
  · calc ∫⁻ R, ∑ e, ENNReal.ofReal (c e) / tau G c (T R) R e ∂priorityLaw
        = ∫⁻ R, Zsum G c R ∂priorityLaw :=
          lintegral_congr fun R => (Zsum_eq_tau hc R (hT R)).symm
      _ ≤ _ := lemma_7_1_expectation G hc
  · rw [← Zsum_eq_tau hc R (hT R)]
    exact lemma_7_1_threshold G hc R q hq

end

end ExactMinCut.Section07

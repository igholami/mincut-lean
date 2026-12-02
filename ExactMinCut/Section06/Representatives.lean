import Mathlib

/-!
# Original-edge representatives and averaged labels (§6.4)

Paper reference: §6.4: "For labels on original edges, label each aggregate pair by the
capacity-weighted average of its labels. After selecting a tree, choose one proportional original
representative independently for each of its pairs. Conditional on that aggregate tree, the
uncapped representative choices have exactly its averaged label cost in expectation."

Setting: original edges `O` with capacities `c_a > 0`, grouped into aggregate pairs by `pair : O → E`;
the pair capacity is `c_e = ∑_{pair a = e} c_a`.

* `avgLabel'`: `z̄_e = ∑_{pair a = e} c_a z_a / c_e`.
* `repPMF'`: the proportional representative law of a pair.
* `expected_rep_label`: for every set `T` of pairs, the representative choices have expected label
  sum `∑_{e ∈ T} z̄_e`.
* `sum_cap_avg`: `∑_e c_e z̄_e = ∑_a c_a z_a`; `avg_mem_unit`: labels in `[0,1]` average into
  `[0,1]`.
-/

namespace ExactMinCut.Section06

open Finset Classical

noncomputable section

variable {O E : Type*} [Fintype O] [DecidableEq O] [Fintype E] [DecidableEq E]

variable (pair : O → E) (c : O → ℝ) (z : O → ℝ)

/-- Aggregate capacity. -/
def pcap (e : E) : ℝ := ∑ a ∈ univ.filter (fun a => pair a = e), c a

/-- Capacity-weighted average label of a pair. -/
def avgLabel' (e : E) : ℝ := (∑ a ∈ univ.filter (fun a => pair a = e), c a * z a) / pcap pair c e

/-- Probability that the representative of `e` is `a`. -/
def repProb (e : E) (a : O) : ℝ := if pair a = e then c a / pcap pair c e else 0

variable {pair c z}

lemma pcap_pos (hc : ∀ a, 0 < c a) {e : E} (he : ∃ a, pair a = e) : 0 < pcap pair c e := by
  obtain ⟨a, ha⟩ := he
  exact sum_pos (fun b _ => hc b) ⟨a, mem_filter.2 ⟨mem_univ _, ha⟩⟩

lemma sum_repProb (hc : ∀ a, 0 < c a) {e : E} (he : ∃ a, pair a = e) :
    ∑ a, repProb pair c e a = 1 := by
  unfold repProb
  rw [← sum_filter, ← sum_div]
  exact div_self (pcap_pos hc he).ne'

/-- **Expected representative label of one pair.** -/
lemma expected_rep_one (e : E) : ∑ a, repProb pair c e a * z a = avgLabel' pair c z e := by
  unfold repProb avgLabel'
  rw [sum_div]
  rw [← sum_filter_add_sum_filter_not univ (fun a => pair a = e)]
  have h0 : ∑ a ∈ univ.filter (fun a => ¬pair a = e),
      (if pair a = e then c a / pcap pair c e else 0) * z a = 0 :=
    sum_eq_zero fun a ha => by rw [ite_eq_right (mem_filter.1 ha).2, zero_mul]
  rw [h0, add_zero]
  refine sum_congr rfl fun a ha => ?_
  rw [ite_eq_left (mem_filter.1 ha).2]; ring

/-- **The representative choices have the averaged label cost in expectation**, for any set of
pairs (linearity; the choices may be independent or not). -/
theorem expected_rep_label (T : Finset E) :
    ∑ e ∈ T, ∑ a, repProb pair c e a * z a = ∑ e ∈ T, avgLabel' pair c z e :=
  sum_congr rfl fun e _ => expected_rep_one e

/-- `∑_e c_e z̄_e = ∑_a c_a z_a`. -/
theorem sum_cap_avg (hc : ∀ a, 0 < c a) :
    ∑ e, pcap pair c e * avgLabel' pair c z e = ∑ a, c a * z a := by
  have : ∀ e, pcap pair c e * avgLabel' pair c z e =
      ∑ a ∈ univ.filter (fun a => pair a = e), c a * z a := by
    intro e
    by_cases he : ∃ a, pair a = e
    · unfold avgLabel'; field_simp [(pcap_pos hc he).ne']
    · push Not at he
      have hempty : univ.filter (fun a => pair a = e) = ∅ :=
        filter_eq_empty_iff.2 fun a _ => he a
      simp [pcap, avgLabel', hempty]
  simp_rw [this]
  exact sum_fiberwise univ pair fun a => c a * z a

/-- Labels in `[0,1]` average into `[0,1]`. -/
theorem avg_mem_unit (hc : ∀ a, 0 < c a) (hz0 : ∀ a, 0 ≤ z a) (hz1 : ∀ a, z a ≤ 1) (e : E) :
    0 ≤ avgLabel' pair c z e ∧ avgLabel' pair c z e ≤ 1 := by
  unfold avgLabel'
  by_cases he : ∃ a, pair a = e
  · have hp := pcap_pos hc he
    refine ⟨div_nonneg (sum_nonneg fun a _ => mul_nonneg (hc a).le (hz0 a)) hp.le, ?_⟩
    rw [div_le_one hp]
    exact sum_le_sum fun a _ => by nlinarith [hc a, hz1 a]
  · push Not at he
    have hempty : univ.filter (fun a => pair a = e) = ∅ := filter_eq_empty_iff.2 fun a _ => he a
    simp [hempty]

end

end ExactMinCut.Section06

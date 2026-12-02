import Mathlib
import ExactMinCut.Graph.CutCounting
import ExactMinCut.Probability.IndepCount

/-!
# Every sampled cut is large at a low threshold (§6.2)

Paper reference: §6.2: "For every cut `S`, `E|δ_{H(k)}(S)| = (L_s/k) c_k(δ_G(S))` … Each cut count
is a sum of independent Bernoulli variables. For every real `a` at least one, the weighted
cut-counting theorem bounds the number of cuts of capacity at most `a` times the minimum by
`n^{2a}`. Applying a Chernoff bound in consecutive minimum-cut-sized capacity intervals shows that,
when the minimum cut of the certificate is at least `k`, every sampled cut has size at least
`L_s/2`, except with an arbitrarily small inverse-polynomial probability. In detail, the number of
cuts in the `j`th such interval is at most `n^{2(j+1)}`, whereas each lower-tail probability is
`2 exp(−Ω(jL_s))`."

**Formulation.** Independent draws `ω i ∼ μ i` on a discrete space `α`, each landing on an edge of
the certificate `G` (capacities `c_k`) or nowhere (`toEdge : α → Option E`). The sampled cut count
of `S` is the number of draws landing in `δ_G(S)`. If every mean is `(L_s/k) c_k(δS)` and
`λ(G) ≥ k > 0`, then (`all_cuts_large`)

`P[∃ cut S, |δ_H(S)| < L_s/2] ≤ ∑_{j=1}^{M} n^{2(j+1)} e^{−j L_s/8}`  (`M = ⌊c(E)/k⌋`),

and (`all_cuts_large_geom`) if `q = n² e^{−L_s/8} < 1`, this is at most `n² q/(1 − q)`; e.g.
`L_s ≥ 8(4 + c) ln n` gives `≤ 2 n^{−c}`.
-/

namespace ExactMinCut.Section06

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Probability Real

noncomputable section

variable {V E α I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [MeasurableSpace α] [DiscreteMeasurableSpace α]

variable (G : Multigraph V E) (toEdge : α → Option E)

/-- Draws landing in the boundary of `S`. -/
def landIn (S : Finset V) : Set α := {a | ∃ e ∈ G.boundary S, toEdge a = some e}

variable (μ : I → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

/-- **All sampled cuts are large.** -/
theorem all_cuts_large {k Ls : ℝ} (hk : 0 < k) (hLs : 0 ≤ Ls) (hlam : k ≤ G.minCut)
    (hmean : ∀ S, meanCnt μ (landIn G toEdge S) = Ls / k * G.cutCap S) :
    (Measure.pi μ).real {ω | ∃ S, Multigraph.IsCut S ∧
        (cnt (landIn G toEdge S) ω : ℝ) < Ls / 2} ≤
      ∑ j ∈ Ico 1 (⌊G.capOf univ / k⌋₊ + 1),
        (Fintype.card V : ℝ) ^ (2 * (j + 1)) * exp (-(j * Ls / 8)) := by
  have hlam0 : 0 < G.minCut := lt_of_lt_of_le hk hlam
  have hn2 := two_le_card_of_minCut_pos hlam0
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v0⟩ := this
  set A := (univ : Finset (Finset V)).filter fun S => Multigraph.IsCut S ∧ v0 ∉ S
  set P : Finset V → Set (I → α) := fun S => {ω | (cnt (landIn G toEdge S) ω : ℝ) < Ls / 2}
  -- reduce to shores avoiding `v₀`
  have hsub : {ω | ∃ S, Multigraph.IsCut S ∧ (cnt (landIn G toEdge S) ω : ℝ) < Ls / 2} ⊆
      ⋃ S ∈ A, P S := by
    rintro ω ⟨S, hS, hlt⟩
    simp only [Set.mem_iUnion, exists_prop]
    by_cases hv : v0 ∈ S
    · refine ⟨Sᶜ, mem_filter.2 ⟨mem_univ _, hS.compl, by simpa using hv⟩, ?_⟩
      have : landIn G toEdge Sᶜ = landIn G toEdge S := by simp [landIn, G.boundary_compl]
      simp only [P, Set.mem_ofPred_eq, this]; exact hlt
    · exact ⟨S, mem_filter.2 ⟨mem_univ _, hS, hv⟩, hlt⟩
  -- the interval index of a cut
  set jf : Finset V → ℕ := fun S => ⌊G.cutCap S / k⌋₊
  have hcapk : ∀ S ∈ A, k ≤ G.cutCap S := fun S hS =>
    hlam.trans (G.minCut_le (mem_filter.1 hS).2.1)
  have hj1 : ∀ S ∈ A, 1 ≤ jf S := by
    intro S hS
    exact Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hk, one_mul]; exact hcapk S hS)
  have hjle : ∀ S ∈ A, (jf S : ℝ) ≤ G.cutCap S / k := fun S _ =>
    Nat.floor_le (div_nonneg (G.cutCap_nonneg S) hk.le)
  -- per-cut Chernoff bound
  have hper : ∀ S ∈ A, (Measure.pi μ).real (P S) ≤ exp (-(jf S * Ls / 8)) := by
    intro S hS
    have hm := hmean S
    have hmge : (jf S : ℝ) * Ls ≤ meanCnt μ (landIn G toEdge S) := by
      rw [hm]
      have := hjle S hS
      calc (jf S : ℝ) * Ls ≤ G.cutCap S / k * Ls := mul_le_mul_of_nonneg_right this hLs
        _ = Ls / k * G.cutCap S := by ring
    have hj1' : (1 : ℝ) ≤ jf S := by exact_mod_cast hj1 S hS
    have hkle : Ls / 2 ≤ (1 - 1 / 2) * meanCnt μ (landIn G toEdge S) := by nlinarith
    have hlt := cnt_lower_tail μ (MeasurableSet.of_discrete) (ε := 1 / 2) (by norm_num)
      (by norm_num) hkle
    calc (Measure.pi μ).real (P S)
        ≤ (Measure.pi μ).real {ω | (cnt (landIn G toEdge S) ω : ℝ) ≤ Ls / 2} :=
          measureReal_mono (fun ω (hω : (cnt (landIn G toEdge S) ω : ℝ) < Ls / 2) =>
            show (cnt (landIn G toEdge S) ω : ℝ) ≤ Ls / 2 from hω.le) (measure_ne_top _ _)
      _ ≤ exp (-((1 / 2) ^ 2 * meanCnt μ (landIn G toEdge S) / 2)) := hlt
      _ ≤ exp (-(jf S * Ls / 8)) := exp_le_exp.2 (by nlinarith)
  -- cut counting in each interval
  set M := ⌊G.capOf univ / k⌋₊
  have hmaps : ∀ S ∈ A, jf S ∈ Ico 1 (M + 1) := by
    intro S hS
    refine mem_Ico.2 ⟨hj1 S hS, Nat.lt_succ_of_le (Nat.floor_le_floor ?_)⟩
    refine div_le_div_of_nonneg_right ?_ hk.le
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => G.cap_nonneg e
  have hfiber : ∀ j ∈ Ico 1 (M + 1), ((A.filter fun S => jf S = j).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ (2 * (j + 1)) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by have := (mem_Ico.1 hj).1; norm_cast; omega
    have hcount := cut_counting hlam0 (a := (j : ℝ) + 1) hj1 v0
    have hsubset : (A.filter fun S => jf S = j) ⊆ (univ : Finset (Finset V)).filter fun S =>
        Multigraph.IsCut S ∧ v0 ∉ S ∧ G.cutCap S ≤ ((j : ℝ) + 1) * G.minCut := by
      intro S hS
      obtain ⟨hSA, hjS⟩ := mem_filter.1 hS
      obtain ⟨-, hcut, hv⟩ := mem_filter.1 hSA
      refine mem_filter.2 ⟨mem_univ _, hcut, hv, ?_⟩
      have hlt : G.cutCap S / k < (j : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (G.cutCap S / k)
        rw [← hjS]; exact_mod_cast this
      rw [div_lt_iff₀ hk] at hlt
      nlinarith
    have hc := card_le_card hsubset
    calc ((A.filter fun S => jf S = j).card : ℝ) ≤ _ := by exact_mod_cast hc
      _ ≤ (Fintype.card V : ℝ) ^ (2 * ((j : ℝ) + 1)) := hcount
      _ = (Fintype.card V : ℝ) ^ (2 * (j + 1)) := by
          rw [← Real.rpow_natCast]; push_cast; ring_nf
  calc (Measure.pi μ).real {ω | ∃ S, Multigraph.IsCut S ∧
          (cnt (landIn G toEdge S) ω : ℝ) < Ls / 2}
      ≤ (Measure.pi μ).real (⋃ S ∈ A, P S) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ A, (Measure.pi μ).real (P S) := measureReal_biUnion_finset_le A P
    _ ≤ ∑ S ∈ A, exp (-(jf S * Ls / 8)) := sum_le_sum hper
    _ = ∑ j ∈ Ico 1 (M + 1), ∑ S ∈ A with jf S = j, exp (-((j : ℕ) * Ls / 8)) :=
        (sum_fiberwise_of_maps_to' hmaps fun j : ℕ => exp (-((j : ℕ) * Ls / 8))).symm
    _ = ∑ j ∈ Ico 1 (M + 1), ((A.filter fun S => jf S = j).card : ℝ) * exp (-(j * Ls / 8)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Ico 1 (M + 1), (Fintype.card V : ℝ) ^ (2 * (j + 1)) * exp (-(j * Ls / 8)) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hfiber j hj) (exp_pos _).le

/-- The geometric form of the bound. -/
theorem all_cuts_large_geom {k Ls : ℝ} (hk : 0 < k) (hLs : 0 ≤ Ls) (hlam : k ≤ G.minCut)
    (hmean : ∀ S, meanCnt μ (landIn G toEdge S) = Ls / k * G.cutCap S)
    (hq : (Fintype.card V : ℝ) ^ 2 * exp (-(Ls / 8)) < 1) :
    (Measure.pi μ).real {ω | ∃ S, Multigraph.IsCut S ∧
        (cnt (landIn G toEdge S) ω : ℝ) < Ls / 2} ≤
      (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) ^ 2 * exp (-(Ls / 8))) /
        (1 - (Fintype.card V : ℝ) ^ 2 * exp (-(Ls / 8))) := by
  refine (all_cuts_large G toEdge μ hk hLs hlam hmean).trans ?_
  set n : ℝ := (Fintype.card V : ℝ)
  set q := n ^ 2 * exp (-(Ls / 8))
  have hq0 : 0 ≤ q := by positivity
  have hterm : ∀ j : ℕ, n ^ (2 * (j + 1)) * exp (-(j * Ls / 8)) = n ^ 2 * q ^ j := by
    intro j
    simp only [q]
    rw [mul_pow, ← exp_nat_mul, ← pow_mul, mul_add, mul_one, pow_add]
    ring_nf
  simp_rw [hterm, ← mul_sum]
  have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := ⌊G.capOf univ / k⌋₊ + 1) hq0 hq
  rw [pow_one] at hg
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

end

end ExactMinCut.Section06

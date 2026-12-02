import Mathlib
import ExactMinCut.Section06.ScaleSearch
import ExactMinCut.Section06.ScaleTest
import ExactMinCut.Section06.ScaleBracket
import ExactMinCut.Section06.Certificate

/-!
# Scale selection: inequality (4) (§6.2)

Paper reference: §6.2: "For thresholds at most `λ`, the preceding all-cut bound makes the test
false. For thresholds at least `16λ`, a fixed original minimum cut is unchanged by clipping and has
expected sample count at most `L_s/16` … Increase the constant in `L_s` and union bound over every
possible threshold … Adjacency gives `λ < U < 32λ` (4)."

* `certGraph G ord k`: the certificate multigraph with the clipped capacities `c_k`;
  `certGraph_cutCap_ge` / `_le`: `min{k, c(δS)} ≤ c_k(δS) ≤ c(δS)` (from (3)).
* `cert_minCut_ge`: if `k ≤ λ` then the certificate's minimum cut is at least `k`.
* `cert_minCut_cut_le`: an original minimum cut has certificate capacity at most `λ`.
* `test_low`: at a threshold `k ≤ λ` the test is true with probability at most the all-cut bound.
* `test_high`: at a threshold `k ≥ 16λ` the test is false with probability at most `e^{−L_s/20}`.
* `scale_selection`: on any probability space carrying the test outcomes, the probability that
  some threshold `k_i = 2^i w` (`i ≤ T`) violates "true ⇒ `k_i > λ`, false ⇒ `k_i < 16λ`" is at most
  `∑ bᵢ` whenever each such violation has probability `≤ bᵢ`; off this event the binary search
  returns `U` with `λ < U < 32λ`, provided `w ≤ λ` and `16λ ≤ 2^T w` (the bracket `w ≤ λ ≤ sw`
  and `2^T w ≥ 32sw` give both).

**Hypotheses for unmodelled parts.** The joint law of the `T + 1` tests is any probability
measure (fresh independent randomness per test is not needed for the union bound); the per-test
samplers are the independent-draw laws of `ScaleTest.lean`, whose cut means are assumed to be
`(L_s/k) c_k(δS)`; the approximate value `a` is assumed to satisfy Matula's guarantee
`λ(H) ≤ a ≤ 3λ(H)` (`Graph/MatulaRec.lean`) pointwise.
-/

namespace ExactMinCut.Section06

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Probability Real

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The certificate multigraph at threshold `k`. -/
def certGraph (G : Multigraph V E) (ord : V → ℕ) (k : ℝ) : Multigraph V E where
  ends := G.ends
  cap := clipped G ord k
  cap_nonneg _ := le_max_left _ _

lemma certGraph_cutCap (G : Multigraph V E) (ord : V → ℕ) (k : ℝ) (S : Finset V) :
    (certGraph G ord k).cutCap S = ∑ e ∈ G.boundary S, clipped G ord k e := rfl

lemma certGraph_cutCap_le (G : Multigraph V E) (ord : V → ℕ) (k : ℝ) (S : Finset V) :
    (certGraph G ord k).cutCap S ≤ G.cutCap S := by
  rw [certGraph_cutCap]; exact cut_upper (G := G) (ord := ord) S k

lemma certGraph_cutCap_ge {G : Multigraph V E} {ord : V → ℕ} (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hMA : MAOrder G ord)
    {k : ℝ} (hk : 0 < k) (S : Finset V) :
    min k (G.cutCap S) ≤ (certGraph G ord k).cutCap S := by
  rw [certGraph_cutCap]; exact cut_lower hinj hloop hsimple hMA S hk

/-- **Below `λ` the certificate keeps minimum cut at least `k`.** -/
theorem cert_minCut_ge {G : Multigraph V E} {ord : V → ℕ} (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hMA : MAOrder G ord)
    (hV : 1 < Fintype.card V) {k : ℝ} (hk : 0 < k) (hkl : k ≤ G.minCut) :
    k ≤ (certGraph G ord k).minCut := by
  refine (certGraph G ord k).le_minCut hV fun S hS => ?_
  have h1 := certGraph_cutCap_ge hinj hloop hsimple hMA hk S
  have h2 : k ≤ G.cutCap S := hkl.trans (G.minCut_le hS)
  rw [min_eq_left h2] at h1
  exact h1

/-- **An original minimum cut keeps certificate capacity at most `λ`.** -/
theorem cert_minCut_cut_le (G : Multigraph V E) (ord : V → ℕ) (k : ℝ)
    (hV : 1 < Fintype.card V) :
    ∃ S₀, Multigraph.IsCut S₀ ∧ (certGraph G ord k).cutCap S₀ ≤ G.minCut := by
  obtain ⟨S₀, hS, heq⟩ := G.exists_minCut hV
  exact ⟨S₀, hS, (certGraph_cutCap_le G ord k S₀).trans heq.le⟩

variable {α I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace α]
  [DiscreteMeasurableSpace α]

/-- **The test at a low threshold** (`k ≤ λ`): true with small probability. -/
theorem test_low {G : Multigraph V E} {ord : V → ℕ} (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hMA : MAOrder G ord)
    (hV : 1 < Fintype.card V) (toEdge : α → Option E) (μ : I → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] {k Ls : ℝ} (hk : 0 < k) (hLs : 0 ≤ Ls)
    (hkl : k ≤ G.minCut)
    (hmean : ∀ S, meanCnt μ (landIn (certGraph G ord k) toEdge S) =
      Ls / k * (certGraph G ord k).cutCap S)
    (lamH a : (I → α) → ℝ)
    (hattain : ∀ ω, ∃ S, Multigraph.IsCut S ∧
      lamH ω = cnt (landIn (certGraph G ord k) toEdge S) ω)
    (hlo : ∀ ω, lamH ω ≤ a ω) :
    (Measure.pi μ).real {ω | a ω < Ls / 2} ≤
      ∑ j ∈ Ico 1 (⌊(certGraph G ord k).capOf univ / k⌋₊ + 1),
        (Fintype.card V : ℝ) ^ (2 * (j + 1)) * exp (-(j * Ls / 8)) :=
  test_false_whp (certGraph G ord k) toEdge μ hk hLs
    (cert_minCut_ge hinj hloop hsimple hMA hV hk hkl) hmean lamH a hattain hlo

/-- **The test at a high threshold** (`k ≥ 16λ`): false with probability `≤ e^{−L_s/20}`. -/
theorem test_high (G : Multigraph V E) (ord : V → ℕ) (hV : 1 < Fintype.card V)
    (toEdge : α → Option E) (μ : I → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {k Ls : ℝ} (hk : 0 < k) (hLs : 0 ≤ Ls) (hkl : 16 * G.minCut ≤ k)
    (hmean : ∀ S, meanCnt μ (landIn (certGraph G ord k) toEdge S) =
      Ls / k * (certGraph G ord k).cutCap S)
    (lamH a : (I → α) → ℝ)
    (hmin : ∀ ω, ∀ S, Multigraph.IsCut S → lamH ω ≤ cnt (landIn (certGraph G ord k) toEdge S) ω)
    (hhi : ∀ ω, a ω ≤ 3 * lamH ω) :
    (Measure.pi μ).real {ω | ¬ a ω < Ls / 2} ≤ exp (-(Ls / 20)) := by
  obtain ⟨S₀, hS₀, hle⟩ := cert_minCut_cut_le G ord k hV
  have hm : meanCnt μ (landIn (certGraph G ord k) toEdge S₀) ≤ Ls / 16 := by
    rw [hmean]
    have h0 : 0 ≤ (certGraph G ord k).cutCap S₀ := (certGraph G ord k).cutCap_nonneg S₀
    have h1 : (certGraph G ord k).cutCap S₀ ≤ k / 16 := by linarith
    calc Ls / k * (certGraph G ord k).cutCap S₀ ≤ Ls / k * (k / 16) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hLs hk.le)
      _ = Ls / 16 := by field_simp
  exact test_true_whp (certGraph G ord k) toEdge μ hLs S₀ hm lamH a (fun ω => hmin ω S₀ hS₀) hhi

/-- **Inequality (4).** Tests `t ω i` at thresholds `2^i w`, `i ≤ T`, on any probability space.
If each violation of "true ⇒ above `λ`, false ⇒ below `16λ`" has probability at most `b i`, then
with probability at least `1 − ∑ b i` the binary search's upper threshold `U` satisfies
`λ < U < 32λ`, provided `w ≤ λ` and `16λ ≤ 2^T w`. -/
theorem scale_selection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (t : Ω → ℕ → Bool) {w lam : ℝ} {T : ℕ} (hT : 0 < T) (hwl : w ≤ lam)
    (hTl : 16 * lam ≤ 2 ^ T * w) (b : ℕ → ℝ)
    (hb : ∀ i ≤ T, P.real {ω | (t ω i = true ∧ 2 ^ i * w ≤ lam) ∨
      (t ω i = false ∧ 16 * lam ≤ 2 ^ i * w)} ≤ b i) :
    P.real {ω | ∃ i ∈ range (T + 1), (t ω i = true ∧ 2 ^ i * w ≤ lam) ∨
        (t ω i = false ∧ 16 * lam ≤ 2 ^ i * w)} ≤ ∑ i ∈ range (T + 1), b i ∧
      ∀ ω, (∀ i ≤ T, ¬((t ω i = true ∧ 2 ^ i * w ≤ lam) ∨
          (t ω i = false ∧ 16 * lam ≤ 2 ^ i * w))) →
        lam < 2 ^ (bsearch (t ω) 0 T + 1) * w ∧ 2 ^ (bsearch (t ω) 0 T + 1) * w < 32 * lam := by
  refine ⟨?_, fun ω hgood => ?_⟩
  · have hset : {ω | ∃ i ∈ range (T + 1), (t ω i = true ∧ 2 ^ i * w ≤ lam) ∨
        (t ω i = false ∧ 16 * lam ≤ 2 ^ i * w)} = ⋃ i ∈ range (T + 1),
        {ω | (t ω i = true ∧ 2 ^ i * w ≤ lam) ∨ (t ω i = false ∧ 16 * lam ≤ 2 ^ i * w)} := by
      ext ω; simp
    rw [hset]
    exact (measureReal_biUnion_finset_le _ _).trans
      (sum_le_sum fun i hi => hb i (Nat.lt_succ_iff.1 (mem_range.1 hi)))
  · have htrue : ∀ i ≤ T, t ω i = true → lam < 2 ^ i * w := by
      intro i hi h; by_contra hc; push Not at hc; exact hgood i hi (Or.inl ⟨h, hc⟩)
    have hfalse : ∀ i ≤ T, t ω i = false → 2 ^ i * w < 16 * lam := by
      intro i hi h; by_contra hc; push Not at hc; exact hgood i hi (Or.inr ⟨h, hc⟩)
    have h0 : t ω 0 = false := by
      by_contra h
      have h' : t ω 0 = true := by simpa using h
      have := htrue 0 (Nat.zero_le _) h'
      simp at this; linarith
    have hTt : t ω T = true := by
      by_contra h
      have h' : t ω T = false := by simpa using h
      have := hfalse T le_rfl h'
      linarith
    exact scale_bound (t ω) hT h0 hTt htrue hfalse

end

end ExactMinCut.Section06

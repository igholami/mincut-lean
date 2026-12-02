import Mathlib
import ExactMinCut.Section05.Theorem_5_1
import ExactMinCut.Section04.Lemma_4_1
import ExactMinCut.Section05.Theorem_5_1b

/-!
# Theorem 5.1: the ratio-coin cap and its abort probability

Paper reference: §5.5, Algorithm 1, step 2: "Sample every original edge according to (2). If the
ratio coins together exceed `200(m + n)` iterations, return the retained cut." Proof of Theorem 5.1:
"The expected total number of ratio-coin iterations is at most `2m`, by Lemma 4.1. Markov's
inequality therefore bounds the abort probability by `2m/(200(m+n)) ≤ 1/100`. … No independence
between capture and abort is required."

**Model.** Every original edge `a` draws its sample bit with its own exact ratio coin
(Lemma 4.1) with numerator `x_a = min{c(a), 2μ}` and denominator `2μ`, so that
`x_a/(2μ) = min{1, c(a)/(2μ)}` is the sampling probability (2). The coin of `a` reads its own
independent fair-bit stream (`coinSpace`: the product of one `coins` stream per edge); the law of
the joint run does not depend on how the streams are interleaved into one sequence.

* `coinOut_law`: the sample produced by the coins has exactly the law `bernoulliSample` of (2).
* `coinWork_expect`: the total number of ratio-coin iterations has expectation exactly `2m`
  (Lemma 4.1, linearity).
* `capAbort_le`: the cap event "more than `200(m+n)` iterations" has probability `≤ 1/100`
  (Markov).
* `probability_with_cap`, `theorem_5_1_probability'`: Theorem 5.1's success event — Lemma 5.3's
  event for the coins' sample, outside the cap event — has probability `> 1/10`. This removes the
  abort hypothesis of `theorem_5_1_probability`.
* `card_pairsOf_le`, `card_family_le`: the candidate family (`Theorem_5_1b.family`) has at most
  `2·|class|` pairs per class, hence at most twice the number of tree edges ("The … candidate
  list … ha[s] linear size").

(The coin for an edge with `c(a) ≥ 2μ` returns `true` with probability one; it is still counted, which
only enlarges the work and keeps the bound `2m`.)
-/

namespace ExactMinCut.Section05

open MeasureTheory ExactMinCut.Probability ExactMinCut.Model ExactMinCut.Section04 Finset Classical

noncomputable section

/-- The coin space: one independent fair-bit stream per original edge. -/
def coinSpace (α : Type*) [Fintype α] : Measure (α → ℕ → Bool) := Measure.pi fun _ => coins

instance {α : Type*} [Fintype α] : IsProbabilityMeasure (coinSpace α) := by
  unfold coinSpace; infer_instance

lemma measurableSet_ratioCoinTrue (x D : ℝ) (pos : ℕ) : MeasurableSet (ratioCoinTrue x D pos) :=
  MeasurableSet.iUnion fun i => measurableSet_stopTrueAt (x := x) (D := D) pos i

lemma measurable_ratioIterations (x D : ℝ) (pos : ℕ) : Measurable (ratioIterations x D pos) :=
  Measurable.tsum fun k => measurable_one.indicator (measurableSet_prefixMatch pos k)

lemma measurable_decide_mem (S : Set (ℕ → Bool)) (hS : MeasurableSet S) :
    Measurable (fun ω : ℕ → Bool => decide (ω ∈ S)) := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have : (fun ω : ℕ → Bool => decide (ω ∈ S)) ⁻¹' {false} = Sᶜ := by ext ω; simp
    rw [this]; exact hS.compl
  · have : (fun ω : ℕ → Bool => decide (ω ∈ S)) ⁻¹' {true} = S := by ext ω; simp
    rw [this]; exact hS

/-- A coin event of probability `p` gives the Bernoulli law of parameter `p`. -/
lemma map_decide_eq (S : Set (ℕ → Bool)) (hS : MeasurableSet S) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) (hp : coins S = ENNReal.ofReal p) :
    coins.map (fun ω => decide (ω ∈ S)) = bernoulliBool p h0 h1 := by
  have hm := measurable_decide_mem S hS
  refine Measure.ext_iff_singleton.2 fun b => ?_
  rw [Measure.map_apply hm (measurableSet_singleton b)]
  have hfalse : bernoulliBool p h0 h1 {false} = ENNReal.ofReal (1 - p) := bernoulliBool_false p h0 h1
  cases b
  · have : (fun ω : ℕ → Bool => decide (ω ∈ S)) ⁻¹' {false} = Sᶜ := by ext ω; simp
    rw [this, measure_compl hS (measure_ne_top _ _), measure_univ, hp, hfalse,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0]
  · have : (fun ω : ℕ → Bool => decide (ω ∈ S)) ⁻¹' {true} = S := by ext ω; simp
    have hc : ({true} : Set Bool) = {false}ᶜ := by ext b; cases b <;> simp
    rw [this, hp, hc, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ,
      hfalse, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1; ring

namespace PathSystem

variable {α E : Type*} [Fintype α] [DecidableEq α] [DecidableEq E] (P : PathSystem α E)

/-- Ratio-coin numerator of edge `a`: `min{c(a), 2μ}` (denominator `2μ`). -/
def coinNum (μ : ℝ) (a : α) : ℝ := min (P.c a) (2 * μ)

/-- The sample produced by the ratio coins. -/
def coinOut (μ : ℝ) (ω : α → ℕ → Bool) : α → Bool :=
  fun a => decide (ω a ∈ ratioCoinTrue (P.coinNum μ a) (2 * μ) 0)

/-- The total number of ratio-coin iterations (= fair bits read by the coins). -/
def coinWork (μ : ℝ) (ω : α → ℕ → Bool) : ENNReal :=
  ∑ a, ratioIterations (P.coinNum μ a) (2 * μ) 0 (ω a)

/-- The cap event of Algorithm 1, step 2: more than `200(m + n)` iterations. -/
def capAbort (μ : ℝ) (n : ℕ) : Set (α → ℕ → Bool) :=
  {ω | (((200 * (Fintype.card α + n) : ℕ)) : ENNReal) < P.coinWork μ ω}

lemma coinNum_div {μ : ℝ} (hμ : 0 < μ) (a : α) :
    P.coinNum μ a / (2 * μ) = (P.samplingLaw μ hμ).p a := by
  simp only [coinNum, samplingLaw]
  have h2 : 0 < 2 * μ := by linarith
  rcases le_total (P.c a) (2 * μ) with h | h
  · rw [min_eq_left h, min_eq_right ((div_le_one h2).2 h)]
  · rw [min_eq_right h, div_self h2.ne', min_eq_left ((one_le_div h2).2 h)]

lemma coin_prob {μ : ℝ} (hμ : 0 < μ) (a : α) :
    coins (ratioCoinTrue (P.coinNum μ a) (2 * μ) 0) =
      ENNReal.ofReal ((P.samplingLaw μ hμ).p a) := by
  have h2 : 0 < 2 * μ := by linarith
  have h := lemma_4_1_law (x := P.coinNum μ a) h2 (le_min (P.c_nonneg a) h2.le) (min_le_right _ _) 0
  rw [h, P.coinNum_div hμ]

lemma measurable_coinOut (μ : ℝ) : Measurable (P.coinOut μ) :=
  Measurable.of_eval fun a =>
    (measurable_decide_mem _ (measurableSet_ratioCoinTrue _ _ 0)).comp (measurable_pi_apply a)

lemma measurable_coinWork (μ : ℝ) : Measurable (P.coinWork μ) :=
  Finset.measurable_sum _ fun a _ =>
    (measurable_ratioIterations _ _ 0).comp (measurable_pi_apply a)

/-- **The coins realize (2).** The sample produced by the ratio coins has exactly the law of
independent sampling with probabilities `min{1, c(a)/(2μ)}`. -/
theorem coinOut_law {μ : ℝ} (hμ : 0 < μ) :
    (coinSpace α).map (P.coinOut μ) = bernoulliSample (P.samplingLaw μ hμ) := by
  have hm : ∀ a : α, Measurable
      (fun ω : ℕ → Bool => decide (ω ∈ ratioCoinTrue (P.coinNum μ a) (2 * μ) 0)) :=
    fun a => measurable_decide_mem _ (measurableSet_ratioCoinTrue _ _ 0)
  have : ∀ a : α, IsProbabilityMeasure (coins.map
      (fun ω : ℕ → Bool => decide (ω ∈ ratioCoinTrue (P.coinNum μ a) (2 * μ) 0))) :=
    fun a => (Measure.isProbabilityMeasure_map_iff (hm a).aemeasurable).2 inferInstance
  unfold coinSpace bernoulliSample coinOut
  rw [Measure.pi_map_pi (fun a => (hm a).aemeasurable)]
  congr 1; funext a
  exact map_decide_eq _ (measurableSet_ratioCoinTrue _ _ 0) _ _ (P.coin_prob hμ a)

/-- **Expected work.** The ratio coins use `2m` iterations in expectation (Lemma 4.1). -/
theorem coinWork_expect (μ : ℝ) :
    ∫⁻ ω, P.coinWork μ ω ∂coinSpace α = 2 * (Fintype.card α : ENNReal) := by
  unfold coinWork
  rw [lintegral_finsetSum _ fun a _ =>
    (show Measurable fun ω : α → ℕ → Bool => ratioIterations (P.coinNum μ a) (2 * μ) 0 (ω a) from
      (measurable_ratioIterations _ _ 0).comp (measurable_pi_apply a))]
  have hone : ∀ a : α,
      ∫⁻ ω, ratioIterations (P.coinNum μ a) (2 * μ) 0 (ω a) ∂coinSpace α = 2 := by
    intro a
    have hmap : (coinSpace α).map (fun ω : α → ℕ → Bool => ω a) = coins :=
      (measurePreserving_eval (fun _ : α => coins) a).map_eq
    rw [← lintegral_map (measurable_ratioIterations _ _ 0) (measurable_pi_apply a), hmap]
    exact lemma_4_1_iterations 0
  simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The cap fails rarely.** By Markov's inequality, `P[more than 200(m+n) iterations] ≤ 1/100`. -/
theorem capAbort_le (μ : ℝ) (n : ℕ) :
    coinSpace α (P.capAbort μ n) ≤ ENNReal.ofReal (1 / 100) := by
  by_cases hm : Fintype.card α = 0
  · have hu : (Finset.univ : Finset α) = ∅ :=
      Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 hm)
    have : P.capAbort μ n = ∅ := by
      ext ω
      simp [capAbort, coinWork, hu]
    rw [this, measure_empty]; exact bot_le
  · set N : ℕ := 200 * (Fintype.card α + n) with hN
    have hε : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    calc coinSpace α (P.capAbort μ n)
        ≤ coinSpace α {ω | (N : ENNReal) ≤ P.coinWork μ ω} :=
          measure_mono fun ω (h : (N : ENNReal) < P.coinWork μ ω) => h.le
      _ ≤ (∫⁻ ω, P.coinWork μ ω ∂coinSpace α) / N :=
          meas_ge_le_lintegral_div (P.measurable_coinWork μ).aemeasurable hε
            (ENNReal.natCast_ne_top _)
      _ = 2 * (Fintype.card α : ENNReal) / N := by rw [P.coinWork_expect μ]
      _ ≤ ENNReal.ofReal (1 / 100) := by
          rw [ENNReal.div_le_iff hε (ENNReal.natCast_ne_top _)]
          have hl : 2 * (Fintype.card α : ENNReal) = ENNReal.ofReal (2 * Fintype.card α) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; simp
          have hr : ENNReal.ofReal (1 / 100) * (N : ENNReal) =
              ENNReal.ofReal (1 / 100 * (N : ℝ)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
          rw [hl, hr]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hN]; push_cast
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith

/-- **Theorem 5.1, probability, with the cap.** On the coin space, the event that the coins'
sample lies in Lemma 5.3's event and the cap is not exceeded has probability `> 1/10`. -/
theorem probability_with_cap {e f : E} (hopt : P.IsShortestOptimalPair e f) {μ : ℝ}
    (hμpos : 0 < μ) (hμ : ∀ g, μ ≤ P.A g) (hDμ : P.D e f < μ) (n : ℕ) :
    ENNReal.ofReal (1 / 10) < coinSpace α
      (P.coinOut μ ⁻¹' (allFalse (P.cutBoundary e f) \
          allFalse (P.cutBoundary e f ∪ P.common e f)) \ P.capAbort μ n) := by
  set Q := coinSpace α
  set Ev := allFalse (P.cutBoundary e f) \ allFalse (P.cutBoundary e f ∪ P.common e f)
  set Ab := P.capAbort μ n
  have hEv : MeasurableSet Ev := (measurableSet_allFalse _).diff (measurableSet_allFalse _)
  have hlaw : Q (P.coinOut μ ⁻¹' Ev) = bernoulliSample (P.samplingLaw μ hμpos) Ev := by
    rw [← P.coinOut_law hμpos, Measure.map_apply (P.measurable_coinOut μ) hEv]
  have h53 := P.lemma_5_3 hopt hμpos hμ hDμ
  rw [← hlaw] at h53
  have habort : Q Ab ≤ ENNReal.ofReal (1 / 100) := P.capAbort_le μ n
  set Ev' := P.coinOut μ ⁻¹' Ev
  have hsplit : Q Ev' ≤ Q (Ev' \ Ab) + Q Ab := by
    calc Q Ev' ≤ Q ((Ev' \ Ab) ∪ Ab) := measure_mono (fun x hx => by
          by_cases h : x ∈ Ab
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)
      _ ≤ Q (Ev' \ Ab) + Q Ab := measure_union_le _ _
  have hnum := success_numeric
  have hlt : ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 100) <
      ENNReal.ofReal ((1 - Real.exp (-(1 / 4))) / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  by_contra hcon
  push Not at hcon
  have : Q Ev' ≤ ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 100) :=
    hsplit.trans (add_le_add hcon habort)
  exact absurd (lt_of_lt_of_le (hlt.trans h53) this) (lt_irrefl _)

end PathSystem

section Tree

open Classical ExactMinCut.Graph

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-- **Theorem 5.1, probability, without an abort hypothesis.** For the tree path system of `G`
and `T`, with the cap `200(m + n)` (`n = |V|`) on the total ratio-coin iterations, the success
event has probability `> 1/10`. -/
theorem theorem_5_1_probability' (G : Multigraph V α) (T : RootedTree V) {e f : T.TEdge}
    (hopt : (treePathSystem G T).IsShortestOptimalPair e f) {μ : ℝ} (hμpos : 0 < μ)
    (hμ : ∀ g, μ ≤ (treePathSystem G T).A g) (hDμ : (treePathSystem G T).D e f < μ) :
    ENNReal.ofReal (1 / 10) < coinSpace α
      ((treePathSystem G T).coinOut μ ⁻¹'
          (allFalse ((treePathSystem G T).cutBoundary e f) \
            allFalse ((treePathSystem G T).cutBoundary e f ∪ (treePathSystem G T).common e f)) \
        (treePathSystem G T).capAbort μ (Fintype.card V)) :=
  (treePathSystem G T).probability_with_cap hopt hμpos hμ hDμ (Fintype.card V)

end Tree

section FamilySize

open ExactMinCut.Graph

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

/-- The pair produced by the forward selection from index `i` (if any). -/
def fwdPair (ℓ : ℕ) (A : ℕ → ℝ) (i : ℕ) : ℕ × ℕ :=
  if h : ∃ d, NearestFwd (cycCap A ℓ) ℓ i d then
    if i + h.choose < ℓ then (i, i + h.choose) else (i + h.choose - ℓ, i)
  else (0, 0)

/-- The pair produced by the backward selection from index `i` (if any). -/
def backPair (ℓ : ℕ) (A : ℕ → ℝ) (i : ℕ) : ℕ × ℕ :=
  if h : ∃ d, NearestBack (cycCap A ℓ) ℓ i d then
    if h.choose ≤ i then (i - h.choose, i) else (i, i + ℓ - h.choose)
  else (0, 0)

/-- Every selected index pair is the forward or backward selection of some index. -/
lemma sel_subset (ℓ : ℕ) (A : ℕ → ℝ) :
    ((range ℓ ×ˢ range ℓ).filter fun p => p.1 < p.2 ∧ Sel ℓ A p.1 p.2) ⊆
      (range ℓ).image (fwdPair ℓ A) ∪ (range ℓ).image (backPair ℓ A) := by
  intro p hp
  obtain ⟨-, -, hsel⟩ := mem_filter.1 hp
  rcases hsel with ⟨i, d, hi, hN, hc⟩ | ⟨i, d, hi, hN, hc⟩
  · refine mem_union_left _ (mem_image.2 ⟨i, mem_range.2 hi, ?_⟩)
    unfold fwdPair
    split_ifs with h0 h1
    · have hd : h0.choose = d := NearestFwd.unique h0.choose_spec hN
      rw [hd] at h1 ⊢
      rcases hc with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · exact Prod.ext h3.symm h4.symm
      · omega
    · have hd : h0.choose = d := NearestFwd.unique h0.choose_spec hN
      rw [hd] at h1 ⊢
      rcases hc with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · omega
      · exact Prod.ext h3.symm h4.symm
    · exact absurd ⟨d, hN⟩ h0
  · refine mem_union_right _ (mem_image.2 ⟨i, mem_range.2 hi, ?_⟩)
    unfold backPair
    split_ifs with h0 h1
    · have hd : h0.choose = d := NearestBack.unique h0.choose_spec hN
      rw [hd] at h1 ⊢
      rcases hc with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · exact Prod.ext h3.symm h4.symm
      · omega
    · have hd : h0.choose = d := NearestBack.unique h0.choose_spec hN
      rw [hd] at h1 ⊢
      rcases hc with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · omega
      · exact Prod.ext h3.symm h4.symm
    · exact absurd ⟨d, hN⟩ h0

/-- **Per-class size.** A class contributes at most two selected pairs per edge. -/
theorem card_pairsOf_le (G : Multigraph V α) (T : RootedTree V) (samp : Finset α)
    (s : Finset α) : (pairsOf G T samp s).card ≤ 2 * (cls G T samp s).card := by
  unfold pairsOf
  split_ifs with h
  · set ℓ := (cls G T samp s).card
    set A : ℕ → ℝ := fun k => (treePathSystem G T).A (clsSeq G T samp s h.1 h.2 k)
    calc _ ≤ ((range ℓ ×ˢ range ℓ).filter fun p => p.1 < p.2 ∧ Sel ℓ A p.1 p.2).card :=
          card_image_le
      _ ≤ ((range ℓ).image (fwdPair ℓ A) ∪ (range ℓ).image (backPair ℓ A)).card :=
          card_le_card (sel_subset ℓ A)
      _ ≤ ℓ + ℓ := (card_union_le _ _).trans
          (add_le_add (card_image_le.trans_eq (card_range ℓ))
            (card_image_le.trans_eq (card_range ℓ)))
      _ = 2 * ℓ := by ring
  · simp

/-- **Linear size of the candidate family.** At most twice the number of tree edges. -/
theorem card_family_le (G : Multigraph V α) (T : RootedTree V) (samp : Finset α) :
    (family G T samp).card ≤ 2 * Fintype.card T.TEdge := by
  unfold family
  calc _ ≤ ∑ s ∈ univ.image (sigma G T samp), (pairsOf G T samp s).card := card_biUnion_le
    _ ≤ ∑ s ∈ univ.image (sigma G T samp), 2 * (cls G T samp s).card :=
        sum_le_sum fun s _ => card_pairsOf_le G T samp s
    _ = 2 * Fintype.card T.TEdge := by
        rw [← mul_sum, ← card_univ, card_eq_sum_card_image (sigma G T samp) univ]
        rfl

end FamilySize

end

end ExactMinCut.Section05

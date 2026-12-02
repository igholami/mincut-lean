import Mathlib
import ExactMinCut.Section09.ArbitrarySlot
import ExactMinCut.Section09.ClosureProbability
import ExactMinCut.Section09.Numerics

/-!
# Theorem 9.9 (closure under one recursive step), slot form

Paper reference: §9.6, Theorem 9.9 and its proof: "Conditional on an outer history and a useful
index, the fresh predecessor succeeds with probability at least `p`. The common success probability
is thus at least `.998(p/200 − p/10000) − p/10000 > p/1000`."

**Model.** The outer process is the slot process `hist (slotLawS S) N` of `SlotDrift.lean`,
conditional on one fixed initial-tree history. `b₀ h` is the selected batch boundary of history `h`
(the stopping rule); `StopFail h` is the event that it is not a valid boundary through the horizon.
A uniform index `I ∈ [0, K)` is chosen, the forest prefix of index `I` is contracted, and the
predecessor runs on the quotient. The predecessor is abstract: `q h I ∈ [0,1]` is its success
probability on history `h` from index `I`.

* `slot_closure` (generic): if every *good* index (in the sense of a target type, at the selected
  boundary) gives `q ≥ p`, and the stopping and counting failures have total probability at most
  `p/10000`, with the counting failure being "fewer than `c ≥ K/200` good indices at some valid
  boundary", then `E[(1/K) ∑_I q h I] ≥ p/200 − p/10000`.
* `cut_closure`, `marked49_closure`, `marked74_closure`: the three target types, with the counting
  failure discharged by `useful_slot`, `guarantee1_slot`, `guarantee2_slot`.
* `theorem_9_9_total`: with initial-tree avoidance `≥ .998` and cap failure `≤ p/10000`, the total
  success probability exceeds `p/1000`.

**Hypotheses standing for unformalized parts** (stated explicitly in each theorem):
* `hgood`: from a good index the predecessor succeeds with probability `≥ p`. This stands for the
  predecessor's guarantee applied to the quotient (including the quotient minimum-cut transfer (10)
  and the residual-capacity reading of "good", Lemma 8.5's marked-edge count, and the fact that
  prefix reconstruction only lowers the historical count);
* `hstop`: the stopping failure bound (15) in the indicator form used here (`markov_15` proves it in
  the slot model for the last index);
* `hsum`: the numeric condition `(stopping) + (counting) ≤ p/10000`, which the choice of `K` in
  Theorem 9.9 secures via (23) (`lemma_9_8_bound`);
* `theorem_9_9_total` takes the avoidance probability (12) and the cap failure as hypotheses, and
  composes the conditional bound over initial-tree histories as an affine bound (`a · s − cap`).
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

/-- Counting a subset of `range K` over `Fin K`. -/
lemma card_fin_mem (K : ℕ) (s : Finset ℕ) (hs : s ⊆ range K) :
    ((univ : Finset (Fin K)).filter fun j : Fin K => (j : ℕ) ∈ s).card = s.card := by
  refine card_bij (fun j _ => (j : ℕ)) (fun j hj => (mem_filter.1 hj).2)
    (fun a _ b _ hab => Fin.ext hab) (fun b hb => ?_)
  exact ⟨⟨b, mem_range.1 (hs hb)⟩, mem_filter.2 ⟨mem_univ _, hb⟩, rfl⟩

/-- **Generic closure in slot form.** `goodSet h b ⊆ range K` is the set of good indices of
history `h` at boundary `b`. -/
theorem slot_closure (μ : PMF (List ℕ)) {K : ℕ} (hK : 0 < K) (nE : ℕ) (tb : ℕ → ℝ)
    (Tmax c : ℝ) (hc : (K : ℝ) / 200 ≤ c) (goodSet : List ℕ → ℕ → Finset ℕ)
    (hsub : ∀ h b, goodSet h b ⊆ range K)
    (b₀ : List ℕ → ℕ) (StopFail : List ℕ → Prop)
    (hstopdef : ∀ h, ¬StopFail h → (b₀ h + 1) * nE ≤ h.length ∧ tb (b₀ h) ≤ Tmax)
    {Es Ec : ℝ≥0∞} (hstop : Ex μ (fun h => if StopFail h then 1 else 0) ≤ Es)
    (hcnt : Ex μ (fun h => if ∃ b, (b + 1) * nE ≤ h.length ∧ tb b ≤ Tmax ∧
      ((goodSet h b).card : ℝ) < c then 1 else 0) ≤ Ec)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hsum : Es + Ec ≤ ENNReal.ofReal (p / 10000))
    (q : List ℕ → Fin K → ℝ) (hq0 : ∀ h i, 0 ≤ q h i)
    (hgood : ∀ h (i : Fin K), (i : ℕ) ∈ goodSet h (b₀ h) → p ≤ q h i) :
    ENNReal.ofReal (p / 200 - p / 10000) ≤
      Ex μ (fun h => ENNReal.ofReal ((∑ i, q h i) / K)) := by
  set Cnt : List ℕ → Prop := fun h => ∃ b, (b + 1) * nE ≤ h.length ∧ tb b ≤ Tmax ∧
    ((goodSet h b).card : ℝ) < c with hCnt
  -- pointwise: `p/200 ≤ average + (p/200)·(1[StopFail] + 1[Cnt])`
  have hpt : ∀ h, ENNReal.ofReal (p / 200) ≤ ENNReal.ofReal ((∑ i, q h i) / K) +
      ENNReal.ofReal (p / 200) * ((if StopFail h then 1 else 0) + if Cnt h then 1 else 0) := by
    intro h
    by_cases hs : StopFail h
    · rw [ite_eq_left hs]
      calc ENNReal.ofReal (p / 200) = ENNReal.ofReal (p / 200) * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal (p / 200) * (1 + if Cnt h then 1 else 0) :=
            mul_le_mul_right (le_self_add) _
        _ ≤ _ := le_add_self
    by_cases hb : Cnt h
    · rw [ite_eq_left hb]
      calc ENNReal.ofReal (p / 200) = ENNReal.ofReal (p / 200) * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal (p / 200) * ((if StopFail h then 1 else 0) + 1) :=
            mul_le_mul_right (le_add_self) _
        _ ≤ _ := le_add_self
    rw [ite_eq_right hs, ite_eq_right hb, add_zero, mul_zero, add_zero]
    apply ENNReal.ofReal_le_ofReal
    simp only [hCnt, not_exists, not_and, not_lt] at hb
    obtain ⟨h1, h2⟩ := hstopdef h hs
    have hcard := hb (b₀ h) h1 h2
    refine average_over_index hK ((univ : Finset (Fin K)).filter fun j : Fin K =>
      (j : ℕ) ∈ goodSet h (b₀ h)) ?_ (q h) (hq0 h) hp fun i hi => hgood h i (mem_filter.1 hi).2
    rw [card_fin_mem K _ (hsub h (b₀ h))]
    linarith
  have hE := Ex_mono μ hpt
  rw [Ex_const, Ex_add, Ex_const_mul, Ex_add] at hE
  have hbad : Ex μ (fun h => if StopFail h then 1 else 0) + Ex μ (fun h => if Cnt h then 1 else 0)
      ≤ ENNReal.ofReal (p / 10000) := (add_le_add hstop hcnt).trans hsum
  have hsmall : ENNReal.ofReal (p / 200) * (Ex μ (fun h => if StopFail h then 1 else 0) +
      Ex μ (fun h => if Cnt h then 1 else 0)) ≤ ENNReal.ofReal (p / 10000) := by
    calc _ ≤ 1 * ENNReal.ofReal (p / 10000) :=
          mul_le_mul' (ENNReal.ofReal_le_one.2 (by linarith)) hbad
      _ = ENNReal.ofReal (p / 10000) := one_mul _
  have h2 := hE.trans (add_le_add le_rfl hsmall)
  rw [ENNReal.ofReal_sub _ (by positivity)]
  exact tsub_le_iff_right.2 h2

/-- **Theorem 9.9, final arithmetic.** With initial-tree avoidance `a ≥ .998`, conditional success
`s ≥ p/200 − p/10000` and cap failure `≤ p/10000`, the success probability `a s − cap` exceeds
`p/1000`. -/
theorem theorem_9_9_total {p a s cap : ℝ} (hp : 0 < p) (ha : 998 / 1000 ≤ a)
    (hs : p / 200 - p / 10000 ≤ s) (hcap : cap ≤ p / 10000) : p / 1000 < a * s - cap := by
  have hs0 : 0 ≤ s := le_trans (by linarith) hs
  have h1 : 998 / 1000 * (p / 200 - p / 10000) ≤ a * s :=
    mul_le_mul ha hs (by linarith) (by linarith)
  have := theorem_9_9_numeric hp
  linarith

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

variable (G : Multigraph V E) (K : ℕ) (S : Schedule E)

/-- **Closure for a fixed minimum cut (slot form).** -/
theorem cut_closure [Nonempty V] (C : Finset V) (hKn : 1000 ≤ K) {δ : ℝ}
    (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hcut : ∑ a ∈ univ.filter (G.Crosses C), G.cap a ≤ G.minCut)
    (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB S a h ≤ 3 * K) (n : ℕ)
    (b₀ : List ℕ → ℕ) (StopFail : List ℕ → Prop)
    (hstopdef : ∀ h, ¬StopFail h → (b₀ h + 1) * Fintype.card E ≤ h.length ∧
      S.t (b₀ h) ≤ 2004 / 1000 * K / G.minCut)
    {Es : ℝ≥0∞} (hstop : Ex (hist (slotLawS S) n) (fun h => if StopFail h then 1 else 0) ≤ Es)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hsum : Es + (∑ _i ∈ Icc 1 K, 2 * ENNReal.ofReal (exp (-(K / 192000000))) +
        ENNReal.ofReal (exp (-(3 / 10 ^ 6 * K)))) ≤ ENNReal.ofReal (p / 10000))
    (q : List ℕ → Fin K → ℝ) (hq0 : ∀ h i, 0 ≤ q h i)
    (hgood : ∀ h (i : Fin K),
      (targetCount G C (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 0 ∨
        (targetCount G C (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 1 ∧
          ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
            (h.take ((b₀ h + 1) * Fintype.card E))) a i), G.cap a ≤ 74 / 100 * G.minCut) ∨
        (targetCount G C (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 2 ∧
          ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
            (h.take ((b₀ h + 1) * Fintype.card E))) a i), G.cap a ≤ 49 / 100 * G.minCut)) →
      p ≤ q h i) :
    ENNReal.ofReal (p / 200 - p / 10000) ≤
      Ex (hist (slotLawS S) n) (fun h => ENNReal.ofReal ((∑ i, q h i) / K)) := by
  have hK : 0 < K := by omega
  exact slot_closure (hist (slotLawS S) n) hK (Fintype.card E) S.t (2004 / 1000 * K / G.minCut)
    (K / 100) (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith)
    (fun h b => (range K).filter fun j =>
      targetCount G C (stOf G K S (h.take ((b + 1) * Fintype.card E))) j = 0 ∨
      (targetCount G C (stOf G K S (h.take ((b + 1) * Fintype.card E))) j = 1 ∧
        ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
          (h.take ((b + 1) * Fintype.card E))) a j), G.cap a ≤ 74 / 100 * G.minCut) ∨
      (targetCount G C (stOf G K S (h.take ((b + 1) * Fintype.card E))) j = 2 ∧
        ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
          (h.take ((b + 1) * Fintype.card E))) a j), G.cap a ≤ 49 / 100 * G.minCut))
    (fun _ _ => filter_subset _ _) b₀ StopFail hstopdef hstop
    (useful_slot G K C S hKn hδ hlam hcut htrees hlo hhi hmesh ht0 hmono ht0small hv n)
   
    hp hp1 hsum q hq0 fun h i hi => hgood h i (mem_filter.1 hi).2

/-- **Closure for a marked set of capacity `≤ .49λ` (slot form).** Good: no marked acceptance. -/
theorem marked49_closure (B : Finset E) (hlam : 0 < G.minCut) (hK : 1000 ≤ (K : ℝ))
    (hBcap : ∑ b ∈ B, G.cap b ≤ 49 / 100 * G.minCut)
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K) (n : ℕ)
    (b₀ : List ℕ → ℕ) (StopFail : List ℕ → Prop)
    (hstopdef : ∀ h, ¬StopFail h → (b₀ h + 1) * Fintype.card E ≤ h.length ∧
      S.t (b₀ h) ≤ 2004 / 1000 * K / G.minCut)
    {Es : ℝ≥0∞} (hstop : Ex (hist (slotLawS S) n) (fun h => if StopFail h then 1 else 0) ≤ Es)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hsum : Es + ENNReal.ofReal (exp (-(K / 187500))) ≤ ENNReal.ofReal (p / 10000))
    (q : List ℕ → Fin K → ℝ) (hq0 : ∀ h i, 0 ≤ q h i)
    (hgood : ∀ h (i : Fin K),
      markCount B (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 0 → p ≤ q h i) :
    ENNReal.ofReal (p / 200 - p / 10000) ≤
      Ex (hist (slotLawS S) n) (fun h => ENNReal.ofReal ((∑ i, q h i) / K)) := by
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := by linarith
    exact_mod_cast this
  exact slot_closure (hist (slotLawS S) n) hK0 (Fintype.card E) S.t (2004 / 1000 * K / G.minCut)
    (K / 100) (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith)
    (fun h b => (range K).filter fun j =>
      markCount B (stOf G K S (h.take ((b + 1) * Fintype.card E))) j = 0)
    (fun _ _ => filter_subset _ _) b₀ StopFail hstopdef hstop
    (guarantee1_slot G K S B hlam hK hBcap hhi hv n)
    hp hp1 hsum q hq0 fun h i hi => hgood h i (mem_filter.1 hi).2

/-- **Closure for a marked set of capacity `≤ .74λ` (slot form).** Good: no marked acceptance, or
exactly one with residual marked capacity `≤ .49λ`. -/
theorem marked74_closure (B : Finset E) (hlam : 0 < G.minCut) (hKn : 1000 ≤ K) {δ : ℝ}
    (hδ : δ = 1 / (1024 * K + 1))
    (hBcap : ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K) (n : ℕ)
    (b₀ : List ℕ → ℕ) (StopFail : List ℕ → Prop)
    (hstopdef : ∀ h, ¬StopFail h → (b₀ h + 1) * Fintype.card E ≤ h.length ∧
      S.t (b₀ h) ≤ 2004 / 1000 * K / G.minCut)
    {Es : ℝ≥0∞} (hstop : Ex (hist (slotLawS S) n) (fun h => if StopFail h then 1 else 0) ≤ Es)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hsum : Es + (∑ _i ∈ range K, ENNReal.ofReal (exp (-((1 / 10 ^ 4) ^ 2 * K / 768))) +
        ENNReal.ofReal (exp (-((1 / 10 ^ 4) ^ 2 * K / 192))) +
        ENNReal.ofReal (exp (-(3 * K / 400)))) ≤ ENNReal.ofReal (p / 10000))
    (q : List ℕ → Fin K → ℝ) (hq0 : ∀ h i, 0 ≤ q h i)
    (hgood : ∀ h (i : Fin K),
      (markCount B (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 0 ∨
        (markCount B (stOf G K S (h.take ((b₀ h + 1) * Fintype.card E))) i = 1 ∧
          bext G K S B i h (b₀ h) ≤ 49 / 100 * G.minCut)) → p ≤ q h i) :
    ENNReal.ofReal (p / 200 - p / 10000) ≤
      Ex (hist (slotLawS S) n) (fun h => ENNReal.ofReal ((∑ i, q h i) / K)) := by
  have hK0 : 0 < K := by omega
  exact slot_closure (hist (slotLawS S) n) hK0 (Fintype.card E) S.t (2004 / 1000 * K / G.minCut)
    (K / 200) le_rfl
    (fun h b => (range K).filter fun j =>
      markCount B (stOf G K S (h.take ((b + 1) * Fintype.card E))) j = 0 ∨
      (markCount B (stOf G K S (h.take ((b + 1) * Fintype.card E))) j = 1 ∧
        bext G K S B j h b ≤ 49 / 100 * G.minCut))
    (fun _ _ => filter_subset _ _) b₀ StopFail hstopdef hstop
    (guarantee2_slot G K S B hlam hKn hδ hBcap hlo hhi hv n)
    hp hp1 hsum q hq0 fun h i hi => hgood h i (mem_filter.1 hi).2

end

end ExactMinCut.Section09

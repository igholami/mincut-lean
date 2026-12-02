import Mathlib
import ExactMinCut.Section09.SlotMarked
import ExactMinCut.Section09.ArbitraryMarkedSets

/-!
# Inequality (17) for arbitrary marked sets, slot form

Paper reference: §9.4: "Lemma 9.4, with deviation `ηK/8`, and a union over indices give
`S_i(s) ≥ (1 − δ) b_i(s) t(s) − ηK/8` simultaneously at all times, except with probability
`K e^{−η²K/768}`. … At physical times at least `K/(4λ)`, this implies `b_i(t) ≤ λ(S_i(t)/(λt) + η)`
(17)."

* `cumB_batch`: at the end of batch `b₀`, the accumulated mean of an edge is `cumMean b (b₀+1)`.
* `slot_17`: for one index `i`, the probability that (17) fails at some batch boundary with
  `K/(4λ) ≤ t ≤ 2.004K/λ` is at most `e^{−η²K/768}` (deviation `ηK/8`, rate bound `3K`).
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

variable {G : Multigraph V E} {K : ℕ} (S : Schedule E) (B : Finset E) (i : ℕ)

/-- At the end of batch `b₀` the accumulated mean of `b` is `cumMean b (b₀ + 1)`. -/
lemma cumB_batch (b : E) (h : List ℕ) (b0 : ℕ) (hlen : (b0 + 1) * Fintype.card E ≤ h.length) :
    cumB S b (h.take ((b0 + 1) * Fintype.card E)) = cumMean S b (b0 + 1) := by
  have hlen' : (h.take ((b0 + 1) * Fintype.card E)).length = (b0 + 1) * Fintype.card E := by
    rw [List.length_take]; exact min_eq_left hlen
  unfold cumB
  rw [acc_eq_sum, hlen', sum_slots _ (Fintype.card E) b0]
  unfold cumMean
  refine sum_congr rfl fun c hc => ?_
  have hn := Fintype.card_pos (α := E)
  have hlenk : ∀ r < Fintype.card E, ((h.take ((b0 + 1) * Fintype.card E)).take
      (c * Fintype.card E + r)).length = c * Fintype.card E + r := by
    intro r hr
    rw [List.length_take, hlen']
    have := mem_range.1 hc
    exact min_eq_left (by nlinarith)
  rw [← Fin.sum_univ_eq_sum_range (fun r => if slotEdge (E := E) ((h.take ((b0 + 1) *
    Fintype.card E)).take (c * Fintype.card E + r)).length = b then
      (S.mean (slotBatch (E := E) ((h.take ((b0 + 1) * Fintype.card E)).take
        (c * Fintype.card E + r)).length) (slotEdge ((h.take ((b0 + 1) * Fintype.card E)).take
          (c * Fintype.card E + r)).length) : ℝ) else 0)]
  have : ∀ r : Fin (Fintype.card E), (if slotEdge (E := E) ((h.take ((b0 + 1) *
      Fintype.card E)).take (c * Fintype.card E + r)).length = b then
      (S.mean (slotBatch (E := E) ((h.take ((b0 + 1) * Fintype.card E)).take
        (c * Fintype.card E + r)).length) (slotEdge ((h.take ((b0 + 1) * Fintype.card E)).take
          (c * Fintype.card E + r)).length) : ℝ) else 0) =
      if (Fintype.equivFin E).symm r = b then (S.mean c b : ℝ) else 0 := by
    intro r
    rw [hlenk r r.isLt, slotEdge_eq c r r.isLt, slotBatch_eq c r r.isLt, Fin.eta]
    split_ifs with hr
    · rw [hr]
    · rfl
  rw [sum_congr rfl fun r _ => this r]
  rw [Equiv.sum_comp (Fintype.equivFin E).symm (fun a => if a = b then (S.mean c b : ℝ) else 0)]
  simp

variable (G K) in
/-- The external capacity `b_i` of `B` at index `i` at the end of batch `b₀`. -/
def bext (h : List ℕ) (b0 : ℕ) : ℝ :=
  ∑ b ∈ B.filter (fun b => SepAt G (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) b i), G.cap b

/-- **(17), slot form, for one index.** -/
theorem slot_17 (hi : i < K) {δ : ℝ} (hlam : 0 < G.minCut) (hK : 1000 ≤ (K : ℝ))
    (hδ : δ = 1 / (1024 * K + 1))
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hBcap : ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K) (n : ℕ) :
    Ex (hist (slotLawS S) n) (fun h => if ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
        K / (4 * G.minCut) ≤ S.t b0 ∧ S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧
        ¬(bext G K S B i h b0 ≤ G.minCut * ((SB K B i (stOf G K S
          (h.take ((b0 + 1) * Fintype.card E))) : ℝ) / (G.minCut * S.t b0) + 1 / 10 ^ 4))
        then 1 else 0) ≤
      ENNReal.ofReal (exp (-((1 / 10 ^ 4) ^ 2 * K / 768))) := by
  set η : ℝ := 1 / 10 ^ 4
  set u : ℝ := η * K / 8
  have hK0 : (0 : ℝ) < K := by linarith
  have hu : 0 < u := by positivity
  have huv : u ≤ 2 * (3 * K) := by simp only [u, η]; nlinarith
  have hdev := marked_lower_deviation (G := G) S B i hi hu huv hv n
  have hexp : u ^ 2 / (4 * (3 * K)) = η ^ 2 * K / 768 := by
    simp only [u]; field_simp; ring
  rw [hexp] at hdev
  refine le_trans (Ex_mono _ fun h => ?_) hdev
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    obtain ⟨b0, hlen, ht, htmax, hfail⟩ := h1
    refine ⟨(b0 + 1) * Fintype.card E, hlen, ?_⟩
    set st := stOf G K S (h.take ((b0 + 1) * Fintype.card E))
    have hb0 : 0 ≤ bext G K S B i h b0 := sum_nonneg fun b _ => G.cap_nonneg b
    have hb : bext G K S B i h b0 ≤ 74 / 100 * G.minCut :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => G.cap_nonneg b).trans hBcap
    -- by `bound_17`, the deviation inequality must fail
    have hnot : ¬((1 - δ) * bext G K S B i h b0 * S.t b0 - η * K / 8 ≤ (SB K B i st : ℝ)) :=
      fun hd => hfail (bound_17 hlam hK rfl hδ hb0 hb ht htmax hd)
    push Not at hnot
    -- the envelope: `∑_{external} μ_b ≥ (1 − δ) b_i t`
    have henv : (1 - δ) * bext G K S B i h b0 * S.t b0 ≤
        ∑ b ∈ B.filter (fun b => SepAt G st b i), cumB S b (h.take ((b0 + 1) * Fintype.card E)) := by
      unfold bext
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun b _ => ?_
      rw [cumB_batch S b h b0 hlen]
      have := hlo b b0
      linarith
    have hu' : u = η * K / 8 := rfl
    linarith
  · exact zero_le
  · exact le_rfl

/-! ### (18): the total marked count -/

/-- The slot specification counting all occurrences of `B`. -/
def countSpec : SlotSpec where
  mean h := S.mean (slotBatch (E := E) h.length) (slotEdge h.length)
  budget _ := 0
  counted h := slotEdge (E := E) h.length ∈ B

lemma slotLaw_count : slotLaw (countSpec S B) = slotLawS S := rfl

/-- The mean of the counted slots is the accumulated mean of `B`. -/
lemma Mmean_count (h : List ℕ) : Mmean (countSpec S B) h = ∑ b ∈ B, cumB S b h := by
  induction h using List.reverseRecOn with
  | nil => simp [Mmean, cumB, Acc_nil]
  | append_singleton h x ih =>
    rw [Mmean, Acc_snoc, ← Mmean, ih]
    simp only [cumB]
    simp_rw [Acc_snoc]
    rw [sum_add_distrib, sum_ite_eq]
    simp only [countSpec]
    by_cases hb : slotEdge (E := E) h.length ∈ B <;> simp [hb]

/-- **(18), slot form.** Except with probability `e^{−η²K/192}`, at every batch time
`t ∈ [K/(4λ), 2.004K/λ]` the total count of `B` is at most `(.74 + η)λt`. -/
theorem slot_18 (hlam : 0 < G.minCut) (hK : 1000 ≤ (K : ℝ))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hBcap : ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K) (n : ℕ) :
    Ex (hist (slotLawS S) n) (fun h => if ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
        K / (4 * G.minCut) ≤ S.t b0 ∧
        (74 / 100 + 1 / 10 ^ 4) * G.minCut * S.t b0 <
          Zcount (countSpec S B) (h.take ((b0 + 1) * Fintype.card E))
        then 1 else 0) ≤
      ENNReal.ofReal (exp (-((1 / 10 ^ 4) ^ 2 * K / 192))) := by
  set η : ℝ := 1 / 10 ^ 4
  set u : ℝ := η * K / 4
  have hK0 : (0 : ℝ) < K := by linarith
  have hu : 0 < u := by positivity
  have huv : u ≤ 2 * (3 * K) := by simp only [u, η]; nlinarith
  have hdev := slot_upper_deviation (countSpec S B) hu huv
    (fun h => by rw [Mmean_count]; exact hv h) n
  rw [slotLaw_count] at hdev
  have hexp : u ^ 2 / (4 * (3 * K)) = η ^ 2 * K / 192 := by
    simp only [u]; field_simp; ring
  rw [hexp] at hdev
  refine le_trans (Ex_mono _ fun h => ?_) hdev
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    obtain ⟨b0, hlen, ht, hbig⟩ := h1
    refine ⟨(b0 + 1) * Fintype.card E, hlen, ?_⟩
    rw [Mmean_count]
    -- `∑_{b ∈ B} μ_b ≤ c(B) t ≤ .74 λ t`, and `ηK/4 ≤ ηλt`
    have hM : ∑ b ∈ B, cumB S b (h.take ((b0 + 1) * Fintype.card E)) ≤ 74 / 100 * G.minCut * S.t b0 := by
      have ht0 : 0 ≤ S.t b0 := le_trans (by positivity) ht
      calc ∑ b ∈ B, cumB S b (h.take ((b0 + 1) * Fintype.card E))
          = ∑ b ∈ B, cumMean S b (b0 + 1) := sum_congr rfl fun b _ => cumB_batch S b h b0 hlen
        _ ≤ ∑ b ∈ B, G.cap b * S.t b0 := sum_le_sum fun b _ => hhi b b0
        _ = (∑ b ∈ B, G.cap b) * S.t b0 := by rw [sum_mul]
        _ ≤ 74 / 100 * G.minCut * S.t b0 := mul_le_mul_of_nonneg_right hBcap ht0
    have hηt : u ≤ η * G.minCut * S.t b0 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * G.minCut)).1 ht
      simp only [u, η]; nlinarith
    have hsplit : (74 / 100 + η) * G.minCut * S.t b0 =
        74 / 100 * G.minCut * S.t b0 + η * G.minCut * S.t b0 := by ring
    have h1' : ∑ b ∈ B, cumB S b (h.take ((b0 + 1) * Fintype.card E)) + u ≤
        (74 / 100 + η) * G.minCut * S.t b0 := by
      rw [hsplit]; exact add_le_add hM hηt
    exact (lt_of_le_of_lt h1' hbig).le
  · exact zero_le
  · exact le_rfl

end

end ExactMinCut.Section09

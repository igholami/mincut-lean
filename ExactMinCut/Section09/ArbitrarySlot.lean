import Mathlib
import ExactMinCut.Section09.Lemma_9_7_Slot

/-!
# The two marked-set guarantees (§9.4), slot form

Paper reference: §9.4: "First suppose the capacity of `B` is at most `.49λ`. At the fixed horizon,
`Z_B` is Poisson with mean at most `.98196K`. A Poisson upper-tail bound therefore makes it at most
`.99K` … At least `K/100` indices have no marked acceptance." and the `.74λ` case, which yields at
least `K/200` useful indices.

* `acc_le_occP`: for any edge predicate, accepted copies never exceed occurrences.
* `markCount st B i`: marked acceptances at index `i`; `∑_{i<K} ≤ Z_B` (`marks_le_ZB`).
* `guarantee1_slot`: for `c(B) ≤ .49λ`, except with probability `e^{−5·10⁻⁶K}`, at every batch
  time `≤ 2.004K/λ` at least `K/100` indices have no marked acceptance.
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E) (K : ℕ)

/-- Accepted copies of edges in `B` over all indices. -/
def accB (B : Finset E) (st : PState E) : ℕ := ∑ j ∈ range K, ((st.acc j).filter (· ∈ B)).card

/-- Occurrences of edges in `B` in an event list. -/
def occB (B : Finset E) : List (Event E) → ℕ
  | [] => 0
  | .tree _ :: evs => occB B evs
  | .occ e :: evs => (if e ∈ B then 1 else 0) + occB B evs

lemma accB_step (B : Finset E) (st : PState E) (ev : Event E) :
    accB K B (step G K st ev) ≤ accB K B st +
      match ev with
      | .tree _ => 0
      | .occ e => if e ∈ B then 1 else 0 := by
  cases ev with
  | tree e =>
    have : accB K B (step G K st (.tree e)) = accB K B st := rfl
    rw [this]; exact Nat.le_add_right _ _
  | occ e =>
    rcases step_occ_cases (G := G) (K := K) st e with ⟨h, hst⟩ | ⟨_, hst⟩
    · rw [hst]
      set j0 := Nat.find h
      have hj0 : j0 < K := (Nat.find_spec h).1
      unfold accB
      dsimp only
      rw [← sum_erase_add _ _ (mem_range.2 hj0), ← sum_erase_add (range K) _ (mem_range.2 hj0)]
      have hrest : ∑ x ∈ (range K).erase j0, ((Function.update st.acc j0
          (insert e (st.acc j0)) x).filter (· ∈ B)).card =
          ∑ x ∈ (range K).erase j0, ((st.acc x).filter (· ∈ B)).card :=
        sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
      rw [hrest, Function.update_self]
      have hcard : ((insert e (st.acc j0)).filter (· ∈ B)).card ≤
          ((st.acc j0).filter (· ∈ B)).card + if e ∈ B then 1 else 0 := by
        by_cases hc : e ∈ B
        · rw [filter_insert, ite_eq_left hc, ite_eq_left hc]
          exact card_insert_le e _
        · rw [filter_insert, ite_eq_right hc, ite_eq_right hc, add_zero]
      omega
    · rw [hst]; exact Nat.le_add_right _ _

/-- **Accepted copies never exceed occurrences** (any edge set). -/
theorem acc_le_occB (B : Finset E) (evs : List (Event E)) :
    ∀ st : PState E, accB K B (runEvents G K st evs) ≤ accB K B st + occB B evs := by
  induction evs with
  | nil => intro st; simp [runEvents, occB]
  | cons ev evs ih =>
    intro st
    have h1 := accB_step G K B st ev
    have h2 := ih (step G K st ev)
    have : runEvents G K st (ev :: evs) = runEvents G K (step G K st ev) evs := rfl
    rw [this]
    cases ev with
    | tree e => simp only [occB] at h1 ⊢; omega
    | occ e => simp only [occB] at h1 ⊢; omega

lemma occB_append (B : Finset E) (l l' : List (Event E)) :
    occB B (l ++ l') = occB B l + occB B l' := by
  induction l with
  | nil => simp [occB]
  | cons ev l ih => cases ev <;> (simp [occB, ih]; try ring)

lemma occB_trees (B : Finset E) (l : List E) : occB B (l.map Event.tree) = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih => simpa [occB] using ih

lemma occB_copies (B : Finset E) (a : E) (x : ℕ) :
    occB B (List.replicate x (.occ a)) = if a ∈ B then x else 0 := by
  induction x with
  | zero => simp [occB]
  | succ x ih =>
    rw [List.replicate_succ]
    simp only [occB, ih]
    split_ifs <;> ring

variable [Nonempty E] (S : Schedule E)

/-- The occurrences of `B` along a history are counted by the slot model. -/
theorem occB_evsOf (B : Finset E) (h : List ℕ) :
    (occB B (evsOf S h) : ℝ) = Zcount (countSpec S B) h := by
  induction h using List.reverseRecOn with
  | nil => simp [evsOf, occB, Zcount, Acc_nil]
  | append_singleton h x ih =>
    rw [evsOf_snoc, occB_append, Zcount, Acc_snoc, ← Zcount, ← ih, slotEvents, occB_append,
      occB_copies]
    have ht : occB B (if h.length % Fintype.card E = 0 then
        (S.trees (slotBatch (E := E) h.length)).map Event.tree else []) = 0 := by
      split_ifs
      · exact occB_trees B _
      · rfl
    rw [ht, zero_add]
    simp only [countSpec]
    by_cases hb : slotEdge (E := E) h.length ∈ B <;> simp [hb]

/-- Marked acceptances at index `i`. -/
def markCount (B : Finset E) (st : PState E) (i : ℕ) : ℕ := ((st.acc i).filter (· ∈ B)).card

/-- **Marked acceptances never exceed marked occurrences.** -/
theorem marks_le_ZB (B : Finset E) (h : List ℕ) :
    (∑ i ∈ range K, markCount B (stOf G K S h) i : ℝ) ≤ Zcount (countSpec S B) h := by
  have h1 := acc_le_occB G K B (evsOf S h) PState.empty
  rw [← stOf_eq_run] at h1
  have h0 : accB K B (PState.empty : PState E) = 0 := by simp [accB, PState.empty]
  rw [h0, zero_add] at h1
  rw [← occB_evsOf]
  have : (accB K B (stOf G K S h) : ℝ) ≤ occB B (evsOf S h) := by exact_mod_cast h1
  simpa [accB, markCount] using this

/-- Indices with an acceptance are at most the total count. -/
lemma card_pos_le_sum (x : ℕ → ℕ) (K : ℕ) :
    (((range K).filter fun i => x i ≠ 0).card : ℝ) ≤ ∑ i ∈ range K, (x i : ℝ) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · have : 1 ≤ x i := Nat.one_le_iff_ne_zero.2 h
    exact_mod_cast this
  · exact Nat.cast_nonneg _

/-- **Guarantee 1 (slot form).** For a marked set with `c(B) ≤ .49λ`, except with probability
`e^{−K/187500}`, at every batch time `≤ 2.004K/λ` at least `K/100` indices have no marked
acceptance. -/
theorem guarantee1_slot (B : Finset E) (hlam : 0 < G.minCut) (hK : 1000 ≤ (K : ℝ))
    (hBcap : ∑ b ∈ B, G.cap b ≤ 49 / 100 * G.minCut)
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K) (n : ℕ) :
    Ex (hist (slotLawS S) n) (fun h => if ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
        S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧
        (((range K).filter fun i =>
          markCount B (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) i = 0).card : ℝ) < K / 100
        then 1 else 0) ≤
      ENNReal.ofReal (exp (-(K / 187500))) := by
  set u : ℝ := 8 / 1000 * K
  have hK0 : (0 : ℝ) < K := by linarith
  have hu : 0 < u := by positivity
  have huv : u ≤ 2 * (3 * K) := by simp only [u]; linarith
  have hdev := slot_upper_deviation (countSpec S B) hu huv
    (fun h => by rw [Mmean_count]; exact hv h) n
  rw [slotLaw_count] at hdev
  have hexp : u ^ 2 / (4 * (3 * K)) = K / 187500 := by
    simp only [u]; field_simp; ring
  rw [hexp] at hdev
  refine le_trans (Ex_mono _ fun h => ?_) hdev
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    obtain ⟨b0, hlen, htmax, hfew⟩ := h1
    refine ⟨(b0 + 1) * Fintype.card E, hlen, ?_⟩
    set σ := h.take ((b0 + 1) * Fintype.card E)
    rw [Mmean_count]
    -- the mean is at most `.98196K`
    have hM : ∑ b ∈ B, cumB S b σ ≤ 98196 / 100000 * K := by
      rcases le_or_gt 0 (S.t b0) with ht0 | ht0
      · calc ∑ b ∈ B, cumB S b σ = ∑ b ∈ B, cumMean S b (b0 + 1) :=
              sum_congr rfl fun b _ => cumB_batch S b h b0 hlen
          _ ≤ ∑ b ∈ B, G.cap b * S.t b0 := sum_le_sum fun b _ => hhi b b0
          _ = (∑ b ∈ B, G.cap b) * S.t b0 := by rw [sum_mul]
          _ ≤ 49 / 100 * G.minCut * (2004 / 1000 * K / G.minCut) :=
              mul_le_mul hBcap htmax ht0 (by positivity)
          _ = 98196 / 100000 * K := by field_simp; ring
      · have h0 : ∀ b ∈ B, cumB S b σ ≤ 0 := by
          intro b _
          rw [cumB_batch S b h b0 hlen]
          exact (hhi b b0).trans (mul_nonpos_of_nonneg_of_nonpos (G.cap_nonneg b) ht0.le)
        have := sum_nonpos h0
        linarith
    -- the marked acceptances are at most `Z_B`
    have hmarks := marks_le_ZB G K S B σ
    have hcount := card_pos_le_sum (fun i => markCount B (stOf G K S σ) i) K
    have hsplit := card_filter_add_card_filter_not (s := range K)
      (fun i => markCount B (stOf G K S σ) i = 0)
    rw [card_range] at hsplit
    have hsplit' : (((range K).filter fun i => markCount B (stOf G K S σ) i = 0).card : ℝ) +
        (((range K).filter fun i => markCount B (stOf G K S σ) i ≠ 0).card : ℝ) = K := by
      exact_mod_cast hsplit
    by_contra hc; push Not at hc
    have hu' : u = 8 / 1000 * K := rfl
    have : (∑ i ∈ range K, (markCount B (stOf G K S σ) i : ℝ)) ≤
        Zcount (countSpec S B) σ := by exact_mod_cast hmarks
    linarith
  · exact zero_le
  · exact le_rfl

/-- Cumulative marked acceptances as the marked count `S_i`. -/
lemma cum_mark_eq (B : Finset E) (st : PState E) {i : ℕ} (hi : i < K) :
    cum (fun j => markCount B st j) (i + 1) = SB K B i st := by
  unfold cum markCount SB accIn
  rw [show min (i + 1) K = i + 1 by omega]
  have h1 : ∀ j, ((st.acc j).filter (· ∈ B)).card = ∑ b ∈ B, if b ∈ st.acc j then 1 else 0 := by
    intro j
    rw [← card_filter]
    congr 1
    ext b; simp [and_comm]
  simp_rw [h1, card_filter]
  exact sum_comm

/-- **Guarantee 2 (slot form).** For a marked set with `c(B) ≤ .74λ`, except with probability
`K e^{−η²K/768} + e^{−η²K/192} + e^{−3K/400}` (`η = 10⁻⁴`), at every batch time `≤ 2.004K/λ`
at least `K/200` indices are good: no marked acceptance, or exactly one and residual marked
capacity `≤ .49λ`. -/
theorem guarantee2_slot (B : Finset E) (hlam : 0 < G.minCut) (hKn : 1000 ≤ K) {δ : ℝ}
    (hδ : δ = 1 / (1024 * K + 1))
    (hBcap : ∑ b ∈ B, G.cap b ≤ 74 / 100 * G.minCut)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ 3 * K) (n : ℕ) :
    Ex (hist (slotLawS S) n) (fun h => if ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
        S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧
        (((range K).filter fun i =>
          markCount B (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) i = 0 ∨
          (markCount B (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) i = 1 ∧
            bext G K S B i h b0 ≤ 49 / 100 * G.minCut)).card : ℝ) < K / 200
        then 1 else 0) ≤
      ∑ _i ∈ range K, ENNReal.ofReal (exp (-((1 / 10 ^ 4) ^ 2 * K / 768))) +
        ENNReal.ofReal (exp (-((1 / 10 ^ 4) ^ 2 * K / 192))) +
        ENNReal.ofReal (exp (-(3 * K / 400))) := by
  have hK : (1000 : ℝ) ≤ K := by exact_mod_cast hKn
  have hK0 : (0 : ℝ) < K := by linarith
  set η : ℝ := 1 / 10 ^ 4
  -- the bad events
  set F17 : ℕ → List ℕ → Prop := fun i h => ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
    K / (4 * G.minCut) ≤ S.t b0 ∧ S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧
    ¬(bext G K S B i h b0 ≤ G.minCut * ((SB K B i (stOf G K S
      (h.take ((b0 + 1) * Fintype.card E))) : ℝ) / (G.minCut * S.t b0) + 1 / 10 ^ 4))
  set F18 : List ℕ → Prop := fun h => ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
    K / (4 * G.minCut) ≤ S.t b0 ∧
    (74 / 100 + 1 / 10 ^ 4) * G.minCut * S.t b0 <
      Zcount (countSpec S B) (h.take ((b0 + 1) * Fintype.card E))
  set Fe : List ℕ → Prop := fun h => ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
    S.t b0 < K / (4 * G.minCut) ∧
    (K : ℝ) / 2 < Zcount (countSpec S B) (h.take ((b0 + 1) * Fintype.card E))
  -- the early-time bound
  have hearly : Ex (hist (slotLawS S) n) (fun h => if Fe h then 1 else 0) ≤
      ENNReal.ofReal (exp (-(3 * K / 400))) := by
    set u : ℝ := 3 / 10 * K
    have hu : 0 < u := by positivity
    have huv : u ≤ 2 * (3 * K) := by simp only [u]; linarith
    have hdev := slot_upper_deviation (countSpec S B) hu huv
      (fun h => by rw [Mmean_count]; exact hv h) n
    rw [slotLaw_count] at hdev
    have hexp : u ^ 2 / (4 * (3 * K)) = 3 * K / 400 := by simp only [u]; field_simp; ring
    rw [hexp] at hdev
    refine le_trans (Ex_mono _ fun h => ?_) hdev
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      obtain ⟨b0, hlen, ht, hbig⟩ := h1
      refine ⟨(b0 + 1) * Fintype.card E, hlen, ?_⟩
      rw [Mmean_count]
      have hM : ∑ b ∈ B, cumB S b (h.take ((b0 + 1) * Fintype.card E)) ≤ 185 / 1000 * K := by
        rcases le_or_gt 0 (S.t b0) with ht0 | ht0
        · calc ∑ b ∈ B, cumB S b (h.take ((b0 + 1) * Fintype.card E))
              = ∑ b ∈ B, cumMean S b (b0 + 1) := sum_congr rfl fun b _ => cumB_batch S b h b0 hlen
            _ ≤ ∑ b ∈ B, G.cap b * S.t b0 := sum_le_sum fun b _ => hhi b b0
            _ = (∑ b ∈ B, G.cap b) * S.t b0 := by rw [sum_mul]
            _ ≤ 74 / 100 * G.minCut * (K / (4 * G.minCut)) :=
                mul_le_mul hBcap ht.le ht0 (by positivity)
            _ = 185 / 1000 * K := by field_simp; ring
        · have h0 : ∀ b ∈ B, cumB S b (h.take ((b0 + 1) * Fintype.card E)) ≤ 0 := by
            intro b _
            rw [cumB_batch S b h b0 hlen]
            exact (hhi b b0).trans (mul_nonpos_of_nonneg_of_nonpos (G.cap_nonneg b) ht0.le)
          have := sum_nonpos h0
          linarith
      have hu' : u = 3 / 10 * K := rfl
      linarith
    · exact zero_le
    · exact le_rfl
  -- pointwise: failure implies one of the bad events
  have hpt : ∀ h : List ℕ, (if ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
        S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧
        (((range K).filter fun i =>
          markCount B (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) i = 0 ∨
          (markCount B (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) i = 1 ∧
            bext G K S B i h b0 ≤ 49 / 100 * G.minCut)).card : ℝ) < K / 200
        then (1 : ℝ≥0∞) else 0) ≤
      (if ∃ i ∈ range K, F17 i h then 1 else 0) + (if F18 h then 1 else 0) +
        (if Fe h then 1 else 0) := by
    intro h
    by_cases h1 : ∃ i ∈ range K, F17 i h
    · rw [ite_eq_left h1]; split_ifs <;> simp
    by_cases h2 : F18 h
    · rw [ite_eq_left h2]; split_ifs <;> simp
    by_cases h3 : Fe h
    · rw [ite_eq_left h3]; split_ifs <;> simp
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
    split_ifs with hev
    swap
    · exact le_rfl
    · exfalso
      obtain ⟨b0, hlen, htmax, hfew⟩ := hev
      set σ := h.take ((b0 + 1) * Fintype.card E)
      set x : ℕ → ℕ := fun i => markCount B (stOf G K S σ) i
      set t := S.t b0
      have hmarks : (cum x K : ℝ) ≤ Zcount (countSpec S B) σ := by
        have := marks_le_ZB G K S B σ
        simpa [cum, x] using this
      have hsplit := card_filter_add_card_filter_not (s := range K) (fun i => x i = 0)
      rw [card_range] at hsplit
      have hpos := card_pos_le_sum x K
      rcases lt_or_ge t (K / (4 * G.minCut)) with hearly' | hlate
      · -- early: `Z_B ≤ K/2`, hence at least half the indices are free of marks
        have hZ : Zcount (countSpec S B) σ ≤ K / 2 := by
          by_contra hc; push Not at hc; exact h3 ⟨b0, hlen, hearly', hc⟩
        have hzero : (K : ℝ) / 2 ≤ (((range K).filter fun i => x i = 0).card : ℝ) := by
          have hs : (((range K).filter fun i => x i = 0).card : ℝ) +
              (((range K).filter fun i => ¬x i = 0).card : ℝ) = K := by exact_mod_cast hsplit
          have hc : (cum x K : ℝ) = ∑ i ∈ range K, (x i : ℝ) := by simp [cum]
          linarith
        have hsub : (range K).filter (fun i => x i = 0) ⊆ (range K).filter fun i =>
            markCount B (stOf G K S σ) i = 0 ∨
            (markCount B (stOf G K S σ) i = 1 ∧ bext G K S B i h b0 ≤ 49 / 100 * G.minCut) :=
          fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1, Or.inl (mem_filter.1 hi).2⟩
        have hcr := (Nat.cast_le (α := ℝ)).2 (card_le_card hsub)
        linarith
      · -- late: the charging bound with `A = λt`, `u = (.49 − η)A`
        set A := G.minCut * t
        have hA0 : 0 ≤ A := mul_nonneg hlam.le (le_trans (by positivity) hlate)
        have hAK : A ≤ 2004 / 1000 * K := by
          have := mul_le_mul_of_nonneg_left htmax hlam.le
          rwa [show G.minCut * (2004 / 1000 * K / G.minCut) = 2004 / 1000 * K by field_simp] at this
        have hZ : Zcount (countSpec S B) σ ≤ (74 / 100 + η) * A := by
          by_contra hc; push Not at hc
          apply h2; refine ⟨b0, hlen, hlate, ?_⟩
          simp only [A] at hc; linarith
        have hnon := nonuseful_count x hA0 rfl hZ hmarks hAK
        -- useful indices are good
        have hsub : (range K).filter (fun i => UsefulArb x ((49 / 100 - η) * A) i) ⊆
            (range K).filter fun i => markCount B (stOf G K S σ) i = 0 ∨
            (markCount B (stOf G K S σ) i = 1 ∧ bext G K S B i h b0 ≤ 49 / 100 * G.minCut) := by
          intro i hi
          obtain ⟨hiK, hU⟩ := mem_filter.1 hi
          refine mem_filter.2 ⟨hiK, ?_⟩
          rcases hU with h0 | ⟨h1', hcum⟩
          · exact Or.inl h0
          · refine Or.inr ⟨h1', ?_⟩
            have hnot : ¬F17 i h := fun hc => h1 ⟨i, hiK, hc⟩
            have h17 : bext G K S B i h b0 ≤ G.minCut * ((SB K B i (stOf G K S σ) : ℝ) /
                (G.minCut * t) + 1 / 10 ^ 4) := by
              by_contra hc; exact hnot ⟨b0, hlen, hlate, htmax, hc⟩
            rw [← cum_mark_eq K B _ (mem_range.1 hiK)] at h17
            have htpos : 0 < t := lt_of_lt_of_le (by positivity) hlate
            have hlt : 0 < G.minCut * t := mul_pos hlam htpos
            have : (cum x (i + 1) : ℝ) / (G.minCut * t) ≤ 49 / 100 - η := by
              rw [div_le_iff₀ hlt]; simp only [A] at hcum; linarith
            have hη : η = 1 / 10 ^ 4 := rfl
            calc bext G K S B i h b0 ≤ G.minCut * ((cum x (i + 1) : ℝ) / (G.minCut * t) +
                  1 / 10 ^ 4) := h17
              _ ≤ G.minCut * (49 / 100 - η + 1 / 10 ^ 4) := by
                  apply mul_le_mul_of_nonneg_left _ hlam.le; linarith
              _ = 49 / 100 * G.minCut := by rw [hη]; ring
        have hsplit2 := card_filter_add_card_filter_not (s := range K)
          (fun i => UsefulArb x ((49 / 100 - η) * A) i)
        rw [card_range] at hsplit2
        have hs2 : (((range K).filter fun i => UsefulArb x ((49 / 100 - η) * A) i).card : ℝ) +
            (((range K).filter fun i => ¬UsefulArb x ((49 / 100 - η) * A) i).card : ℝ) = K := by
          exact_mod_cast hsplit2
        have hc' := (Nat.cast_le (α := ℝ)).2 (card_le_card hsub)
        have := arbitrary_074_useful (u := (((range K).filter fun i =>
          UsefulArb x ((49 / 100 - η) * A) i).card : ℝ)) hK (by linarith)
        linarith
  refine (Ex_mono _ hpt).trans ?_
  rw [Ex_add, Ex_add]
  have hU : Ex (hist (slotLawS S) n) (fun h => if ∃ i ∈ range K, F17 i h then 1 else 0) ≤
      ∑ i ∈ range K, Ex (hist (slotLawS S) n) (fun h => if F17 i h then 1 else 0) := by
    convert Ex_union_le (hist (slotLawS S) n) (range K) F17 using 3
  refine add_le_add (add_le_add (hU.trans (sum_le_sum fun i hi => ?_)) ?_) hearly
  · exact slot_17 S B i (mem_range.1 hi) hlam hK hδ hlo hBcap hv n
  · exact slot_18 S B hlam hK hhi hBcap hv n

end

end ExactMinCut.Section09

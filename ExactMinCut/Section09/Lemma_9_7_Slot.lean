import Mathlib
import ExactMinCut.Section09.Lemma_9_6_Slot
import ExactMinCut.Section09.Lemma_9_7

/-!
# Useful indices for a fixed minimum cut (§9.5), slot form: probabilistic ingredients

Paper reference: §9.5: "At the fixed horizon, `Z` is Poisson with mean at most `2.004K`. It exceeds
`2.01K` only with exponentially small probability. Together with Lemma 9.6, this yields a constant
useful-index fraction" (Lemma 9.7).

* `Ex_union_le`: a union bound for indicator expectations.
* `acc_le_occ`: accepted target copies never exceed target occurrences (`S_K ≤ Z`).
* `Z_tail`: `P[Z > 2.01K at some batch time ≤ 2.004K/λ] ≤ e^{−3·10⁻⁶ K}`.
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

/-- **Union bound** for indicators under a PMF. -/
theorem Ex_union_le {β ι : Type*} (μ : PMF β) (s : Finset ι) (P : ι → β → Prop) :
    Ex μ (fun b => if ∃ i ∈ s, P i b then 1 else 0) ≤
      ∑ i ∈ s, Ex μ (fun b => if P i b then 1 else 0) := by
  have hpt : ∀ b, (if ∃ i ∈ s, P i b then (1 : ℝ≥0∞) else 0) ≤
      ∑ i ∈ s, if P i b then 1 else 0 := by
    intro b
    split_ifs with h
    · obtain ⟨i, hi, hP⟩ := h
      calc (1 : ℝ≥0∞) = if P i b then 1 else 0 := by rw [ite_eq_left hP]
        _ ≤ ∑ i ∈ s, if P i b then 1 else 0 :=
          single_le_sum (f := fun i => if P i b then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hi
    · exact zero_le
  refine (Ex_mono μ hpt).trans (le_of_eq ?_)
  unfold Ex
  simp_rw [mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E) (K : ℕ) (C : Finset V)

/-- Total accepted target copies over all indices. -/
def accTotal (st : PState E) : ℕ := ∑ j ∈ range K, targetCount G C st j

/-- One event raises the accepted total by at most one, and only for a target occurrence. -/
lemma accTotal_step (st : PState E) (ev : Event E) :
    accTotal G K C (step G K st ev) ≤ accTotal G K C st + if IsTargetOcc G C ev then 1 else 0 := by
  cases ev with
  | tree e =>
    have : accTotal G K C (step G K st (.tree e)) = accTotal G K C st := rfl
    rw [this]; exact Nat.le_add_right _ _
  | occ e =>
    rcases step_occ_cases (G := G) (K := K) st e with ⟨h, hst⟩ | ⟨_, hst⟩
    · rw [hst]
      set j0 := Nat.find h
      have hj0 : j0 < K := (Nat.find_spec h).1
      unfold accTotal targetCount
      dsimp only
      rw [← sum_erase_add _ _ (mem_range.2 hj0), ← sum_erase_add (range K) _ (mem_range.2 hj0)]
      have hrest : ∑ x ∈ (range K).erase j0, ((Function.update st.acc j0
          (insert e (st.acc j0)) x).filter (G.Crosses C)).card =
          ∑ x ∈ (range K).erase j0, ((st.acc x).filter (G.Crosses C)).card :=
        sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
      rw [hrest, Function.update_self]
      have hcard : ((insert e (st.acc j0)).filter (G.Crosses C)).card ≤
          ((st.acc j0).filter (G.Crosses C)).card + if IsTargetOcc G C (.occ e) then 1 else 0 := by
        by_cases hc : G.Crosses C e
        · have ht : IsTargetOcc G C (.occ e) := hc
          rw [filter_insert, ite_eq_left hc, ite_eq_left ht]
          exact card_insert_le e _
        · rw [filter_insert, ite_eq_right hc]
          exact Nat.le_add_right _ _
      omega
    · rw [hst]; exact Nat.le_add_right _ _

/-- **Accepted target copies never exceed target occurrences.** -/
theorem acc_le_occ (evs : List (Event E)) :
    ∀ st : PState E, accTotal G K C (runEvents G K st evs) ≤ accTotal G K C st + targetOccs G C evs := by
  induction evs with
  | nil => intro st; simp [runEvents, targetOccs]
  | cons ev evs ih =>
    intro st
    have h1 := accTotal_step G K C st ev
    have h2 := ih (step G K st ev)
    have hcount : targetOccs G C (ev :: evs) =
        (if IsTargetOcc G C ev then 1 else 0) + targetOccs G C evs := by
      unfold targetOccs
      by_cases ht : IsTargetOcc G C ev
      · rw [List.filter_cons_of_pos (by simpa using ht), List.length_cons, ite_eq_left ht]; ring
      · rw [List.filter_cons_of_neg (by simpa using ht), ite_eq_right ht, zero_add]
    have : runEvents G K st (ev :: evs) = runEvents G K (step G K st ev) evs := rfl
    rw [this, hcount]
    omega

variable [Nonempty E] (S : Schedule E)

/-- The target count of the slot model is the plain count of the target slots. -/
lemma Zcount_target (h : List ℕ) :
    Zcount (countSpec S (univ.filter (G.Crosses C))) h = (zN G C h : ℝ) := by
  induction h using List.reverseRecOn with
  | nil => simp [Zcount, Acc_nil, zN]
  | append_singleton h x ih =>
    rw [Zcount, Acc_snoc, ← Zcount, ih, zN_snoc]
    simp only [countSpec]
    by_cases hc : G.Crosses C (slotEdge (E := E) h.length)
    · have hm : slotEdge (E := E) h.length ∈ univ.filter (G.Crosses C) := mem_filter.2 ⟨mem_univ _, hc⟩
      simp [hm, hc]
    · have hm : slotEdge (E := E) h.length ∉ univ.filter (G.Crosses C) :=
        fun h' => hc (mem_filter.1 h').2
      simp [hm, hc]

/-- **`Z ≤ 2.01K` through the horizon**, except with probability `e^{−3·10⁻⁶ K}`. -/
theorem Z_tail (hlam : 0 < G.minCut) (hK : 1000 ≤ (K : ℝ))
    (hcut : ∑ a ∈ univ.filter (G.Crosses C), G.cap a ≤ G.minCut)
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hv : ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB S a h ≤ 3 * K) (n : ℕ) :
    Ex (hist (slotLawS S) n) (fun h => if ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
        S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧
        201 / 100 * (K : ℝ) < zN G C (h.take ((b0 + 1) * Fintype.card E)) then 1 else 0) ≤
      ENNReal.ofReal (exp (-(3 / 10 ^ 6 * K))) := by
  set T := univ.filter (G.Crosses C)
  set u : ℝ := 6 / 1000 * K
  have hK0 : (0 : ℝ) < K := by linarith
  have hu : 0 < u := by positivity
  have huv : u ≤ 2 * (3 * K) := by simp only [u]; linarith
  have hdev := slot_upper_deviation (countSpec S T) hu huv
    (fun h => by rw [Mmean_count]; exact hv h) n
  rw [slotLaw_count] at hdev
  have hexp : u ^ 2 / (4 * (3 * K)) = 3 / 10 ^ 6 * K := by
    simp only [u]; field_simp; ring
  rw [hexp] at hdev
  refine le_trans (Ex_mono _ fun h => ?_) hdev
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    obtain ⟨b0, hlen, htmax, hbig⟩ := h1
    refine ⟨(b0 + 1) * Fintype.card E, hlen, ?_⟩
    rw [Mmean_count, Zcount_target]
    have hM : ∑ a ∈ T, cumB S a (h.take ((b0 + 1) * Fintype.card E)) ≤ 2004 / 1000 * K := by
      have ht0 : 0 ≤ S.t b0 ∨ S.t b0 < 0 := le_or_gt 0 (S.t b0)
      calc ∑ a ∈ T, cumB S a (h.take ((b0 + 1) * Fintype.card E))
          = ∑ a ∈ T, cumMean S a (b0 + 1) := sum_congr rfl fun a _ => cumB_batch S a h b0 hlen
        _ ≤ ∑ a ∈ T, G.cap a * S.t b0 := sum_le_sum fun a _ => hhi a b0
        _ = (∑ a ∈ T, G.cap a) * S.t b0 := by rw [sum_mul]
        _ ≤ 2004 / 1000 * K := by
          rcases ht0 with ht0 | ht0
          · calc (∑ a ∈ T, G.cap a) * S.t b0 ≤ G.minCut * S.t b0 :=
                  mul_le_mul_of_nonneg_right hcut ht0
              _ ≤ G.minCut * (2004 / 1000 * K / G.minCut) :=
                  mul_le_mul_of_nonneg_left htmax hlam.le
              _ = 2004 / 1000 * K := by field_simp
          · have : 0 ≤ ∑ a ∈ T, G.cap a := sum_nonneg fun a _ => G.cap_nonneg a
            nlinarith
    have hu' : u = 6 / 1000 * K := rfl
    linarith
  · exact zero_le
  · exact le_rfl

/-- Lemma 9.5 (1) along the slot process: positive target counts form a prefix. -/
lemma prefix_slot (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e) (h : List ℕ) {i j : ℕ}
    (hji : j ≤ i) (hpos : 0 < targetCount G C (stOf G K S h) i) :
    0 < targetCount G C (stOf G K S h) j := by
  have := (lemma_9_5 G K C (evsOf S h) (treeAvoids_evsOf G C S htrees h)).1 i j hji
  rw [← stOf_eq_run] at this
  exact this hpos

/-- `S_K ≤ Z` along the slot process. -/
lemma cumTarget_le_zN (h : List ℕ) {k : ℕ} (hk : k ≤ K) :
    cumTarget G C (stOf G K S h) k ≤ zN G C h := by
  have h1 := acc_le_occ G K C (evsOf S h) PState.empty
  rw [← stOf_eq_run, targetOccs_evsOf] at h1
  have h0 : accTotal G K C (PState.empty : PState E) = 0 := by
    simp [accTotal, targetCount, PState.empty]
  rw [h0, zero_add] at h1
  refine le_trans ?_ h1
  unfold cumTarget accTotal
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun _ _ _ => Nat.zero_le _

/-- **Useful indices for a fixed minimum cut (slot form).** Except with probability
`2K e^{−K/192000000} + e^{−3·10⁻⁶ K}`, at every batch time `t ≤ 2.004K/λ` at least `K/100` indices
`j < K` are *good*: no target acceptance, or exactly one and residual target capacity `≤ .74λ`,
or exactly two and residual capacity `≤ .49λ`. -/
theorem useful_slot [Nonempty V] (hKn : 1000 ≤ K) {δ : ℝ}
    (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hcut : ∑ a ∈ univ.filter (G.Crosses C), G.cap a ≤ G.minCut)
    (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB S a h ≤ 3 * K) (n : ℕ) :
    Ex (hist (slotLawS S) n) (fun h => if ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
        S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧
        (((range K).filter fun j =>
          targetCount G C (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) j = 0 ∨
          (targetCount G C (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) j = 1 ∧
            ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
              (h.take ((b0 + 1) * Fintype.card E))) a j), G.cap a ≤ 74 / 100 * G.minCut) ∨
          (targetCount G C (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) j = 2 ∧
            ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
              (h.take ((b0 + 1) * Fintype.card E))) a j), G.cap a ≤ 49 / 100 * G.minCut)).card : ℝ) <
          K / 100 then 1 else 0) ≤
      ∑ _i ∈ Icc 1 K, 2 * ENNReal.ofReal (exp (-(K / 192000000))) +
        ENNReal.ofReal (exp (-(3 / 10 ^ 6 * K))) := by
  have hK : (1000 : ℝ) ≤ K := by exact_mod_cast hKn
  -- the bad events
  set F : ℕ → List ℕ → Prop := fun i h => ∃ b0 : ℕ, ∃ β : ℝ,
    (b0 + 1) * Fintype.card E ≤ h.length ∧
    S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧ 0 ≤ β ∧ β ≤ 74 / 100 ∧
    i ≤ zN G C (h.take ((b0 + 1) * Fintype.card E)) ∧
    (cumTarget G C (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) i : ℝ) - i + K / 1000 ≤
      β * ((zN G C (h.take ((b0 + 1) * Fintype.card E)) : ℝ) - i) ∧
    β * G.minCut < ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
      (h.take ((b0 + 1) * Fintype.card E))) a (i - 1)), G.cap a
  set Zt : List ℕ → Prop := fun h => ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
    S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧
    201 / 100 * (K : ℝ) < zN G C (h.take ((b0 + 1) * Fintype.card E))
  have hpt : ∀ h : List ℕ, (if ∃ b0, (b0 + 1) * Fintype.card E ≤ h.length ∧
        S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧
        (((range K).filter fun j =>
          targetCount G C (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) j = 0 ∨
          (targetCount G C (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) j = 1 ∧
            ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
              (h.take ((b0 + 1) * Fintype.card E))) a j), G.cap a ≤ 74 / 100 * G.minCut) ∨
          (targetCount G C (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) j = 2 ∧
            ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
              (h.take ((b0 + 1) * Fintype.card E))) a j), G.cap a ≤ 49 / 100 * G.minCut)).card : ℝ) <
          K / 100 then (1 : ℝ≥0∞) else 0) ≤
      (if ∃ i ∈ Icc 1 K, F i h then 1 else 0) + if Zt h then 1 else 0 := by
    intro h
    by_cases h1 : ∃ i ∈ Icc 1 K, F i h
    · rw [ite_eq_left h1]; split_ifs <;> simp
    by_cases h2 : Zt h
    · rw [ite_eq_left h2]; split_ifs <;> simp
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    split_ifs with hev
    swap
    · exact le_rfl
    · exfalso
      obtain ⟨b0, hlen, htmax, hcard⟩ := hev
      set σ := h.take ((b0 + 1) * Fintype.card E)
      set st := stOf G K S σ
      set x : ℕ → ℕ := fun j => targetCount G C st j
      set Z : ℝ := (zN G C σ : ℝ)
      have hZ : Z ≤ 201 / 100 * K := by
        by_contra hc; push Not at hc; exact h2 ⟨b0, hlen, htmax, hc⟩
      -- the positive prefix
      set ℓ : ℕ := if hz : ∃ j, j < K ∧ x j = 0 then Nat.find hz else K
      have hℓK : ℓ ≤ K := by
        simp only [ℓ]; split_ifs with hz
        · exact (Nat.find_spec hz).1.le
        · exact le_rfl
      have hpre : ∀ j < ℓ, 1 ≤ x j := by
        intro j hj
        simp only [ℓ] at hj
        split_ifs at hj with hz
        · by_contra h0; push Not at h0
          exact Nat.find_min hz hj ⟨by have := (Nat.find_spec hz).1; omega, by omega⟩
        · by_contra h0; push Not at h0; exact hz ⟨j, hj, by omega⟩
      have hpost : ∀ j, ℓ ≤ j → j < K → x j = 0 := by
        intro j hj hjK
        simp only [ℓ] at hj
        split_ifs at hj with hz
        · by_contra hne
          have hpos : 0 < x j := Nat.pos_of_ne_zero hne
          have h3 := prefix_slot G K C S htrees σ hj hpos
          have h0 : targetCount G C (stOf G K S σ) (Nat.find hz) = 0 := (Nat.find_spec hz).2
          omega
        · omega
      have hSZ : Section09.S x ℓ ≤ Z := by
        have := cumTarget_le_zN G K C S σ hℓK
        unfold Section09.S
        have : (cumTarget G C st ℓ : ℝ) ≤ zN G C σ := by exact_mod_cast this
        simpa [cumTarget, x] using this
      have h97 := lemma_9_7 (Z := Z) (h := (K : ℝ) / 1000) (x := x) hKn hℓK hpre hSZ rfl hZ
      -- useful prefix indices are good
      have hgood : ∀ j ∈ (range ℓ).filter (Useful Z ((K : ℝ) / 1000) x),
          j ∈ (range K).filter fun j => x j = 0 ∨
            (x j = 1 ∧ ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G st a j),
              G.cap a ≤ 74 / 100 * G.minCut) ∨
            (x j = 2 ∧ ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G st a j),
              G.cap a ≤ 49 / 100 * G.minCut) := by
        intro j hj
        obtain ⟨hjr, hU⟩ := mem_filter.1 hj
        have hjℓ := mem_range.1 hjr
        refine mem_filter.2 ⟨mem_range.2 (by omega), Or.inr ?_⟩
        -- `S_{j+1} ≥ j + 1` and `S_{j+1} ≤ Z`
        have hSj : ((j + 1 : ℕ) : ℝ) ≤ Section09.S x (j + 1) := by
          unfold Section09.S
          have : ∀ k ∈ range (j + 1), (1 : ℝ) ≤ x k := fun k hk => by
            have := hpre k (by have := mem_range.1 hk; omega); exact_mod_cast this
          have := sum_le_sum this
          simpa using this
        have hSle : Section09.S x (j + 1) ≤ Section09.S x ℓ := by
          unfold Section09.S
          exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
            fun _ _ _ => Nat.cast_nonneg _
        have hiZ : j + 1 ≤ zN G C σ := by
          have : ((j + 1 : ℕ) : ℝ) ≤ zN G C σ := by linarith
          exact_mod_cast this
        have hcum : (cumTarget G C st (j + 1) : ℝ) = Section09.S x (j + 1) := by
          simp [cumTarget, Section09.S, x]
        -- not failing (19) at `i = j + 1`
        have hnot : ¬F (j + 1) h := fun hc => h1 ⟨j + 1, mem_Icc.2 ⟨by omega, by omega⟩, hc⟩
        rcases hU with ⟨hx1, hY⟩ | ⟨hx2, hY⟩
        · left
          refine ⟨hx1, ?_⟩
          by_contra hbig; push Not at hbig
          apply hnot
          refine ⟨b0, 74 / 100, hlen, htmax, by norm_num, le_rfl, hiZ, ?_, ?_⟩
          · rw [hcum]; unfold Yv Dv β₁ at hY; push_cast at hY ⊢; linarith
          · simpa using hbig
        · right
          refine ⟨hx2, ?_⟩
          by_contra hbig; push Not at hbig
          apply hnot
          refine ⟨b0, 49 / 100, hlen, htmax, by norm_num, by norm_num, hiZ, ?_, ?_⟩
          · rw [hcum]; unfold Yv Dv β₀ at hY; push_cast at hY ⊢; linarith
          · simpa using hbig
      -- count
      have hsub1 : (range ℓ).filter (Useful Z ((K : ℝ) / 1000) x) ∪ Ico ℓ K ⊆
          (range K).filter fun j => x j = 0 ∨
            (x j = 1 ∧ ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G st a j),
              G.cap a ≤ 74 / 100 * G.minCut) ∨
            (x j = 2 ∧ ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G st a j),
              G.cap a ≤ 49 / 100 * G.minCut) := by
        intro j hj
        rcases mem_union.1 hj with hj | hj
        · exact hgood j hj
        · obtain ⟨h1', h2'⟩ := mem_Ico.1 hj
          exact mem_filter.2 ⟨mem_range.2 h2', Or.inl (hpost j h1' h2')⟩
      have hdisj : Disjoint ((range ℓ).filter (Useful Z ((K : ℝ) / 1000) x)) (Ico ℓ K) := by
        rw [disjoint_left]; intro j hj hj'
        have := mem_range.1 (mem_filter.1 hj).1
        have := (mem_Ico.1 hj').1
        omega
      have hc := card_le_card hsub1
      rw [card_union_of_disjoint hdisj, Nat.card_Ico] at hc
      have hc' : ((((range ℓ).filter (Useful Z ((K : ℝ) / 1000) x)).card + (K - ℓ) : ℕ) : ℝ) ≤
          (((range K).filter fun j => x j = 0 ∨
            (x j = 1 ∧ ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G st a j),
              G.cap a ≤ 74 / 100 * G.minCut) ∨
            (x j = 2 ∧ ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G st a j),
              G.cap a ≤ 49 / 100 * G.minCut)).card : ℝ) := by exact_mod_cast hc
      have := h97.trans hc'
      linarith
  refine (Ex_mono _ hpt).trans ?_
  rw [Ex_add]
  have hU : Ex (hist (slotLawS S) n) (fun h => if ∃ i ∈ Icc 1 K, F i h then 1 else 0) ≤
      ∑ i ∈ Icc 1 K, Ex (hist (slotLawS S) n) (fun h => if F i h then 1 else 0) := by
    convert Ex_union_le (hist (slotLawS S) n) (Icc 1 K) F using 3
    split_ifs <;> rfl
  refine add_le_add (hU.trans (sum_le_sum fun i hi => ?_)) ?_
  · obtain ⟨hi1, hiK⟩ := mem_Icc.1 hi
    exact lemma_9_6_slot G K C S i hi1 hiK hK hδ hlam hcut htrees hlo hhi hmesh ht0 hmono
      ht0small hv n
  · exact Z_tail G K C S hlam hK hcut hhi hv n

end

end ExactMinCut.Section09

import Mathlib
import ExactMinCut.Section09.SlotTarget
import ExactMinCut.Section09.SlotRestart

/-!
# Lemma 9.6 (residual target capacity), slot form: the restarted counts

Paper reference: §9.5, proof of Lemma 9.6: "Let `σ_i` be the expanded time of the `i`-th target
occurrence … Immediately afterward, `S_i = Z = i` … define the tail counts `N_i = S_i − i`,
`Z_i° = Z − i` … Let `A_i°` and `M_i°` be the integrals of their conditional arrival rates from
`σ_i` through `σ`."

Fix a target cut `C` (targets: the edges crossing it) and an index `i ≥ 1` (the first `i` indices
are `0, …, i − 1`). This file defines the restarted counts on the slot process:

* `lowSpec`: accepted target copies at indices `< i` in the slots *after* the restart slot (the
  slot containing the `i`-th target occurrence); its accepted count `N'` satisfies
  `N' ≤ S_i − min{i, Z}` (`Scount_low_le`, from Lemma 9.5);
* `upSpec`: target occurrences after the `i`-th, with the restart-slot skip (`Zskip_up`:
  the count is exactly `(Z − i)₊`).
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

variable (G : Multigraph V E) (K : ℕ) (C : Finset V) (S : Schedule E) (i : ℕ)

/-- The slot specification of `N_i` after the restart. -/
def lowSpec : SlotSpec where
  mean h := S.mean (slotBatch (E := E) h.length) (slotEdge h.length)
  budget h := if i ≤ zN G C h ∧ G.Crosses C (slotEdge (E := E) h.length) then
    sepCount G K (pre G K S h.length (stOf G K S h)) (slotEdge h.length) (i - 1) else 0
  counted _ := False

/-- The skip specification of `Z_i° = Z − i`. -/
def upSpec : SkipSpec where
  mean h := S.mean (slotBatch (E := E) h.length) (slotEdge h.length)
  skip h := if G.Crosses C (slotEdge (E := E) h.length) then some (i - zN G C h) else none

lemma slotLaw_low : slotLaw (lowSpec G K C S i) = slotLawS S := rfl
lemma skipLaw_up : skipLaw (upSpec G C S i) = slotLawS S := rfl

/-- **The restarted upper count is `(Z − i)₊`.** -/
theorem Zskip_up (h : List ℕ) : Zskip (upSpec G C S i) h = ((zN G C h - i : ℕ) : ℝ) := by
  induction h using List.reverseRecOn with
  | nil => simp [Zskip, Acc_nil, zN]
  | append_singleton h x ih =>
    rw [Zskip, Acc_snoc, ← Zskip, ih, zN_snoc]
    simp only [upSpec]
    split_ifs with hc
    · simp only
      have : zN G C h + x - i = (zN G C h - i) + (x - (i - zN G C h)) := by omega
      rw [this]; push_cast; ring
    · simp

/-- `zN` grows along prefixes. -/
lemma zN_mono (h : List ℕ) {k k' : ℕ} (hkk : k ≤ k') :
    zN G C (h.take k) ≤ zN G C (h.take k') := by
  induction k', hkk using Nat.le_induction with
  | base => exact le_rfl
  | succ k' hk ih =>
    refine ih.trans ?_
    by_cases hlen : k' < h.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hlen]
      simp only [Option.toList_some]
      rw [zN_snoc]; omega
    · push Not at hlen
      rw [List.take_of_length_le hlen, List.take_of_length_le (by omega)]

/-- Before the restart nothing has been counted. -/
lemma Scount_low_zero (h : List ℕ) (hz : zN G C h < i) : Scount (lowSpec G K C S i) h = 0 := by
  induction h using List.reverseRecOn with
  | nil => simp [Scount, Acc_nil]
  | append_singleton h x ih =>
    have hz' : zN G C h < i := lt_of_le_of_lt (by rw [zN_snoc]; omega) hz
    rw [Scount, Acc_snoc, ← Scount, ih hz']
    simp only [lowSpec]
    rw [ite_eq_right (fun hc => absurd hc.1 (not_le.2 hz'))]
    simp

/-- **`N' ≤ S_i − min{i, Z}`** (the forced first acceptances are not counted). -/
theorem Scount_low_le (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e) (hi1 : 1 ≤ i) (hiK : i ≤ K)
    (h : List ℕ) :
    Scount (lowSpec G K C S i) h ≤
      (cumTarget G C (stOf G K S h) i : ℝ) - (min i (zN G C h) : ℕ) := by
  induction h using List.reverseRecOn with
  | nil => simp [Scount, Acc_nil, zN, cumTarget, targetCount, stOf_nil, PState.empty]
  | append_singleton h x ih =>
    by_cases hr : i ≤ zN G C h
    · -- after the restart: both sides grow by the accepted copies at indices `< i`
      have hz' : i ≤ zN G C (h ++ [x]) := le_trans hr (by rw [zN_snoc]; omega)
      rw [Scount, Acc_snoc, ← Scount, min_eq_left hz']
      rw [min_eq_left hr] at ih
      set a : E := slotEdge h.length
      set st0 := pre G K S h.length (stOf G K S h)
      have hst : stOf G K S (h ++ [x]) = copies G K st0 a x := by rw [stOf_snoc]; rfl
      have hpre : ∀ b, accIn K st0 b (i - 1) = accIn K (stOf G K S h) b (i - 1) := by
        intro b; simp only [st0, pre]; split_ifs
        · exact accIn_run_trees _ _ b _
        · rfl
      rw [hst, cumTarget_eq G K C _ hi1 hiK]
      rw [cumTarget_eq G K C _ hi1 hiK] at ih
      have hcopy : ∀ b ∈ univ.filter (G.Crosses C), accIn K (copies G K st0 a x) b (i - 1) =
          accIn K st0 b (i - 1) + if b = a then min x (sepCount G K st0 a (i - 1)) else 0 := by
        intro b _
        by_cases hb : b = a
        · rw [hb, ite_eq_left rfl, (accIn_copies st0 a (i - 1) x).1]
        · rw [ite_eq_right hb, add_zero, accIn_copies_other st0 hb (i - 1) x]
      rw [sum_congr rfl hcopy, sum_add_distrib, sum_ite_eq' (univ.filter (G.Crosses C)) a]
      simp only [lowSpec, a] at *
      rw [sum_congr rfl fun b _ => by rw [hpre b]]
      have e0 : sepCount G K (pre G K S h.length (stOf G K S h)) (slotEdge h.length) (i - 1) =
          sepCount G K st0 (slotEdge h.length) (i - 1) := rfl
      by_cases hc : G.Crosses C (slotEdge (E := E) h.length)
      · rw [ite_eq_left ⟨hr, hc⟩, ite_eq_left (mem_filter.2 ⟨mem_univ _, hc⟩), e0]
        push_cast at ih ⊢
        linarith
      · rw [ite_eq_right (fun h' => hc h'.2), ite_eq_right (fun h' => hc (mem_filter.1 h').2)]
        simp only [Nat.min_zero, Nat.cast_zero, add_zero]
        push_cast at ih ⊢
        linarith
    · -- before the restart: `N' = 0`
      push Not at hr
      rw [Scount, Acc_snoc, ← Scount, Scount_low_zero G K C S i h hr]
      simp only [lowSpec]
      rw [ite_eq_right (fun hc => absurd hc.1 (not_le.2 hr))]
      have hf := forced_slot G K C S htrees (h ++ [x]) hiK
      have hf' : ((min i (zN G C (h ++ [x])) : ℕ) : ℝ) ≤
          (cumTarget G C (stOf G K S (h ++ [x])) i : ℝ) := by exact_mod_cast hf
      simp only [Nat.min_zero, Nat.cast_zero, zero_add]
      linarith

/-! ### Accumulated means depend only on the number of slots -/

/-- `F_a(L)`: the mean of `a`'s slots among the first `L` slots. -/
def Fm (a : E) (L : ℕ) : ℝ :=
  ∑ k ∈ range L, if slotEdge (E := E) k = a then (S.mean (slotBatch (E := E) k) a : ℝ) else 0

lemma cumB_eq_Fm (a : E) (h : List ℕ) : cumB S a h = Fm S a h.length := by
  unfold cumB Fm
  rw [acc_eq_sum]
  refine sum_congr rfl fun k hk => ?_
  have : (h.take k).length = k := by rw [List.length_take]; exact min_eq_left (mem_range.1 hk).le
  rw [this]
  split_ifs with h1 <;> simp [h1]

lemma Fm_mono (a : E) {L L' : ℕ} (hLL : L ≤ L') : Fm S a L ≤ Fm S a L' := by
  unfold Fm
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hLL)
    fun k _ _ => by split_ifs <;> simp

lemma Fm_batch (a : E) (b : ℕ) : Fm S a (b * Fintype.card E) = cumMean S a b := by
  rcases b with _ | b
  · simp [Fm, cumMean]
  · have h := cumB_batch S a (List.replicate ((b + 1) * Fintype.card E) 0) b (by simp)
    rw [cumB_eq_Fm] at h
    simpa using h

/-! ### Means before and after the restart -/

/-- Means of `a`'s slots after the restart slot. -/
def cumAfter (a : E) : List ℕ → ℝ :=
  Acc fun h _ => if i ≤ zN G C h ∧ slotEdge (E := E) h.length = a then
    (S.mean (slotBatch (E := E) h.length) (slotEdge h.length) : ℝ) else 0

/-- Means of `a`'s slots up to and including the restart slot. -/
def cumBefore (a : E) : List ℕ → ℝ :=
  Acc fun h _ => if zN G C h < i ∧ slotEdge (E := E) h.length = a then
    (S.mean (slotBatch (E := E) h.length) (slotEdge h.length) : ℝ) else 0

/-- Means of `a`'s slots strictly before the restart slot. -/
def cumStrict (a : E) : List ℕ → ℝ :=
  Acc fun h x => if zN G C (h ++ [x]) < i ∧ slotEdge (E := E) h.length = a then
    (S.mean (slotBatch (E := E) h.length) (slotEdge h.length) : ℝ) else 0

/-- The batch time of the restart slot (of the last slot, before the restart). -/
def tRest (h : List ℕ) : ℝ :=
  (h.foldl (fun (s : List ℕ × ℝ) x => (s.1 ++ [x],
    if zN G C s.1 < i then S.t (slotBatch (E := E) s.1.length) else s.2)) ([], S.t 0)).2

lemma tRest_fst (h : List ℕ) :
    (h.foldl (fun (s : List ℕ × ℝ) x => (s.1 ++ [x],
      if zN G C s.1 < i then S.t (slotBatch (E := E) s.1.length) else s.2)) ([], S.t 0)).1 = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih => rw [List.foldl_append]; simp [ih]

lemma tRest_snoc (h : List ℕ) (x : ℕ) :
    tRest G C S i (h ++ [x]) =
      if zN G C h < i then S.t (slotBatch (E := E) h.length) else tRest G C S i h := by
  unfold tRest; rw [List.foldl_append]; simp [tRest_fst]

lemma cumAfter_add_cumBefore (a : E) (h : List ℕ) :
    cumAfter G C S i a h + cumBefore G C S i a h = cumB S a h := by
  induction h using List.reverseRecOn with
  | nil => simp [cumAfter, cumBefore, cumB, Acc_nil]
  | append_singleton h x ih =>
    simp only [cumAfter, cumBefore, cumB] at ih ⊢
    rw [Acc_snoc, Acc_snoc, Acc_snoc, ← ih]
    by_cases hz : i ≤ zN G C h
    · have : ¬zN G C h < i := not_lt.2 hz
      simp only [hz, this, true_and, false_and, ite_false]
      split_ifs <;> ring
    · have : zN G C h < i := not_le.1 hz
      simp only [hz, this, true_and, false_and, ite_false]
      split_ifs <;> ring

/-! ### Envelopes around the restart -/

variable {G C S i}

lemma slot_lt_batch (L : ℕ) : L + 1 ≤ (slotBatch (E := E) L + 1) * Fintype.card E := by
  unfold slotBatch
  have hn := Fintype.card_pos (α := E)
  have := Nat.lt_div_mul_add (a := L) hn
  rw [add_mul, one_mul]; omega

lemma batch_le_slot (L : ℕ) : slotBatch (E := E) L * Fintype.card E ≤ L := by
  unfold slotBatch; exact Nat.div_mul_le_self L _

/-- **Upper envelope before the restart.** -/
theorem before_bound (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j) (ht0 : 0 ≤ S.t 0)
    (a : E) (h : List ℕ) :
    (zN G C h < i → cumBefore G C S i a h = cumB S a h) ∧
      cumBefore G C S i a h ≤ G.cap a * tRest G C S i h := by
  induction h using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => by simp [cumBefore, cumB, Acc_nil], ?_⟩
    simp only [cumBefore, Acc_nil, tRest, List.foldl_nil]
    exact mul_nonneg (G.cap_nonneg a) ht0
  | append_singleton h x ih =>
    by_cases hz : zN G C h < i
    · have heq : cumBefore G C S i a (h ++ [x]) = cumB S a (h ++ [x]) := by
        simp only [cumBefore, cumB] at ih ⊢
        rw [Acc_snoc, Acc_snoc, ih.1 hz]
        simp only [hz, true_and]
      refine ⟨fun _ => heq, ?_⟩
      rw [heq, tRest_snoc, ite_eq_left hz, cumB_eq_Fm, List.length_append, List.length_singleton]
      calc Fm S a (h.length + 1)
          ≤ Fm S a ((slotBatch (E := E) h.length + 1) * Fintype.card E) :=
            Fm_mono S a (slot_lt_batch h.length)
        _ = cumMean S a (slotBatch (E := E) h.length + 1) := Fm_batch S a _
        _ ≤ G.cap a * S.t (slotBatch (E := E) h.length) := hhi a _
    · have hz' : ¬zN G C (h ++ [x]) < i := by rw [zN_snoc]; omega
      refine ⟨fun h' => absurd h' hz', ?_⟩
      simp only [cumBefore] at ih ⊢
      rw [Acc_snoc, tRest_snoc, ite_eq_right hz]
      simp only [hz, false_and, ite_false, add_zero]
      exact ih.2

/-- **Lower envelope strictly before the restart.** -/
theorem strict_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (_hmono : ∀ j, S.t j ≤ S.t (j + 1)) (a : E) (h : List ℕ) :
    (zN G C h < i → cumStrict G C S i a h = cumB S a h) ∧
      (i ≤ zN G C h → (1 - δ) ^ 2 * G.cap a * tRest G C S i h - G.cap a * S.t 0 ≤
        cumStrict G C S i a h) := by
  have hc := G.cap_nonneg a
  induction h using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => by simp [cumStrict, cumB, Acc_nil], fun _ => ?_⟩
    simp only [cumStrict, Acc_nil, tRest, List.foldl_nil]
    have : (1 - δ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hc ht0]
  | append_singleton h x ih =>
    by_cases hz : zN G C h < i
    · by_cases hz' : zN G C (h ++ [x]) < i
      · refine ⟨fun _ => ?_, fun h' => absurd h' (not_le.2 hz')⟩
        simp only [cumStrict, cumB] at ih ⊢
        rw [Acc_snoc, Acc_snoc, ih.1 hz]
        simp only [hz', true_and]
      · -- the restart slot
        refine ⟨fun h' => absurd h' hz', fun _ => ?_⟩
        have hstr : cumStrict G C S i a (h ++ [x]) = cumB S a h := by
          simp only [cumStrict] at ih ⊢
          rw [Acc_snoc, ih.1 hz]
          simp only [hz', false_and, ite_false, add_zero]
        rw [hstr, tRest_snoc, ite_eq_left hz, cumB_eq_Fm]
        set b := slotBatch (E := E) h.length
        have hFb : cumMean S a b ≤ Fm S a h.length := by
          rw [← Fm_batch]; exact Fm_mono S a (batch_le_slot h.length)
        have h0 : 0 ≤ Fm S a h.length := by
          unfold Fm; exact sum_nonneg fun k _ => by split_ifs <;> simp
        rcases Nat.eq_zero_or_pos b with hb | hb
        · have htb : S.t b = S.t 0 := by rw [hb]
          rw [htb]
          have h1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
          have h2 : (1 - δ) ^ 2 * G.cap a * S.t 0 ≤ G.cap a * S.t 0 := by
            have := mul_nonneg hc ht0
            nlinarith
          linarith
        · obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          rw [hb'] at hFb ⊢
          have h1 := hlo a b'
          have h2 := hmesh b'
          have h3 : (1 - δ) * S.t (b' + 1) ≤ S.t b' := by linarith
          have h4 : (1 - δ) ^ 2 * G.cap a * S.t (b' + 1) ≤ (1 - δ) * G.cap a * S.t b' := by
            have : 0 ≤ (1 - δ) * G.cap a := mul_nonneg (by linarith) hc
            nlinarith
          have h5 : 0 ≤ G.cap a * S.t 0 := mul_nonneg hc ht0
          linarith
    · have hz' : ¬zN G C (h ++ [x]) < i := by rw [zN_snoc]; omega
      refine ⟨fun h' => absurd h' hz', fun _ => ?_⟩
      have hstr : cumStrict G C S i a (h ++ [x]) = cumStrict G C S i a h := by
        simp only [cumStrict]
        rw [Acc_snoc]
        simp only [hz', false_and, ite_false, add_zero]
      rw [hstr, tRest_snoc, ite_eq_right hz]
      exact ih.2 (not_lt.1 hz)

variable (G C S i)

/-- `M° = ∑_{target a} (μ_a − μ_a(before the restart slot))`. -/
theorem Mskip_eq (h : List ℕ) :
    Mskip (upSpec G C S i) h = ∑ a ∈ univ.filter (G.Crosses C),
      (cumB S a h - cumStrict G C S i a h) := by
  induction h using List.reverseRecOn with
  | nil => simp [Mskip, cumB, cumStrict, Acc_nil]
  | append_singleton h x ih =>
    set m : ℝ := (S.mean (slotBatch (E := E) h.length) (slotEdge h.length) : ℝ)
    have hB : ∀ a, cumB S a (h ++ [x]) = cumB S a h + if slotEdge (E := E) h.length = a then m
        else 0 := fun a => by simp only [cumB]; rw [Acc_snoc]
    have hS : ∀ a, cumStrict G C S i a (h ++ [x]) = cumStrict G C S i a h +
        if zN G C (h ++ [x]) < i ∧ slotEdge (E := E) h.length = a then m else 0 :=
      fun a => by simp only [cumStrict]; rw [Acc_snoc]
    have hterm : ∀ a, cumB S a (h ++ [x]) - cumStrict G C S i a (h ++ [x]) =
        (cumB S a h - cumStrict G C S i a h) +
          if slotEdge (E := E) h.length = a then (if i ≤ zN G C (h ++ [x]) then m else 0) else 0 := by
      intro a
      rw [hB, hS]
      by_cases h1 : slotEdge (E := E) h.length = a <;> by_cases h2 : zN G C (h ++ [x]) < i
      · simp [h1, h2, not_le.2 h2]
      · simp [h1, h2, not_lt.1 h2]; ring
      · simp [h1]
      · simp [h1]
    simp_rw [hterm]
    rw [sum_add_distrib, ← ih, sum_ite_eq, Mskip, Acc_snoc]
    simp only [upSpec]
    by_cases hc : G.Crosses C (slotEdge (E := E) h.length)
    · rw [ite_eq_left hc, ite_eq_left (mem_filter.2 ⟨mem_univ _, hc⟩)]
      simp only [zN_snoc, ite_eq_left hc]
      by_cases hx : i - zN G C h ≤ x
      · rw [ite_eq_left hx, ite_eq_left (by omega)]
      · rw [ite_eq_right hx, ite_eq_right (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (mem_filter.1 h').2)]

/-- **(21), slot form:** the credited compensator of `N'` is at least the post-restart means of the
target edges still external at index `i − 1`. -/
theorem credited_restart (hi1 : 1 ≤ i) (hiK : i ≤ K) (h : List ℕ) :
    ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S h) a (i - 1)),
        cumAfter G C S i a h ≤ Acred (lowSpec G K C S i) h := by
  induction h using List.reverseRecOn with
  | nil => simp [cumAfter, Acc_nil, Acred]
  | append_singleton h x ih =>
    set a : E := slotEdge h.length
    set m : ℝ := (S.mean (slotBatch (E := E) h.length) a : ℝ)
    have hcum : ∀ b, cumAfter G C S i b (h ++ [x]) = cumAfter G C S i b h +
        if i ≤ zN G C h ∧ a = b then m else 0 := by
      intro b; simp only [cumAfter]; rw [Acc_snoc]
    rw [Acred, Acc_snoc, ← Acred]
    simp_rw [hcum]
    rw [sum_add_distrib]
    apply add_le_add
    · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => ?_) ih
      · intro b hb
        obtain ⟨hbT, hs⟩ := mem_filter.1 hb
        exact mem_filter.2 ⟨hbT, sep_before S h x b (i - 1) hs⟩
      · exact Acc_nonneg (fun h _ => by split_ifs <;> simp) _
    · -- only the slot's own edge, after the restart, with an unexhausted budget
      by_cases hr : i ≤ zN G C h
      · simp only [hr, true_and]
        rw [sum_ite_eq]
        by_cases ha : a ∈ (univ.filter (G.Crosses C)).filter
            (fun b => SepAt G (stOf G K S (h ++ [x])) b (i - 1))
        · rw [ite_eq_left ha]
          obtain ⟨haT, hsep⟩ := mem_filter.1 ha
          have hc : G.Crosses C a := (mem_filter.1 haT).2
          have hbud : (lowSpec G K C S i).budget h =
              sepCount G K (pre G K S h.length (stOf G K S h)) a (i - 1) := by
            simp only [lowSpec]; exact ite_eq_left ⟨hr, hc⟩
          have hlt : x < (lowSpec G K C S i).budget h := by
            rw [hbud]
            by_contra hge
            push Not at hge
            have hst : stOf G K S (h ++ [x]) =
                copies G K (pre G K S h.length (stOf G K S h)) a x := by
              rw [stOf_snoc]; rfl
            rw [hst] at hsep
            have h0 := (accIn_copies (G := G) (K := K) (pre G K S h.length (stOf G K S h))
              a (i - 1) x).2
            have hpos := sepCount_pos (lt_of_lt_of_le (Nat.sub_lt hi1 one_pos) hiK) hsep
            omega
          have hmean : ((lowSpec G K C S i).mean h : ℝ) = m := rfl
          rw [ite_eq_left hlt, mul_one, hmean]
        · rw [ite_eq_right ha]
          exact mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
      · simp only [hr, false_and, ite_false, sum_const_zero]
        exact mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)

/-! ### Assembly -/

lemma Acred_low_le (h : List ℕ) :
    Acred (lowSpec G K C S i) h ≤ ∑ a ∈ univ.filter (G.Crosses C), cumB S a h := by
  induction h using List.reverseRecOn with
  | nil => simp [Acred, cumB, Acc_nil]
  | append_singleton h x ih =>
    rw [Acred, Acc_snoc, ← Acred]
    have hB : ∀ a, cumB S a (h ++ [x]) = cumB S a h + if slotEdge (E := E) h.length = a then
        (S.mean (slotBatch (E := E) h.length) (slotEdge h.length) : ℝ) else 0 :=
      fun a => by simp only [cumB]; rw [Acc_snoc]
    simp_rw [hB]
    rw [sum_add_distrib, sum_ite_eq]
    apply add_le_add ih
    simp only [lowSpec]
    split_ifs with h1 h2 h3 <;> simp_all

lemma Mskip_up_le (h : List ℕ) (hc : ∀ a, 0 ≤ cumStrict G C S i a h) :
    Mskip (upSpec G C S i) h ≤ ∑ a ∈ univ.filter (G.Crosses C), cumB S a h := by
  rw [Mskip_eq]
  exact sum_le_sum fun a _ => by linarith [hc a]

lemma cumStrict_nonneg (a : E) (h : List ℕ) : 0 ≤ cumStrict G C S i a h :=
  Acc_nonneg (fun h x => by split_ifs <;> simp) h

lemma t_mono (hmono : ∀ j, S.t j ≤ S.t (j + 1)) {j j' : ℕ} (hjj : j ≤ j') : S.t j ≤ S.t j' := by
  induction j', hjj using Nat.le_induction with
  | base => exact le_rfl
  | succ j' _ ih => exact ih.trans (hmono j')

lemma tRest_le (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (h : List ℕ) :
    tRest G C S i h ≤ S.t (slotBatch (E := E) (h.length - 1)) := by
  induction h using List.reverseRecOn with
  | nil => simp [tRest, slotBatch]
  | append_singleton h x ih =>
    rw [tRest_snoc, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    split_ifs
    · exact le_rfl
    · refine ih.trans (t_mono S hmono ?_)
      unfold slotBatch; exact Nat.div_le_div_right (by omega)

lemma inner_bound {δ t tR t0 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (htR0 : 0 ≤ tR) (htR : tR ≤ t) :
    (t - (1 - δ) ^ 2 * tR + t0) - (3 * δ * t + t0) ≤ max 0 ((1 - δ) * t - tR) := by
  rcases le_total 0 ((1 - δ) * t - tR) with hpos | hneg
  · rw [max_eq_right hpos]
    have h1 : δ ^ 2 * tR ≥ 0 := mul_nonneg (sq_nonneg δ) htR0
    have h2 : δ * tR ≤ δ * t := mul_le_mul_of_nonneg_left htR hδ0
    nlinarith
  · rw [max_eq_left hneg]
    have h0 : (1 - δ) * t ≤ tR := by linarith
    have hq : 0 ≤ 1 - δ := by linarith
    have h3 : (1 - δ) ^ 2 * ((1 - δ) * t) ≤ (1 - δ) ^ 2 * tR :=
      mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
    have h4 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
      have : 0 ≤ δ ^ 2 * (3 - δ) := mul_nonneg (sq_nonneg δ) (by linarith)
      nlinarith
    have ht0 : 0 ≤ t := le_trans htR0 htR
    have h5 : (1 - 3 * δ) * t ≤ (1 - δ) ^ 3 * t := mul_le_mul_of_nonneg_right h4 ht0
    have h6 : (1 - δ) ^ 2 * ((1 - δ) * t) = (1 - δ) ^ 3 * t := by ring
    nlinarith

lemma delta_bound {K δ x : ℝ} (hK : 1000 ≤ K) (hδ : δ = 1 / (1024 * K + 1))
    (hx : x ≤ 2004 / 1000 * K) : δ * x ≤ 2004 / 1000 / 1024 := by
  rw [hδ, one_div_mul_eq_div, div_le_iff₀ (by linarith)]
  nlinarith

lemma t0_le_tRest (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (h : List ℕ) :
    S.t 0 ≤ tRest G C S i h := by
  induction h using List.reverseRecOn with
  | nil => simp [tRest]
  | append_singleton h x ih =>
    rw [tRest_snoc]; split_ifs
    · exact t_mono S hmono (Nat.zero_le _)
    · exact ih

/-- **Lemma 9.6, slot form.** For an index `1 ≤ i ≤ K`, except with probability
`2 e^{−K/192000000}`, at every batch boundary through `2.004K/λ` at which `Z ≥ i`, and for every
`β ∈ [0, .74]`: `S_i − i + h ≤ β(Z − i)` implies `b_i ≤ βλ` (`h = K/1000`; `b_i` is the capacity
of the target edges still external at the `i`-th index). The first batch time is assumed tiny,
`λ t₀ ≤ 1/1000`. -/
theorem lemma_9_6_slot [Nonempty V] (hi1 : 1 ≤ i) (hiK : i ≤ K) (hK : 1000 ≤ (K : ℝ)) {δ : ℝ}
    (hδ : δ = 1 / (1024 * K + 1)) (hlam : 0 < G.minCut)
    (hcut : ∑ a ∈ univ.filter (G.Crosses C), G.cap a ≤ G.minCut)
    (htrees : ∀ b, ∀ e ∈ S.trees b, ¬G.Crosses C e)
    (hlo : ∀ a j, (1 - δ) * G.cap a * S.t j ≤ cumMean S a (j + 1))
    (hhi : ∀ a j, cumMean S a (j + 1) ≤ G.cap a * S.t j)
    (hmesh : ∀ j, S.t (j + 1) - S.t j ≤ δ * S.t (j + 1)) (ht0 : 0 ≤ S.t 0)
    (hmono : ∀ j, S.t j ≤ S.t (j + 1)) (ht0small : G.minCut * S.t 0 ≤ 1 / 1000)
    (hv : ∀ h, ∑ a ∈ univ.filter (G.Crosses C), cumB S a h ≤ 3 * K) (n : ℕ) :
    Ex (hist (slotLawS S) n) (fun h => if ∃ b0 : ℕ, ∃ β : ℝ, (b0 + 1) * Fintype.card E ≤ h.length ∧
        S.t b0 ≤ 2004 / 1000 * K / G.minCut ∧ 0 ≤ β ∧ β ≤ 74 / 100 ∧
        i ≤ zN G C (h.take ((b0 + 1) * Fintype.card E)) ∧
        (cumTarget G C (stOf G K S (h.take ((b0 + 1) * Fintype.card E))) i : ℝ) - i + K / 1000 ≤
          β * ((zN G C (h.take ((b0 + 1) * Fintype.card E)) : ℝ) - i) ∧
        β * G.minCut < ∑ a ∈ (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S
          (h.take ((b0 + 1) * Fintype.card E))) a (i - 1)), G.cap a
        then 1 else 0) ≤
      2 * ENNReal.ofReal (exp (-(K / 192000000))) := by
  set u : ℝ := K / 4000
  have hK0 : (0 : ℝ) < K := by linarith
  have hu : 0 < u := by positivity
  have huv : u ≤ 2 * (3 * K) := by simp only [u]; linarith
  have hexp : u ^ 2 / (4 * (3 * K)) = K / 192000000 := by
    simp only [u]; field_simp; ring
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; linarith
  -- the two deviation events
  have dev1 := slot_lower_deviation (lowSpec G K C S i) hu huv
    (fun h => (Acred_low_le G K C S i h).trans (hv h)) n
  rw [slotLaw_low, hexp] at dev1
  have dev2 := slot_upper_skip (upSpec G C S i) hu huv
    (fun h => (Mskip_up_le G C S i h (fun a => cumStrict_nonneg G C S i a h)).trans (hv h)) n
  rw [skipLaw_up, hexp] at dev2
  set g1 : List ℕ → ℝ≥0∞ := fun h => if ∃ j ≤ h.length, Scount (lowSpec G K C S i) (h.take j) ≤
    Acred (lowSpec G K C S i) (h.take j) - u then 1 else 0
  set g2 : List ℕ → ℝ≥0∞ := fun h => if ∃ j ≤ h.length, Mskip (upSpec G C S i) (h.take j) + u ≤
    Zskip (upSpec G C S i) (h.take j) then 1 else 0
  refine le_trans (Ex_mono _ fun h => ?_) (le_trans (le_of_eq (Ex_add _ g1 g2))
    ((add_le_add dev1 dev2).trans (le_of_eq (two_mul _).symm)))
  -- pointwise: failure implies one of the two deviations
  split_ifs with hfail
  · obtain ⟨b0, β, hlen, htmax, hβ0, hβ1, hZ, hante, hbig⟩ := hfail
    by_contra hnot
    push Not at hnot
    have hn1 : ¬∃ j ≤ h.length, Scount (lowSpec G K C S i) (h.take j) ≤
        Acred (lowSpec G K C S i) (h.take j) - u := by
      intro hc; have : g1 h = 1 := ite_eq_left hc
      rw [this] at hnot; exact absurd hnot (not_lt.2 le_self_add)
    have hn2 : ¬∃ j ≤ h.length, Mskip (upSpec G C S i) (h.take j) + u ≤
        Zskip (upSpec G C S i) (h.take j) := by
      intro hc; have : g2 h = 1 := ite_eq_left hc
      rw [this] at hnot; exact absurd hnot (not_lt.2 le_add_self)
    set L := (b0 + 1) * Fintype.card E
    set σ := h.take L
    have hσlen : σ.length = L := by simp only [σ, List.length_take]; exact min_eq_left hlen
    have h1 : Acred (lowSpec G K C S i) σ - u < Scount (lowSpec G K C S i) σ := by
      by_contra hc; push Not at hc; exact hn1 ⟨L, hlen, hc⟩
    have h2 : Zskip (upSpec G C S i) σ < Mskip (upSpec G C S i) σ + u := by
      by_contra hc; push Not at hc; exact hn2 ⟨L, hlen, hc⟩
    set t := S.t b0
    set tR := tRest G C S i σ
    set Z := zN G C σ
    set Si := cumTarget G C (stOf G K S σ) i
    have htR : tR ≤ t := by
      have := tRest_le G C S i hmono σ
      rw [hσlen] at this
      have hb : slotBatch (E := E) (L - 1) = b0 := by
        have hn := Fintype.card_pos (α := E)
        have : L - 1 = b0 * Fintype.card E + (Fintype.card E - 1) := by
          simp only [L]; rw [add_mul, one_mul]; omega
        rw [this, slotBatch_eq _ _ (by omega)]
      rwa [hb] at this
    have htR0 : 0 ≤ tR := le_trans ht0 (t0_le_tRest G C S i hmono σ)
    have ht : 0 ≤ t := le_trans htR0 htR
    -- (a) `N' ≤ S_i − i`
    have ha := Scount_low_le G K C S i htrees hi1 hiK σ
    rw [min_eq_left hZ] at ha
    -- (b)–(c) `A' ≥ b_i max(0, (1−δ)t − tR)`
    set Ext := (univ.filter (G.Crosses C)).filter (fun a => SepAt G (stOf G K S σ) a (i - 1))
    have hb := credited_restart G K C S i hi1 hiK σ
    have hafter : ∀ a, max 0 ((1 - δ) * t - tR) * G.cap a ≤ cumAfter G C S i a σ := by
      intro a
      have hsum := cumAfter_add_cumBefore G C S i a σ
      have hbef := (before_bound (C := C) (i := i) hhi ht0 a σ).2
      have hB : cumB S a σ = cumMean S a (b0 + 1) := cumB_batch S a h b0 hlen
      have hl := hlo a b0
      have h0 : 0 ≤ cumAfter G C S i a σ := Acc_nonneg (fun h _ => by split_ifs <;> simp) σ
      have hc := G.cap_nonneg a
      rcases le_total 0 ((1 - δ) * t - tR) with hpos | hneg
      · rw [max_eq_right hpos]; nlinarith
      · rw [max_eq_left hneg, zero_mul]; exact h0
    have hA : (∑ a ∈ Ext, G.cap a) * max 0 ((1 - δ) * t - tR) ≤ Acred (lowSpec G K C S i) σ := by
      refine le_trans ?_ hb
      rw [sum_mul]
      exact sum_le_sum fun a _ => by rw [mul_comm]; exact hafter a
    -- (d)–(e)
    have hd : Zskip (upSpec G C S i) σ = (Z : ℝ) - i := by
      rw [Zskip_up, Nat.cast_sub hZ]
    have he : Mskip (upSpec G C S i) σ ≤ G.minCut * (t - (1 - δ) ^ 2 * tR + S.t 0) := by
      rw [Mskip_eq]
      have hterm : ∀ a ∈ univ.filter (G.Crosses C), cumB S a σ - cumStrict G C S i a σ ≤
          G.cap a * (t - (1 - δ) ^ 2 * tR + S.t 0) := by
        intro a _
        have hB : cumB S a σ = cumMean S a (b0 + 1) := cumB_batch S a h b0 hlen
        have hs := (strict_bound (C := C) (i := i) hδ0 hδ1 hlo hmesh ht0 hmono a σ).2 hZ
        have := hhi a b0
        rw [hB]
        nlinarith
      refine (sum_le_sum hterm).trans ?_
      rw [← sum_mul]
      have hnn : 0 ≤ t - (1 - δ) ^ 2 * tR + S.t 0 := by
        have : (1 - δ) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      exact mul_le_mul_of_nonneg_right hcut hnn
    -- the error term `βλ(3δt + t₀)`
    have hδt : δ * (G.minCut * t) ≤ 2004 / 1000 / 1024 := by
      have hlt : G.minCut * t ≤ 2004 / 1000 * K := by
        have := mul_le_mul_of_nonneg_left htmax hlam.le
        rwa [show G.minCut * (2004 / 1000 * K / G.minCut) = 2004 / 1000 * K by field_simp] at this
      exact delta_bound hK hδ hlt
    have hinner := inner_bound (t0 := S.t 0) hδ0 hδ1 htR0 htR
    have hbl : 0 ≤ β * G.minCut := mul_nonneg hβ0 hlam.le
    have hkey : β * G.minCut * (t - (1 - δ) ^ 2 * tR + S.t 0) - β * G.minCut * (3 * δ * t + S.t 0) ≤
        β * G.minCut * max 0 ((1 - δ) * t - tR) := by
      calc β * G.minCut * (t - (1 - δ) ^ 2 * tR + S.t 0) - β * G.minCut * (3 * δ * t + S.t 0)
          = β * G.minCut * ((t - (1 - δ) ^ 2 * tR + S.t 0) - (3 * δ * t + S.t 0)) := by ring
        _ ≤ β * G.minCut * max 0 ((1 - δ) * t - tR) := mul_le_mul_of_nonneg_left hinner hbl
    -- combine
    have hbig' : β * G.minCut * max 0 ((1 - δ) * t - tR) ≤
        (∑ a ∈ Ext, G.cap a) * max 0 ((1 - δ) * t - tR) :=
      mul_le_mul_of_nonneg_right hbig.le (le_max_left _ _)
    have hE : β * G.minCut * (3 * δ * t + S.t 0) ≤ 74 / 100 * (3 * (2004 / 1000 / 1024) + 1 / 1000) := by
      have h1' : β * G.minCut * (3 * δ * t + S.t 0) = β * (3 * (δ * (G.minCut * t)) + G.minCut * S.t 0) := by
        ring
      rw [h1']
      have h2' : 0 ≤ 3 * (δ * (G.minCut * t)) + G.minCut * S.t 0 :=
        add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hδ0 (mul_nonneg hlam.le ht)))
          (mul_nonneg hlam.le ht0)
      calc β * (3 * (δ * (G.minCut * t)) + G.minCut * S.t 0)
          ≤ 74 / 100 * (3 * (δ * (G.minCut * t)) + G.minCut * S.t 0) :=
            mul_le_mul_of_nonneg_right hβ1 h2'
        _ ≤ 74 / 100 * (3 * (2004 / 1000 / 1024) + 1 / 1000) := by
            linarith only [hδt, ht0small]
    have hu4 : K / 1000 = 4 * u := by simp only [u]; ring
    have hu' : 1 / 4 ≤ u := by simp only [u]; linarith
    -- linear combination of all the facts
    have hM := mul_le_mul_of_nonneg_left he hβ0
    rw [hd] at h2
    have hβZ : β * ((Z : ℝ) - i - u) ≤ β * Mskip (upSpec G C S i) σ :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0
    have e1 : β * (G.minCut * (t - (1 - δ) ^ 2 * tR + S.t 0)) =
        β * G.minCut * (t - (1 - δ) ^ 2 * tR + S.t 0) := by ring
    have hβu : β * u ≤ 74 / 100 * u := mul_le_mul_of_nonneg_right hβ1 hu.le
    rw [hu4] at hante
    have e2 : β * ((Z : ℝ) - i - u) = β * ((Z : ℝ) - i) - β * u := by ring
    linarith only [ha, h1, hA, hbig', hkey, hM, e1, hβZ, hE, hante, hβu, hu', e2]
  · exact zero_le

end

end ExactMinCut.Section09

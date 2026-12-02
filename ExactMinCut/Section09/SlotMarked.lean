import Mathlib
import ExactMinCut.Section09.SlotAccept
import ExactMinCut.Section09.SlotDrift

/-!
# Lower deviation of marked accepted counts (§9.4, (16) and the first deviation estimate)

Paper reference: §9.4: "Let `A_i` be the integral of the conditional arrival rate of `S_i`. …
`A_i(s) ≥ ∑_{a external at s} μ_a(s)` (16). … Lemma 9.4, with deviation `ηK/8`, and a union over
indices give `S_i(s) ≥ (1 − δ) b_i(s) t(s) − ηK/8` simultaneously at all times."

For the slot model of `SlotDrift.lean`, a marked set `B` and an index `i < K`:

* `accIn_copies`: `x` copies of `a` raise `accIn a` by `min(x, budget)`.
* `SB st = ∑_{b ∈ B} accIn st b i` is the marked accepted count `S_i`.
* `markedSpec`: the slot specification whose accepted count is `S_i` (`Scount_marked`).
* `credited_ge`: the credited compensator is at least `∑_{b ∈ B separated at i} μ_b` (16).
* `marked_lower_deviation`: `P[∃ prefix, S_i ≤ ∑_{b ∈ B external at i} μ_b − u] ≤ e^{−u²/(4v)}`
  whenever the total mean of `B` is at most `v` and `0 < u ≤ 2v`.
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

variable {G : Multigraph V E} {K : ℕ}

/-- Copies of `a` do not change `accIn` of another edge. -/
lemma step_accIn_other (st : PState E) {a b : E} (hab : b ≠ a) (i : ℕ) :
    accIn K (step G K st (.occ a)) b i = accIn K st b i := by
  rcases step_occ_cases (G := G) (K := K) st a with ⟨h, hst⟩ | ⟨_, hst⟩
  · rw [hst]; unfold accIn
    congr 1
    refine filter_congr fun j _ => ?_
    by_cases hj : j = Nat.find h
    · subst hj; simp [Function.update_self, hab]
    · simp [Function.update_of_ne hj]
  · rw [hst]

lemma accIn_tree (st : PState E) (e b : E) (i : ℕ) :
    accIn K (step G K st (.tree e)) b i = accIn K st b i := rfl

lemma accIn_run_trees (st : PState E) (l : List E) (b : E) (i : ℕ) :
    accIn K (runEvents G K st (l.map .tree)) b i = accIn K st b i := by
  induction l using List.reverseRecOn with
  | nil => simp [runEvents]
  | append_singleton l e ih =>
    rw [List.map_append, List.map_singleton, runEvents_snoc, accIn_tree, ih]

/-- **Copies of `a`: exactly `min(x, budget)` accepted at indices `≤ i`.** -/
theorem accIn_copies (st : PState E) (a : E) (i x : ℕ) :
    accIn K (copies G K st a x) a i = accIn K st a i + min x (sepCount G K st a i) ∧
      sepCount G K (copies G K st a x) a i = sepCount G K st a i - x := by
  induction x with
  | zero => simp [copies, runEvents]
  | succ x ih =>
    rw [copies_succ]
    obtain ⟨h1, h2⟩ := step_accIn (G := G) (K := K) (copies G K st a x) a i
    rw [h1, h2, ih.1, ih.2]
    constructor
    · split_ifs with hp <;> omega
    · omega

lemma accIn_copies_other (st : PState E) {a b : E} (hab : b ≠ a) (i x : ℕ) :
    accIn K (copies G K st a x) b i = accIn K st b i := by
  induction x with
  | zero => simp [copies, runEvents]
  | succ x ih => rw [copies_succ, step_accIn_other _ hab, ih]

variable (S : Schedule E) (B : Finset E) (i : ℕ)

variable (K) in
/-- The marked accepted count `S_i`. -/
def SB (st : PState E) : ℕ := ∑ b ∈ B, accIn K st b i

variable (G K) in
/-- The slot specification of the marked count `S_i`. -/
def markedSpec : SlotSpec where
  mean h := S.mean (slotBatch (E := E) h.length) (slotEdge h.length)
  budget h := if slotEdge (E := E) h.length ∈ B then
    sepCount G K (pre G K S h.length (stOf G K S h)) (slotEdge h.length) i else 0
  counted _ := False

lemma slotLaw_marked : slotLaw (markedSpec G K S B i) = slotLawS S := rfl

/-- One slot changes `S_i` by `min(x, budget)`. -/
lemma SB_snoc (h : List ℕ) (x : ℕ) :
    (SB K B i (stOf G K S (h ++ [x])) : ℝ) =
      SB K B i (stOf G K S h) + (min x ((markedSpec G K S B i).budget h) : ℕ) := by
  rw [stOf_snoc]
  unfold slotStep SB
  set a : E := slotEdge h.length
  set st0 := pre G K S h.length (stOf G K S h)
  have hpre : ∀ b, accIn K st0 b i = accIn K (stOf G K S h) b i := by
    intro b; simp only [st0, pre]; split_ifs
    · exact accIn_run_trees _ _ b i
    · rfl
  have hcopy : ∀ b ∈ B, accIn K (copies G K st0 a x) b i =
      accIn K st0 b i + if b = a then min x (sepCount G K st0 a i) else 0 := by
    intro b _
    by_cases hb : b = a
    · rw [hb, ite_eq_left rfl, (accIn_copies st0 a i x).1]
    · rw [ite_eq_right hb, add_zero, accIn_copies_other st0 hb i x]
  rw [sum_congr rfl hcopy, sum_add_distrib, sum_ite_eq' B a]
  simp only [markedSpec, a] at *
  push_cast
  rw [sum_congr rfl fun b _ => by rw [hpre b]]
  split_ifs <;> simp [st0]

/-- **The accepted count of the slot specification is `S_i`.** -/
theorem Scount_marked (h : List ℕ) :
    Scount (markedSpec G K S B i) h = SB K B i (stOf G K S h) := by
  induction h using List.reverseRecOn with
  | nil => simp [Scount, Acc_nil, SB, accIn, stOf_nil, PState.empty]
  | append_singleton h x ih =>
    rw [Scount, Acc_snoc, ← Scount, ih, SB_snoc]

/-! ### The compensator lower bound (16) -/

variable (G K) in
/-- Accumulated mean of edge `b` along a history (`μ_b`). -/
def cumB (b : E) : List ℕ → ℝ :=
  Acc fun h _ => if slotEdge (E := E) h.length = b then
    (S.mean (slotBatch (E := E) h.length) (slotEdge h.length) : ℝ) else 0

lemma cumB_nonneg (b : E) (h : List ℕ) : 0 ≤ cumB S b h :=
  Acc_nonneg (fun h _ => by split_ifs <;> simp) h

lemma joinedAt_run {st : PState E} (l : List (Event E)) {j : ℕ} {u v : V}
    (h : joinedAt G st j u v) : joinedAt G (runEvents G K st l) j u v := by
  induction l using List.reverseRecOn with
  | nil => simpa [runEvents]
  | append_singleton l ev ih => rw [runEvents_snoc]; exact joinedAt_step ev ih

/-- Separation after a slot implies separation before it. -/
lemma sep_before (h : List ℕ) (x : ℕ) (b : E) (j : ℕ)
    (hs : SepAt G (stOf G K S (h ++ [x])) b j) : SepAt G (stOf G K S h) b j := by
  intro hj
  apply hs
  rw [stOf_snoc]
  unfold slotStep copies pre
  split_ifs
  · exact joinedAt_run _ (joinedAt_run _ hj)
  · exact joinedAt_run _ hj

lemma sepCount_pos {st : PState E} {a : E} {i : ℕ} (hi : i < K) (hs : SepAt G st a i) :
    0 < sepCount G K st a i :=
  card_pos.2 ⟨i, mem_filter.2 ⟨mem_range.2 (lt_min (by omega) hi), hs⟩⟩

/-- **(16), slot form.** -/
theorem credited_ge (hi : i < K) (h : List ℕ) :
    ∑ b ∈ B.filter (fun b => SepAt G (stOf G K S h) b i), cumB S b h ≤
      Acred (markedSpec G K S B i) h := by
  induction h using List.reverseRecOn with
  | nil => simp [cumB, Acc_nil, Acred]
  | append_singleton h x ih =>
    set a : E := slotEdge h.length
    set m : ℝ := (S.mean (slotBatch (E := E) h.length) a : ℝ)
    have hcum : ∀ b, cumB S b (h ++ [x]) = cumB S b h + if a = b then m else 0 := by
      intro b; simp only [cumB]; rw [Acc_snoc]
    rw [Acred, Acc_snoc, ← Acred]
    simp_rw [hcum]
    rw [sum_add_distrib]
    apply add_le_add
    · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => cumB_nonneg S b h) ih
      intro b hb
      obtain ⟨hbB, hs⟩ := mem_filter.1 hb
      exact mem_filter.2 ⟨hbB, sep_before S h x b i hs⟩
    · -- only the slot's own edge contributes, and only if its budget was not exhausted
      rw [sum_ite_eq]
      by_cases ha : a ∈ B.filter (fun b => SepAt G (stOf G K S (h ++ [x])) b i)
      · rw [ite_eq_left ha]
        obtain ⟨haB, hsep⟩ := mem_filter.1 ha
        have hbud : (markedSpec G K S B i).budget h =
            sepCount G K (pre G K S h.length (stOf G K S h)) a i := by
          simp only [markedSpec]; exact ite_eq_left haB
        have hlt : x < (markedSpec G K S B i).budget h := by
          rw [hbud]
          by_contra hge
          push Not at hge
          have hst : stOf G K S (h ++ [x]) =
              copies G K (pre G K S h.length (stOf G K S h)) a x := by
            rw [stOf_snoc]; rfl
          rw [hst] at hsep
          have h0 := (accIn_copies (G := G) (K := K) (pre G K S h.length (stOf G K S h)) a i x).2
          have hpos := sepCount_pos hi hsep
          omega
        have hmean : ((markedSpec G K S B i).mean h : ℝ) = m := rfl
        rw [ite_eq_left hlt, mul_one, hmean]
      · rw [ite_eq_right ha]
        exact mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)

/-- The credited compensator is at most the total mean of `B`. -/
lemma Acred_le (h : List ℕ) :
    Acred (markedSpec G K S B i) h ≤ ∑ b ∈ B, cumB S b h := by
  induction h using List.reverseRecOn with
  | nil => simp [cumB, Acc_nil, Acred]
  | append_singleton h x ih =>
    rw [Acred, Acc_snoc, ← Acred]
    have hcum : ∀ b, cumB S b (h ++ [x]) = cumB S b h +
        if slotEdge (E := E) h.length = b then
          (S.mean (slotBatch (E := E) h.length) (slotEdge h.length) : ℝ) else 0 := by
      intro b; simp only [cumB]; rw [Acc_snoc]
    simp_rw [hcum]
    rw [sum_add_distrib, sum_ite_eq]
    apply add_le_add ih
    simp only [markedSpec]
    split_ifs with h1 h2 h3 <;> simp_all

/-- **Uniform lower deviation of the marked count `S_i` (slot form).** -/
theorem marked_lower_deviation (hi : i < K) {u v : ℝ} (hu : 0 < u) (huv : u ≤ 2 * v)
    (hv : ∀ h, ∑ b ∈ B, cumB S b h ≤ v) (n : ℕ) :
    Ex (hist (slotLawS S) n) (fun h => if ∃ j ≤ h.length,
        (SB K B i (stOf G K S (h.take j)) : ℝ) ≤
          ∑ b ∈ B.filter (fun b => SepAt G (stOf G K S (h.take j)) b i), cumB S b (h.take j) - u
        then 1 else 0) ≤
      ENNReal.ofReal (exp (-(u ^ 2 / (4 * v)))) := by
  have hdev := slot_lower_deviation (markedSpec G K S B i) hu huv
    (fun h => (Acred_le (G := G) (K := K) S B i h).trans (hv h)) n
  rw [slotLaw_marked] at hdev
  refine le_trans (Ex_mono _ fun h => ?_) hdev
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    obtain ⟨j, hj, hle⟩ := h1
    refine ⟨j, hj, ?_⟩
    rw [Scount_marked]
    have := credited_ge (G := G) (K := K) S B i hi (h.take j)
    linarith
  · exact zero_le
  · exact le_rfl

end

end ExactMinCut.Section09

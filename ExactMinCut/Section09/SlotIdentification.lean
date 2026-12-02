import Mathlib
import ExactMinCut.Section09.Lemma_9_7_Slot
import ExactMinCut.Graph.MaxSpanningTree

/-!
# Linking the slot model to the algorithm's event list (partial)

Paper reference: §9.1: "For analysis, extend each geometric grid beyond its lifetime and restore
the omitted Poisson cells. Such occurrences are already internal to a component of the shared
initial-tree edges when processed, so all partitions reject them. Restoring them changes no
accepted edge or component." and "the potential grid points accumulating at zero cause no problem".

* `step_occ_of_joined`: an occurrence whose endpoints are joined at every index leaves the state
  unchanged.
* `RejIns` / `runEvents_rejIns`: inserting such rejected occurrences anywhere (each rejected at its
  own position) does not change the final state.
* `joinedAt_of_pathSet`: if the tree path of `u, v` in a spanning forest `T` is among the inserted
  tree edges, every index joins `u, v`; hence (`step_occ_of_pathSet`) restored occurrences of an
  edge whose tree path is already inserted are rejected.
* `Ex_hist_coord`: under a slot law depending only on the slot index, the `k`-th outcome has law
  `Q k`.
* `poisson_pos_le`: `P[Po(m) ≠ 0] ≤ m`.
* `first_batch_nonzero_le`: the probability that some slot of the first batch is nonzero is at most
  the first batch's total mean — the lumping error of the first batch.
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E) (K : ℕ)

/-! ### (1) Restored occurrences are harmless -/

/-- An occurrence whose endpoints are joined at every index is rejected. -/
theorem step_occ_of_joined (st : PState E) (e : E)
    (h : ∀ i < K, joinedAt G st i (G.ends e).1 (G.ends e).2) : step G K st (.occ e) = st := by
  simp only [step]
  split_ifs with hex
  · obtain ⟨i, hi, hn⟩ := hex
    exact absurd (h i hi) hn
  · rfl

/-- `l'` is obtained from `l` by inserting occurrences, each rejected at its position. -/
inductive RejIns : PState E → List (Event E) → List (Event E) → Prop
  | nil (st : PState E) : RejIns st [] []
  | keep (st : PState E) (ev : Event E) (l l' : List (Event E)) :
      RejIns (step G K st ev) l l' → RejIns st (ev :: l) (ev :: l')
  | ins (st : PState E) (e : E) (l l' : List (Event E)) :
      (∀ i < K, joinedAt G st i (G.ends e).1 (G.ends e).2) → RejIns st l l' →
        RejIns st l (.occ e :: l')

/-- **Inserting rejected occurrences does not change the final state.** -/
theorem runEvents_rejIns {st : PState E} {l l' : List (Event E)} (h : RejIns G K st l l') :
    runEvents G K st l' = runEvents G K st l := by
  induction h with
  | nil st => rfl
  | keep st ev l l' _ ih =>
    show runEvents G K (step G K st ev) l' = runEvents G K (step G K st ev) l
    exact ih
  | ins st e l l' hj _ ih =>
    show runEvents G K (step G K st (.occ e)) l' = runEvents G K st l
    rw [step_occ_of_joined G K st e hj]
    exact ih

/-- The prefix version: for every prefix of `l` there is a prefix of `l'` with the same state. -/
theorem rejIns_prefix {st : PState E} {l l' : List (Event E)} (h : RejIns G K st l l') :
    ∀ j ≤ l.length, ∃ j', runEvents G K st (l'.take j') = runEvents G K st (l.take j) := by
  induction h with
  | nil st => intro j _; exact ⟨0, by simp⟩
  | keep st ev l l' _ ih =>
    intro j hj
    rcases j with _ | j
    · exact ⟨0, rfl⟩
    · obtain ⟨j', hj'⟩ := ih j (by simp at hj; omega)
      refine ⟨j' + 1, ?_⟩
      simp only [List.take_succ_cons]
      exact hj'
  | ins st e l l' hj _ ih =>
    intro j hjl
    obtain ⟨j', hj'⟩ := ih j hjl
    refine ⟨j' + 1, ?_⟩
    simp only [List.take_succ_cons]
    show runEvents G K (step G K st (.occ e)) (l'.take j') = _
    rw [step_occ_of_joined G K st e hj]
    exact hj'

/-! ### (2) A tree path inserted joins its endpoints at every index -/

theorem joinedAt_of_pathSet {T : Finset E} (hT : G.IsForest T) {u v : V} (huv : G.Joined T u v)
    {st : PState E} (hsub : pathSet (G := G) T u v ⊆ st.tree) (i : ℕ) :
    joinedAt G st i u v :=
  joined_mono G (hsub.trans subset_union_left) (joined_pathSet hT huv)

/-- **Restored occurrences of an edge whose tree path is inserted are rejected.** -/
theorem step_occ_of_pathSet {T : Finset E} (hT : G.IsSpanningTree T) (e : E) {st : PState E}
    (hsub : pathSet (G := G) T (G.ends e).1 (G.ends e).2 ⊆ st.tree) :
    step G K st (.occ e) = st :=
  step_occ_of_joined G K st e fun i _ =>
    joinedAt_of_pathSet G (IsSpanningTree.isForest hT) (hT.1 _ _) hsub i

/-! ### (3) The first batch is empty with high probability -/

/-- Under a slot law depending only on the slot index, the `k`-th outcome has law `Q k`. -/
theorem Ex_hist_coord (Q : ℕ → PMF ℕ) (g : ℕ → ℝ≥0∞) :
    ∀ n k, k < n → Ex (hist (fun h => Q h.length) n) (fun h => g (h.getD k 0)) = Ex (Q k) g := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [hist, Ex_bind]
    have hpt : ∀ h, (hist (fun h => Q h.length) n) h *
        Ex (((fun h => Q h.length) h).map fun x => h ++ [x]) (fun h => g (h.getD k 0)) =
        (hist (fun h => Q h.length) n) h *
          (if k < n then g (h.getD k 0) else Ex (Q k) g) := by
      intro h
      by_cases h0 : hist (fun h => Q h.length) n h = 0
      · simp [h0]
      have hlen := hist_length _ n h h0
      congr 1
      rw [Ex_map]
      simp only [Function.comp_def]
      split_ifs with hkn
      · have : ∀ x, (h ++ [x]).getD k 0 = h.getD k 0 := fun x => by
          rw [List.getD_append _ _ _ _ (by omega)]
        simp only [this]
        exact Ex_const _ _
      · have hk' : k = n := by omega
        have : ∀ x, (h ++ [x]).getD k 0 = x := fun x => by
          rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hlen, hk']
        rw [show (fun x => g ((h ++ [x]).getD k 0)) = g from funext fun x => by rw [this x], hlen, hk']
    rw [tsum_congr hpt]
    split_ifs with hkn
    · exact ih k hkn
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- `P[Po(m) ≠ 0] ≤ m`. -/
theorem poisson_pos_le (m : ℝ≥0) :
    Ex (poisPMF m) (fun x => if x ≠ 0 then 1 else 0) ≤ ENNReal.ofReal m := by
  unfold Ex
  have hsum : ∑' x, poisPMF m x = 1 := PMF.tsum_coe _
  rw [tsum_eq_zero_add' ENNReal.summable] at hsum ⊢
  simp only [ne_eq, not_true_eq_false, ite_false, mul_zero, zero_add,
    Nat.add_one_ne_zero, not_false_eq_true, ite_true, mul_one]
  have h0 : poisPMF m 0 = ENNReal.ofReal (exp (-(m : ℝ))) := by
    rw [poisPMF_apply]; simp [pp]
  rw [h0] at hsum
  have hfin : ENNReal.ofReal (exp (-(m : ℝ))) ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq : ∑' n, poisPMF m (n + 1) = 1 - ENNReal.ofReal (exp (-(m : ℝ))) := by
    rw [← hsum, ENNReal.add_sub_cancel_left hfin]
  rw [heq, tsub_le_iff_right, ← ENNReal.ofReal_add m.coe_nonneg (exp_pos _).le, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have := add_one_le_exp (-(m : ℝ))
  linarith

variable [Nonempty E]

/-- **The first batch is empty except with probability at most its total mean.** -/
theorem first_batch_nonzero_le (S : Schedule E) {n : ℕ} (hn : Fintype.card E ≤ n) :
    Ex (hist (slotLawS S) n)
        (fun h => if ∃ k ∈ range (Fintype.card E), h.getD k 0 ≠ 0 then 1 else 0) ≤
      ENNReal.ofReal (∑ a, (S.mean 0 a : ℝ)) := by
  set Q : ℕ → PMF ℕ := fun k => poisPMF (S.mean (slotBatch (E := E) k) (slotEdge k))
  have hlaw : slotLawS S = fun h => Q h.length := rfl
  have hU := Ex_union_le (hist (slotLawS S) n) (range (Fintype.card E))
    (fun k (h : List ℕ) => h.getD k 0 ≠ 0)
  refine le_trans (le_of_eq ?_) (hU.trans ?_)
  · unfold Ex
    refine tsum_congr fun h => ?_
    congr 1
    simp only
    split_ifs <;> rfl
  have hk : ∀ k ∈ range (Fintype.card E), Ex (hist (slotLawS S) n)
      (fun h => if h.getD k 0 ≠ 0 then 1 else 0) ≤
        ENNReal.ofReal (S.mean (slotBatch (E := E) k) (slotEdge k)) := by
    intro k hkr
    have hkn : k < n := lt_of_lt_of_le (mem_range.1 hkr) hn
    rw [hlaw, Ex_hist_coord Q (fun x => if x ≠ 0 then 1 else 0) n k hkn]
    exact poisson_pos_le _
  have hk2 : ∀ k ∈ range (Fintype.card E), Ex (hist (slotLawS S) n)
      (fun b => @ite ℝ≥0∞ (b.getD k 0 ≠ 0) (propDecidable _) 1 0) ≤
        ENNReal.ofReal (S.mean (slotBatch (E := E) k) (slotEdge k)) := fun k hkr => by
    convert hk k hkr
  refine (sum_le_sum hk2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => NNReal.coe_nonneg _)]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k => (S.mean (slotBatch (E := E) k) (slotEdge k) : ℝ))]
  rw [← Equiv.sum_comp (Fintype.equivFin E).symm (fun a => (S.mean 0 a : ℝ))]
  refine sum_congr rfl fun i _ => ?_
  have h1 := slotBatch_eq (E := E) 0 i i.isLt
  have h2 := slotEdge_eq (E := E) 0 i i.isLt
  simp only [zero_mul, zero_add] at h1 h2
  rw [h1, h2]

end

end ExactMinCut.Section09

import Mathlib
import ExactMinCut.Section09.SlotPotential
import ExactMinCut.Section09.DiscreteIntegral
import ExactMinCut.Section09.SlotDeviation
import ExactMinCut.Probability.PoissonSummation
import ExactMinCut.Probability.SeqExpect

/-!
# The integrated drift of the weighted potential (Lemma 9.3, slot form)

Paper reference: §9.2, proof of Lemma 9.3: "Apply Lemma 9.2 to every `g_a` and take expectations
in the evolution of the exponentially weighted potential. The rate lower bound cancels the
exponential weight's derivative; initial-tree insertions contribute nonpositive terms. Thus
`E[e^{αt} Ψ(t)] ≤ Ψ(0)`."

**Slot model.** Batches `b = 0, …, M` at times `t b`. Batch `b` first inserts its initial-tree
edges `trees b` into all partitions and then, for every original edge `a` (in a fixed order), a
Poisson number of ordinary occurrences of `a` with mean `mean b a`. Slot `k` is batch `k / |E|`,
edge number `k % |E|`.

This file sets up the slot process and its deterministic bookkeeping:
* `stOf h`: the state after the slots of history `h`; `stOf_snoc`.
* `Psi_copies`: `x` copies of `a` lower `Ψ` by `∑_{s<x} g_a(after s copies)`.
* `Psi_pre_le`: the tree insertions of a batch do not raise `Ψ`.
* `hist_length`: histories in the support of the slot law have the expected length.
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

variable (G : Multigraph V E) (K : ℕ) (ρ : ℝ)

/-- A batch schedule. -/
structure Schedule (E : Type*) where
  t : ℕ → ℝ
  trees : ℕ → List E
  mean : ℕ → E → ℝ≥0

/-- The batch of slot `k`. -/
def slotBatch (k : ℕ) : ℕ := k / Fintype.card E

/-- The edge of slot `k`. -/
def slotEdge (k : ℕ) : E :=
  (Fintype.equivFin E).symm ⟨k % Fintype.card E, Nat.mod_lt _ Fintype.card_pos⟩

/-- `x` copies of `a`. -/
def copies (st : PState E) (a : E) (x : ℕ) : PState E :=
  runEvents G K st (List.replicate x (.occ a))

variable (S : Schedule E)

/-- The state before slot `k`: tree insertions at the start of a batch. -/
def pre (k : ℕ) (st : PState E) : PState E :=
  if k % Fintype.card E = 0 then runEvents G K st ((S.trees (slotBatch (E := E) k)).map .tree)
  else st

/-- One slot. -/
def slotStep (k : ℕ) (st : PState E) (x : ℕ) : PState E :=
  copies G K (pre G K S k st) (slotEdge k) x

/-- The state after a history of slot outcomes. -/
def stOf (h : List ℕ) : PState E :=
  (h.foldl (fun (s : ℕ × PState E) x => (s.1 + 1, slotStep G K S s.1 s.2 x)) (0, PState.empty)).2

lemma stOf_fst (h : List ℕ) :
    (h.foldl (fun (s : ℕ × PState E) x => (s.1 + 1, slotStep G K S s.1 s.2 x))
      (0, PState.empty)).1 = h.length := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih => rw [List.foldl_append]; simp [ih]

lemma stOf_nil : stOf G K S [] = PState.empty := rfl

lemma stOf_snoc (h : List ℕ) (x : ℕ) :
    stOf G K S (h ++ [x]) = slotStep G K S h.length (stOf G K S h) x := by
  unfold stOf; rw [List.foldl_append]; simp [stOf_fst]

/-- The slot law. -/
def slotLawS : List ℕ → PMF ℕ := fun h => poisPMF (S.mean (slotBatch (E := E) h.length)
  (slotEdge h.length))

lemma runEvents_snoc (st : PState E) (l : List (Event E)) (ev : Event E) :
    runEvents G K st (l ++ [ev]) = step G K (runEvents G K st l) ev := by
  simp [runEvents, List.foldl_append]

lemma copies_succ (st : PState E) (a : E) (x : ℕ) :
    copies G K st a (x + 1) = step G K (copies G K st a x) (.occ a) := by
  unfold copies; rw [List.replicate_succ', runEvents_snoc]

variable {G K ρ}

/-- **`x` copies lower the potential by the weights before each copy.** -/
theorem Psi_copies (st : PState E) (a : E) (x : ℕ) :
    Psi G K ρ (copies G K st a x) =
      Psi G K ρ st - ∑ s ∈ range x, gw G K ρ (copies G K st a s) a := by
  induction x with
  | zero => simp [copies, runEvents]
  | succ x ih => rw [copies_succ, Psi_occ, ih, sum_range_succ]; ring

/-- The weights before successive copies are nonincreasing. -/
lemma gw_copies_anti (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (st : PState E) (a b : E) :
    Antitone fun s => gw G K ρ (copies G K st a s) b := by
  refine antitone_nat_of_succ_le fun s => ?_
  rw [copies_succ]
  exact gw_step_le hρ0 hρ1 _ _ _

/-- Tree insertions do not raise `Ψ`. -/
lemma Psi_run_trees_le (hρ : 0 ≤ ρ) (st : PState E) (l : List E) :
    Psi G K ρ (runEvents G K st (l.map .tree)) ≤ Psi G K ρ st := by
  induction l using List.reverseRecOn with
  | nil => simp [runEvents]
  | append_singleton l e ih =>
    rw [List.map_append, List.map_singleton, runEvents_snoc]
    exact (Psi_tree_le hρ _ e).trans ih

lemma Psi_pre_le (hρ : 0 ≤ ρ) (k : ℕ) (st : PState E) :
    Psi G K ρ (pre G K S k st) ≤ Psi G K ρ st := by
  unfold pre; split_ifs
  · exact Psi_run_trees_le hρ st _
  · exact le_rfl

/-- `g` is nonincreasing along any run of events. -/
lemma gw_run_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (st : PState E) (l : List (Event E)) (a : E) :
    gw G K ρ (runEvents G K st l) a ≤ gw G K ρ st a := by
  induction l using List.reverseRecOn with
  | nil => simp [runEvents]
  | append_singleton l ev ih => rw [runEvents_snoc]; exact (gw_step_le hρ0 hρ1 _ _ _).trans ih

/-- Histories in the support of the slot process have the expected length. -/
lemma hist_length (P : List ℕ → PMF ℕ) (n : ℕ) (h : List ℕ) (hh : hist P n h ≠ 0) :
    h.length = n := by
  induction n generalizing h with
  | zero => simp [hist, PMF.pure_apply] at hh; simp [hh]
  | succ n ih =>
    have hs : h ∈ (hist P (n + 1)).support := (PMF.mem_support_iff _ _).2 hh
    rw [hist, PMF.mem_support_bind_iff] at hs
    obtain ⟨h', hh', hs'⟩ := hs
    rw [PMF.mem_support_map_iff] at hs'
    obtain ⟨x, -, rfl⟩ := hs'
    rw [List.length_append, ih h' ((PMF.mem_support_iff _ _).1 hh')]; rfl

lemma Ex_mono_support {β : Type*} (μ : PMF β) {f g : β → ℝ≥0∞}
    (h : ∀ b, μ b ≠ 0 → f b ≤ g b) : Ex μ f ≤ Ex μ g := by
  unfold Ex
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hb : μ b = 0
  · simp [hb]
  · exact mul_le_mul_right (h b hb) _

lemma Ex_const_mul {β : Type*} (μ : PMF β) (c : ℝ≥0∞) (f : β → ℝ≥0∞) :
    Ex μ (fun b => c * f b) = c * Ex μ f := by
  unfold Ex; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun b => by ring

variable (G K ρ)
variable (α : ℝ)

/-- The batch time of slot `k`. -/
def tau (k : ℕ) : ℝ := S.t (slotBatch (E := E) k)

/-- The weighted decrease of `Ψ` caused by the copies of slot `|h|`. -/
def decF (h : List ℕ) (x : ℕ) : ℝ :=
  exp (α * tau S h.length) *
    (Psi G K ρ (pre G K S h.length (stOf G K S h)) - Psi G K ρ (stOf G K S (h ++ [x])))

/-- The weighted credit `e^{αt} m g_a(after the slot)`. -/
def credF (h : List ℕ) (x : ℕ) : ℝ :=
  exp (α * tau S h.length) * (S.mean (slotBatch (E := E) h.length) (slotEdge h.length) : ℝ) *
    gw G K ρ (stOf G K S (h ++ [x])) (slotEdge h.length)

variable {G K ρ}

/-- **One slot:** the expected credit is at most the expected decrease. -/
theorem slot_expect (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : List ℕ) :
    Ex (slotLawS S h) (fun x => ENNReal.ofReal (credF G K ρ S α h x)) ≤
      Ex (slotLawS S h) (fun x => ENNReal.ofReal (decF G K ρ S α h x)) := by
  set st0 := pre G K S h.length (stOf G K S h)
  set a : E := slotEdge h.length
  set m := S.mean (slotBatch (E := E) h.length) a
  have hst : ∀ x, stOf G K S (h ++ [x]) = copies G K st0 a x := fun x => by
    rw [stOf_snoc]; rfl
  set b : ℕ → ℝ≥0∞ := fun s => ENNReal.ofReal (gw G K ρ (copies G K st0 a (s - 1)) a)
  have hb : Antitone b := by
    intro s s' hss
    exact ENNReal.ofReal_le_ofReal (gw_copies_anti hρ0 hρ1 st0 a a (Nat.sub_le_sub_right hss 1))
  have hcred : ∀ x, ENNReal.ofReal (credF G K ρ S α h x) =
      ENNReal.ofReal (exp (α * tau S h.length)) * (ENNReal.ofReal m * b (x + 1)) := by
    intro x
    simp only [credF, hst, b, Nat.add_sub_cancel]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  have hdec : ∀ x, ENNReal.ofReal (decF G K ρ S α h x) =
      ENNReal.ofReal (exp (α * tau S h.length)) * ∑ s ∈ range x, b (s + 1) := by
    intro x
    simp only [decF, hst, Psi_copies, b, Nat.add_sub_cancel]
    have e : ∀ y : ℝ, Psi G K ρ (pre G K S h.length (stOf G K S h)) - (Psi G K ρ st0 - y) = y :=
      fun y => sub_sub_cancel _ _
    rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
      (fun s _ => gw_nonneg hρ0 _ _)]
  simp_rw [hcred, hdec, Ex_const_mul]
  gcongr
  have := expected_decrease_ge m b hb
  rw [show slotLawS S h = poisPMF m from rfl]
  unfold Ex
  exact this

variable (G K ρ)

/-- The time before slot `k` (the batch time of the previous slot). -/
def tauPrev (k : ℕ) : ℝ := if k = 0 then S.t 0 else tau S (k - 1)

/-- The time-advance term of slot `|h|`. -/
def tadvF (h : List ℕ) (_x : ℕ) : ℝ :=
  (exp (α * tau S h.length) - exp (α * tauPrev S h.length)) * Psi G K ρ (stOf G K S h)

variable {G K ρ}

/-- **Pathwise accounting.** -/
theorem pathwise (hρ : 0 ≤ ρ) (h : List ℕ) :
    exp (α * tauPrev S h.length) * Psi G K ρ (stOf G K S h) + Acc (decF G K ρ S α) h ≤
      exp (α * S.t 0) * Psi G K ρ (PState.empty) + Acc (tadvF G K ρ S α) h := by
  induction h using List.reverseRecOn with
  | nil => simp [tauPrev, Acc_nil, stOf_nil]
  | append_singleton h x ih =>
    rw [Acc_snoc, Acc_snoc]
    have hlen : (h ++ [x]).length = h.length + 1 := by simp
    have htp : tauPrev S (h ++ [x]).length = tau S h.length := by
      rw [hlen]; simp [tauPrev]
    rw [htp]
    have hpre := Psi_pre_le (G := G) (K := K) S hρ h.length (stOf G K S h)
    have hexp := exp_pos (α * tau S h.length)
    simp only [decF, tadvF]
    nlinarith [mul_le_mul_of_nonneg_left hpre hexp.le]

/-! ### Regrouping slots by batch and edge -/

lemma acc_eq_sum (g : List ℕ → ℕ → ℝ) (h : List ℕ) :
    Acc g h = ∑ k ∈ range h.length, g (h.take k) (h.getD k 0) := by
  induction h using List.reverseRecOn with
  | nil => simp [Acc_nil]
  | append_singleton h x ih =>
    rw [Acc_snoc, ih, List.length_append, List.length_singleton, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      rw [List.take_append_of_le_length hk'.le, List.getD_append _ _ _ _ hk']
    · rw [List.take_left' rfl, List.getD_append_right _ _ _ _ le_rfl]; simp

lemma sum_slots (F : ℕ → ℝ) (n : ℕ) : ∀ M, ∑ k ∈ range ((M + 1) * n), F k =
    ∑ b ∈ range (M + 1), ∑ r ∈ range n, F (b * n + r) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show (M + 1 + 1) * n = (M + 1) * n + n by ring, sum_range_add, ih,
      sum_range_succ (fun b => ∑ r ∈ range n, F (b * n + r)) (M + 1)]

lemma slotBatch_eq (b r : ℕ) (hr : r < Fintype.card E) :
    slotBatch (E := E) (b * Fintype.card E + r) = b := by
  unfold slotBatch
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos, Nat.div_eq_of_lt hr, zero_add]

lemma slotEdge_eq (b r : ℕ) (hr : r < Fintype.card E) :
    slotEdge (E := E) (b * Fintype.card E + r) = (Fintype.equivFin E).symm ⟨r, hr⟩ := by
  unfold slotEdge
  congr 2
  simp [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

lemma sum_range_edges (f : E → ℝ) :
    ∑ r ∈ range (Fintype.card E), (if hr : r < Fintype.card E then
      f ((Fintype.equivFin E).symm ⟨r, hr⟩) else 0) = ∑ a, f a := by
  rw [← Fin.sum_univ_eq_sum_range (fun r => if hr : r < Fintype.card E then
      f ((Fintype.equivFin E).symm ⟨r, hr⟩) else 0)]
  simp only [Fin.is_lt, dite_true, Fin.eta]
  exact Equiv.sum_comp (Fintype.equivFin E).symm f

/-- One prefix step is a run of events. -/
lemma stOf_take_succ (h : List ℕ) (j : ℕ) (hj : j < h.length) :
    stOf G K S (h.take (j + 1)) = slotStep G K S j (stOf G K S (h.take j)) (h.getD j 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some]
  rw [stOf_snoc, List.length_take, min_eq_left hj.le, List.getD_eq_getElem _ _ hj]

/-- `g` decreases along prefixes. -/
lemma gw_prefix_anti (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : List ℕ) (a : E) {j j' : ℕ} (hjj : j ≤ j')
    (hj' : j' ≤ h.length) :
    gw G K ρ (stOf G K S (h.take j')) a ≤ gw G K ρ (stOf G K S (h.take j)) a := by
  induction j', hjj using Nat.le_induction with
  | base => exact le_rfl
  | succ j' hjj ih =>
    rw [stOf_take_succ S h j' (by omega)]
    refine le_trans ?_ (ih (by omega))
    unfold slotStep copies pre
    split_ifs
    · exact (gw_run_le hρ0 hρ1 _ _ a).trans (gw_run_le hρ0 hρ1 _ _ a)
    · exact gw_run_le hρ0 hρ1 _ _ a

lemma nested_stOf (h : List ℕ) : Nested G (stOf G K S h) := by
  induction h using List.reverseRecOn with
  | nil => exact nested_empty G
  | append_singleton h x ih =>
    rw [stOf_snoc]
    unfold slotStep copies pre
    split_ifs
    · exact nested_run G K _ _ (nested_run G K _ _ ih)
    · exact nested_run G K _ _ ih

/-- Cumulative mean of edge `a` through batch `j − 1`. -/
def cumMean (a : E) (j : ℕ) : ℝ := ∑ b ∈ range j, (S.mean b a : ℝ)

variable (G K) in
/-- End-of-batch states along a history. -/
def endBatch (h : List ℕ) (b : ℕ) : PState E := stOf G K S (h.take ((b + 1) * Fintype.card E))

lemma take_getD_snoc (h : List ℕ) (k : ℕ) (hk : k < h.length) :
    h.take k ++ [h.getD k 0] = h.take (k + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]; rfl

/-- (A) the time-advance terms only occur at batch starts. -/
theorem acc_tadv_eq {M : ℕ} (h : List ℕ) (hlen : h.length = (M + 1) * Fintype.card E) :
    Acc (tadvF G K ρ S α) h = ∑ b ∈ range M,
      (exp (α * S.t (b + 1)) - exp (α * S.t b)) * Psi G K ρ (endBatch G K S h b) := by
  set n := Fintype.card E
  have hn : 0 < n := Fintype.card_pos
  rw [acc_eq_sum, hlen, sum_slots _ n M]
  have hinner : ∀ b ∈ range (M + 1), ∑ r ∈ range n, tadvF G K ρ S α (h.take (b * n + r))
      (h.getD (b * n + r) 0) = if b = 0 then 0 else (exp (α * S.t b) - exp (α * S.t (b - 1))) *
        Psi G K ρ (stOf G K S (h.take (b * n))) := by
    intro b hb
    have hbM := mem_range.1 hb
    rw [sum_eq_single 0]
    · have hk : (h.take (b * n)).length = b * n := by
        rw [List.length_take]; apply min_eq_left; rw [hlen]; nlinarith
      have hsb : slotBatch (E := E) (b * n) = b := by
        unfold slotBatch; exact Nat.mul_div_cancel b hn
      simp only [tadvF, add_zero, hk, tau, tauPrev, hsb]
      by_cases hb0 : b = 0
      · subst hb0; simp
      · have hbn : b * n ≠ 0 := Nat.mul_ne_zero hb0 hn.ne'
        have hprev : slotBatch (E := E) (b * n - 1) = b - 1 := by
          have : b * n - 1 = (b - 1) * n + (n - 1) := by
            obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
            simp only [Nat.add_sub_cancel]; rw [add_mul]; omega
          rw [this, slotBatch_eq _ _ (by omega)]
        rw [ite_eq_right hbn, ite_eq_right hb0, hprev]
    · intro r hr hr0
      have hrn := mem_range.1 hr
      have hk : (h.take (b * n + r)).length = b * n + r := by
        rw [List.length_take]; apply min_eq_left; rw [hlen]; nlinarith
      simp only [tadvF, hk, tau, tauPrev]
      rw [ite_eq_right (by omega), slotBatch_eq b r hrn]
      have : b * n + r - 1 = b * n + (r - 1) := by omega
      rw [this, slotBatch_eq b (r - 1) (by omega), sub_self, zero_mul]
    · intro h0; exact absurd (mem_range.2 hn) h0
  rw [sum_congr rfl hinner, sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    ite_true, add_zero]
  rfl

/-- (B) the credits dominate the end-of-batch credits. -/
theorem acc_cred_ge (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {M : ℕ} (h : List ℕ)
    (hlen : h.length = (M + 1) * Fintype.card E) :
    ∑ b ∈ range (M + 1), ∑ a, exp (α * S.t b) * (S.mean b a : ℝ) *
        gw G K ρ (endBatch G K S h b) a ≤ Acc (credF G K ρ S α) h := by
  have hn : 0 < Fintype.card E := Fintype.card_pos
  rw [acc_eq_sum, hlen, sum_slots _ (Fintype.card E) M]
  refine sum_le_sum fun b hb => ?_
  have hbM := mem_range.1 hb
  rw [← Equiv.sum_comp (Fintype.equivFin E).symm, ← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun i _ => ?_
  have hi := i.isLt
  have hk : (h.take (b * Fintype.card E + i)).length = b * Fintype.card E + i := by
    rw [List.length_take]; apply min_eq_left; rw [hlen]; nlinarith
  simp only [credF, hk, tau]
  rw [take_getD_snoc h _ (by rw [hlen]; nlinarith)]
  have hmono := gw_prefix_anti (G := G) (K := K) S hρ0 hρ1 h ((Fintype.equivFin E).symm ⟨i, hi⟩)
    (j := b * Fintype.card E + i + 1) (j' := (b + 1) * Fintype.card E) (by nlinarith)
    (by rw [hlen]; nlinarith)
  have h0 : 0 ≤ exp (α * S.t b) * (S.mean b ((Fintype.equivFin E).symm ⟨i, hi⟩) : ℝ) := by
    positivity
  have hfin : (Fintype.equivFin E).symm ⟨(i : ℕ), hi⟩ = (Fintype.equivFin E).symm i := by
    rw [Fin.eta]
  rw [slotBatch_eq b i hi, slotEdge_eq b i hi, hfin]
  rw [hfin] at hmono h0
  exact mul_le_mul_of_nonneg_left hmono h0

/-- **Pathwise comparison (C):** on a complete history the time-advance terms are paid for by the
credits (drift lower bound + discrete Lemma 9.2 for every edge). -/
theorem tadv_le_cred (hK : 1 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) [Nonempty V] {M : ℕ}
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) (hα : 0 < α)
    (hαdef : α = (1 - ε) * (G.minCut * (1 - ρ) / 2))
    (ht0 : 0 ≤ S.t 0) (hmono : ∀ i, S.t i ≤ S.t (i + 1))
    (hmesh : ∀ i, S.t (i + 1) - S.t i ≤ δ * S.t (i + 1))
    (hlo : ∀ a i, (1 - δ) * G.cap a * S.t i ≤ cumMean S a (i + 1))
    (hhi : ∀ a i, cumMean S a (i + 1) ≤ G.cap a * S.t i)
    (hε : 2 * δ * (1 + α * S.t M) ≤ ε)
    (h : List ℕ) (hlen : h.length = (M + 1) * Fintype.card E) :
    Acc (tadvF G K ρ S α) h ≤ Acc (credF G K ρ S α) h := by
  set α0 := G.minCut * (1 - ρ) / 2
  have hα0 : 0 < α0 := by
    have : α = (1 - ε) * α0 := hαdef
    by_contra hc; push Not at hc
    have : α ≤ 0 := by rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  rw [acc_tadv_eq S α h hlen]
  refine le_trans ?_ (acc_cred_ge S α hρ0 hρ1 h hlen)
  set g : E → ℕ → ℝ := fun a b => gw G K ρ (endBatch G K S h b) a
  -- Step 1: drift lower bound at the end of each batch
  have h1 : ∀ b ∈ range M, (exp (α * S.t (b + 1)) - exp (α * S.t b)) *
      Psi G K ρ (endBatch G K S h b) ≤
      ∑ a, G.cap a * ((exp (α * S.t (b + 1)) - exp (α * S.t b)) / α0 * g a b) := by
    intro b _
    have hd := drift_lower (G := G) hK hρ0 hρ1 (nested_stOf (G := G) (K := K) S
      (h.take ((b + 1) * Fintype.card E)))
    have hpos : 0 ≤ exp (α * S.t (b + 1)) - exp (α * S.t b) :=
      sub_nonneg.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmono b) hα.le))
    have : ∑ a, G.cap a * ((exp (α * S.t (b + 1)) - exp (α * S.t b)) / α0 * g a b) =
        (exp (α * S.t (b + 1)) - exp (α * S.t b)) / α0 * ∑ a, G.cap a * g a b := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    rw [this, div_mul_eq_mul_div, le_div_iff₀ hα0]
    have hd' : α0 * Psi G K ρ (endBatch G K S h b) ≤ ∑ a, G.cap a * g a b := hd
    have := mul_le_mul_of_nonneg_left hd' hpos
    nlinarith
  -- Step 3: discrete Lemma 9.2 for each edge
  have h3 : ∀ a, (1 - ε) * G.cap a * ∑ b ∈ range M,
      (exp (α * S.t (b + 1)) - exp (α * S.t b)) / α * g a b ≤
      ∑ b ∈ range (M + 1), exp (α * S.t b) * (S.mean b a : ℝ) * g a b := by
    intro a
    have hg0 : ∀ b, 0 ≤ g a b := fun b => gw_nonneg hρ0 _ _
    have hg : ∀ b < M, g a (b + 1) ≤ g a b := by
      intro b hb
      exact gw_prefix_anti (G := G) (K := K) S hρ0 hρ1 h a (by nlinarith)
        (by rw [hlen]; nlinarith)
    have := discrete_9_2 (t := S.t) (μ := cumMean S a) (g := g a) (c := G.cap a) hα
      (G.cap_nonneg a) hδ ht0 hmono hmesh (by simp [cumMean]) (hlo a) (hhi a) hg0 hg hε hε1
    refine this.trans (le_of_eq (sum_congr rfl fun b _ => ?_))
    simp [cumMean, sum_range_succ]
  calc ∑ b ∈ range M, (exp (α * S.t (b + 1)) - exp (α * S.t b)) * Psi G K ρ (endBatch G K S h b)
      ≤ ∑ b ∈ range M, ∑ a, G.cap a * ((exp (α * S.t (b + 1)) - exp (α * S.t b)) / α0 * g a b) :=
        sum_le_sum h1
    _ = ∑ a, (1 - ε) * G.cap a * ∑ b ∈ range M,
          (exp (α * S.t (b + 1)) - exp (α * S.t b)) / α * g a b := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        have h1ε : 1 - ε ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hαdef; linarith
        have hαeq : α = (1 - ε) * α0 := hαdef
        rw [hαeq]
        field_simp
    _ ≤ ∑ a, ∑ b ∈ range (M + 1), exp (α * S.t b) * (S.mean b a : ℝ) * g a b :=
        sum_le_sum fun a _ => h3 a
    _ = ∑ b ∈ range (M + 1), ∑ a, exp (α * S.t b) * (S.mean b a : ℝ) *
          gw G K ρ (endBatch G K S h b) a := sum_comm

/-! ### The expectation bound -/

lemma Psi_nonneg [Nonempty V] (hρ0 : 0 ≤ ρ) (st : PState E) : 0 ≤ Psi G K ρ st := by
  unfold Psi
  refine sum_nonneg fun i _ => mul_nonneg (pow_nonneg hρ0 i) ?_
  have : 0 < compCount G (partEdges st i) := card_pos.2 (comps_nonempty G _)
  have : (1 : ℝ) ≤ cnt G st i := by unfold cnt; exact_mod_cast this
  linarith

lemma gw_le_one (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (st : PState E) (a : E) : gw G K ρ st a ≤ 1 := by
  unfold gw; split_ifs
  · exact pow_le_one₀ hρ0 hρ1
  · exact zero_le_one

lemma decF_nonneg (hρ0 : 0 ≤ ρ) (h : List ℕ) (x : ℕ) : 0 ≤ decF G K ρ S α h x := by
  unfold decF
  refine mul_nonneg (exp_pos _).le ?_
  rw [stOf_snoc]
  unfold slotStep
  rw [Psi_copies]
  have := sum_nonneg fun s (_ : s ∈ range x) => gw_nonneg (G := G) (K := K) hρ0
    (copies G K (pre G K S h.length (stOf G K S h)) (slotEdge h.length) s) (slotEdge h.length)
  linarith

lemma credF_nonneg (hρ0 : 0 ≤ ρ) (h : List ℕ) (x : ℕ) : 0 ≤ credF G K ρ S α h x := by
  unfold credF
  exact mul_nonneg (mul_nonneg (exp_pos _).le (NNReal.coe_nonneg _)) (gw_nonneg hρ0 _ _)

lemma ofReal_Acc {g : List ℕ → ℕ → ℝ} (hg : ∀ h x, 0 ≤ g h x) (h : List ℕ) :
    ENNReal.ofReal (Acc g h) = AccE (fun h x => ENNReal.ofReal (g h x)) h := by
  induction h using List.reverseRecOn with
  | nil => simp [Acc_nil, AccE_nil]
  | append_singleton h x ih =>
    rw [Acc_snoc, AccE_snoc, ENNReal.ofReal_add (Acc_nonneg hg h) (hg h x), ih]

lemma tauPrev_last (M : ℕ) : tauPrev S ((M + 1) * Fintype.card E) = S.t M := by
  have hn : 0 < Fintype.card E := Fintype.card_pos
  unfold tauPrev tau
  rw [ite_eq_right (Nat.mul_ne_zero (Nat.succ_ne_zero M) hn.ne')]
  have : (M + 1) * Fintype.card E - 1 = M * Fintype.card E + (Fintype.card E - 1) := by
    rw [add_mul, one_mul]; omega
  rw [this, slotBatch_eq _ _ (by omega)]

/-- A history-independent bound on the accumulated credit. -/
lemma acc_cred_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : List ℕ) :
    Acc (credF G K ρ S α) h ≤ ∑ k ∈ range h.length, exp (α * tau S k) *
      (S.mean (slotBatch (E := E) k) (slotEdge k) : ℝ) := by
  rw [acc_eq_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' : (h.take k).length = k := by
    rw [List.length_take]; exact min_eq_left (mem_range.1 hk).le
  simp only [credF, hk']
  have := gw_le_one (G := G) (K := K) hρ0 hρ1 (stOf G K S (h.take k ++ [h.getD k 0]))
    (slotEdge k)
  have h0 : 0 ≤ exp (α * tau S k) * (S.mean (slotBatch (E := E) k) (slotEdge k) : ℝ) := by
    positivity
  nlinarith

/-- **Lemma 9.3, drift form (slot model):** `E[e^{α t_M} Ψ(t_M)] ≤ e^{α t_0} Ψ(0)`. -/
theorem slot_drift (hK : 1 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) [Nonempty V] {M : ℕ}
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε1 : ε ≤ 1) (hα : 0 < α)
    (hαdef : α = (1 - ε) * (G.minCut * (1 - ρ) / 2))
    (ht0 : 0 ≤ S.t 0) (hmono : ∀ i, S.t i ≤ S.t (i + 1))
    (hmesh : ∀ i, S.t (i + 1) - S.t i ≤ δ * S.t (i + 1))
    (hlo : ∀ a i, (1 - δ) * G.cap a * S.t i ≤ cumMean S a (i + 1))
    (hhi : ∀ a i, cumMean S a (i + 1) ≤ G.cap a * S.t i)
    (hε : 2 * δ * (1 + α * S.t M) ≤ ε) :
    Ex (hist (slotLawS S) ((M + 1) * Fintype.card E))
        (fun h => ENNReal.ofReal (exp (α * S.t M) * Psi G K ρ (stOf G K S h))) ≤
      ENNReal.ofReal (exp (α * S.t 0) * Psi G K ρ PState.empty) := by
  set N := (M + 1) * Fintype.card E
  set P := slotLawS (E := E) S
  set c0 := exp (α * S.t 0) * Psi G K ρ PState.empty
  set C := ∑ k ∈ range N, exp (α * tau S k) * (S.mean (slotBatch (E := E) k) (slotEdge k) : ℝ)
  set dec : List ℕ → ℕ → ℝ≥0∞ := fun h x => ENNReal.ofReal (decF G K ρ S α h x)
  set cred : List ℕ → ℕ → ℝ≥0∞ := fun h x => ENNReal.ofReal (credF G K ρ S α h x)
  have key : ∀ h, hist P N h ≠ 0 →
      ENNReal.ofReal (exp (α * S.t M) * Psi G K ρ (stOf G K S h)) + AccE dec h ≤
        ENNReal.ofReal c0 + AccE cred h := by
    intro h hh
    have hlen := hist_length P N h hh
    have hpath := pathwise (G := G) (K := K) S α hρ0 h
    rw [hlen, tauPrev_last] at hpath
    have hcmp := tadv_le_cred S α hK hρ0 hρ1 hδ hε1 hα hαdef ht0 hmono hmesh hlo hhi hε h hlen
    have hA0 : 0 ≤ exp (α * S.t M) * Psi G K ρ (stOf G K S h) :=
      mul_nonneg (exp_pos _).le (Psi_nonneg hρ0 _)
    rw [← ofReal_Acc (decF_nonneg S α hρ0), ← ofReal_Acc (credF_nonneg S α hρ0),
      ← ENNReal.ofReal_add hA0 (Acc_nonneg (decF_nonneg S α hρ0) h),
      ← ENNReal.ofReal_add (mul_nonneg (exp_pos _).le (Psi_nonneg hρ0 _))
        (Acc_nonneg (credF_nonneg S α hρ0) h)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcredB : ∀ h, hist P N h ≠ 0 → AccE cred h ≤ ENNReal.ofReal C := by
    intro h hh
    rw [← ofReal_Acc (credF_nonneg S α hρ0)]
    apply ENNReal.ofReal_le_ofReal
    have := acc_cred_le (G := G) (K := K) S α hρ0 hρ1 h
    rwa [hist_length P N h hh] at this
  have E1 : Ex (hist P N) (fun h => ENNReal.ofReal (exp (α * S.t M) * Psi G K ρ (stOf G K S h)))
      + Ex (hist P N) (AccE dec) ≤ ENNReal.ofReal c0 + Ex (hist P N) (AccE cred) := by
    calc Ex (hist P N) (fun h => ENNReal.ofReal (exp (α * S.t M) * Psi G K ρ (stOf G K S h)))
          + Ex (hist P N) (AccE dec)
        = Ex (hist P N) (fun h => ENNReal.ofReal (exp (α * S.t M) * Psi G K ρ (stOf G K S h)) +
            AccE dec h) := (Ex_add _ _ _).symm
      _ ≤ Ex (hist P N) (fun h => ENNReal.ofReal c0 + AccE cred h) := Ex_mono_support _ key
      _ = ENNReal.ofReal c0 + Ex (hist P N) (AccE cred) := by
          rw [Ex_add, Ex_const]
  have E2 : Ex (hist P N) (AccE cred) ≤ Ex (hist P N) (AccE dec) :=
    Ex_AccE_mono P cred dec (fun h => slot_expect S α hρ0 hρ1 h) N
  have Efin : Ex (hist P N) (AccE dec) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal c0 + ENNReal.ofReal C) (by simp) ?_
    rw [← Ex_const (hist P N) (ENNReal.ofReal c0 + ENNReal.ofReal C)]
    refine Ex_mono_support _ fun h hh => ?_
    exact (le_add_self.trans (key h hh)).trans (add_le_add le_rfl (hcredB h hh))
  exact ENNReal.le_of_add_le_add_right Efin (E1.trans (add_le_add le_rfl E2))

end

end ExactMinCut.Section09

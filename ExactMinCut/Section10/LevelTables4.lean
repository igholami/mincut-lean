import Mathlib
import ExactMinCut.Section09.TieBreak
import ExactMinCut.Section10.LevelTables2
import ExactMinCut.Section10.LevelStopE3

/-!
# Level tables, part 4: the per-batch tree lists of the lumped schedule

The level program (`LevelStopE3.TabInE`) reads, for every batch `b`, the list of initial-tree
edges inserted in batch `b` of the schedule `lumpSL idL Γ Tr τ cap t` (paper's edge-identifier
tie-break). This file identifies those lists with data the machine has already computed:

* `trees_succ_eq`: for a batch `j + 1 ≥ 1`, the tree edges with `τ f ∈ (batchT j, batchT (j+1)]`
  are exactly those with `τ f = batchT (j+1)` (no batch time lies strictly between consecutive
  batch times). Hence `lumpSL_trees_succ`: batch `j + 1`'s list is `idL` of the tree edges whose
  time equals that batch time — empty unless the batch time is a tree time.
* `cls_eq_idL`: in the machine's sorted tree array (`LevelTables2.sortProg_sorted`: position `r`
  holds the edge of rank `r` in the order "earlier time first, ties by index"), the positions with
  a given time, read in position order, list exactly `idL` of the tree edges with that time,
  provided the tree indices are in identifier order. So each tree-group record of the merge
  (`LevelMerge2`) designates a contiguous block of the sorted array that *is* the batch's list.
* `zero_eq_prefix`: batch `0` of `lumpSL` (`zeroTreesL`, all tree edges with time `≤ t` in time
  order, ties by identifier) is the prefix of the sorted array of times `≤ t`.

**Not done here.** The machine pass copying these blocks into the `TO`/`TL` tables and the proof
of `TabInE`'s table fields from it; the slot means (already characterised by
`gridSchedule_mean_cell`) are not re-derived.
-/

namespace ExactMinCut.Section10.LevelTables4

open ExactMinCut.Section09 ExactMinCut.Section09.TieBreak ExactMinCut.Section10.LevelTables2
open Finset

noncomputable section

/-! ### Batch `j + 1`: the tree edges at exactly that time -/

section Batch

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {t₀ : ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
include hΓ hδ ht₀

/-- Between two consecutive batch times there is no tree time. -/
theorem trees_succ_eq (j : ℕ) :
    (Tr.filter fun f => batchT Γ Tr τ t₀ j < τ f ∧ τ f ≤ batchT Γ Tr τ t₀ (j + 1)) =
      Tr.filter fun f => τ f = batchT Γ Tr τ t₀ (j + 1) := by
  ext f
  simp only [mem_filter]
  constructor
  · rintro ⟨hf, h1, h2⟩
    have hT : τ f ∈ Tset Γ Tr τ t₀ :=
      Or.inr ⟨lt_of_le_of_lt (batchT_ge hΓ hδ ht₀ j) h1, Or.inr ⟨f, hf, rfl⟩⟩
    exact ⟨hf, le_antisymm h2 (batchT_nogap hΓ hδ ht₀ j hT h1)⟩
  · rintro ⟨hf, h⟩
    refine ⟨hf, ?_, h.le⟩
    rw [h]; exact batchT_lt hΓ hδ ht₀ j

/-- **Batch `j + 1` of the lumped schedule** lists (by `lst`) the tree edges whose time is that
batch time. -/
theorem lumpSL_trees_succ (lst : Finset E → List E) (cap : E → ℝ) (j : ℕ) :
    (lumpSL lst Γ Tr τ cap t₀).trees (j + 1) =
      lst (Tr.filter fun f => τ f = batchT Γ Tr τ t₀ (j + 1)) := by
  simp only [lumpSL, Nat.succ_ne_zero, ↓reduceIte, gridScheduleL, gridTreesL]
  rw [trees_succ_eq hΓ hδ ht₀ j]

/-- In particular the list is empty when the batch time is not a tree time (a grid batch). -/
theorem lumpSL_trees_succ_nil (lst : Finset E → List E) (hlst : lst ∅ = []) (cap : E → ℝ)
    (j : ℕ) (hno : ∀ f ∈ Tr, τ f ≠ batchT Γ Tr τ t₀ (j + 1)) :
    (lumpSL lst Γ Tr τ cap t₀).trees (j + 1) = [] := by
  rw [lumpSL_trees_succ hΓ hδ ht₀]
  convert hlst
  ext f
  simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
  exact hno f

end Batch

/-! ### A time class of the sorted array is the `idL` list of that class -/

section Class

variable {m : ℕ} {k : ℕ} {d : ℕ → ℝ} {T : ℝ} {idf : ℕ → Fin m} {pos : ℕ → ℕ}

/-- The edges at sorted positions `r < k` whose time `T / d` is `t`, in position order. -/
def cls (k : ℕ) (d : ℕ → ℝ) (T : ℝ) (idf : ℕ → Fin m) (pos : ℕ → ℕ) (t : ℝ) : List (Fin m) :=
  ((List.range k).filter (fun r => decide (T / d (pos r) = t))).map (fun r => idf (pos r))

lemma d_eq_of_time (hT : 0 < T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : T / a = T / b) :
    a = b := by
  rw [div_eq_div_iff ha.ne' hb.ne'] at h
  have : T * (b - a) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hT.ne'
  · linarith

/-- **A time class of the sorted array is the identifier-sorted class.** Assume
* the positions `r < k` hold the index `pos r < k` of rank `r` (as `sortProg_sorted` gives),
* indices are in identifier order (`idf` strictly increasing below `k`),
* `Tr` is the set of edges `idf x`, `x < k`, and `τ (idf x) = T / d x`.
Then the class of time `t`, read in position order, is `idL` of the tree edges of time `t`. -/
theorem cls_eq_idL [Nonempty (Fin m)] (hT : 0 < T) (hd : ∀ x, x < k → 0 < d x)
    (hmono : ∀ x y, x < k → y < k → x < y → idf x < idf y)
    (hpos : ∀ r, r < k → pos r < k ∧ rank d k (pos r) = r)
    {Tr : Finset (Fin m)} (hTr : Tr = (Finset.range k).image idf)
    {τ : Fin m → ℝ} (hτ : ∀ x, x < k → τ (idf x) = T / d x) (t : ℝ) :
    cls k d T idf pos t = idL (Tr.filter fun f => τ f = t) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · -- the class list is strictly increasing
    unfold cls
    rw [List.pairwise_map]
    refine (List.Pairwise.filter _ List.pairwise_lt_range).imp_of_mem ?_
    intro r r' hr hr' hrr
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr hr'
    obtain ⟨hpr, hrk⟩ := hpos r hr.1
    obtain ⟨hpr', hrk'⟩ := hpos r' hr'.1
    have hbef : bef d (pos r) (pos r') := by
      rw [← rank_lt_rank_iff hpr hpr', hrk, hrk']; exact hrr
    have hdeq : d (pos r) = d (pos r') :=
      d_eq_of_time hT (hd _ hpr) (hd _ hpr') (hr.2.trans hr'.2.symm)
    rcases hbef with h | ⟨_, h⟩
    · exact absurd hdeq (ne_of_gt h)
    · exact hmono _ _ hpr hpr' h
  · exact (Finset.sortedLT_sort _).pairwise
  · intro a
    rw [mem_idL, mem_filter, hTr, Finset.mem_image]
    unfold cls
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range]
    constructor
    · rintro ⟨r, ⟨hr, hrt⟩, rfl⟩
      obtain ⟨hpr, _⟩ := hpos r hr
      exact ⟨⟨pos r, hpr, rfl⟩, by rw [hτ _ hpr]; exact hrt⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxt⟩
      have hrx : rank d k x < k := rank_lt hx
      obtain ⟨hp, hrk⟩ := hpos (rank d k x) hrx
      have hpx : pos (rank d k x) = x := rank_inj hp hx hrk
      refine ⟨rank d k x, ⟨hrx, ?_⟩, by rw [hpx]⟩
      rw [hpx, ← hτ x hx]; exact hxt

end Class

/-! ### Grouping a key-monotone list by its keys -/

section Group

variable {α : Type*} (κ : α → ℝ)

/-- If `p` is at most every key, the elements of key `p` form a prefix. -/
lemma split_min {p : ℝ} :
    ∀ l : List α, l.Pairwise (fun a b => κ a ≤ κ b) → (∀ a ∈ l, p ≤ κ a) →
      l = l.filter (fun a => decide (κ a = p)) ++ l.filter (fun a => decide (κ a ≠ p))
  | [], _, _ => rfl
  | a :: l, hl, hp => by
    rw [List.pairwise_cons] at hl
    have hp' : ∀ b ∈ l, p ≤ κ b := fun b hb => hp b (List.mem_cons_of_mem _ hb)
    by_cases ha : κ a = p
    · have ih := split_min l hl.2 hp'
      simp only [List.filter_cons, ha, decide_true, ne_eq, not_true_eq_false, decide_false]
      exact congrArg (a :: ·) ih
    · have hlt : p < κ a := lt_of_le_of_ne (hp a (List.mem_cons_self ..)) (Ne.symm ha)
      have h1 : l.filter (fun b => decide (κ b = p)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have := hl.1 b hb
        simp only [decide_eq_true_eq]; linarith
      have h2 : l.filter (fun b => decide (κ b ≠ p)) = l := by
        rw [List.filter_eq_self]
        intro b hb
        have := hl.1 b hb
        simp only [ne_eq, decide_eq_true_eq]; intro h; linarith
      rw [List.filter_cons_of_neg (by simpa using ha), List.filter_cons_of_pos (by simpa using ha),
        h1, h2, List.nil_append]

/-- **Grouping.** A key-monotone list whose keys all lie in a strictly increasing list `ps` is the
concatenation, over `ps`, of its key classes. -/
theorem group_eq :
    ∀ ps : List ℝ, ps.Pairwise (· < ·) → ∀ l : List α, l.Pairwise (fun a b => κ a ≤ κ b) →
      (∀ a ∈ l, κ a ∈ ps) → l = ps.flatMap (fun p => l.filter (fun a => decide (κ a = p)))
  | [], _, l, _, hk => by
    cases l with
    | nil => rfl
    | cons a l => exact absurd (hk a (List.mem_cons_self ..)) (List.not_mem_nil)
  | p :: ps, hps, l, hl, hk => by
    rw [List.pairwise_cons] at hps
    have hmin : ∀ a ∈ l, p ≤ κ a := by
      intro a ha
      rcases List.mem_cons.1 (hk a ha) with h | h
      · exact h.ge
      · exact (hps.1 _ h).le
    set l' := l.filter (fun a => decide (κ a ≠ p))
    have hl' : l'.Pairwise (fun a b => κ a ≤ κ b) := hl.filter _
    have hk' : ∀ a ∈ l', κ a ∈ ps := by
      intro a ha
      simp only [l', List.mem_filter, ne_eq, decide_eq_true_eq] at ha
      rcases List.mem_cons.1 (hk a ha.1) with h | h
      · exact absurd h ha.2
      · exact h
    have ih := group_eq ps hps.2 l' hl' hk'
    have hfilt : ∀ q ∈ ps, l'.filter (fun a => decide (κ a = q)) =
        l.filter (fun a => decide (κ a = q)) := by
      intro q hq
      simp only [l', List.filter_filter]
      congr 1
      funext a
      have hpq : p ≠ q := (hps.1 q hq).ne
      by_cases h : κ a = q
      · simp [h, Ne.symm hpq]
      · simp [h]
    rw [List.flatMap_cons, ← List.flatMap_congr hfilt, ← ih]
    exact split_min κ l hl hmin

end Group

/-! ### Batch `0`: the prefix of the sorted array up to time `t` -/

section Zero

variable {m : ℕ} [Nonempty (Fin m)] {k : ℕ} {d : ℕ → ℝ} {T : ℝ} {idf : ℕ → Fin m}
  {pos : ℕ → ℕ}

/-- The sorted array's prefix of times `≤ t`, in position order. -/
def pre (k : ℕ) (d : ℕ → ℝ) (T : ℝ) (idf : ℕ → Fin m) (pos : ℕ → ℕ) (t : ℝ) : List (Fin m) :=
  ((List.range k).filter (fun r => decide (T / d (pos r) ≤ t))).map (fun r => idf (pos r))

/-- **Batch `0` of the lumped schedule is the sorted array's prefix up to `t`.** Under the
hypotheses of `cls_eq_idL`, `zeroTreesL idL` (tree edges of time `≤ t`, in time order, ties by
identifier) equals the positions of time `≤ t` read in position order. -/
theorem zero_eq_prefix (hT : 0 < T) (hd : ∀ x, x < k → 0 < d x)
    (hmono : ∀ x y, x < k → y < k → x < y → idf x < idf y)
    (hpos : ∀ r, r < k → pos r < k ∧ rank d k (pos r) = r)
    {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} (hTr : Tr = (Finset.range k).image idf)
    {τ : Fin m → ℝ} (hτ : ∀ x, x < k → τ (idf x) = T / d x) (t : ℝ) :
    zeroTreesL idL Γ Tr τ t = pre k d T idf pos t := by
  have htimes : AllCells.times Γ Tr τ (fun _ => 0) t = (Tr.filter fun f => τ f ≤ t).image τ := by
    have hocc : AllCells.occSet Γ (fun _ => 0) t = ∅ := by
      ext p; simp [AllCells.occSet]
    have hfin : (AllCells.occSet Γ (fun _ : Fin m × ℝ => (0 : ℕ)) t).Finite := by
      rw [hocc]; exact Set.finite_empty
    unfold AllCells.times
    simp only [hfin, ↓reduceDIte]
    have : hfin.toFinset = ∅ := by
      ext p; simp [hocc]
    rw [this, Finset.union_empty]
  -- the prefix, grouped by time
  set P := pre k d T idf pos t
  have hPmono : P.Pairwise (fun a b => τ a ≤ τ b) := by
    simp only [P, pre]
    rw [List.pairwise_map]
    refine (List.Pairwise.filter _ List.pairwise_lt_range).imp_of_mem ?_
    intro r r' hr hr' hrr
    simp only [List.mem_filter, List.mem_range] at hr hr'
    obtain ⟨hpr, hrk⟩ := hpos r hr.1
    obtain ⟨hpr', hrk'⟩ := hpos r' hr'.1
    have hbef : bef d (pos r) (pos r') := by
      rw [← rank_lt_rank_iff hpr hpr', hrk, hrk']; exact hrr
    rw [hτ _ hpr, hτ _ hpr']
    have hle : d (pos r') ≤ d (pos r) := by
      rcases hbef with h | ⟨h, _⟩
      · exact h.le
      · exact h.ge
    exact div_le_div_of_nonneg_left hT.le (hd _ hpr') hle
  set S := (Tr.filter fun f => τ f ≤ t).image τ
  have hkeys : ∀ a ∈ P, τ a ∈ S.sort := by
    intro a ha
    simp only [P, pre, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
    obtain ⟨r, ⟨hr, hrt⟩, rfl⟩ := ha
    obtain ⟨hpr, _⟩ := hpos r hr
    rw [Finset.mem_sort, Finset.mem_image]
    refine ⟨idf (pos r), ?_, rfl⟩
    rw [mem_filter, hTr, Finset.mem_image]
    exact ⟨⟨pos r, Finset.mem_range.2 hpr, rfl⟩, by rw [hτ _ hpr]; exact hrt⟩
  have hgroup := group_eq τ S.sort (Finset.sortedLT_sort S).pairwise P hPmono hkeys
  unfold zeroTreesL
  rw [htimes, hgroup]
  refine List.flatMap_congr (fun p hp => ?_)
  rw [Finset.mem_sort, Finset.mem_image] at hp
  obtain ⟨f, hf, rfl⟩ := hp
  have hft : τ f ≤ t := (mem_filter.1 hf).2
  rw [← cls_eq_idL hT hd hmono hpos hTr hτ (τ f)]
  simp only [P, pre, cls, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro r hr
  simp only [Function.comp_apply]
  obtain ⟨hpr, _⟩ := hpos (r) (List.mem_range.1 hr)
  rw [hτ _ hpr]
  by_cases h : T / d (pos r) = τ f
  · simp [h, hft]
  · simp [h]

end Zero

end

end ExactMinCut.Section10.LevelTables4

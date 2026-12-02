import Mathlib
import ExactMinCut.Section09.SlotCoupling

/-!
# Coupling the algorithm's event list with the slot model (closing the gaps of `SlotCoupling`)

Paper reference: §8.2 ("process the occurrences in increasing time; at equal times initial-tree
representatives come first, then ordinary occurrences by original-edge identifier and copy"),
§9.1 ("Expand each physical grid point into consecutive blocks in the algorithm's original-edge
order. … Insert initial-tree representatives before these blocks. … the potential grid points
accumulating at zero cause no problem").

**(a) The sorted event list is `evsOf`.** Every event of a slot history carries a key
`(batch, flag, id, copy)`: an initial-tree insertion of `e` in batch `b` has key `(b, 0, id e, 0)`,
the `c`-th copy of the ordinary occurrence of slot `k` has key `(k / |E|, 1, k % |E|, c)`
(`id e` is the index of `e` in the fixed enumeration `Fintype.equivFin E`, which is also the slot
order). `kOf h` is the keyed event list of a history; it is strictly sorted by the lexicographic key
order (`kOf_pairwise`), hence it is the **only** strictly key-sorted arrangement of its events
(`sorted_eq_kOf`). Its events give the same process states as `evsOf h`
(`run_kOf`; the only difference is the order of tree insertions inside a batch, and tree insertions
commute: `runEvents_trees`). Hence:

* `sorted_run_eq`: any list of keyed events that is a permutation of `kOf h` and is strictly sorted
  by key — in particular the list the algorithm processes — runs to the same state as `evsOf h`;
* `sorted_run_eq_time`: the same with the first key component replaced by the physical batch time
  `S.t b` (for a strictly increasing schedule, e.g. `batchT_strictMono`).

**(b) The joint law and `P_alg ≤ P_slot + ∑_a c_a t₀`.** The algorithm's randomness is modelled as
`NL` independent Poisson counts for the cells ending at or before `t₀` (`lowMean k`, the cell's
mean), followed by the slot counts of batches `1, 2, …` (`algQ`). The events at times `≤ t₀` are
`lowEvs` of the low counts; the only assumption on them (`hlowZ`) is that when every low count is
zero they are exactly the batch-0 tree insertions (in any order). The algorithm's state at the end
of batch `j` is `algSt g j`, the slot model's is `slotSt h j`. For every `[0,1]`-valued functional
`F` of the sequence of batch-boundary states (e.g. the indicator of any event depending only on
them):

* `coupling_le`: `E_alg[F] ≤ E_slot[F] + ∑_a mean₀(a)`, provided the low cells' total mean is at most
  the lumped batch-0 mean (`hlow`);
* `coupling_grid`: for the grid schedule, `E_alg[F] ≤ E_slot[F] + ∑_a c_a t₀`.

The proof factorises both laws at the low/tail boundary (`Ex_histQ_append`), computes the
probability that all low (resp. batch-0) counts vanish (`Ex_histQ_allzero`), and uses that on this
event the two processes have the same batch-boundary states (`algSt_eq_slotSt`).
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

variable (G : Multigraph V E) (K : ℕ) (S : Schedule E)

/-! ### Tree insertions commute -/

omit [Fintype E] [Nonempty E] in
/-- A block of tree insertions adds its edges to the tree set. -/
lemma runEvents_trees (st : PState E) (l : List E) :
    runEvents G K st (l.map Event.tree) = { st with tree := st.tree ∪ l.toFinset } := by
  induction l generalizing st with
  | nil => cases st; simp [runEvents]
  | cons e l ih =>
    have h1 : runEvents G K st ((e :: l).map Event.tree) =
        runEvents G K (step G K st (.tree e)) (l.map Event.tree) := rfl
    rw [h1, ih]
    cases st
    simp [step, Finset.insert_union, Finset.union_insert]

omit [Fintype E] [Nonempty E] in
lemma runEvents_trees_congr (st : PState E) {l₁ l₂ : List E} (h : l₁.toFinset = l₂.toFinset) :
    runEvents G K st (l₁.map Event.tree) = runEvents G K st (l₂.map Event.tree) := by
  rw [runEvents_trees, runEvents_trees, h]

/-! ### (a) Keys and the sorted event list -/

/-- Event keys `(batch, flag, id, copy)`. -/
abbrev Key := ℕ × ℕ × ℕ × ℕ

/-- The lexicographic order on keys. -/
def keyLt (a b : Key) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧
    (a.2.2.1 < b.2.2.1 ∨ (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

lemma keyLt_asymm {a b : Key} (h : keyLt a b) (h' : keyLt b a) : False := by
  unfold keyLt at h h'; omega

/-- Keyed events ordered by key. -/
def KR (x y : Key × Event E) : Prop := keyLt x.1 y.1

/-- The initial-tree insertions of batch `b`, in identifier order. -/
def treesK (b : ℕ) : List (Key × Event E) :=
  ((List.finRange (Fintype.card E)).filter (fun i => (Fintype.equivFin E).symm i ∈ S.trees b)).map
    fun i => ((b, 0, i.val, 0), Event.tree ((Fintype.equivFin E).symm i))

/-- The copies of slot `k`. -/
def occK (k x : ℕ) : List (Key × Event E) :=
  (List.range x).map fun c =>
    ((slotBatch (E := E) k, 1, k % Fintype.card E, c), Event.occ (slotEdge k))

/-- The keyed events of slot `k` with outcome `x`. -/
def keyedSlot (k x : ℕ) : List (Key × Event E) :=
  (if k % Fintype.card E = 0 then treesK S (slotBatch (E := E) k) else []) ++ occK k x

/-- The keyed event list of a history. -/
def kOf (h : List ℕ) : List (Key × Event E) :=
  (h.foldl (fun (s : ℕ × List (Key × Event E)) x => (s.1 + 1, s.2 ++ keyedSlot S s.1 x))
    (0, [])).2

lemma kOf_fst (h : List ℕ) :
    (h.foldl (fun (s : ℕ × List (Key × Event E)) x => (s.1 + 1, s.2 ++ keyedSlot S s.1 x))
      (0, [])).1 = h.length := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih => rw [List.foldl_append]; simp [ih]

lemma kOf_snoc (h : List ℕ) (x : ℕ) : kOf S (h ++ [x]) = kOf S h ++ keyedSlot S h.length x := by
  unfold kOf; rw [List.foldl_append]; simp [kOf_fst]

/-- Keys of events placed before slot `k`. -/
def Below (k : ℕ) (κ : Key) : Prop :=
  (κ.2.1 = 0 ∧ κ.1 * Fintype.card E < k) ∨
    (κ.2.1 = 1 ∧ κ.2.2.1 < Fintype.card E ∧ κ.1 * Fintype.card E + κ.2.2.1 < k)

omit [Fintype E] [DecidableEq E] [Nonempty E] in
lemma arith_lt {n b i q r : ℕ} (hr : r < n) (h : b * n + i < q * n + r) :
    b < q ∨ (b = q ∧ i < r) := by
  by_contra hc
  push Not at hc
  rcases lt_or_eq_of_le hc.1 with hqb | hqb
  · have : (q + 1) * n ≤ b * n := Nat.mul_le_mul_right _ hqb
    nlinarith
  · have := hc.2 hqb.symm
    subst hqb
    omega

lemma keyedSlot_mem {k x : ℕ} {y : Key × Event E} (hy : y ∈ keyedSlot S k x) :
    (k % Fintype.card E = 0 ∧ y.1.1 = slotBatch (E := E) k ∧ y.1.2.1 = 0) ∨
      (y.1.1 = slotBatch (E := E) k ∧ y.1.2.1 = 1 ∧ y.1.2.2.1 = k % Fintype.card E) := by
  unfold keyedSlot at hy
  rcases List.mem_append.1 hy with hy | hy
  · split_ifs at hy with hk
    · unfold treesK at hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact Or.inl ⟨hk, rfl, rfl⟩
    · simp at hy
  · unfold occK at hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    exact Or.inr ⟨rfl, rfl, rfl⟩

lemma below_lt {k x : ℕ} {κ : Key} (hκ : Below (E := E) k κ) {y : Key × Event E}
    (hy : y ∈ keyedSlot S k x) : keyLt κ y.1 := by
  have hn : 0 < Fintype.card E := Fintype.card_pos
  have hdm : slotBatch (E := E) k * Fintype.card E + k % Fintype.card E = k := by
    unfold slotBatch; rw [Nat.mul_comm]; exact Nat.div_add_mod k _
  have hr : k % Fintype.card E < Fintype.card E := Nat.mod_lt _ hn
  unfold keyLt
  unfold Below at hκ
  rcases keyedSlot_mem S hy with ⟨hk, h1, h2⟩ | ⟨h1, h2, h3⟩
  · rcases hκ with ⟨hf, hb⟩ | ⟨hf, hi, hb⟩
    · have := arith_lt (b := κ.1) (q := slotBatch (E := E) k) (i := 0) hr (by omega)
      omega
    · have := arith_lt (b := κ.1) (q := slotBatch (E := E) k) (i := κ.2.2.1) hr (by omega)
      omega
  · rcases hκ with ⟨hf, hb⟩ | ⟨hf, hi, hb⟩
    · have := arith_lt (b := κ.1) (q := slotBatch (E := E) k) (i := 0) hr (by omega)
      omega
    · have := arith_lt (b := κ.1) (q := slotBatch (E := E) k) (i := κ.2.2.1) hr (by omega)
      omega

lemma keyedSlot_below {k x : ℕ} {y : Key × Event E} (hy : y ∈ keyedSlot S k x) :
    Below (E := E) (k + 1) y.1 := by
  have hn : 0 < Fintype.card E := Fintype.card_pos
  have hdm : slotBatch (E := E) k * Fintype.card E + k % Fintype.card E = k := by
    unfold slotBatch; rw [Nat.mul_comm]; exact Nat.div_add_mod k _
  have hr : k % Fintype.card E < Fintype.card E := Nat.mod_lt _ hn
  unfold Below
  rcases keyedSlot_mem S hy with ⟨hk, h1, h2⟩ | ⟨h1, h2, h3⟩
  · left; rw [h1]; exact ⟨h2, by omega⟩
  · right; rw [h1, h3]; exact ⟨h2, hr, by omega⟩

omit [DecidableEq E] in
lemma below_mono {k k' : ℕ} (hk : k ≤ k') {κ : Key} (h : Below (E := E) k κ) :
    Below (E := E) k' κ := by
  unfold Below at *; omega

lemma keyedSlot_pairwise (k x : ℕ) : (keyedSlot S k x).Pairwise KR := by
  unfold keyedSlot
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · unfold treesK
      rw [List.pairwise_map]
      refine ((List.pairwise_lt_finRange _).filter _).imp ?_
      intro i j hij
      have : i.val < j.val := hij
      dsimp only [KR, keyLt]
      omega
    · exact List.Pairwise.nil
  · unfold occK
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp ?_
    intro c c' hc
    dsimp only [KR, keyLt]
    omega
  · intro a ha b hb
    split_ifs at ha
    · unfold treesK at ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      unfold occK at hb
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      dsimp only [KR, keyLt]; omega
    · simp at ha

/-- **The keyed list is strictly sorted**, and all its keys lie before the next slot. -/
theorem kOf_pairwise (h : List ℕ) :
    (kOf S h).Pairwise KR ∧ ∀ y ∈ kOf S h, Below (E := E) h.length y.1 := by
  induction h using List.reverseRecOn with
  | nil => simp [kOf]
  | append_singleton h x ih =>
    obtain ⟨hp, hb⟩ := ih
    rw [kOf_snoc, List.length_append, List.length_singleton]
    refine ⟨List.pairwise_append.2 ⟨hp, keyedSlot_pairwise S _ x, ?_⟩, ?_⟩
    · intro a ha b hb'
      exact below_lt S (hb a ha) hb'
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact below_mono (Nat.le_succ _) (hb y hy)
      · exact keyedSlot_below S hy

/-- **Uniqueness of the sorted arrangement.** -/
theorem sorted_eq_kOf (h : List ℕ) {L : List (Key × Event E)} (hperm : L.Perm (kOf S h))
    (hsort : L.Pairwise KR) : L = kOf S h :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => (keyLt_asymm hab hba).elim) hsort
    (kOf_pairwise S h).1 hperm

lemma treesK_snd (b : ℕ) : ∃ l : List E, (treesK S b).map Prod.snd = l.map Event.tree ∧
    l.toFinset = (S.trees b).toFinset := by
  refine ⟨((List.finRange (Fintype.card E)).filter
    (fun i => (Fintype.equivFin E).symm i ∈ S.trees b)).map (Fintype.equivFin E).symm, ?_, ?_⟩
  · simp [treesK, Function.comp_def]
  · ext e
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro he; exact ⟨Fintype.equivFin E e, by simpa using he, by simp⟩

lemma occK_snd (k x : ℕ) :
    (occK (E := E) k x).map Prod.snd = List.replicate x (Event.occ (slotEdge k)) := by
  simp [occK, Function.comp_def, List.map_const']

/-- **The keyed list runs like `evsOf`.** -/
theorem run_kOf (st : PState E) (h : List ℕ) :
    runEvents G K st ((kOf S h).map Prod.snd) = runEvents G K st (evsOf S h) := by
  induction h using List.reverseRecOn generalizing st with
  | nil => rfl
  | append_singleton h x ih =>
    rw [kOf_snoc, evsOf_snoc, List.map_append, runEvents_append, runEvents_append, ih]
    unfold keyedSlot slotEvents
    rw [List.map_append, runEvents_append, runEvents_append, occK_snd]
    congr 1
    split_ifs
    · obtain ⟨l, hl, hlf⟩ := treesK_snd S (slotBatch (E := E) h.length)
      rw [hl]
      exact runEvents_trees_congr G K _ hlf
    · rfl

/-- **(a) The algorithm's sorted list.** Any arrangement of the keyed events of a history that is
strictly sorted by key (time batch, trees before occurrences, identifier, copy) runs to the same
state as the slot model's event list. -/
theorem sorted_run_eq (st : PState E) (h : List ℕ) {L : List (Key × Event E)}
    (hperm : L.Perm (kOf S h)) (hsort : L.Pairwise KR) :
    runEvents G K st (L.map Prod.snd) = runEvents G K st (evsOf S h) := by
  rw [sorted_eq_kOf S h hperm hsort, run_kOf]

/-- Keys with the batch replaced by its physical time. -/
def timeKey (t : ℕ → ℝ) (κ : Key) : ℝ × ℕ × ℕ × ℕ := (t κ.1, κ.2)

/-- The lexicographic order on timed keys. -/
def keyLtR (a b : ℝ × ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧
    (a.2.2.1 < b.2.2.1 ∨ (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

lemma keyLtR_iff {t : ℕ → ℝ} (ht : StrictMono t) (a b : Key) :
    keyLtR (timeKey t a) (timeKey t b) ↔ keyLt a b := by
  unfold keyLtR keyLt timeKey
  simp only [ht.lt_iff_lt, ht.injective.eq_iff]

/-- **(a), physical times.** For a strictly increasing schedule (e.g. the grid schedule, by
`batchT_strictMono`), sorting by (physical time, trees first, identifier, copy) gives a list that
runs to the same state as `evsOf`. -/
theorem sorted_run_eq_time (st : PState E) (h : List ℕ) (ht : StrictMono S.t)
    {L : List (Key × Event E)} (hperm : L.Perm (kOf S h))
    (hsort : L.Pairwise fun x y => keyLtR (timeKey S.t x.1) (timeKey S.t y.1)) :
    runEvents G K st (L.map Prod.snd) = runEvents G K st (evsOf S h) :=
  sorted_run_eq G K S st h hperm (hsort.imp fun hxy => (keyLtR_iff ht _ _).1 hxy)

/-! ### (b) The joint law -/

lemma Ex_congr_supp {α : Type*} (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, μ a ≠ 0 → f a = g a) :
    Ex μ f = Ex μ g := by
  unfold Ex
  refine tsum_congr fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [h a ha]

lemma Ex_add' {α : Type*} (μ : PMF α) (f g : α → ℝ≥0∞) :
    Ex μ (fun a => f a + g a) = Ex μ f + Ex μ g := by
  unfold Ex; simp only [mul_add]; exact ENNReal.tsum_add

/-- The history law of independent draws whose law depends on the position. -/
def histQ (Q : ℕ → PMF ℕ) (n : ℕ) : PMF (List ℕ) := hist (fun h => Q h.length) n

lemma Ex_histQ_succ (Q : ℕ → PMF ℕ) (n : ℕ) (f : List ℕ → ℝ≥0∞) :
    Ex (histQ Q (n + 1)) f =
      Ex (histQ Q n) (fun h => Ex (Q h.length) (fun x => f (h ++ [x]))) := by
  unfold histQ
  rw [hist, Ex_bind]
  simp only [Ex_map]
  rfl

/-- **Factorisation at a position.** The first `m` draws and the remaining `n` draws are
independent. -/
lemma Ex_histQ_append (Q : ℕ → PMF ℕ) (m n : ℕ) (f : List ℕ → ℝ≥0∞) :
    Ex (histQ Q (m + n)) f =
      Ex (histQ Q m) (fun h0 => Ex (histQ (fun i => Q (m + i)) n) (fun t => f (h0 ++ t))) := by
  induction n generalizing f with
  | zero =>
    refine Ex_congr_supp _ fun h0 _ => ?_
    simp [histQ, hist, Ex_pure]
  | succ n ih =>
    rw [← Nat.add_assoc, Ex_histQ_succ, ih]
    refine Ex_congr_supp _ fun h0 hh0 => ?_
    have hl : h0.length = m := hist_length (fun h => Q h.length) m h0 hh0
    rw [Ex_histQ_succ]
    refine Ex_congr_supp _ fun t ht => ?_
    have htl : t.length = n := hist_length (fun h => Q (m + h.length)) n t ht
    rw [List.length_append, hl]
    simp only [List.append_assoc]

/-- All outcomes vanish. -/
def AllZero (h : List ℕ) : Prop := ∀ x ∈ h, x = 0

lemma Ex_indicator_zero (μ : PMF ℕ) : Ex μ (fun x => if x = 0 then 1 else 0) = μ 0 := by
  unfold Ex
  rw [tsum_eq_single 0]
  · simp
  · intro b hb; simp [hb]

/-- **Probability that all draws vanish.** -/
lemma Ex_histQ_allzero (Q : ℕ → PMF ℕ) (m : ℕ) :
    Ex (histQ Q m) (fun h => if AllZero h then 1 else 0) = ∏ k ∈ range m, Q k 0 := by
  induction m with
  | zero => simp [histQ, hist, Ex_pure, AllZero]
  | succ m ih =>
    rw [Ex_histQ_succ, prod_range_succ, ← ih, mul_comm, ← Ex_const_mul]
    refine Ex_congr_supp _ fun h hh => ?_
    have hl : h.length = m := hist_length (fun h => Q h.length) m h hh
    rw [hl]
    have e : ∀ x, AllZero (h ++ [x]) ↔ AllZero h ∧ x = 0 := fun x => by
      simp [AllZero, or_imp, forall_and]
    have hx : ∀ x, (if AllZero (h ++ [x]) then (1 : ℝ≥0∞) else 0) =
        (if AllZero h then 1 else 0) * (if x = 0 then 1 else 0) := fun x => by
      by_cases h1 : AllZero h <;> by_cases h2 : x = 0 <;> simp [e, h1, h2]
    simp only [hx]
    rw [Ex_const_mul, Ex_indicator_zero, mul_comm]

lemma pois_zero (m : ℝ≥0) : poisPMF m 0 = ENNReal.ofReal (exp (-(m : ℝ))) := by
  rw [poisPMF_apply]; simp [pp]

lemma prod_ofReal_exp (f : ℕ → ℝ) (m : ℕ) :
    ∏ k ∈ range m, ENNReal.ofReal (exp (-f k)) = ENNReal.ofReal (exp (-∑ k ∈ range m, f k)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

/-- The ENNReal bookkeeping of the coupling. -/
lemma coupling_alg {A B T z nz z0 nz0 c : ℝ≥0∞} (hA : A ≤ T * z + nz) (hB : T * z0 ≤ B)
    (h1 : z + nz = 1) (h0 : z0 + nz0 = 1) (hz : z0 ≤ z) (hT : T ≤ 1) (hc : nz0 ≤ c) :
    A ≤ B + c := by
  obtain ⟨d, rfl⟩ := exists_add_of_le hz
  have hz0 : z0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h0 ▸ le_self_add)
  have hd : d + nz = nz0 := (ENNReal.add_right_inj hz0).1 (by rw [← add_assoc, h1, h0])
  have hTd : T * d ≤ d := mul_le_of_le_one_left (by simp) hT
  calc A ≤ T * (z0 + d) + nz := hA
    _ = T * z0 + (T * d + nz) := by ring
    _ ≤ B + (d + nz) := by gcongr
    _ = B + nz0 := by rw [hd]
    _ ≤ B + c := by gcongr

/-- The slot draws by position. -/
def slotQ (k : ℕ) : PMF ℕ := poisPMF (S.mean (slotBatch (E := E) k) (slotEdge k))

lemma sum_slot0 : ∑ k ∈ range (Fintype.card E), (S.mean (slotBatch (E := E) k) (slotEdge k) : ℝ) =
    ∑ a, (S.mean 0 a : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => (S.mean (slotBatch (E := E) k) (slotEdge k) : ℝ))]
  rw [← Equiv.sum_comp (Fintype.equivFin E).symm (fun a => (S.mean 0 a : ℝ))]
  refine sum_congr rfl fun i _ => ?_
  have h1 := slotBatch_eq (E := E) 0 i i.isLt
  have h2 := slotEdge_eq (E := E) 0 i i.isLt
  simp only [zero_mul, zero_add] at h1 h2
  rw [h1, h2]

variable (NL : ℕ) (lowMean : ℕ → ℝ≥0)

/-- **The algorithm's draws:** `NL` independent Poisson counts of the cells ending at or before
`t₀` (means `lowMean`), then the slot counts of batches `1, 2, …`. -/
def algQ (k : ℕ) : PMF ℕ :=
  if k < NL then poisPMF (lowMean k) else slotQ S (k - NL + Fintype.card E)

/-- The events of slots `k₀, k₀ + 1, …` with outcomes `t`. -/
def evsFrom (k₀ : ℕ) (t : List ℕ) : List (Event E) :=
  (t.foldl (fun (s : ℕ × List (Event E)) x => (s.1 + 1, s.2 ++ slotEvents S s.1 x)) (k₀, [])).2

lemma foldl_slotEvents (t : List ℕ) (k : ℕ) (l : List (Event E)) :
    t.foldl (fun (s : ℕ × List (Event E)) x => (s.1 + 1, s.2 ++ slotEvents S s.1 x)) (k, l) =
      (k + t.length, l ++ evsFrom S k t) := by
  induction t generalizing k l with
  | nil => simp [evsFrom]
  | cons x t ih =>
    simp only [evsFrom, List.foldl_cons, List.nil_append, List.length_cons]
    rw [ih (k + 1) (l ++ slotEvents S k x), ih (k + 1) (slotEvents S k x)]
    simp only [List.append_assoc, Prod.mk.injEq, and_true]
    omega

lemma evsOf_append (h0 t : List ℕ) :
    evsOf S (h0 ++ t) = evsOf S h0 ++ evsFrom S h0.length t := by
  unfold evsOf
  rw [List.foldl_append]
  have : h0.foldl (fun (s : ℕ × List (Event E)) x => (s.1 + 1, s.2 ++ slotEvents S s.1 x))
      (0, []) = (h0.length, evsOf S h0) := Prod.ext (evsOf_fst S h0) rfl
  rw [this, foldl_slotEvents]

lemma evsOf_replicate_zero : ∀ m, m < Fintype.card E →
    evsOf S (List.replicate (m + 1) 0) = (S.trees 0).map Event.tree
  | 0, _ => by
    rw [show List.replicate 1 0 = [] ++ [0] from rfl, evsOf_snoc]
    simp [evsOf, slotEvents, slotBatch]
  | m + 1, hm => by
    rw [List.replicate_succ', evsOf_snoc, evsOf_replicate_zero m (by omega)]
    have : (m + 1) % Fintype.card E ≠ 0 := by rw [Nat.mod_eq_of_lt hm]; omega
    simp [slotEvents, this]

/-- The slot model's state at the end of batch `j`. -/
def slotSt (h : List ℕ) (j : ℕ) : PState E := stOf G K S (h.take ((j + 1) * Fintype.card E))

variable (lowEvs : List ℕ → List (Event E))

/-- The algorithm's state at the end of batch `j`: the events at times `≤ t₀` (`lowEvs` of the low
counts), then the slots of batches `1, …, j`. -/
def algSt (g : List ℕ) (j : ℕ) : PState E :=
  runEvents G K PState.empty
    (lowEvs (g.take NL) ++ evsFrom S (Fintype.card E) ((g.drop NL).take (j * Fintype.card E)))

/-- **Identical batch-boundary states when the low cells are empty.** -/
theorem algSt_eq_slotSt (hlowZ : ∀ l : List ℕ, l.length = NL → AllZero l →
      ∃ tl : List E, lowEvs l = tl.map Event.tree ∧ tl.toFinset = (S.trees 0).toFinset)
    (l t : List ℕ) (hl : l.length = NL) (hZ : AllZero l) (j : ℕ) :
    algSt G K S NL lowEvs (l ++ t) j =
      slotSt G K S (List.replicate (Fintype.card E) 0 ++ t) j := by
  have hn : 0 < Fintype.card E := Fintype.card_pos
  unfold algSt slotSt
  have hsub : (j + 1) * Fintype.card E - Fintype.card E = j * Fintype.card E := by
    rw [Nat.succ_mul, Nat.add_sub_cancel]
  rw [List.take_left' hl, List.drop_left' hl, stOf_eq_run,
    List.take_append (l₁ := List.replicate (Fintype.card E) 0),
    List.take_of_length_le (l := List.replicate (Fintype.card E) 0)
      (by simp only [List.length_replicate]; nlinarith),
    List.length_replicate, hsub, evsOf_append, List.length_replicate,
    runEvents_append, runEvents_append]
  congr 1
  obtain ⟨tl, htl, htf⟩ := hlowZ l hl hZ
  have hr := evsOf_replicate_zero S (Fintype.card E - 1) (by omega)
  rw [Nat.sub_add_cancel hn] at hr
  rw [htl, hr]
  exact runEvents_trees_congr G K _ htf

/-- `P[all draws vanish]`. -/
def zOf (μ : PMF (List ℕ)) : ℝ≥0∞ := Ex μ (fun l => if AllZero l then 1 else 0)

/-- `P[some draw is nonzero]`. -/
def nzOf (μ : PMF (List ℕ)) : ℝ≥0∞ := Ex μ (fun l => if AllZero l then 0 else 1)

lemma zOf_add (μ : PMF (List ℕ)) : zOf μ + nzOf μ = 1 := by
  unfold zOf nzOf
  rw [← Ex_add']
  rw [show (fun l => (if AllZero l then (1 : ℝ≥0∞) else 0) + if AllZero l then 0 else 1) =
    fun _ => 1 from funext fun l => by split_ifs <;> simp]
  exact Ex_const _ 1

/-- **(b) The coupling inequality.** Let the low cells' total mean be at most the lumped batch-0
mean, and let the events at times `≤ t₀` be exactly the batch-0 tree insertions whenever the low
counts vanish. Then for every functional `F ∈ [0,1]` of the batch-boundary states,
`E_alg[F] ≤ E_slot[F] + ∑_a mean₀(a)`. -/
theorem coupling_le (hlowZ : ∀ l : List ℕ, l.length = NL → AllZero l →
      ∃ tl : List E, lowEvs l = tl.map Event.tree ∧ tl.toFinset = (S.trees 0).toFinset)
    (hlow : ∑ k ∈ range NL, (lowMean k : ℝ) ≤ ∑ a, (S.mean 0 a : ℝ))
    (nT : ℕ) (F : (ℕ → PState E) → ℝ≥0∞) (hF : ∀ s, F s ≤ 1) :
    Ex (histQ (algQ S NL lowMean) (NL + nT)) (fun g => F (algSt G K S NL lowEvs g)) ≤
      Ex (hist (slotLawS S) (Fintype.card E + nT)) (fun h => F (slotSt G K S h)) +
        ENNReal.ofReal (∑ a, (S.mean 0 a : ℝ)) := by
  have hF1 : ∀ μ : PMF (List ℕ), ∀ φ : List ℕ → (ℕ → PState E), Ex μ (fun t => F (φ t)) ≤ 1 :=
    fun μ φ => (Ex_mono _ fun _ => hF _).trans (le_of_eq (Ex_const _ 1))
  refine coupling_alg (T := Ex (histQ (fun i => slotQ S (Fintype.card E + i)) nT)
      (fun t => F (slotSt G K S (List.replicate (Fintype.card E) 0 ++ t))))
    (z := zOf (histQ (algQ S NL lowMean) NL)) (nz := nzOf (histQ (algQ S NL lowMean) NL))
    (z0 := zOf (histQ (slotQ S) (Fintype.card E)))
    (nz0 := nzOf (histQ (slotQ S) (Fintype.card E))) ?_ ?_ (zOf_add _) (zOf_add _) ?_ (hF1 _ _) ?_
  · -- the algorithm
    rw [Ex_histQ_append]
    have hshift : (fun i => algQ S NL lowMean (NL + i)) =
        fun i => slotQ S (Fintype.card E + i) := by
      funext i
      unfold algQ
      split_ifs with h
      · omega
      · congr 1; omega
    rw [hshift]
    unfold zOf nzOf
    rw [← Ex_const_mul, ← Ex_add']
    refine Ex_mono_support _ fun l hl => ?_
    have hlen : l.length = NL := hist_length _ NL l hl
    by_cases hZ : AllZero l
    · simp only [hZ, ite_true, mul_one, add_zero]
      have key : ∀ t, algSt G K S NL lowEvs (l ++ t) =
          slotSt G K S (List.replicate (Fintype.card E) 0 ++ t) :=
        fun t => funext fun j => algSt_eq_slotSt G K S NL lowEvs hlowZ l t hlen hZ j
      simp only [key]
      exact le_rfl
    · simp only [hZ, ite_false, mul_zero, zero_add]
      exact hF1 _ _
  · -- the slot model
    change _ ≤ Ex (histQ (slotQ S) (Fintype.card E + nT)) _
    rw [Ex_histQ_append]
    unfold zOf
    rw [← Ex_const_mul]
    refine Ex_mono_support _ fun h0 hh0 => ?_
    have hlen : h0.length = Fintype.card E := hist_length _ _ h0 hh0
    by_cases hZ : AllZero h0
    · have hrep : h0 = List.replicate (Fintype.card E) 0 := List.eq_replicate_iff.2 ⟨hlen, hZ⟩
      simp only [hZ, ite_true, mul_one]
      rw [hrep]
    · simp [hZ]
  · -- `P[low cells empty] ≥ P[batch 0 empty]`
    unfold zOf
    rw [Ex_histQ_allzero, Ex_histQ_allzero]
    have e1 : ∏ k ∈ range NL, algQ S NL lowMean k 0 = ∏ k ∈ range NL, poisPMF (lowMean k) 0 :=
      prod_congr rfl fun k hk => by simp [algQ, mem_range.1 hk]
    rw [e1]
    unfold slotQ
    simp only [pois_zero]
    rw [prod_ofReal_exp, prod_ofReal_exp, sum_slot0]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  · -- `P[batch 0 nonempty] ≤ ∑_a mean₀(a)`
    refine le_trans ?_ (first_batch_nonzero_le S (n := Fintype.card E) le_rfl)
    unfold nzOf
    change Ex (hist (slotLawS S) (Fintype.card E)) _ ≤ _
    refine Ex_mono_support _ fun h hh => ?_
    have hlen := hist_length _ _ h hh
    by_cases hZ : AllZero h
    · simp [hZ]
    · have hex : ∃ k ∈ range (Fintype.card E), h.getD k 0 ≠ 0 := by
        unfold AllZero at hZ
        push Not at hZ
        obtain ⟨x, hx, hx0⟩ := hZ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact ⟨k, mem_range.2 (hlen ▸ hk), by rwa [List.getD_eq_getElem _ _ hk]⟩
      rw [ite_eq_right hZ, ite_eq_left hex]

end

/-! ### The grid schedule -/

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable (G : Multigraph V E) (K : ℕ)
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {t₀ : ℝ} {cap : E → ℝ} {δ : ℝ}

/-- **(b) for the grid schedule: `P_alg ≤ P_slot + ∑_a c_a t₀`.** -/
theorem coupling_grid (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
    (hcap : ∀ a, 0 ≤ cap a) (NL : ℕ) (lowMean : ℕ → ℝ≥0) (lowEvs : List ℕ → List (Event E))
    (hlowZ : ∀ l : List ℕ, l.length = NL → AllZero l → ∃ tl : List E,
      lowEvs l = tl.map Event.tree ∧
        tl.toFinset = ((gridSchedule Γ Tr τ t₀ cap).trees 0).toFinset)
    (hlow : ∑ k ∈ range NL, (lowMean k : ℝ) ≤ ∑ a, ((gridSchedule Γ Tr τ t₀ cap).mean 0 a : ℝ))
    (nT : ℕ) (F : (ℕ → PState E) → ℝ≥0∞) (hF : ∀ s, F s ≤ 1) :
    Ex (histQ (algQ (gridSchedule Γ Tr τ t₀ cap) NL lowMean) (NL + nT))
        (fun g => F (algSt G K (gridSchedule Γ Tr τ t₀ cap) NL lowEvs g)) ≤
      Ex (hist (slotLawS (gridSchedule Γ Tr τ t₀ cap)) (Fintype.card E + nT))
          (fun h => F (slotSt G K (gridSchedule Γ Tr τ t₀ cap) h)) +
        ENNReal.ofReal (∑ a, cap a * t₀) :=
  (coupling_le G K _ NL lowMean lowEvs hlowZ hlow nT F hF).trans (by
    gcongr with a
    exact gridSchedule_mean_zero hΓ hδ ht₀ hcap a)

end

end ExactMinCut.Section09

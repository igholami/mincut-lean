import Mathlib
import ExactMinCut.Section10.HorizonGap
import ExactMinCut.Section08.RoundedPostRun

/-!
# The machine's selected event prefix is the faithful step's selected event list

Paper reference: §8.2–8.3 (Algorithm "Recursive tree construction", steps 2–4): the events carry
total keys (physical time, then initial-tree before ordinary, then edge identifier, then copy
identifier); the selected prefix is "the first complete physical time meeting the component bound in
the last partition" (the empty prefix if the initial partition already meets it).

The machine (`RoundedPostRun.selF`) sorts its `N` records by `keyR q kd ed cp` (`q` the scaled
time, `kd` the kind, `ed` the edge identifier, `cp` the copy), and returns the prefix
`pre (evS ev ps) (selP …)` of the sorted events through the selected position. The faithful step
(`OrderMain.selListAllO`, used by `AggStep.algOuterAgg`) lists, time by time, the initial-tree
insertions (tie listing `lst`) and then the occurrences edge by edge (occurrence order `ord`),
and stops at the first event time whose state meets the bound.

This file proves, for an arbitrary record family (`Corr`: the records are exactly the faithful
configuration's events, the machine's time is `κ₀ ×` the faithful time):

* `filter_LM_eq`: for every horizon `t`, the sorted records with time `≤ κ₀ t`, decoded, are the
  faithful event list `evAlgO ordI lstS Γ Tr τ c t` — occurrence order the edge identifier order
  (`ordI r = r mod m`), tree ties by increasing identifier (`lstS`). The proof compares the two
  lists as sorted lists of encoded events `(time, kind, edge)` with equal multiplicities
  (`Perm.eq_of_pairwise'`).
* `meet_iff`: the faithful stopping test `Meet` on the process state after a list is the machine's
  `MeetsP` test on the last pass forest (Lemma 8.4, `passes_prefix`), when `qcap` encodes `qc`
  (`hq`, e.g. `qcap = ⌈qc⌉₊`, `qcap_ceil`).
* **`pre_selP_eq`**: the machine's selected prefix equals the faithful selection
  `selListAllO ordI lstS lstS G K qc Γ Tr τ c`, provided the bound is met by the empty state or by
  the full record list (`hEnd`).
* **`forest_selP_eq`**: hence for every index `i` the machine's forest `forest G i (pre …)` (the
  output `selF` of `RoundedPostRun`) is the faithful step's pass forest `forest G i (selListAllO …)`,
  which is the forest the faithful kernel `AlgStep.kerL` lifts.
-/

namespace ExactMinCut.Section08.RoundedLink

open Classical Finset ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverPass ExactMinCut.Section09 ExactMinCut.Section09.AllCells
  ExactMinCut.Section10.LevelStopE4 ExactMinCut.StopMain ExactMinCut.OrderMain
  ExactMinCut.Section08.RoundedCall

noncomputable section

/-! ### Encoded events -/

section Enc

variable {m : ℕ} [NeZero m]

/-- Encoded timed events: `(time, kind, edge identifier)`, lexicographically. -/
abbrev TE := ℝ ×ₗ (ℕ ×ₗ ℕ)

/-- The time coordinate. -/
def tA (v : TE) : ℝ := (ofLex v).1
/-- The kind coordinate (`0` initial-tree, `1` occurrence). -/
def kA (v : TE) : ℕ := (ofLex (ofLex v).2).1
/-- The edge coordinate. -/
def eA (v : TE) : ℕ := (ofLex (ofLex v).2).2

/-- Encode an event at a time. -/
def enc (t : ℝ) (e : Event (Fin m)) : TE := toLex (t, toLex (kindN e, ((e.edge : Fin m) : ℕ)))

/-- Decode. -/
def dec (v : TE) : Event (Fin m) := if kA v = 0 then .tree (fm m (eA v)) else .occ (fm m (eA v))

lemma fm_val (f : Fin m) : fm m (f : ℕ) = f := by
  ext; simp [fm, Nat.mod_eq_of_lt f.isLt]

lemma fm_val' {e : ℕ} (he : e < m) : ((fm m e : Fin m) : ℕ) = e := by
  simp [fm, Nat.mod_eq_of_lt he]

@[simp] lemma dec_enc (t : ℝ) (e : Event (Fin m)) : dec (enc t e) = e := by
  cases e <;> simp [dec, enc, kA, eA, kindN, Event.edge, fm_val]

@[simp] lemma tA_enc (t : ℝ) (e : Event (Fin m)) : tA (enc t e) = t := rfl

lemma enc_eq_iff (t : ℝ) (e : Event (Fin m)) (v : TE) :
    enc t e = v ↔ t = tA v ∧ kindN e = kA v ∧ ((e.edge : Fin m) : ℕ) = eA v := by
  have hv : v = toLex (tA v, toLex (kA v, eA v)) := rfl
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    rw [hv, enc, h1, h2, h3]

lemma tA_mono {a b : TE} (h : a ≤ b) : tA a ≤ tA b := Prod.Lex.monotone_fst _ _ h

lemma enc_lt_of_time {t t' : ℝ} (h : t < t') (e e' : Event (Fin m)) : enc t e < enc t' e' :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

lemma enc_le_same {t : ℝ} {e e' : Event (Fin m)}
    (h : kindN e < kindN e' ∨ (kindN e = kindN e' ∧ ((e.edge : Fin m) : ℕ) ≤ (e'.edge : Fin m))) :
    enc t e ≤ enc t e' := by
  refine Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, ?_⟩)
  rcases h with h | ⟨h1, h2⟩
  · exact Prod.Lex.toLex_le_toLex.2 (Or.inl h)
  · exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨h1, h2⟩)

/-- Decoding the encoded tree / occurrence events. -/
lemma kindN_eq_zero_iff (e : Event (Fin m)) : kindN e = 0 ↔ ∃ f, e = .tree f := by
  cases e <;> simp [kindN]

lemma kindN_le_one (e : Event (Fin m)) : kindN e ≤ 1 := by cases e <;> simp [kindN]

end Enc

/-! ### Sorted lists of encoded events: filtering by time is a prefix -/

section SortedPrefix

/-- In a sorted list, the elements with time `≤ s` form a prefix. -/
lemma sorted_filter_take {l : List TE} (hl : l.Pairwise (· ≤ ·)) (s : ℝ) :
    ∃ k ≤ l.length, l.filter (fun v => decide (tA v ≤ s)) = l.take k ∧
      ∀ i (hi : i < l.length), (i < k ↔ tA l[i] ≤ s) := by
  induction l with
  | nil => exact ⟨0, le_rfl, rfl, fun i hi => absurd hi (by simp)⟩
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨k, hk, hf, hidx⟩ := ih hl.2
    by_cases ha : tA a ≤ s
    · refine ⟨k + 1, by simp; omega, ?_, ?_⟩
      · rw [List.filter_cons_of_pos (by simpa using ha), hf, List.take_succ_cons]
      · intro i hi
        cases i with
        | zero => simp [ha]
        | succ j =>
          simp only [List.getElem_cons_succ]
          have := hidx j (by simpa using hi)
          rw [Nat.add_lt_add_iff_right]; exact this
    · have hall : ∀ b ∈ l, ¬ tA b ≤ s := fun b hb hbs => ha ((tA_mono (hl.1 b hb)).trans hbs)
      refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · rw [List.filter_cons_of_neg (by simpa using ha), List.take_zero, List.filter_eq_nil_iff]
        intro b hb; simpa using hall b hb
      · intro i hi
        cases i with
        | zero => simp [ha]
        | succ j =>
          simp only [List.getElem_cons_succ]
          have := hall _ (List.getElem_mem (l := l) (by simpa using hi))
          simp [this]

lemma idx_eq {N k k' : ℕ} (hk : k ≤ N) (hk' : k' ≤ N) (h : ∀ i < N, (i < k ↔ i < k')) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := (h k (by omega)).2 hlt; omega
  · have := (h k' (by omega)).1 hlt; omega

end SortedPrefix

/-! ### The machine's sorted records -/

section Machine

variable {m : ℕ} [NeZero m]
variable (ev : ℕ → Event (Fin m)) (q : ℕ → ℝ) (cp : ℕ → ℕ) (N : ℕ)

/-- The machine's sort key. -/
abbrev keyL : ℕ → ℝ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))) := keyR q (kdOf ev) (edOf ev) cp

/-- The sorted order. -/
abbrev psL : ℕ → ℕ := pos (keyL ev q cp) N

/-- The machine's time at sorted position `r`. -/
abbrev tmL (r : ℕ) : ℝ := q (psL ev q cp N r)

/-- The sorted records, encoded. -/
def LM : List TE := (List.range N).map fun r => enc (q (psL ev q cp N r)) (ev (psL ev q cp N r))

/-- The records in record order, encoded. -/
def LR : List TE := (List.range N).map fun x => enc (q x) (ev x)

lemma keyL_inj : Function.Injective (keyL ev q cp) := keyR_inj _ _ _ _

lemma LM_length : (LM ev q cp N).length = N := by simp [LM]

lemma LM_get {r : ℕ} (hr : r < (LM ev q cp N).length) :
    (LM ev q cp N)[r] = enc (q (psL ev q cp N r)) (ev (psL ev q cp N r)) := by
  simp [LM]

lemma tA_LM_get {r : ℕ} (hr : r < (LM ev q cp N).length) :
    tA (LM ev q cp N)[r] = tmL ev q cp N r := by
  rw [LM_get]; rfl

lemma LM_perm : (LM ev q cp N).Perm (LR ev q N) := by
  have hkey := keyL_inj ev q cp
  have h1 : ((List.range N).map (psL ev q cp N)).Perm (List.range N) := by
    have hnd : ((List.range N).map (psL ev q cp N)).Nodup := by
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
      have hx' := (pos_spec hkey (List.mem_range.1 hx)).2
      have hy' := (pos_spec hkey (List.mem_range.1 hy)).2
      rw [← hx', ← hy']; exact congrArg _ hxy
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 fun x => ?_
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact (pos_spec hkey hr).1
    · intro hx; exact ⟨_, rank_lt hx, pos_rank hkey hx⟩
  have h2 := h1.map fun x => enc (q x) (ev x)
  simpa [LM, LR, List.map_map, Function.comp_def] using h2

lemma LM_sorted : (LM ev q cp N).Pairwise (· ≤ ·) := by
  have hkey := keyL_inj ev q cp
  unfold LM
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {r s} hr hs hrs => ?_) List.pairwise_lt_range
  have hr' := List.mem_range.1 hr
  have hs' := List.mem_range.1 hs
  have hk := (pos_lt_iff hkey hr' hs').2 hrs
  rw [keyL, keyR_lt_iff] at hk
  rcases hk with hk | ⟨hk, hk2⟩
  · exact (enc_lt_of_time hk _ _).le
  · rw [hk]
    apply enc_le_same
    simp only [kdOf, edOf] at hk2
    rcases hk2 with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rcases h2 with h | ⟨h3, -⟩
      · exact h.le
      · exact h3.le

lemma pre_eq_take {p : ℕ} (hp : p ≤ N) :
    Recover.pre (evS ev (psL ev q cp N)) p = ((LM ev q cp N).take p).map dec := by
  unfold Recover.pre LM
  rw [← List.map_take, List.take_range, Nat.min_eq_left hp, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp [evS]

end Machine

/-! ### The faithful event list, encoded -/

section Faithful

variable {m : ℕ} [NeZero m]
variable (Γ : Fin m → Set ℝ) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) (c : Fin m × ℝ → ℕ) (κ0 : ℝ)

/-- The edge-identifier occurrence order. -/
def ordI : ℕ → Fin m := fun r => fm m r

/-- Tree ties by increasing identifier. -/
def lstS : Finset (Fin m) → List (Fin m) := fun s => s.sort

lemma lstS_mem (s : Finset (Fin m)) (a : Fin m) : a ∈ lstS s ↔ a ∈ s := by simp [lstS]

/-- The events at time `p`, encoded at time `κ₀ p`. -/
def blk (p : ℝ) : List TE :=
  ((Tr.filter fun f => τ f = p).sort).map (fun f => enc (κ0 * p) (.tree f)) ++
    (List.range m).flatMap fun r =>
      List.replicate (cv Γ c (fm m r) p) (enc (κ0 * p) (.occ (fm m r)))

/-- The faithful event list up to `t`, encoded. -/
def LF (t : ℝ) : List TE := (times Γ Tr τ c t).sort.flatMap (blk Γ Tr τ c κ0)

lemma LF_map (t : ℝ) : (LF Γ Tr τ c κ0 t).map dec = evAlgO ordI lstS Γ Tr τ c t := by
  unfold LF evAlgO
  rw [List.map_flatMap]
  refine List.flatMap_congr fun p _ => ?_
  simp only [blk, evAtO, List.map_append, List.map_map, List.map_flatMap, List.map_replicate,
    Function.comp_def, dec_enc, Fintype.card_fin, ordI, lstS]

lemma mem_blk {p : ℝ} {v : TE} (hv : v ∈ blk Γ Tr τ c κ0 p) : tA v = κ0 * p := by
  simp only [blk, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_replicate] at hv
  rcases hv with ⟨f, -, rfl⟩ | ⟨r, -, -, rfl⟩ <;> rfl

lemma blk_sorted (p : ℝ) : (blk Γ Tr τ c κ0 p).Pairwise (· ≤ ·) := by
  unfold blk
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (Finset.pairwise_sort _ _).imp fun {f g} hfg => ?_
    exact enc_le_same (Or.inr ⟨rfl, by simpa [Event.edge] using hfg⟩)
  · rw [List.pairwise_flatMap]
    refine ⟨fun r _ => List.pairwise_replicate.2 (Or.inr le_rfl), ?_⟩
    refine List.Pairwise.imp_of_mem (fun {r s} hr hs hrs => ?_) List.pairwise_lt_range
    intro x hx y hy
    rw [(List.mem_replicate.1 hx).2, (List.mem_replicate.1 hy).2]
    refine enc_le_same (Or.inr ⟨rfl, ?_⟩)
    simp only [Event.edge, fm_val' (List.mem_range.1 hr), fm_val' (List.mem_range.1 hs)]
    exact hrs.le
  · intro x hx y hy
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r, -, hy'⟩ := List.mem_flatMap.1 hy
    rw [(List.mem_replicate.1 hy').2]
    exact enc_le_same (Or.inl (by simp [kindN]))

lemma LF_sorted (hκ : 0 < κ0) (t : ℝ) : (LF Γ Tr τ c κ0 t).Pairwise (· ≤ ·) := by
  unfold LF
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => blk_sorted Γ Tr τ c κ0 p, ?_⟩
  refine (Finset.sortedLT_sort _).pairwise.imp fun {p p'} hpp' => ?_
  intro x hx y hy
  have h1 := mem_blk Γ Tr τ c κ0 hx
  have h2 := mem_blk Γ Tr τ c κ0 hy
  have hlt : tA x < tA y := by rw [h1, h2]; exact mul_lt_mul_of_pos_left hpp' hκ
  exact (Prod.Lex.lt_iff.2 (Or.inl hlt)).le

end Faithful

/-! ### Multiplicities -/

section Count

variable {m : ℕ} [NeZero m]
variable (ev : ℕ → Event (Fin m)) (q : ℕ → ℝ) (cp : ℕ → ℕ) (N : ℕ)
variable (Γ : Fin m → Set ℝ) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) (c : Fin m × ℝ → ℕ) (κ0 : ℝ)

/-- **The records are the faithful configuration's events.** Every initial-tree record is an edge
of `Tr` at machine time `κ₀ τ_f`, every edge of `Tr` has exactly one record, and for every edge `a`
and faithful time `p` the number of occurrence records of `a` at machine time `κ₀ p` is the
faithful count `cv Γ c a p` of the cell of `a` ending at `p`. -/
structure Corr : Prop where
  tree : ∀ x < N, ∀ f, ev x = .tree f → f ∈ Tr ∧ q x = κ0 * τ f
  treeU : ∀ f ∈ Tr, ((range N).filter fun x => ev x = .tree f).card = 1
  occ : ∀ a p, ((range N).filter fun x => ev x = .occ a ∧ q x = κ0 * p).card = cv Γ c a p

/-- The common multiplicity. -/
def cF (t : ℝ) (v : TE) : ℕ :=
  if tA v ≤ κ0 * t then
    (if kA v = 0 ∧ eA v < m ∧ fm m (eA v) ∈ Tr ∧ κ0 * τ (fm m (eA v)) = tA v then 1 else 0) +
      (if kA v = 1 ∧ eA v < m then cv Γ c (fm m (eA v)) (tA v / κ0) else 0)
  else 0

lemma count_map_range {α : Type} [BEq α] [LawfulBEq α] (g : ℕ → α) (v : α) :
    ∀ N, ((List.range N).map g).count v = ((range N).filter fun x => g x = v).card
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.count_append, count_map_range g v N,
      Finset.range_add_one, Finset.filter_insert]
    by_cases h : g N = v
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [ite_eq_right h]; simp [h]

lemma sum_map_range (f : ℕ → ℕ) : ∀ M, ((List.range M).map f).sum = ∑ r ∈ range M, f r
  | 0 => by simp
  | M + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f M,
      Finset.sum_range_succ]; simp

lemma tA_div (hκ : 0 < κ0) (v : TE) : κ0 * (tA v / κ0) = tA v := by field_simp

/-- **Machine multiplicities.** -/
lemma count_LR (hκ : 0 < κ0) (hC : Corr ev q N Γ Tr τ c κ0) (t : ℝ) (v : TE) :
    ((LR ev q N).filter fun v => decide (tA v ≤ κ0 * t)).count v = cF Γ Tr τ c κ0 t v := by
  unfold cF
  by_cases ht : tA v ≤ κ0 * t
  · rw [ite_eq_left ht, List.count_filter (by simpa using ht), LR, count_map_range]
    -- split the records by kind
    have hsplit : #((range N).filter fun x => enc (q x) (ev x) = v) = #(
        ((range N).filter fun x => kA v = 0 ∧ eA v < m ∧ ev x = .tree (fm m (eA v)) ∧ q x = tA v) ∪
        ((range N).filter fun x => kA v = 1 ∧ eA v < m ∧ ev x = .occ (fm m (eA v)) ∧
          q x = κ0 * (tA v / κ0))) := by
      refine congrArg Finset.card ?_
      ext x
      simp only [mem_filter, mem_union, enc_eq_iff, tA_div κ0 hκ v]
      constructor
      · rintro ⟨hx, h1, h2, h3⟩
        cases hev : ev x with
        | tree f =>
          rw [hev] at h2 h3
          simp only [kindN, Event.edge] at h2 h3
          refine Or.inl ⟨hx, h2.symm, by rw [← h3]; exact f.isLt, ?_, h1⟩
          rw [← h3, fm_val]
        | occ a =>
          rw [hev] at h2 h3
          simp only [kindN, Event.edge] at h2 h3
          refine Or.inr ⟨hx, h2.symm, by rw [← h3]; exact a.isLt, ?_, h1⟩
          rw [← h3, fm_val]
      · rintro (⟨hx, h1, h2, h3, h4⟩ | ⟨hx, h1, h2, h3, h4⟩)
        · rw [h3]; exact ⟨hx, h4, by simp [kindN, h1], by simp [Event.edge, fm_val' h2]⟩
        · rw [h3]; exact ⟨hx, h4, by simp [kindN, h1], by simp [Event.edge, fm_val' h2]⟩
    refine (Eq.trans ?_ hsplit).trans ?_
    · congr 1; ext x; simp only [mem_filter]
    rw [card_union_of_disjoint]
    · congr 1
      · by_cases h : kA v = 0 ∧ eA v < m
        · set f := fm m (eA v)
          by_cases hf : f ∈ Tr ∧ κ0 * τ f = tA v
          · rw [ite_eq_left ⟨h.1, h.2, hf⟩, ← hC.treeU f hf.1]
            congr 1; ext x
            simp only [mem_filter, mem_range]
            constructor
            · rintro ⟨hx, -, -, h3, -⟩; exact ⟨hx, h3⟩
            · rintro ⟨hx, h3⟩
              exact ⟨hx, h.1, h.2, h3, by rw [(hC.tree x hx f h3).2]; exact hf.2⟩
          · rw [ite_eq_right (fun h' => hf h'.2.2)]
            rw [card_eq_zero, filter_eq_empty_iff]
            rintro x hx ⟨-, -, h3, h4⟩
            have := hC.tree x (mem_range.1 hx) f h3
            exact hf ⟨this.1, this.2 ▸ h4⟩
        · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), card_eq_zero, filter_eq_empty_iff]
          rintro x - ⟨h1, h2, -⟩; exact h ⟨h1, h2⟩
      · by_cases h : kA v = 1 ∧ eA v < m
        · rw [ite_eq_left h, ← hC.occ]
          congr 1; ext x
          simp only [mem_filter, mem_range]
          constructor
          · rintro ⟨hx, -, -, h3, h4⟩; exact ⟨hx, h3, h4⟩
          · rintro ⟨hx, h3, h4⟩; exact ⟨hx, h.1, h.2, h3, h4⟩
        · rw [ite_eq_right h, card_eq_zero, filter_eq_empty_iff]
          rintro x - ⟨h1, h2, -⟩; exact h ⟨h1, h2⟩
    · rw [disjoint_filter]
      rintro x - ⟨h1, -⟩ ⟨h2, -⟩
      omega
  · rw [ite_eq_right ht]
    exact List.count_eq_zero.2 fun hv => ht (by simpa using (List.mem_filter.1 hv).2)

/-- The occurrence times are finitely many (they are record times). -/
lemma occSet_finite (hκ : 0 < κ0) (hC : Corr ev q N Γ Tr τ c κ0) (x : ℝ) :
    (occSet Γ c x).Finite := by
  refine ((range N).finite_toSet.image fun y => q y / κ0).subset fun p hp => ?_
  obtain ⟨-, a, hpa, hc⟩ := hp
  have hcv : cv Γ c a p ≠ 0 := by simp [cv, hpa, hc]
  rw [← hC.occ a p, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty] at hcv
  obtain ⟨y, hy⟩ := hcv
  simp only [mem_filter, mem_range] at hy
  refine ⟨y, by simpa using hy.1, ?_⟩
  simp only [hy.2.2]; field_simp

lemma mem_times_iff {t : ℝ} (hfin : (occSet Γ c t).Finite) (p : ℝ) :
    p ∈ times Γ Tr τ c t ↔ (∃ f ∈ Tr, τ f ≤ t ∧ τ f = p) ∨ p ∈ occSet Γ c t := by
  simp only [times, mem_union, mem_image, mem_filter, dite_eq_left hfin, Set.Finite.mem_toFinset]
  constructor
  · rintro (⟨f, ⟨hf, hft⟩, rfl⟩ | h)
    · exact Or.inl ⟨f, hf, hft, rfl⟩
    · exact Or.inr h
  · rintro (⟨f, hf, hft, rfl⟩ | h)
    · exact Or.inl ⟨f, ⟨hf, hft⟩, rfl⟩
    · exact Or.inr h

/-- Multiplicities in one time block. -/
lemma count_blk (p : ℝ) (v : TE) :
    (blk Γ Tr τ c κ0 p).count v =
      if κ0 * p = tA v then
        (if kA v = 0 ∧ eA v < m ∧ fm m (eA v) ∈ Tr ∧ τ (fm m (eA v)) = p then 1 else 0) +
          (if kA v = 1 ∧ eA v < m then cv Γ c (fm m (eA v)) p else 0)
      else 0 := by
  unfold blk
  rw [List.count_append]
  have hT : ((Tr.filter fun f => τ f = p).sort.map fun f => enc (κ0 * p) (Event.tree f)).count v =
      if κ0 * p = tA v ∧ kA v = 0 ∧ eA v < m ∧ fm m (eA v) ∈ Tr ∧ τ (fm m (eA v)) = p then 1
      else 0 := by
    have hnd : ((Tr.filter fun f => τ f = p).sort.map fun f => enc (κ0 * p) (Event.tree f)).Nodup :=
      (Finset.sort_nodup _ _).map fun f g h => by
        have := congrArg (dec (m := m)) h; simpa using this
    rw [hnd.count]
    congr 1
    apply propext
    simp only [List.mem_map, Finset.mem_sort, mem_filter, enc_eq_iff, kindN, Event.edge]
    constructor
    · rintro ⟨f, ⟨hf, hfp⟩, h1, h2, h3⟩
      rw [← h3, fm_val]
      exact ⟨h1, h2.symm, f.isLt, hf, hfp⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨fm m (eA v), ⟨h4, h5⟩, h1, h2.symm, fm_val' h3⟩
  have hO : ((List.range m).flatMap fun r =>
      List.replicate (cv Γ c (fm m r) p) (enc (κ0 * p) (Event.occ (fm m r)))).count v =
      if κ0 * p = tA v ∧ kA v = 1 ∧ eA v < m then cv Γ c (fm m (eA v)) p else 0 := by
    rw [List.count_flatMap]
    have : ((List.range m).map ((List.count v) ∘ fun r =>
        List.replicate (cv Γ c (fm m r) p) (enc (κ0 * p) (Event.occ (fm m r))))) =
        (List.range m).map fun r =>
          if κ0 * p = tA v ∧ kA v = 1 ∧ r = eA v then cv Γ c (fm m r) p else 0 := by
      refine List.map_congr_left fun r hr => ?_
      have hr' := List.mem_range.1 hr
      simp only [Function.comp_apply, List.count_replicate, beq_iff_eq, enc_eq_iff, kindN,
        Event.edge, fm_val' hr']
      congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.symm, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.symm, h3⟩
    rw [this, sum_map_range]
    by_cases h : κ0 * p = tA v ∧ kA v = 1
    · simp only [h, true_and]
      rw [Finset.sum_ite_eq']
      simp only [mem_range]
    · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]
      exact Finset.sum_eq_zero fun r _ => ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)
  rw [hT, hO]
  by_cases h : κ0 * p = tA v
  · simp [h]
  · simp [h]

/-- **Faithful multiplicities.** -/
lemma count_LF (hκ : 0 < κ0) (hC : Corr ev q N Γ Tr τ c κ0) (t : ℝ) (v : TE) :
    (LF Γ Tr τ c κ0 t).count v = cF Γ Tr τ c κ0 t v := by
  have hfin := occSet_finite ev q N Γ Tr τ c κ0 hκ hC t
  unfold LF
  rw [List.count_flatMap]
  have hsum : ((times Γ Tr τ c t).sort.map ((List.count v) ∘ blk Γ Tr τ c κ0)).sum =
      ∑ p ∈ times Γ Tr τ c t, (blk Γ Tr τ c κ0 p).count v := by
    rw [((Finset.sort_perm_toList _ _).map _).sum_eq, Finset.sum_map_toList]
    rfl
  rw [hsum]
  simp_rw [count_blk]
  set p0 := tA v / κ0 with hp0
  have hiff : ∀ p, κ0 * p = tA v ↔ p0 = p := fun p => by
    rw [hp0]; constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [← h]; field_simp
  simp_rw [hiff]
  rw [Finset.sum_ite_eq]
  have hτ : ∀ f, κ0 * τ f = tA v ↔ τ f = p0 := fun f => by rw [hiff, eq_comm]
  unfold cF
  by_cases ht : tA v ≤ κ0 * t
  · rw [ite_eq_left ht]
    have hp0t : p0 ≤ t := by
      rw [hp0, div_le_iff₀ hκ]; linarith
    by_cases hm : p0 ∈ times Γ Tr τ c t
    · rw [ite_eq_left hm]
      simp_rw [hτ]
      rfl
    · rw [ite_eq_right hm]
      have h1 : ¬ (kA v = 0 ∧ eA v < m ∧ fm m (eA v) ∈ Tr ∧ κ0 * τ (fm m (eA v)) = tA v) := by
        rintro ⟨-, -, hf, hfτ⟩
        apply hm
        rw [mem_times_iff Γ Tr τ c hfin]
        exact Or.inl ⟨_, hf, by rw [(hτ _).1 hfτ]; exact hp0t, (hτ _).1 hfτ⟩
      have h2 : (if kA v = 1 ∧ eA v < m then cv Γ c (fm m (eA v)) p0 else 0) = 0 := by
        split_ifs with h
        · by_contra hne
          apply hm
          rw [mem_times_iff Γ Tr τ c hfin]
          refine Or.inr ⟨hp0t, fm m (eA v), ?_, ?_⟩
          · by_contra hg; exact hne (by simp [cv, hg])
          · intro h0; exact hne (by simp [cv, h0])
        · rfl
      rw [ite_eq_right h1, h2]
      rfl
  · rw [ite_eq_right ht]
    have hm : p0 ∉ times Γ Tr τ c t := fun hm => by
      have := times_le hm
      apply ht
      have h' : tA v = κ0 * p0 := by rw [hp0]; field_simp
      rw [h']; exact mul_le_mul_of_nonneg_left this hκ.le
    rw [ite_eq_right hm]

/-- **The sorted records through time `κ₀ t` are the faithful event list through `t`.** -/
theorem filter_LM_eq (hκ : 0 < κ0) (hC : Corr ev q N Γ Tr τ c κ0) (t : ℝ) :
    ((LM ev q cp N).filter fun v => decide (tA v ≤ κ0 * t)) = LF Γ Tr τ c κ0 t := by
  have hperm : ((LM ev q cp N).filter fun v => decide (tA v ≤ κ0 * t)).Perm
      (LF Γ Tr τ c κ0 t) := by
    refine ((LM_perm ev q cp N).filter _).trans ?_
    rw [List.perm_iff_count]
    intro v
    rw [count_LR ev q N Γ Tr τ c κ0 hκ hC t v, count_LF ev q N Γ Tr τ c κ0 hκ hC t v]
  exact hperm.eq_of_pairwise' ((LM_sorted ev q cp N).filter _) (LF_sorted Γ Tr τ c κ0 hκ t)

/-- Decoded. -/
theorem filter_LM_map (hκ : 0 < κ0) (hC : Corr ev q N Γ Tr τ c κ0) (t : ℝ) :
    ((LM ev q cp N).filter fun v => decide (tA v ≤ κ0 * t)).map dec =
      evAlgO ordI lstS Γ Tr τ c t := by
  rw [filter_LM_eq ev q cp N Γ Tr τ c κ0 hκ hC t, LF_map]

end Count

/-! ### The stopping test and the selected prefix -/

section Select

variable {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m)) (K qcap : ℕ) (qc : ℝ)

lemma compCount_congr {F F' : Finset (Fin m)} (h : ∀ u v, G.Joined F u v ↔ G.Joined F' u v) :
    compCount G F = compCount G F' := by
  have hc : comp G F = comp G F' := by
    funext v; unfold comp; ext x; simp [h v x]
  unfold compCount comps; rw [hc]

/-- `qcap = ⌈qc⌉₊` encodes the faithful bound. -/
lemma qcap_ceil {qc : ℝ} (hqc : 0 ≤ qc) (k : ℕ) : ((k : ℝ) - 1 < qc ↔ k ≤ ⌈qc⌉₊) := by
  rw [← Nat.lt_add_one_iff, Nat.lt_iff_add_one_le]
  constructor
  · intro h
    have : (k : ℝ) < qc + 1 := by linarith
    have h2 : qc + 1 ≤ ((⌈qc⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil qc]
    exact_mod_cast (Nat.cast_lt.1 (this.trans_le h2) : k < ⌈qc⌉₊ + 1)
  · intro h
    have h1 : k ≤ ⌈qc⌉₊ := by omega
    have h2 : (⌈qc⌉₊ : ℝ) < qc + 1 := Nat.ceil_lt_add_one hqc
    have h3 : (k : ℝ) ≤ ⌈qc⌉₊ := by exact_mod_cast h1
    linarith

/-- **The faithful stopping test is the machine's test on the last pass forest** (Lemma 8.4). -/
lemma meet_iff (hK : 1 ≤ K) (hq : ∀ k : ℕ, ((k : ℝ) - 1 < qc ↔ k ≤ qcap))
    (l : List (Event (Fin m))) :
    Meet G K qc (runEvents G K PState.empty l) ↔ compCount G (forest G (K - 1) l) ≤ qcap := by
  unfold Meet Section09.cnt Section09.partEdges
  rw [hq, compCount_congr G (passes_prefix G K l (K - 1) (by omega))]

variable (ev : ℕ → Event (Fin m)) (q : ℕ → ℝ) (cp : ℕ → ℕ) (N : ℕ)
variable (Γ : Fin m → Set ℝ) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) (c : Fin m × ℝ → ℕ) (κ0 : ℝ)

lemma tmL_mono {r s : ℕ} (hrs : r ≤ s) (hs : s < N) : tmL ev q cp N r ≤ tmL ev q cp N s :=
  tmS_mono (q := q) (kd := kdOf ev) (ed := edOf ev) (cp := cp) hrs hs

/-- Record times are event times of the faithful configuration. -/
lemma rec_mem_times (hκ : 0 < κ0) (hC : Corr ev q N Γ Tr τ c κ0) {x : ℕ} (hx : x < N) {t : ℝ}
    (ht : q x / κ0 ≤ t) : q x / κ0 ∈ times Γ Tr τ c t := by
  have hfin := occSet_finite ev q N Γ Tr τ c κ0 hκ hC t
  rw [mem_times_iff Γ Tr τ c hfin]
  cases hev : ev x with
  | tree f =>
    obtain ⟨hf, hq⟩ := hC.tree x hx f hev
    have : q x / κ0 = τ f := by rw [hq]; field_simp
    exact Or.inl ⟨f, hf, this ▸ ht, this.symm⟩
  | occ a =>
    have hpos : 0 < ((range N).filter fun y => ev y = .occ a ∧ q y = κ0 * (q x / κ0)).card :=
      card_pos.2 ⟨x, mem_filter.2 ⟨mem_range.2 hx, hev, by field_simp⟩⟩
    rw [hC.occ] at hpos
    unfold cv at hpos
    split_ifs at hpos with hΓ
    · exact Or.inr ⟨ht, a, hΓ, by omega⟩
    · omega

/-- Faithful event times are record times. -/
lemma times_rec (hκ : 0 < κ0) (hC : Corr ev q N Γ Tr τ c κ0) {t p : ℝ}
    (hp : p ∈ times Γ Tr τ c t) : ∃ x < N, q x = κ0 * p := by
  have hfin := occSet_finite ev q N Γ Tr τ c κ0 hκ hC t
  rw [mem_times_iff Γ Tr τ c hfin] at hp
  rcases hp with ⟨f, hf, -, rfl⟩ | ⟨-, a, hΓ, hc⟩
  · have h1 := hC.treeU f hf
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < ((range N).filter fun x => ev x = .tree f).card)
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    exact ⟨x, mem_range.1 hx1, (hC.tree x (mem_range.1 hx1) f hx2).2⟩
  · have hcv : cv Γ c a p ≠ 0 := by simp [cv, hΓ, hc]
    rw [← hC.occ a p] at hcv
    obtain ⟨x, hx⟩ := card_pos.1 (Nat.pos_of_ne_zero hcv)
    obtain ⟨hx1, -, hx2⟩ := mem_filter.1 hx
    exact ⟨x, mem_range.1 hx1, hx2⟩

/-- **The machine's selected prefix is the faithful selection.** -/
theorem pre_selP_eq (hκ : 0 < κ0) (hC : Corr ev q N Γ Tr τ c κ0) (hK : 1 ≤ K)
    (hq : ∀ k : ℕ, ((k : ℝ) - 1 < qc ↔ k ≤ qcap))
    (hEnd : Meet G K qc PState.empty ∨ MeetsP G K qcap (evS ev (psL ev q cp N)) N) :
    Recover.pre (evS ev (psL ev q cp N)) (selP G K qcap (evS ev (psL ev q cp N)) (tmL ev q cp N) N)
      = selListAllO ordI lstS lstS G K qc Γ Tr τ c := by
  have hkey := keyL_inj ev q cp
  have hfN : ∀ k : ℕ, (occSet Γ c ((k : ℝ) + 1)).Finite :=
    fun _ => occSet_finite ev q N Γ Tr τ c κ0 hκ hC _
  have hlen := LM_length ev q cp N
  have hsorted := LM_sorted ev q cp N
  have hpre0 : Recover.pre (evS ev (psL ev q cp N)) 0 = [] := rfl
  have hmeet0 : MeetsP G K qcap (evS ev (psL ev q cp N)) 0 ↔ Meet G K qc PState.empty := by
    unfold MeetsP; rw [hpre0, ← meet_iff G K qcap qc hK hq]; rfl
  by_cases h0 : Meet G K qc PState.empty
  · have hex : ∃ p, p ≤ N ∧ Bdry (tmL ev q cp N) N p ∧
        MeetsP G K qcap (evS ev (psL ev q cp N)) p :=
      ⟨0, Nat.zero_le _, Or.inl rfl, hmeet0.2 h0⟩
    have hsel : selP G K qcap (evS ev (psL ev q cp N)) (tmL ev q cp N) N = 0 := by
      unfold selP; rw [dite_eq_left hex]
      exact (Nat.find_eq_zero hex).2 ⟨Nat.zero_le _, Or.inl rfl, hmeet0.2 h0⟩
    rw [hsel, hpre0, Section10.HorizonGap.selListAllO_eq_selListO lstS G K qc hfN (x := 0) (Or.inl h0)]
    unfold selListO; rw [ite_eq_left h0]
  have hN := hEnd.resolve_left h0
  have hex : ∃ p, p ≤ N ∧ Bdry (tmL ev q cp N) N p ∧
      MeetsP G K qcap (evS ev (psL ev q cp N)) p := ⟨N, le_rfl, Or.inr (Or.inl rfl), hN⟩
  have hsel : selP G K qcap (evS ev (psL ev q cp N)) (tmL ev q cp N) N = Nat.find hex := by
    unfold selP; rw [dite_eq_left hex]
  rw [hsel]
  obtain ⟨hselN, hselB, hselM⟩ := Nat.find_spec hex
  set sel := Nat.find hex with hsel_def
  have hsel0 : sel ≠ 0 := fun h => h0 (hmeet0.1 (h ▸ hselM))
  set x1 := psL ev q cp N (sel - 1) with hx1_def
  have hx1 : x1 < N := (pos_spec hkey (by omega : sel - 1 < N)).1
  set t1 := q x1 / κ0 with ht1
  have hκt : κ0 * t1 = tmL ev q cp N (sel - 1) := by rw [ht1]; field_simp; rfl
  have hpre1 : Recover.pre (evS ev (psL ev q cp N)) sel = evAlgO ordI lstS Γ Tr τ c t1 := by
    obtain ⟨k, hk, hf, hidx⟩ := sorted_filter_take hsorted (κ0 * t1)
    have hks : k = sel := by
      refine idx_eq (hk.trans_eq hlen) hselN fun i hi => ?_
      rw [hidx i (by rw [hlen]; exact hi), tA_LM_get, hκt]
      constructor
      · intro h
        by_contra hge
        push Not at hge
        rcases hselB with h' | h' | h'
        · exact hsel0 h'
        · omega
        · have := tmL_mono ev q cp N hge hi
          have h'' : tmL ev q cp N (sel - 1) < tmL ev q cp N sel := h'
          linarith
      · intro h; exact tmL_mono ev q cp N (by omega) (by omega)
    rw [pre_eq_take ev q cp N hselN, ← hks, ← hf,
      filter_LM_map ev q cp N Γ Tr τ c κ0 hκ hC]
  set X : ℝ := ∑ y ∈ range N, |q y / κ0| with hXdef
  have hX : ∀ y < N, q y / κ0 ≤ X := fun y hy =>
    (le_abs_self _).trans (single_le_sum (f := fun y => |q y / κ0|) (fun _ _ => abs_nonneg _)
      (mem_range.2 hy))
  have hmem1 : t1 ∈ meetTO ordI lstS Γ Tr τ G K qc c X := by
    unfold meetTO
    rw [mem_filter]
    refine ⟨rec_mem_times ev q N Γ Tr τ c κ0 hκ hC hx1 (hX x1 hx1), ?_⟩
    unfold stAtO
    rw [← hpre1, meet_iff G K qcap qc hK hq]
    exact hselM
  have hne : (meetTO ordI lstS Γ Tr τ G K qc c X).Nonempty := ⟨t1, hmem1⟩
  rw [Section10.HorizonGap.selListAllO_eq_selListO lstS G K qc hfN (Or.inr hne)]
  unfold selListO
  rw [ite_eq_right h0, dite_eq_left hne]
  set ts := (meetTO ordI lstS Γ Tr τ G K qc c X).min' hne with hts_def
  have hts1 : ts ≤ t1 := min'_le _ _ hmem1
  have htsmem := min'_mem _ hne
  rw [← hts_def] at htsmem
  unfold meetTO at htsmem
  rw [mem_filter] at htsmem
  obtain ⟨xs, hxs, hqs⟩ := times_rec ev q N Γ Tr τ c κ0 hκ hC htsmem.1
  obtain ⟨k', hk', hf', hidx'⟩ := sorted_filter_take hsorted (κ0 * ts)
  have hk'N : k' ≤ N := hk'.trans_eq hlen
  have hrk : rank (keyL ev q cp) N xs < N := rank_lt hxs
  have hrk' : psL ev q cp N (rank (keyL ev q cp) N xs) = xs := pos_rank hkey hxs
  have hk'pos : rank (keyL ev q cp) N xs < k' := by
    rw [hidx' _ (by rw [hlen]; exact hrk), tA_LM_get]
    show q (psL ev q cp N (rank (keyL ev q cp) N xs)) ≤ κ0 * ts
    rw [hrk', hqs]
  have hidx'' : ∀ i < N, (i < k' ↔ tmL ev q cp N i ≤ κ0 * ts) := fun i hi => by
    rw [hidx' i (by rw [hlen]; exact hi), tA_LM_get]
  have hpre' : Recover.pre (evS ev (psL ev q cp N)) k' = evAlgO ordI lstS Γ Tr τ c ts := by
    rw [pre_eq_take ev q cp N hk'N, ← hf', filter_LM_map ev q cp N Γ Tr τ c κ0 hκ hC]
  have hB' : Bdry (tmL ev q cp N) N k' := by
    by_cases hk'eq : k' = N
    · exact Or.inr (Or.inl hk'eq)
    · refine Or.inr (Or.inr ?_)
      have h1 := (hidx'' (k' - 1) (by omega)).1 (by omega)
      have h2 : ¬ tmL ev q cp N k' ≤ κ0 * ts := fun h => (lt_irrefl k') ((hidx'' k' (by omega)).2 h)
      push Not at h2
      linarith
  have hM' : MeetsP G K qcap (evS ev (psL ev q cp N)) k' := by
    unfold MeetsP
    rw [hpre', ← meet_iff G K qcap qc hK hq]
    exact htsmem.2
  have hle : sel ≤ k' := Nat.find_min' hex ⟨hk'N, hB', hM'⟩
  have h1 : tmL ev q cp N (sel - 1) ≤ tmL ev q cp N (k' - 1) := tmL_mono ev q cp N (by omega) (by omega)
  have h2 : tmL ev q cp N (k' - 1) ≤ κ0 * ts := (hidx'' (k' - 1) (by omega)).1 (by omega)
  have ht1s : t1 ≤ ts := by
    have : κ0 * t1 ≤ κ0 * ts := by rw [hκt]; linarith
    exact le_of_mul_le_mul_left this hκ
  rw [le_antisymm hts1 ht1s, hpre1]

/-- **The machine's forests are the faithful step's pass forests**, index by index. -/
theorem forest_selP_eq (hκ : 0 < κ0) (hC : Corr ev q N Γ Tr τ c κ0) (hK : 1 ≤ K)
    (hq : ∀ k : ℕ, ((k : ℝ) - 1 < qc ↔ k ≤ qcap))
    (hEnd : Meet G K qc PState.empty ∨ MeetsP G K qcap (evS ev (psL ev q cp N)) N) (i : ℕ) :
    forest G i (Recover.pre (evS ev (psL ev q cp N))
        (selP G K qcap (evS ev (psL ev q cp N)) (tmL ev q cp N) N)) =
      forest G i (selListAllO ordI lstS lstS G K qc Γ Tr τ c) := by
  rw [pre_selP_eq G K qcap qc ev q cp N Γ Tr τ c κ0 hκ hC hK hq hEnd]

end Select

end

end ExactMinCut.Section08.RoundedLink

import Mathlib
import ExactMinCut.Section08.OrderedMST
import ExactMinCut.Section08.ForestCount
import ExactMinCut.Section08.Lemma_8_5

/-!
# §8.3 forest recovery: the mathematics of the machine's passes, ordering and selection

Paper reference: §8.3 ("Recovering the forests without sorting") and Lemma 8.4: the events carry
total keys (physical time `L k/(2D A)`, then initial-tree before ordinary, then edge identifier, then
copy identifier); `K` ordered MST passes `B₁, …, B_K` are computed, pass `i`'s ordinary input being the
occurrences rejected at earlier passes (all initial-tree edges retained); the `(n − q_cap)`-th key of
`B_K` gives the first complete physical time meeting the component bound; an index `I` is chosen and
the prefix of `B_I` through that time is the selected forest.

This file contains the mathematics that the machine program (`RecoverProgram.lean`) refines.

## Passes, position by position (events `ev 0, ev 1, …` in key order; prefixes `pre ev p`)

* `accP G i ev r`: position `r` is selected by pass `i` (it survives to pass `i` and its ends are not
  yet joined by pass `i`'s forest on the earlier positions).
* `forest_pre`: the forest of pass `i` on the first `p` events is the image of the selected positions
  `< p` — **the prefix of `B_i` through position `p`**.
* `surv_succ_iff`: survival to pass `i + 1` is survival to pass `i` and (initial-tree edge or not
  selected at pass `i`) — the machine's "delete the selected ordinary occurrences, retain every
  initial-tree edge".
* `card_forest_pre`, `compCount_forest_pre`: the forest of the prefix has exactly as many edges as
  selected positions, so `compCount = n − #selected` (each tree edge of a prefix reduces the count by
  one).

## Key order (`keyR`, `befR`) and the ranking

The total key of record `j` is `(q j, kind j, edge j, copy j, j)` lexicographically, where
`q j = k_j / A_j` is the physical time up to the positive factor `L/(2D)` (`physTime_lt_iff`,
`physTime_eq_iff`); the final index component makes all keys distinct (with distinct
(kind, edge, copy) triples, as in the paper, it is never used). `q x < q y ↔ k_x A_y < k_y A_x`
(`q_lt_iff`, `q_eq_iff`): the cross products the machine compares through its multiple tables.
`rank`, `pos` (the record at sorted position `r`), `rank_pos`, `pos_rank`, `pos_lt_iff`,
`tmS_mono` (times are nondecreasing along the sorted positions).

## Selection

`selP G K qcap ev tm N`: the first complete time boundary `p ≤ N` (`p = 0`, `p = N`, or
`tm (p − 1) < tm p`) at which the last pass forest has at most `qcap` components, or `N` if none.
`selP_eq_scan`: the paper's computation — the empty prefix if `n ≤ qcap`; otherwise, with
`t = n − qcap`, the end of the time group of the `t`-th selected position of `B_K`, or `N` if `B_K`
has fewer than `t` selected positions.
-/

namespace ExactMinCut.Section08.Recover

open Finset ExactMinCut.Graph ExactMinCut.Section08 Classical

noncomputable section

/-! ### Passes position by position -/

section Passes

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Graph.Multigraph V E)

/-- The first `p` events. -/
def pre (ev : ℕ → Event E) (p : ℕ) : List (Event E) := (List.range p).map ev

lemma pre_succ (ev : ℕ → Event E) (p : ℕ) : pre ev (p + 1) = pre ev p ++ [ev p] := by
  simp [pre, List.range_succ]

lemma pre_zero (ev : ℕ → Event E) : pre ev 0 = [] := rfl

/-- Position `r` is selected by pass `i`. -/
def accP (i : ℕ) (ev : ℕ → Event E) (r : ℕ) : Prop :=
  Surv G i (pre ev r) (ev r) ∧
    ¬ G.Joined (forest G i (pre ev r)) (G.ends (ev r).edge).1 (G.ends (ev r).edge).2

lemma forest_nil' (i : ℕ) : forest G i ([] : List (Event E)) = ∅ := by
  have h0 : ∀ i, inp G i ([] : List (Event E)) = [] := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => show (pass G (inp G i [])).2 = []; rw [ih]; rfl
  simp [forest, h0, pass]

/-- One more event: the pass forest gains the edge iff the position is selected. -/
lemma forest_pre_succ (i : ℕ) (ev : ℕ → Event E) (p : ℕ) :
    forest G i (pre ev (p + 1)) =
      if accP G i ev p then insert (ev p).edge (forest G i (pre ev p))
      else forest G i (pre ev p) := by
  rw [pre_succ, forest_snoc]
  unfold accP
  by_cases hs : Surv G i (pre ev p) (ev p)
  · rw [ite_eq_left hs, kstep_fst]
    show kstepE G (forest G i (pre ev p)) (ev p).edge = _
    unfold kstepE
    by_cases hj : G.Joined (forest G i (pre ev p)) (G.ends (ev p).edge).1 (G.ends (ev p).edge).2
    · rw [ite_eq_left hj, ite_eq_right (fun h => h.2 hj)]
    · rw [ite_eq_right hj, ite_eq_left ⟨hs, hj⟩]
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.1)]

/-- **The prefix of `B_i` through position `p`** is the image of the selected positions `< p`. -/
theorem forest_pre (i : ℕ) (ev : ℕ → Event E) (p : ℕ) :
    forest G i (pre ev p) = ((range p).filter (accP G i ev)).image (fun r => (ev r).edge) := by
  induction p with
  | zero => simp [pre_zero, forest_nil']
  | succ p ih =>
    rw [forest_pre_succ, range_add_one, filter_insert]
    by_cases ha : accP G i ev p
    · rw [ite_eq_left ha, ite_eq_left ha, image_insert, ih]
    · rw [ite_eq_right ha, ite_eq_right ha, ih]

lemma mem_forest_pre {i : ℕ} {ev : ℕ → Event E} {r p : ℕ} (hr : r < p) (ha : accP G i ev r) :
    (ev r).edge ∈ forest G i (pre ev p) := by
  rw [forest_pre]
  exact mem_image_of_mem _ (mem_filter.2 ⟨mem_range.2 hr, ha⟩)

/-- Distinct selected positions carry distinct edges. -/
lemma accP_inj {i : ℕ} {ev : ℕ → Event E} {r s : ℕ} (hr : accP G i ev r) (hs : accP G i ev s)
    (he : (ev r).edge = (ev s).edge) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact absurd (by rw [← he]; exact joined_of_mem G (mem_forest_pre G h hr)) hs.2
  · exact h
  · exact absurd (by rw [he]; exact joined_of_mem G (mem_forest_pre G h hs)) hr.2

/-- The prefix forest has one edge per selected position. -/
theorem card_forest_pre (i : ℕ) (ev : ℕ → Event E) (p : ℕ) :
    (forest G i (pre ev p)).card = ((range p).filter (accP G i ev)).card := by
  rw [forest_pre, card_image_of_injOn]
  intro r hr s hs he
  exact accP_inj G (mem_filter.1 hr).2 (mem_filter.1 hs).2 he

/-- **Component count of a prefix**: `n` minus the number of selected positions. -/
theorem compCount_forest_pre (i : ℕ) (ev : ℕ → Event E) (p : ℕ) :
    compCount G (forest G i (pre ev p)) =
      Fintype.card V - ((range p).filter (accP G i ev)).card := by
  have := forest_card_add_compCount G i (pre ev p)
  rw [card_forest_pre] at this
  omega

/-- The event is an initial-tree insertion. -/
def IsTree : Event E → Prop
  | .tree _ => True
  | .occ _ => False

instance : DecidablePred (IsTree (E := E)) := fun ev => by
  cases ev <;> simp only [IsTree] <;> infer_instance

/-- **Survival recursion**: an event survives to pass `i + 1` iff it survives to pass `i` and is an
initial-tree edge or is not selected at pass `i`. -/
theorem surv_succ_iff (i : ℕ) (ev : ℕ → Event E) (r : ℕ) :
    Surv G (i + 1) (pre ev r) (ev r) ↔
      Surv G i (pre ev r) (ev r) ∧ (IsTree (ev r) ∨ ¬ accP G i ev r) := by
  unfold accP
  generalize ev r = e
  cases e with
  | tree f => simp [Surv, IsTree]
  | occ f =>
    simp only [Surv, IsTree, false_or, Event.edge]
    constructor
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), fun h' => h'.2 (h i (Nat.lt_succ_self i))⟩
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h1 j hj
      · by_contra hc; exact h2 ⟨h1, hc⟩

theorem surv_zero (ev : ℕ → Event E) (r : ℕ) : Surv G 0 (pre ev r) (ev r) := by
  generalize ev r = e
  cases e with
  | tree f => trivial
  | occ f => intro j hj; omega

end Passes

/-! ### The key order and the ranking -/

section Order

variable {α : Type*} [LinearOrder α] (key : ℕ → α)

/-- The number of records below `N` with a smaller key. -/
def rank (N y : ℕ) : ℕ := ((range N).filter (fun x => key x < key y)).card

variable {key}

lemma rank_lt {N y : ℕ} (hy : y < N) : rank key N y < N := by
  unfold rank
  have hsub : (range N).filter (fun x => key x < key y) ⊂ range N := by
    refine ⟨filter_subset _ _, fun h => ?_⟩
    have := h (mem_range.2 hy)
    exact lt_irrefl _ (mem_filter.1 this).2
  simpa using card_lt_card hsub

lemma rank_lt_of_lt {N x y : ℕ} (hx : x < N) (h : key x < key y) : rank key N x < rank key N y := by
  unfold rank
  apply card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · obtain ⟨hzk, hzx⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨hzk, hzx.trans h⟩
  · have := hsub (mem_filter.2 ⟨mem_range.2 hx, h⟩)
    exact lt_irrefl _ (mem_filter.1 this).2

variable (hkey : Function.Injective key)
include hkey

lemma rank_lt_rank_iff {N x y : ℕ} (hx : x < N) (hy : y < N) :
    rank key N x < rank key N y ↔ key x < key y := by
  refine ⟨fun h => ?_, rank_lt_of_lt hx⟩
  rcases lt_trichotomy (key x) (key y) with h' | h' | h'
  · exact h'
  · rw [hkey h'] at h; exact absurd h (lt_irrefl _)
  · exact absurd (rank_lt_of_lt hy h') (not_lt.2 h.le)

lemma rank_inj {N x y : ℕ} (hx : x < N) (hy : y < N) (h : rank key N x = rank key N y) : x = y := by
  rcases lt_trichotomy (key x) (key y) with h' | h' | h'
  · exact absurd h (rank_lt_of_lt hx h').ne
  · exact hkey h'
  · exact absurd h (rank_lt_of_lt hy h').ne'

lemma rank_surj {N r : ℕ} (hr : r < N) : ∃ x, x < N ∧ rank key N x = r := by
  have himg : (range N).image (rank key N) = range N := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
      exact mem_range.2 (rank_lt (mem_range.1 hx))
    · rw [card_image_of_injOn (fun x hx y hy h =>
        rank_inj hkey (mem_range.1 hx) (mem_range.1 hy) h)]
  have : r ∈ (range N).image (rank key N) := by rw [himg]; exact mem_range.2 hr
  obtain ⟨x, hx, hxr⟩ := mem_image.1 this
  exact ⟨x, mem_range.1 hx, hxr⟩

omit hkey in
variable (key) in
/-- The record at sorted position `r`. -/
def pos (N r : ℕ) : ℕ := if h : ∃ x, x < N ∧ rank key N x = r then Classical.choose h else 0

lemma pos_spec {N r : ℕ} (hr : r < N) : pos key N r < N ∧ rank key N (pos key N r) = r := by
  have h := rank_surj hkey hr
  unfold pos; rw [dite_eq_left h]; exact Classical.choose_spec h

lemma pos_rank {N x : ℕ} (hx : x < N) : pos key N (rank key N x) = x := by
  have h := pos_spec hkey (rank_lt (key := key) hx)
  exact rank_inj hkey h.1 hx h.2

lemma pos_lt_iff {N r s : ℕ} (hr : r < N) (hs : s < N) :
    key (pos key N r) < key (pos key N s) ↔ r < s := by
  have h1 := pos_spec hkey hr
  have h2 := pos_spec hkey hs
  rw [← rank_lt_rank_iff hkey h1.1 h2.1, h1.2, h2.2]

end Order

/-! ### The paper's total key -/

section Key

/-- The total key: `(q, kind, edge, copy, index)` lexicographically. -/
def keyR (q : ℕ → ℝ) (kd ed cp : ℕ → ℕ) (x : ℕ) : ℝ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))) :=
  toLex (q x, toLex (kd x, toLex (ed x, toLex (cp x, x))))

lemma keyR_inj (q : ℕ → ℝ) (kd ed cp : ℕ → ℕ) : Function.Injective (keyR q kd ed cp) := by
  intro x y h
  simp only [keyR, toLex_inj, Prod.mk.injEq] at h
  exact h.2.2.2.2

/-- The key order, unfolded. -/
lemma keyR_lt_iff (q : ℕ → ℝ) (kd ed cp : ℕ → ℕ) (x y : ℕ) :
    keyR q kd ed cp x < keyR q kd ed cp y ↔
      q x < q y ∨ (q x = q y ∧ (kd x < kd y ∨ (kd x = kd y ∧ (ed x < ed y ∨
        (ed x = ed y ∧ (cp x < cp y ∨ (cp x = cp y ∧ x < y))))))) := by
  simp only [keyR, Prod.Lex.toLex_lt_toLex]

/-- The physical time up to the factor `L/(2D)`: `k / A`. -/
def qOf (kk : ℕ → ℕ) (A : ℕ → ℝ) (x : ℕ) : ℝ := (kk x : ℝ) / A x

lemma q_lt_iff {kk : ℕ → ℕ} {A : ℕ → ℝ} (hA : ∀ x, 0 < A x) (x y : ℕ) :
    qOf kk A x < qOf kk A y ↔ (kk x : ℝ) * A y < kk y * A x := by
  unfold qOf; rw [div_lt_div_iff₀ (hA x) (hA y)]

lemma q_eq_iff {kk : ℕ → ℕ} {A : ℕ → ℝ} (hA : ∀ x, 0 < A x) (x y : ℕ) :
    qOf kk A x = qOf kk A y ↔ (kk x : ℝ) * A y = kk y * A x := by
  unfold qOf; rw [div_eq_div_iff (hA x).ne' (hA y).ne']

/-- The paper's physical time `L k / (2D A)`. -/
def physTime (Lc : ℝ) (D : ℕ) (kk : ℕ → ℕ) (A : ℕ → ℝ) (x : ℕ) : ℝ :=
  Lc * kk x / (2 * D * A x)

lemma physTime_eq (Lc : ℝ) (D : ℕ) (kk : ℕ → ℕ) (A : ℕ → ℝ) (x : ℕ) :
    physTime Lc D kk A x = Lc / (2 * D) * qOf kk A x := by
  unfold physTime qOf; ring

lemma physTime_lt_iff {Lc : ℝ} {D : ℕ} (hL : 0 < Lc) (hD : 0 < D) (kk : ℕ → ℕ) (A : ℕ → ℝ)
    (x y : ℕ) : physTime Lc D kk A x < physTime Lc D kk A y ↔ qOf kk A x < qOf kk A y := by
  rw [physTime_eq, physTime_eq]
  have : 0 < Lc / (2 * D) := by positivity
  exact mul_lt_mul_iff_right₀ this

lemma physTime_eq_iff {Lc : ℝ} {D : ℕ} (hL : 0 < Lc) (hD : 0 < D) (kk : ℕ → ℕ) (A : ℕ → ℝ)
    (x y : ℕ) : physTime Lc D kk A x = physTime Lc D kk A y ↔ qOf kk A x = qOf kk A y := by
  rw [physTime_eq, physTime_eq]
  have : 0 < Lc / (2 * D) := by positivity
  exact ⟨fun h => mul_left_cancel₀ this.ne' h, fun h => by rw [h]⟩

/-- The time at sorted position `r`. -/
def tmS (q : ℕ → ℝ) (kd ed cp : ℕ → ℕ) (N r : ℕ) : ℝ := q (pos (keyR q kd ed cp) N r)

/-- Times are nondecreasing along the sorted positions. -/
lemma tmS_mono {q : ℕ → ℝ} {kd ed cp : ℕ → ℕ} {N r s : ℕ} (hrs : r ≤ s) (hs : s < N) :
    tmS q kd ed cp N r ≤ tmS q kd ed cp N s := by
  rcases Nat.eq_or_lt_of_le hrs with h | h
  · rw [h]
  have hk := (pos_lt_iff (keyR_inj q kd ed cp) (by omega) hs).2 h
  rw [keyR_lt_iff] at hk
  unfold tmS
  rcases hk with hk | ⟨hk, -⟩
  · exact hk.le
  · exact hk.le

end Key

/-! ### Selection -/

section Select

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Graph.Multigraph V E)

/-- A complete time boundary: no physical time is split between `p − 1` and `p`. -/
def Bdry (tm : ℕ → ℝ) (N p : ℕ) : Prop := p = 0 ∨ p = N ∨ tm (p - 1) < tm p

/-- The last pass forest on the first `p` events has at most `qcap` components. -/
def MeetsP (K qcap : ℕ) (ev : ℕ → Event E) (p : ℕ) : Prop :=
  compCount G (forest G (K - 1) (pre ev p)) ≤ qcap

/-- **The selected prefix length**: the first complete time boundary `p ≤ N` meeting the bound, or
`N` if there is none. -/
def selP (K qcap : ℕ) (ev : ℕ → Event E) (tm : ℕ → ℝ) (N : ℕ) : ℕ :=
  if h : ∃ p, p ≤ N ∧ Bdry tm N p ∧ MeetsP G K qcap ev p then Nat.find h else N

lemma selP_le (K qcap : ℕ) (ev : ℕ → Event E) (tm : ℕ → ℝ) (N : ℕ) : selP G K qcap ev tm N ≤ N := by
  unfold selP; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- Selected positions of the last pass among the first `p`. -/
def cntA (K : ℕ) (ev : ℕ → Event E) (p : ℕ) : ℕ := ((range p).filter (accP G (K - 1) ev)).card

lemma cntA_succ (K : ℕ) (ev : ℕ → Event E) (p : ℕ) :
    cntA G K ev (p + 1) = cntA G K ev p + if accP G (K - 1) ev p then 1 else 0 := by
  unfold cntA
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma cntA_mono (K : ℕ) (ev : ℕ → Event E) {p p' : ℕ} (h : p ≤ p') :
    cntA G K ev p ≤ cntA G K ev p' :=
  card_le_card (filter_subset_filter _ (range_subset_range.2 h))

lemma meetsP_iff (K qcap : ℕ) (ev : ℕ → Event E) (p : ℕ) :
    MeetsP G K qcap ev p ↔ Fintype.card V - cntA G K ev p ≤ qcap := by
  unfold MeetsP cntA; rw [compCount_forest_pre]

/-- If `n ≤ qcap`, the empty prefix is selected. -/
theorem selP_of_le (K qcap : ℕ) (ev : ℕ → Event E) (tm : ℕ → ℝ) (N : ℕ)
    (h : Fintype.card V ≤ qcap) : selP G K qcap ev tm N = 0 := by
  have hex : ∃ p, p ≤ N ∧ Bdry tm N p ∧ MeetsP G K qcap ev p :=
    ⟨0, Nat.zero_le _, Or.inl rfl, by rw [meetsP_iff]; omega⟩
  unfold selP; rw [dite_eq_left hex]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex ⟨Nat.zero_le _, Or.inl rfl, by
    rw [meetsP_iff]; omega⟩)

/-- If the last pass has fewer than `n − qcap` selected positions in all, `N` is selected. -/
theorem selP_of_lt (K qcap : ℕ) (ev : ℕ → Event E) (tm : ℕ → ℝ) (N : ℕ)
    (h : cntA G K ev N < Fintype.card V - qcap) : selP G K qcap ev tm N = N := by
  have hne : ¬ ∃ p, p ≤ N ∧ Bdry tm N p ∧ MeetsP G K qcap ev p := by
    rintro ⟨p, hp, -, hm⟩
    rw [meetsP_iff] at hm
    have := cntA_mono G K ev hp
    omega
  unfold selP; rw [dite_eq_right hne]

/-- **The paper's selection computation.** If `n > qcap` and the last pass reaches `t = n − qcap`
selected positions exactly at position `rs` (`cntA rs = t − 1`, `rs` selected), then the selected
prefix length is the first complete boundary after `rs`: the least `p > rs` with `p = N` or
`tm (p − 1) < tm p`. -/
theorem selP_eq_scan (K qcap : ℕ) (ev : ℕ → Event E) (tm : ℕ → ℝ) (N : ℕ)
    (hn : qcap < Fintype.card V) {rs : ℕ}
    (hc : cntA G K ev (rs + 1) = Fintype.card V - qcap)
    (hc' : cntA G K ev rs + 1 = Fintype.card V - qcap) {p : ℕ} (hp : rs < p) (hpN : p ≤ N)
    (hpb : p = N ∨ tm (p - 1) < tm p) (hmin : ∀ p', rs < p' → p' < p → ¬ tm (p' - 1) < tm p') :
    selP G K qcap ev tm N = p := by
  have hmeet : ∀ p', MeetsP G K qcap ev p' ↔ rs < p' := by
    intro p'
    rw [meetsP_iff]
    constructor
    · intro h
      by_contra hle
      have := cntA_mono G K ev (not_lt.1 hle)
      omega
    · intro h
      have := cntA_mono G K ev (show rs + 1 ≤ p' by omega)
      omega
  have hex : ∃ p', p' ≤ N ∧ Bdry tm N p' ∧ MeetsP G K qcap ev p' :=
    ⟨p, hpN, Or.inr hpb, (hmeet p).2 hp⟩
  unfold selP; rw [dite_eq_left hex]
  apply le_antisymm
  · exact Nat.find_min' hex ⟨hpN, Or.inr hpb, (hmeet p).2 hp⟩
  · obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    have h3' := (hmeet _).1 h3
    by_contra hlt
    push Not at hlt
    rcases h2 with h2 | h2 | h2
    · omega
    · omega
    · exact hmin _ h3' hlt h2

end Select

end

end ExactMinCut.Section08.Recover

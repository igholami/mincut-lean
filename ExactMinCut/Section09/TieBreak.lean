import Mathlib
import ExactMinCut.Section09.TreeOrderProgram

/-!
# Simultaneous initial-tree insertions: an explicit tie-break

Paper reference: §8.2 — events are processed in time order; simultaneous tree insertions are
ordered by edge identifier.

**The issue.** `AllCells.evAlg` lists the initial-tree insertions at each time `p` as
`(Tr.filter (τ · = p)).toList`, an arbitrary (but fixed) order, while the machine writes them in
edge order (`SchedProg.machS`). Inside a block of simultaneous tree insertions the order **can**
change the Kruskal-pass forest: two block edges may close a cycle with the forest the earlier events
built, and then whichever comes first is kept. So the two processes are genuinely different
algorithms when tree times tie; `TreeOrderProgram.forest_machS_eq` therefore needed distinct tree
times (`Set.InjOn τ Tr`).

**The fix.** The tie-break is made an explicit parameter: a listing `lst : Finset E → List E` with
`a ∈ lst s ↔ a ∈ s`. Everything that compares the algorithm with the machine is re-proved for an
arbitrary listing:

* `evAtL`, `evAlgL`: the algorithm's event list with ties listed by `lst`; `evAlgL_toList`:
  with `lst = Finset.toList` it is `AllCells.evAlg` (`rfl`).
* `gridScheduleL`, `lumpSL`: the slot schedules with tree lists by `lst`; their slot laws are the
  original ones (only the means enter the law).
* `evAlgL_split`, `lowEvsL_split`, `evAlgL_eq_split`: the list identities of `AllCellsLaw`.
* **`list_couplingL`**, `level_couplingL`: the coupling of `MachineFaithful`, for any listing.
* **`machine_faithfulL`**: `MachineFaithful.machine_faithful` for any listing.
* With the **paper's tie-break** `idL = Finset.sort` (edge identifier) on `Fin m`:
  **`forest_machS_eq_id`** — the machine's tree lists give exactly the same pass forests as
  `lumpSL idL`, with **no distinct-times hypothesis** (later batches agree as lists, batch `0` by
  `TreeOrder.forest_evsOf_congr`); and **`machine_faithful_forest_id`** — the machine level against
  the faithful step with the paper's tie-break, within `P[Bad] + P[¬Fits] + ∑_a c_a t`, no
  `Set.InjOn` hypothesis.

**Not done here.** The guarantee chain (`AlgStep`, `AlgStepFinal`, the faithful main theorem) is
stated for `evAlg`, i.e. the `Finset.toList` tie-break. Re-deriving it for `evAlgL idL` is
mechanical along the same lines (the slot-model closures accept any schedule, and the transfer only
uses the list identities re-proved here) but is not carried out in this file.
-/

namespace ExactMinCut.Section09.TieBreak

open MeasureTheory Finset ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability
open ExactMinCut.Section09 ExactMinCut.Section09.AllCells ExactMinCut.Section09.TZero
open ExactMinCut.Section10.MachineFaithful
open scoped NNReal ENNReal

noncomputable section

/-! ### Definitions with an explicit tie-break -/

section Defs

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable (lst : Finset E → List E)
variable (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ)

/-- The events at time `p`, the simultaneous tree insertions listed by `lst`. -/
def evAtL (c : E × ℝ → ℕ) (p : ℝ) : List (Event E) :=
  (lst (Tr.filter fun f => τ f = p)).map Event.tree ++
    (List.range (Fintype.card E)).flatMap fun r =>
      List.replicate (cv Γ c (slotEdge r) p) (Event.occ (slotEdge r))

/-- The algorithm's event list up to `x`, ties among tree insertions broken by `lst`. -/
def evAlgL (c : E × ℝ → ℕ) (x : ℝ) : List (Event E) :=
  (times Γ Tr τ c x).sort.flatMap (evAtL lst Γ Tr τ c)

/-- The grid schedule's tree lists, listed by `lst`. -/
def gridTreesL (t₀ : ℝ) : ℕ → List E
  | 0 => lst (Tr.filter fun f => τ f ≤ t₀)
  | j + 1 => lst (Tr.filter fun f => batchT Γ Tr τ t₀ j < τ f ∧ τ f ≤ batchT Γ Tr τ t₀ (j + 1))

/-- The grid schedule with tree lists by `lst`. -/
def gridScheduleL (t₀ : ℝ) (cap : E → ℝ) : Schedule E :=
  ⟨batchT Γ Tr τ t₀, gridTreesL lst Γ Tr τ t₀, gridMean Γ Tr τ t₀ cap⟩

/-- The low events, ties by `lst`. -/
def lowEvsL (t : ℝ) (ωL : E → ℕ → ℕ) : List (Event E) :=
  evAlgL lst Γ Tr τ (liftL Γ t ωL) t

/-- The tree insertions at times `≤ t` in time order, ties by `lst`. -/
def zeroTreesL (t : ℝ) : List E :=
  (times Γ Tr τ (fun _ => 0) t).sort.flatMap (fun p => lst (Tr.filter fun f => τ f = p))

/-- The lumped schedule with tree lists by `lst`. -/
def lumpSL (cap : E → ℝ) (t : ℝ) : Schedule E :=
  { gridScheduleL lst Γ Tr τ t cap with
    trees := fun j =>
      if j = 0 then zeroTreesL lst Γ Tr τ t else (gridScheduleL lst Γ Tr τ t cap).trees j }

/-- With `lst = Finset.toList` the event list is the original one. -/
lemma evAlgL_toList (c : E × ℝ → ℕ) (x : ℝ) :
    evAlgL (fun s => s.toList) Γ Tr τ c x = evAlg Γ Tr τ c x := rfl

end Defs

/-! ### The list identities for any listing -/

section Lists

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {cap : E → ℝ} {δ : ℝ}

include hlst in
lemma lst_eq_nil {s : Finset E} (hs : s = ∅) : lst s = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro a ha
  rw [hlst, hs] at ha
  simp at ha

include hlst in
lemma evAtL_nil {c : E × ℝ → ℕ} {x p : ℝ} (hfin : (occSet Γ c x).Finite) (hpx : p ≤ x)
    (hp : p ∉ times Γ Tr τ c x) : evAtL lst Γ Tr τ c p = [] := by
  classical
  rw [mem_times hfin] at hp
  push Not at hp
  unfold evAtL
  rw [List.append_eq_nil_iff]
  constructor
  · rw [List.map_eq_nil_iff]
    refine lst_eq_nil hlst ?_
    rw [Finset.filter_eq_empty_iff]
    intro f hf hfp
    exact hp.1 f hf (hfp ▸ hpx) hfp
  · rw [List.flatMap_eq_nil_iff]
    intro r _
    rw [List.replicate_eq_nil_iff]
    unfold cv
    split_ifs with hg
    · by_contra hne
      exact hp.2 ⟨hpx, _, hg, hne⟩
    · rfl

lemma evAlgL_congr {c c' : E × ℝ → ℕ} {x : ℝ}
    (h : ∀ a p, p ∈ Γ a → p ≤ x → c (a, p) = c' (a, p)) :
    evAlgL lst Γ Tr τ c x = evAlgL lst Γ Tr τ c' x := by
  have hocc : occSet Γ c x = occSet Γ c' x := by
    ext p
    simp only [occSet]
    constructor
    · rintro ⟨hpx, a, ha, hc⟩; exact ⟨hpx, a, ha, (h a p ha hpx) ▸ hc⟩
    · rintro ⟨hpx, a, ha, hc⟩; exact ⟨hpx, a, ha, (h a p ha hpx).symm ▸ hc⟩
  have htimes : times Γ Tr τ c x = times Γ Tr τ c' x := by
    by_cases hfin : (occSet Γ c x).Finite
    · have hfin' : (occSet Γ c' x).Finite := hocc ▸ hfin
      ext p; rw [mem_times hfin, mem_times hfin', hocc]
    · have hfin' : ¬ (occSet Γ c' x).Finite := hocc ▸ hfin
      unfold times; simp only [hfin, hfin', ↓reduceDIte]
  unfold evAlgL
  rw [htimes]
  refine List.flatMap_congr fun p hp => ?_
  have hpx := times_le ((Finset.mem_sort _).1 hp)
  unfold evAtL cv
  congr 1
  refine List.flatMap_congr fun r _ => ?_
  split_ifs with hg
  · rw [h _ p hg hpx]
  · rfl

variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

include hΓ hδ in
lemma gridTreesL_succ {t : ℝ} (ht : 0 < t) (j : ℕ) :
    gridTreesL lst Γ Tr τ t (j + 1) = lst (Tr.filter fun f => τ f = batchT Γ Tr τ t (j + 1)) := by
  simp only [gridTreesL]
  congr 1
  refine Finset.filter_congr fun f hf => ?_
  constructor
  · rintro ⟨h1, h2⟩
    have hq : τ f ∈ Tset Γ Tr τ t :=
      Or.inr ⟨lt_of_le_of_lt (batchT_ge hΓ hδ ht j) h1, Or.inr ⟨f, hf, rfl⟩⟩
    exact le_antisymm h2 (batchT_nogap hΓ hδ ht j hq h1)
  · intro h
    rw [h]
    exact ⟨batchT_lt hΓ hδ ht j, le_rfl⟩

include hΓ hδ in
lemma block_eqL {t : ℝ} (ht : 0 < t) (c : E × ℝ → ℕ) (j : ℕ) :
    evsFrom (gridScheduleL lst Γ Tr τ t cap) (Fintype.card E + j * Fintype.card E)
        ((List.range (Fintype.card E)).map fun r => slotVal Γ Tr τ t c (j * Fintype.card E + r)) =
      evAtL lst Γ Tr τ c (batchT Γ Tr τ t (j + 1)) := by
  rw [evsFrom_range]
  have hn := Fintype.card_pos (α := E)
  have hslot : ∀ r ∈ List.range (Fintype.card E),
      slotEvents (gridScheduleL lst Γ Tr τ t cap) (Fintype.card E + j * Fintype.card E + r)
          (slotVal Γ Tr τ t c (j * Fintype.card E + r)) =
        (if r = 0 then (gridTreesL lst Γ Tr τ t (j + 1)).map Event.tree else []) ++
          List.replicate (cv Γ c (slotEdge r) (batchT Γ Tr τ t (j + 1)))
            (Event.occ (slotEdge r)) := by
    intro r hr
    have hr' : r < Fintype.card E := List.mem_range.1 hr
    have hk : Fintype.card E + j * Fintype.card E + r = (j + 1) * Fintype.card E + r := by ring
    have hk' : Fintype.card E + (j * Fintype.card E + r) = (j + 1) * Fintype.card E + r := by
      ring
    have hmod : ((j + 1) * Fintype.card E + r) % Fintype.card E = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    have hedge : slotEdge (E := E) ((j + 1) * Fintype.card E + r) = slotEdge r := by
      rw [slotEdge_eq (j + 1) r hr', ← slotEdge_eq 0 r hr', zero_mul, zero_add]
    have hbatch := slotBatch_eq (E := E) (j + 1) r hr'
    unfold slotEvents slotVal
    rw [hk, hk', hmod, hedge, hbatch]
    rfl
  rw [List.flatMap_congr hslot, flatMap_first hn]
  unfold evAtL
  rw [gridTreesL_succ hΓ hδ ht]

include hΓ hδ in
lemma batches_eqL {t : ℝ} (ht : 0 < t) (c : E × ℝ → ℕ) (j : ℕ) :
    evsFrom (gridScheduleL lst Γ Tr τ t cap) (Fintype.card E)
        ((List.range (j * Fintype.card E)).map (slotVal Γ Tr τ t c)) =
      ((List.range j).map fun i => batchT Γ Tr τ t (i + 1)).flatMap (evAtL lst Γ Tr τ c) := by
  induction j with
  | zero => simp [evsFrom]
  | succ j ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, evsFrom_append, ih, List.length_map,
      List.length_range, List.map_map, List.range_succ, List.map_append, List.flatMap_append]
    congr 1
    rw [show (slotVal Γ Tr τ t c ∘ fun x => j * Fintype.card E + x) =
      fun r => slotVal Γ Tr τ t c (j * Fintype.card E + r) from rfl, block_eqL hΓ hδ ht]
    simp

include hlst hΓ hδ in
lemma evAlgL_split {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) (c : E × ℝ → ℕ)
    (hfin : (occSet Γ c x).Finite) :
    evAlgL lst Γ Tr τ c x = evAlgL lst Γ Tr τ c t ++
      ((List.range (jx Γ Tr τ t x)).map fun i => batchT Γ Tr τ t (i + 1)).flatMap
        (evAtL lst Γ Tr τ c) := by
  classical
  obtain ⟨hj0, hj1⟩ := jx_spec (Tr := Tr) (τ := τ) hΓ hδ ht htx
  have hmono := batchT_strictMono (Tr := Tr) (τ := τ) hΓ hδ ht
  have hfin_t : (occSet Γ c t).Finite :=
    hfin.subset fun p ⟨hpt, h⟩ => ⟨hpt.trans htx, h⟩
  unfold evAlgL
  rw [sort_split _ t, List.flatMap_append]
  congr 1
  · congr 2
    ext p
    rw [Finset.mem_filter, mem_times hfin, mem_times hfin_t]
    constructor
    · rintro ⟨h | h, hpt⟩
      · obtain ⟨f, hf, _, rfl⟩ := h; exact Or.inl ⟨f, hf, hpt, rfl⟩
      · exact Or.inr ⟨hpt, h.2⟩
    · rintro (⟨f, hf, hft, rfl⟩ | ⟨hpt, h⟩)
      · exact ⟨Or.inl ⟨f, hf, hft.trans htx, rfl⟩, hft⟩
      · exact ⟨Or.inr ⟨hpt.trans htx, h⟩, hpt⟩
  · refine flatMap_sort_sub _ _ ?_ ?_ _ ?_
    · exact (List.pairwise_lt_range).map _ fun a b hab => hmono (by omega)
    · intro p hp
      rw [Finset.mem_filter, mem_times hfin] at hp
      obtain ⟨hp, htp⟩ := hp
      have hpx : p ≤ x := by
        rcases hp with ⟨f, _, hfx, rfl⟩ | h
        · exact hfx
        · exact h.1
      have hT : p ∈ Tset Γ Tr τ t := by
        rcases hp with ⟨f, hf, _, rfl⟩ | ⟨_, a, ha, _⟩
        · exact Or.inr ⟨htp, Or.inr ⟨f, hf, rfl⟩⟩
        · exact Or.inr ⟨htp, Or.inl ⟨a, ha⟩⟩
      obtain ⟨j', rfl⟩ := batchT_surj hΓ hδ ht hT
      rcases j' with _ | i
      · exact absurd htp (lt_irrefl _)
      · have hi : i < jx Γ Tr τ t x := by
          by_contra hcon
          have := hmono.monotone (show jx Γ Tr τ t x + 1 ≤ i + 1 by omega)
          linarith
        exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    · intro p hp hpB
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      have hi' := List.mem_range.1 hi
      have hpx : batchT Γ Tr τ t (i + 1) ≤ x :=
        (hmono.monotone (show i + 1 ≤ jx Γ Tr τ t x by omega)).trans hj0
      have htp : t < batchT Γ Tr τ t (i + 1) := hmono (Nat.succ_pos i)
      refine evAtL_nil hlst hfin hpx fun hmem => hpB ?_
      exact Finset.mem_filter.2 ⟨hmem, htp⟩

include hΓ hδ in
lemma lowEvsL_split {t : ℝ} (ht : 0 < t) (nT : ℕ) (ω : E × ℝ → ℕ) :
    lowEvsL lst Γ Tr τ t (split Γ Tr τ t nT ω).1 = evAlgL lst Γ Tr τ ω t := by
  unfold lowEvsL
  refine evAlgL_congr fun a p hp hpt => ?_
  have hex : ∃ i, LowCell.cellPt Γ t a i = p := LowCell.cellPt_cover hΓ hδ ht a hp hpt
  classical
  simp only [liftL]
  rw [dif_pos' hex]
  have := hex.choose_spec
  simp only [split, Function.curry_apply, gate, idx, id]
  rw [this]

include hlst hΓ hδ in
/-- **The algorithm's event list (any tie-break), split at `t`.** -/
lemma evAlgL_eq_split {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) (ω : E × ℝ → ℕ)
    (hfin : (occSet Γ ω x).Finite) :
    evAlgL lst Γ Tr τ ω x =
      lowEvsL lst Γ Tr τ t (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).1 ++
        evsFrom (gridScheduleL lst Γ Tr τ t cap) (Fintype.card E)
          (List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2) := by
  rw [lowEvsL_split hΓ hδ ht]
  have hslots : List.ofFn (split Γ Tr τ t (jx Γ Tr τ t x * Fintype.card E) ω).2 =
      (List.range (jx Γ Tr τ t x * Fintype.card E)).map (slotVal Γ Tr τ t ω) := by
    rw [← ofFn_eq_map_range]
    rfl
  rw [hslots, batches_eqL (cap := cap) hΓ hδ ht, ← evAlgL_split hlst hΓ hδ ht htx ω hfin]

/-! ### The lumped schedule with any tie-break -/

lemma slotEvents_lumpSL (t : ℝ) {k : ℕ} (hk : Fintype.card E ≤ k) (x : ℕ) :
    slotEvents (lumpSL lst Γ Tr τ cap t) k x = slotEvents (gridScheduleL lst Γ Tr τ t cap) k x := by
  have hb : slotBatch (E := E) k ≠ 0 := by
    unfold slotBatch
    exact (Nat.div_pos hk Fintype.card_pos).ne'
  simp [slotEvents, lumpSL, hb]

lemma foldl_lumpSL (t : ℝ) (l : List ℕ) :
    ∀ (k : ℕ) (acc : List (Event E)), Fintype.card E ≤ k →
      l.foldl (fun (s : ℕ × List (Event E)) x =>
          (s.1 + 1, s.2 ++ slotEvents (lumpSL lst Γ Tr τ cap t) s.1 x)) (k, acc) =
        l.foldl (fun (s : ℕ × List (Event E)) x =>
          (s.1 + 1, s.2 ++ slotEvents (gridScheduleL lst Γ Tr τ t cap) s.1 x)) (k, acc) := by
  induction l with
  | nil => intros; rfl
  | cons x l ih =>
    intro k acc hk
    simp only [List.foldl_cons]
    rw [slotEvents_lumpSL t hk]
    exact ih (k + 1) _ (by omega)

lemma evsFrom_lumpSL (t : ℝ) (l : List ℕ) {k : ℕ} (hk : Fintype.card E ≤ k) :
    evsFrom (lumpSL lst Γ Tr τ cap t) k l = evsFrom (gridScheduleL lst Γ Tr τ t cap) k l := by
  unfold evsFrom
  rw [foldl_lumpSL t l k [] hk]

lemma evsOf_lumpSL_zero (t : ℝ) (l : List ℕ) :
    evsOf (lumpSL lst Γ Tr τ cap t) (List.replicate (Fintype.card E) 0 ++ l) =
      (zeroTreesL lst Γ Tr τ t).map Event.tree ++
        evsFrom (gridScheduleL lst Γ Tr τ t cap) (Fintype.card E) l := by
  rw [evsOf_append, List.length_replicate, evsFrom_lumpSL t l le_rfl]
  congr 1
  have hn : 0 < Fintype.card E := Fintype.card_pos
  have hr := evsOf_replicate_zero (lumpSL lst Γ Tr τ cap t) (Fintype.card E - 1) (by omega)
  rw [Nat.sub_add_cancel hn] at hr
  rw [hr]
  simp [lumpSL]

lemma lowEvsL_of_zero (t : ℝ) (ωL : E → ℕ → ℕ) (hω : ωL ∈ LowZero) :
    lowEvsL lst Γ Tr τ t ωL = (zeroTreesL lst Γ Tr τ t).map Event.tree := by
  classical
  have hlift : liftL Γ t ωL = fun _ => 0 := by
    funext q
    simp only [liftL]
    split_ifs with h
    · exact hω _ _
    · rfl
  unfold lowEvsL evAlgL zeroTreesL
  rw [hlift, List.map_flatMap]
  refine List.flatMap_congr fun p _ => ?_
  simp [evAtL, cv]

include hlst hΓ hδ in
/-- The algorithm's expectation (any tie-break) at split `t`. -/
lemma alg_eq_lowL (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (Ψ : List (Event E) → ℝ≥0∞) :
    ∫⁻ ω, Ψ (evAlgL lst Γ Tr τ ω x) ∂(cellLaw Γ cap) =
      ∫⁻ ωL, Ex (histQ (fun i => slotQ (gridSchedule Γ Tr τ t cap) (Fintype.card E + i))
          (jx Γ Tr τ t x * Fintype.card E))
        (fun l => Ψ (lowEvsL lst Γ Tr τ t ωL ++
          evsFrom (gridScheduleL lst Γ Tr τ t cap) (Fintype.card E) l))
        ∂(lowLaw (LowCell.lowCellMean Γ t cap)) := by
  set nT := jx Γ Tr τ t x * Fintype.card E with hnT
  set S := gridSchedule Γ Tr τ t cap with hS
  set gfun : (E → ℕ → ℕ) × (Fin nT → ℕ) → ℝ≥0∞ := fun z =>
    Ψ (lowEvsL lst Γ Tr τ t z.1 ++
      evsFrom (gridScheduleL lst Γ Tr τ t cap) (Fintype.card E) (List.ofFn z.2)) with hg
  have hae : (fun ω => Ψ (evAlgL lst Γ Tr τ ω x)) =ᵐ[cellLaw Γ cap]
      fun ω => gfun (split Γ Tr τ t nT ω) := by
    filter_upwards [ae_occSet_finite hΓ hδ hcap (lt_of_lt_of_le ht htx)] with ω hω
    simp only [hg]
    rw [evAlgL_eq_split (cap := cap) hlst hΓ hδ ht htx ω hω]
  have hmeas : AEMeasurable gfun ((TZero.lowLaw (LowCell.lowCellMean Γ t cap)).prod
      (Measure.pi fun k : Fin nT => (slotQ S (Fintype.card E + k)).toMeasure)) := by
    refine aemeasurable_of_countable (finSupp_countable.prod Set.countable_univ) ?_ gfun
    refine measure_mono_null (t := FinSuppᶜ ×ˢ Set.univ) (fun z hz => ?_) ?_
    · simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true] at hz ⊢
      exact hz
    · rw [Measure.prod_prod, lowLaw_finSupp_compl hΓ hδ hcap ht, zero_mul]
  rw [lintegral_congr_ae hae]
  rw [← lintegral_map' (by rw [split_map hΓ hδ hcap ht]; exact hmeas)
    (measurable_split t nT).aemeasurable, split_map hΓ hδ hcap ht, lintegral_prod _ hmeas]
  refine lintegral_congr fun ωL => ?_
  rw [Ex_histQ_pi]

include hlst hΓ hδ in
/-- **The list coupling, for any tie-break.** -/
theorem list_couplingL (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    (Ψ : List (Event E) → ℝ≥0∞) (hΨ : ∀ l, Ψ l ≤ 1) :
    let algL := ∫⁻ ω, Ψ (evAlgL lst Γ Tr τ ω x) ∂(cellLaw Γ cap)
    let slotL := Ex (hist (slotLawS (lumpSL lst Γ Tr τ cap t))
        (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
      (fun h => Ψ (evsOf (lumpSL lst Γ Tr τ cap t) h))
    algL ≤ slotL + c0 Γ Tr τ cap t ∧ slotL ≤ algL + c0 Γ Tr τ cap t := by
  intro algL slotL
  set nT := jx Γ Tr τ t x * Fintype.card E with hnT
  set S := gridSchedule Γ Tr τ t cap with hS
  set S' := gridScheduleL lst Γ Tr τ t cap with hS'
  set μ := LowCell.lowCellMean Γ t cap with hμdef
  set Q := fun i => slotQ S (Fintype.card E + i) with hQ
  set A : (E → ℕ → ℕ) → ℝ≥0∞ := fun ωL =>
    Ex (histQ Q nT) (fun l => Ψ (lowEvsL lst Γ Tr τ t ωL ++ evsFrom S' (Fintype.card E) l))
    with hA
  set T := Ex (histQ Q nT)
    (fun l => Ψ ((zeroTreesL lst Γ Tr τ t).map Event.tree ++ evsFrom S' (Fintype.card E) l))
    with hT
  set z := lowLaw μ LowZero with hz
  set nz := lowLaw μ LowZeroᶜ with hnz
  set z0 := zOf (histQ (slotQ S) (Fintype.card E)) with hz0
  set nz0 := nzOf (histQ (slotQ S) (Fintype.card E)) with hnz0
  have hT1 : T ≤ 1 := Ex_le_one' _ _ fun _ => hΨ _
  have hA1 : ∀ ωL, A ωL ≤ 1 := fun _ => Ex_le_one' _ _ fun _ => hΨ _
  have hAz : ∀ ωL ∈ LowZero, A ωL = T := fun ωL hω => by
    simp only [hA, hT, lowEvsL_of_zero t ωL hω]
  have hAlg : algL = ∫⁻ ωL, A ωL ∂(lowLaw μ) := alg_eq_lowL hlst hΓ hδ hcap ht htx Ψ
  have hAup : algL ≤ T * z + nz := by
    rw [hAlg]
    have hpt : ∀ ωL, A ωL ≤
        LowZero.indicator (fun _ => T) ωL + LowZeroᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ωL := by
      intro ωL
      by_cases hω : ωL ∈ LowZero
      · rw [Set.indicator_of_mem hω,
          Set.indicator_of_notMem (show ωL ∉ LowZeroᶜ from fun h => h hω), add_zero, hAz ωL hω]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem (show ωL ∈ LowZeroᶜ from hω),
          zero_add]
        exact hA1 ωL
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_add_left (measurable_const.indicator measurableSet_lowZero),
      lintegral_indicator_const measurableSet_lowZero,
      lintegral_indicator_const measurableSet_lowZero.compl, one_mul]
  have hAlo : T * z ≤ algL := by
    rw [hAlg, ← lintegral_indicator_const measurableSet_lowZero]
    refine lintegral_mono fun ωL => ?_
    by_cases hω : ωL ∈ LowZero
    · rw [Set.indicator_of_mem hω, hAz ωL hω]
    · rw [Set.indicator_of_notMem hω]; exact bot_le
  have hslot : slotL = Ex (histQ (slotQ S) (Fintype.card E))
      (fun h0 => Ex (histQ Q nT) (fun l => Ψ (evsOf (lumpSL lst Γ Tr τ cap t) (h0 ++ l)))) := by
    change Ex (histQ (slotQ S) (Fintype.card E + nT)) _ = _
    rw [Ex_histQ_append]
  have hinner : ∀ h0, (histQ (slotQ S) (Fintype.card E)) h0 ≠ 0 → AllZero h0 →
      Ex (histQ Q nT) (fun l => Ψ (evsOf (lumpSL lst Γ Tr τ cap t) (h0 ++ l))) = T := by
    intro h0 hh0 hZ
    have hlen : h0.length = Fintype.card E := hist_length _ _ h0 hh0
    have hrep : h0 = List.replicate (Fintype.card E) 0 := List.eq_replicate_iff.2 ⟨hlen, hZ⟩
    rw [hrep]
    simp only [hT, evsOf_lumpSL_zero, hS']
  have hSup : slotL ≤ T * z0 + nz0 := by
    rw [hslot, hz0, hnz0]
    unfold zOf nzOf
    rw [← Ex_const_mul, ← Ex_add']
    refine Ex_mono_support _ fun h0 hh0 => ?_
    by_cases hZ : AllZero h0
    · simp only [hZ, ite_true, mul_one, add_zero]
      rw [hinner h0 hh0 hZ]
    · simp only [hZ, ite_false, mul_zero, zero_add]
      exact Ex_le_one' _ _ fun _ => hΨ _
  have hSlo : T * z0 ≤ slotL := by
    rw [hslot, hz0]
    unfold zOf
    rw [← Ex_const_mul]
    refine Ex_mono_support _ fun h0 hh0 => ?_
    by_cases hZ : AllZero h0
    · simp only [hZ, ite_true, mul_one]
      rw [hinner h0 hh0 hZ]
    · simp [hZ]
  have hμ : ∀ a, HasSum (μ a) (S.mean 0 a) := fun a => by
    rw [hS, LowCell.gridSchedule_mean_zero_eq]
    exact LowCell.hasSum_lowCellMean hΓ hδ ht a (hcap a)
  have hzz : z = z0 := by
    rw [hz, hz0, lowLaw_zero μ (fun a => S.mean 0 a) hμ]
    unfold zOf
    rw [Ex_histQ_allzero]
    unfold slotQ
    simp only [pois_zero]
    rw [prod_ofReal_exp, prod_ofReal_exp_univ, sum_slot0]
  have h1 : z + nz = 1 := by
    rw [hz, hnz, measure_add_measure_compl measurableSet_lowZero, measure_univ]
  have h0 : z0 + nz0 = 1 := zOf_add _
  have hc : nz0 ≤ c0 Γ Tr τ cap t := by
    refine le_trans ?_ (first_batch_nonzero_le S (n := Fintype.card E) le_rfl)
    rw [hnz0]
    unfold nzOf
    change Ex (hist (slotLawS S) (Fintype.card E)) _ ≤ _
    refine Ex_mono_support _ fun h hh => ?_
    have hlen := hist_length _ _ h hh
    by_cases hZ : AllZero h
    · simp [hZ]
    · have hex : ∃ k ∈ range (Fintype.card E), h.getD k 0 ≠ 0 := by
        unfold AllZero at hZ
        push Not at hZ
        obtain ⟨y, hy, hy0⟩ := hZ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        exact ⟨k, mem_range.2 (hlen ▸ hk), by rwa [List.getD_eq_getElem _ _ hk]⟩
      rw [ite_eq_right hZ, ite_eq_left hex]
  have hnn : nz = nz0 := by
    have hzt : z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_self_add)
    have := h1.trans h0.symm
    rw [← hzz] at this
    exact (ENNReal.add_right_inj hzt).1 this
  refine ⟨coupling_alg hAup hSlo h1 h0 hzz.ge hT1 hc, ?_⟩
  exact coupling_alg hSup hAlo h0 h1 hzz.le hT1 (hnn ▸ hc)

include hlst hΓ hδ in
/-- **One level, any tie-break**: the slot level law against the faithful step. -/
theorem level_couplingL (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    {K : ℕ} (hK0 : 0 < K) (f : ℕ × List (Event E) → ℝ≥0∞) (hf : ∀ p, f p ≤ 1) :
    let slotX := Ex (Section10.LevelProgram.levelLaw (lumpSL lst Γ Tr τ cap t) K hK0
        (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
      (fun p => f (p.1, evsOf (lumpSL lst Γ Tr τ cap t) p.2))
    let algY := ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, f (i, evAlgL lst Γ Tr τ ω x)
      ∂(cellLaw Γ cap)
    algY ≤ slotX + c0 Γ Tr τ cap t ∧ slotX ≤ algY + c0 Γ Tr τ cap t := by
  intro slotX algY
  have hX : slotX = Ex (hist (slotLawS (lumpSL lst Γ Tr τ cap t))
      (Fintype.card E + jx Γ Tr τ t x * Fintype.card E))
      (fun h => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, f (i, evsOf (lumpSL lst Γ Tr τ cap t) h)) :=
    Section10.LevelProgram.Ex_levelLaw _ hK0 _ _
  rw [hX]
  exact list_couplingL hlst hΓ hδ hcap ht htx
    (fun l => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ range K, f (i, l)) (fun l => avg_le_one hK0 _ fun i => hf _)

end Lists

/-! ### The machine level, any tie-break -/

section Machine

open ExactMinCut.Model ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section10.LevelProgram
  ExactMinCut.Section10.RecursionProgram ExactMinCut.Section10.DepthProgram

variable {w m : ℕ} [Nonempty (Fin m)]
variable {lst : Finset (Fin m) → List (Fin m)} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
variable {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {cap : Fin m → ℝ} {δ : ℝ}
variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1)

include hlst hΓ hδ in
/-- **The machine level against the faithful step, any tie-break `lst`.** -/
theorem machine_faithfulL (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    {K B Ev REC : ℕ} {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, ((lumpSL lst Γ Tr τ cap t).mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) =
      y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) (pos : ℕ) (hw2 : 2 < 2 ^ w)
    (f : ℕ × List (Event (Fin m)) → ℝ≥0∞) (hf : ∀ p, f p ≤ 1) :
    let L := Fintype.card (Fin m) + jx Γ Tr τ t x * Fintype.card (Fin m)
    let r := levelR K B y d L
    let P : ℕ × List ℕ → Prop := fun q => Fits (lumpSL lst Γ Tr τ cap t) Ev REC q.2
    let g : Option (ℕ × List ℕ) → ℝ≥0∞ := fun o =>
      o.elim 0 fun q => f (q.1, evsOf (lumpSL lst Γ Tr τ cap t) q.2)
    let ε := coins (CountSamplerProgram.Bad r pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw (lumpSL lst Γ Tr τ cap t) K hK0 L)
        (fun q => ({q | ¬ Fits (lumpSL lst Γ Tr τ cap t) Ev REC q.2} : Set _).indicator 1 q) +
      ENNReal.ofReal (∑ a, cap a * t)
    let algY := ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K, f (i, evAlgL lst Γ Tr τ ω x)
      ∂(cellLaw Γ cap)
    ∫⁻ o, g o ∂(coins.map (gOut r pos (2 ^ w - 2) P)) ≤ algY + ε ∧
      algY ≤ ∫⁻ o, g o ∂(coins.map (gOut r pos (2 ^ w - 2) P)) + ε := by
  intro L r P g ε algY
  obtain ⟨hcl, hr, -⟩ := levelAll_close (w := w) (lumpSL lst Γ Tr τ cap t) (L := L) (Ev := Ev)
    (REC := REC) hy hd hm hK0 hK pos hw2
  have hg1 : ∀ o, g o ≤ 1 := fun o => by cases o <;> simp [g, hf]
  have hgm : Measurable g := measurable_from_top
  obtain ⟨hM1, hM2⟩ := hcl g hgm hg1
  have hR : ∫⁻ o, g o ∂(coins.map (rOut r pos)) =
      Probability.Ex (levelLaw (lumpSL lst Γ Tr τ cap t) K hK0 L)
        (fun q => f (q.1, evsOf (lumpSL lst Γ Tr τ cap t) q.2)) := by
    rw [hr g]
    rfl
  obtain ⟨hL1, hL2⟩ := level_couplingL hlst hΓ hδ hcap ht htx hK0 f hf
  have hc := mean0_le (Tr := Tr) (τ := τ) hΓ hδ hcap ht
  set ε1 := coins (CountSamplerProgram.Bad r pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw (lumpSL lst Γ Tr τ cap t) K hK0 L)
        (fun q => ({q | ¬ Fits (lumpSL lst Γ Tr τ cap t) Ev REC q.2} : Set _).indicator 1 q)
  rw [hR] at hM1 hM2
  constructor
  · calc ∫⁻ o, g o ∂(coins.map (gOut r pos (2 ^ w - 2) P))
        ≤ Probability.Ex (levelLaw (lumpSL lst Γ Tr τ cap t) K hK0 L)
            (fun q => f (q.1, evsOf (lumpSL lst Γ Tr τ cap t) q.2)) + ε1 := hM1
      _ ≤ algY + c0 Γ Tr τ cap t + ε1 := by gcongr
      _ ≤ algY + ε := by
        simp only [ε]
        rw [add_assoc, add_comm (c0 Γ Tr τ cap t) ε1]
        gcongr
  · calc algY ≤ Probability.Ex (levelLaw (lumpSL lst Γ Tr τ cap t) K hK0 L)
            (fun q => f (q.1, evsOf (lumpSL lst Γ Tr τ cap t) q.2)) + c0 Γ Tr τ cap t := hL1
      _ ≤ ∫⁻ o, g o ∂(coins.map (gOut r pos (2 ^ w - 2) P)) + ε1 + c0 Γ Tr τ cap t := by
        gcongr
      _ ≤ ∫⁻ o, g o ∂(coins.map (gOut r pos (2 ^ w - 2) P)) + ε := by
        simp only [ε]
        rw [add_assoc]
        gcongr

end Machine

/-! ### The paper's tie-break: edge identifier -/

section EdgeId

open ExactMinCut.Section09.SchedProg ExactMinCut.Section09.TreeOrder
open ExactMinCut.Model ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section10.LevelProgram
  ExactMinCut.Section10.RecursionProgram ExactMinCut.Section10.DepthProgram

variable {V : Type*} [Fintype V] [DecidableEq V] {w m : ℕ} [Nonempty (Fin m)]
variable {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} {cap : Fin m → ℝ} {δ : ℝ}

/-- **The paper's tie-break**: simultaneous tree insertions in edge-identifier order. -/
def idL (s : Finset (Fin m)) : List (Fin m) := s.sort

lemma mem_idL (s : Finset (Fin m)) (a : Fin m) : a ∈ idL s ↔ a ∈ s := by
  simp [idL]

/-- **The machine's tree order gives exactly the pass forests of the paper's tie-break**, with no
distinct-times hypothesis. -/
theorem forest_machS_eq_id (G : Multigraph V (Fin m))
    {t : ℝ} {T : Finset (Fin m)} (hT : G.IsForest T) (hTr : Tr ⊆ T)
    {M : ℕ} {tb : ℕ → ℕ}
    (htb : ∀ b ≤ M, ∀ f : Fin m, f ∈ (lumpSL idL Γ Tr τ cap t).trees b ↔ tb f = b + 1)
    (hbeyond : ∀ b, M < b → (lumpSL idL Γ Tr τ cap t).trees b = []) (h : List ℕ) (i : ℕ) :
    forest G i (evsOf (machS (lumpSL idL Γ Tr τ cap t) tb M) h) =
      forest G i (evsOf (lumpSL idL Γ Tr τ cap t) h) := by
  set L := lumpSL idL Γ Tr τ cap t
  have hmach : ∀ b, (machS L tb M).trees b = mtF tb M b := fun b => rfl
  have hTrL : ∀ b, ∀ e ∈ L.trees b, e ∈ Tr := by
    intro b e he
    rcases b with _ | b
    · simp only [L, lumpSL, ↓reduceIte, zeroTreesL, List.mem_flatMap, mem_idL,
        Finset.mem_filter] at he
      obtain ⟨_, _, he, _⟩ := he
      exact he
    · simp only [L, lumpSL, Nat.succ_ne_zero, ↓reduceIte, gridScheduleL, gridTreesL, mem_idL,
        Finset.mem_filter] at he
      exact he.1
  have hmemM : ∀ b ≤ M, ∀ f : Fin m, f ∈ mtF tb M b ↔ f ∈ L.trees b := by
    intro b hb f
    rw [htb b hb f]
    simp [mtF, hb]
  have hTrM : ∀ b, ∀ e ∈ (machS L tb M).trees b, e ∈ Tr := by
    intro b e he
    rw [hmach] at he
    by_cases hb : b ≤ M
    · exact hTrL b e ((hmemM b hb e).1 he)
    · simp [mtF, hb] at he
  refine forest_evsOf_congr G hT (fun e he => hTr (hTrM 0 e he)) (fun e he => hTr (hTrL 0 e he))
    ?_ ?_ h i
  · ext f
    simp only [List.mem_toFinset, hmach]
    exact hmemM 0 (Nat.zero_le _) f
  · intro b hb
    rw [hmach]
    by_cases hbM : b ≤ M
    · obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
      have hLb : L.trees (j + 1) = idL (Tr.filter fun f =>
          batchT Γ Tr τ t j < τ f ∧ τ f ≤ batchT Γ Tr τ t (j + 1)) := by
        simp [L, lumpSL, gridScheduleL, gridTreesL]
      have hpM : (mtF (m := m) tb M (j + 1)).Pairwise (· ≤ ·) := by
        simp only [mtF, hbM, ↓reduceIte]
        exact (List.pairwise_le_finRange m).filter _
      have hpL : (L.trees (j + 1)).Pairwise (· ≤ ·) := by
        rw [hLb]; exact Finset.pairwise_sort _ _
      have hndM : (mtF (m := m) tb M (j + 1)).Nodup := by
        simp only [mtF, hbM, ↓reduceIte]
        exact (List.nodup_finRange m).filter _
      have hndL : (L.trees (j + 1)).Nodup := by rw [hLb]; exact Finset.sort_nodup _ _
      have hperm : (mtF (m := m) tb M (j + 1)).Perm (L.trees (j + 1)) :=
        (List.perm_ext_iff_of_nodup hndM hndL).2 (fun f => hmemM _ hbM f)
      exact List.Perm.eq_of_pairwise' hpM hpL hperm
    · rw [hbeyond b (by omega)]
      simp [mtF, hbM]

/-- **The machine level against the faithful step with the paper's tie-break**, for functionals
of the selected (pass) forest, the machine side in its own event order. No distinct-times
hypothesis. -/
theorem machine_faithful_forest_id (G : Multigraph V (Fin m)) (hΓ : ∀ a, IsGrid δ (Γ a))
    (hδ : δ < 1) (hcap : ∀ a, 0 ≤ cap a) {t x : ℝ} (ht : 0 < t) (htx : t ≤ x)
    {T : Finset (Fin m)} (hT : G.IsForest T) (hTr : Tr ⊆ T)
    {M : ℕ} {tb : ℕ → ℕ}
    (htb : ∀ b ≤ M, ∀ f : Fin m, f ∈ (lumpSL idL Γ Tr τ cap t).trees b ↔ tb f = b + 1)
    (hbeyond : ∀ b, M < b → (lumpSL idL Γ Tr τ cap t).trees b = [])
    {K B Ev REC : ℕ} {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, ((lumpSL idL Γ Tr τ cap t).mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) =
      y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) (pos : ℕ) (hw2 : 2 < 2 ^ w)
    (g : ℕ × Finset (Fin m) → ENNReal) (hg : ∀ p, g p ≤ 1) :
    let L := Fintype.card (Fin m) + jx Γ Tr τ t x * Fintype.card (Fin m)
    let r := levelR K B y d L
    let P : ℕ × List ℕ → Prop := fun q => Fits (lumpSL idL Γ Tr τ cap t) Ev REC q.2
    let gM : Option (ℕ × List ℕ) → ENNReal := fun o =>
      o.elim 0 fun q => g (q.1, forest G q.1 (evsOf (machS (lumpSL idL Γ Tr τ cap t) tb M) q.2))
    let ε := coins (CountSamplerProgram.Bad r pos (2 ^ w - 2)) +
      Probability.Ex (levelLaw (lumpSL idL Γ Tr τ cap t) K hK0 L)
        (fun q => ({q | ¬ Fits (lumpSL idL Γ Tr τ cap t) Ev REC q.2} : Set _).indicator
          1 q) +
      ENNReal.ofReal (∑ a, cap a * t)
    let algY := ∫⁻ ω, (K : ENNReal)⁻¹ * ∑ i ∈ Finset.range K,
      g (i, forest G i (evAlgL idL Γ Tr τ ω x)) ∂(cellLaw Γ cap)
    ∫⁻ o, gM o ∂(coins.map
        (gOut r pos (2 ^ w - 2) P)) ≤ algY + ε ∧
      algY ≤ ∫⁻ o, gM o ∂(coins.map
        (gOut r pos (2 ^ w - 2) P)) + ε := by
  intro L r P gM ε algY
  have key := machine_faithfulL (w := w) mem_idL hΓ hδ hcap ht htx (K := K) (B := B) (Ev := Ev)
    (REC := REC) hy hd hm hK0 hK pos hw2 (fun p => g (p.1, forest G p.1 p.2)) (fun _ => hg _)
  have hgM : gM = fun o => o.elim 0 fun q =>
      (fun p : ℕ × List (Event (Fin m)) => g (p.1, forest G p.1 p.2))
        (q.1, evsOf (lumpSL idL Γ Tr τ cap t) q.2) := by
    funext o
    cases o with
    | none => rfl
    | some q =>
      simp only [gM, Option.elim]
      rw [forest_machS_eq_id G hT hTr htb hbeyond]
  rw [hgM]
  exact key

end EdgeId

end

end ExactMinCut.Section09.TieBreak

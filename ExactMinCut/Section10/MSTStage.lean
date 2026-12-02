import Mathlib
import ExactMinCut.MainTheoremMST
import ExactMinCut.Section10.LevelTables2
import ExactMinCut.Section10.LevelChain
import ExactMinCut.Model.Programs.ConnectedComponents
import ExactMinCut.Model.Programs.Frames
import ExactMinCut.Section06.ScaleChain

/-!
# The initial-tree stage on the machine: Kruskal over the priorities

Paper reference: §9 (after (7)) and Lemma 7.1: the initial tree `T` of the step is a maximum
spanning tree for the priorities `κ_e = 2^{R_e} c_e`, with the integer-identifier tie-break.
`MSTMain.mstSel H K ids ω` is the Kruskal pass over the edges stable-sorted by tree time
`1024K/κ_e` (increasing), ties by the listing `ids`.

## Mathematics

* `befF t a b : t a < t b ∨ (t a = t b ∧ a < b)` on `Fin m`.
* `pairwise_mergeSort_befF`: `(List.finRange m).mergeSort (t · ≤ t ·)` is strictly `befF`-sorted
  (`List.pairwise_mergeSort` plus stability `List.pair_sublist_mergeSort`).
* `rank_sortedT` (**the machine's order equals the merge sort order**): for positive
  denominators `d`, with `t f = T / d f` (`T > 0`), the `r`-th entry of the merge sort has
  `LevelTables2.rank d m = r`; i.e. the ranking sort `sortProg` (which stores edge `x` at
  position `rank d m x`) writes exactly the list `mstSel` feeds to Kruskal.
* `kruskal_take_succ_mem`: the Kruskal pass over a prefix, one element at a time.

## The machine program (`mstStage`), verified

1. `fillLoop`: flags `FB + f := 1` for all `f < m`.
2. `LevelTables.tauProg` (with all flags set): denominators `2^{R_f} c_f` at real `TD + f`.
3. `LevelTables2.sortProg` (identifiers from the identity table at `ORD`): edge of rank `r` at
   `OA + r`.
4. `ConnectedComponents.initLoop`: labels `LB + x := x`.
5. `scanLoop`: for `r < m`: `e := OA[r]`, `a := L[u_e]`, `b := L[v_e]`; if `a = b` then
   `FB + e := 0` else relabel `b ↦ a` (`ConnectedComponents.relabel`).

`mstStage_run`: from priorities `R` at `PB + f`, capacities `Gr.cap` at real `CB + f`, the edge
array (`EdgesIn`, endpoints of `j` at `2j, 2j+1`) and the identity table at `ORD`, for every bit
stream the stage halts with `FB + f = [f ∈ mstSel Gr K (List.finRange m) (R, π)]` (any `π`; only
the priority component is used), word memory unchanged outside `[FB, FB+m)`, `[OA, LB+n)`, real
memory unchanged outside `[TD, TD+m)`, the stream position unchanged, and cost
`≤ (13 Rmax + 60) m + (45 m + 30) m + (21 n + 60) m + 14 n + 15 m + 120`
(ranking sort and quick-find relabelling: `O(m² + nm + m Rmax)`).

## Not done

* The stage is not yet spliced into `LevelChain4.chainL` (between `priProg` and `frontB`, which
  reads the flags at `FB`); the scratch regions `[OA, LB + n)` and real `[TD, TD + m)` must be
  placed where the chain overwrites them anyway.
* The union step is quick-find (`O(n)` per merge), not the near-linear union–find.
-/

namespace ExactMinCut.Section10.MSTStage

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section04
  ExactMinCut.Section09.CountSamplerProgram
open ExactMinCut.Section10.LevelTables2 (bef rank rank_lt rank_lt_rank_iff rank_inj rank_surj
  bef_iff_time sortProg sortProg_sorted)
open scoped List

noncomputable section

/-! ## The order: merge sort by time, ties by identifier -/

section Order

variable {m : ℕ}

/-- `a` before `b`: earlier time, or equal time and smaller identifier. -/
def befF (t : Fin m → ℝ) (a b : Fin m) : Prop := t a < t b ∨ (t a = t b ∧ a < b)

lemma befF_asymm {t : Fin m → ℝ} {a b : Fin m} (h : befF t a b) : ¬ befF t b a := by
  rintro (h' | ⟨e', l'⟩) <;> rcases h with h | ⟨e, l⟩
  · exact lt_asymm h h'
  · rw [e] at h'; exact lt_irrefl _ h'
  · rw [e'] at h; exact lt_irrefl _ h
  · exact lt_asymm l l'

/-- In a duplicate-free list, two elements do not occur in both orders. -/
lemma eq_of_pair_sublist_both {α : Type*} {a b : α} :
    ∀ {S : List α}, S.Nodup → [a, b] <+ S → [b, a] <+ S → a = b
  | [], _, h, _ => by simp at h
  | c :: t, hN, h1, h2 => by
    rw [List.nodup_cons] at hN
    rw [List.sublist_cons_iff] at h1 h2
    rcases h1 with h1 | ⟨r1, e1, s1⟩ <;> rcases h2 with h2 | ⟨r2, e2, s2⟩
    · exact eq_of_pair_sublist_both hN.2 h1 h2
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 e2
      exact absurd (h1.subset (by simp)) hN.1
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 e1
      exact absurd (h2.subset (by simp)) hN.1
    · obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 e1
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 e2
      rfl

lemma pair_sublist_finRange {a b : Fin m} (h : a < b) : [a, b] <+ List.finRange m := by
  have hp : [a, b] <+~ List.finRange m :=
    List.subperm_of_subset (by simp [h.ne]) (fun x _ => List.mem_finRange x)
  obtain ⟨l, hl, hsub⟩ := hp
  have hpl : l.Pairwise (· < ·) := (List.pairwise_lt_finRange m).sublist hsub
  have hab : [a, b].Pairwise (· < ·) := by simp [h]
  have : l = [a, b] := List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => absurd h1 (not_lt.2 h2.le))
    hpl hab hl
  rwa [← this]

/-- **Stability.** The merge sort of the identifiers by time is strictly `befF`-sorted. -/
theorem pairwise_mergeSort_befF (t : Fin m → ℝ) :
    ((List.finRange m).mergeSort (fun a b => decide (t a ≤ t b))).Pairwise (befF t) := by
  set S := (List.finRange m).mergeSort (fun a b => decide (t a ≤ t b)) with hS
  have trans : ∀ a b c : Fin m, decide (t a ≤ t b) → decide (t b ≤ t c) → decide (t a ≤ t c) :=
    fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2
  have total : ∀ a b : Fin m, (decide (t a ≤ t b) || decide (t b ≤ t a)) := fun a b => by
    rcases le_total (t a) (t b) with h | h <;> simp [h]
  have hP := List.pairwise_mergeSort trans total (List.finRange m)
  have hN : S.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_finRange m)
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  have hle : t a ≤ t b := by
    have := hP.sublist hab
    simpa using this
  have hne : a ≠ b := by
    have := hN.sublist hab
    simpa using this
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    by_contra hnl
    have hba : b < a := lt_of_le_of_ne (not_lt.1 hnl) hne.symm
    have h2 : [b, a] <+ S :=
      List.pair_sublist_mergeSort trans total (by simp [heq]) (pair_sublist_finRange hba)
    exact hne (eq_of_pair_sublist_both hN hab h2)

/-- The merge-sorted identifiers. -/
def sortedT (t : Fin m → ℝ) : List (Fin m) :=
  (List.finRange m).mergeSort (fun a b => decide (t a ≤ t b))

lemma length_sortedT (t : Fin m → ℝ) : (sortedT t).length = m := by
  simp [sortedT]

lemma nodup_sortedT (t : Fin m → ℝ) : (sortedT t).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_finRange m)

/-- **The machine's order is the merge-sort order.** If `t f = T / d f` with `T > 0` and all
denominators positive, the `r`-th entry of the merge sort has rank `r` in the ranking sort. -/
theorem rank_sortedT {t : Fin m → ℝ} {d : ℕ → ℝ} {T : ℝ} (hT : 0 < T) (hd : ∀ x, 0 < d x)
    (ht : ∀ f : Fin m, t f = T / d f) (r : ℕ) (hr : r < (sortedT t).length) :
    rank d m ((sortedT t)[r] : ℕ) = r := by
  have hlen := length_sortedT t
  -- the edge of each rank
  have hex : ∀ r : Fin m, ∃ x : Fin m, rank d m x = r := fun r => by
    obtain ⟨x, hx, hxr⟩ := rank_surj (d := d) r.2
    exact ⟨⟨x, hx⟩, hxr⟩
  choose σ hσ using hex
  have hbefF : ∀ x y : Fin m, bef d x y ↔ befF t x y := fun x y => by
    rw [bef_iff_time hT hd, befF, ht, ht, Fin.lt_def]
  set L := List.ofFn σ with hL
  have hσinj : Function.Injective σ := fun i j h => by
    have := hσ i; rw [h, hσ j] at this; exact Fin.ext this.symm
  have hLp : L.Pairwise (befF t) := by
    rw [hL, List.pairwise_ofFn]
    intro i j hij
    rw [← hbefF, ← rank_lt_rank_iff (σ i).2 (σ j).2, hσ, hσ]
    exact hij
  have hLn : L.Nodup := List.nodup_ofFn.2 hσinj
  have hmemL : ∀ x, x ∈ L := fun x => by
    rw [hL, List.mem_ofFn]
    refine ⟨⟨rank d m x, rank_lt x.2⟩, ?_⟩
    exact Fin.ext (rank_inj (σ _).2 x.2 (by rw [hσ]))
  have hperm : L.Perm (sortedT t) :=
    (List.perm_ext_iff_of_nodup hLn (nodup_sortedT t)).2 (fun x => by
      simp only [hmemL x, true_iff]; exact List.mem_mergeSort.2 (List.mem_finRange x))
  have heq : L = sortedT t := List.Perm.eq_of_pairwise
    (fun a b _ _ h1 h2 => absurd h2 (befF_asymm h1)) hLp (pairwise_mergeSort_befF t) hperm
  have hr' : r < m := by omega
  have : (sortedT t)[r] = σ ⟨r, hr'⟩ := by
    simp only [← heq, hL, List.getElem_ofFn]
  rw [this, hσ]

end Order

/-! ## Kruskal over prefixes -/

section KruskalPrefix

variable {n m : ℕ} (Gr : Multigraph (Fin n) (Fin m))

lemma take_succ_eq {α : Type*} (S : List α) {r : ℕ} (hr : r < S.length) :
    S.take (r + 1) = S.take r ++ [S[r]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr]; rfl

open Classical in
/-- One more prefix element: the new element is selected iff its endpoints are not joined;
earlier elements keep their status. -/
lemma kruskal_take_succ {S : List (Fin m)} {r : ℕ} (hr : r < S.length) :
    kruskal Gr (S.take (r + 1)) =
      if Gr.Joined (kruskal Gr (S.take r)) (Gr.ends S[r]).1 (Gr.ends S[r]).2 then
        kruskal Gr (S.take r) else insert S[r] (kruskal Gr (S.take r)) := by
  rw [take_succ_eq S hr, kruskal_snoc]; rfl

lemma not_mem_kruskal_take {S : List (Fin m)} (hN : S.Nodup) {r : ℕ} (hr : r < S.length) :
    S[r] ∉ kruskal Gr (S.take r) := by
  intro h
  have h1 := kruskal_subset Gr _ h
  rw [List.mem_toFinset] at h1
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 h1
  rw [List.getElem_take] at hie
  simp only [List.length_take] at hi
  have := (List.Nodup.getElem_inj_iff hN).1 hie
  omega

/-- Labels representing `F` become, after relabelling `L[v] ↦ L[u]`, labels representing
`insert e F` (`ConnectedComponents.labelsRep_step` for an arbitrary set and edge). -/
lemma labels_insert {M : ℕ → ℕ} {LB : ℕ} {F : Finset (Fin m)} (e : Fin m)
    (h : ∀ x y : Fin n, M (LB + x) = M (LB + y) ↔ Gr.Joined F x y) (x y : Fin n) :
    Programs.relMem M LB (M (LB + (Gr.ends e).1)) (M (LB + (Gr.ends e).2)) n (LB + x) =
      Programs.relMem M LB (M (LB + (Gr.ends e).1)) (M (LB + (Gr.ends e).2)) n (LB + y) ↔
      Gr.Joined (insert e F) x y := by
  have hread : ∀ z : Fin n, Programs.relMem M LB (M (LB + (Gr.ends e).1))
      (M (LB + (Gr.ends e).2)) n (LB + z) =
      if M (LB + z) = M (LB + (Gr.ends e).2) then M (LB + (Gr.ends e).1) else M (LB + z) := by
    intro z
    have := z.2
    simp only [Programs.relMem]
    by_cases hz : M (LB + z) = M (LB + (Gr.ends e).2)
    · rw [ite_eq_left ⟨by omega, by omega, hz⟩, ite_eq_left hz]
    · rw [ite_eq_right (fun h => hz h.2.2), ite_eq_right hz]
  rw [hread, hread, joined_insert_iff]
  exact Programs.relabel_iff (fun z : Fin n => M (LB + z)) (Gr.Joined F) h _ _ x y

end KruskalPrefix

/-! ## The machine stages -/

section Prog

variable {w : ℕ} {p : Program}

open ExactMinCut.Section09.ProcessProgram (setL setRegs)
open ExactMinCut.Section06.ScaleChain (NoFlip pos_frame)

/-! ### Fill: all flags `1` -/

/-- Guard `i < m` (registers `110 = i`, `101 = m`). -/
def fillGuard : Expr := .bin .lt (.reg 110) (.reg 101)

/-- `mem[FB + i] := 1; i += 1` (register `103 = FB`). -/
def fillBody : Stmt :=
  .seq (.store (.bin .add (.reg 103) (.reg 110)) (.const 1))
    (.assign 110 (.bin .add (.reg 110) (.const 1)))

/-- **The flag fill.** -/
def fillLoop : Stmt := .loop fillGuard fillBody

theorem fill_run (hw : 1 ≤ w) {ω : ℕ → Bool} {m FB : ℕ} (hF : FB + m < 2 ^ w) :
    ∀ (k j : ℕ) (st : State), j + k = m → st.regs 110 = j → st.regs 101 = m →
      st.regs 103 = FB →
      ∃ st' c, Run w p fillLoop st ω st' c ∧ (∀ f, j ≤ f → f < m → st'.mem (FB + f) = 1) ∧
        (∀ a, (∀ f, j ≤ f → f < m → a ≠ FB + f) → st'.mem a = st.mem a) ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 15 * k + 4 := by
  have h1 : 1 < 2 ^ w := pow_pos_one hw
  intro k
  induction k with
  | zero =>
    intro j st hjk h110 h101 _
    have hg : fillGuard.eval w st = some 0 := by
      have : ¬ j < m := by omega
      simp [fillGuard, Expr.eval, BinOp.eval, h110, h101, this, (show (0:ℕ) < 2 ^ w by omega)]
    refine ⟨st, _, Run.loop_exit hg, fun f hf hfm => absurd hfm (by omega), fun _ _ => rfl,
      rfl, rfl, ?_⟩
    simp [fillGuard, Expr.size]
  | succ k ih =>
    intro j st hjk h110 h101 h103
    have hjm : j < m := by omega
    set u1 : State :=
      { st with mem := Function.update st.mem (FB + j) 1, touched := st.touch (FB + j) } with hu1
    have q1 : Run w p (.store (.bin .add (.reg 103) (.reg 110)) (.const 1)) st ω u1 5 := by
      have := Run.store (w := w) (p := p) (ω := ω) (st := st)
        (a := .bin .add (.reg 103) (.reg 110)) (e := .const 1) (x := FB + j) (v := 1)
        (by simp [Expr.eval, BinOp.eval, h103, h110, show FB + j < 2 ^ w by omega])
        (by simp [Expr.eval, h1])
      simpa [Expr.size] using this
    set u2 : State := { u1 with regs := Function.update u1.regs 110 (j + 1) } with hu2
    have q2 : Run w p (.assign 110 (.bin .add (.reg 110) (.const 1))) u1 ω u2 4 := by
      have := Run.assign (w := w) (p := p) (r := 110) (ω := ω) (st := u1)
        (e := .bin .add (.reg 110) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, u1, h110, h1, show j + 1 < 2 ^ w by omega])
      simpa [Expr.size] using this
    have rb : Run w p fillBody st ω u2 (5 + 4 + 1) := q1.seq q2
    have hgo : fillGuard.eval w st = some 1 := by
      simp [fillGuard, Expr.eval, BinOp.eval, h110, h101, hjm, h1]
    obtain ⟨st', c', hr', hout', hfr', hrm', hp', hc'⟩ :=
      ih (j + 1) u2 (by omega) (by simp [u2]) (by simp [u2, u1, h101])
        (by simp [u2, u1, h103])
    refine ⟨st', _, Run.loop_iter hgo one_ne_zero rb hr', fun f hf hfm => ?_, fun a ha => ?_,
      by rw [hrm'], by rw [hp'], ?_⟩
    · rcases Nat.eq_or_lt_of_le hf with rfl | hlt
      · rw [hfr' _ (fun g hg _ => by omega)]; simp [u2, u1]
      · exact hout' f hlt hfm
    · rw [hfr' a (fun g hg hgm => ha g (by omega) hgm)]
      simp [u2, u1, Function.update_of_ne (ha j le_rfl hjm)]
    · simp only [fillGuard, Expr.size] at hc' ⊢; omega

/-! ### Frames of the reused `ConnectedComponents` loops -/

open ExactMinCut.Model.Programs (relabel relabelLoop relabel_triple relMem initLoop initMem
  InitInv initLoop_triple initMem_zero)

/-- `ConnectedComponents.relabel` as a run, with real-memory and stream frames. -/
theorem relabel_run {ω : ℕ → Bool} {n LB : ℕ} (hw1 : 1 < 2 ^ w) (hB : LB + n < 2 ^ w)
    (st : State) (h0 : st.regs 0 = n) (h2 : st.regs 2 = LB) :
    ∃ st' c, Run w p relabel st ω st' c ∧ (∀ r, r ≠ 4 → st'.regs r = st.regs r) ∧
      st'.mem = relMem st.mem LB (st.regs 5) (st.regs 6) n ∧ st'.rmem = st.rmem ∧
      st'.pos = st.pos ∧ c ≤ n * 21 + 7 := by
  obtain ⟨N, o, st', c, hex, ⟨ho, hr, hm⟩, hc⟩ :=
    relabel_triple (p := p) (ω := ω) (M := st.mem) (R := st.regs) (a := st.regs 5)
      (b := st.regs 6) hw1 hB h0 h2 rfl rfl st ⟨fun _ _ => rfl, rfl⟩
  subst ho
  exact ⟨st', c, ⟨N, hex⟩, hr, hm,
    rmem_frame N _ _ _ _ _ hex (by simp [relabel, relabelLoop, Stmt.RStores]),
    pos_frame N _ _ _ _ _ hex (by simp [relabel, relabelLoop, NoFlip]), hc⟩

/-- `ConnectedComponents.initLoop` (from `x = 0`) as a run: labels `LB + x := x`. -/
theorem init_run {ω : ℕ → Bool} {n LB : ℕ} (hw1 : 1 < 2 ^ w) (hB : LB + n < 2 ^ w)
    (st : State) (h0 : st.regs 0 = n) (h2 : st.regs 2 = LB) (h4 : st.regs 4 = 0) :
    ∃ st' c, Run w p initLoop st ω st' c ∧ (∀ r, r ≠ 4 → st'.regs r = st.regs r) ∧
      st'.mem = initMem st.mem LB n ∧ st'.rmem = st.rmem ∧
      st'.pos = st.pos ∧ c ≤ n * 14 + 4 := by
  obtain ⟨N, o, st', c, hex, ⟨ho, -, hr, -, hm⟩, hc⟩ :=
    initLoop_triple (p := p) (ω := ω) (M := st.mem) (R := st.regs) hw1 hB h0 h2 n st
      ⟨le_rfl, fun _ _ => rfl, by rw [h4]; omega, by rw [Nat.sub_self, initMem_zero]⟩
  subst ho
  refine ⟨st', c, ⟨N, hex⟩, hr, by rw [hm, Nat.sub_zero],
    rmem_frame N _ _ _ _ _ hex (by simp [initLoop, Stmt.RStores]),
    pos_frame N _ _ _ _ _ hex (by simp [initLoop, NoFlip]), hc⟩


/-! ### The Kruskal scan -/

/-- Guard `r < m` (registers `100 = r`, `101 = m`). -/
def scanGuard : Expr := .bin .lt (.reg 100) (.reg 101)

/-- The edge at sorted position `r`: `OA[r]` (register `102 = OA`). -/
def eA : Expr := .load (.bin .add (.reg 102) (.reg 100))

/-- The label of the first endpoint of edge `e` (register `104`): `L[mem[2e]]`. -/
def uA : Expr := .load (.bin .add (.reg 2) (.load (.bin .mul (.const 2) (.reg 104))))

/-- The label of the second endpoint: `L[mem[2e+1]]`. -/
def vA : Expr :=
  .load (.bin .add (.reg 2) (.load (.bin .add (.bin .mul (.const 2) (.reg 104)) (.const 1))))

/-- The join test and its two branches: drop the edge (`FB[e] := 0`) or merge the classes. -/
def joinS : Stmt :=
  .cond (.bin .eq (.reg 5) (.reg 6)) (.store (.bin .add (.reg 103) (.reg 104)) (.const 0)) relabel

/-- One sorted edge: `e := OA[r]; a := L[u_e]; b := L[v_e]; joinS; r += 1`. -/
def scanBody : Stmt :=
  .seq (.assign 104 eA) <| .seq (.assign 5 uA) <| .seq (.assign 6 vA) <|
  .seq joinS (.assign 100 (.bin .add (.reg 100) (.const 1)))

/-- **The Kruskal scan** over the sorted array. -/
def scanLoop : Stmt := .loop scanGuard scanBody

lemma relMem_out {M : ℕ → ℕ} {B a b i x : ℕ} (h : x < B ∨ B + i ≤ x) :
    relMem M B a b i x = M x := by
  simp only [relMem]; split_ifs with h'
  · omega
  · rfl

set_option maxHeartbeats 800000 in
/-- **The scan, run.** Invariant with `j` sorted edges processed (`F = kruskal (S.take j)`): the
flag of `f` is `0` iff `f` is processed (`ρ f < j`) and not selected; the labels represent `F`. -/
theorem scan_run (hw : 1 ≤ w) {ω : ℕ → Bool} {n m : ℕ} (Gr : Multigraph (Fin n) (Fin m))
    {S : List (Fin m)} (hS : S.length = m) (hN : S.Nodup) {ρ : Fin m → ℕ}
    (hρ : ∀ i (hi : i < S.length), ρ S[i] = i) (hρinj : ∀ f g, ρ f = ρ g → f = g)
    {FB OA LB : ℕ} {M0 : ℕ → ℕ}
    (hEF : 2 * m ≤ FB) (hFO : FB + m ≤ OA) (hOL : OA + m ≤ LB) (hLw : LB + n < 2 ^ w)
    (hE0 : Programs.EdgesIn Gr M0) (hO0 : ∀ i (hi : i < S.length), M0 (OA + i) = S[i]) :
    ∀ (k j : ℕ) (st : State), j + k = m → st.regs 100 = j → st.regs 101 = m →
      st.regs 102 = OA → st.regs 103 = FB → st.regs 0 = n → st.regs 2 = LB →
      (∀ a, (a < FB ∨ (FB + m ≤ a ∧ a < LB) ∨ LB + n ≤ a) → st.mem a = M0 a) →
      (∀ f : Fin m, st.mem (FB + f) = if ρ f < j ∧ f ∉ kruskal Gr (S.take j) then 0 else 1) →
      (∀ x y : Fin n, st.mem (LB + x) = st.mem (LB + y) ↔
        Gr.Joined (kruskal Gr (S.take j)) x y) →
      ∃ st' c, Run w p scanLoop st ω st' c ∧
        (∀ f : Fin m, st'.mem (FB + f) = if ρ f < m ∧ f ∉ kruskal Gr S then 0 else 1) ∧
        (∀ a, (a < FB ∨ (FB + m ≤ a ∧ a < LB) ∨ LB + n ≤ a) → st'.mem a = M0 a) ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ (21 * n + 60) * k + 4 := by
  have h1 : 1 < 2 ^ w := pow_pos_one hw
  intro k
  induction k with
  | zero =>
    intro j st hjk h100 h101 _ _ _ _ hfr hfl _
    have hg : scanGuard.eval w st = some 0 := by
      have : ¬ j < m := by omega
      simp [scanGuard, Expr.eval, BinOp.eval, h100, h101, this, (show (0:ℕ) < 2 ^ w by omega)]
    have hjS : S.take j = S := List.take_of_length_le (by omega)
    refine ⟨st, _, Run.loop_exit hg, fun f => ?_, hfr, rfl, rfl, ?_⟩
    · rw [hfl f, hjS, show j = m by omega]
    · simp [scanGuard, Expr.size]
  | succ k ih =>
    intro j st hjk h100 h101 h102 h103 h0 h2 hfr hfl hlab
    have hjm : j < m := by omega
    have hjS : j < S.length := by omega
    set e := S[j] with he
    set F := kruskal Gr (S.take j) with hF
    set u := (Gr.ends e).1 with hu
    set v := (Gr.ends e).2 with hv
    have hn : 0 < n := Fin.pos u
    have h2w : 2 < 2 ^ w := by omega
    have he2 : 2 * (e : ℕ) + 1 < 2 * m := by have := e.2; omega
    have hme : st.mem (OA + j) = e := by
      rw [hfr _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hO0 j hjS]
    have hmu : st.mem (2 * e) = u := by
      rw [hfr _ (Or.inl (by omega))]; exact (hE0 e).1
    have hmv : st.mem (2 * e + 1) = v := by
      rw [hfr _ (Or.inl (by omega))]; exact (hE0 e).2
    have hLu : LB + (u : ℕ) < 2 ^ w := by have := u.2; omega
    have hLv : LB + (v : ℕ) < 2 ^ w := by have := v.2; omega
    set a := st.mem (LB + u) with ha
    set b := st.mem (LB + v) with hb
    -- 1. the edge
    set u1 : State := { st with regs := Function.update st.regs 104 e } with hu1
    have q1 : Run w p (.assign 104 eA) st ω u1 (eA.size + 1) :=
      Run.assign (by simp [eA, Expr.eval, BinOp.eval, h102, h100, hme,
        show OA + j < 2 ^ w by omega])
    -- 2. the labels of the endpoints
    set u2 : State := { u1 with regs := Function.update u1.regs 5 a } with hu2
    have q2 : Run w p (.assign 5 uA) u1 ω u2 (uA.size + 1) :=
      Run.assign (by simp [uA, Expr.eval, BinOp.eval, u1, h2, h2w, hmu, hLu, a,
        show 2 * (e : ℕ) < 2 ^ w by omega])
    set u3 : State := { u2 with regs := Function.update u2.regs 6 b } with hu3
    have q3 : Run w p (.assign 6 vA) u2 ω u3 (vA.size + 1) :=
      Run.assign (by simp [vA, Expr.eval, BinOp.eval, u2, u1, h2, h2w, hmv, hLv, b, h1,
        show 2 * (e : ℕ) < 2 ^ w by omega, show 2 * (e : ℕ) + 1 < 2 ^ w by omega])
    have hm3 : u3.mem = st.mem := rfl
    have hr3 : ∀ r, r ≠ 104 → r ≠ 5 → r ≠ 6 → u3.regs r = st.regs r := fun r x y z => by
      simp [u3, u2, u1, Function.update_of_ne x, Function.update_of_ne y, Function.update_of_ne z]
    have hab : a = b ↔ Gr.Joined F u v := hlab u v
    have hkr := kruskal_take_succ Gr (S := S) hjS
    have hnot : e ∉ F := not_mem_kruskal_take Gr hN hjS
    have hρe : ρ e = j := hρ j hjS
    have hρne : ∀ f : Fin m, f ≠ e → ρ f ≠ j := fun f hf h => hf (hρinj f e (by rw [h, hρe]))
    -- 3. the join test
    obtain ⟨u4, c4, q4, hr4, hfr4, hfl4, hlab4, hrm4, hp4, hc4⟩ : ∃ u4 c4,
        Run w p joinS u3 ω u4 c4 ∧ (∀ r, r ≠ 4 → u4.regs r = u3.regs r) ∧
        (∀ a, (a < FB ∨ (FB + m ≤ a ∧ a < LB) ∨ LB + n ≤ a) → u4.mem a = M0 a) ∧
        (∀ f : Fin m, u4.mem (FB + f) =
          if ρ f < j + 1 ∧ f ∉ kruskal Gr (S.take (j + 1)) then 0 else 1) ∧
        (∀ x y : Fin n, u4.mem (LB + x) = u4.mem (LB + y) ↔
          Gr.Joined (kruskal Gr (S.take (j + 1))) x y) ∧
        u4.rmem = st.rmem ∧ u4.pos = st.pos ∧ c4 ≤ 21 * n + 20 := by
      by_cases hj : a = b
      · -- joined: drop the edge
        have hJ : Gr.Joined F u v := hab.1 hj
        replace hkr : kruskal Gr (S.take (j + 1)) = F := by
          rw [hkr]; split_ifs with hx
          · rfl
          · exact absurd hJ hx
        have hg : (Expr.bin .eq (.reg 5) (.reg 6)).eval w u3 = some 1 := by
          simp [Expr.eval, BinOp.eval, u3, u2, hj, h1]
        set u4 : State := { u3 with mem := Function.update u3.mem (FB + e) 0,
                                    touched := u3.touch (FB + e) } with hu4
        have qs : Run w p (.store (.bin .add (.reg 103) (.reg 104)) (.const 0)) u3 ω u4
            ((Expr.bin .add (.reg 103) (.reg 104)).size + (Expr.const 0).size + 1) :=
          Run.store (by simp [Expr.eval, BinOp.eval, u3, u2, u1, h103,
              show FB + (e : ℕ) < 2 ^ w by omega])
            (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega])
        refine ⟨u4, _, Run.cond hg (by simpa using qs), fun r _ => rfl, fun x hx => ?_,
          fun f => ?_, fun x y => ?_, rfl, rfl, ?_⟩
        · have hxe : x ≠ FB + e := by have := e.2; omega
          simp only [u4, Function.update_of_ne hxe, hm3]; exact hfr x hx
        · rw [hkr]
          by_cases hfe : f = e
          · rw [hfe]; simp [u4, hρe]; exact hnot
          · have hne : FB + (f : ℕ) ≠ FB + e := fun h => hfe (Fin.ext (by omega))
            simp only [u4, Function.update_of_ne hne, hm3, hfl f]
            have := hρne f hfe
            congr 1
            apply propext; constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩
        · have hx : LB + (x : ℕ) ≠ FB + e := by have := e.2; omega
          have hy : LB + (y : ℕ) ≠ FB + e := by have := e.2; omega
          simp only [u4, Function.update_of_ne hx, Function.update_of_ne hy, hm3, hkr]
          exact hlab x y
        · simp [Expr.size]
      · -- not joined: merge the classes
        have hJ : ¬ Gr.Joined F u v := fun h => hj (hab.2 h)
        replace hkr : kruskal Gr (S.take (j + 1)) = insert e F := by
          rw [hkr]; split_ifs with hx
          · exact absurd hx hJ
          · rfl
        have hg : (Expr.bin .eq (.reg 5) (.reg 6)).eval w u3 = some 0 := by
          simp [Expr.eval, BinOp.eval, u3, u2, hj, show (0:ℕ) < 2 ^ w by omega]
        obtain ⟨u4, c4, q4, hr4, hm4, hrm4, hp4, hc4⟩ := relabel_run (p := p) (ω := ω) h1 hLw u3
          (by rw [hr3 0 (by norm_num) (by norm_num) (by norm_num), h0])
          (by rw [hr3 2 (by norm_num) (by norm_num) (by norm_num), h2])
        have h5 : u3.regs 5 = a := by simp [u3, u2]
        have h6 : u3.regs 6 = b := by simp [u3]
        rw [h5, h6, hm3] at hm4
        refine ⟨u4, _, Run.cond hg (by simpa using q4), hr4, fun x hx => ?_, fun f => ?_,
          fun x y => ?_, hrm4, hp4, ?_⟩
        · rw [hm4, relMem_out (by omega)]; exact hfr x hx
        · rw [hm4, relMem_out (by have := f.2; omega), hfl f, hkr]
          by_cases hfe : f = e
          · rw [hfe]; simp [hρe]
          · have := hρne f hfe
            have hmi : f ∈ insert e F ↔ f ∈ F := by rw [Finset.mem_insert]; tauto
            simp only [hmi]
            congr 1
            apply propext; constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩
        · rw [hm4, hkr]
          exact labels_insert Gr e hlab x y
        · simp only [Expr.size]; omega
    -- 4. next position
    set u5 : State := { u4 with regs := Function.update u4.regs 100 (j + 1) } with hu5
    have h100' : u4.regs 100 = j := by
      rw [hr4 100 (by norm_num), hr3 100 (by norm_num) (by norm_num) (by norm_num), h100]
    have q5 : Run w p (.assign 100 (.bin .add (.reg 100) (.const 1))) u4 ω u5
        ((Expr.bin .add (.reg 100) (.const 1)).size + 1) :=
      Run.assign (by simp [Expr.eval, BinOp.eval, h100', h1, show j + 1 < 2 ^ w by omega])
    have rb := q1.seq (q2.seq (q3.seq (q4.seq q5)))
    have hgo : scanGuard.eval w st = some 1 := by
      simp [scanGuard, Expr.eval, BinOp.eval, h100, h101, hjm, h1]
    have g5 : ∀ r, r ≠ 100 → r ≠ 4 → r ≠ 104 → r ≠ 5 → r ≠ 6 → u5.regs r = st.regs r :=
      fun r a b c d e' => by
        simp only [u5, Function.update_of_ne a]; rw [hr4 r b, hr3 r c d e']
    obtain ⟨st', c', hr', hfl', hfr', hrm', hp', hc'⟩ :=
      ih (j + 1) u5 (by omega) (by simp [u5])
        (by rw [g5 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h101])
        (by rw [g5 102 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h102])
        (by rw [g5 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h103])
        (by rw [g5 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h0])
        (by rw [g5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h2])
        hfr4 hfl4 hlab4
    refine ⟨st', _, Run.loop_iter hgo one_ne_zero rb hr', hfl', hfr', by rw [hrm', ← hrm4],
      by rw [hp', ← hp4], ?_⟩
    simp only [scanGuard, eA, uA, vA, Expr.size] at hc' hc4 ⊢
    nlinarith [hc', hc4]


/-! ### The whole stage -/

open ExactMinCut.Section10.LevelTables (tauProg tau_run)

/-- Registers of the fill. -/
def fillRegs (m FB : ℕ) : List (ℕ × ℕ) := [(110, 0), (101, m), (103, FB)]

/-- Registers of `LevelTables.tauProg` (flags at `FB`, all `1`). -/
def tauRegsM (m FB CB PB TD : ℕ) : List (ℕ × ℕ) :=
  [(80, 0), (81, m), (82, FB), (83, CB), (84, PB), (85, TD)]

/-- Registers of `LevelTables2.sortProg` (denominators at `TD`, identifiers at `ORD`). -/
def sortRegsM (m TD ORD OA : ℕ) : List (ℕ × ℕ) := [(90, 0), (91, m), (92, TD), (93, ORD), (94, OA)]

/-- Registers of the label initialisation. -/
def initRegs (n LB : ℕ) : List (ℕ × ℕ) := [(0, n), (2, LB), (4, 0)]

/-- Registers of the scan. -/
def scanRegs (m OA FB : ℕ) : List (ℕ × ℕ) := [(100, 0), (101, m), (102, OA), (103, FB)]

/-- **The initial-tree stage.** Fill the flags, write the denominators `2^{R_f} c_f`, rank-sort
the edges by them (identifier tie-break), initialise the labels, and scan in sorted order. -/
def mstStage (n m FB CB PB ORD OA LB TD : ℕ) : Stmt :=
  .seq (setL (fillRegs m FB)) <| .seq fillLoop <|
  .seq (setL (tauRegsM m FB CB PB TD)) <| .seq tauProg <|
  .seq (setL (sortRegsM m TD ORD OA)) <| .seq sortProg <|
  .seq (setL (initRegs n LB)) <| .seq initLoop <|
  .seq (setL (scanRegs m OA FB)) scanLoop

set_option maxHeartbeats 1600000 in
/-- **The initial-tree stage, run.** Edges `Fin m` on vertices `Fin n`; priorities `R f` at
`PB + f` (bounded by `Rmax`), capacities `Gr.cap f > 0` at real `CB + f`, the edge array
(`EdgesIn`: endpoints of `j` at `2j, 2j+1`) and the identity table at `ORD`. For every bit stream
the stage halts with the flag at `FB + f` equal to `[f ∈ mstSel Gr K (List.finRange m) (R, π)]`
for every `π` (the tree uses only the priorities `ω.1 = R`); word memory is unchanged outside
`[FB, FB + m)` and `[OA, LB + n)` (so the priorities, the edge array and `ORD` are preserved), real
memory outside `[TD, TD + m)` (so the capacities are preserved), and the stream position. -/
theorem mstStage_run (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} (Gr : Multigraph (Fin n) (Fin m))
    {K : ℕ} (hK : 0 < K) (hcap : ∀ f, 0 < Gr.cap f)
    {FB CB PB ORD OA LB TD Rmax : ℕ} {R : Fin m → ℕ} (st : State)
    (hRm : Rmax < 2 ^ w) (hR : ∀ f, R f ≤ Rmax)
    (hPB : ∀ f : Fin m, st.mem (PB + f) = R f)
    (hCB : ∀ f : Fin m, st.rmem (CB + f) = Gr.cap f)
    (edges : Programs.EdgesIn Gr st.mem) (ord : ∀ j, j < m → st.mem (ORD + j) = j)
    (hEO : 2 * m ≤ ORD) (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPO : PB + m ≤ OA)
    (hOL : OA + m ≤ LB) (hLw : LB + n < 2 ^ w) (hCT : CB + m ≤ TD) (hTw : TD + m < 2 ^ w) :
    ∃ st' c, Run w p (mstStage n m FB CB PB ORD OA LB TD) st ω st' c ∧
      (∀ (π : Fin m → Fin m) (f : Fin m), st'.mem (FB + f) =
        if f ∈ MSTMain.mstSel Gr K (List.finRange m) (R, π) then 1 else 0) ∧
      (∀ a, (a < FB ∨ (FB + m ≤ a ∧ a < OA) ∨ LB + n ≤ a) → st'.mem a = st.mem a) ∧
      (∀ a, (a < TD ∨ TD + m ≤ a) → st'.rmem a = st.rmem a) ∧
      st'.pos = st.pos ∧
      c ≤ (13 * Rmax + 60) * m + (45 * m + 30) * m + (21 * n + 60) * m + 14 * n + 15 * m +
        120 := by
  have hw1 : 1 ≤ w := by omega
  have h1 := pow_pos_one hw1
  have hmw : m < 2 ^ w := by omega
  -- the denominators and the sorted list
  set Rn : ℕ → ℕ := fun f => if h : f < m then R ⟨f, h⟩ else 0 with hRn
  have hRnle : ∀ f, Rn f ≤ Rmax := fun f => by
    simp only [hRn]; split_ifs
    · exact hR _
    · exact Nat.zero_le _
  set d : ℕ → ℝ := fun x => if h : x < m then 2 ^ R ⟨x, h⟩ * Gr.cap ⟨x, h⟩ else 1 with hd
  have hdpos : ∀ x, 0 < d x := fun x => by
    simp only [hd]; split_ifs
    · exact mul_pos (pow_pos two_pos _) (hcap _)
    · exact one_pos
  set t : Fin m → ℝ := fun f => 1024 * (K : ℝ) / (2 ^ R f * Gr.cap f) with htdef
  have hT : (0 : ℝ) < 1024 * K := by positivity
  have ht : ∀ f : Fin m, t f = 1024 * K / d f := fun f => by simp [htdef, hd, f.2]
  set S := sortedT t with hSdef
  have hSl : S.length = m := length_sortedT t
  have hrS : ∀ i (hi : i < S.length), rank d m (S[i] : ℕ) = i :=
    fun i hi => rank_sortedT hT hdpos ht i hi
  -- 1. fill
  have q1 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (fillRegs m FB) st (by
      intro x hx; simp only [fillRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp <;> omega)
  set s1 : State := { st with regs := setRegs st.regs (fillRegs m FB) } with hs1
  obtain ⟨s2, c2, q2, hfill, hfr2, hrm2, hp2, hc2⟩ :=
    fill_run (p := p) (ω := ω) hw1 (show FB + m < 2 ^ w by omega) m 0 s1 (by omega)
      (by simp [s1, fillRegs, setRegs]) (by simp [s1, fillRegs, setRegs])
      (by simp [s1, fillRegs, setRegs])
  have hm2 : ∀ a, (a < FB ∨ FB + m ≤ a) → s2.mem a = st.mem a := fun a ha =>
    hfr2 a (fun f _ hf => by omega)
  -- 2. denominators
  have q3 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (tauRegsM m FB CB PB TD) s2 (by
      intro x hx; simp only [tauRegsM, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s3 : State := { s2 with regs := setRegs s2.regs (tauRegsM m FB CB PB TD) } with hs3
  obtain ⟨s4, c4, q4, hTD4, hfr4, hm4, hp4, hc4⟩ :=
    tau_run (p := p) (ω := ω) (m := m) (FB := FB) (CB := CB) (PB := PB) (TD := TD)
      (fl := fun _ => 1) (R := Rn) (c := fun f => st.rmem (CB + f)) hw1 hRm hRnle
      (by omega) (by omega) (by omega) hTw (fun f f' hf hf' => by omega) m 0 s3 (by omega)
      (by simp [s3, tauRegsM, setRegs]) (by simp [s3, tauRegsM, setRegs])
      (by simp [s3, tauRegsM, setRegs]) (by simp [s3, tauRegsM, setRegs])
      (by simp [s3, tauRegsM, setRegs]) (by simp [s3, tauRegsM, setRegs])
      (fun f _ hf => ⟨by simp only [s3]; exact hfill f (Nat.zero_le _) hf,
        by simp only [s3]; rw [hm2 _ (by omega), hPB ⟨f, hf⟩]; simp [hRn, hf],
        by simp only [s3]; rw [hrm2]⟩)
  have hd4 : ∀ x, x < m → s4.rmem (TD + x) = d x := fun x hx => by
    rw [hTD4 x (Nat.zero_le _) hx]
    simp [hd, hRn, hx, hCB ⟨x, hx⟩]
  -- 3. sort
  have q5 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (sortRegsM m TD ORD OA) s4 (by
      intro x hx; simp only [sortRegsM, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s5 : State := { s4 with regs := setRegs s4.regs (sortRegsM m TD ORD OA) } with hs5
  obtain ⟨s6, c6, q6, hsort, -, hfr6, hrm6, hp6, hc6⟩ :=
    sortProg_sorted (p := p) (ω := ω) (d := d) (idf := id) (k := m) (DA := TD) (IA := ORD)
      (OA := OA) hw hmw hTw (by omega) (by omega) (fun x r hx hr => by omega) s5
      (by simp [s5, sortRegsM, setRegs]) (by simp [s5, sortRegsM, setRegs])
      (by simp [s5, sortRegsM, setRegs]) (by simp [s5, sortRegsM, setRegs])
      (by simp [s5, sortRegsM, setRegs])
      (fun x hx => by simp only [s5]; exact hd4 x hx)
      (fun x hx => by simp only [s5]; rw [hm4, hm2 _ (by omega)]; simpa using ord x hx)
  have hO6 : ∀ i (hi : i < S.length), s6.mem (OA + i) = S[i] := fun i hi => by
    obtain ⟨x, hx, hxr, hxm⟩ := hsort i (by omega)
    rw [hxm]
    have := rank_inj (d := d) hx (S[i]).2 (by rw [hxr, hrS i hi])
    simp [this]
  have hm6 : ∀ a, (a < OA ∨ OA + m ≤ a) → (a < FB ∨ FB + m ≤ a) → s6.mem a = st.mem a :=
    fun a ha hb => by
      rw [hfr6 a (fun r _ => by omega)]; simp only [s5]; rw [hm4]; simp only [s3]
      exact hm2 a hb
  -- 4. labels
  have q7 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (initRegs n LB) s6 (by
      intro x hx; simp only [initRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp <;> omega)
  set s7 : State := { s6 with regs := setRegs s6.regs (initRegs n LB) } with hs7
  obtain ⟨s8, c8, q8, hr8, hm8, hrm8, hp8, hc8⟩ :=
    init_run (p := p) (ω := ω) (show 1 < 2 ^ w by omega) hLw s7
      (by simp [s7, initRegs, setRegs]) (by simp [s7, initRegs, setRegs])
      (by simp [s7, initRegs, setRegs])
  -- 5. scan
  have q9 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (scanRegs m OA FB) s8 (by
      intro x hx; simp only [scanRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s9 : State := { s8 with regs := setRegs s8.regs (scanRegs m OA FB) } with hs9
  have hM9 : ∀ a, (a < LB ∨ LB + n ≤ a) → s9.mem a = s6.mem a := fun a ha => by
    simp only [s9]; rw [hm8]; simp only [initMem, s7]; rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  have h9r : ∀ r, r ≠ 4 → r ≠ 100 → r ≠ 101 → r ≠ 102 → r ≠ 103 → s9.regs r = s7.regs r :=
    fun r a b c d' e' => by
      simp only [s9, scanRegs, setRegs, List.foldl, Function.update_of_ne b,
        Function.update_of_ne c, Function.update_of_ne d', Function.update_of_ne e']
      exact hr8 r a
  obtain ⟨s10, c10, q10, hfl10, hfr10, hrm10, hp10, hc10⟩ :=
    scan_run (p := p) (ω := ω) hw1 Gr hSl (nodup_sortedT t) (ρ := fun f => rank d m f) hrS
      (fun f g h => Fin.ext (rank_inj f.2 g.2 h)) (FB := FB) (OA := OA) (LB := LB) (M0 := s9.mem) (by omega) (by omega) hOL hLw
      (fun j => by
        have := j.2
        rw [hM9 _ (by omega), hM9 _ (by omega), hm6 _ (by omega) (by omega),
          hm6 _ (by omega) (by omega)]
        exact edges j)
      (fun i hi => by rw [hM9 _ (by omega)]; exact hO6 i hi)
      m 0 s9 (by omega) (by simp [s9, scanRegs, setRegs]) (by simp [s9, scanRegs, setRegs])
      (by simp [s9, scanRegs, setRegs]) (by simp [s9, scanRegs, setRegs])
      (by rw [h9r 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
          simp [s7, initRegs, setRegs])
      (by rw [h9r 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
          simp [s7, initRegs, setRegs])
      (fun _ _ => rfl)
      (fun f => by
        rw [hM9 _ (by omega), hfr6 _ (fun r _ => by omega)]
        simp only [s5]; rw [hm4]; simp only [s3]
        rw [hfill f (Nat.zero_le _) f.2]; simp)
      (fun x y => by
        have hx := x.2
        have hy := y.2
        simp only [List.take_zero, kruskal, List.foldl_nil]
        rw [Programs.joined_empty']
        simp only [s9]; rw [hm8]; simp only [initMem]
        rw [ite_eq_left_iff.2 (fun h => absurd ⟨by omega, by omega⟩ h),
          ite_eq_left_iff.2 (fun h => absurd ⟨by omega, by omega⟩ h), Fin.ext_iff]
        omega)
  refine ⟨s10, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq
    (q9.seq q10)))))))), fun π f => ?_, fun a ha => ?_, fun a ha => ?_, ?_, ?_⟩
  · rw [hfl10 f]
    have hmst : MSTMain.mstSel Gr K (List.finRange m) (R, π) = kruskal Gr S := rfl
    rw [hmst]
    have : rank d m f < m := rank_lt f.2
    by_cases hf : f ∈ kruskal Gr S <;> simp [hf, this]
  · rw [hfr10 a (by omega), hM9 a (by omega), hm6 a (by omega) (by omega)]
  · rw [hrm10]; simp only [s9]; rw [hrm8]; simp only [s7]; rw [hrm6]; simp only [s5]
    rw [hfr4 a (fun f _ hf => by omega)]; simp only [s3]; rw [hrm2]
  · rw [hp10]; simp only [s9]; rw [hp8]; simp only [s7]; rw [hp6]; simp only [s5]
    rw [hp4]; simp only [s3]; rw [hp2]
  · have e1 : (fillRegs m FB).length = 3 := rfl
    have e2 : (tauRegsM m FB CB PB TD).length = 6 := rfl
    have e3 : (sortRegsM m TD ORD OA).length = 5 := rfl
    have e4 : (initRegs n LB).length = 3 := rfl
    have e5 : (scanRegs m OA FB).length = 4 := rfl
    rw [e1, e2, e3, e4, e5]
    omega

end Prog

end

end ExactMinCut.Section10.MSTStage

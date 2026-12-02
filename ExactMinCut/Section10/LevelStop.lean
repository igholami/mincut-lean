import Mathlib
import ExactMinCut.Section10.LevelForest
import ExactMinCut.MainTheoremStop
import ExactMinCut.Model.Programs.Frames

/-!
# The machine's stopping test for the §10 level

Paper reference: Algorithm 2, step 4: "Select the first complete physical time meeting the
component bound in the last MST" — i.e. the first batch boundary at which partition `K − 1` has at
most `qc` components (`StopMain.Meet`).

**What this file proves.**
* **Component count from the union–find encoding** (`compCount_eq_roots`, `cnt_eq_roots`): in a
  union–find block whose classes are the components of an edge set (as `EncU` / `UFRep` store every
  partition), the number of components is the number of roots `x < n` with `parent x = x`.
* **The machine test** `rcProg`: one pass over the parent block of a partition counting the roots,
  then a comparison with a word threshold `Q1`. `rcProg_triple`: it halts with the root count in
  register 121 and the flag `[count < Q1]` in register 124, changes only registers 120, 121, 124,
  at cost `≤ n·(… ) + …`.
* **The test decides `Meet`** (`meet_iff_lt`, `rcProg_meet`): with `Q1 = ⌈qc⌉₊ + 1` (`qc ≥ 0`), run
  on a memory encoding state `st` (`UFRep … (joinedAt G st)`), the flag is `1` iff
  `Meet G K qc st`.
* **The stopping index** (`stop_eq_bselS`): stopping at the first boundary whose flag is `1` gives
  exactly the slot model's selected batch `StopMain.bselS`; at that batch the verified recording run
  (`LevelForest.recAll_selF` with `Mh := bselS …`) writes exactly the selected forest
  `selF G S hs (bselS …) i` (`sel_forest`).

**Not covered** (stated honestly).
* A single machine loop that, batch by batch, runs the union–find steps of one batch and then
  `rcProg`, stopping at the first meeting boundary. The pieces (per-boundary encoding from
  `recAll_triple`, the test, the index identity) are proved; the batch-wise loop over the event
  array (it needs the per-batch event offsets from the event generator) is not written.
* The `Close` statement between the machine level with stopping and the faithful stop-exact step
  (`StopExact`). On the slot side the selected state is `StopMain.selSt`; the algorithm side is
  related to it state-wise by `StopMain.selStA_eq_seq` (with the coupling error `Σ c_a t`), but the
  *forest*-level (event-list-level) version of that identity, needed because the selected forest
  depends on the list and not only on the state, is not proved here.
-/

namespace ExactMinCut.Section10.LevelStop

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Model
  ExactMinCut.Model.Programs

noncomputable section

/-! ### Components from roots -/

section Roots

open ExactMinCut.Section08.UnionFind

variable {n : ℕ} {P d : ℕ → ℕ}

/-- The roots `x < n` of a parent array. -/
def roots (n : ℕ) (P : ℕ → ℕ) : Finset ℕ := (range n).filter fun x => P x = x

lemma image_rt_eq_roots (hs : Shape n P d) :
    (univ : Finset (Fin n)).image (fun x : Fin n => UnionFind.rt P d x) = roots n P := by
  ext r
  simp only [mem_image, mem_univ, true_and, roots, mem_filter, mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rt_lt hs x.2, rt_root hs x.2⟩
  · rintro ⟨hr, hP⟩
    exact ⟨⟨r, hr⟩, rt_of_root hs hr hP⟩

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Components = roots.** If the classes of a union–find block are the components of `F`, the
number of components of `F` is the number of roots. -/
theorem compCount_eq_roots (G : Multigraph (Fin n) E) (F : Finset E) (hs : Shape n P d)
    (hJ : ∀ x y : Fin n, UnionFind.rt P d x = UnionFind.rt P d y ↔ G.Joined F x y) :
    compCount G F = (roots n P).card := by
  unfold compCount comps
  rw [Frames.card_image_eq_of_fibres (comp G F) (fun x : Fin n => UnionFind.rt P d x)
    (fun u v => by rw [comp_eq_iff, hJ]), image_rt_eq_roots hs]

/-- **The component count of a partition from its encoding.** -/
theorem cnt_eq_roots {m : ℕ} (G : Multigraph (Fin n) (Fin m)) {K P Z i : ℕ} {st : PState (Fin m)}
    {M : ℕ → ℕ} (hU : UFRep K P Z (joinedAt G st) M) (hi : i < K) :
    Section09.cnt G st i = (roots n (pf M (P + i * n))).card := by
  obtain ⟨d, hI, hJ⟩ := hU i hi
  exact compCount_eq_roots G _ hI.toShape hJ

end Roots

/-! ### The machine test -/

section Machine

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Number of `x < j` with `M (B + x) = x` (roots of the block at `B`, among the first `j`). -/
def cntL (M : ℕ → ℕ) (B j : ℕ) : ℕ := ((range j).filter fun x => M (B + x) = x).card

lemma cntL_succ (M : ℕ → ℕ) (B j : ℕ) :
    cntL M B (j + 1) = cntL M B j + (if M (B + j) = j then 1 else 0) := by
  unfold cntL
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma cntL_le (M : ℕ → ℕ) (B j : ℕ) : cntL M B j ≤ j := by
  unfold cntL
  exact (card_filter_le _ _).trans (by simp)

lemma cntL_eq_roots (M : ℕ → ℕ) (B n : ℕ) : cntL M B n = (roots n (UnionFind.pf M B)).card := rfl

/-- The body: `r121 += [M(r122 + r120) = r120]; r120 += 1`. -/
def rcBody : Stmt :=
  .seq (.assign 121 (.bin .add (.reg 121)
      (.bin .eq (.load (.bin .add (.reg 122) (.reg 120))) (.reg 120))))
    (.assign 120 (.bin .add (.reg 120) (.const 1)))

/-- **The stopping test.** Count the roots of the block at `r122` of size `r123`, then set
`r124 := [count < r125]`. -/
def rcProg : Stmt :=
  .seq (.assign 120 (.const 0))
    (.seq (.assign 121 (.const 0))
      (.seq (.loop (.bin .lt (.reg 120) (.reg 123)) rcBody)
        (.assign 124 (.bin .lt (.reg 121) (.reg 125)))))

/-- The loop state after `j` iterations. -/
def rcSt (st0 : State) (j c : ℕ) : State :=
  { st0 with regs := Function.update (Function.update st0.regs 120 j) 121 c }

theorem rcBody_T {st0 : State} {B n j : ℕ} (hw : B + n < 2 ^ w) (hn : n + 1 < 2 ^ w)
    (h122 : st0.regs 122 = B) (h123 : st0.regs 123 = n) (hj : j < n) :
    Triple w p ω (· = rcSt st0 j (cntL st0.mem B j)) rcBody
      (fun o st => o = .normal ∧ st = rcSt st0 (j + 1) (cntL st0.mem B (j + 1))) 14 := by
  have hc := cntL_le st0.mem B j
  have e1 : (Expr.bin .add (.reg 121)
      (.bin .eq (.load (.bin .add (.reg 122) (.reg 120))) (.reg 120))).eval w
        (rcSt st0 j (cntL st0.mem B j)) = some (cntL st0.mem B (j + 1)) := by
    have hB : B + j < 2 ^ w := by omega
    have hw1 : 1 < 2 ^ w := by omega
    rw [cntL_succ]
    by_cases hm : st0.mem (B + j) = j
    · have h1 : cntL st0.mem B j + 1 < 2 ^ w := by omega
      simp [Expr.eval, rcSt, BinOp.eval, h122, hB, hm, h1, hw1]
    · have h1 : cntL st0.mem B j < 2 ^ w := by omega
      simp [Expr.eval, rcSt, BinOp.eval, h122, hB, hm, h1]
  have e2 : (Expr.bin .add (.reg 120) (.const 1)).eval w
      { rcSt st0 j (cntL st0.mem B j) with
        regs := Function.update (rcSt st0 j (cntL st0.mem B j)).regs 121
          (cntL st0.mem B (j + 1)) } = some (j + 1) := by
    have h1 : 1 < 2 ^ w := by omega
    have h2 : j + 1 < 2 ^ w := by omega
    simp [Expr.eval, rcSt, BinOp.eval, h1, h2]
  have t2 := triple_conseq (p := p) (ω := ω)
    (Q' := fun o st => o = .normal ∧ st = rcSt st0 (j + 1) (cntL st0.mem B (j + 1)))
    (CCLin.T_assign (r := 120) e2) (fun _ h => h)
    (fun o st ⟨ho, hst⟩ => ⟨ho, (by
      rw [hst]
      simp only [rcSt]
      congr 1
      funext r
      simp only [Function.update_apply]
      split_ifs <;> simp_all : st = rcSt st0 (j + 1) (cntL st0.mem B (j + 1)))⟩) le_rfl
  have t1 := CCLin.T_seq (CCLin.T_assign (r := 121) e1) t2
  unfold rcBody
  refine triple_cost_mono t1 ?_
  simp [Expr.size]

/-- **The stopping test, verified.** -/
theorem rcProg_triple (st0 : State) {B n Q1 : ℕ} (hw : B + n < 2 ^ w) (hn : n + 1 < 2 ^ w)
    (h122 : st0.regs 122 = B) (h123 : st0.regs 123 = n) (h125 : st0.regs 125 = Q1) :
    Triple w p ω (· = st0) rcProg
      (fun o st => o = .normal ∧
        st = { st0 with regs := Function.update (Function.update (Function.update st0.regs 120 n)
          121 (cntL st0.mem B n)) 124 (if cntL st0.mem B n < Q1 then 1 else 0) })
      (n * 18 + 30) := by
  have hw1 : 1 < 2 ^ w := by omega
  have a1 : (Expr.const 0).eval w st0 = some 0 := by simp [Expr.eval]
  have a2 : (Expr.const 0).eval w
      { st0 with regs := Function.update st0.regs 120 0 } = some 0 := by
    simp [Expr.eval]
  have hst : { { st0 with regs := Function.update st0.regs 120 0 } with
      regs := Function.update (Function.update st0.regs 120 0) 121 0 } =
      rcSt st0 0 (cntL st0.mem B 0) := by
    simp [rcSt, cntL]
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := fun j st => st = rcSt st0 j (cntL st0.mem B j)) (r := 120) (rb := 123) (N := n)
    (body := rcBody) (b := 14) hw1
    (fun j st hst => by
      subst hst
      simp [rcSt, h123])
    (fun j hj => rcBody_T hw hn h122 h123 hj)
  have a3 : (Expr.bin .lt (.reg 121) (.reg 125)).eval w (rcSt st0 n (cntL st0.mem B n)) =
      some (if cntL st0.mem B n < Q1 then 1 else 0) := by
    have : (if cntL st0.mem B n < Q1 then 1 else 0) < 2 ^ w := by split_ifs <;> omega
    simp [Expr.eval, rcSt, BinOp.eval, h125, this]
  have t4 := triple_conseq (p := p) (ω := ω)
    (Q' := fun o st => o = .normal ∧
        st = { st0 with regs := Function.update (Function.update (Function.update st0.regs 120 n)
          121 (cntL st0.mem B n)) 124 (if cntL st0.mem B n < Q1 then 1 else 0) })
    (CCLin.T_assign (r := 124) a3) (fun _ h => h)
    (fun o st ⟨ho, hx⟩ => ⟨ho, (by
      rw [hx]
      simp only [rcSt] :
        st = { st0 with regs := Function.update (Function.update (Function.update st0.regs 120 n)
          121 (cntL st0.mem B n)) 124 (if cntL st0.mem B n < Q1 then 1 else 0) })⟩) le_rfl
  have t3 := CCLin.T_seq hloop t4
  have t2 := CCLin.T_seq (CCLin.T_assign (r := 121) a2) (by rw [hst]; exact t3)
  have t1 := CCLin.T_seq (CCLin.T_assign (r := 120) a1) t2
  unfold rcProg
  refine triple_cost_mono t1 ?_
  simp [Expr.size]
  nlinarith

/-- The register frame of the test: only registers `120, 121, 124` change. -/
lemma rcProg_regs (st0 : State) {B n Q1 : ℕ} (r : ℕ) (hr : r ≠ 120 ∧ r ≠ 121 ∧ r ≠ 124) :
    ({ st0 with regs := Function.update (Function.update (Function.update st0.regs 120 n)
          121 (cntL st0.mem B n)) 124 (if cntL st0.mem B n < Q1 then 1 else 0) } : State).regs r =
      st0.regs r := by
  simp [hr.1, hr.2.1, hr.2.2]

end Machine

/-! ### The test decides `Meet` -/

section Meet

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The component bound with a word threshold: `Meet ⟺ cnt < ⌈qc⌉₊ + 1` (for `qc ≥ 0`). -/
theorem meet_iff_lt (G : Multigraph V E) (K : ℕ) {qc : ℝ} (hqc : 0 ≤ qc) (st : PState E) :
    StopMain.Meet G K qc st ↔ Section09.cnt G st (K - 1) < Nat.ceil qc + 1 := by
  unfold StopMain.Meet
  set c := Section09.cnt G st (K - 1)
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, zero_sub]
    constructor
    · intro; omega
    · intro; linarith
  · have key : (c : ℝ) - 1 = ((c - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpos]; simp
    rw [key, ← Nat.lt_ceil]
    omega

/-- **The machine test decides `Meet`.** Run on a block encoding partition `K − 1` of `st`, with
threshold `Q1 = ⌈qc⌉₊ + 1`, the flag `[count < Q1]` is `1` iff the bound is met. -/
theorem rcProg_meet {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) {K P Z : ℕ} {st : PState (Fin m)}
    {M : ℕ → ℕ} (hU : UnionFind.UFRep K P Z (joinedAt G st) M) (hK : 0 < K) {qc : ℝ}
    (hqc : 0 ≤ qc) :
    (cntL M (P + (K - 1) * n) n < Nat.ceil qc + 1) ↔ StopMain.Meet G K qc st := by
  rw [meet_iff_lt G K hqc, cntL_eq_roots, cnt_eq_roots G hU (by omega)]

end Meet

/-! ### The stopping index and the selected forest -/

section Stop

/-- **Stopping at the first flagged boundary is the slot model's selection.** If the flag at every
boundary `b ≤ M` is `[Meet (s b)]`, the first flagged boundary (capped at `M`) is the first meeting
boundary. -/
theorem stop_eq_bselS {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (K : ℕ) (qc : ℝ) (s : ℕ → PState E) (M : ℕ) (flag : ℕ → ℕ)
    (hflag : ∀ b, b ≤ M → (flag b = 1 ↔ StopMain.Meet G K qc (s b))) :
    StopMain.firstB (fun b => flag b = 1) M = StopMain.firstB (fun b => StopMain.Meet G K qc (s b)) M :=
  StopMain.firstB_congr hflag

/-- On the slot model's boundary states, the machine's stopping index is `bselS`. -/
theorem stop_eq_bselS_slot {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Nonempty E] (G : Multigraph V E) (K : ℕ) (qc : ℝ) (S : Section09.Schedule E) (M : ℕ)
    (h : List ℕ) (flag : ℕ → ℕ)
    (hflag : ∀ b, b ≤ M → (flag b = 1 ↔
      StopMain.Meet G K qc (Section09.stOf G K S (h.take ((b + 1) * Fintype.card E))))) :
    StopMain.firstB (fun b => flag b = 1) M = StopMain.bselS G K qc S M h :=
  StopMain.firstB_congr hflag

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-- **The selected forest at the machine's stopping index.** Running the verified recording pass on
the events through the stopping batch `bselS …` writes exactly the selected forest of index `i` at
that batch. -/
theorem sel_forest [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m))
    (S : Section09.Schedule (Fin m)) (hs : List ℕ) (K : ℕ) (qc : ℝ) (Mh : ℕ)
    {P Z A T Ev REC i : ℕ} (st0 : State) (hw : 2 < 2 ^ w)
    (hL : LevelForest.RecLayout w n m K P Z A T
      (Section09.evsOf S (hs.take ((StopMain.bselS G K qc S Mh hs + 1) * Fintype.card (Fin m)))).length
      Ev REC i)
    (hreg : UnionFind.RunRegsU n m K P Z A T
      (Section09.evsOf S (hs.take ((StopMain.bselS G K qc S Mh hs + 1) *
        Fintype.card (Fin m)))).length Ev st0.regs)
    (h22 : st0.regs 22 = i) (h23 : st0.regs 23 = REC) (hE : EdgesIn G st0.mem)
    (hEv : RunProgram.EvIn Ev
      (Section09.evsOf S (hs.take ((StopMain.bselS G K qc S Mh hs + 1) *
        Fintype.card (Fin m)))) st0.mem) :
    Triple w p ω (· = st0) LevelForest.recAll
      (fun o st => o = .normal ∧ ∀ f : Fin m, st.mem (REC + f) = 1 ↔
        f ∈ Section09.selF G S hs (StopMain.bselS G K qc S Mh hs) i)
      (LevelForest.recAllCost n m K
        (Section09.evsOf S (hs.take ((StopMain.bselS G K qc S Mh hs + 1) *
          Fintype.card (Fin m)))).length) :=
  LevelForest.recAll_selF G S hs _ st0 hw hL hreg h22 h23 hE hEv

end Stop

end

end ExactMinCut.Section10.LevelStop

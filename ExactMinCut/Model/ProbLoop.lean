import Mathlib
import ExactMinCut.Model.ProbLogic2

/-!
# A loop rule for randomized loops

Extends `Model/ProbLogic.lean` and `Model/ProbLogic2.lean`.

**Loop rule** (`expCost_loop`). Let `I` be a loop invariant for `.loop e body` such that
* the guard `e` evaluates in every state of `I`;
* from every state of `I` whose guard is nonzero, the body has expected cost at most `b`, and every
  halting run of the body ends normally in a state of `I`;
* from every such state, with probability at least `q > 0` the body halts normally in a state
  whose guard is `0` (the loop then exits at its next test).

Then from every state of `I` the loop has expected cost at most `(b + |e| + 1) / q + |e| + 1`.

**Proof.** `loopApprox e body k st ω` is the cost of the loop truncated to its first `k` guard
tests (the remaining cost is dropped). It is written as a countable sum over the bit windows the
body reads (as in `expCost_seq`), which makes it measurable and dependent only on the bits from
`st.pos` on (`measurable_loopApprox`, `loopApprox_congr`). It is monotone in `k`, and its supremum
dominates the halting cost: a halting run is reached by a finite truncation, and along a
non-halting run the truncations grow at least by one per guard test (`haltCost_le_iSup`). An
induction on `k` (`lintegral_loopApprox_le`) using the independence of the bits read by the first
iteration from those read afterwards gives `∫ loopApprox k ≤ K` with
`K = (b + |e| + 1) / q + |e| + 1`, the fixed point of `K = b + A + q A + (1 − q) K`, `A = |e| + 1`.
Monotone convergence finishes.
-/

namespace ExactMinCut.Model

open MeasureTheory
open scoped ENNReal

variable {w : ℕ} {p : Program}

/-! ### Windows of normal halting -/

variable (w p) in
/-- `s` from `st` halts normally on every bit sequence that starts with `l` at `st.pos`, reading
exactly the window `l`. -/
def NGood (s : Stmt) (st : State) (l : List Bool) : Prop :=
  ∃ st1 : State, ∃ c : ℕ, st1.pos = st.pos + l.length ∧
    ∀ ω ∈ cylL st.pos l, ∃ n, exec w p ω n s st = some (.normal, st1, c)

open Classical in
variable (w p) in
/-- The final state of the run reading the window `l` (when there is one). -/
noncomputable def nfin (s : Stmt) (st : State) (l : List Bool) : State :=
  if h : NGood w p s st l then h.choose else st

lemma nfin_spec {s : Stmt} {st : State} {l : List Bool} (hl : NGood w p s st l) :
    (nfin w p s st l).pos = st.pos + l.length ∧ ∃ c, ∀ ω ∈ cylL st.pos l,
      ∃ n, exec w p ω n s st = some (.normal, nfin w p s st l, c) := by
  classical
  simp only [nfin, dite_eq_left hl]
  obtain ⟨c, hpos, hrun⟩ := hl.choose_spec
  exact ⟨hpos, c, hrun⟩

lemma cylL_nonempty (a : ℕ) (l : List Bool) : ∃ ω, ω ∈ cylL a l := by
  refine ⟨fun i => l.getD (i - a) false, fun i hi => ?_⟩
  simp [List.getElem?_eq_getElem hi]

lemma mem_cylL_iff_of_agree {a : ℕ} {l : List Bool} {ω ω' : ℕ → Bool}
    (h : ∀ i, a ≤ i → ω' i = ω i) : ω' ∈ cylL a l ↔ ω ∈ cylL a l := by
  simp only [cylL, Set.mem_ofPred_eq]
  exact ⟨fun h1 i hi => by rw [← h _ (by omega)]; exact h1 i hi,
    fun h1 i hi => by rw [h _ (by omega)]; exact h1 i hi⟩

lemma mem_cylL_iff_of_agree' {a : ℕ} {l : List Bool} {ω ω' : ℕ → Bool}
    (h : ∀ i, i < a + l.length → ω' i = ω i) : ω' ∈ cylL a l ↔ ω ∈ cylL a l := by
  simp only [cylL, Set.mem_ofPred_eq]
  exact ⟨fun h1 i hi => by rw [← h _ (by omega)]; exact h1 i hi,
    fun h1 i hi => by rw [h _ (by omega)]; exact h1 i hi⟩

/-- A normal halting run determines a good window whose final state is the run's. -/
lemma ngood_of_exec {s : Stmt} {st st1 : State} {ω : ℕ → Bool} {n c : ℕ}
    (hr : exec w p ω n s st = some (.normal, st1, c)) :
    NGood w p s st (window ω st.pos (st1.pos - st.pos)) ∧
      nfin w p s st (window ω st.pos (st1.pos - st.pos)) = st1 := by
  obtain ⟨hp, hag⟩ := exec_window ω n s st _ _ _ hr
  set l := window ω st.pos (st1.pos - st.pos)
  have hlen : l.length = st1.pos - st.pos := by simp [l, window]
  have hgood : NGood w p s st l := by
    refine ⟨st1, c, by omega, fun ω' hω' => ⟨n, hag ω' fun i hi hi' => ?_⟩⟩
    have := hω' (i - st.pos) (by omega)
    simp only [l, window, List.getElem_map, List.getElem_range] at this
    rwa [show st.pos + (i - st.pos) = i by omega] at this
  refine ⟨hgood, ?_⟩
  obtain ⟨-, c', hrun⟩ := nfin_spec hgood
  obtain ⟨n', hn'⟩ := hrun ω (mem_cylL_window ω _ _)
  have := exec_unique hn' hr
  simp only [Prod.mk.injEq] at this
  exact this.2.1

/-- Good windows give disjoint cylinders. -/
lemma ngood_disjoint {s : Stmt} {st : State} {l l' : List Bool} (hl : NGood w p s st l)
    (hl' : NGood w p s st l') (hll' : l ≠ l') : Disjoint (cylL st.pos l) (cylL st.pos l') := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  obtain ⟨hpos, c, hrun⟩ := nfin_spec hl
  obtain ⟨hpos', c', hrun'⟩ := nfin_spec hl'
  obtain ⟨n, hn⟩ := hrun ω h1
  obtain ⟨n', hn'⟩ := hrun' ω h2
  have := exec_unique hn hn'
  simp only [Prod.mk.injEq] at this
  have hlen : l.length = l'.length := by
    have := congrArg State.pos this.2.1; omega
  apply hll'
  refine List.ext_getElem hlen fun i hi hi' => ?_
  rw [← h1 i hi, ← h2 i hi']

open Classical in
/-- The measure of a union of good cylinders selected by `R` is the sum of their measures. -/
lemma coins_iUnion_ngood {s : Stmt} {st : State} (R : List Bool → Prop) :
    coins (⋃ l, if NGood w p s st l ∧ R l then cylL st.pos l else ∅) =
      ∑' l, (if NGood w p s st l ∧ R l then coins (cylL st.pos l) else 0) := by
  classical
  rw [measure_iUnion]
  · refine tsum_congr fun l => ?_
    split_ifs <;> simp
  · intro l l' hll'
    simp only [Function.onFun]
    split_ifs with h1 h2
    · exact ngood_disjoint h1.1 h2.1 hll'
    all_goals simp
  · intro l
    split_ifs
    · exact measurableSet_cylL _ _
    · exact MeasurableSet.empty

/-! ### Truncated loop cost -/

open Classical in
variable (w p) in
/-- The cost of `.loop e body` truncated to its first `k` guard tests. -/
noncomputable def loopApprox (e : Expr) (body : Stmt) : ℕ → State → (ℕ → Bool) → ℝ≥0∞
  | 0, _, _ => 0
  | k + 1, st, ω =>
    if e.eval w st = some 0 then ((e.size + 1 : ℕ) : ℝ≥0∞) else
      haltCost w p body st ω + ((e.size + 1 : ℕ) : ℝ≥0∞) +
        ∑' l, if NGood w p body st l then
          (cylL st.pos l).indicator (loopApprox e body k (nfin w p body st l)) ω else 0

variable {e : Expr} {body : Stmt}

open Classical in
lemma loopApprox_succ (k : ℕ) (st : State) : loopApprox w p e body (k + 1) st = fun ω =>
    if e.eval w st = some 0 then ((e.size + 1 : ℕ) : ℝ≥0∞) else
      haltCost w p body st ω + ((e.size + 1 : ℕ) : ℝ≥0∞) +
        ∑' l, if NGood w p body st l then
          (cylL st.pos l).indicator (loopApprox w p e body k (nfin w p body st l)) ω else 0 := rfl

lemma loopApprox_succ_stop {k : ℕ} {st : State} {ω : ℕ → Bool} (h : e.eval w st = some 0) :
    loopApprox w p e body (k + 1) st ω = ((e.size + 1 : ℕ) : ℝ≥0∞) := by
  rw [loopApprox_succ]; simp only [h, ite_true]

theorem measurable_loopApprox : ∀ k st, Measurable (loopApprox w p e body k st) := by
  intro k
  induction k with
  | zero => intro st; exact measurable_const
  | succ k ih =>
    intro st
    rw [loopApprox_succ]
    split_ifs
    · exact measurable_const
    · refine ((measurable_haltCost body st).add measurable_const).add
        (Measurable.tsum fun l => ?_)
      split_ifs
      · exact (ih _).indicator (measurableSet_cylL _ _)
      · exact measurable_const

theorem loopApprox_congr : ∀ k st {ω ω' : ℕ → Bool}, (∀ i, st.pos ≤ i → ω' i = ω i) →
    loopApprox w p e body k st ω' = loopApprox w p e body k st ω := by
  intro k
  induction k with
  | zero => intro st ω ω' _; rfl
  | succ k ih =>
    intro st ω ω' h
    rw [loopApprox_succ]
    dsimp only
    split_ifs
    · rfl
    · rw [haltCost_congr body st h]
      congr 1
      refine tsum_congr fun l => ?_
      split_ifs with hl
      · obtain ⟨hpos, -⟩ := nfin_spec hl
        by_cases hm : ω ∈ cylL st.pos l
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((mem_cylL_iff_of_agree h).2 hm)]
          exact ih _ fun i hi => h i (by omega)
        · rw [Set.indicator_of_notMem hm,
            Set.indicator_of_notMem (fun h' => hm ((mem_cylL_iff_of_agree h).1 h'))]
      · rfl

theorem loopApprox_mono_succ : ∀ k st ω,
    loopApprox w p e body k st ω ≤ loopApprox w p e body (k + 1) st ω := by
  intro k
  induction k with
  | zero => intro st ω; show (0 : ℝ≥0∞) ≤ _; exact zero_le
  | succ k ih =>
    intro st ω
    rw [loopApprox_succ, loopApprox_succ]
    dsimp only
    split_ifs
    · exact le_rfl
    · gcongr with l
      split_ifs
      · exact Set.indicator_le_indicator (ih _ _)
      · exact le_rfl

/-- One normal iteration: the truncation dominates body cost, guard test and the rest. -/
lemma loopApprox_step {k : ℕ} {st st1 : State} {ω : ℕ → Bool} {n c : ℕ}
    (hg : e.eval w st ≠ some 0) (hr : exec w p ω n body st = some (.normal, st1, c)) :
    (c : ℝ≥0∞) + ((e.size + 1 : ℕ) : ℝ≥0∞) + loopApprox w p e body k st1 ω ≤
      loopApprox w p e body (k + 1) st ω := by
  classical
  obtain ⟨hgood, hfin⟩ := ngood_of_exec hr
  rw [loopApprox_succ]; dsimp only
  rw [ite_eq_right hg, haltCost_eq hr]
  gcongr
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (window ω st.pos (st1.pos - st.pos)))
  simp only [hgood, ite_true, hfin, Set.indicator_of_mem (mem_cylL_window ω _ _)]

/-! ### The loop rule -/

section Rule

variable {I : State → Prop}
  (heval : ∀ st, I st → ∃ v, e.eval w st = some v)
  (hpost : ∀ st, I st → e.eval w st ≠ some 0 → ∀ ω n o st' c,
    exec w p ω n body st = some (o, st', c) → o = .normal ∧ I st')

include heval hpost in
/-- Every halting run of the loop from `I` ends normally, in `I`, with guard `0`. -/
theorem loop_post {ω : ℕ → Bool} : ∀ n st o st' c, I st →
    exec w p ω n (.loop e body) st = some (o, st', c) →
      o = .normal ∧ I st' ∧ e.eval w st' = some 0 := by
  intro n
  induction n with
  | zero => intro st o st' c _ h; simp [exec] at h
  | succ n ih =>
    intro st o st' c hI h
    obtain ⟨v, hv⟩ := heval st hI
    rw [exec_loop_eq, hv] at h
    by_cases hv0 : v = 0
    · subst hv0
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨rfl, hI, hv⟩
    · have hg : e.eval w st ≠ some 0 := by rw [hv]; simpa using hv0
      simp only [hv0, ite_false] at h
      split at h
      · simp at h
      · rename_i u st1 c1 hb
        exact absurd (hpost st hI hg ω n _ _ _ hb).1 (by simp)
      · rename_i st1 c1 hb
        split at h
        · simp at h
        · rename_i o2 st2 c2 hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          exact ih st1 o2 st2 c2 (hpost st hI hg ω n _ _ _ hb).2 hl

include heval hpost in
/-- A halting run of the loop is reached by some truncation. -/
theorem loopApprox_of_exec {ω : ℕ → Bool} : ∀ n st o st' c, I st →
    exec w p ω n (.loop e body) st = some (o, st', c) →
      ∃ k, (c : ℝ≥0∞) ≤ loopApprox w p e body k st ω := by
  intro n
  induction n with
  | zero => intro st o st' c _ h; simp [exec] at h
  | succ n ih =>
    intro st o st' c hI h
    obtain ⟨v, hv⟩ := heval st hI
    rw [exec_loop_eq, hv] at h
    by_cases hv0 : v = 0
    · subst hv0
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact ⟨1, by rw [loopApprox_succ_stop hv]⟩
    · have hg : e.eval w st ≠ some 0 := by rw [hv]; simpa using hv0
      simp only [hv0, ite_false] at h
      split at h
      · simp at h
      · rename_i u st1 c1 hb
        exact absurd (hpost st hI hg ω n _ _ _ hb).1 (by simp)
      · rename_i st1 c1 hb
        split at h
        · simp at h
        · rename_i o2 st2 c2 hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨k, hk⟩ := ih st1 o2 st2 c2 (hpost st hI hg ω n _ _ _ hb).2 hl
          refine ⟨k + 1, le_trans ?_ (loopApprox_step hg hb)⟩
          push_cast
          calc ((e.size : ℝ≥0∞) + c1 + c2 + 1) = c1 + (e.size + 1) + c2 := by ring
            _ ≤ c1 + (e.size + 1) + loopApprox w p e body k st1 ω := by gcongr

include heval hpost in
/-- Along a non-halting run the truncations grow without bound. -/
theorem loopApprox_nonhalt {ω : ℕ → Bool} : ∀ (k : ℕ) st, I st →
    (∀ n, exec w p ω n (.loop e body) st = none) →
      (k : ℝ≥0∞) ≤ loopApprox w p e body k st ω := by
  intro k
  induction k with
  | zero => intro st _ _; simp
  | succ k ih =>
    intro st hI hnone
    obtain ⟨v, hv⟩ := heval st hI
    by_cases hv0 : v = 0
    · subst hv0
      have := hnone 1
      rw [exec_loop_exit (n := 0) hv] at this
      simp at this
    · have hg : e.eval w st ≠ some 0 := by rw [hv]; simpa using hv0
      by_cases hb : ∃ n, (exec w p ω n body st).isSome
      · obtain ⟨n, hn⟩ := hb
        obtain ⟨⟨o1, st1, c1⟩, hr⟩ := Option.isSome_iff_exists.1 hn
        obtain ⟨rfl, hI1⟩ := hpost st hI hg ω n _ _ _ hr
        have hnone1 : ∀ m, exec w p ω m (.loop e body) st1 = none := by
          intro m
          by_contra hm
          obtain ⟨⟨o2, st2, c2⟩, hr2⟩ := Option.ne_none_iff_exists'.1 hm
          have := hnone (max n m + 1)
          rw [exec_loop_iter hv hv0 (exec_mono (le_max_left n m) hr)
            (exec_mono (le_max_right n m) hr2)] at this
          simp at this
        refine le_trans ?_ (loopApprox_step hg hr)
        have := ih st1 hI1 hnone1
        push_cast
        calc (k : ℝ≥0∞) + 1 ≤ loopApprox w p e body k st1 ω + 1 := by gcongr
          _ ≤ c1 + (e.size + 1) + loopApprox w p e body k st1 ω := by
            rw [add_comm (loopApprox w p e body k st1 ω)]
            gcongr
            calc (1 : ℝ≥0∞) ≤ e.size + 1 := le_add_self
              _ ≤ c1 + (e.size + 1) := le_add_self
      · have hT : haltCost w p body st ω = ⊤ := by unfold haltCost; rw [dite_eq_right hb]
        rw [loopApprox_succ]; dsimp only
        rw [ite_eq_right hg, hT]
        simp

include heval hpost in
/-- The supremum of the truncations dominates the halting cost. -/
theorem haltCost_le_iSup {st : State} (hI : I st) (ω : ℕ → Bool) :
    haltCost w p (.loop e body) st ω ≤ ⨆ k, loopApprox w p e body k st ω := by
  by_cases hs : ∃ n, (exec w p ω n (.loop e body) st).isSome
  · obtain ⟨n, hn⟩ := hs
    obtain ⟨⟨o, st', c⟩, hr⟩ := Option.isSome_iff_exists.1 hn
    rw [haltCost_eq hr]
    obtain ⟨k, hk⟩ := loopApprox_of_exec heval hpost n st o st' c hI hr
    exact le_iSup_of_le k hk
  · have hnone : ∀ n, exec w p ω n (.loop e body) st = none := fun n => by
      push Not at hs
      simpa using hs n
    calc haltCost w p (.loop e body) st ω ≤ ⊤ := le_top
      _ = ⨆ k : ℕ, (k : ℝ≥0∞) := ENNReal.iSup_natCast.symm
      _ ≤ ⨆ k, loopApprox w p e body k st ω :=
        iSup_mono fun k => loopApprox_nonhalt heval hpost k st hI hnone

variable {b q : ℝ≥0∞}
  (hbody : ExpCost w p (fun st => I st ∧ e.eval w st ≠ some 0) body b)
  (hexit : ∀ st, I st → e.eval w st ≠ some 0 → q ≤ coins {ω | ∃ n st' c,
    exec w p ω n body st = some (.normal, st', c) ∧ e.eval w st' = some 0})

include hpost hbody hexit in
/-- **Truncated bound.** -/
theorem lintegral_loopApprox_le (hq : q ≠ 0) : ∀ k st, I st →
    ∫⁻ ω, loopApprox w p e body k st ω ∂coins ≤
      if e.eval w st = some 0 then ((e.size + 1 : ℕ) : ℝ≥0∞)
      else (b + ((e.size + 1 : ℕ) : ℝ≥0∞)) / q + ((e.size + 1 : ℕ) : ℝ≥0∞) := by
  classical
  set A : ℝ≥0∞ := ((e.size + 1 : ℕ) : ℝ≥0∞)
  set X : ℝ≥0∞ := (b + A) / q
  intro k
  induction k with
  | zero => intro st _; simp [loopApprox]
  | succ k ih =>
    intro st hI
    by_cases hg : e.eval w st = some 0
    · simp only [loopApprox_succ_stop hg, lintegral_const, measure_univ, mul_one, hg, ite_true,
        le_rfl, A]
    rw [ite_eq_right hg]
    -- the window terms
    let T : List Bool → (ℕ → Bool) → ℝ≥0∞ := fun l ω =>
      if NGood w p body st l then
        (cylL st.pos l).indicator (loopApprox w p e body k (nfin w p body st l)) ω else 0
    have hfun : (fun ω => loopApprox w p e body (k + 1) st ω) =
        fun ω => (haltCost w p body st ω + A) + ∑' l, T l ω := by
      rw [loopApprox_succ]; funext ω; dsimp only; rw [ite_eq_right hg]
    have hI1 : ∀ l, NGood w p body st l → I (nfin w p body st l) := by
      intro l hl
      obtain ⟨-, c, hrun⟩ := nfin_spec hl
      obtain ⟨ω, hω⟩ := cylL_nonempty st.pos l
      obtain ⟨n, hn⟩ := hrun ω hω
      exact (hpost st hI hg ω n _ _ _ hn).2
    let S : List Bool → Prop := fun l => e.eval w (nfin w p body st l) = some 0
    let c1 : List Bool → ℝ≥0∞ := fun l =>
      if NGood w p body st l ∧ S l then coins (cylL st.pos l) else 0
    let c2 : List Bool → ℝ≥0∞ := fun l =>
      if NGood w p body st l ∧ ¬S l then coins (cylL st.pos l) else 0
    have hTint : ∀ l, ∫⁻ ω, T l ω ∂coins ≤ c1 l * A + c2 l * (X + A) := by
      intro l
      simp only [T, c1, c2]
      by_cases hl : NGood w p body st l
      · obtain ⟨hpos, -⟩ := nfin_spec hl
        have hint : ∫⁻ ω, (if NGood w p body st l then (cylL st.pos l).indicator
            (loopApprox w p e body k (nfin w p body st l)) ω else 0) ∂coins =
            coins (cylL st.pos l) *
              ∫⁻ ω, loopApprox w p e body k (nfin w p body st l) ω ∂coins := by
          simp only [hl, ite_true]
          exact lintegral_indicator_indep (st.pos + l.length) (measurableSet_cylL _ _)
            (fun ω ω' h => (mem_cylL_iff_of_agree' (a := st.pos) (l := l)
              fun i hi => (h i hi).symm).symm)
            (measurable_loopApprox _ _)
            (fun ω ω' h => (loopApprox_congr _ _ fun i hi => (h i (by omega)).symm).symm)
        rw [hint]
        have := ih _ (hI1 l hl)
        by_cases hS : S l
        · rw [ite_eq_left hS] at this
          simp only [hl, hS, true_and, not_true_eq_false, and_false, ite_true, ite_false,
            zero_mul, add_zero]
          gcongr
        · rw [ite_eq_right hS] at this
          simp only [hl, hS, true_and, not_false_eq_true, and_true, ite_true, ite_false,
            zero_mul, zero_add]
          gcongr
      · simp [hl]
    -- the probabilities
    have hsum : ∑' l, c1 l + ∑' l, c2 l ≤ 1 := by
      rw [← ENNReal.tsum_add]
      calc ∑' l, (c1 l + c2 l)
          = ∑' l, (if NGood w p body st l ∧ True then coins (cylL st.pos l) else 0) := by
            refine tsum_congr fun l => ?_
            simp only [c1, c2, and_true]
            by_cases hl : NGood w p body st l <;> by_cases hS : S l <;> simp [hl, hS]
        _ = coins (⋃ l, if NGood w p body st l ∧ True then cylL st.pos l else ∅) := by
            convert (coins_iUnion_ngood (w := w) (p := p) (s := body) (st := st)
              (fun _ => True)).symm
        _ ≤ 1 := prob_le_one
    have hq1 : q ≤ ∑' l, c1 l := by
      refine (hexit st hI hg).trans ?_
      have hU : coins (⋃ l, if NGood w p body st l ∧ S l then cylL st.pos l else ∅) =
          ∑' l, c1 l := by
        convert coins_iUnion_ngood (w := w) (p := p) (s := body) (st := st) S
      rw [← hU]
      refine measure_mono fun ω hω => ?_
      obtain ⟨n, st1, c, hr, hst1⟩ := hω
      obtain ⟨hgood, hfin⟩ := ngood_of_exec hr
      refine Set.mem_iUnion.2 ⟨window ω st.pos (st1.pos - st.pos), ?_⟩
      have hS : S (window ω st.pos (st1.pos - st.pos)) := by simp only [S, hfin, hst1]
      rw [ite_eq_left ⟨hgood, hS⟩]
      exact mem_cylL_window ω _ _
    have hqtop : q ≠ ⊤ := by
      intro h
      have : (⊤ : ℝ≥0∞) ≤ 1 := by
        rw [← h]; exact hq1.trans (le_trans le_self_add hsum)
      simp at this
    have hqX : q * X = b + A := ENNReal.mul_div_cancel hq hqtop
    calc ∫⁻ ω, loopApprox w p e body (k + 1) st ω ∂coins
        = ∫⁻ ω, (haltCost w p body st ω + A) + ∑' l, T l ω ∂coins := by rw [hfun]
      _ = ∫⁻ ω, haltCost w p body st ω ∂coins + A + ∑' l, ∫⁻ ω, T l ω ∂coins := by
          rw [lintegral_add_left (f := fun ω => haltCost w p body st ω + A)
              ((measurable_haltCost body st).add measurable_const),
            lintegral_add_right _ measurable_const,
            lintegral_tsum fun l => ?_]
          · simp
          · simp only [T]
            split_ifs
            · exact ((measurable_loopApprox _ _).indicator
                (measurableSet_cylL _ _)).aemeasurable
            · exact aemeasurable_const
      _ ≤ b + A + ∑' l, (c1 l * A + c2 l * (X + A)) := by
          gcongr with l
          · exact hbody st ⟨hI, hg⟩
          · exact hTint l
      _ = b + A + ((∑' l, c1 l) * A + (∑' l, c2 l) * (X + A)) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      _ = (q + ∑' l, c2 l) * X + (∑' l, c1 l + ∑' l, c2 l) * A := by
          rw [← hqX]; ring
      _ ≤ 1 * X + 1 * A := by
          gcongr
          exact le_trans (add_le_add hq1 le_rfl) hsum
      _ = X + A := by simp

include heval hpost hbody hexit in
/-- **Loop rule for randomized loops.** Invariant `I`; per-iteration expected cost `≤ b`; exit
probability `≥ q > 0` per iteration. Expected cost `≤ (b + |e| + 1) / q + |e| + 1`. -/
theorem expCost_loop (hq : q ≠ 0) :
    ExpCost w p I (.loop e body)
      ((b + ((e.size + 1 : ℕ) : ℝ≥0∞)) / q + ((e.size + 1 : ℕ) : ℝ≥0∞)) := by
  intro st hI
  have hmono : Monotone fun k => loopApprox w p e body k st :=
    monotone_nat_of_le_succ fun k ω => loopApprox_mono_succ k st ω
  calc ∫⁻ ω, haltCost w p (.loop e body) st ω ∂coins
      ≤ ∫⁻ ω, ⨆ k, loopApprox w p e body k st ω ∂coins :=
        lintegral_mono fun ω => haltCost_le_iSup heval hpost hI ω
    _ = ⨆ k, ∫⁻ ω, loopApprox w p e body k st ω ∂coins :=
        lintegral_iSup (fun k => measurable_loopApprox k st) hmono
    _ ≤ _ := by
        refine iSup_le fun k => (lintegral_loopApprox_le hpost hbody hexit hq k st hI).trans ?_
        split_ifs
        · exact le_add_self
        · exact le_rfl

end Rule

end ExactMinCut.Model

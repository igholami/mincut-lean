import Mathlib
import ExactMinCut.Section10.LevelContract

/-!
# The selected forest of a level on the machine

Paper reference: §8.3, Lemma 8.4 (successive Kruskal passes) and §10.1 (the recursive step lifts
the recursive tree through the selected forest).

`selF G S hs M i = forest G i (evsOf …)` is the forest of Kruskal pass `i` (Lemma 8.4). The
union–find encoding of the process does not store it. This file shows that it is nevertheless
determined by quantities a recording run can keep:

* `forest_eq_treeSel_union_acc` (**characterisation**): for `i < K`,
  `forest G i l = TreeSel G K i l ∪ (runEvents G K ∅ l).acc i`, where `TreeSel` is the set of
  initial-tree edges whose ends were *not yet joined in partition `i`* when they were inserted.
  The occurrences of the pass are exactly the occurrences accepted at index `i`.
* `recProg` — the event loop of `UnionFind.runProgUF` with one extra check before every
  initial-tree event: find both roots in partition `i` (register `22`) and, if they differ, set the
  record flag at `REC + e` (register `23`); then a merge loop sets `REC + f := 1` for every
  accepted flag of index `i`.
* `recAll_triple` — from the parameter registers, the edge array and the event list in memory,
  `fill 0 on [REC, REC + m); initProgUF; recProg` halts with the encoding of
  `runEvents G K ∅ evs` and **`mem (REC + f) = 1 ↔ f ∈ forest G i evs`** for every edge `f`.
* `recAll_selF` — for the event list of a slot history up to the horizon, the flags are exactly
  `selF G S hs M i`.

**Not covered.** `recAll` is a self-contained replay from the event list; it is not chained with
`LevelContract.levelFull_run` in one triple (that would need frame facts — event list and edge
array preserved, index register — which `levelFull_run` does not state), and the law transfer for
the combined program is not restated.
-/

namespace ExactMinCut.Section10.LevelForest

open Finset ExactMinCut.Graph ExactMinCut.Section08 Classical

section Math

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Graph.Multigraph V E) (K : ℕ)

/-- Initial-tree edges inserted while their ends were not joined in partition `i`. -/
noncomputable def TreeSel (i : ℕ) (l : List (Event E)) : Finset E :=
  univ.filter fun e => ∃ j, ∃ h : j < l.length, l[j] = .tree e ∧
    ¬ joinedAt G (runEvents G K PState.empty (l.take j)) i (G.ends e).1 (G.ends e).2

/-- The contribution of one new event to `TreeSel`. -/
noncomputable def treeNew (i : ℕ) (st : PState E) : Event E → Finset E
  | .tree e => if joinedAt G st i (G.ends e).1 (G.ends e).2 then ∅ else {e}
  | .occ _ => ∅

lemma runEvents_snoc (st : PState E) (l : List (Event E)) (ev : Event E) :
    runEvents G K st (l ++ [ev]) = step G K (runEvents G K st l) ev := by
  simp [runEvents, List.foldl_append]

lemma treeSel_nil (i : ℕ) : TreeSel G K i ([] : List (Event E)) = ∅ := by
  ext e; simp [TreeSel]

lemma treeSel_snoc (i : ℕ) (l : List (Event E)) (ev : Event E) :
    TreeSel G K i (l ++ [ev]) =
      TreeSel G K i l ∪ treeNew G i (runEvents G K PState.empty l) ev := by
  ext e
  simp only [TreeSel, mem_union, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hjev, hnj⟩
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · left
      refine ⟨j, hj', ?_, ?_⟩
      · rw [List.getElem_append_left hj'] at hjev; exact hjev
      · rwa [List.take_append_of_le_length hj'.le] at hnj
    · right
      rw [List.getElem_append_right (le_refl _)] at hjev
      simp only [Nat.sub_self, List.getElem_cons_zero] at hjev
      subst hjev
      rw [List.take_left' rfl] at hnj
      simp [treeNew, hnj]
  · rintro (⟨j, hj, hjev, hnj⟩ | hnew)
    · refine ⟨j, by simp; omega, ?_, ?_⟩
      · rw [List.getElem_append_left hj]; exact hjev
      · rwa [List.take_append_of_le_length hj.le]
    · cases ev with
      | occ f => simp [treeNew] at hnew
      | tree f =>
        simp only [treeNew] at hnew
        by_cases hj : joinedAt G (runEvents G K PState.empty l) i (G.ends f).1 (G.ends f).2
        · simp [hj] at hnew
        · rw [ite_eq_right hj, mem_singleton] at hnew
          subst hnew
          refine ⟨l.length, by simp, ?_, ?_⟩
          · rw [List.getElem_append_right (le_refl _)]; simp
          · rwa [List.take_left' rfl]

/-- The accepted occurrences of index `i` grow exactly by an occurrence whose first separating
index is `i`. -/
lemma step_occ_acc (st : PState E) (e : E) (i : ℕ) :
    (step G K st (.occ e)).acc i =
      if i < K ∧ ¬ joinedAt G st i (G.ends e).1 (G.ends e).2 ∧
          ∀ j < i, joinedAt G st j (G.ends e).1 (G.ends e).2
      then insert e (st.acc i) else st.acc i := by
  simp only [step]
  by_cases hex : ∃ j, j < K ∧ ¬joinedAt G st j (G.ends e).1 (G.ends e).2
  · rw [dite_eq_left hex]
    have hmin : ∀ k < Nat.find hex, joinedAt G st k (G.ends e).1 (G.ends e).2 := by
      intro k hk
      have := Nat.find_min hex hk
      simp only [not_and, not_not] at this
      exact this (by have := (Nat.find_spec hex).1; omega)
    by_cases hi : i = Nat.find hex
    · subst hi
      rw [ite_eq_left ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, hmin⟩]
      show Function.update st.acc (Nat.find hex) _ (Nat.find hex) = _
      simp
    · show Function.update st.acc (Nat.find hex) _ i = _
      rw [Function.update_of_ne hi]
      rw [ite_eq_right]
      rintro ⟨hiK, hni, hall⟩
      apply hi
      apply le_antisymm
      · by_contra hlt
        exact (Nat.find_spec hex).2 (hall _ (by omega))
      · exact Nat.find_min' hex ⟨hiK, hni⟩
  · rw [dite_eq_right hex]
    rw [ite_eq_right]
    rintro ⟨hiK, hni, -⟩
    exact hex ⟨i, hiK, hni⟩

lemma forest_nil (i : ℕ) : forest G i ([] : List (Event E)) = ∅ := by
  have h0 : ∀ i, inp G i ([] : List (Event E)) = [] := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => show (Section08.pass G (inp G i [])).2 = []; rw [ih]; rfl
  simp [forest, h0, Section08.pass]

/-- **Characterisation of the selected forest.** For `i < K`, the forest of Kruskal pass `i` is
the set of initial-tree edges inserted while their ends were not joined in partition `i`, together
with the occurrences accepted at index `i`. -/
theorem forest_eq_treeSel_union_acc (l : List (Event E)) {i : ℕ} (hi : i < K) :
    forest G i l = TreeSel G K i l ∪ (runEvents G K PState.empty l).acc i := by
  induction l using List.reverseRecOn with
  | nil => simp [forest_nil, treeSel_nil, runEvents, PState.empty]
  | append_singleton l ev ih =>
    rw [forest_snoc, treeSel_snoc, runEvents_snoc]
    set st := runEvents G K PState.empty l with hst
    have hF : (Section08.pass G (inp G i l)).1 = forest G i l := rfl
    have hJ : ∀ u v, G.Joined (forest G i l) u v ↔ joinedAt G st i u v :=
      passes_prefix G K l i hi
    cases ev with
    | tree e =>
      rw [ite_eq_left (show Surv G i l (.tree e) from trivial)]
      simp only [kstep, hF, step, treeNew]
      by_cases hj : joinedAt G st i (G.ends e).1 (G.ends e).2
      · rw [ite_eq_left ((hJ _ _).2 hj), ite_eq_left hj, union_empty]
        exact ih
      · rw [ite_eq_right (fun h => hj ((hJ _ _).1 h)), ite_eq_right hj, ih]
        ext f; simp
    | occ e =>
      have hsurv : Surv G i l (.occ e) ↔ ∀ j < i, joinedAt G st j (G.ends e).1 (G.ends e).2 := by
        simp only [Surv]
        exact forall₂_congr fun j hj => passes_prefix G K l j (by omega) _ _
      rw [step_occ_acc, treeNew, union_empty]
      by_cases hs : Surv G i l (.occ e)
      · rw [ite_eq_left hs]
        simp only [kstep, hF]
        by_cases hj : joinedAt G st i (G.ends e).1 (G.ends e).2
        · rw [ite_eq_left ((hJ _ _).2 hj)]
          rw [ite_eq_right (fun h => h.2.1 hj)]
          exact ih
        · rw [ite_eq_right (fun h => hj ((hJ _ _).1 h))]
          rw [ite_eq_left ⟨hi, hj, hsurv.1 hs⟩, ih]
          ext f; simp
      · rw [ite_eq_right hs, ite_eq_right (fun h => hs (hsurv.2 h.2.2))]
        exact ih

end Math

/-! ### The recording run -/

section Machine

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Section08.StepProgram
  ExactMinCut.Section08.RunProgram ExactMinCut.Section08.UnionFind

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-- For an initial-tree event: load its edge, find both roots in partition `i` (register `22`)
and, if they differ, set the record flag `REC + e` (register `23`). -/
def recCheck : Stmt :=
  .seq (.assign 14 (.load (.bin .add evAddr (.const 1))))
    (.seq (.assign 15 loadU) (.seq (.assign 16 loadV) (.seq (.assign 17 (.reg 22))
      (.seq prep (.cond (.bin .eq (.reg 5) (.reg 6)) .nop
        (.store (.bin .add (.reg 23) (.reg 14)) (.const 1)))))))

/-- The record check runs only before initial-tree events (kind `0`). -/
def recPre : Stmt := .cond (.load evAddr) .nop recCheck

/-- One event of the recording run: the check, then the union–find event body. -/
def recBody : Stmt := .seq recPre runBodyUF

/-- `while i < q: recBody`. -/
def recLoop : Stmt := .loop (.bin .lt (.reg 19) (.reg 20)) recBody

/-- The recording event-list program. -/
def recRun : Stmt :=
  .seq (.assign 2 (.reg 13)) (.seq (.assign 3 (.reg 13)) (.seq (.assign 19 (.const 0)) recLoop))

/-- The layout of the recording run: the union–find run layout, the record region
`[REC, REC + m)` between the event list and the flag regions, and `i < K`. -/
def RecLayout (w n m K P Z A T q Ev REC i : ℕ) : Prop :=
  RunLayoutU w n m K P Z A T q Ev ∧ Ev + 2 * q ≤ REC ∧ REC + m ≤ T ∧ i < K

lemma take_succ_eq {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]

lemma treeSel_take_succ (G : Multigraph (Fin n) (Fin m)) (K i : ℕ) (evs : List (Event (Fin m)))
    (j : ℕ) (hj : j < evs.length) :
    TreeSel G K i (evs.take (j + 1)) =
      TreeSel G K i (evs.take j) ∪ treeNew G i (runEvents G K PState.empty (evs.take j)) evs[j] := by
  rw [take_succ_eq evs j hj, treeSel_snoc]

/-- The encoding only reads memory outside the record region. -/
lemma encU_congr {G : Multigraph (Fin n) (Fin m)} {K P Z A T REC : ℕ} {S : PState (Fin m)}
    {M M' : ℕ → ℕ} (hL : LayoutU w n m K P Z A T) (h2m : 2 * m ≤ REC) (hRT : REC + m ≤ T)
    (hM : ∀ x, (x < REC ∨ REC + m ≤ x) → M' x = M x) (h : EncU G K P Z A T S M) :
    EncU G K P Z A T S M' := by
  obtain ⟨hE, hUF, hA, hT⟩ := h
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL
  refine ⟨fun f => ?_, fun i hi => ?_, fun i hi f => ?_, fun f => ?_⟩
  · have := f.2
    rw [hM _ (Or.inl (by omega)), hM _ (Or.inl (by omega))]; exact hE f
  · obtain ⟨d, hI, hiff⟩ := hUF i hi
    have e1 : pf M' (P + i * n) = pf M (P + i * n) :=
      funext fun y => hM _ (Or.inr (by omega))
    have e2 : pf M' (Z + i * n) = pf M (Z + i * n) :=
      funext fun y => hM _ (Or.inr (by omega))
    exact ⟨d, by rw [e1, e2]; exact hI, by rw [e1]; exact hiff⟩
  · rw [hM _ (Or.inr (by omega))]; exact hA i hi f
  · rw [hM _ (Or.inr (by omega))]; exact hT f

lemma evIn_congr {Ev q REC : ℕ} {evs : List (Event (Fin m))} {M M' : ℕ → ℕ}
    (hq : evs.length = q) (hEv : Ev + 2 * q ≤ REC)
    (hM : ∀ x, x < REC → M' x = M x) (h : EvIn Ev evs M) : EvIn Ev evs M' := by
  intro j hj
  rw [hM _ (by omega), hM _ (by omega)]
  exact h j hj

/-- **The record check.** -/
theorem recCheck_triple (G : Multigraph (Fin n) (Fin m)) {K P Z A T Ev REC i j : ℕ}
    (st0 : State) (hw : 2 < 2 ^ w) (hL : LayoutU w n m K P Z A T) (hi : i < K)
    (S : PState (Fin m)) (hEnc : EncU G K P Z A T S st0.mem) (e : Fin m)
    (hedge : st0.mem (Ev + 2 * j + 1) = e) (h19 : st0.regs 19 = j) (h21 : st0.regs 21 = Ev)
    (hEvw : Ev + 2 * j + 1 < 2 ^ w) (h0 : st0.regs 0 = n) (h9 : st0.regs 9 = Z)
    (h10 : st0.regs 10 = P) (h22 : st0.regs 22 = i) (h23 : st0.regs 23 = REC)
    (hRECw : REC + m < 2 ^ w) :
    Triple w p ω (· = st0) recCheck
      (fun o st => o = .normal ∧
        (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 →
          st.regs r = st0.regs r) ∧
        st.regs 2 = P + i * n ∧ st.regs 3 = Z + i * n ∧
        st.mem = (if joinedAt G S i (G.ends e).1 (G.ends e).2 then st0.mem
          else Function.update st0.mem (REC + e) 1))
      (28 * Nat.log 2 n + 80) := by
  obtain ⟨hE, hUF, -, -⟩ := hEnc
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL
  have hw1 : 1 < 2 ^ w := by omega
  have he := e.2
  have u2 := (G.ends e).1.2
  have v2 := (G.ends e).2.2
  set u := (G.ends e).1 with hu
  set v := (G.ends e).2 with hv
  let s1 : State := { st0 with regs := Function.update st0.regs 14 e }
  let s2 : State := { s1 with regs := Function.update s1.regs 15 u }
  let s3 : State := { s2 with regs := Function.update s2.regs 16 v }
  let s4 : State := { s3 with regs := Function.update s3.regs 17 i }
  have t1 : Triple w p ω (· = st0) (.assign 14 (.load (.bin .add evAddr (.const 1))))
      (fun o s => o = .normal ∧ s = s1) 9 := by
    have h2j : 2 * j < 2 ^ w := by omega
    have hEj : Ev + 2 * j < 2 ^ w := by omega
    exact E_assign (by simp [evAddr, Expr.eval, BinOp.eval, h21, h19, hw, hw1, h2j, hEj, hEvw,
      hedge])
  have hu1 : st0.mem (2 * e) = u := (hE e).1
  have hv1 : st0.mem (2 * e + 1) = v := (hE e).2
  have t2 : Triple w p ω (· = s1) (.assign 15 loadU) (fun o s => o = .normal ∧ s = s2) 5 := by
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    exact E_assign (by simp [loadU, s1, Expr.eval, BinOp.eval, hw, this, hu1])
  have t3 : Triple w p ω (· = s2) (.assign 16 loadV) (fun o s => o = .normal ∧ s = s3) 7 := by
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    have h' : 2 * (e : ℕ) + 1 < 2 ^ w := by omega
    exact E_assign (by simp [loadV, s2, s1, Expr.eval, BinOp.eval, hw, hw1, this, h', hv1])
  have t4 : Triple w p ω (· = s3) (.assign 17 (.reg 22)) (fun o s => o = .normal ∧ s = s4) 2 :=
    E_assign (by simp [Expr.eval, s3, s2, s1, h22])
  obtain ⟨d, hd, hdJ⟩ := hUF i hi
  have hiK := blk_end (n := n) hi
  have t5 := prep_triple (w := w) (p := p) (ω := ω) s4 (d := d) (u := u) (v := v) hw1
    (by simp [s4, s3, s2, s1, h0]) (by simp [s4, s3, s2, s1, h9])
    (by simp [s4, s3, s2, s1, h10]) (by simp [s4]) (by simp [s4, s3, s2])
    (by simp [s4, s3]) u2 v2 (by omega) (by omega) hd
  set ru := rt (pf st0.mem (P + i * n)) d u
  set rv := rt (pf st0.mem (P + i * n)) d v
  have hJ : ru = rv ↔ joinedAt G S i u v := hdJ (G.ends e).1 (G.ends e).2
  have hfr4 : ∀ r, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → s4.regs r = st0.regs r := by
    intro r a b c d'
    simp [s4, s3, s2, s1, Function.update_of_ne a, Function.update_of_ne b,
      Function.update_of_ne c, Function.update_of_ne d']
  have h14 : s4.regs 14 = e := by simp [s4, s3, s2, s1]
  have h23' : s4.regs 23 = REC := by rw [hfr4 23 (by omega) (by omega) (by omega) (by omega), h23]
  have t6 : Triple w p ω (fun st => st.mem = s4.mem ∧ st.regs 2 = P + i * n ∧
        st.regs 3 = Z + i * n ∧ st.regs 5 = ru ∧ st.regs 6 = rv ∧
        ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → st.regs r = s4.regs r)
      (.cond (.bin .eq (.reg 5) (.reg 6)) .nop
        (.store (.bin .add (.reg 23) (.reg 14)) (.const 1)))
      (fun o st => o = .normal ∧
        (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 →
          st.regs r = st0.regs r) ∧
        st.regs 2 = P + i * n ∧ st.regs 3 = Z + i * n ∧
        st.mem = (if joinedAt G S i (G.ends e).1 (G.ends e).2 then st0.mem
          else Function.update st0.mem (REC + e) 1)) 9 := by
    rintro s ⟨hm, h2, h3, h5, h6, hfr⟩
    have hregs : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 →
        s.regs r = st0.regs r := fun r a b c d1 e1 f1 g1 h1 => (hfr r a b c d1).trans
      (hfr4 r e1 f1 g1 h1)
    by_cases hj : joinedAt G S i u v
    · have hr : ru = rv := hJ.2 hj
      have hev : (Expr.bin .eq (.reg 5) (.reg 6)).eval w s = some 1 := by
        simp [Expr.eval, BinOp.eval, h5, h6, hr, hw1]
      refine triple_cost_mono (E_condT (s := .nop) hev one_ne_zero (triple_conseq (triple_nop _)
        (fun x hx => ?_) (fun _ _ h => h) le_rfl)) (by simp [Expr.size]) s rfl
      subst hx
      refine ⟨rfl, hregs, h2, h3, ?_⟩
      rw [ite_eq_left hj, hm]
    · have hr : ru ≠ rv := fun h => hj (hJ.1 h)
      have hev : (Expr.bin .eq (.reg 5) (.reg 6)).eval w s = some 0 := by
        simp [Expr.eval, BinOp.eval, h5, h6, hr]
      have hadr : (Expr.bin .add (.reg 23) (.reg 14)).eval w s = some (REC + e) := by
        have : REC + (e : ℕ) < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, hfr 23 (by omega) (by omega) (by omega) (by omega),
          hfr 14 (by omega) (by omega) (by omega) (by omega), h23', h14, this]
      have hone : (Expr.const 1).eval w s = some 1 := by simp [Expr.eval, hw1]
      refine triple_cost_mono (E_condF (s := .nop) hev (triple_conseq (E_store hadr hone)
        (fun _ h => h) (fun o x ⟨ho, hx⟩ => ?_) le_rfl)) (by simp [Expr.size]) s rfl
      subst hx
      refine ⟨ho, hregs, h2, h3, ?_⟩
      rw [ite_eq_right hj, hm]
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4
    (triple_seq (triple_conseq t5 (fun _ h => h) (fun o st ⟨ho, hm, h2, h3, h5, h6, hfr⟩ =>
      ⟨ho, hm, h2, h3, h5, h6, hfr⟩) le_rfl) t6))))
  have hdu := d_le_log hd u2
  have hdv := d_le_log hd v2
  refine triple_cost_mono hall ?_
  omega

variable (G : Multigraph (Fin n) (Fin m)) (K P Z A T Ev REC i : ℕ)
  (evs : List (Event (Fin m)))

/-- Invariant of the recording loop with `k` events remaining: the union–find loop invariant,
the index and record base in registers `22`, `23`, and the record flags are `TreeSel` of the
processed prefix. -/
def RecInv (k : ℕ) (st : State) : Prop :=
  RInvU G K P Z A T Ev PState.empty evs k st ∧ st.regs 22 = i ∧ st.regs 23 = REC ∧
    ∀ f : Fin m, st.mem (REC + f) = 1 ↔ f ∈ TreeSel G K i (evs.take (evs.length - k))

variable {G K P Z A T Ev REC i evs}

/-- The cost of one record check. -/
def recPreCost (n : ℕ) : ℕ := 28 * Nat.log 2 n + 87

theorem recPre_triple (hw : 2 < 2 ^ w)
    (hL : RecLayout w n m K P Z A T evs.length Ev REC i) (k : ℕ) :
    Triple w p ω (RecInv G K P Z A T Ev REC i evs (k + 1)) recPre
      (fun o st => o = .normal ∧ RInvU G K P Z A T Ev PState.empty evs (k + 1) st ∧
        st.regs 22 = i ∧ st.regs 23 = REC ∧
        ∀ f : Fin m, st.mem (REC + f) = 1 ↔
          f ∈ TreeSel G K i (evs.take (evs.length - k))) (recPreCost n) := by
  rintro st ⟨hI, h22, h23, hF⟩
  have hI' := hI
  obtain ⟨hk, hreg, h19, h2, h3, hEv, hEnc⟩ := hI
  obtain ⟨h0, h1, h9, h10, h11, h12, h13, h20, h21⟩ := hreg
  obtain ⟨⟨hLay, hmEv, hEvT⟩, hEvR, hRT, hiK⟩ := hL
  have hLay' := hLay
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLay'
  have hw1 : 1 < 2 ^ w := by omega
  set q := evs.length with hq
  set j := q - (k + 1) with hjdef
  have hj : j < q := by omega
  have hqk : q - k = j + 1 := by omega
  obtain ⟨hkind, hedge⟩ := hEv j hj
  have hts := treeSel_take_succ G K i evs j hj
  have h2j : 2 * j < 2 ^ w := by omega
  have hEj : Ev + 2 * j < 2 ^ w := by omega
  rw [hqk]
  have hsel : RInvU G K P Z A T Ev PState.empty evs (k + 1) st := hI'
  cases hev : evs[j] with
  | occ e =>
    rw [hev] at hkind
    have hg : (Expr.load evAddr).eval w st = some 1 := by
      simp [evAddr, Expr.eval, BinOp.eval, h21, h19, hw, h2j, hEj, hkind, kindOf]
    refine triple_cost_mono (E_condT (s := .nop) hg one_ne_zero (triple_conseq (triple_nop _)
      (fun x hx => ?_) (fun _ _ h => h) le_rfl)) (by simp only [recPreCost, evAddr, Expr.size]; omega) st rfl
    subst hx
    refine ⟨rfl, hsel, h22, h23, fun f => ?_⟩
    rw [hts, hev]; simp only [treeNew, union_empty]; exact hF f
  | tree e =>
    rw [hev] at hkind hedge
    have hg : (Expr.load evAddr).eval w st = some 0 := by
      simp [evAddr, Expr.eval, BinOp.eval, h21, h19, hw, h2j, hEj, hkind, kindOf]
    have hc := recCheck_triple (p := p) (ω := ω) G (Ev := Ev) (REC := REC) st hw hLay hiK
      (runEvents G K PState.empty (evs.take j)) (by simpa [hjdef] using hEnc) e
      (by simpa [edgeOf] using hedge) h19 h21 (by omega) h0 h9 h10 h22 h23 (by omega)
    refine triple_cost_mono (E_condF (s := .nop) hg (triple_conseq hc (fun _ h => h)
      (fun o x hx => ?_) le_rfl)) (by simp only [recPreCost, evAddr, Expr.size]; omega) st rfl
    obtain ⟨ho, hregs, hx2, hx3, hxm⟩ := hx
    have kr : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 →
        x.regs r = st.regs r := hregs
    have hmem : ∀ y, (y < REC ∨ REC + m ≤ y) → x.mem y = st.mem y := by
      intro y hy
      rw [hxm]; split_ifs
      · rfl
      · have : y ≠ REC + e := by have := e.2; omega
        exact Function.update_of_ne this _ _
    refine ⟨ho, ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun f => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [kr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)] <;> assumption
    · rw [kr 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact h19
    · rw [hx2]; omega
    · rw [hx3]; omega
    · exact evIn_congr rfl hEvR (fun y hy => hmem y (Or.inl hy)) hEv
    · exact encU_congr hLay (by omega) hRT hmem hEnc
    · rw [kr 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact h22
    · rw [kr 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact h23
    · rw [hts, hev, hxm]
      simp only [treeNew]
      have hF' := hF f
      split_ifs with hjn
      · rw [union_empty]; exact hF'
      · rw [mem_union, mem_singleton]
        by_cases hfe : f = e
        · subst hfe; simp
        · have : REC + (f : ℕ) ≠ REC + e := fun h => hfe (Fin.ext (by omega))
          rw [Function.update_of_ne this, hF']
          simp [hfe]

lemma above_runBodyUF : Above RsU runBodyUF := by
  refine ⟨fun h => ?_, ⟨above_occProgUF, above_treeProgUF⟩, fun h => ?_⟩
  · simp [RsU] at h
  · simp [RsU] at h

lemma runBodyUF_not_writes {r : ℕ} (h2 : r ≠ 2) (h3 : r ≠ 3) (h5 : r ≠ 5) (h6 : r ≠ 6)
    (h14 : r ≠ 14) (h15 : r ≠ 15) (h16 : r ≠ 16) (h17 : r ≠ 17) (h18 : r ≠ 18) (h19 : r ≠ 19) :
    ¬ runBodyUF.Writes r := by
  simp [Stmt.Writes, runBodyUF, occProgUF, occLoopUF, occBodyUF, occFinal, treeProgUF,
    treeLoopUF, treeBodyUF, prep, findP, unionP, UnionFind.attach, incr]
  omega

/-- The union–find event body keeps the index, the record base and the record flags. -/
theorem runBodyUF_rec (hw : 2 < 2 ^ w) (hL : RecLayout w n m K P Z A T evs.length Ev REC i)
    (F : Finset (Fin m)) (k : ℕ) :
    Triple w p ω (fun st => RInvU G K P Z A T Ev PState.empty evs (k + 1) st ∧
        st.regs 22 = i ∧ st.regs 23 = REC ∧ ∀ f : Fin m, st.mem (REC + f) = 1 ↔ f ∈ F) runBodyUF
      (fun o st => o = .normal ∧ RInvU G K P Z A T Ev PState.empty evs k st ∧
        st.regs 22 = i ∧ st.regs 23 = REC ∧ ∀ f : Fin m, st.mem (REC + f) = 1 ↔ f ∈ F)
      (evCostU n K + 22) := by
  rintro st ⟨hI, h22, h23, hF⟩
  obtain ⟨hRL, hEvR, hRT, hiK⟩ := hL
  have hRL' := hRL
  have hI' := hI
  obtain ⟨-, ⟨-, -, h9, h10, -, h12, h13, -, -⟩, -, h2, h3, -, -⟩ := hI'
  obtain ⟨hLay, -, -⟩ := hRL'
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLay
  obtain ⟨N, o, st', c, he, ⟨ho, hI''⟩, hc⟩ := runBodyUF_triple (p := p) (ω := ω) hw hRL k st hI
  have hRs : ∀ r, RsU r → T ≤ st.regs r := by
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h2
    · exact h3
    · rw [h9]; omega
    · rw [h10]; omega
    · rw [h12]; omega
    · rw [h13]
  have hfr := above_frame RsU T N runBodyUF st o st' c he above_runBodyUF hRs
  refine ⟨N, o, st', c, he, ⟨ho, hI'', ?_, ?_, fun f => ?_⟩, hc⟩
  · rw [regs_frame 22 N runBodyUF st o st' c he (runBodyUF_not_writes (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
    exact h22
  · rw [regs_frame 23 N runBodyUF st o st' c he (runBodyUF_not_writes (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
    exact h23
  · have := f.2
    rw [hfr.2 _ (by omega)]; exact hF f

theorem recBody_triple (hw : 2 < 2 ^ w) (hL : RecLayout w n m K P Z A T evs.length Ev REC i)
    (k : ℕ) :
    Triple w p ω (RecInv G K P Z A T Ev REC i evs (k + 1)) recBody
      (fun o st => o = .normal ∧ RecInv G K P Z A T Ev REC i evs k st)
      (recPreCost n + evCostU n K + 23) := by
  have h1 := recPre_triple (G := G) (p := p) (ω := ω) hw hL k
  have h2 := runBodyUF_rec (G := G) (p := p) (ω := ω) hw hL
    (TreeSel G K i (evs.take (evs.length - k))) k
  refine triple_cost_mono (triple_seq h1 (triple_conseq h2 (fun _ h => h)
    (fun o st ⟨ho, hI, h22, h23, hF⟩ => ⟨ho, hI, h22, h23, hF⟩) le_rfl)) (by omega)

theorem recLoop_triple (hw : 2 < 2 ^ w) (hL : RecLayout w n m K P Z A T evs.length Ev REC i)
    (k : ℕ) :
    Triple w p ω (RecInv G K P Z A T Ev REC i evs k) recLoop
      (fun o st => o = .normal ∧ RecInv G K P Z A T Ev REC i evs 0 st)
      (k * (recPreCost n + evCostU n K + 27) + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have h := triple_loop (I := RecInv G K P Z A T Ev REC i evs)
    (e := .bin .lt (.reg 19) (.reg 20)) (b := recPreCost n + evCostU n K + 23)
    (fun k st hst => ?_) (fun st hst => ?_) (recBody_triple (G := G) (p := p) (ω := ω) hw hL) k
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨⟨hk, ⟨-, -, -, -, -, -, -, h20, -⟩, h19, -⟩, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    have hlt : st.regs 19 < st.regs 20 := by rw [h19, h20]; omega
    rw [eval_lt hw1]; simp [hlt]
  · obtain ⟨⟨-, ⟨-, -, -, -, -, -, -, h20, -⟩, h19, -⟩, -⟩ := hst
    rw [eval_lt hw1, h19, h20]; simp

/-- **The recording run.** From the parameter registers, the event list and a state encoding the
empty process with all record flags `≠ 1`, `recRun` ends with the encoding of `runEvents evs` and
record flags equal to `TreeSel G K i evs`, keeping the parameter registers. -/
theorem recRun_triple (st0 : State) (hw : 2 < 2 ^ w)
    (hL : RecLayout w n m K P Z A T evs.length Ev REC i)
    (hreg : RunRegsU n m K P Z A T evs.length Ev st0.regs) (h22 : st0.regs 22 = i)
    (h23 : st0.regs 23 = REC) (hEv : EvIn Ev evs st0.mem)
    (hEnc : EncU G K P Z A T PState.empty st0.mem) (hz : ∀ f : Fin m, st0.mem (REC + f) ≠ 1) :
    Triple w p ω (· = st0) recRun
      (fun o st => o = .normal ∧ RunRegsU n m K P Z A T evs.length Ev st.regs ∧
        st.regs 22 = i ∧ st.regs 23 = REC ∧
        EncU G K P Z A T (runEvents G K PState.empty evs) st.mem ∧
        ∀ f : Fin m, st.mem (REC + f) = 1 ↔ f ∈ TreeSel G K i evs)
      (evs.length * (recPreCost n + evCostU n K + 27) + 13) := by
  obtain ⟨h0, h1, h9, h10, h11, h12, h13, h20, h21⟩ := hreg
  let st1 : State := { st0 with regs := Function.update st0.regs 2 T }
  let st2 : State := { st1 with regs := Function.update st1.regs 3 T }
  have t1 : Triple w p ω (· = st0) (.assign 2 (.reg 13)) (fun o s => o = .normal ∧ s = st1) 2 :=
    E_assign (by simp [Expr.eval, h13])
  have t2 : Triple w p ω (· = st1) (.assign 3 (.reg 13)) (fun o s => o = .normal ∧ s = st2) 2 :=
    E_assign (by simp [Expr.eval, st1, h13])
  have t3 : Triple w p ω (· = st2) (.assign 19 (.const 0))
      (fun o s => o = .normal ∧ RecInv G K P Z A T Ev REC i evs evs.length s) 2 := by
    refine triple_conseq (E_assign (v := 0) (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega]))
      (fun _ h => h) ?_ le_rfl
    rintro o s ⟨ho, rfl⟩
    refine ⟨ho, ⟨le_rfl, ?_, by simp, by simp [st2, st1], by simp [st2], ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [RunRegsU, st2, st1, h0, h1, h9, h10, h11, h12, h13, h20, h21]
    · simpa [st2, st1] using hEv
    · simpa [st2, st1, runEvents] using hEnc
    · simp [st2, st1, h22]
    · simp [st2, st1, h23]
    · intro f
      simp only [st2, st1, Nat.sub_self, List.take_zero, treeSel_nil, Finset.notMem_empty,
        iff_false]
      exact hz f
  have t4 := recLoop_triple (G := G) (p := p) (ω := ω) hw hL evs.length
  refine triple_conseq (triple_seq t1 (triple_seq t2 (triple_seq t3 t4))) (fun _ h => h)
    (fun o st h => ?_) (by omega)
  obtain ⟨ho, ⟨-, hR, -, -, -, -, hE⟩, h22', h23', hF⟩ := h
  refine ⟨ho, hR, h22', h23', by simpa using hE, fun f => by simpa using hF f⟩

/-- `mem (A + i·m + f)`: the accepted flag of index `i` (registers `12`, `22`, `1`, `24`). -/
def accAt : Expr :=
  .load (.bin .add (.bin .add (.reg 12) (.bin .mul (.reg 22) (.reg 1))) (.reg 24))

/-- Set the record flag of `f` (register `24`) when its accepted flag of index `i` is set. -/
def mergeBody : Stmt :=
  .seq (.cond (.bin .eq accAt (.const 1)) (.store (.bin .add (.reg 23) (.reg 24)) (.const 1))
      .nop)
    (.assign 24 (.bin .add (.reg 24) (.const 1)))

/-- `while f < m: mergeBody`. -/
def mergeLoop : Stmt := .loop (.bin .lt (.reg 24) (.reg 1)) mergeBody

/-- The merge pass. -/
def mergeProg : Stmt := .seq (.assign 24 (.const 0)) mergeLoop

/-- Invariant of the merge loop with `k` edges remaining. -/
def MInv (m REC : ℕ) (R M0 : ℕ → ℕ) (F Acc : Finset (Fin m)) (k : ℕ) (st : State) : Prop :=
  k ≤ m ∧ st.regs 24 = m - k ∧ (∀ r, r ≠ 24 → st.regs r = R r) ∧
    (∀ x, (x < REC ∨ REC + m ≤ x) → st.mem x = M0 x) ∧
    ∀ f : Fin m, st.mem (REC + f) = 1 ↔ f ∈ F ∨ ((f : ℕ) < m - k ∧ f ∈ Acc)

theorem mergeBody_triple {A REC T i K : ℕ} {R M0 : ℕ → ℕ} {F Acc : Finset (Fin m)}
    (hw : 2 < 2 ^ w) (hR1 : R 1 = m) (hR12 : R 12 = A) (hR22 : R 22 = i) (hR23 : R 23 = REC)
    (hRT : REC + m ≤ T) (hTA : T ≤ A) (hiK : i < K) (hAw : A + K * m < 2 ^ w)
    (hAcc : ∀ f : Fin m, M0 (A + i * m + f) = 1 ↔ f ∈ Acc) (k : ℕ) :
    Triple w p ω (MInv m REC R M0 F Acc (k + 1)) mergeBody
      (fun o st => o = .normal ∧ MInv m REC R M0 F Acc k st) 21 := by
  rintro st ⟨hk, h24, hR, hM, hF⟩
  have hw1 : 1 < 2 ^ w := by omega
  set f := m - (k + 1) with hfdef
  have hfm : f < m := by omega
  have hblk : i * m + f < K * m := blk_lt (m := m) hiK hfm
  have hr1 : st.regs 1 = m := (hR 1 (by omega)).trans hR1
  have hr12 : st.regs 12 = A := (hR 12 (by omega)).trans hR12
  have hr22 : st.regs 22 = i := (hR 22 (by omega)).trans hR22
  have hr23 : st.regs 23 = REC := (hR 23 (by omega)).trans hR23
  have him : i * m < 2 ^ w := by omega
  have hAim : A + i * m < 2 ^ w := by omega
  have hAimf : A + i * m + f < 2 ^ w := by omega
  have hmemA : st.mem (A + i * m + f) = M0 (A + i * m + f) := hM _ (Or.inr (by omega))
  have hacc := hAcc ⟨f, hfm⟩
  simp only at hacc
  have hinc : ∀ st' : State, st'.regs 24 = f → (∀ r, r ≠ 24 → st'.regs r = R r) →
      (∀ x, (x < REC ∨ REC + m ≤ x) → st'.mem x = M0 x) →
      (∀ g : Fin m, st'.mem (REC + g) = 1 ↔ g ∈ F ∨ ((g : ℕ) < m - k ∧ g ∈ Acc)) →
      Triple w p ω (· = st') (.assign 24 (.bin .add (.reg 24) (.const 1)))
        (fun o s => o = .normal ∧ MInv m REC R M0 F Acc k s) 4 := by
    intro st' h24' hR' hM' hF'
    have hf1 : f + 1 < 2 ^ w := by omega
    refine triple_conseq (E_assign (v := f + 1) (by simp [Expr.eval, BinOp.eval, h24', hw1, hf1]))
      (fun _ h => h) (fun o s ⟨ho, hs⟩ => ?_) le_rfl
    subst hs
    refine ⟨ho, by omega, by simp; omega, fun r hr => by simp [Function.update_of_ne hr, hR' r hr],
      hM', hF'⟩
  by_cases hfa : (⟨f, hfm⟩ : Fin m) ∈ Acc
  · have hev : (Expr.bin .eq accAt (.const 1)).eval w st = some 1 := by
      simp [accAt, Expr.eval, BinOp.eval, hr12, hr22, hr1, h24, him, hAim, hAimf, hmemA,
        hacc.2 hfa, hw1]
    have hadr : (Expr.bin .add (.reg 23) (.reg 24)).eval w st = some (REC + f) := by
      have : REC + f < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hr23, h24, this]
    have hone : (Expr.const 1).eval w st = some 1 := by simp [Expr.eval, hw1]
    let st' : State :=
      { st with mem := Function.update st.mem (REC + f) 1, touched := st.touch (REC + f) }
    have tc : Triple w p ω (· = st) (.cond (.bin .eq accAt (.const 1))
        (.store (.bin .add (.reg 23) (.reg 24)) (.const 1)) .nop)
        (fun o s => o = .normal ∧ s = st') 16 :=
      triple_cost_mono (E_condT hev one_ne_zero (E_store hadr hone))
        (by simp [accAt, Expr.size])
    refine triple_cost_mono (triple_seq (B₂ := 4) tc (fun s hs => ?_)) (by omega) st rfl
    subst hs
    refine hinc st' (by simp [st', h24]) (fun r hr => by simp [st', hR r hr])
      (fun x hx => ?_) (fun g => ?_) st' rfl
    · have : x ≠ REC + f := by omega
      simp [st', Function.update_of_ne this, hM x hx]
    · by_cases hg : (g : ℕ) = f
      · have hgf : g = ⟨f, hfm⟩ := Fin.ext hg
        subst hgf
        simp [st', hfa]
        omega
      · have : REC + (g : ℕ) ≠ REC + f := by omega
        simp only [st', Function.update_of_ne this]
        rw [hF g]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, h2⟩
  · have hev : (Expr.bin .eq accAt (.const 1)).eval w st = some 0 := by
      have hne : M0 (A + i * m + f) ≠ 1 := fun h => hfa (hacc.1 h)
      simp [accAt, Expr.eval, BinOp.eval, hr12, hr22, hr1, h24, him, hAim, hAimf, hmemA, hne,
        hw1]
    have tc : Triple w p ω (· = st) (.cond (.bin .eq accAt (.const 1))
        (.store (.bin .add (.reg 23) (.reg 24)) (.const 1)) .nop)
        (fun o s => o = .normal ∧ s = st) 16 :=
      triple_cost_mono (E_condF hev (triple_conseq (triple_nop _) (fun x hx => ⟨rfl, hx⟩)
        (fun _ _ h => h) le_rfl)) (by simp [accAt, Expr.size])
    refine triple_cost_mono (triple_seq (B₂ := 4) tc (fun s hs => ?_)) (by omega) st rfl
    subst hs
    refine hinc s h24 hR hM (fun g => ?_) s rfl
    rw [hF g]
    by_cases hg : (g : ℕ) = f
    · have hgf : g = ⟨f, hfm⟩ := Fin.ext hg
      subst hgf
      simp [hfa]
    · constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h2⟩

theorem mergeProg_triple {A REC T i K : ℕ} (st0 : State) {F Acc : Finset (Fin m)}
    (hw : 2 < 2 ^ w) (h1 : st0.regs 1 = m) (h12 : st0.regs 12 = A) (h22 : st0.regs 22 = i)
    (h23 : st0.regs 23 = REC) (hRT : REC + m ≤ T) (hTA : T ≤ A) (hiK : i < K)
    (hAw : A + K * m < 2 ^ w)
    (hAcc : ∀ f : Fin m, st0.mem (A + i * m + f) = 1 ↔ f ∈ Acc)
    (hF : ∀ f : Fin m, st0.mem (REC + f) = 1 ↔ f ∈ F) :
    Triple w p ω (· = st0) mergeProg
      (fun o st => o = .normal ∧ (∀ r, r ≠ 24 → st.regs r = st0.regs r) ∧
        (∀ x, (x < REC ∨ REC + m ≤ x) → st.mem x = st0.mem x) ∧
        ∀ f : Fin m, st.mem (REC + f) = 1 ↔ f ∈ F ∪ Acc)
      (m * 25 + 7) := by
  have hw1 : 1 < 2 ^ w := by omega
  let st1 : State := { st0 with regs := Function.update st0.regs 24 0 }
  have t1 : Triple w p ω (· = st0) (.assign 24 (.const 0))
      (fun o s => o = .normal ∧ MInv m REC st0.regs st0.mem F Acc m s) 2 := by
    refine triple_conseq (E_assign (v := 0) (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega]))
      (fun _ h => h) ?_ le_rfl
    rintro o s ⟨ho, rfl⟩
    refine ⟨ho, le_rfl, by simp, fun r hr => by simp [Function.update_of_ne hr],
      fun x _ => rfl, fun f => ?_⟩
    rw [hF f]; simp
  have t2 := triple_loop (I := MInv m REC st0.regs st0.mem F Acc)
    (e := .bin .lt (.reg 24) (.reg 1)) (b := 21) (w := w) (p := p) (ω := ω) (body := mergeBody)
    (fun k st hst => ?_) (fun st hst => ?_)
    (mergeBody_triple hw h1 h12 h22 h23 hRT hTA hiK hAw hAcc) m
  · refine triple_conseq (triple_seq t1 t2) (fun _ h => h) (fun o st h => ?_) ?_
    · obtain ⟨ho, -, -, hR, hM, hF'⟩ := h
      refine ⟨ho, hR, hM, fun f => ?_⟩
      rw [hF' f, mem_union]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h⟩
    · simp only [Expr.size]; omega
  · obtain ⟨hk, h24, hR, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    have hr1 : st.regs 1 = m := (hR 1 (by omega)).trans h1
    rw [eval_lt hw1, h24, hr1]; simp; omega
  · obtain ⟨hk, h24, hR, -⟩ := hst
    have hr1 : st.regs 1 = m := (hR 1 (by omega)).trans h1
    rw [eval_lt hw1, h24, hr1]; simp

/-- Clear the record region `[REC, REC + m)`. -/
def zeroRec : Stmt :=
  .seq (.assign 17 (.reg 23)) (.seq (.assign 18 (.bin .add (.reg 23) (.reg 1))) (fill (.const 0)))

theorem zeroRec_triple {REC : ℕ} (st0 : State) (hw : 2 < 2 ^ w) (h1 : st0.regs 1 = m)
    (h23 : st0.regs 23 = REC) (hRw : REC + m < 2 ^ w) :
    Triple w p ω (· = st0) zeroRec
      (fun o st => o = .normal ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = st0.regs r) ∧
        st.mem = fillMem st0.mem REC (REC + m) (fun _ => 0))
      (m * 12 + 12) := by
  have hw1 : 1 < 2 ^ w := by omega
  let s1 : State := { st0 with regs := Function.update st0.regs 17 REC }
  let s2 : State := { s1 with regs := Function.update s1.regs 18 (REC + m) }
  have t1 : Triple w p ω (· = st0) (.assign 17 (.reg 23)) (fun o s => o = .normal ∧ s = s1) 2 :=
    E_assign (by simp [Expr.eval, h23])
  have t2 : Triple w p ω (· = s1) (.assign 18 (.bin .add (.reg 23) (.reg 1)))
      (fun o s => o = .normal ∧ s = s2) 4 :=
    E_assign (by simp [Expr.eval, BinOp.eval, s1, h23, h1, hRw])
  have t3 := fill_triple (w := w) (p := p) (ω := ω) (val := .const 0) (a := REC) (b := REC + m)
    (f := fun _ => 0) (R := st0.regs) (M := st0.mem) hw1 hRw (by omega)
    (fun st j _ _ _ _ => by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
  have t3' : Triple w p ω (· = s2) (fill (.const 0))
      (fun o st => o = .normal ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = st0.regs r) ∧
        st.mem = fillMem st0.mem REC (REC + m) (fun _ => 0)) (m * 12 + 4) := by
    refine triple_conseq t3 (fun st hst => ?_) (fun _ _ ⟨ho, hR, _, _, hM⟩ => ⟨ho, hR, hM⟩)
      (by simp [Expr.size])
    subst hst
    refine ⟨(fun r a b => by simp [s2, s1, Function.update_of_ne a, Function.update_of_ne b]),
      (by simp [s2]), (by simp [s2, s1]), rfl⟩
  exact triple_cost_mono (triple_seq t1 (triple_seq t2 t3')) (by omega)

/-- **The selected-forest program**: clear the record region, initialise the union–find
partitions, run the events while recording, merge the accepted flags of index `i`. -/
def recAll : Stmt := .seq zeroRec (.seq initProgUF (.seq recRun mergeProg))

/-- The cost bound of `recAll`. -/
def recAllCost (n m K q : ℕ) : ℕ :=
  m * 12 + 12 + (m * 12 + K * m * 12 + K * n * 28 + 57) +
    (q * (recPreCost n + evCostU n K + 27) + 13) + (m * 25 + 7) + 3

/-- **The machine outputs the selected forest.** From the parameter registers (with the index
`i` in register `22` and the record base `REC` in register `23`), the edge array and the event list
in memory, `recAll` halts in a state encoding `runEvents G K ∅ evs` whose record flags are
exactly the forest of Kruskal pass `i`: `mem (REC + f) = 1 ↔ f ∈ forest G i evs`. Cost
`O(K(n + m) + q·K log n)`. -/
theorem recAll_triple (G : Multigraph (Fin n) (Fin m)) {K P Z A T Ev REC i : ℕ}
    (evs : List (Event (Fin m))) (st0 : State) (hw : 2 < 2 ^ w)
    (hL : RecLayout w n m K P Z A T evs.length Ev REC i)
    (hreg : RunRegsU n m K P Z A T evs.length Ev st0.regs) (h22 : st0.regs 22 = i)
    (h23 : st0.regs 23 = REC) (hE : EdgesIn G st0.mem) (hEv : EvIn Ev evs st0.mem) :
    Triple w p ω (· = st0) recAll
      (fun o st => o = .normal ∧ EncU G K P Z A T (runEvents G K PState.empty evs) st.mem ∧
        ∀ f : Fin m, st.mem (REC + f) = 1 ↔ f ∈ forest G i evs)
      (recAllCost n m K evs.length) := by
  have hL' := hL
  obtain ⟨⟨hLay, hmEv, hEvT⟩, hEvR, hRT, hiK⟩ := hL'
  have hLay' := hLay
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLay'
  obtain ⟨h0, h1, h9, h10, h11, h12, h13, h20, h21⟩ := hreg
  have hw1 : 1 < 2 ^ w := by omega
  set M1 := fillMem st0.mem REC (REC + m) (fun _ => 0) with hM1
  have tz := zeroRec_triple (p := p) (ω := ω) st0 hw h1 h23 (by omega)
  -- memory facts after clearing and initialising
  have hM1low : ∀ x, x < REC → M1 x = st0.mem x := by
    intro x hx; simp only [hM1, fillMem]; rw [ite_eq_right (by omega)]
  have hinitlow : ∀ x, x < T → initMemUF M1 n m K P Z A T x = M1 x := by
    intro x hx
    simp only [initMemUF, fillMem]
    rw [ite_eq_right (by omega)]
    exact initMem3_below _ hTA hAP hx
  have hE1 : EdgesIn G M1 := by
    intro f; have := f.2
    rw [hM1low _ (by omega), hM1low _ (by omega)]; exact hE f
  refine triple_cost_mono (triple_seq (B₂ := (m * 12 + K * m * 12 + K * n * 28 + 57) +
    ((evs.length * (recPreCost n + evCostU n K + 27) + 13) + (m * 25 + 7) + 1) + 1) tz
    (fun s hs => ?_)) (by simp only [recAllCost]; omega)
  obtain ⟨hsR, hsM⟩ := hs
  have kr : ∀ r, r ≠ 17 → r ≠ 18 → s.regs r = st0.regs r := hsR
  have ti := initProgUF_triple (p := p) (ω := ω) s hw1 hLay
    ⟨(kr 0 (by omega) (by omega)).trans h0, (kr 1 (by omega) (by omega)).trans h1,
      (kr 9 (by omega) (by omega)).trans h9, (kr 10 (by omega) (by omega)).trans h10,
      (kr 11 (by omega) (by omega)).trans h11, (kr 12 (by omega) (by omega)).trans h12,
      (kr 13 (by omega) (by omega)).trans h13⟩
  refine triple_seq (B₂ := (evs.length * (recPreCost n + evCostU n K + 27) + 13) +
    (m * 25 + 7) + 1) ti (fun s1 hs1 => ?_) s rfl
  obtain ⟨hR1, hMem1⟩ := hs1
  rw [hsM] at hMem1
  have kr1 : ∀ r, r ≠ 17 → r ≠ 18 → s1.regs r = st0.regs r :=
    fun r a b => (hR1 r a b).trans (kr r a b)
  have tr := recRun_triple (G := G) (p := p) (ω := ω) s1 hw hL
    ⟨(kr1 0 (by omega) (by omega)).trans h0, (kr1 1 (by omega) (by omega)).trans h1,
      (kr1 9 (by omega) (by omega)).trans h9, (kr1 10 (by omega) (by omega)).trans h10,
      (kr1 11 (by omega) (by omega)).trans h11, (kr1 12 (by omega) (by omega)).trans h12,
      (kr1 13 (by omega) (by omega)).trans h13, (kr1 20 (by omega) (by omega)).trans h20,
      (kr1 21 (by omega) (by omega)).trans h21⟩
    ((kr1 22 (by omega) (by omega)).trans h22) ((kr1 23 (by omega) (by omega)).trans h23)
    (by
      intro j hj
      rw [hMem1, hinitlow _ (by omega), hinitlow _ (by omega), hM1low _ (by omega),
        hM1low _ (by omega)]
      exact hEv j hj)
    (by rw [hMem1]; exact encU_init G hLay hE1)
    (by
      intro f
      have := f.2
      rw [hMem1, hinitlow _ (by omega)]
      simp only [hM1, fillMem]
      rw [ite_eq_left ⟨by omega, by omega⟩]
      omega)
  refine triple_seq (B₂ := m * 25 + 7) tr (fun s2 hs2 => ?_) s1 rfl
  obtain ⟨hreg2, h22', h23', hEnc2, hF2⟩ := hs2
  obtain ⟨-, h1', -, -, -, h12', -, -, -⟩ := hreg2
  have hAcc : ∀ f : Fin m, s2.mem (A + i * m + f) = 1 ↔
      f ∈ (runEvents G K PState.empty evs).acc i := hEnc2.2.2.1 i hiK
  refine triple_conseq (mergeProg_triple (p := p) (ω := ω) (K := K) (T := T) s2 hw h1' h12'
    h22' h23' hRT (by omega) hiK (by omega) hAcc hF2) (fun _ h => h)
    (fun o st ⟨ho, _, hM, hF⟩ => ⟨ho, encU_congr hLay (by omega) hRT hM hEnc2, fun f => ?_⟩)
    le_rfl s2 rfl
  rw [hF f, forest_eq_treeSel_union_acc G K evs hiK]

/-- **The selected forest of a level.** For the event list of the slot history up to the
horizon, `recAll` writes exactly `selF G S hs M i` as record flags. -/
theorem recAll_selF [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m))
    (S : ExactMinCut.Section09.Schedule (Fin m)) (hs : List ℕ)
    (Mh : ℕ) {K P Z A T Ev REC i : ℕ} (st0 : State) (hw : 2 < 2 ^ w)
    (hL : RecLayout w n m K P Z A T (ExactMinCut.Section09.evsOf S (hs.take ((Mh + 1) * Fintype.card (Fin m)))).length
      Ev REC i)
    (hreg : RunRegsU n m K P Z A T
      (ExactMinCut.Section09.evsOf S (hs.take ((Mh + 1) * Fintype.card (Fin m)))).length Ev st0.regs)
    (h22 : st0.regs 22 = i) (h23 : st0.regs 23 = REC) (hE : EdgesIn G st0.mem)
    (hEv : EvIn Ev
      (ExactMinCut.Section09.evsOf S (hs.take ((Mh + 1) * Fintype.card (Fin m)))) st0.mem) :
    Triple w p ω (· = st0) recAll
      (fun o st => o = .normal ∧ ∀ f : Fin m, st.mem (REC + f) = 1 ↔
        f ∈ ExactMinCut.Section09.selF G S hs Mh i)
      (recAllCost n m K
        (ExactMinCut.Section09.evsOf S (hs.take ((Mh + 1) * Fintype.card (Fin m)))).length) :=
  triple_conseq (recAll_triple G _ st0 hw hL hreg h22 h23 hE hEv) (fun _ h => h)
    (fun _ _ ⟨ho, _, hF⟩ => ⟨ho, hF⟩) le_rfl

end Machine

end ExactMinCut.Section10.LevelForest

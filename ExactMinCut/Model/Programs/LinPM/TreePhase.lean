import Mathlib
import ExactMinCut.Model.Programs.BoruvkaStep

/-!
# One Borůvka phase on a rooted forest, on the machine, in linear time

Paper reference: §4 (linear-time tree path minima, [DRT1992, BuchsbaumEtAl2008]); first machine
stage of King's reduction (`LinPM/King.lean`): the Borůvka tree of a tree is built by Borůvka phases
on the tree itself, each on the *contracted* tree of the previous one, so the total work is
`O(n + n/2 + n/4 + …) = O(n)`.

**Representation.** A rooted forest on the nodes `0, …, k − 1` in *topological numbering*: the
parent `P x` (word address `PA + x`) satisfies `P x ≤ x`, with `P x = x` exactly at roots. The edge
of a non-root node `c` is `c — P c` with weight `R c` at real address `c`.

**The phase** (`phaseProg`), three linear passes:
1. `best[x] := 0` (word address `BB + x`), as in `Boruvka.initBody`;
2. for every node `c`, the edge `c — P c` updates `best` at both ends with the verified update
   `Boruvka.updS` (a heaviest incident edge, earliest on ties): `best` becomes
   `Boruvka.bestP EU EV R k` with `EU c = c`, `EV c = P c` (roots are loops, hence ignored);
3. a forward pass computing the new component labels: node `x` is a *top* (`topF`) if it is a root
   or its edge is selected by neither end; a top gets the next fresh label `cntF x` (the number of
   tops before it), any other node the label of its parent (`labF`). For every top `x` the pass
   writes the contracted forest: new parent `labF (P x)` at `NP + labF x` and new weight `R x` at
   real address `NW + labF x`.

**Results.**
* `labF_le`, `labF_top`, `labF_nontop`, `cntF_succ`: the labels.
* `labF_parent_lt`: the contracted forest is again topologically numbered
  (`labF (P x) < labF x` for every non-root top `x`), so the phase can be iterated.
* **`phaseProg_run`**: from the layout `TL` and the input (`P` at `PA`, weights at real `0 … k−1`)
  the program halts with `best` at `BB`, the labels at `LB`, the contracted forest at `NP` / `NW`,
  the number of components `cntF k` in register `34`, memory outside `[BB, BB + k)` and
  `[LB, NP + k)` unchanged, real memory outside `[NW, NW + k)` unchanged; cost `≤ 262 k + 30`.

Not covered here (the next stage): iterating the phase with the outer bookkeeping (copying the
contracted forest back, writing the Borůvka-tree records `(i, x) ↦ (i + 1, labF x)` with weight
`R (best x − 1)`), and the identification of the iterated labels with a `LinPM.Hier` of the
original tree (`labF x = labF y` iff `x, y` are joined by selected edges).
-/

namespace ExactMinCut.Model.Programs.LinPM

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Model.Programs.Boruvka Finset

noncomputable section

/-! ### The labels, mathematically -/

section Labels

variable (P B : ℕ → ℕ)

/-- `x` is a top: a root, or its edge `x — P x` is selected by neither end. -/
def topF (x : ℕ) : Prop := P x = x ∨ ¬(B x = x + 1 ∨ B (P x) = x + 1)

instance (x : ℕ) : Decidable (topF P B x) := by unfold topF; infer_instance

/-- The number of tops before `j`. -/
def cntF (j : ℕ) : ℕ := ((range j).filter (topF P B)).card

/-- The new component label. -/
def labF (x : ℕ) : ℕ :=
  if topF P B x then cntF P B x else if _h : P x < x then labF (P x) else 0
termination_by x
decreasing_by exact _h

variable {P B}

lemma cntF_succ (j : ℕ) : cntF P B (j + 1) = cntF P B j + if topF P B j then 1 else 0 := by
  unfold cntF
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma cntF_le (j : ℕ) : cntF P B j ≤ j := by
  unfold cntF
  exact (card_filter_le _ _).trans (by simp)

lemma cntF_mono {i j : ℕ} (h : i ≤ j) : cntF P B i ≤ cntF P B j := by
  unfold cntF
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 h))

lemma labF_top {x : ℕ} (h : topF P B x) : labF P B x = cntF P B x := by
  rw [labF]; simp [h]

lemma labF_nontop {x : ℕ} (h : ¬topF P B x) (hx : P x < x) : labF P B x = labF P B (P x) := by
  rw [labF]; simp [h, hx]

lemma labF_le (x : ℕ) : labF P B x ≤ x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [labF]
    split_ifs with h1 h2
    · exact cntF_le x
    · exact (ih _ h2).trans h2.le
    · exact Nat.zero_le _

lemma parent_lt_of_nontop {x : ℕ} (hP : P x ≤ x) (h : ¬topF P B x) : P x < x := by
  have : P x ≠ x := fun he => h (Or.inl he)
  omega

/-- Labels of earlier nodes are below the count. -/
lemma labF_lt_cntF {j : ℕ} (hP : ∀ y < j, P y ≤ y) {x : ℕ} (hx : x < j) :
    labF P B x < cntF P B j := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : topF P B x
    · rw [labF_top h]
      have := cntF_succ (P := P) (B := B) x
      simp only [h, ↓reduceIte] at this
      have := cntF_mono (P := P) (B := B) (show x + 1 ≤ j by omega)
      omega
    · have hlt := parent_lt_of_nontop (hP x hx) h
      rw [labF_nontop h hlt]
      exact ih _ hlt (by omega)

/-- **The contracted forest is topologically numbered.** -/
lemma labF_parent_lt {x : ℕ} (hP : ∀ y < x, P y ≤ y) (ht : topF P B x) (hx : P x < x) :
    labF P B (P x) < labF P B x := by
  rw [labF_top ht]
  exact labF_lt_cntF hP hx

end Labels

/-! ### The program -/

section Prog

/-- One edge `c — P c` of the selection pass (`c` in register `26`). -/
def bestBody : Stmt :=
  .seq (.assign 27 (.reg 26))
    (.seq (.assign 28 (.load (.bin .add (.reg 30) (.reg 26)))) (.seq (updS 27) (.seq (updS 28) incJ)))

/-- Pass 2: the selection pass. -/
def bestLoop : Stmt := .loop (.bin .lt (.reg 26) (.reg 20)) bestBody

/-- `[j = v ∨ ¬(best[j] = j + 1 ∨ best[v] = j + 1)]` with `j, v` in registers `26, 27`. -/
def topE : Expr :=
  .bin .sub (.const 1)
    (.bin .mul (.bin .sub (.const 1) (.bin .eq (.reg 26) (.reg 27)))
      (.bin .lt (.const 0) (.bin .add (eqBest 26) (eqBest 27))))

/-- A top: fresh label, contracted parent and weight. -/
def labThen : Stmt :=
  .seq (.store (.bin .add (.reg 31) (.reg 26)) (.reg 34))
    (.seq (.store (.bin .add (.reg 32) (.reg 34)) (.load (.bin .add (.reg 31) (.reg 27))))
      (.seq (.rstore (.bin .add (.reg 33) (.reg 34)) (RExpr.load (.reg 26)))
        (.assign 34 (.bin .add (.reg 34) (.const 1)))))

/-- Not a top: the parent's label. -/
def labElse : Stmt := .store (.bin .add (.reg 31) (.reg 26)) (.load (.bin .add (.reg 31) (.reg 27)))

/-- One node of the labelling pass. -/
def labBody : Stmt :=
  .seq (.assign 27 (.load (.bin .add (.reg 30) (.reg 26))))
    (.seq (.assign 28 topE) (.seq (.cond (.reg 28) labThen labElse) incJ))

/-- Pass 3: labels and the contracted forest. -/
def labLoop : Stmt := .loop (.bin .lt (.reg 26) (.reg 20)) labBody

/-- **One Borůvka phase on a topologically numbered forest.** -/
def phaseProg : Stmt :=
  .seq zeroJ (.seq Boruvka.initLoop (.seq zeroJ (.seq bestLoop
    (.seq zeroJ (.seq (.assign 34 (.const 0)) labLoop)))))

end Prog

/-! ### Layout and invariants -/

/-- The layout: parent array `[PA, PA + k)`, `best` `[BB, BB + k)`, labels `[LB, LB + k)`,
contracted parents `[NP, NP + k)`; weights at real `[0, k)`, contracted weights `[NW, NW + k)`. -/
structure TL (w k PA BB LB NP NW : ℕ) : Prop where
  hPA : PA + k ≤ BB
  hBB : BB + k ≤ LB
  hLB : LB + k ≤ NP
  hNP : NP + k + 2 < 2 ^ w
  hk : k ≤ NW
  hNW : NW + k < 2 ^ w

section Inv

variable (k PA BB LB NP NW : ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ)

/-- The parameter registers. -/
def Bs (st : State) : Prop :=
  st.regs 20 = k ∧ st.regs 23 = BB ∧ st.regs 30 = PA ∧ st.regs 31 = LB ∧ st.regs 32 = NP ∧
    st.regs 33 = NW

/-- The parent function of the input. -/
def Par (x : ℕ) : ℕ := M0 (PA + x)

/-- The final `best` array. -/
def Bst (x : ℕ) : ℕ := bestP (fun c => c) (Par PA M0) R0 k x

/-- Pass 1 invariant. -/
def J0 (j : ℕ) (st : State) : Prop :=
  Bs k PA BB LB NP NW st ∧ st.regs 26 = j ∧ j ≤ k ∧ st.rmem = R0 ∧
    (∀ a, ¬(BB ≤ a ∧ a < BB + k) → st.mem a = M0 a) ∧ ∀ x < j, st.mem (BB + x) = 0

/-- Pass 2 invariant. -/
def J1 (j : ℕ) (st : State) : Prop :=
  Bs k PA BB LB NP NW st ∧ st.regs 26 = j ∧ j ≤ k ∧ st.rmem = R0 ∧
    (∀ a, ¬(BB ≤ a ∧ a < BB + k) → st.mem a = M0 a) ∧
    ∀ x < k, st.mem (BB + x) = bestP (fun c => c) (Par PA M0) R0 j x

/-- Pass 3 invariant. -/
def J2 (j : ℕ) (st : State) : Prop :=
  Bs k PA BB LB NP NW st ∧ st.regs 26 = j ∧ j ≤ k ∧
    st.regs 34 = cntF (Par PA M0) (Bst k PA M0 R0) j ∧
    (∀ x < k, st.mem (BB + x) = Bst k PA M0 R0 x) ∧
    (∀ a, (a < LB ∨ NP + k ≤ a) → ¬(BB ≤ a ∧ a < BB + k) → st.mem a = M0 a) ∧
    (∀ a, (a < NW ∨ NW + k ≤ a) → st.rmem a = R0 a) ∧
    (∀ x < j, st.mem (LB + x) = labF (Par PA M0) (Bst k PA M0 R0) x) ∧
    ∀ x < j, topF (Par PA M0) (Bst k PA M0 R0) x →
      st.mem (NP + cntF (Par PA M0) (Bst k PA M0 R0) x) =
          labF (Par PA M0) (Bst k PA M0 R0) (Par PA M0 x) ∧
        st.rmem (NW + cntF (Par PA M0) (Bst k PA M0 R0) x) = R0 x

end Inv

/-! ### The loop bodies -/

section Bodies

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {k PA BB LB NP NW : ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ}

lemma bs_upd {st : State} (h : Bs k PA BB LB NP NW st) {r : ℕ} (hr : r = 26 ∨ r = 27 ∨ r = 28 ∨
    r = 29 ∨ r = 34) (v : ℕ) : Bs k PA BB LB NP NW { st with regs := Function.update st.regs r v } := by
  obtain ⟨h20, h23, h30, h31, h32, h33⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [] <;>
    (rw [Function.update_of_ne (by omega)]; assumption)

lemma bs_mem {st : State} (h : Bs k PA BB LB NP NW st) (M : ℕ → ℕ) (t : ℕ) :
    Bs k PA BB LB NP NW { st with mem := M, touched := t } := h

lemma bs_rmem {st : State} (h : Bs k PA BB LB NP NW st) (M : ℕ → ℝ) (t : ℕ) :
    Bs k PA BB LB NP NW { st with rmem := M, touched := t } := h

theorem initB_T (hL : TL w k PA BB LB NP NW) (j : ℕ) (hj : j < k) :
    Triple w p ω (J0 k PA BB LB NP NW M0 R0 j) initBody
      (fun o st => o = .normal ∧ J0 k PA BB LB NP NW M0 R0 (j + 1) st) 10 := by
  refine lift fun st hst => ?_
  obtain ⟨hb, h26, -, hr, hfr, hz⟩ := hst
  obtain ⟨h20, h23, h30, h31, h32, h33⟩ := hb
  have W := hL.hNP; have := hL.hPA; have := hL.hBB; have := hL.hLB
  have b1 : BB + j < 2 ^ w := by omega
  have b2 : j + 1 < 2 ^ w := by omega
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := BB + j) (v := 0) ?_ ?_)
    (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_)) ?_
  · simp [Expr.eval, BinOp.eval, h23, h26, b1]
  · simp [Expr.eval]
  · simp [Expr.eval, BinOp.eval, h26, b2, hw0]
  · refine ⟨rfl, bs_upd (bs_mem ⟨h20, h23, h30, h31, h32, h33⟩ _ _) (Or.inl rfl) _, by simp,
      by omega, hr, fun a ha => ?_, fun x hx => ?_⟩
    · dsimp only
      rw [Function.update_of_ne (fun h => ha ⟨by omega, by omega⟩)]; exact hfr a ha
    · dsimp only
      by_cases hxj : x = j
      · subst hxj; simp
      · rw [Function.update_of_ne (by omega)]; exact hz x (by omega)
  · simp [Expr.size]

theorem bestB_T (hL : TL w k PA BB LB NP NW) (hP : ∀ x < k, Par PA M0 x ≤ x) (j : ℕ)
    (hj : j < k) :
    Triple w p ω (J1 k PA BB LB NP NW M0 R0 j) bestBody
      (fun o st => o = .normal ∧ J1 k PA BB LB NP NW M0 R0 (j + 1) st) 120 := by
  refine lift fun st hst => ?_
  obtain ⟨hb, h26, -, hr, hfr, hbest⟩ := hst
  obtain ⟨h20, h23, h30, h31, h32, h33⟩ := hb
  have W := hL.hNP; have := hL.hPA; have := hL.hBB; have := hL.hLB
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  have hw2 : 2 < 2 ^ w := by omega
  set P := Par PA M0
  have hPj : P j ≤ j := hP j hj
  have mv : st.mem (PA + j) = P j := hfr _ (fun h => by omega)
  set v := P j
  have bu : bestP (fun c : ℕ => c) P R0 j j ≤ j := bestP_le j j
  have bv : bestP (fun c : ℕ => c) P R0 j v ≤ j := bestP_le j v
  set st1 : State := { st with regs := Function.update st.regs 27 j } with hst1
  set st2 : State := { st1 with regs := Function.update st1.regs 28 v } with hst2
  have s23 : st2.regs 23 = BB := by simp [st2, st1, h23]
  have s26 : st2.regs 26 = j := by simp [st2, st1, h26]
  have s27 : st2.regs 27 = j := by simp [st2, st1]
  have s28 : st2.regs 28 = v := by simp [st2, st1]
  have sm : st2.mem = st.mem := rfl
  have srm : st2.rmem = R0 := hr
  set st3 := updSt 27 st2 with hst3
  have t23 : st3.regs 23 = BB := by rw [hst3, updSt_regs]; simp [s23]
  have t26 : st3.regs 26 = j := by rw [hst3, updSt_regs]; simp [s26]
  have t27 : st3.regs 27 = j := by rw [hst3, updSt_regs]; simp [s27]
  have t28 : st3.regs 28 = v := by rw [hst3, updSt_regs]; simp [s28]
  have nu : st3.mem = Function.update st.mem (BB + j)
      (if j ≠ v then upd R0 (bestP (fun c : ℕ => c) P R0 j j) j else bestP (fun c : ℕ => c) P R0 j j) := by
    rw [hst3, updSt_mem, s23, s27, s28, s26, sm, hbest j hj, srm, newVal_eq _ bu]
  have m3v : st3.mem (BB + v) = bestP (fun c : ℕ => c) P R0 j v := by
    rw [nu]
    by_cases huv : j = v
    · rw [← huv]; simp
    · rw [Function.update_of_ne (by omega), hbest v (by omega)]
  have nv : (updSt 28 st3).mem = Function.update st3.mem (BB + v)
      (if j ≠ v then upd R0 (bestP (fun c : ℕ => c) P R0 j v) j else bestP (fun c : ℕ => c) P R0 j v) := by
    rw [updSt_mem, t23, t27, t28, t26, m3v, newVal_eq _ bv, hst3, updSt_rmem, srm]
  have u4 : (updSt 28 st3).regs = Function.update st3.regs 29 (st3.mem (BB + v)) := by
    rw [updSt_regs, t23, t28]
  have hreg : ∀ r, r ≠ 26 → r ≠ 27 → r ≠ 28 → r ≠ 29 → (updSt 28 st3).regs r = st.regs r := by
    intro r h1 h2 h3 h4
    rw [u4, hst3, updSt_regs]
    simp [st2, st1, h2, h3, h4]
  have h26' : (updSt 28 st3).regs 26 = j := by
    rw [u4, hst3, updSt_regs]; simp [st2, st1, h26]
  have hbw : j + 1 < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := j) ?_)
    (CCLin.T_seq (CCLin.T_assign (v := v) ?_)
      (CCLin.T_seq (updS_T 27 (by norm_num) st2 hw2 ?_ ?_ ?_)
        (CCLin.T_seq (updS_T 28 (by norm_num) st3 hw2 ?_ ?_ ?_)
          (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_))))) ?_
  · simp [Expr.eval, h26]
  · have : PA + j < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h30, h26, this, mv, v]
  · rw [s23, s27]; omega
  · rw [s23, s27, sm, hbest j hj, s26]; exact bu
  · rw [s26]; omega
  · rw [t23, t28]; omega
  · rw [t23, t28, m3v, t26]; exact bv
  · rw [t26]; omega
  · simp [Expr.eval, BinOp.eval, h26', hbw, hw0]
  · refine ⟨rfl, ?_, by simp, by omega, ?_, fun a ha => ?_, fun x hx => ?_⟩
    · obtain ⟨-, -, -, -, -, -⟩ := (⟨h20, h23, h30, h31, h32, h33⟩ : Bs k PA BB LB NP NW st)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [] <;>
        rw [Function.update_of_ne (by norm_num), hreg _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)] <;> assumption
    · dsimp only; rw [updSt_rmem, hst3, updSt_rmem]; exact hr
    · dsimp only
      rw [nv, nu, Function.update_of_ne (fun h => ha ⟨by omega, by omega⟩),
        Function.update_of_ne (fun h => ha ⟨by omega, by omega⟩)]
      exact hfr a ha
    · dsimp only
      rw [nv, nu]
      have e1 : bestP (fun c : ℕ => c) P R0 (j + 1) x =
          if AtV (fun c : ℕ => c) P j x then upd R0 (bestP (fun c : ℕ => c) P R0 j x) j else bestP (fun c : ℕ => c) P R0 j x := rfl
      rw [e1]
      by_cases huv : j = v
      · have hn : ¬ AtV (fun c : ℕ => c) P j x := fun h => h.1 huv
        have hjv : ¬ (j ≠ v) := fun h => h huv
        simp only [hn, hjv, ↓reduceIte]
        by_cases hxv : x = v
        · rw [hxv]; simp
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hbest x hx
      · simp only [ne_eq, huv, not_false_eq_true, ite_true]
        by_cases hxu : x = j
        · have ha : AtV (fun c : ℕ => c) P j x := ⟨huv, Or.inl hxu.symm⟩
          simp only [ha, ↓reduceIte]
          rw [Function.update_of_ne (by omega), hxu]; simp
        · by_cases hxv : x = v
          · have ha : AtV (fun c : ℕ => c) P j x := ⟨huv, Or.inr hxv.symm⟩
            simp only [ha, ↓reduceIte]
            rw [hxv]; simp
          · have hn : ¬ AtV (fun c : ℕ => c) P j x := by
              rintro ⟨-, h | h⟩
              · exact hxu h.symm
              · exact hxv h.symm
            simp only [hn, ↓reduceIte]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hbest x hx
  · simp [Expr.size]

lemma T_rstore' {st : State} {a : Expr} {e : RExpr} {x : ℕ} {v : ℝ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.rstore a e)
      (fun o st' => o = .normal ∧
        st' = { st with rmem := Function.update st.rmem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_rstore a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

lemma topE_eval (st : State) (hw : 2 < 2 ^ w)
    (h1 : st.regs 23 + st.regs 26 < 2 ^ w) (h2 : st.regs 23 + st.regs 27 < 2 ^ w)
    (h3 : st.regs 26 + 1 < 2 ^ w) :
    topE.eval w st = some (if st.regs 26 = st.regs 27 ∨
      ¬(st.mem (st.regs 23 + st.regs 26) = st.regs 26 + 1 ∨
        st.mem (st.regs 23 + st.regs 27) = st.regs 26 + 1) then 1 else 0) := by
  have h1' : 1 < 2 ^ w := by omega
  by_cases e1 : st.regs 26 = st.regs 27 <;>
    by_cases e2 : st.mem (st.regs 23 + st.regs 26) = st.regs 26 + 1 <;>
    by_cases e3 : st.mem (st.regs 23 + st.regs 27) = st.regs 26 + 1 <;>
    simp_all [topE, eqBest, Expr.eval, BinOp.eval]

theorem labB_T (hL : TL w k PA BB LB NP NW) (hP : ∀ x < k, Par PA M0 x ≤ x) (j : ℕ)
    (hj : j < k) :
    Triple w p ω (J2 k PA BB LB NP NW M0 R0 j) labBody
      (fun o st => o = .normal ∧ J2 k PA BB LB NP NW M0 R0 (j + 1) st) 120 := by
  refine lift fun st hst => ?_
  obtain ⟨hb, h26, -, h34, hbst, hfr, hrfr, hlab, htop⟩ := hst
  obtain ⟨h20, h23, h30, h31, h32, h33⟩ := hb
  have W := hL.hNP; have := hL.hPA; have := hL.hBB; have := hL.hLB; have := hL.hk
  have := hL.hNW
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  have hw2 : 2 < 2 ^ w := by omega
  set P := Par PA M0 with hPdef
  set B := Bst k PA M0 R0 with hBdef
  have hPj : P j ≤ j := hP j hj
  have mv : st.mem (PA + j) = P j := hfr _ (Or.inl (by omega)) (fun h => by omega)
  set v := P j with hv
  set c := cntF P B j with hcdef
  have hc : c ≤ j := cntF_le j
  set st1 : State := { st with regs := Function.update st.regs 27 v } with hst1
  have hT := topE_eval (w := w) st1 hw2 (by simp [st1, h23, h26]; omega)
    (by simp [st1, h23]; omega) (by simp [st1, h26]; omega)
  have hcond : (st1.regs 26 = st1.regs 27 ∨
      ¬(st1.mem (st1.regs 23 + st1.regs 26) = st1.regs 26 + 1 ∨
        st1.mem (st1.regs 23 + st1.regs 27) = st1.regs 26 + 1)) ↔ topF P B j := by
    simp only [st1, Function.update_self, Function.update_of_ne (show (26 : ℕ) ≠ 27 by norm_num),
      Function.update_of_ne (show (23 : ℕ) ≠ 27 by norm_num), h26, h23]
    rw [hbst j hj, hbst v (by omega)]
    unfold topF
    rw [← hv, eq_comm (a := j)]
  have a27 : (Expr.load (.bin .add (.reg 30) (.reg 26))).eval w st = some v := by
    have : PA + j < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h30, h26, this, mv, v]
  have hjw : j + 1 < 2 ^ w := by omega
  by_cases ht : topF P B j
  · -- a top
    have hT1 : topE.eval w st1 = some 1 := by rw [hT, ite_eq_left_of_eq_true _ _ (eq_true (hcond.2 ht))]
    set st2 : State := { st1 with regs := Function.update st1.regs 28 1 } with hst2
    set st3 : State := { st2 with
      mem := Function.update st2.mem (LB + j) c
      touched := st2.touch (LB + j) } with hst3
    have hl3 : st3.mem (LB + v) = labF P B v := by
      simp only [st3, st2, st1]
      by_cases hvj : v = j
      · rw [hvj, Function.update_self, labF_top ht]
      · rw [Function.update_of_ne (by omega)]; exact hlab v (by omega)
    set st4 : State := { st3 with
      mem := Function.update st3.mem (NP + c) (labF P B v)
      touched := st3.touch (NP + c) } with hst4
    set st5 : State := { st4 with
      rmem := Function.update st4.rmem (NW + c) (R0 j)
      touched := st4.touch (NW + c) } with hst5
    set st6 : State := { st5 with regs := Function.update st5.regs 34 (c + 1) } with hst6
    have r2 : ∀ r, r ≠ 27 → r ≠ 28 → st2.regs r = st.regs r := fun r h1 h2 => by
      simp [st2, st1, h1, h2]
    have hm4j : st4.rmem j = R0 j := by
      simp only [st4, st3, st2, st1]; exact hrfr j (Or.inl (by omega))
    have hthen : Triple w p ω (· = st2) labThen (fun o x => o = .normal ∧ x = st6) 26 := by
      refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := LB + j) (v := c) ?_ ?_)
        (CCLin.T_seq (CCLin.T_store (x := NP + c) (v := labF P B v) ?_ ?_)
          (CCLin.T_seq (T_rstore' (x := NW + c) (v := R0 j) ?_ ?_)
            (CCLin.T_assign (v := c + 1) ?_)))) ?_
      · have : LB + j < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, r2 31 (by norm_num) (by norm_num), r2 26 (by norm_num)
          (by norm_num), h31, h26, this]
      · simp [Expr.eval, r2 34 (by norm_num) (by norm_num), h34, c]
      · have : NP + c < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, r2 32 (by norm_num) (by norm_num),
          r2 34 (by norm_num) (by norm_num), h32, h34, this, c]
      · have : LB + v < 2 ^ w := by omega
        have e : (Expr.load (.bin .add (.reg 31) (.reg 27))).eval w st3 =
            some (st3.mem (LB + v)) := by
          have e27 : st3.regs 27 = v := by simp [st3, st2, st1]
          have e31 : st3.regs 31 = LB := by simp [st3, r2 31 (by norm_num) (by norm_num), h31]
          simp [Expr.eval, BinOp.eval, e27, e31, this]
        exact e.trans (congrArg some hl3)
      · have : NW + c < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, r2 33 (by norm_num) (by norm_num),
          r2 34 (by norm_num) (by norm_num), h33, h34, this, c]
      · simp [RExpr.eval, Expr.eval, r2 26 (by norm_num) (by norm_num), h26]
        exact hm4j
      · have : c + 1 < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, r2 34 (by norm_num) (by norm_num), h34, this,
          hw0, c]
      · simp [Expr.size, RExpr.size]
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := v) a27)
      (CCLin.T_seq (CCLin.T_assign (v := 1) hT1)
        (CCLin.T_seq (CCLin.T_condT (v := 1) (by simp [Expr.eval]) one_ne_zero hthen)
          (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_)))) ?_
    · have : st6.regs 26 = j := by simp [st6, st5, st4, st3, st2, st1, h26]
      simp [Expr.eval, BinOp.eval, this, hjw, hw0]
    · have hcs : cntF P B (j + 1) = c + 1 := by rw [cntF_succ]; simp [ht, c]
      have hm : ∀ a, a ≠ LB + j → a ≠ NP + c →
          (Function.update (Function.update st.mem (LB + j) c) (NP + c) (labF P B v)) a =
            st.mem a := fun a h1 h2 => by
        rw [Function.update_of_ne h2, Function.update_of_ne h1]
      refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, ?_, fun x hx => ?_,
        fun a ha hb => ?_, fun a ha => ?_, fun x hx => ?_, fun x hx hxt => ?_⟩
      all_goals (try rw [← hPdef])
      all_goals (try rw [← hBdef])
      · simp [st6, st5, st4, st3, st2, st1, h20]
      · simp [st6, st5, st4, st3, st2, st1, h23]
      · simp [st6, st5, st4, st3, st2, st1, h30]
      · simp [st6, st5, st4, st3, st2, st1, h31]
      · simp [st6, st5, st4, st3, st2, st1, h32]
      · simp [st6, st5, st4, st3, st2, st1, h33]
      · simp [st6, st5, st4, st3, st2, st1, hcs]
      · simp only [st6, st5, st4, st3, st2, st1]
        rw [hm _ (by omega) (by omega)]; exact hbst x hx
      · simp only [st6, st5, st4, st3, st2, st1]
        rw [hm _ (by omega) (by omega)]; exact hfr a ha hb
      · simp only [st6, st5, st4, st3, st2, st1]
        rw [Function.update_of_ne (by omega)]; exact hrfr a ha
      · simp only [st6, st5, st4, st3, st2, st1]
        by_cases hxj : x = j
        · rw [hxj, Function.update_of_ne (by omega), Function.update_self, labF_top ht]
        · rw [hm _ (by omega) (by omega)]; exact hlab x (by omega)
      · simp only [st6, st5, st4, st3, st2, st1]
        by_cases hxj : x = j
        · rw [hxj, ← hcdef, ← hv, Function.update_self, Function.update_self]
          exact ⟨rfl, rfl⟩
        · have hxl : x < j := by omega
          have hxt' : topF P B x := hxt
          have hcx : cntF P B x < c := by
            have := cntF_succ (P := P) (B := B) x
            simp only [hxt', ↓reduceIte] at this
            have := cntF_mono (P := P) (B := B) (show x + 1 ≤ j by omega)
            omega
          obtain ⟨e1, e2⟩ := htop x hxl hxt
          refine ⟨?_, ?_⟩
          · rw [hm _ (by omega) (by omega)]; exact e1
          · rw [Function.update_of_ne (by omega)]; exact e2
    · simp [Expr.size, topE, eqBest]
  · -- not a top
    have hT0 : topE.eval w st1 = some 0 := by rw [hT, ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht (hcond.1 h)))]
    have hlt : P j < j := parent_lt_of_nontop hPj ht
    set st2 : State := { st1 with regs := Function.update st1.regs 28 0 } with hst2
    set st3 : State := { st2 with
      mem := Function.update st2.mem (LB + j) (labF P B v)
      touched := st2.touch (LB + j) } with hst3
    have r2 : ∀ r, r ≠ 27 → r ≠ 28 → st2.regs r = st.regs r := fun r h1 h2 => by
      simp [st2, st1, h1, h2]
    have hst : Triple w p ω (· = st2) labElse (fun o x => o = .normal ∧ x = st3) 8 := by
      refine triple_cost_mono (CCLin.T_store (x := LB + j) (v := labF P B v) ?_ ?_) ?_
      · have : LB + j < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, r2 31 (by norm_num) (by norm_num), r2 26 (by norm_num)
          (by norm_num), h31, h26, this]
      · have : LB + v < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, h31, this, st2, st1, hlab v hlt]
      · simp [Expr.size]
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := v) a27)
      (CCLin.T_seq (CCLin.T_assign (v := 0) hT0)
        (CCLin.T_seq (CCLin.T_condF (by simp [Expr.eval]) hst)
          (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_)))) ?_
    · have : st3.regs 26 = j := by simp [st3, st2, st1, h26]
      simp [Expr.eval, BinOp.eval, this, hjw, hw0]
    · have hcs : cntF P B (j + 1) = c := by rw [cntF_succ]; simp [ht, c]
      refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, ?_, fun x hx => ?_,
        fun a ha hb => ?_, fun a ha => ?_, fun x hx => ?_, fun x hx hxt => ?_⟩
      all_goals (try rw [← hPdef])
      all_goals (try rw [← hBdef])
      · simp [st3, st2, st1, h20]
      · simp [st3, st2, st1, h23]
      · simp [st3, st2, st1, h30]
      · simp [st3, st2, st1, h31]
      · simp [st3, st2, st1, h32]
      · simp [st3, st2, st1, h33]
      · simp [st3, st2, st1, hcs, h34]
      · simp only [st3, st2, st1]
        rw [Function.update_of_ne (by omega)]; exact hbst x hx
      · simp only [st3, st2, st1]
        rw [Function.update_of_ne (by omega)]; exact hfr a ha hb
      · exact hrfr a ha
      · simp only [st3, st2, st1]
        by_cases hxj : x = j
        · rw [hxj, Function.update_self, labF_nontop ht hlt]
        · rw [Function.update_of_ne (by omega)]; exact hlab x (by omega)
      · by_cases hxj : x = j
        · exact absurd (hxj ▸ hxt) ht
        · simp only [st3, st2, st1]
          have hcx : cntF P B x ≤ j := (cntF_le x).trans (by omega)
          obtain ⟨e1, e2⟩ := htop x (by omega) hxt
          refine ⟨?_, e2⟩
          rw [Function.update_of_ne (by omega)]; exact e1
    · simp [Expr.size, topE, eqBest]

end Bodies

/-! ### The phase -/

section Assembly

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {k PA BB LB NP NW : ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ}

/-- **One Borůvka phase on the machine.** From the layout and the input forest (parents `P x ≤ x`
at `PA`, weights at real `0 … k−1`), `phaseProg` halts with: `best` (`Bst`) at `BB`; the new
labels `labF` at `LB`; for every top `x`, the contracted parent `labF (P x)` at
`NP + cntF x` (`= NP + labF x`) and the contracted weight `R x` at real `NW + cntF x`; the number
of new components `cntF k` in register `34`; memory outside `[BB, BB + k)` and `[LB, NP + k)`
unchanged and real memory outside `[NW, NW + k)` unchanged. Cost `≤ 262 k + 30`. -/
theorem phaseProg_run (hL : TL w k PA BB LB NP NW) (hP : ∀ x < k, Par PA M0 x ≤ x) :
    Triple w p ω (fun st => Bs k PA BB LB NP NW st ∧ st.mem = M0 ∧ st.rmem = R0) phaseProg
      (fun o st => o = .normal ∧ J2 k PA BB LB NP NW M0 R0 k st) (262 * k + 30) := by
  have hw1 : 1 < 2 ^ w := by have := hL.hNP; omega
  have z : ∀ (P Q : State → Prop), (∀ st, P st → Q { st with regs := Function.update st.regs 26 0 })
      → Triple w p ω P zeroJ (fun o st => o = .normal ∧ Q st) 2 := fun P Q h =>
    lift fun st hst => CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval])) ⟨rfl, h st hst⟩
  have t1 := z (fun st => Bs k PA BB LB NP NW st ∧ st.mem = M0 ∧ st.rmem = R0)
    (J0 k PA BB LB NP NW M0 R0 0) (fun st ⟨hb, hm, hr⟩ =>
      ⟨bs_upd hb (Or.inl rfl) 0, by simp, by omega, hr, fun a _ => by simp [hm],
        fun x hx => absurd hx (Nat.not_lt_zero _)⟩)
  have t2 := for_triple (w := w) (p := p) (ω := ω) (J := J0 k PA BB LB NP NW M0 R0)
    (r := 26) (rb := 20) (N := k) (body := Boruvka.initBody) (b := 10) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.1⟩) (fun j hj => initB_T hL j hj)
  have t3 := z (J0 k PA BB LB NP NW M0 R0 k) (J1 k PA BB LB NP NW M0 R0 0)
    (fun st ⟨hb, _, _, hr, hfr, hz⟩ => ⟨bs_upd hb (Or.inl rfl) 0, by simp, by omega, hr, hfr,
      fun x hx => by simp only [bestP]; exact hz x hx⟩)
  have t4 := for_triple (w := w) (p := p) (ω := ω) (J := J1 k PA BB LB NP NW M0 R0)
    (r := 26) (rb := 20) (N := k) (body := bestBody) (b := 120) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.1⟩) (fun j hj => bestB_T hL hP j hj)
  let Q5 : State → Prop := fun st => Bs k PA BB LB NP NW st ∧ st.regs 26 = 0 ∧ st.rmem = R0 ∧
    (∀ a, ¬(BB ≤ a ∧ a < BB + k) → st.mem a = M0 a) ∧
    ∀ x < k, st.mem (BB + x) = Bst k PA M0 R0 x
  have t5 := z (J1 k PA BB LB NP NW M0 R0 k) Q5
    (fun st ⟨hb, _, _, hr, hfr, hbest⟩ => ⟨bs_upd hb (Or.inl rfl) 0, by simp, hr, hfr, hbest⟩)
  have t6 : Triple w p ω Q5 (.assign 34 (.const 0))
      (fun o st => o = .normal ∧ J2 k PA BB LB NP NW M0 R0 0 st) 2 := by
    refine lift fun st hst => CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval])) ?_
    obtain ⟨hb, h26, hr, hfr, hbest⟩ := hst
    refine ⟨rfl, bs_upd hb (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) 0, by simp [h26], by omega,
      by simp [cntF], hbest, fun a _ hb' => hfr a hb', fun a _ => by simp [hr],
      fun x hx => absurd hx (Nat.not_lt_zero _), fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  have t7 := for_triple (w := w) (p := p) (ω := ω) (J := J2 k PA BB LB NP NW M0 R0)
    (r := 26) (rb := 20) (N := k) (body := labBody) (b := 120) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.1⟩) (fun j hj => labB_T hL hP j hj)
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4 (triple_seq t5
    (triple_seq t6 t7)))))
  have hall' : Triple w p ω (fun st => Bs k PA BB LB NP NW st ∧ st.mem = M0 ∧ st.rmem = R0)
      phaseProg (fun o st => o = .normal ∧ J2 k PA BB LB NP NW M0 R0 k st)
      (2 + (k * (10 + 4) + 4 + (2 + (k * (120 + 4) + 4 + (2 + (2 + (k * (120 + 4) + 4) + 1) + 1)
        + 1) + 1) + 1) + 1) := by
    unfold phaseProg bestLoop labLoop Boruvka.initLoop
    exact hall
  exact triple_cost_mono hall' (by omega)

/-- The outputs of the phase, read off the final invariant. -/
theorem phase_outputs {st : State} (h : J2 k PA BB LB NP NW M0 R0 k st) :
    st.regs 34 = cntF (Par PA M0) (Bst k PA M0 R0) k ∧
      (∀ x < k, st.mem (BB + x) = Bst k PA M0 R0 x) ∧
      (∀ x < k, st.mem (LB + x) = labF (Par PA M0) (Bst k PA M0 R0) x) ∧
      (∀ x < k, topF (Par PA M0) (Bst k PA M0 R0) x →
        st.mem (NP + labF (Par PA M0) (Bst k PA M0 R0) x) =
            labF (Par PA M0) (Bst k PA M0 R0) (Par PA M0 x) ∧
          st.rmem (NW + labF (Par PA M0) (Bst k PA M0 R0) x) = R0 x) := by
  obtain ⟨-, -, -, h34, hbst, -, -, hlab, htop⟩ := h
  refine ⟨h34, hbst, hlab, fun x hx ht => ?_⟩
  rw [labF_top ht]
  exact htop x hx ht

end Assembly


end

end ExactMinCut.Model.Programs.LinPM

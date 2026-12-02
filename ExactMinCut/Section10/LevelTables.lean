import Mathlib
import ExactMinCut.Section09.ComputableSchedule
import ExactMinCut.Section10.LevelInputs
import ExactMinCut.Section10.AlgStepFinal

/-!
# Level inputs on the machine: the merged batch sequence and the initial-tree times

The stopping §10 level (`LevelStopProg.levelStop`) reads, as memory inputs, the schedule tables of
the lumped grid schedule and the initial trees with their times. This file contributes two pieces.

## (1) The merged batch sequence is explicit (mathematics)

`batchT` (`SlotCoupling`) is defined with `Classical.choose`. For the grid of the formal tower (every
edge on the same grid `gridSet A D`), *with* initial-tree times above `t₀`, the batch times are the
sorted merge of the grid points and the tree times. We give this merge as an explicit two-pointer
recursion:

* the state is `(z, x)`: the current batch time `x` and the index `z` of the first grid point above
  it (`gIdx A D (z - 1) ≤ x < gIdx A D z`);
* the tree times are a strictly increasing list `L` (`L.Pairwise (· < ·)`) of exactly the times
  `τ f`, `f ∈ Tr`; the next tree time is the head of `L.filter (x < ·)`;
* the next batch time is the smaller of the next grid point and the next tree time (`mStep`).

`mergeT_eq_batchT`: this sequence **is** `batchT`. The proof shows each step produces exactly
the next point of the batch-time set (`mStep_spec`), so it agrees with `batchT`'s defining step `nxt`
by minimality. Every ingredient is a word comparison on the machine: grid points are words over a
common denominator (`GridProgram.gridPt_le_iff`), and a tree time is compared with a grid point
by one real comparison after repeated additions (`GridProgram.treeCmp_correct`).

## (3) Initial-tree times on the machine

The faithful step (`AlgStepFinal.timesU`) gives an initial-tree edge `f` the time
`1024K / (2^{R_f} c_f)`, with `R_f` its geometric priority (sampled with exactly the faithful law by
`LevelInputs.priProg`). The model has no real division, so the machine stores the **denominator**
`2^{R_f} c_f` (and compares times with grid points by `treeCmp`, which needs exactly this
denominator form). `tauProg` scans the edges; for every flagged edge `f` of the predecessor tree it
writes `2^{R_f} c_f` at real address `TD + f` (`tau_run`), using only real additions.
`timesU_eq_div`: the faithful time is `1024K / rmem (TD + f)`.

## Not done

* A machine program generating the merged batch list (the two-pointer merge with `treeCmp`
  comparisons), the per-batch tree lists, and the proof that the written tables satisfy
  `levelStop`'s `TabIn`/`SlotIn`/`GenIn` exactly. `mergeT_eq_batchT` is the mathematical target such
  a program would refine; it is not written.
* Sorting the tree times into the list `L` on the machine (comparisons of reals `2^{R} c`).
* The predecessor tree's flags are an input here (they come from the inner recursive call).
-/

namespace ExactMinCut.Section10.LevelTables

open Classical ExactMinCut.Section09 ExactMinCut.Section09.CompSched

noncomputable section

/-! ## (1) The merged batch sequence -/

section Merge

variable (A : ℝ) (D : ℕ) (L : List ℝ)

/-- One merge step from `(z, x)`: emit the smaller of the next grid point `gIdx z` and the next
tree time (head of `L.filter (x < ·)`), advancing the grid index when the grid point is emitted. -/
def mStep (s : ℤ × ℝ) : ℤ × ℝ :=
  match (L.filter (fun y => decide (s.2 < y))).head? with
  | none => (s.1 + 1, gIdx A D s.1)
  | some y =>
    if gIdx A D s.1 < y then (s.1 + 1, gIdx A D s.1)
    else if y < gIdx A D s.1 then (s.1, y) else (s.1 + 1, y)

/-- The merge states. -/
def mSt (t₀ : ℝ) (z₀ : ℤ) : ℕ → ℤ × ℝ
  | 0 => (z₀, t₀)
  | j + 1 => mStep A D L (mSt t₀ z₀ j)

/-- **The merged batch sequence.** -/
def mergeT (t₀ : ℝ) (z₀ : ℤ) (j : ℕ) : ℝ := (mSt A D L t₀ z₀ j).2

variable {A D L}

lemma head_filter_some (hL : L.Pairwise (· < ·)) {x y : ℝ}
    (h : (L.filter (fun y => decide (x < y))).head? = some y) :
    y ∈ L ∧ x < y ∧ ∀ y' ∈ L, x < y' → y ≤ y' := by
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 h
  have hmem : y ∈ L.filter (fun y => decide (x < y)) := by rw [ht]; exact List.mem_cons_self
  rw [List.mem_filter] at hmem
  refine ⟨hmem.1, by simpa using hmem.2, fun y' hy' hxy' => ?_⟩
  have h' : y' ∈ L.filter (fun y => decide (x < y)) :=
    List.mem_filter.2 ⟨hy', by simpa using hxy'⟩
  have hp : (y :: t).Pairwise (· < ·) := ht ▸ hL.filter _
  rw [ht] at h'
  rcases List.mem_cons.1 h' with rfl | h''
  · exact le_rfl
  · exact (List.rel_of_pairwise_cons hp h'').le

lemma head_filter_none {x : ℝ} (h : (L.filter (fun y => decide (x < y))).head? = none) :
    ∀ y' ∈ L, ¬ x < y' := by
  intro y' hy' hxy'
  rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at h
  exact h y' hy' (by simpa using hxy')

/-- **One merge step.** From `gIdx (z-1) ≤ x < gIdx z`, the emitted point `p` is at most the next
grid point, above `x`, a grid point or a tree time, at most every tree time above `x`, and the new
state satisfies the invariant again. -/
lemma mStep_spec (hmono : StrictMono (gIdx A D)) (hL : L.Pairwise (· < ·)) {z : ℤ} {x : ℝ}
    (h1 : gIdx A D (z - 1) ≤ x) (h2 : x < gIdx A D z) :
    (mStep A D L (z, x)).2 ≤ gIdx A D z ∧ x < (mStep A D L (z, x)).2 ∧
      ((mStep A D L (z, x)).2 = gIdx A D z ∨ (mStep A D L (z, x)).2 ∈ L) ∧
      (∀ y' ∈ L, x < y' → (mStep A D L (z, x)).2 ≤ y') ∧
      gIdx A D ((mStep A D L (z, x)).1 - 1) ≤ (mStep A D L (z, x)).2 ∧
      (mStep A D L (z, x)).2 < gIdx A D (mStep A D L (z, x)).1 := by
  have hsucc : gIdx A D z < gIdx A D (z + 1) := hmono (by omega)
  have hz : z + 1 - 1 = z := by omega
  rcases hh : (L.filter (fun y => decide (x < y))).head? with _ | y
  · have hno := head_filter_none hh
    have e : mStep A D L (z, x) = (z + 1, gIdx A D z) := by
      simp only [mStep]; rw [hh]
    rw [e]
    exact ⟨le_rfl, h2, Or.inl rfl, fun y' hy' hxy' => absurd hxy' (hno y' hy'),
      by rw [hz], hsucc⟩
  · obtain ⟨hyL, hxy, hmin⟩ := head_filter_some hL hh
    by_cases hlt : gIdx A D z < y
    · have e : mStep A D L (z, x) = (z + 1, gIdx A D z) := by
        simp only [mStep]; rw [hh]; simp [hlt]
      rw [e]
      exact ⟨le_rfl, h2, Or.inl rfl, fun y' hy' hxy' => hlt.le.trans (hmin y' hy' hxy'),
        by rw [hz], hsucc⟩
    · by_cases hgt : y < gIdx A D z
      · have e : mStep A D L (z, x) = (z, y) := by
          simp only [mStep]; rw [hh]; simp [hlt, hgt]
        rw [e]
        exact ⟨hgt.le, hxy, Or.inr hyL, hmin, h1.trans hxy.le, hgt⟩
      · have heq : y = gIdx A D z := le_antisymm (not_lt.1 hlt) (not_lt.1 hgt)
        have e : mStep A D L (z, x) = (z + 1, y) := by
          simp only [mStep]; rw [hh]; simp [hlt, hgt]
        rw [e]
        exact ⟨heq.le, hxy, Or.inr hyL, hmin, by rw [hz, heq], by rw [heq]; exact hsucc⟩

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

/-- **The merged sequence is `batchT`.** On the shared grid `gridSet A D`, with `z₀` the first grid
index above `t₀` and `L` the strictly increasing list of exactly the initial-tree times, the explicit
two-pointer merge equals the batch times of the slot schedule (no hypothesis on where the tree
times lie). -/
theorem mergeT_eq_batchT {Tr : Finset E} {τ : E → ℝ} {t₀ : ℝ} {z₀ : ℤ}
    (hA : 0 < A) (hD : 1 ≤ D) (ht₀ : 0 < t₀)
    (hz₀ : t₀ < gIdx A D z₀) (hz₀' : gIdx A D (z₀ - 1) ≤ t₀)
    (hL : L.Pairwise (· < ·)) (hLm : ∀ y, y ∈ L ↔ ∃ f ∈ Tr, τ f = y) :
    mergeT A D L t₀ z₀ = batchT (fun _ : E => gridSet A D) Tr τ t₀ := by
  have hΓ : ∀ _ : E, IsGrid (1 / ((D : ℝ) + 1)) (gridSet A D) := fun _ => isGrid_gridSet hA hD
  have hδ : 1 / ((D : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hmono := gIdx_strictMono hA hD
  have key : ∀ j, (mSt A D L t₀ z₀ j).2 = batchT (fun _ : E => gridSet A D) Tr τ t₀ j ∧
      gIdx A D ((mSt A D L t₀ z₀ j).1 - 1) ≤ (mSt A D L t₀ z₀ j).2 ∧
      (mSt A D L t₀ z₀ j).2 < gIdx A D (mSt A D L t₀ z₀ j).1 := by
    intro j
    induction j with
    | zero => exact ⟨rfl, hz₀', hz₀⟩
    | succ j ih =>
      obtain ⟨hb, h1, h2⟩ := ih
      have hs : mSt A D L t₀ z₀ (j + 1) =
          mStep A D L ((mSt A D L t₀ z₀ j).1, (mSt A D L t₀ z₀ j).2) := rfl
      obtain ⟨hle, hxp, hmemp, hminL, h1', h2'⟩ := mStep_spec hmono hL h1 h2
      rw [hs]
      refine ⟨?_, h1', h2'⟩
      set z := (mSt A D L t₀ z₀ j).1
      set x := (mSt A D L t₀ z₀ j).2
      set p := (mStep A D L (z, x)).2
      have hxge : t₀ ≤ x := hb ▸ batchT_ge hΓ hδ ht₀ j
      have hpT : p ∈ Tset (fun _ : E => gridSet A D) Tr τ t₀ := by
        refine Or.inr ⟨lt_of_le_of_lt hxge hxp, ?_⟩
        rcases hmemp with h | h
        · refine Or.inl ⟨Classical.arbitrary E, ?_⟩
          rw [h, ← gIdx_range hD]; exact ⟨z, rfl⟩
        · obtain ⟨f, hf, hfe⟩ := (hLm p).1 h
          exact Or.inr ⟨f, hf, hfe⟩
      have hmin : ∀ q ∈ Tset (fun _ : E => gridSet A D) Tr τ t₀, x < q → p ≤ q := by
        rintro q (rfl | ⟨_, ⟨_, hq⟩ | ⟨f, hf, rfl⟩⟩) hxq
        · exact absurd hxge (not_le.2 hxq)
        · rw [← gIdx_range hD] at hq
          obtain ⟨z', rfl⟩ := hq
          have : z - 1 < z' := hmono.lt_iff_lt.1 (lt_of_le_of_lt h1 hxq)
          exact hle.trans (hmono.monotone (by omega))
        · exact hminL _ ((hLm _).2 ⟨f, hf, rfl⟩) hxq
      have hn := nxt_spec hΓ hδ ht₀ (Tr := Tr) (τ := τ) x
      have hbs : batchT (fun _ : E => gridSet A D) Tr τ t₀ (j + 1) =
          nxt (fun _ : E => gridSet A D) Tr τ t₀ x := by
        rw [hb]; rfl
      rw [hbs]
      exact le_antisymm (hmin _ hn.1 hn.2.1) (hn.2.2 p hpT hxp)
  funext j
  exact (key j).1

end Merge

/-! ## (3) Initial-tree times on the machine -/

section Tau

open ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section10.LevelInputs

variable {w : ℕ} {p : Program}

/-- One edge: if its flag is set, `y := c_f`, `R := R_f`, `y := 2^R · y`, write `y` at `TD + f`;
then `f := f + 1`. Word registers: `80 = f`, `81 = m`, `82 = FB` (flags), `84 = PB` (priorities),
`86` (flag), `87` (priority), `88` (doubling counter), `83 = CB` and `85 = TD` (real-memory
bases); real register `60 = y`. -/
def tauBody : Stmt :=
  .seq (.assign 86 (.load (.bin .add (.reg 82) (.reg 80)))) <|
  .seq (.cond (.reg 86)
    (.seq (.rassign 60 (.load (.bin .add (.reg 83) (.reg 80)))) <|
     .seq (.assign 87 (.load (.bin .add (.reg 84) (.reg 80)))) <|
     .seq (ExactMinCut.Section09.GridProgram.dblP 60 88 87) <|
     .rstore (.bin .add (.reg 85) (.reg 80)) (.reg 60))
    .nop) <|
  .assign 80 (.bin .add (.reg 80) (.const 1))

/-- The guard `f < m`. -/
def tauGuard : Expr := .bin .lt (.reg 80) (.reg 81)

/-- **The tree-denominator writer.** -/
def tauProg : Stmt := .loop tauGuard tauBody

/-- **The tree-denominator writer, run.** For edges `j ≤ f < j + k` it writes `2^{R_f} c_f` at
`TD + f` when the flag of `f` is nonzero and leaves `TD + f` otherwise; no other real address
changes; word memory and the stream position are unchanged. -/
theorem tau_run (hw : 1 ≤ w) {ω : ℕ → Bool} {m FB CB PB TD Rmax : ℕ} {fl R : ℕ → ℕ}
    {c : ℕ → ℝ} (hRm : Rmax < 2 ^ w) (hR : ∀ f, R f ≤ Rmax)
    (hFB : FB + m < 2 ^ w) (hPB : PB + m < 2 ^ w) (hCB : CB + m < 2 ^ w) (hTD : TD + m < 2 ^ w)
    (hdisj : ∀ f f', f < m → f' < m → TD + f ≠ CB + f') :
    ∀ (k j : ℕ) (st : State), j + k = m → st.regs 80 = j → st.regs 81 = m →
      st.regs 82 = FB → st.regs 83 = CB → st.regs 84 = PB → st.regs 85 = TD →
      (∀ f, j ≤ f → f < m → st.mem (FB + f) = fl f ∧ st.mem (PB + f) = R f ∧
        st.rmem (CB + f) = c f) →
      ∃ st' cst, Run w p tauProg st ω st' cst ∧
        (∀ f, j ≤ f → f < m →
          st'.rmem (TD + f) = if fl f = 0 then st.rmem (TD + f) else 2 ^ R f * c f) ∧
        (∀ x, (∀ f, j ≤ f → f < m → x ≠ TD + f) → st'.rmem x = st.rmem x) ∧
        st'.mem = st.mem ∧ st'.pos = st.pos ∧ cst ≤ (13 * Rmax + 60) * k + 4 := by
  have h1 := pow_pos_one hw
  intro k
  induction k with
  | zero =>
    intro j st hjk h80 h81 _ _ _ _ _
    have hg : tauGuard.eval w st = some 0 := by
      have hnl : ¬ j < m := by omega
      have h0 : (0 : ℕ) < 2 ^ w := by omega
      simp [tauGuard, Expr.eval, BinOp.eval, h80, h81, hnl, h0]
    refine ⟨st, _, Run.loop_exit hg, fun f hf hfm => absurd hfm (by omega), fun _ _ => rfl,
      rfl, rfl, ?_⟩
    simp only [tauGuard, Expr.size]; omega
  | succ k ih =>
    intro j st hjk h80 h81 h82 h83 h84 h85 hin
    obtain ⟨hfl, hpr, hcap⟩ := hin j le_rfl (by omega)
    have hjm : j < m := by omega
    have hFj : FB + j < 2 ^ w := by omega
    have hPj : PB + j < 2 ^ w := by omega
    have hCj : CB + j < 2 ^ w := by omega
    have hTj : TD + j < 2 ^ w := by omega
    have hRj : R j < 2 ^ w := lt_of_le_of_lt (hR j) hRm
    -- 1. flag
    set u1 : State := { st with regs := Function.update st.regs 86 (fl j) } with hu1
    have q1 : Run w p (.assign 86 (.load (.bin .add (.reg 82) (.reg 80)))) st ω u1 5 := by
      have := Run.assign (w := w) (p := p) (r := 86) (ω := ω) (st := st)
        (e := .load (.bin .add (.reg 82) (.reg 80))) (v := fl j)
        (by simp [Expr.eval, BinOp.eval, h82, h80, hFj, hfl])
      simpa [Expr.size] using this
    have u1r : ∀ r, r ≠ 86 → u1.regs r = st.regs r := fun r hr => by
      simp [u1, Function.update_of_ne hr]
    -- 2. the conditional
    obtain ⟨u5, c5, q5, hu5reg, hu5mem, hu5pos, hu5r, hu5TD, hc5⟩ :
        ∃ u5 c5, Run w p (.cond (.reg 86)
          (.seq (.rassign 60 (.load (.bin .add (.reg 83) (.reg 80)))) <|
           .seq (.assign 87 (.load (.bin .add (.reg 84) (.reg 80)))) <|
           .seq (ExactMinCut.Section09.GridProgram.dblP 60 88 87) <|
           .rstore (.bin .add (.reg 85) (.reg 80)) (.reg 60)) .nop) u1 ω u5 c5 ∧
        (∀ r, r ≠ 86 → r ≠ 87 → r ≠ 88 → u5.regs r = st.regs r) ∧ u5.mem = st.mem ∧
        u5.pos = st.pos ∧ (∀ x, x ≠ TD + j → u5.rmem x = st.rmem x) ∧
        u5.rmem (TD + j) = (if fl j = 0 then st.rmem (TD + j) else 2 ^ R j * c j) ∧
        c5 ≤ 13 * Rmax + 40 := by
      have he : (Expr.reg 86).eval w u1 = some (fl j) := by simp [Expr.eval, u1]
      by_cases hz : fl j = 0
      · have qn : Run w p .nop u1 ω u1 1 := ⟨1, by simp [exec]⟩
        refine ⟨u1, _, Run.cond he (by simp only [hz, ↓reduceIte]; exact qn), fun r h86 _ _ => u1r r h86,
          rfl, rfl, fun _ _ => rfl, by simp [hz, u1], ?_⟩
        simp only [Expr.size]; omega
      · -- y := c_j
        set u2 : State := { u1 with rregs := Function.update u1.rregs 60 (c j) } with hu2
        have q2 : Run w p (.rassign 60 (.load (.bin .add (.reg 83) (.reg 80)))) u1 ω u2 5 := by
          have := Run.rassign (w := w) (p := p) (r := 60) (ω := ω) (st := u1)
            (e := .load (.bin .add (.reg 83) (.reg 80))) (v := c j)
            (by simp [RExpr.eval, Expr.eval, BinOp.eval, u1, h83, h80, hCj, hcap])
          simpa [RExpr.size, Expr.size] using this
        -- R := R_j
        set u3 : State := { u2 with regs := Function.update u2.regs 87 (R j) } with hu3
        have q3 : Run w p (.assign 87 (.load (.bin .add (.reg 84) (.reg 80)))) u2 ω u3 5 := by
          have := Run.assign (w := w) (p := p) (r := 87) (ω := ω) (st := u2)
            (e := .load (.bin .add (.reg 84) (.reg 80))) (v := R j)
            (by simp [Expr.eval, BinOp.eval, u2, u1, h84, h80, hPj, hpr])
          simpa [Expr.size] using this
        -- y := 2^R · y
        obtain ⟨u4, c4, q4, h60, hp4, hm4, hr4, hreg4, hrreg4, hc4⟩ :=
          ExactMinCut.Section09.GridProgram.dblP_run (p := p) (ω := ω) (ra := 60) (rc := 88)
            (rt := 87) (S := R j) (x := c j) hw (by norm_num) hRj u3 (by simp [u3])
            (by simp [u3, u2])
        have r80 : u4.regs 80 = j := by
          rw [hreg4 80 (by norm_num)]; simp [u3, u2, u1, h80]
        have r85 : u4.regs 85 = TD := by
          rw [hreg4 85 (by norm_num)]; simp [u3, u2, u1, h85]
        -- write
        set u5 : State := { u4 with rmem := Function.update u4.rmem (TD + j) (2 ^ R j * c j)
                                    touched := u4.touch (TD + j) } with hu5
        have q5 : Run w p (.rstore (.bin .add (.reg 85) (.reg 80)) (.reg 60)) u4 ω u5 5 := by
          have := run_rstore (w := w) (p := p) (ω := ω) (st := u4)
            (a := .bin .add (.reg 85) (.reg 80)) (e := .reg 60) (x := TD + j)
            (v := 2 ^ R j * c j) (by simp [Expr.eval, BinOp.eval, r80, r85, hTj])
            (by simp [RExpr.eval, h60])
          simpa [Expr.size, RExpr.size] using this
        refine ⟨u5, _, Run.cond he (by simp only [hz, ↓reduceIte]; exact q2.seq (q3.seq (q4.seq q5))),
          fun r h86 h87 h88 => ?_, by simp [u5, hm4, u3, u2, u1], by simp [u5, hp4, u3, u2, u1],
          fun x hx => ?_, by simp [u5, hz], ?_⟩
        · simp only [u5]; rw [hreg4 r h88]; simp [u3, u2, u1, Function.update_of_ne h87,
            Function.update_of_ne h86]
        · simp only [u5, Function.update_of_ne hx]; rw [hr4]
        · have := hR j
          simp only [Expr.size] at hc4 ⊢
          omega
    -- 3. f := f + 1
    set u6 : State := { u5 with regs := Function.update u5.regs 80 (j + 1) } with hu6
    have q6 : Run w p (.assign 80 (.bin .add (.reg 80) (.const 1))) u5 ω u6 4 := by
      have hv : j + 1 < 2 ^ w := by omega
      have := Run.assign (w := w) (p := p) (r := 80) (ω := ω) (st := u5)
        (e := .bin .add (.reg 80) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, hu5reg 80 (by norm_num) (by norm_num) (by norm_num),
          h80, h1, hv])
      simpa [Expr.size] using this
    have rb : Run w p tauBody st ω u6 (5 + (c5 + 4 + 1) + 1) := q1.seq (q5.seq q6)
    have hgo : tauGuard.eval w st = some 1 := by
      simp [tauGuard, Expr.eval, BinOp.eval, h80, h81, hjm, h1]
    have g : ∀ r, r ≠ 80 → r ≠ 86 → r ≠ 87 → r ≠ 88 → u6.regs r = st.regs r := by
      intro r hr80 hr86 hr87 hr88
      simp only [u6, Function.update_of_ne hr80]
      exact hu5reg r hr86 hr87 hr88
    have hu6mem : u6.mem = st.mem := by simp [u6, hu5mem]
    have hu6pos : u6.pos = st.pos := by simp [u6, hu5pos]
    have hu6r : ∀ x, x ≠ TD + j → u6.rmem x = st.rmem x := fun x hx => by
      simp only [u6]; exact hu5r x hx
    obtain ⟨st', c', hr', hout', hoth', hmem', hpos', hc'⟩ :=
      ih (j + 1) u6 (by omega) (by simp [u6])
        (by rw [g 81 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h81])
        (by rw [g 82 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h82])
        (by rw [g 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h83])
        (by rw [g 84 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h84])
        (by rw [g 85 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h85])
        (fun f hf hfm => by
          obtain ⟨e1, e2, e3⟩ := hin f (by omega) hfm
          refine ⟨by rw [hu6mem, e1], by rw [hu6mem, e2], ?_⟩
          rw [hu6r _ (hdisj j f hjm hfm).symm, e3])
    refine ⟨st', _, Run.loop_iter hgo one_ne_zero rb hr', fun f hf hfm => ?_, fun x hx => ?_,
      by rw [hmem', hu6mem], by rw [hpos', hu6pos], ?_⟩
    · rcases Nat.eq_or_lt_of_le hf with hjf | hf'
      · subst hjf
        rw [hoth' (TD + j) (fun f' hf' _ => by omega)]
        simp only [u6]; exact hu5TD
      · rw [hout' f (by omega) hfm, hu6r (TD + f) (by omega)]
    · rw [hoth' x (fun f hf hfm => hx f (by omega) hfm), hu6r x (hx j le_rfl hjm)]
    · simp only [tauGuard, Expr.size] at hc' ⊢
      nlinarith [hc', hc5]

/-- **The faithful tree time from the written denominator.** If `TD + f` holds `2^{R_f} c_f`,
the faithful time `timesU` of `f` is `1024K` divided by it. -/
theorem timesU_eq_div {E : Type} [Fintype E] [DecidableEq E] (cap : E → ℝ) (K : ℕ) (ω : (E → ℕ) × (E → E)) (f : E)
    {y : ℝ} (hy : y = 2 ^ ω.1 f * cap f) :
    ExactMinCut.Section10.AlgStepFinal.timesU cap K ω f = 1024 * K / y := by
  rw [hy]; rfl

end Tau

end

end ExactMinCut.Section10.LevelTables

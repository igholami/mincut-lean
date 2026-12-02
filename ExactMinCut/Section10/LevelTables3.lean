import Mathlib
import ExactMinCut.Section10.LevelTables2

/-!
# Level inputs on the machine, part 3: tie groups of the sorted initial-tree times

`LevelTables2.sortProg` leaves the initial-tree identifiers sorted by time (larger denominator
`2^{R}c` = earlier time), ties broken by index. The merge `LevelTables.mergeT` needs the *distinct*
tree times, strictly increasing, together with the members of each time. This file computes the tie
groups in one pass over the sorted positions.

Write `ds r` for the denominator of the edge at sorted position `r` (the machine reads it as
`rmem (TD + mem (OA + r))`). Along the sorted positions `ds` is antitone (`sorted_antitone`).

## Mathematics

* `bnd ds i : i = 0 ∨ ds i ≠ ds (i - 1)`: position `i` starts a new group.
* `gc ds j = #{i < j | bnd i}`: the number of groups among the first `j` positions; the group of
  position `r` is `gc ds (r + 1)` (numbered from `1`).
* For an antitone `ds` on `[0, k)` and `i, j < k`:
  * `gc_eq_iff`: positions `i, j` are in the same group iff `ds i = ds j` (equal times);
  * `gc_lt_iff`: `gc (i+1) < gc (j+1) ↔ ds j < ds i` (the group order is the strict time order);
  * `gc_surj`: every group number `1 ≤ g ≤ gc k` is the group of some group-starting position.
  So the group starts list the distinct times in strictly increasing order (strictly decreasing
  denominators, `starts_strict`), and the members of a group are exactly the positions with that
  time; within a group the positions keep the sort order (index order).

## The machine program (`tieProg`), verified

For `r = 0, …, k−1`: `b := [r < 1] + [0 < r]·([d_r < prev] + [prev < d_r])` (`= [bnd r]`, real
comparisons only), `g := g + b`, `mem[GA + r] := g`, `if b then mem[SA + g] := r`, `prev := d_r`.

`tie_run`: it halts for every bit stream with `mem (GA + r) = gc ds (r+1)` for all `r < k` and
`mem (SA + gc ds (i+1)) = i` for every group start `i < k`; word memory outside the two output
regions, real memory and the stream position are unchanged; cost `≤ 80k + 4`.

## Not done

* The two-pointer merge program emitting `mergeT`'s batches with `treeCmp` comparisons.
* The per-batch tables (tree lists, slot means, offsets) and the proof that they satisfy
  `levelStop`'s `TabIn`/`SlotIn`/`GenIn`.
-/

namespace ExactMinCut.Section10.LevelTables3

open ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram

noncomputable section

/-! ## Tie groups (mathematics) -/

section Groups

variable (ds : ℕ → ℝ)

/-- Position `i` starts a new group. -/
def bnd (i : ℕ) : Prop := i = 0 ∨ ds i ≠ ds (i - 1)

instance (i : ℕ) : Decidable (bnd ds i) := Classical.dec _

/-- The number of group starts among the first `j` positions. -/
def gc (j : ℕ) : ℕ := ((Finset.range j).filter (bnd ds)).card

variable {ds}

lemma gc_zero : gc ds 0 = 0 := by simp [gc]

lemma gc_succ (j : ℕ) : gc ds (j + 1) = gc ds j + (if bnd ds j then 1 else 0) := by
  unfold gc
  rw [Finset.range_add_one, Finset.filter_insert]
  have hj : j ∉ (Finset.range j).filter (bnd ds) := by simp
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hj]
  · simp

lemma gc_le (j : ℕ) : gc ds j ≤ j := by
  unfold gc
  calc _ ≤ (Finset.range j).card := Finset.card_filter_le _ _
    _ = j := Finset.card_range j

lemma gc_mono {i j : ℕ} (h : i ≤ j) : gc ds i ≤ gc ds j := by
  unfold gc
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma gc_succ_of_bnd {j : ℕ} (h : bnd ds j) : gc ds (j + 1) = gc ds j + 1 := by
  rw [gc_succ]; simp [h]

lemma gc_succ_of_not_bnd {j : ℕ} (h : ¬ bnd ds j) : gc ds (j + 1) = gc ds j := by
  rw [gc_succ]; simp [h]

lemma gc_pos (j : ℕ) : 0 < gc ds (j + 1) := by
  have h0 : bnd ds 0 := Or.inl rfl
  have h1 : gc ds 1 = 1 := by rw [gc_succ_of_bnd (j := 0) h0, gc_zero]
  have := gc_mono (ds := ds) (show 1 ≤ j + 1 by omega)
  omega

variable {k : ℕ}

/-- Along an antitone `ds`, from `i` to `j ≥ i` either the group and the value stay, or both drop. -/
lemma gc_step (hA : ∀ i j, i ≤ j → j < k → ds j ≤ ds i) {i : ℕ} :
    ∀ j, i ≤ j → j < k →
      (gc ds (j + 1) = gc ds (i + 1) ∧ ds j = ds i) ∨
        (gc ds (i + 1) < gc ds (j + 1) ∧ ds j < ds i) := by
  intro j hij hjk
  induction j, hij using Nat.le_induction with
  | base => exact Or.inl ⟨rfl, rfl⟩
  | succ j hij ih =>
    have ih := ih (by omega)
    by_cases hb : bnd ds (j + 1)
    · have hlt : ds (j + 1) < ds j := by
        rcases hb with h | h
        · omega
        · exact lt_of_le_of_ne (hA j (j + 1) (by omega) hjk) (by simpa using h)
      rw [gc_succ_of_bnd hb]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by omega, h2 ▸ hlt⟩
      · exact Or.inr ⟨by omega, hlt.trans h2⟩
    · have heq : ds (j + 1) = ds j := by
        by_contra h; exact hb (Or.inr (by simpa using h))
      rw [gc_succ_of_not_bnd hb, heq]
      exact ih

/-- **Same group iff same denominator** (equal times). -/
theorem gc_eq_iff (hA : ∀ i j, i ≤ j → j < k → ds j ≤ ds i) {i j : ℕ} (hi : i < k) (hj : j < k) :
    gc ds (i + 1) = gc ds (j + 1) ↔ ds i = ds j := by
  rcases le_total i j with h | h
  · rcases gc_step hA j h hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2.symm, fun _ => h1.symm⟩
    · exact ⟨fun e => absurd e h1.ne, fun e => absurd e.symm h2.ne⟩
  · rcases gc_step hA i h hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact ⟨fun e => absurd e.symm h1.ne, fun e => absurd e h2.ne⟩

/-- **The group order is the strict denominator order** (strict time order). -/
theorem gc_lt_iff (hA : ∀ i j, i ≤ j → j < k → ds j ≤ ds i) {i j : ℕ} (hi : i < k) (hj : j < k) :
    gc ds (i + 1) < gc ds (j + 1) ↔ ds j < ds i := by
  rcases le_total i j with h | h
  · rcases gc_step hA j h hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun e => absurd e (by omega), fun e => absurd e (by rw [h2]; exact lt_irrefl _)⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩
  · rcases gc_step hA i h hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun e => absurd e (by omega), fun e => absurd e (by rw [h2]; exact lt_irrefl _)⟩
    · exact ⟨fun e => absurd e (by omega), fun e => absurd h2 (not_lt.2 e.le)⟩

/-- Every group number up to `gc j` is the group of a group start below `j`. -/
theorem gc_surj : ∀ j g, 1 ≤ g → g ≤ gc ds j → ∃ i, i < j ∧ bnd ds i ∧ gc ds (i + 1) = g := by
  intro j
  induction j with
  | zero => intro g h1 h2; rw [gc_zero] at h2; omega
  | succ j ih =>
    intro g h1 h2
    by_cases hb : bnd ds j
    · rw [gc_succ_of_bnd hb] at h2
      rcases Nat.lt_or_ge g (gc ds j + 1) with hlt | hge
      · obtain ⟨i, hi, hbi, hgi⟩ := ih g h1 (by omega)
        exact ⟨i, by omega, hbi, hgi⟩
      · exact ⟨j, by omega, hb, by rw [gc_succ_of_bnd hb]; omega⟩
    · rw [gc_succ_of_not_bnd hb] at h2
      obtain ⟨i, hi, hbi, hgi⟩ := ih g h1 h2
      exact ⟨i, by omega, hbi, hgi⟩

/-- Group starts have pairwise distinct group numbers, increasing with the position. -/
lemma gc_start_strict {i i' : ℕ} (hii : i < i') (hb : bnd ds i') :
    gc ds (i + 1) < gc ds (i' + 1) := by
  rw [gc_succ_of_bnd hb]
  have := gc_mono (ds := ds) (show i + 1 ≤ i' by omega)
  omega

/-- **The distinct times are strictly increasing.** Along the group starts, the denominators
strictly decrease. -/
theorem starts_strict (hA : ∀ i j, i ≤ j → j < k → ds j ≤ ds i) {i i' : ℕ} (hii : i < i')
    (hi' : i' < k) (hb : bnd ds i') : ds i' < ds i :=
  (gc_lt_iff hA (by omega) hi').1 (gc_start_strict hii hb)

/-- The same statement for the times `T / ds`. -/
theorem starts_time_strict (hA : ∀ i j, i ≤ j → j < k → ds j ≤ ds i) {T : ℝ} (hT : 0 < T)
    (hpos : ∀ r, r < k → 0 < ds r) {i i' : ℕ} (hii : i < i') (hi' : i' < k) (hb : bnd ds i') :
    T / ds i < T / ds i' :=
  (div_lt_div_iff_of_pos_left hT (hpos i (by omega)) (hpos i' hi')).2
    (starts_strict hA hii hi' hb)

/-- **Sorted positions give an antitone denominator sequence.** If position `r < k` holds the edge
of rank `r` (`LevelTables2.sortProg_sorted`), the denominators along the positions are antitone. -/
theorem sorted_antitone {d : ℕ → ℝ} {pos : ℕ → ℕ} (hpos : ∀ r, r < k → pos r < k)
    (hrank : ∀ r, r < k → LevelTables2.rank d k (pos r) = r) :
    ∀ i j, i ≤ j → j < k → d (pos j) ≤ d (pos i) := by
  intro i j hij hjk
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  have h := (LevelTables2.rank_lt_rank_iff (d := d) (hpos i (by omega)) (hpos j hjk)).1
    (by rw [hrank i (by omega), hrank j hjk]; exact hlt)
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.symm.le

end Groups

/-! ## The tie-group program -/

section Prog

variable {w : ℕ} {p : Program}

/-- The denominator at the current sorted position: `rmem (TD + mem (OA + r))`
(registers `142 = OA`, `143 = TD`, `140 = r`). -/
def cur : RExpr := .load (.bin .add (.reg 143) (.load (.bin .add (.reg 142) (.reg 140))))

/-- `[r < 1] + [0 < r]·([cur < prev] + [prev < cur])`, `prev` in real register 150. -/
def bE : Expr :=
  .bin .add (.bin .lt (.reg 140) (.const 1))
    (.bin .mul (.bin .lt (.const 0) (.reg 140)) (.bin .add (.rlt cur (.reg 150)) (.rlt (.reg 150) cur)))

/-- One position. Registers: `140 = r`, `141 = k`, `142 = OA`, `143 = TD`, `144 = GA`, `145 = SA`,
`146 = g`, `147 = b`; real register `150 = prev`. -/
def tieBody : Stmt :=
  .seq (.assign 147 bE) <|
  .seq (.assign 146 (.bin .add (.reg 146) (.reg 147))) <|
  .seq (.store (.bin .add (.reg 144) (.reg 140)) (.reg 146)) <|
  .seq (.cond (.reg 147) (.store (.bin .add (.reg 145) (.reg 146)) (.reg 140)) .nop) <|
  .seq (.rassign 150 cur) <|
  .assign 140 (.bin .add (.reg 140) (.const 1))

/-- Guard `r < k`. -/
def tieGuard : Expr := .bin .lt (.reg 140) (.reg 141)

/-- **The tie-group pass.** -/
def tieProg : Stmt := .loop tieGuard tieBody

/-- The value of `bE`. -/
def bV (j : ℕ) (x y : ℝ) : ℕ :=
  (if j < 1 then 1 else 0) +
    (if 0 < j then 1 else 0) * ((if x < y then 1 else 0) + (if y < x then 1 else 0))

lemma bV_eq (ds : ℕ → ℝ) (j : ℕ) (y : ℝ) (hy : 0 < j → y = ds (j - 1)) :
    bV j (ds j) y = if bnd ds j then 1 else 0 := by
  unfold bV bnd
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [hy hj]
    have h1 : ¬ j < 1 := by omega
    have h2 : ¬ j = 0 := by omega
    rcases lt_trichotomy (ds j) (ds (j - 1)) with h | h | h
    · simp [h1, h2, hj, h, h.ne, not_lt.2 h.le]
    · simp [h1, h2, hj, h]
    · simp [h1, h2, hj, h, h.ne', not_lt.2 h.le]

lemma bV_le (j : ℕ) (x y : ℝ) : bV j x y ≤ 2 := by
  unfold bV
  split_ifs <;> omega

lemma cur_eval {st : State} {j OA TD : ℕ} (h140 : st.regs 140 = j) (h142 : st.regs 142 = OA)
    (h143 : st.regs 143 = TD) (hO : OA + j < 2 ^ w) (hT : TD + st.mem (OA + j) < 2 ^ w) :
    cur.eval w st = some (st.rmem (TD + st.mem (OA + j))) := by
  simp [cur, RExpr.eval, Expr.eval, BinOp.eval, h140, h142, h143, hO, hT]

lemma bE_eval (hw : 2 ≤ w) {st : State} {j : ℕ} {x : ℝ} (h140 : st.regs 140 = j)
    (hcur : cur.eval w st = some x) :
    bE.eval w st = some (bV j x (st.rregs 150)) := by
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hw0 : 0 < w := by omega
  have hlt : ∀ (P : Prop) [Decidable P], (if P then 1 else 0 : ℕ) < 2 ^ w := fun P _ => by
    split_ifs <;> omega
  have hs2 : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then 1 else 0 : ℕ) + (if Q then 1 else 0) < 2 ^ w := fun P Q _ _ => by
    split_ifs <;> omega
  have hm : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R],
      (if P then 1 else 0 : ℕ) * ((if Q then 1 else 0) + (if R then 1 else 0)) < 2 ^ w :=
    fun P Q R _ _ _ => by split_ifs <;> omega
  have ha : ∀ (S P Q R : Prop) [Decidable S] [Decidable P] [Decidable Q] [Decidable R],
      (if S then 1 else 0 : ℕ) + (if P then 1 else 0) * ((if Q then 1 else 0) +
        (if R then 1 else 0)) < 2 ^ w := fun S P Q R _ _ _ _ => by split_ifs <;> omega
  have h1 : (1 : ℕ) < 2 ^ w := by omega
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  simp only [bE, Expr.eval, RExpr.eval, BinOp.eval, hcur, h140, h1, h0, hw0, ↓reduceIte,
    hlt, hs2, hm, ha, bV]

/-- The output regions: group ids at `[GA, GA + k)`, group starts at `(SA, SA + k]`. -/
def InW (GA SA k a : ℕ) : Prop := (GA ≤ a ∧ a < GA + k) ∨ (SA < a ∧ a ≤ SA + k)

lemma run_nop {st : State} {ω : ℕ → Bool} : Run w p .nop st ω st 1 := ⟨1, by simp [exec]⟩

/-- **The tie-group pass, run.** From position `j` with the invariant, it halts with the group ids
of all positions and the group starts written, nothing else changed. -/
theorem tie_run (hw : 2 ≤ w) {ω : ℕ → Bool} {ds : ℕ → ℝ} {k OA TD GA SA : ℕ}
    (hOG : OA + k ≤ GA) (hGS : GA + k ≤ SA) (hS : SA + k + 1 < 2 ^ w) :
    ∀ (n j : ℕ) (st : State), j + n = k → st.regs 140 = j → st.regs 141 = k →
      st.regs 142 = OA → st.regs 143 = TD → st.regs 144 = GA → st.regs 145 = SA →
      st.regs 146 = gc ds j → (0 < j → st.rregs 150 = ds (j - 1)) →
      (∀ r, r < k → TD + st.mem (OA + r) < 2 ^ w) →
      (∀ r, r < k → st.rmem (TD + st.mem (OA + r)) = ds r) →
      (∀ r, r < j → st.mem (GA + r) = gc ds (r + 1)) →
      (∀ i, i < j → bnd ds i → st.mem (SA + gc ds (i + 1)) = i) →
      ∃ st' cst, Run w p tieProg st ω st' cst ∧
        (∀ r, r < k → st'.mem (GA + r) = gc ds (r + 1)) ∧
        (∀ i, i < k → bnd ds i → st'.mem (SA + gc ds (i + 1)) = i) ∧
        (∀ a, ¬ InW GA SA k a → st'.mem a = st.mem a) ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ cst ≤ 80 * n + 4 := by
  have h1 : 1 < 2 ^ w := pow_pos_one (by omega)
  intro n
  induction n with
  | zero =>
    intro j st hjn h140 h141 _ _ _ _ _ _ _ _ hdone hstart
    have hg : tieGuard.eval w st = some 0 := by
      have : ¬ j < k := by omega
      simp [tieGuard, Expr.eval, BinOp.eval, h140, h141, this, (show (0:ℕ) < 2 ^ w by omega)]
    refine ⟨st, _, Run.loop_exit hg, fun r hr => hdone r (by omega),
      fun i hi hb => hstart i (by omega) hb, fun _ _ => rfl, rfl, rfl, ?_⟩
    simp [tieGuard, Expr.size]
  | succ n ih =>
    intro j st hjn h140 h141 h142 h143 h144 h145 h146 hprev hTD hds hdone hstart
    have hjk : j < k := by omega
    have hcur := cur_eval (w := w) h140 h142 h143 (by omega) (hTD j hjk)
    rw [hds j hjk] at hcur
    have hev := bE_eval hw h140 hcur
    have hbv : bV j (ds j) (st.rregs 150) = if bnd ds j then 1 else 0 := bV_eq ds j _ hprev
    rw [hbv] at hev
    set v : ℕ := if bnd ds j then 1 else 0 with hv
    have hvle : v ≤ 1 := by rw [hv]; split_ifs <;> omega
    have hgk : gc ds (j + 1) ≤ k := (gc_le (j + 1)).trans (by omega)
    have hg1 : gc ds (j + 1) = gc ds j + v := gc_succ j
    -- step 1: b := bE
    set u1 : State := { st with regs := Function.update st.regs 147 v } with hu1
    have q1 : Run w p (.assign 147 bE) st ω u1 (bE.size + 1) := Run.assign hev
    -- step 2: g := g + b
    set u2 : State := { u1 with regs := Function.update u1.regs 146 (gc ds (j + 1)) } with hu2
    have q2 : Run w p (.assign 146 (.bin .add (.reg 146) (.reg 147))) u1 ω u2 4 := by
      have := Run.assign (w := w) (p := p) (r := 146) (ω := ω) (st := u1)
        (e := .bin .add (.reg 146) (.reg 147)) (v := gc ds (j + 1))
        (by simp [Expr.eval, BinOp.eval, u1, h146, hg1, show gc ds j + v < 2 ^ w by omega])
      simpa [Expr.size] using this
    -- step 3: mem[GA + r] := g
    set u3 : State :=
      { u2 with mem := Function.update u2.mem (GA + j) (gc ds (j + 1)), touched := u2.touch (GA + j) }
      with hu3
    have q3 : Run w p (.store (.bin .add (.reg 144) (.reg 140)) (.reg 146)) u2 ω u3 5 := by
      have := Run.store (w := w) (p := p) (ω := ω) (st := u2)
        (a := .bin .add (.reg 144) (.reg 140)) (e := .reg 146) (x := GA + j)
        (v := gc ds (j + 1))
        (by simp [Expr.eval, BinOp.eval, u2, u1, h144, h140, show GA + j < 2 ^ w by omega])
        (by simp [Expr.eval, u2])
      simpa [Expr.size] using this
    -- step 4: if b then mem[SA + g] := r
    set u4 : State := if bnd ds j then { u3 with mem := Function.update u3.mem (SA + gc ds (j + 1)) j, touched := u3.touch (SA + gc ds (j + 1)) } else u3
      with hu4
    have q4 : ∃ c4, c4 ≤ 7 ∧ Run w p (.cond (.reg 147) (.store (.bin .add (.reg 145) (.reg 146))
        (.reg 140)) .nop) u3 ω u4 c4 := by
      have he : (Expr.reg 147).eval w u3 = some v := by simp [Expr.eval, u3, u2, u1]
      by_cases hb : bnd ds j
      · have hv1 : v = 1 := by rw [hv]; simp [hb]
        have hs : Run w p (.store (.bin .add (.reg 145) (.reg 146)) (.reg 140)) u3 ω u4 5 := by
          have := Run.store (w := w) (p := p) (ω := ω) (st := u3)
            (a := .bin .add (.reg 145) (.reg 146)) (e := .reg 140) (x := SA + gc ds (j + 1))
            (v := j)
            (by simp [Expr.eval, BinOp.eval, u3, u2, u1, h145,
                  show SA + gc ds (j + 1) < 2 ^ w by omega])
            (by simp [Expr.eval, u3, u2, u1, h140])
          simpa [Expr.size, hu4, hb] using this
        have hs' : Run w p (if v = 0 then Stmt.nop else
            .store (.bin .add (.reg 145) (.reg 146)) (.reg 140)) u3 ω u4 5 := by
          rw [hv1]; simpa using hs
        have hc := Run.cond (w := w) (p := p) (ω := ω)
          (s := .store (.bin .add (.reg 145) (.reg 146)) (.reg 140)) (t := .nop) he hs'
        exact ⟨7, le_rfl, by simpa [Expr.size] using hc⟩
      · have hv0 : v = 0 := by rw [hv]; simp [hb]
        have hn : Run w p .nop u3 ω u4 1 := by simpa [hu4, hb] using (run_nop (st := u3))
        have hn' : Run w p (if v = 0 then Stmt.nop else
            .store (.bin .add (.reg 145) (.reg 146)) (.reg 140)) u3 ω u4 1 := by
          rw [hv0]; simpa using hn
        have hc := Run.cond (w := w) (p := p) (ω := ω)
          (s := .store (.bin .add (.reg 145) (.reg 146)) (.reg 140)) (t := .nop) he hn'
        exact ⟨3, by norm_num, by simpa [Expr.size] using hc⟩
    obtain ⟨c4, hc4, q4⟩ := q4
    -- memory facts about u4
    have hm4 : ∀ a, a ≠ GA + j → a ≠ SA + gc ds (j + 1) → u4.mem a = st.mem a := by
      intro a ha hb'
      rw [hu4]; split_ifs
      · simp [u3, u2, u1, Function.update_of_ne ha, Function.update_of_ne hb']
      · simp [u3, u2, u1, Function.update_of_ne ha]
    have hOA : ∀ r, r < k → u4.mem (OA + r) = st.mem (OA + r) := fun r hr =>
      hm4 _ (by omega) (by omega)
    have hrm4 : u4.rmem = st.rmem := by rw [hu4]; split_ifs <;> rfl
    have hpos4 : u4.pos = st.pos := by rw [hu4]; split_ifs <;> rfl
    have hregs4 : u4.regs = u2.regs := by rw [hu4]; split_ifs <;> rfl
    have hrr4 : u4.rregs = st.rregs := by rw [hu4]; split_ifs <;> rfl
    -- step 5: prev := cur
    set u5 : State := { u4 with rregs := Function.update u4.rregs 150 (ds j) } with hu5
    have q5 : Run w p (.rassign 150 cur) u4 ω u5 (cur.size + 1) := by
      apply Run.rassign
      have h140' : u4.regs 140 = j := by rw [hregs4]; simp [u2, u1, h140]
      have h142' : u4.regs 142 = OA := by rw [hregs4]; simp [u2, u1, h142]
      have h143' : u4.regs 143 = TD := by rw [hregs4]; simp [u2, u1, h143]
      have := cur_eval (w := w) h140' h142' h143' (by omega) (by rw [hOA j hjk]; exact hTD j hjk)
      rw [this, hOA j hjk, hrm4, hds j hjk]
    -- step 6: r := r + 1
    set u6 : State := { u5 with regs := Function.update u5.regs 140 (j + 1) } with hu6
    have q6 : Run w p (.assign 140 (.bin .add (.reg 140) (.const 1))) u5 ω u6 4 := by
      have := Run.assign (w := w) (p := p) (r := 140) (ω := ω) (st := u5)
        (e := .bin .add (.reg 140) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, u5, hregs4, u2, u1, h140, h1,
              show j + 1 < 2 ^ w by omega])
      simpa [Expr.size] using this
    have rb : Run w p tieBody st ω u6
        (bE.size + 1 + (4 + (5 + (c4 + (cur.size + 1 + 4 + 1) + 1) + 1) + 1) + 1) :=
      q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q6))))
    have hgo : tieGuard.eval w st = some 1 := by
      simp [tieGuard, Expr.eval, BinOp.eval, h140, h141, hjk, h1]
    have g6 : ∀ r, r ≠ 140 → r ≠ 146 → r ≠ 147 → u6.regs r = st.regs r := fun r a b c => by
      simp [u6, u5, hregs4, u2, u1, Function.update_of_ne a, Function.update_of_ne b,
        Function.update_of_ne c]
    have hmem6 : u6.mem = u4.mem := rfl
    have hrm6 : u6.rmem = st.rmem := by simp [u6, u5, hrm4]
    have hpos6 : u6.pos = st.pos := by simp [u6, u5, hpos4]
    -- the start written at this step does not clash with earlier starts
    obtain ⟨st', c', hr', hdone', hstart', hoth', hrm', hp', hc'⟩ :=
      ih (j + 1) u6 (by omega) (by simp [u6])
        (by rw [g6 141 (by norm_num) (by norm_num) (by norm_num), h141])
        (by rw [g6 142 (by norm_num) (by norm_num) (by norm_num), h142])
        (by rw [g6 143 (by norm_num) (by norm_num) (by norm_num), h143])
        (by rw [g6 144 (by norm_num) (by norm_num) (by norm_num), h144])
        (by rw [g6 145 (by norm_num) (by norm_num) (by norm_num), h145])
        (by simp [u6, u5, hregs4, u2])
        (fun _ => by simp [u6, u5])
        (fun r hr => by rw [hmem6, hOA r hr]; exact hTD r hr)
        (fun r hr => by rw [hmem6, hOA r hr, hrm6]; exact hds r hr)
        (fun r hr => by
          rw [hmem6]
          rcases Nat.lt_or_ge r j with hrj | hrj
          · rw [hm4 _ (by omega) (by omega)]; exact hdone r hrj
          · have hrj' : r = j := by omega
            subst hrj'
            rw [hu4]; split_ifs
            · simp [u3, Function.update_of_ne (show GA + r ≠ SA + gc ds (r + 1) by omega)]
            · simp [u3])
        (fun i hi hb => by
          rw [hmem6]
          rcases Nat.lt_or_ge i j with hij | hij
          · have hlt := gc_start_strict (ds := ds) hij
            by_cases hbj : bnd ds j
            · have hne : SA + gc ds (i + 1) ≠ SA + gc ds (j + 1) := by
                have := hlt hbj; omega
              rw [hm4 _ (by have := gc_le (ds := ds) (i + 1); omega) hne]
              exact hstart i hij hb
            · have hne : SA + gc ds (i + 1) ≠ GA + j := by
                have := gc_pos (ds := ds) i; omega
              rw [hu4]
              simp only [hbj, ite_false, u3, u2, u1]
              rw [Function.update_of_ne hne]
              exact hstart i hij hb
          · have hij' : i = j := by omega
            subst hij'
            rw [hu4]
            simp [hb])
    refine ⟨st', _, Run.loop_iter hgo one_ne_zero rb hr', hdone', hstart', fun a ha => ?_,
      by rw [hrm', hrm6], by rw [hp', hpos6], ?_⟩
    · rw [hoth' a ha, hmem6]
      have hgpos := gc_pos (ds := ds) j
      exact hm4 a (fun h => ha (Or.inl (by omega))) (fun h => ha (Or.inr (by omega)))
    · have hbs : bE.size = 27 := by simp [bE, cur, Expr.size, RExpr.size]
      have hcs : cur.size = 7 := by simp [cur, Expr.size, RExpr.size]
      simp only [tieGuard, Expr.size] at hc' ⊢
      omega

/-- **The tie groups from the start.** From position `0` with `g = 0`, the pass writes the group
id `gc ds (r+1)` of every sorted position and the start position of every group. -/
theorem tie_groups (hw : 2 ≤ w) {ω : ℕ → Bool} {ds : ℕ → ℝ} {k OA TD GA SA : ℕ}
    (hOG : OA + k ≤ GA) (hGS : GA + k ≤ SA) (hS : SA + k + 1 < 2 ^ w) (st : State)
    (h140 : st.regs 140 = 0) (h141 : st.regs 141 = k) (h142 : st.regs 142 = OA)
    (h143 : st.regs 143 = TD) (h144 : st.regs 144 = GA) (h145 : st.regs 145 = SA)
    (h146 : st.regs 146 = 0) (hTD : ∀ r, r < k → TD + st.mem (OA + r) < 2 ^ w)
    (hds : ∀ r, r < k → st.rmem (TD + st.mem (OA + r)) = ds r) :
    ∃ st' cst, Run w p tieProg st ω st' cst ∧
      (∀ r, r < k → st'.mem (GA + r) = gc ds (r + 1)) ∧
      (∀ i, i < k → bnd ds i → st'.mem (SA + gc ds (i + 1)) = i) ∧
      (∀ a, ¬ InW GA SA k a → st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ cst ≤ 80 * k + 4 :=
  tie_run (p := p) (ω := ω) hw hOG hGS hS k 0 st (by omega) h140 h141 h142 h143 h144 h145
    (by rw [h146, gc_zero]) (fun h => absurd h (lt_irrefl 0)) hTD hds
    (fun r hr => absurd hr (Nat.not_lt_zero r)) (fun i hi => absurd hi (Nat.not_lt_zero i))

end Prog

end

end ExactMinCut.Section10.LevelTables3

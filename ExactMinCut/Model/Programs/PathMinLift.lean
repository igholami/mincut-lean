import Mathlib
import ExactMinCut.Model.Programs.OfflineLCA
import ExactMinCut.Model.Programs.LightFilter
import ExactMinCut.Model.Programs.Frames
import ExactMinCut.Model.Programs.KKTVerify

/-!
# Verified `F`-light filter in `O((n + q) log n)` by binary lifting with path minima

Paper reference: the `F`-light test of the Karger–Klein–Tarjan algorithm (§7/§8), as verified in
`LightFilter.lean` in `O(q·n)` by climbing. This file answers the same queries in
`O((n + q) log n)`: the binary-lifting table of `OfflineLCA.lean` is extended by two tables over
the same `2^k`-segments,
* `ub[k][v] = [some vertex among v, parent v, …, parent^(2^k − 1) v is unflagged]` (words),
* `mn[k][v] = min of the weights W over the same vertices` (opaque reals; the minimum is formed with
  one real comparison `rle`),
built in one flat pass in `O(Lg · n)`. A query computes `l = lca(u, v)` with the verified
`OffLCA.lcaB` and then lifts `u` by `depth u − depth l` and `v` by `depth v − depth l` bit by bit,
OR-ing into a found bit the test `ub[k][x] ∨ mn[k][x] ≤ we` of every segment it jumps over. By
`Light.path_bad_iff` and `Light.light_iff`, the found bit is exactly `[e ∈ lightFor G F X w]`.

**Results.**
* `mnF_le_iff`, `seg_bad`: the segment tests are exactly "some vertex of the segment is bad".
* `tbuild_triple`: the two tables, cost `≤ 86 Lg n + 10`.
* `liftAcc_triple`: lifting by `d` while OR-ing the segment tests, cost `≤ 55 Lg + 10`.
* `pmQ_triple`: one query, cost `≤ 240 Lg + 200`; `pmBody_triple`: one loop iteration.
* **`pmAll_triple`**: `OffLCA.build; tbuild; queries` from the layout of `LightFilter` plus the
  table bases (registers `8, 9, 14, 15`), answer bit `[∃ g ∈ pathEdges (U i) (V i), bad g]`,
  cost `≤ 127 Lg n + q (240 Lg + 250) + 40`.
* **`pmAll_lightFor`**: the answer bit is `[Q i ∈ lightFor G F X w]`;
  `pmAll_lightFor_log`: with `Lg = ⌊log₂ n⌋ + 1`, cost `O((n + q) log n)`.
* **`KKTV.kktVerifyFast_triple`**: the KKT verification pipeline of `KKTVerify.lean` (rooting the
  forest, copying into the filter layout) with this filter in place of the climbing one, cost
  `≤ 809 n + 640 m_F + 127 Lg n + m (240 Lg + 250) + 200`; `kktVerifyFast_log`: `O((n + m) log n)`
  with `Lg = ⌊log₂ n⌋ + 1` (given in register `28`).

Real memory used: weights `W v` at `v`, query weights at `n + i`, the `mn` table at `MNB + j`
(`n + q ≤ MNB`); word memory: the tree layout below `3n`, flags at `3n + v`, the `up` table at
`UPB + j` (`4n ≤ UPB`), the `ub` table at `UBB + j`, then the queries and answers.
-/

namespace ExactMinCut.Model.Programs.PathMin

open ExactMinCut.Model ExactMinCut.Graph Finset Classical
open ExactMinCut.Model.Programs.OffLCA (ev_reg' ev_const ev_load ev_bin ev_add ev_sub ev_mul
  ev_mod ev_eq ev_lt ev_bit tabv tabv_lt tabv_nk tabv_rec idx_lt Tab tab_regs upA shr_bit
  mod_succ_split)
open ExactMinCut.Model.Programs.Light (ind Bad Flags exists_lt_add_iter)

noncomputable section

/-! ### Real evaluation helpers -/

section Ev

variable {w : ℕ}

lemma rev_load {st : State} {a : Expr} {x : ℕ} (ha : a.eval w st = some x) :
    (RExpr.load a).eval w st = some (st.rmem x) := by
  simp [RExpr.eval, ha]

lemma rev_reg {st : State} {r : ℕ} : (RExpr.reg r).eval w st = some (st.rregs r) := by
  simp [RExpr.eval]

lemma ev_rle {st : State} {a b : RExpr} {x y : ℝ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (hw : 0 < w) :
    (Expr.rle a b).eval w st = some (if x ≤ y then 1 else 0) := by
  simp [Expr.eval, ha, hb, hw]

end Ev

/-! ### Mathematics of segment tests -/

section Math

variable {V : Type*} (T : RootedTree V)

/-- The minimum weight over the `2^k` vertices `x, parent x, …, parent^(2^k − 1) x`. -/
def mnF (W : V → ℝ) : ℕ → V → ℝ
  | 0, x => W x
  | k + 1, x => min (mnF W k x) (mnF W k (T.parent^[2 ^ k] x))

/-- Some vertex of the `2^k`-segment above `x` is unflagged. -/
def ubP (RL : V → Bool) (k : ℕ) (x : V) : Prop := ∃ j < 2 ^ k, RL (T.parent^[j] x) = false

lemma mnF_le_iff (W : V → ℝ) (we : ℝ) :
    ∀ k x, mnF T W k x ≤ we ↔ ∃ j < 2 ^ k, W (T.parent^[j] x) ≤ we
  | 0, x => by
    constructor
    · intro h; exact ⟨0, by norm_num, h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by simpa using hj
      subst this; exact h
  | k + 1, x => by
    have h := exists_lt_add_iter T.parent (fun y => W y ≤ we) x (2 ^ k) (2 ^ k)
    rw [mnF, min_le_iff, mnF_le_iff W we k, mnF_le_iff W we k, pow_succ, mul_two]
    exact h.symm

lemma ubP_succ (RL : V → Bool) (k : ℕ) (x : V) :
    ubP T RL (k + 1) x ↔ ubP T RL k x ∨ ubP T RL k (T.parent^[2 ^ k] x) := by
  unfold ubP
  rw [pow_succ, mul_two]
  exact exists_lt_add_iter T.parent (fun y => RL y = false) x (2 ^ k) (2 ^ k)

lemma ubP_zero (RL : V → Bool) (x : V) : ubP T RL 0 x ↔ RL x = false := by
  unfold ubP
  constructor
  · rintro ⟨j, hj, h⟩
    have : j = 0 := by simpa using hj
    subst this; exact h
  · intro h; exact ⟨0, by norm_num, h⟩

/-- **The segment test.** -/
lemma seg_bad (RL : V → Bool) (W : V → ℝ) (we : ℝ) (k : ℕ) (x : V) :
    (ubP T RL k x ∨ mnF T W k x ≤ we) ↔
      ∃ j < 2 ^ k, RL (T.parent^[j] x) = false ∨ W (T.parent^[j] x) ≤ we := by
  rw [mnF_le_iff]
  unfold ubP
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, hj, Or.inl h⟩
    · exact ⟨j, hj, Or.inr h⟩
  · rintro ⟨j, hj, h | h⟩
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr ⟨j, hj, h⟩

/-- One set bit of the lift: the climbed prefix grows by a `2^k`-segment. -/
lemma acc_bit1 (B : V → Prop) {d k : ℕ} (h : (d >>> k) &&& 1 ≠ 0) (x : V) :
    (∃ j < d % 2 ^ (k + 1), B (T.parent^[j] x)) ↔
      (∃ j < d % 2 ^ k, B (T.parent^[j] x)) ∨
        ∃ j < 2 ^ k, B (T.parent^[j] (T.parent^[d % 2 ^ k] x)) := by
  rw [shr_bit] at h
  have h1 : d / 2 ^ k % 2 = 1 := Nat.mod_two_ne_zero.mp h
  rw [mod_succ_split, h1, mul_one]
  exact exists_lt_add_iter T.parent B x _ _

/-- A clear bit leaves the climbed prefix unchanged. -/
lemma acc_bit0 {d k : ℕ} (h : (d >>> k) &&& 1 = 0) : d % 2 ^ (k + 1) = d % 2 ^ k := by
  rw [shr_bit] at h
  rw [mod_succ_split, h, mul_zero, add_zero]

lemma ind_or (P Q : Prop) : ind (P ∨ Q) = if 0 < ind P + ind Q then 1 else 0 := by
  unfold ind; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> omega

end Math

/-! ### Flat tables -/

section Table

variable {n : ℕ} (T : RootedTree (Fin n))

/-- `ub` at flat index `j = k n + v`. -/
def ubv (RL : Fin n → Bool) (hn : 0 < n) (j : ℕ) : ℕ :=
  ind (ubP T RL (j / n) ⟨j % n, Nat.mod_lt _ hn⟩)

/-- `mn` at flat index `j = k n + v`. -/
def mnv (W : Fin n → ℝ) (hn : 0 < n) (j : ℕ) : ℝ := mnF T W (j / n) ⟨j % n, Nat.mod_lt _ hn⟩

lemma flat_nk (hn : 0 < n) (k x : ℕ) (hx : x < n) :
    (n * k + x) / n = k ∧ (⟨(n * k + x) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨x, hx⟩ :=
  ⟨by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hx, add_zero],
   Fin.ext (by show (n * k + x) % n = x; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx])⟩

lemma ubv_nk (RL : Fin n → Bool) (hn : 0 < n) (k x : ℕ) (hx : x < n) :
    ubv T RL hn (n * k + x) = ind (ubP T RL k ⟨x, hx⟩) := by
  obtain ⟨e1, e2⟩ := flat_nk hn k x hx
  unfold ubv; rw [e2, e1]

lemma mnv_nk (W : Fin n → ℝ) (hn : 0 < n) (k x : ℕ) (hx : x < n) :
    mnv T W hn (n * k + x) = mnF T W k ⟨x, hx⟩ := by
  obtain ⟨e1, e2⟩ := flat_nk hn k x hx
  unfold mnv; rw [e2, e1]

/-- Decomposition of a flat index of level `≥ 1`. -/
lemma flat_succ (hn : 0 < n) {j : ℕ} (hj : n ≤ j) :
    ∃ k, j / n = k + 1 ∧ j - n = n * k + j % n ∧ j - n - j % n = n * k := by
  have hd := Nat.div_add_mod j n
  have h1 : 1 ≤ j / n := (Nat.one_le_div_iff hn).2 hj
  obtain ⟨k, hk⟩ : ∃ k, j / n = k + 1 := ⟨j / n - 1, by omega⟩
  rw [hk, mul_add, mul_one] at hd
  exact ⟨k, hk, by omega, by omega⟩

lemma ubv_rec (RL : Fin n → Bool) (hn : 0 < n) {j : ℕ} (hj : n ≤ j) :
    ubv T RL hn j = if 0 < ubv T RL hn (j - n) +
      ubv T RL hn (j - n - j % n + tabv T hn (j - n)) then 1 else 0 := by
  obtain ⟨k, hk, e1, e2⟩ := flat_succ hn hj
  have hv := Nat.mod_lt j hn
  have e3 : ubv T RL hn j = ind (ubP T RL (k + 1) ⟨j % n, hv⟩) := by unfold ubv; rw [hk]
  rw [e2, e1, tabv_nk T hn k (j % n) hv, ubv_nk T RL hn k _ hv,
    ubv_nk T RL hn k _ (Fin.isLt _), e3, ubP_succ, ind_or]

lemma mnv_rec (W : Fin n → ℝ) (hn : 0 < n) {j : ℕ} (hj : n ≤ j) :
    mnv T W hn j = min (mnv T W hn (j - n)) (mnv T W hn (j - n - j % n + tabv T hn (j - n))) := by
  obtain ⟨k, hk, e1, e2⟩ := flat_succ hn hj
  have hv := Nat.mod_lt j hn
  have e3 : mnv T W hn j = mnF T W (k + 1) ⟨j % n, hv⟩ := by unfold mnv; rw [hk]
  rw [e2, e1, tabv_nk T hn k (j % n) hv, mnv_nk T W hn k _ hv, mnv_nk T W hn k _ (Fin.isLt _), e3]
  rfl

lemma ubv_base (RL : Fin n → Bool) (hn : 0 < n) {j : ℕ} (hj : j < n) :
    ubv T RL hn j = if RL ⟨j, hj⟩ then 0 else 1 := by
  have h := ubv_nk T RL hn 0 j hj
  rw [mul_zero, zero_add] at h
  rw [h]
  unfold ind
  rw [ubP_zero]
  cases RL ⟨j, hj⟩ <;> simp

lemma mnv_base (W : Fin n → ℝ) (hn : 0 < n) {j : ℕ} (hj : j < n) :
    mnv T W hn j = W ⟨j, hj⟩ := by
  have h := mnv_nk T W hn 0 j hj
  rw [mul_zero, zero_add] at h
  rw [h]; rfl

/-- The table of `OffLCA` read at a flat index. -/
lemma tab_flat (hn : 0 < n) {UPB Lg : ℕ} {st : State} (h : Tab T UPB Lg st) {j : ℕ}
    (hj : j < Lg * n) : st.mem (UPB + j) = tabv T hn j := by
  have hd := Nat.div_add_mod' j n
  have hk : j / n < Lg := (Nat.div_lt_iff_lt_mul hn).2 hj
  have := h (j / n) hk ⟨j % n, Nat.mod_lt _ hn⟩
  have e : UPB + j / n * n + j % n = UPB + j := by omega
  rw [e] at this
  rw [this]; rfl

end Table

/-! ### The table-building program -/

/-- `3n` (register `1` holds `n`). -/
def three_n : Expr := .bin .add (.bin .add (.reg 1) (.reg 1)) (.reg 1)

/-- Level `0` of `ub`: `ub[v] := [flag v = 0]`. -/
def ubBase : Stmt :=
  .store (.bin .add (.reg 14) (.reg 10)) (.bin .eq (.load (.bin .add three_n (.reg 10))) (.const 0))

/-- Level `0` of `mn`: `mn[v] := W v`. -/
def mnBase : Stmt := .rstore (.bin .add (.reg 15) (.reg 10)) (.load (.reg 10))

/-- The address `base + (j − n)` (base in register `b`, `j` in register `10`). -/
def prevA (b : ℕ) : Expr := .bin .add (.reg b) (.bin .sub (.reg 10) (.reg 1))

/-- The flat index `(j − n − j mod n) + up[j − n]` of the second half-segment. -/
def idxE : Expr :=
  .bin .add (.bin .sub (.bin .sub (.reg 10) (.reg 1)) (.bin .mod (.reg 10) (.reg 1))) (.load (prevA 8))

/-- `ub[j] := [ub[j − n] + ub[idx] > 0]` (index in register `16`). -/
def ubRec : Stmt :=
  .store (.bin .add (.reg 14) (.reg 10))
    (.bin .lt (.const 0) (.bin .add (.load (prevA 14)) (.load (.bin .add (.reg 14) (.reg 16)))))

/-- `mn[j] := min (mn[j − n], mn[idx])`, with one real comparison. -/
def mnRec : Stmt :=
  .cond (.rle (.load (prevA 15)) (.load (.bin .add (.reg 15) (.reg 16))))
    (.rstore (.bin .add (.reg 15) (.reg 10)) (.load (prevA 15)))
    (.rstore (.bin .add (.reg 15) (.reg 10)) (.load (.bin .add (.reg 15) (.reg 16))))

/-- One flat entry `j` (register `10`) of both tables. -/
def tbBody : Stmt :=
  .seq (.cond (.bin .lt (.reg 10) (.reg 1)) (.seq ubBase mnBase)
      (.seq (.assign 16 idxE) (.seq ubRec mnRec)))
    (.assign 10 (.bin .add (.reg 10) (.const 1)))

/-- Both tables. -/
def tbuild : Stmt :=
  .seq (.assign 10 (.const 0)) (.loop (.bin .lt (.reg 10) (.bin .mul (.reg 9) (.reg 1))) tbBody)

/-- A word store, as a state update. -/
abbrev wmem (s : State) (a v : ℕ) : State :=
  { s with mem := Function.update s.mem a v, touched := s.touch a }

section Build

variable {n : ℕ} {T : RootedTree (Fin n)} {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (T) in
/-- The table-building invariant with `k` entries remaining. -/
def TI (RL : Fin n → Bool) (W : Fin n → ℝ) (hn : 0 < n) (st0 : State) (UBB MNB L k : ℕ)
    (st : State) : Prop :=
  k ≤ L ∧ st.regs 10 = L - k ∧ (∀ r, r ≠ 10 → r ≠ 16 → st.regs r = st0.regs r) ∧
    st.rregs = st0.rregs ∧ (∀ a, a < UBB ∨ UBB + L ≤ a → st.mem a = st0.mem a) ∧
    (∀ a, a < MNB ∨ MNB + L ≤ a → st.rmem a = st0.rmem a) ∧
    ∀ j < L - k, st.mem (UBB + j) = ubv T RL hn j ∧ st.rmem (MNB + j) = mnv T W hn j

variable (T) in
/-- The state after the entry `j` is written, before the counter moves. -/
def MidP (RL : Fin n → Bool) (W : Fin n → ℝ) (hn : 0 < n) (st0 : State) (UBB MNB L j : ℕ)
    (st : State) : Prop :=
  st.regs 10 = j ∧ (∀ r, r ≠ 10 → r ≠ 16 → st.regs r = st0.regs r) ∧
    st.rregs = st0.rregs ∧ (∀ a, a < UBB ∨ UBB + L ≤ a → st.mem a = st0.mem a) ∧
    (∀ a, a < MNB ∨ MNB + L ≤ a → st.rmem a = st0.rmem a) ∧
    ∀ j' < j + 1, st.mem (UBB + j') = ubv T RL hn j' ∧ st.rmem (MNB + j') = mnv T W hn j'

lemma mid_of {RL : Fin n → Bool} {W : Fin n → ℝ} {hn : 0 < n} {st0 st s : State}
    {UBB MNB L k j : ℕ} (hI : TI T RL W hn st0 UBB MNB L (k + 1) st) (hj : L - (k + 1) = j)
    (hR : ∀ r, r ≠ 16 → s.regs r = st.regs r) (hrr : s.rregs = st.rregs)
    (hm : s.mem = Function.update st.mem (UBB + j) (ubv T RL hn j))
    (hrm : s.rmem = Function.update st.rmem (MNB + j) (mnv T W hn j)) :
    MidP T RL W hn st0 UBB MNB L j s := by
  obtain ⟨hk, h10, hregs, hrr0, hout, hrout, htab⟩ := hI
  refine ⟨by rw [hR 10 (by decide), h10, hj], fun r a b => by rw [hR r b]; exact hregs r a b,
    by rw [hrr, hrr0], fun a ha => ?_, fun a ha => ?_, fun j' hj' => ?_⟩
  · rw [hm, Function.update_of_ne (by omega)]; exact hout a ha
  · rw [hrm, Function.update_of_ne (by omega)]; exact hrout a ha
  · rw [hm, hrm]
    by_cases hjj : j' = j
    · subst hjj; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact htab j' (by omega)

/-- **One entry of both tables.** -/
theorem tbBody_step {RL : Fin n → Bool} {W : Fin n → ℝ} (hn : 0 < n) {UPB Lg UBB MNB : ℕ}
    (hU4 : 4 * n ≤ UBB) (hUB : UPB + Lg * n ≤ UBB) (hMN : n ≤ MNB)
    (hwU : UBB + Lg * n < 2 ^ w) (hwM : MNB + Lg * n < 2 ^ w) {st0 : State}
    (hr1 : st0.regs 1 = n) (hr8 : st0.regs 8 = UPB) (hr14 : st0.regs 14 = UBB)
    (hr15 : st0.regs 15 = MNB) (htab : Tab T UPB Lg st0) (hfl : Flags RL W st0) (k : ℕ) :
    Triple w p ω (TI T RL W hn st0 UBB MNB (Lg * n) (k + 1)) tbBody
      (fun o st => o = .normal ∧ TI T RL W hn st0 UBB MNB (Lg * n) k st) 80 := by
  intro st hI
  have hI' := hI
  obtain ⟨hk, h10, hregs, hrr0, hout, hrout, htb⟩ := hI
  have hw1 : 1 < 2 ^ w := by omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hw1
    · exact h
  obtain ⟨j, hjdef⟩ : ∃ j, Lg * n - (k + 1) = j := ⟨_, rfl⟩
  have hjL : j < Lg * n := by omega
  have s10 : st.regs 10 = j := by rw [h10, hjdef]
  have s1 : st.regs 1 = n := (hregs 1 (by decide) (by decide)).trans hr1
  have s8 : st.regs 8 = UPB := (hregs 8 (by decide) (by decide)).trans hr8
  have s14 : st.regs 14 = UBB := (hregs 14 (by decide) (by decide)).trans hr14
  have s15 : st.regs 15 = MNB := (hregs 15 (by decide) (by decide)).trans hr15
  -- the counter step
  have h2 : Triple w p ω (MidP T RL W hn st0 UBB MNB (Lg * n) j)
      (.assign 10 (.bin .add (.reg 10) (.const 1)))
      (fun o s => o = .normal ∧ TI T RL W hn st0 UBB MNB (Lg * n) k s) 4 := by
    refine triple_conseq (triple_assign 10 _ _) (fun s hs => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨m10, mregs, mrr, mout, mrout, mtab⟩ := hs
    refine ⟨j + 1, ev_add (ev_reg' m10) (ev_const hw1) (by omega), rfl, by omega, ?_,
      fun r a b => ?_, mrr, mout, mrout, fun j' hj' => mtab j' (by omega)⟩
    · show Function.update s.regs 10 (j + 1) 10 = _
      rw [Function.update_self]; omega
    · show Function.update s.regs 10 (j + 1) r = _
      rw [Function.update_of_ne a]; exact mregs r a b
  have hQ : ∀ o s, (o = Outcome.normal ∧ MidP T RL W hn st0 UBB MNB (Lg * n) j s) →
      (o = .normal ∧ MidP T RL W hn st0 UBB MNB (Lg * n) j s) := fun _ _ h => h
  have hc : Triple w p ω (fun s => s = st)
      (.cond (.bin .lt (.reg 10) (.reg 1)) (.seq ubBase mnBase)
        (.seq (.assign 16 idxE) (.seq ubRec mnRec)))
      (fun o s => o = .normal ∧ MidP T RL W hn st0 UBB MNB (Lg * n) j s) 70 := by
    refine triple_conseq (TreeDP.triple_cond_wp
        (TreeDP.triple_seq_store (triple_rstore _ _ _))
        (TreeDP.triple_seq_assign (TreeDP.triple_seq_store
          (TreeDP.triple_cond_wp (triple_rstore _ _ _) (triple_rstore _ _ _)))))
      (fun s hs => ?_) hQ (by norm_num [Expr.size, RExpr.size, ubBase, mnBase, ubRec, mnRec,
        idxE, prevA, three_n])
    subst s
    have haddrU : (Expr.bin .add (.reg 14) (.reg 10)).eval w st = some (UBB + j) :=
      ev_add (ev_reg' s14) (ev_reg' s10) (by omega)
    refine ⟨if j < n then 1 else 0, ev_lt (ev_reg' s10) (ev_reg' s1) hw1, fun hb => ?_,
      fun hb => ?_⟩
    · -- level 0
      have hjn : j < n := by
        by_contra h
        simp [h] at hb
      have hflag : st.mem (n + n + n + j) = if RL ⟨j, hjn⟩ then 1 else 0 := by
        rw [hout _ (Or.inl (by omega))]
        exact hfl.1 ⟨j, hjn⟩
      have hW : st.rmem j = W ⟨j, hjn⟩ := by
        rw [hrout _ (Or.inl (by omega))]
        exact hfl.2 ⟨j, hjn⟩
      refine ⟨UBB + j, ubv T RL hn j, haddrU, ?_, ?_⟩
      · unfold three_n
        rw [ev_eq (ev_load (ev_add (ev_add (ev_add (ev_reg' s1) (ev_reg' s1) (by omega))
          (ev_reg' s1) (by omega)) (ev_reg' s10) (by omega))) (ev_const (c := 0) (by omega)) hw1,
          hflag, ubv_base T RL hn hjn]
        cases RL ⟨j, hjn⟩ <;> simp
      · refine ⟨MNB + j, mnv T W hn j, ev_add (ev_reg' s15) (ev_reg' s10) (by omega), ?_, rfl,
          mid_of hI' hjdef (fun _ _ => rfl) rfl rfl ?_⟩
        · simp [RExpr.eval, Expr.eval, s10, hW, mnv_base T W hn hjn]
        · rfl
    · -- level `≥ 1`
      have hjn : n ≤ j := by
        by_contra h
        have h' : j < n := by omega
        simp [h'] at hb
      have hlt := idx_lt T hn hjn
      have htl := tabv_lt T hn (j - n)
      have hmodle := Nat.mod_le j n
      set idx := j - n - j % n + tabv T hn (j - n) with hidx
      have hup : st.mem (UPB + (j - n)) = tabv T hn (j - n) := by
        rw [hout _ (Or.inl (by omega))]
        exact tab_flat T hn htab (by omega)
      have hjw : j < 2 ^ w := by omega
      have hupw : UPB + (j - n) < 2 ^ w := by omega
      have hload : (Expr.load (prevA 8)).eval w st = some (tabv T hn (j - n)) := by
        unfold prevA
        rw [ev_load (ev_add (ev_reg' s8) (ev_sub (ev_reg' s10) (ev_reg' s1) hjw) hupw), hup]
      have hsub : (Expr.bin .sub (.bin .sub (.reg 10) (.reg 1)) (.bin .mod (.reg 10) (.reg 1))).eval
          w st = some (j - n - j % n) :=
        ev_sub (ev_sub (ev_reg' s10) (ev_reg' s1) hjw) (ev_mod (ev_reg' s10) (ev_reg' s1) hjw)
          (by omega)
      have hidxE : idxE.eval w st = some idx := ev_add hsub hload (by omega)
      refine ⟨idx, by rw [hidxE], ?_⟩
      -- after `r16 := idx`
      set st1 : State := { st with regs := Function.update st.regs 16 idx } with hst1
      have t10 : st1.regs 10 = j := by simp [st1, s10]
      have t1 : st1.regs 1 = n := by simp [st1, s1]
      have t14 : st1.regs 14 = UBB := by simp [st1, s14]
      have t15 : st1.regs 15 = MNB := by simp [st1, s15]
      have t16 : st1.regs 16 = idx := by simp [st1]
      have u1 := (htb (j - n) (by omega)).1
      have u2 := (htb idx (by omega)).1
      have m1 := (htb (j - n) (by omega)).2
      have m2 := (htb idx (by omega)).2
      have hb1 := ind_le_one (ubP T RL ((j - n) / n) ⟨(j - n) % n, Nat.mod_lt _ hn⟩)
      have hb2 := ind_le_one (ubP T RL (idx / n) ⟨idx % n, Nat.mod_lt _ hn⟩)
      refine ⟨UBB + j, ubv T RL hn j, ev_add (ev_reg' t14) (ev_reg' t10) (by omega), ?_, ?_⟩
      · unfold prevA
        rw [ev_lt (ev_const (c := 0) (by omega)) (ev_add (ev_load (ev_add (ev_reg' t14)
          (ev_sub (ev_reg' t10) (ev_reg' t1) (by omega)) (by omega)))
          (ev_load (ev_add (ev_reg' t14) (ev_reg' t16) (by omega)))
          (by
            show st.mem (UBB + (j - n)) + st.mem (UBB + idx) < 2 ^ w
            rw [u1, u2]; unfold ubv; omega)) hw1]
        show some (if 0 < st.mem (UBB + (j - n)) + st.mem (UBB + idx) then 1 else 0) = _
        rw [u1, u2, ubv_rec T RL hn hjn]
      -- after the `ub` store
      set st2 : State := wmem st1 (UBB + j) (ubv T RL hn j) with hst2
      have r10 : st2.regs 10 = j := t10
      have r15 : st2.regs 15 = MNB := t15
      have r16 : st2.regs 16 = idx := t16
      have r1 : st2.regs 1 = n := t1
      have rm1 : st2.rmem (MNB + (j - n)) = mnv T W hn (j - n) := m1
      have rm2 : st2.rmem (MNB + idx) = mnv T W hn idx := m2
      have eA : (RExpr.load (prevA 15)).eval w st2 = some (mnv T W hn (j - n)) := by
        unfold prevA
        rw [rev_load (ev_add (ev_reg' r15) (ev_sub (ev_reg' r10) (ev_reg' r1) (by omega))
          (by omega)), rm1]
      have eB : (RExpr.load (.bin .add (.reg 15) (.reg 16))).eval w st2 =
          some (mnv T W hn idx) := by
        rw [rev_load (ev_add (ev_reg' r15) (ev_reg' r16) (by omega)), rm2]
      have haddrM : (Expr.bin .add (.reg 15) (.reg 10)).eval w st2 = some (MNB + j) :=
        ev_add (ev_reg' r15) (ev_reg' r10) (by omega)
      have hrec := mnv_rec T W hn hjn
      have hR : ∀ r, r ≠ 16 → st2.regs r = st.regs r := fun r hr => by
        simp [st2, st1, Function.update_of_ne hr]
      refine ⟨if mnv T W hn (j - n) ≤ mnv T W hn idx then 1 else 0, ev_rle eA eB hw0,
        fun hv => ?_, fun hv => ?_⟩
      · have hle : mnv T W hn (j - n) ≤ mnv T W hn idx := by
          by_contra h; simp [h] at hv
        refine ⟨MNB + j, mnv T W hn (j - n), haddrM, eA, rfl,
          mid_of hI' hjdef hR rfl rfl ?_⟩
        rw [hrec, min_eq_left hle]
      · have hle : ¬ mnv T W hn (j - n) ≤ mnv T W hn idx := by
          intro h; simp [h] at hv
        refine ⟨MNB + j, mnv T W hn idx, haddrM, eB, rfl,
          mid_of hI' hjdef hR rfl rfl ?_⟩
        rw [hrec, min_eq_right (le_of_lt (not_le.mp hle))]
  exact triple_cost_mono (triple_seq hc h2) (by norm_num) st rfl

variable (T) in
/-- The `ub` table: `ub[k][v]` at `UBB + k n + v`. -/
def UBTab (RL : Fin n → Bool) (UBB Lg : ℕ) (st : State) : Prop :=
  ∀ k < Lg, ∀ v : Fin n, st.mem (UBB + k * n + v) = ind (ubP T RL k v)

variable (T) in
/-- The `mn` table: `mn[k][v]` at real address `MNB + k n + v`. -/
def MNTab (W : Fin n → ℝ) (MNB Lg : ℕ) (st : State) : Prop :=
  ∀ k < Lg, ∀ v : Fin n, st.rmem (MNB + k * n + v) = mnF T W k v

/-- **Both tables.** -/
theorem tbuild_triple {RL : Fin n → Bool} {W : Fin n → ℝ} (hn : 0 < n) {UPB Lg UBB MNB : ℕ}
    (hU4 : 4 * n ≤ UBB) (hUB : UPB + Lg * n ≤ UBB) (hMN : n ≤ MNB)
    (hwU : UBB + Lg * n < 2 ^ w) (hwM : MNB + Lg * n < 2 ^ w) {st0 : State}
    (hr1 : st0.regs 1 = n) (hr8 : st0.regs 8 = UPB) (hr9 : st0.regs 9 = Lg)
    (hr14 : st0.regs 14 = UBB) (hr15 : st0.regs 15 = MNB) (htab : Tab T UPB Lg st0)
    (hfl : Flags RL W st0) :
    Triple w p ω (fun st => st = st0) tbuild
      (fun o st => o = .normal ∧ st.regs 10 = Lg * n ∧
        (∀ r, r ≠ 10 → r ≠ 16 → st.regs r = st0.regs r) ∧ st.rregs = st0.rregs ∧
        (∀ a, a < UBB ∨ UBB + Lg * n ≤ a → st.mem a = st0.mem a) ∧
        (∀ a, a < MNB ∨ MNB + Lg * n ≤ a → st.rmem a = st0.rmem a) ∧
        UBTab T RL UBB Lg st ∧ MNTab T W MNB Lg st)
      (86 * (Lg * n) + 10) := by
  have hw1 : 1 < 2 ^ w := by omega
  have hguard : ∀ k st, TI T RL W hn st0 UBB MNB (Lg * n) k st →
      (Expr.bin .lt (.reg 10) (.bin .mul (.reg 9) (.reg 1))).eval w st =
        some (if Lg * n - k < Lg * n then 1 else 0) := by
    intro k st hI
    obtain ⟨_, h10, hregs, _⟩ := hI
    exact ev_lt (ev_reg' h10)
      (ev_mul (ev_reg' ((hregs 9 (by decide) (by decide)).trans hr9))
        (ev_reg' ((hregs 1 (by decide) (by decide)).trans hr1)) (by omega)) hw1
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := TI T RL W hn st0 UBB MNB (Lg * n))
    (e := .bin .lt (.reg 10) (.bin .mul (.reg 9) (.reg 1))) (body := tbBody) (b := 80)
    (fun k st hI => ⟨1, by
      have hk := hI.1
      have hlt : Lg * n - (k + 1) < Lg * n := by omega
      rw [hguard _ _ hI]; simp [hlt], one_ne_zero⟩)
    (fun st hI => by rw [hguard _ _ hI]; simp)
    (tbBody_step hn hU4 hUB hMN hwU hwM hr1 hr8 hr14 hr15 htab hfl) (Lg * n)
  have hinit : Triple w p ω (fun st => st = st0) (.assign 10 (.const 0))
      (fun o st => o = .normal ∧ TI T RL W hn st0 UBB MNB (Lg * n) (Lg * n) st) 2 := by
    refine triple_conseq (triple_assign 10 _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst st
    refine ⟨0, ev_const (by omega), rfl, le_rfl, by simp, fun r a _ => ?_, rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun j hj => absurd hj (by omega)⟩
    show Function.update st0.regs 10 0 r = _
    rw [Function.update_of_ne a]
  refine triple_conseq (triple_seq hinit hloop) (fun _ h => h)
    (fun o st ⟨ho, _, h10, hregs, hrr, hout, hrout, htb⟩ =>
      ⟨ho, by rw [h10, Nat.sub_zero], hregs, hrr, hout, hrout, ?_, ?_⟩) ?_
  · intro kk hkk x
    have hx := x.2
    have hkn : kk * n + n ≤ Lg * n := by
      have := Nat.mul_le_mul_right n (show kk + 1 ≤ Lg by omega); rw [add_mul, one_mul] at this
      exact this
    have e : UBB + kk * n + (x : ℕ) = UBB + (n * kk + x) := by ring
    have hjx : n * kk + x < Lg * n - 0 := by rw [Nat.sub_zero, mul_comm n kk]; omega
    rw [e, (htb (n * kk + x) hjx).1, ubv_nk T RL hn kk x hx]
  · intro kk hkk x
    have hx := x.2
    have hkn : kk * n + n ≤ Lg * n := by
      have := Nat.mul_le_mul_right n (show kk + 1 ≤ Lg by omega); rw [add_mul, one_mul] at this
      exact this
    have e : MNB + kk * n + (x : ℕ) = MNB + (n * kk + x) := by ring
    have hjx : n * kk + x < Lg * n - 0 := by rw [Nat.sub_zero, mul_comm n kk]; omega
    rw [e, (htb (n * kk + x) hjx).2, mnv_nk T W hn kk x hx]
  · simp only [Expr.size]; omega

end Build

/-! ### Lifting with accumulation -/

/-- `ub` table address `UBB + k n + x` (`k` in register `13`, `x` in register `rx`). -/
def ubA (rx : ℕ) : Expr :=
  .bin .add (.bin .add (.reg 14) (.bin .mul (.reg 13) (.reg 1))) (.reg rx)

/-- `mn` table address `MNB + k n + x`. -/
def mnA (rx : ℕ) : Expr :=
  .bin .add (.bin .add (.reg 15) (.bin .mul (.reg 13) (.reg 1))) (.reg rx)

/-- `found := [found + ub[k][x] + [mn[k][x] ≤ we] > 0]` (found in register `19`, `we` in real
register `0`). -/
def accE (rx : ℕ) : Expr :=
  .bin .lt (.const 0) (.bin .add (.reg 19)
    (.bin .add (.load (ubA rx)) (.rle (.load (mnA rx)) (.reg 0))))

/-- One step: if bit `k` of `d` is set, test the `2^k`-segment above `x`, then jump; `k := k + 1`. -/
def accBody (rx rd : ℕ) : Stmt :=
  .seq (.cond (.bin .and (.bin .shiftRight (.reg rd) (.reg 13)) (.const 1))
      (.seq (.assign 19 (accE rx)) (.assign rx (.load (upA rx)))) .nop)
    (.assign 13 (.bin .add (.reg 13) (.const 1)))

/-- Lift `rx` by `rd`, testing every segment jumped over. -/
def liftAcc (rx rd : ℕ) : Stmt :=
  .seq (.assign 13 (.const 0)) (.loop (.bin .lt (.reg 13) (.reg 9)) (accBody rx rd))

lemma ind_or3 (A B C : Prop) [Decidable C] :
    (if 0 < ind A + (ind B + (if C then 1 else 0)) then 1 else 0) = ind (A ∨ B ∨ C) := by
  unfold ind
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

section Acc

variable {n : ℕ} {T : RootedTree (Fin n)} {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The accumulation step in terms of indicators. -/
lemma acc_step (RL : Fin n → Bool) (W : Fin n → ℝ) (we : ℝ) (P : Prop) {d k : ℕ}
    (h : (d >>> k) &&& 1 ≠ 0) (x : Fin n) [Decidable (mnF T W k (T.parent^[d % 2 ^ k] x) ≤ we)] :
    (if 0 < ind (P ∨ ∃ i < d % 2 ^ k, Bad RL W we (T.parent^[i] x)) +
        (ind (ubP T RL k (T.parent^[d % 2 ^ k] x)) +
          (if mnF T W k (T.parent^[d % 2 ^ k] x) ≤ we then 1 else 0)) then 1 else 0) =
      ind (P ∨ ∃ i < d % 2 ^ (k + 1), Bad RL W we (T.parent^[i] x)) := by
  rw [ind_or3]
  congr 1
  apply propext
  rw [acc_bit1 T (Bad RL W we) h x]
  have hs := seg_bad T RL W we k (T.parent^[d % 2 ^ k] x)
  simp only [Bad] at hs ⊢
  rw [← hs, or_assoc]

lemma ubA_load {RL : Fin n → Bool} {UBB Lg k : ℕ} (hw : UBB + Lg * n < 2 ^ w) (hk : k < Lg)
    {st : State} (htab : UBTab T RL UBB Lg st) {rx : ℕ} {v : Fin n} (h14 : st.regs 14 = UBB)
    (h13 : st.regs 13 = k) (h1 : st.regs 1 = n) (hv : st.regs rx = v) :
    (Expr.load (ubA rx)).eval w st = some (ind (ubP T RL k v)) := by
  have hvn := v.2
  have hkn : k * n + n ≤ Lg * n := by
    have := Nat.mul_le_mul_right n (show k + 1 ≤ Lg by omega); rw [add_mul, one_mul] at this
    exact this
  unfold ubA
  rw [ev_load (ev_add (ev_add (ev_reg' h14) (ev_mul (ev_reg' h13) (ev_reg' h1) (by omega))
    (by omega)) (ev_reg' hv) (by omega))]
  exact congrArg some (htab k hk v)

lemma mnA_rload {W : Fin n → ℝ} {MNB Lg k : ℕ} (hw : MNB + Lg * n < 2 ^ w) (hk : k < Lg)
    {st : State} (htab : MNTab T W MNB Lg st) {rx : ℕ} {v : Fin n} (h15 : st.regs 15 = MNB)
    (h13 : st.regs 13 = k) (h1 : st.regs 1 = n) (hv : st.regs rx = v) :
    (RExpr.load (mnA rx)).eval w st = some (mnF T W k v) := by
  have hvn := v.2
  have hkn : k * n + n ≤ Lg * n := by
    have := Nat.mul_le_mul_right n (show k + 1 ≤ Lg by omega); rw [add_mul, one_mul] at this
    exact this
  unfold mnA
  rw [rev_load (ev_add (ev_add (ev_reg' h15) (ev_mul (ev_reg' h13) (ev_reg' h1) (by omega))
    (by omega)) (ev_reg' hv) (by omega))]
  exact congrArg some (htab k hk v)

variable (T) in
/-- The accumulating-lift invariant. -/
def AI (RL : Fin n → Bool) (W : Fin n → ℝ) (we : ℝ) (P : Prop) (st0 : State) (rx : ℕ)
    (x : Fin n) (d j k : ℕ) (st : State) : Prop :=
  ∃ R : ℕ → ℕ, st = { st0 with regs := R } ∧ R 13 = k ∧
    R rx = ((T.parent^[d % 2 ^ j] x : Fin n) : ℕ) ∧
    R 19 = ind (P ∨ ∃ i < d % 2 ^ j, Bad RL W we (T.parent^[i] x)) ∧
    ∀ r, r ≠ rx → r ≠ 13 → r ≠ 19 → R r = st0.regs r

/-- The data an accumulating lift reads. -/
structure AccCtx (RL : Fin n → Bool) (W : Fin n → ℝ) (we : ℝ) (UPB UBB MNB Lg : ℕ) (st0 : State) :
    Prop where
  r1 : st0.regs 1 = n
  r8 : st0.regs 8 = UPB
  r9 : st0.regs 9 = Lg
  r14 : st0.regs 14 = UBB
  r15 : st0.regs 15 = MNB
  tab : Tab T UPB Lg st0
  ub : UBTab T RL UBB Lg st0
  mn : MNTab T W MNB Lg st0
  we0 : st0.rregs 0 = we

/-- **One accumulating step.** -/
theorem accBody_step {RL : Fin n → Bool} {W : Fin n → ℝ} {we : ℝ} {P : Prop}
    {UPB UBB MNB Lg : ℕ} (hwP : UPB + Lg * n < 2 ^ w) (hwU : UBB + Lg * n < 2 ^ w)
    (hwM : MNB + Lg * n < 2 ^ w) (hw1 : 3 < 2 ^ w) (hLgw : Lg < 2 ^ w) {rx rd : ℕ}
    (h1 : rx ≠ 1) (h8 : rx ≠ 8) (h13 : rx ≠ 13) (h14 : rx ≠ 14) (h15 : rx ≠ 15) (h19 : rx ≠ 19)
    (hd13 : rd ≠ 13) (hd19 : rd ≠ 19) (hdx : rd ≠ rx) {st0 : State}
    (C : AccCtx (T := T) RL W we UPB UBB MNB Lg st0) {x : Fin n} {d : ℕ}
    (hd : st0.regs rd = d) (hdw : d < 2 ^ w) {kk : ℕ} (hkk : kk < Lg) {R : ℕ → ℕ}
    (hR13 : R 13 = kk) (hRx : R rx = ((T.parent^[d % 2 ^ kk] x : Fin n) : ℕ))
    (hR19 : R 19 = ind (P ∨ ∃ i < d % 2 ^ kk, Bad RL W we (T.parent^[i] x)))
    (hfr : ∀ r, r ≠ rx → r ≠ 13 → r ≠ 19 → R r = st0.regs r) :
    Triple w p ω (fun st => st = { st0 with regs := R }) (accBody rx rd)
      (fun o st => o = .normal ∧ AI T RL W we P st0 rx x d (kk + 1) (kk + 1) st) 50 := by
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hw1
    · exact h
  have hw1' : 1 < 2 ^ w := by omega
  have hR1 : R 1 = n := (hfr 1 (Ne.symm h1) (by decide) (by decide)).trans C.r1
  have hR8 : R 8 = UPB := (hfr 8 (Ne.symm h8) (by decide) (by decide)).trans C.r8
  have hR14 : R 14 = UBB := (hfr 14 (Ne.symm h14) (by decide) (by decide)).trans C.r14
  have hR15 : R 15 = MNB := (hfr 15 (Ne.symm h15) (by decide) (by decide)).trans C.r15
  have hRd : R rd = d := (hfr rd hdx hd13 hd19).trans hd
  set y := T.parent^[d % 2 ^ kk] x with hy
  have h2 : Triple w p ω (AI T RL W we P st0 rx x d (kk + 1) kk)
      (.assign 13 (.bin .add (.reg 13) (.const 1)))
      (fun o st => o = .normal ∧ AI T RL W we P st0 rx x d (kk + 1) (kk + 1) st) 4 := by
    refine triple_conseq (triple_assign 13 _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨R', rfl, a, b, c, e⟩ := hst
    refine ⟨kk + 1, ev_add (ev_reg' (st := { st0 with regs := R' }) a) (ev_const hw1')
      (by omega), rfl, Function.update R' 13 (kk + 1), rfl, by simp, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne h13]; exact b
    · rw [Function.update_of_ne (by decide)]; exact c
    · intro r hr hr' hr''; rw [Function.update_of_ne hr']; exact e r hr hr' hr''
  have hc : Triple w p ω (fun st => st = { st0 with regs := R })
      (.cond (.bin .and (.bin .shiftRight (.reg rd) (.reg 13)) (.const 1))
        (.seq (.assign 19 (accE rx)) (.assign rx (.load (upA rx)))) .nop)
      (fun o st => o = .normal ∧ AI T RL W we P st0 rx x d (kk + 1) kk st) 45 := by
    refine triple_conseq (TreeDP.triple_cond_wp
        (TreeDP.triple_seq_assign (triple_assign rx (.load (upA rx))
          (fun o st => o = .normal ∧ AI T RL W we P st0 rx x d (kk + 1) kk st)))
        (triple_nop (fun o st => o = .normal ∧ AI T RL W we P st0 rx x d (kk + 1) kk st)))
      (fun st hst => ?_) (fun _ _ h => h) (by norm_num [Expr.size, RExpr.size, upA, accE, ubA, mnA])
    subst st
    refine ⟨(d >>> kk) &&& 1, ev_bit (ev_reg' (st := { st0 with regs := R }) hRd)
      (ev_reg' (st := { st0 with regs := R }) hR13) hw1' hdw, fun hb => ?_, fun hb => ?_⟩
    · -- the bit is set
      have hub := ubA_load (w := w) hwU hkk (st := { st0 with regs := R }) C.ub hR14 hR13 hR1 hRx
      have hmn := mnA_rload (w := w) hwM hkk (st := { st0 with regs := R }) C.mn hR15 hR13 hR1
        hRx
      have hwe : (RExpr.reg 0).eval w ({ st0 with regs := R } : State) = some we := by
        rw [rev_reg]; exact congrArg some C.we0
      have hacc : (accE rx).eval w ({ st0 with regs := R } : State) =
          some (ind (P ∨ ∃ i < d % 2 ^ (kk + 1), Bad RL W we (T.parent^[i] x))) := by
        have hb1 := ind_le_one (P ∨ ∃ i < d % 2 ^ kk, Bad RL W we (T.parent^[i] x))
        have hb2 := ind_le_one (ubP T RL kk y)
        unfold accE
        rw [ev_lt (ev_const (c := 0) (by omega)) (ev_add (ev_reg' (st := { st0 with regs := R })
          hR19) (ev_add hub (ev_rle hmn hwe hw0) (by split_ifs <;> omega))
          (by split_ifs <;> omega)) hw1', acc_step RL W we P hb x]
      set F := ind (P ∨ ∃ i < d % 2 ^ (kk + 1), Bad RL W we (T.parent^[i] x)) with hF
      have hup := OffLCA.upA_load (w := w) hwP hkk (OffLCA.tab_regs T C.tab _)
        (st := { st0 with regs := Function.update R 19 F })
        (rx := rx) (v := y) (by simp [hR8]) (by simp [hR13])
        (by simp [hR1]) (by simp [Function.update_of_ne h19, hRx])
      refine ⟨_, hacc, _, hup, rfl,
        Function.update (Function.update R 19 F) rx ((T.parent^[2 ^ kk] y : Fin n) : ℕ), rfl,
        ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (Ne.symm h13), Function.update_of_ne (by decide)]; exact hR13
      · rw [Function.update_self, hy, OffLCA.lift_bit1 T hb x]
      · rw [Function.update_of_ne (Ne.symm h19), Function.update_self]
      · intro r hr hr' hr''
        rw [Function.update_of_ne hr, Function.update_of_ne hr'']; exact hfr r hr hr' hr''
    · -- the bit is clear
      have e := acc_bit0 hb
      exact ⟨rfl, R, rfl, hR13, by rw [e]; exact hRx, by rw [e]; exact hR19, hfr⟩
  exact triple_cost_mono (triple_seq hc h2) (by norm_num)

/-- **The accumulating lift.** From `x` in `rx`, `d < 2^Lg` in `rd` and found bit `[P]` in
register `19`, `liftAcc rx rd` leaves `parent^d x` in `rx` and
`[P ∨ ∃ i < d, bad (parent^i x)]` in register `19`, changing only registers `rx, 13, 19`. -/
theorem liftAcc_triple {RL : Fin n → Bool} {W : Fin n → ℝ} {we : ℝ} {P : Prop}
    {UPB UBB MNB Lg : ℕ} (hwP : UPB + Lg * n < 2 ^ w) (hwU : UBB + Lg * n < 2 ^ w)
    (hwM : MNB + Lg * n < 2 ^ w) (hw1 : 3 < 2 ^ w) (hLgw : Lg < 2 ^ w) {rx rd : ℕ}
    (h1 : rx ≠ 1) (h8 : rx ≠ 8) (h9 : rx ≠ 9) (h13 : rx ≠ 13) (h14 : rx ≠ 14) (h15 : rx ≠ 15)
    (h19 : rx ≠ 19) (hd13 : rd ≠ 13) (hd19 : rd ≠ 19) (hdx : rd ≠ rx) {st0 : State}
    (C : AccCtx (T := T) RL W we UPB UBB MNB Lg st0) {x : Fin n} {d : ℕ}
    (hx : st0.regs rx = x) (hd : st0.regs rd = d) (hdl : d < 2 ^ Lg) (hdw : d < 2 ^ w)
    (hP : st0.regs 19 = ind P) :
    Triple w p ω (fun st => st = st0) (liftAcc rx rd)
      (fun o st => o = .normal ∧ ∃ R : ℕ → ℕ, st = { st0 with regs := R } ∧
        R rx = ((T.parent^[d] x : Fin n) : ℕ) ∧
        R 19 = ind (P ∨ ∃ i < d, Bad RL W we (T.parent^[i] x)) ∧
        ∀ r, r ≠ rx → r ≠ 13 → r ≠ 19 → R r = st0.regs r)
      (55 * Lg + 10) := by
  have hR9 : ∀ R : ℕ → ℕ, (∀ r, r ≠ rx → r ≠ 13 → r ≠ 19 → R r = st0.regs r) → R 9 = Lg :=
    fun R hfr => (hfr 9 (Ne.symm h9) (by decide) (by decide)).trans C.r9
  have hloop := triple_loop (w := w) (p := p) (ω := ω)
    (I := fun k st => k ≤ Lg ∧ AI T RL W we P st0 rx x d (Lg - k) (Lg - k) st)
    (e := .bin .lt (.reg 13) (.reg 9)) (body := accBody rx rd) (b := 50)
    (fun k st hI => by
      obtain ⟨hk, R, rfl, h13', _, _, hfr⟩ := hI
      refine ⟨1, ?_, one_ne_zero⟩
      have hlt : Lg - (k + 1) < Lg := by omega
      rw [ev_lt (ev_reg' (st := { st0 with regs := R }) h13')
        (ev_reg' (st := { st0 with regs := R }) (hR9 R hfr)) (by omega)]
      simp [hlt])
    (fun st hI => by
      obtain ⟨hk, R, rfl, h13', _, _, hfr⟩ := hI
      rw [ev_lt (ev_reg' (st := { st0 with regs := R }) h13')
        (ev_reg' (st := { st0 with regs := R }) (hR9 R hfr)) (by omega)]
      simp)
    (fun k st hI => by
      obtain ⟨hk, R, hst, h13', hRx, hR19, hfr⟩ := hI
      have hkk : Lg - (k + 1) < Lg := by omega
      obtain ⟨m, o, st', c, he, ⟨ho, hA⟩, hc⟩ :=
        accBody_step (p := p) (ω := ω) hwP hwU hwM hw1 hLgw h1 h8 h13 h14 h15 h19 hd13 hd19 hdx
          C hd hdw hkk h13' hRx hR19 hfr st hst
      have e : Lg - (k + 1) + 1 = Lg - k := by omega
      rw [e] at hA
      exact ⟨m, o, st', c, he, ⟨ho, by omega, hA⟩, hc⟩)
    Lg
  have hinit : Triple w p ω (fun st => st = st0) (.assign 13 (.const 0))
      (fun o st => o = .normal ∧ (Lg ≤ Lg ∧ AI T RL W we P st0 rx x d (Lg - Lg) (Lg - Lg) st))
      2 := by
    refine triple_conseq (triple_assign 13 _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst st
    refine ⟨0, ev_const (by omega), rfl, le_rfl, Function.update st0.regs 13 0, rfl, by simp,
      ?_, ?_, ?_⟩
    · rw [Function.update_of_ne h13, hx]; simp [Nat.mod_one]
    · rw [Function.update_of_ne (by decide), hP]
      congr 1; apply propext; simp [Nat.mod_one]
    · intro r _ hr _; rw [Function.update_of_ne hr]
  refine triple_conseq (triple_seq hinit hloop) (fun _ h => h)
    (fun o st ⟨ho, _, R, hst, _, hRx, hR19, hfr⟩ => ⟨ho, R, hst, ?_, ?_, hfr⟩) ?_
  · rw [hRx, Nat.sub_zero, Nat.mod_eq_of_lt hdl]
  · rw [hR19, Nat.sub_zero, Nat.mod_eq_of_lt hdl]
  · simp only [Expr.size]; omega

end Acc

/-! ### One query and all queries -/

/-- `depth[x] − depth[l]` (relative depths at `2n + v`; `x` in register `r`, `l` in register `2`). -/
def dE (r : ℕ) : Expr :=
  .bin .sub (.load (.bin .add OffLCA.two_n (.reg r))) (.load (.bin .add OffLCA.two_n (.reg 2)))

/-- One query from `u, v` in registers `2, 3` (query weight in real register `0`): least common
ancestor, then the two accumulating lifts; the answer bit is left in register `19`. -/
def pmQ : Stmt :=
  .seq (.assign 17 (.reg 2)) (.seq (.assign 18 (.reg 3)) (.seq OffLCA.lcaB
    (.seq (.assign 11 (dE 17)) (.seq (.assign 12 (dE 18)) (.seq (.assign 19 (.const 0))
      (.seq (liftAcc 17 11) (liftAcc 18 12)))))))

/-- One iteration of the query loop. -/
def pmBody : Stmt :=
  .seq (.assign 2 (.load (.bin .add (.reg 4) (.reg 0))))
    (.seq (.assign 3 (.load (.bin .add (.reg 5) (.reg 0))))
      (.seq (.rassign 0 (.load (.bin .add (.reg 1) (.reg 0))))
        (.seq pmQ
          (.seq (.store (.bin .add (.reg 6) (.reg 0)) (.reg 19))
            (.assign 0 (.bin .add (.reg 0) (.const 1)))))))

/-- All queries. -/
def pmLoop : Stmt := .loop (.bin .lt (.reg 0) (.reg 7)) pmBody

/-- The whole filter: the lifting table, the segment tables, all queries. -/
def pmAll : Stmt := .seq OffLCA.build (.seq tbuild (.seq (.assign 0 (.const 0)) pmLoop))

section Query

variable {n : ℕ} {T : RootedTree (Fin n)} {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma AccCtx.regs {RL : Fin n → Bool} {W : Fin n → ℝ} {we : ℝ} {UPB UBB MNB Lg : ℕ} {st : State}
    (C : AccCtx (T := T) RL W we UPB UBB MNB Lg st) (R : ℕ → ℕ) (h1 : R 1 = n) (h8 : R 8 = UPB)
    (h9 : R 9 = Lg) (h14 : R 14 = UBB) (h15 : R 15 = MNB) :
    AccCtx (T := T) RL W we UPB UBB MNB Lg { st with regs := R } :=
  ⟨h1, h8, h9, h14, h15, C.tab, C.ub, C.mn, C.we0⟩

/-- **One query.** -/
theorem pmQ_triple {RL : Fin n → Bool} {W : Fin n → ℝ} {we : ℝ} {UPB UBB MNB Lg : ℕ}
    (hLg : n ≤ 2 ^ Lg) (hU : 3 * n ≤ UPB) (hwP : UPB + Lg * n < 2 ^ w)
    (hwU : UBB + Lg * n < 2 ^ w) (hwM : MNB + Lg * n < 2 ^ w) (hw3 : 3 < 2 ^ w)
    (hLgw : Lg < 2 ^ w) {st0 : State} (htree : LCA.Tree T st0)
    (C : AccCtx (T := T) RL W we UPB UBB MNB Lg st0) {u v : Fin n}
    (h2 : st0.regs 2 = u) (h3 : st0.regs 3 = v) :
    Triple w p ω (fun st => st = st0) pmQ
      (fun o st => o = .normal ∧ ∃ R : ℕ → ℕ, st = { st0 with regs := R } ∧
        R 19 = ind (∃ g ∈ T.pathEdges u v, Bad RL W we g) ∧
        ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → r ≠ 18 → r ≠ 19 →
          R r = st0.regs r)
      (240 * Lg + 200) := by
  have htree' := htree
  obtain ⟨hr1, hpar, hdep⟩ := htree
  have hw1 : 1 < 2 ^ w := by omega
  set l := T.lca u v with hl
  obtain ⟨hul, hvl, -⟩ := T.lca_spec u v
  have hdlu := Light.anc_depth_le T hul
  have hdlv := Light.anc_depth_le T hvl
  have hrl := LCA.depth_root_le T l
  have hcu := LCA.rd_lt_card T u
  have hcv := LCA.rd_lt_card T v
  simp only [Fintype.card_fin] at hcu hcv
  have mu := hdep u
  have mv := hdep v
  have ml := hdep l
  have hun := u.2
  have hvn := v.2
  have hln := l.2
  -- the state before `lcaB`
  set S0 : State := { st0 with regs := Function.update (Function.update st0.regs 17 u) 18 v }
    with hS0
  have hl0 := OffLCA.lcaB_triple (w := w) (p := p) (ω := ω) (st0 := S0) hLg hU hwP hLgw
    ⟨by simp [hS0, hr1], hpar, hdep⟩ (by simp [hS0, C.r8]) (by simp [hS0, C.r9])
    (OffLCA.tab_regs T C.tab _) (u := u) (v := v) (by simp [hS0, h2]) (by simp [hS0, h3])
  have hrest : ∀ st₁, (∃ R : ℕ → ℕ, st₁ = { S0 with regs := R } ∧ R 2 = (l : ℕ) ∧
      ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 → R r = S0.regs r) →
      Triple w p ω (fun s => s = st₁)
        (.seq (.assign 11 (dE 17)) (.seq (.assign 12 (dE 18)) (.seq (.assign 19 (.const 0))
          (.seq (liftAcc 17 11) (liftAcc 18 12)))))
        (fun o st => o = .normal ∧ ∃ R : ℕ → ℕ, st = { st0 with regs := R } ∧
          R 19 = ind (∃ g ∈ T.pathEdges u v, Bad RL W we g) ∧
          ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → r ≠ 18 → r ≠ 19 →
            R r = st0.regs r)
        (120 * Lg + 80) := by
    rintro st₁ ⟨R1, hst1, hR2, hf1⟩
    have f1 : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → r ≠ 18 →
        R1 r = st0.regs r := fun r a b c d e f g => by
      rw [hf1 r a b c d e, hS0]
      simp [f, g]
    have R17 : R1 17 = u := by
      rw [hf1 17 (by decide) (by decide) (by decide) (by decide) (by decide), hS0]
      simp
    have R18 : R1 18 = v := by
      rw [hf1 18 (by decide) (by decide) (by decide) (by decide) (by decide), hS0]
      simp
    have g1 : st₁.regs 1 = n := by
      rw [hst1]; exact (f1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hr1
    have g2 : st₁.regs 2 = l := by rw [hst1]; exact hR2
    have g17 : st₁.regs 17 = u := by rw [hst1]; exact R17
    have g18 : st₁.regs 18 = v := by rw [hst1]; exact R18
    have gm : st₁.mem = st0.mem := by rw [hst1]
    have hnn : n + n < 2 ^ w := by omega
    have eld : ∀ (st : State) (r : ℕ) (x : Fin n), st.regs 1 = n → st.regs r = x →
        (Expr.load (.bin .add OffLCA.two_n (.reg r))).eval w st = some (st.mem (n + n + x)) :=
      fun st r x h1 hx => ev_load (ev_add (ev_add (ev_reg' h1) (ev_reg' h1) hnn) (ev_reg' hx)
        (by have := x.2; omega))
    set d1 := T.depth u - T.depth l with hd1
    set d2 := T.depth v - T.depth l with hd2
    have hE1 : (dE 17).eval w st₁ = some d1 := by
      unfold dE
      rw [ev_sub (eld st₁ 17 u g1 g17) (eld st₁ 2 l g1 g2) (by rw [gm]; omega), gm]
      congr 1; omega
    -- after `r11 := d1`
    set st₂ : State := { st₁ with regs := Function.update st₁.regs 11 d1 } with hst2
    have hE2 : (dE 18).eval w st₂ = some d2 := by
      unfold dE
      rw [ev_sub (eld st₂ 18 v (by simp [hst2, g1]) (by simp [hst2, g18]))
        (eld st₂ 2 l (by simp [hst2, g1]) (by simp [hst2, g2])) (by simp [hst2, gm]; omega)]
      simp only [hst2, gm]
      congr 1; omega
    -- the state before the lifts
    set S2 : State := { st₁ with regs := Function.update (Function.update
      (Function.update st₁.regs 11 d1) 12 d2) 19 0 } with hS2
    have q : ∀ r, r ≠ 11 → r ≠ 12 → r ≠ 19 → S2.regs r = st₁.regs r := fun r a b c => by
      simp [hS2, a, b, c]
    have C2 : AccCtx (T := T) RL W we UPB UBB MNB Lg S2 := by
      have e : S2 = { st0 with regs := S2.regs } := by
        simp only [hS2, hst1, hS0]
      rw [e]
      refine C.regs _ ?_ ?_ ?_ ?_ ?_
      · rw [q 1 (by decide) (by decide) (by decide), g1]
      · rw [q 8 (by decide) (by decide) (by decide), hst1]
        exact (f1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans C.r8
      · rw [q 9 (by decide) (by decide) (by decide), hst1]
        exact (f1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans C.r9
      · rw [q 14 (by decide) (by decide) (by decide), hst1]
        exact (f1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans C.r14
      · rw [q 15 (by decide) (by decide) (by decide), hst1]
        exact (f1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans C.r15
    have hd1l : d1 < 2 ^ Lg := by omega
    have hd2l : d2 < 2 ^ Lg := by omega
    have hA := liftAcc_triple (w := w) (p := p) (ω := ω) (P := False) hwP hwU hwM hw3 hLgw
      (rx := 17) (rd := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) C2 (x := u) (d := d1)
      (by rw [q 17 (by decide) (by decide) (by decide), g17]) (by simp [hS2]) hd1l (by omega)
      (by simp [hS2, ind])
    have htail : ∀ st₃, (∃ R : ℕ → ℕ, st₃ = { S2 with regs := R } ∧
        R 17 = ((T.parent^[d1] u : Fin n) : ℕ) ∧
        R 19 = ind (False ∨ ∃ i < d1, Bad RL W we (T.parent^[i] u)) ∧
        ∀ r, r ≠ 17 → r ≠ 13 → r ≠ 19 → R r = S2.regs r) →
        Triple w p ω (fun s => s = st₃) (liftAcc 18 12)
          (fun o st => o = .normal ∧ ∃ R : ℕ → ℕ, st = { st0 with regs := R } ∧
            R 19 = ind (∃ g ∈ T.pathEdges u v, Bad RL W we g) ∧
            ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → r ≠ 18 → r ≠ 19 →
              R r = st0.regs r)
          (55 * Lg + 10) := by
      rintro st₃ ⟨Ra, hst3, hRa17, hRa19, hfa⟩
      have C3 : AccCtx (T := T) RL W we UPB UBB MNB Lg st₃ := by
        rw [hst3]
        refine C2.regs _ ?_ ?_ ?_ ?_ ?_
        · exact (hfa 1 (by decide) (by decide) (by decide)).trans C2.r1
        · exact (hfa 8 (by decide) (by decide) (by decide)).trans C2.r8
        · exact (hfa 9 (by decide) (by decide) (by decide)).trans C2.r9
        · exact (hfa 14 (by decide) (by decide) (by decide)).trans C2.r14
        · exact (hfa 15 (by decide) (by decide) (by decide)).trans C2.r15
      have hB := liftAcc_triple (w := w) (p := p) (ω := ω)
        (P := False ∨ ∃ i < d1, Bad RL W we (T.parent^[i] u)) hwP hwU hwM hw3 hLgw
        (rx := 18) (rd := 12) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) C3 (x := v) (d := d2)
        (by rw [hst3]; show Ra 18 = v; rw [hfa 18 (by decide) (by decide) (by decide),
          q 18 (by decide) (by decide) (by decide), g18])
        (by rw [hst3]; show Ra 12 = d2; rw [hfa 12 (by decide) (by decide) (by decide)]
            simp [hS2])
        hd2l (by omega) (by rw [hst3]; exact hRa19)
      refine triple_conseq hB (fun _ h => h) ?_ le_rfl
      rintro o st ⟨ho, Rb, hst, hRb18, hRb19, hfb⟩
      refine ⟨ho, Rb, by rw [hst, hst3, hS2, hst1, hS0], ?_, fun r a b c d e f g h => ?_⟩
      · rw [hRb19]
        congr 1
        apply propext
        rw [Light.path_bad_iff T (Bad RL W we) u v, ← hl]
        simp only [false_or, hd1, hd2]
      · rw [hfb r g e h, hst3]
        show Ra r = _
        rw [hfa r f e h, q r c d h, hst1]
        exact f1 r a b c d e f g
    have hlifts := OffLCA.triple_bind hA htail
    -- the three assignments
    have hall := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 11) (e := dE 17)
      (TreeDP.triple_seq_assign (r := 12) (e := dE 18)
        (TreeDP.triple_seq_assign (r := 19) (e := .const 0) hlifts))
    refine triple_cost_mono (fun s hs => hall s ⟨d1, by rw [hs]; exact hE1, d2,
      by rw [hs]; exact hE2, 0, ev_const (by omega), by rw [hs]⟩) ?_
    simp only [dE, OffLCA.two_n, Expr.size]; omega
  have hall := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 17) (e := .reg 2)
    (TreeDP.triple_seq_assign (r := 18) (e := .reg 3) (OffLCA.triple_bind hl0 hrest))
  refine triple_cost_mono (fun s hs => hall s ⟨u, by rw [hs]; exact ev_reg' h2, v,
    by rw [hs]; exact ev_reg' (by simp [h3]), by rw [hs]⟩) ?_
  simp only [Expr.size]; omega

end Query

section Loop

variable {n : ℕ} {T : RootedTree (Fin n)} {w : ℕ} {p : Program} {ω : ℕ → Bool}

variable (T) in
/-- The query-loop invariant with `k` queries remaining. -/
def PQ (RL : Fin n → Bool) (W : Fin n → ℝ) (UPB Lg UBB MNB AU AV AO q : ℕ) (U V : ℕ → Fin n)
    (WQ : ℕ → ℝ) (k : ℕ) (st : State) : Prop :=
  LCA.Tree T st ∧ Tab T UPB Lg st ∧ UBTab T RL UBB Lg st ∧ MNTab T W MNB Lg st ∧
    st.regs 8 = UPB ∧ st.regs 9 = Lg ∧ st.regs 14 = UBB ∧ st.regs 15 = MNB ∧
    st.regs 0 + k = q ∧ st.regs 4 = AU ∧ st.regs 5 = AV ∧ st.regs 6 = AO ∧ st.regs 7 = q ∧
    (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
    (∀ i < q, st.rmem (n + i) = WQ i) ∧
    ∀ i < st.regs 0, st.mem (AO + i) = ind (∃ g ∈ T.pathEdges (U i) (V i), Bad RL W (WQ i) g)

/-- **One query iteration.** -/
theorem pmBody_triple {RL : Fin n → Bool} {W : Fin n → ℝ} {UPB Lg UBB MNB AU AV AO q : ℕ}
    (hLg : n ≤ 2 ^ Lg) (hU4 : 4 * n ≤ UPB) (hUB : UPB + Lg * n ≤ UBB) (hUA : UBB + Lg * n ≤ AU)
    (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO) (hAOw : AO + q < 2 ^ w)
    (hwM : MNB + Lg * n < 2 ^ w) (hLgw : Lg < 2 ^ w) (hn : 0 < n) (U V : ℕ → Fin n)
    (WQ : ℕ → ℝ) (k : ℕ) :
    Triple w p ω (PQ T RL W UPB Lg UBB MNB AU AV AO q U V WQ (k + 1)) pmBody
      (fun o st => o = .normal ∧ PQ T RL W UPB Lg UBB MNB AU AV AO q U V WQ k st)
      (240 * Lg + 240) := by
  intro st hI
  obtain ⟨htree, htab, hub, hmn, h8, h9, h14, h15, hcnt, h4, h5, h6, h7, hq, hqw, hout⟩ := hI
  have htree' := htree
  obtain ⟨hr1, hpar, hdep⟩ := htree
  set i := q - (k + 1) with hi
  have hr0 : st.regs 0 = i := by omega
  have hiq : i < q := by omega
  have hwP : UPB + Lg * n < 2 ^ w := by omega
  have hwU : UBB + Lg * n < 2 ^ w := by omega
  have hw3 : 3 < 2 ^ w := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have hqU := (hq i hiq).1
  have hqV := (hq i hiq).2
  obtain ⟨S, hS0⟩ : ∃ S : State, S = { st with
      regs := Function.update (Function.update st.regs 2 (U i)) 3 (V i),
      rregs := Function.update st.rregs 0 (WQ i) } := ⟨_, rfl⟩
  have hS : LCA.Tree T S := by rw [hS0]; exact ⟨by simp [hr1], hpar, hdep⟩
  have CS : AccCtx (T := T) RL W (WQ i) UPB UBB MNB Lg S := by
    rw [hS0]
    exact ⟨by simp [hr1], by simp [h8], by simp [h9], by simp [h14], by simp [h15], htab, hub,
      hmn, by simp⟩
  have hl := pmQ_triple (w := w) (p := p) (ω := ω) (st0 := S) hLg (by omega) hwP hwU hwM hw3
    hLgw hS CS (u := U i) (v := V i) (by rw [hS0]; simp) (by rw [hS0]; simp)
  have htail : ∀ st₁, (∃ R : ℕ → ℕ, st₁ = { S with regs := R } ∧
      R 19 = ind (∃ g ∈ T.pathEdges (U i) (V i), Bad RL W (WQ i) g) ∧
      ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → r ≠ 18 → r ≠ 19 →
        R r = S.regs r) →
      Triple w p ω (fun s => s = st₁)
        (.seq (.store (.bin .add (.reg 6) (.reg 0)) (.reg 19))
          (.assign 0 (.bin .add (.reg 0) (.const 1))))
        (fun o s => o = .normal ∧ PQ T RL W UPB Lg UBB MNB AU AV AO q U V WQ k s) 10 := by
    rintro st₁ ⟨R, rfl, hR19, hfr⟩
    subst hS0
    have fr : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → r ≠ 18 → r ≠ 19 →
        R r = st.regs r := fun r a b c d e f g h => by rw [hfr r a b c d e f g h]; simp [a, b]
    have fr' : ∀ r, r ≠ 0 → r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 17 → r ≠ 18 →
        r ≠ 19 → Function.update R 0 (i + 1) r = st.regs r :=
      fun r z a b c d e f g h => by rw [Function.update_of_ne z]; exact fr r a b c d e f g h
    have R6 : R 6 = AO := by
      rw [fr 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), h6]
    have R0 : R 0 = i := by
      rw [fr 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hr0]
    refine triple_conseq (TreeDP.triple_seq_store (a := .bin .add (.reg 6) (.reg 0))
        (e := .reg 19) (triple_assign 0 (.bin .add (.reg 0) (.const 1)) _))
      (fun s hs => ?_) (fun _ _ h => h) (by norm_num [Expr.size])
    subst s
    refine ⟨AO + i, _, ev_add (ev_reg' R6) (ev_reg' R0) (by omega), ev_reg' hR19, i + 1,
      ev_add (ev_reg' R0) (ev_const hw1) (by omega), rfl, ?_⟩
    have hne : ∀ a, a < AO → a ≠ AO + i := fun a ha => by omega
    have hkn : ∀ kk < Lg, kk * n + n ≤ Lg * n := fun kk hkk => by
      have := Nat.mul_le_mul_right n (show kk + 1 ≤ Lg by omega); rw [add_mul, one_mul] at this
      exact this
    refine ⟨⟨?_, fun x => ?_, fun x => ?_⟩, fun kk hkk x => ?_, fun kk hkk x => ?_,
      fun kk hkk x => hmn kk hkk x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_,
      fun j hj => hqw j hj, fun j hj => ?_⟩
    · show Function.update R 0 (i + 1) 1 = n
      rw [fr' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hr1]
    · have := x.2
      show Function.update st.mem (AO + i) _ (n + x) = _
      rw [Function.update_of_ne (hne _ (by omega)), hpar]
    · have := x.2
      show Function.update st.mem (AO + i) _ (n + n + x) + _ = _
      rw [Function.update_of_ne (hne _ (by omega)), hdep]
    · have := x.2
      have := hkn kk hkk
      show Function.update st.mem (AO + i) _ (UPB + kk * n + x) = _
      rw [Function.update_of_ne (hne _ (by omega)), htab kk hkk x]
    · have := x.2
      have := hkn kk hkk
      show Function.update st.mem (AO + i) _ (UBB + kk * n + x) = _
      rw [Function.update_of_ne (hne _ (by omega)), hub kk hkk x]
    · show Function.update R 0 (i + 1) 8 = UPB
      rw [fr' 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h8]
    · show Function.update R 0 (i + 1) 9 = Lg
      rw [fr' 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h9]
    · show Function.update R 0 (i + 1) 14 = UBB
      rw [fr' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h14]
    · show Function.update R 0 (i + 1) 15 = MNB
      rw [fr' 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h15]
    · show Function.update R 0 (i + 1) 0 + k = q
      rw [Function.update_self]; omega
    · show Function.update R 0 (i + 1) 4 = AU
      rw [fr' 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h4]
    · show Function.update R 0 (i + 1) 5 = AV
      rw [fr' 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h5]
    · show Function.update R 0 (i + 1) 6 = AO
      rw [fr' 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h6]
    · show Function.update R 0 (i + 1) 7 = q
      rw [fr' 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), h7]
    · show Function.update st.mem (AO + i) _ (AU + j) = _ ∧
        Function.update st.mem (AO + i) _ (AV + j) = _
      rw [Function.update_of_ne (hne _ (by omega)), Function.update_of_ne (hne _ (by omega))]
      exact hq j hj
    · change j < Function.update R 0 (i + 1) 0 at hj
      rw [Function.update_self] at hj
      show Function.update st.mem (AO + i) _ (AO + j) = _
      by_cases hji : j = i
      · rw [hji, Function.update_self]
      · rw [Function.update_of_ne (by omega), hout j (by omega)]
  have hall := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 2)
    (e := .load (.bin .add (.reg 4) (.reg 0)))
    (TreeDP.triple_seq_assign (r := 3) (e := .load (.bin .add (.reg 5) (.reg 0)))
      (Light.triple_seq_rassign (r := 0) (e := .load (.bin .add (.reg 1) (.reg 0)))
        (OffLCA.triple_bind hl htail)))
  refine (triple_cost_mono hall ?_) st ⟨(U i : ℕ), ?_, (V i : ℕ), ?_, WQ i, ?_, hS0.symm⟩
  · norm_num [Expr.size, RExpr.size]; omega
  · rw [ev_load (ev_add (ev_reg' h4) (ev_reg' hr0) (by omega)), hqU]
  · rw [ev_load (ev_add (ev_reg' (st := { st with regs := Function.update st.regs 2 (U i) })
      (v := AV) (by simp [h5]))
      (ev_reg' (v := i) (by simp [hr0])) (by omega))]
    exact congrArg some hqV
  · rw [rev_load (ev_add (ev_reg' (v := n) (by simp [hr1])) (ev_reg' (v := i) (by simp [hr0]))
      (by omega))]
    exact congrArg some (hqw i hiq)

/-- The query loop has no real stores. -/
lemma build_no_rstore : ¬ OffLCA.build.RStores := by
  simp [OffLCA.build, OffLCA.buildBody, Stmt.RStores]

/-- **The whole filter.** From the tree layout, the flags and weights (`Flags`), registers
`4, …, 9, 14, 15 = AU, AV, AO, q, UPB, Lg, UBB, MNB`, and the queries `(U i, V i)` with weights
`WQ i` at real address `n + i`, `pmAll` writes `[∃ g ∈ pathEdges (U i) (V i), bad g]` at `AO + i`
for every `i < q`, at cost `≤ 127 Lg n + q (240 Lg + 250) + 40`. -/
theorem pmAll_triple {RL : Fin n → Bool} {W : Fin n → ℝ} {UPB Lg UBB MNB AU AV AO q : ℕ}
    (hLg : n ≤ 2 ^ Lg) (hU4 : 4 * n ≤ UPB) (hUB : UPB + Lg * n ≤ UBB) (hUA : UBB + Lg * n ≤ AU)
    (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO) (hAOw : AO + q < 2 ^ w) (hMN : n + q ≤ MNB)
    (hwM : MNB + Lg * n < 2 ^ w) (hLgw : Lg < 2 ^ w) (hn : 0 < n) (U V : ℕ → Fin n)
    (WQ : ℕ → ℝ) :
    Triple w p ω
      (fun st => LCA.Tree T st ∧ Flags RL W st ∧ st.regs 4 = AU ∧ st.regs 5 = AV ∧
        st.regs 6 = AO ∧ st.regs 7 = q ∧ st.regs 8 = UPB ∧ st.regs 9 = Lg ∧
        st.regs 14 = UBB ∧ st.regs 15 = MNB ∧
        (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
        ∀ i < q, st.rmem (n + i) = WQ i)
      pmAll
      (fun o st => o = .normal ∧
        ∀ i < q, st.mem (AO + i) = ind (∃ g ∈ T.pathEdges (U i) (V i), Bad RL W (WQ i) g))
      (127 * (Lg * n) + q * (240 * Lg + 250) + 40) := by
  have hwP : UPB + Lg * n < 2 ^ w := by omega
  have hwU : UBB + Lg * n < 2 ^ w := by omega
  have hw1 : 1 < 2 ^ w := by omega
  intro st0 ⟨⟨hr1, hpar, hdep⟩, hfl, h4, h5, h6, h7, h8, h9, h14, h15, hq, hqw⟩
  have hb := triple_conseq (triple_rmem_frame (OffLCA.build_triple (w := w) (p := p) (ω := ω)
      (T := T) hn (by omega) hwP hr1 h8 h9 hpar) build_no_rstore st0.rmem)
    (fun st (h : st = st0) => ⟨h, by rw [h]⟩) (fun _ _ h => h) le_rfl
  have hb' : Triple w p ω (fun st => st = st0) OffLCA.build
      (fun o st => o = .normal ∧ (st.regs = Function.update st0.regs 10 (Lg * n) ∧
        (∀ a, a < UPB ∨ UPB + Lg * n ≤ a → st.mem a = st0.mem a) ∧ Tab T UPB Lg st ∧
        st.rmem = st0.rmem)) (41 * (Lg * n) + 10) :=
    triple_conseq hb (fun _ h => h)
      (fun o st ⟨⟨ho, hr, hm, ht⟩, hrm⟩ => ⟨ho, hr, hm, ht, hrm⟩) le_rfl
  have hmid : ∀ st₁, (st₁.regs = Function.update st0.regs 10 (Lg * n) ∧
      (∀ a, a < UPB ∨ UPB + Lg * n ≤ a → st₁.mem a = st0.mem a) ∧ Tab T UPB Lg st₁ ∧
      st₁.rmem = st0.rmem) →
      Triple w p ω (fun st => st = st₁) (.seq tbuild (.seq (.assign 0 (.const 0)) pmLoop))
        (fun o st => o = .normal ∧
          ∀ i < q, st.mem (AO + i) = ind (∃ g ∈ T.pathEdges (U i) (V i), Bad RL W (WQ i) g))
        (86 * (Lg * n) + 10 + q * (240 * Lg + 244) + 8 + 1) := by
    rintro st₁ ⟨hregs, hout, htab, hrm⟩
    have rg : ∀ r, r ≠ 10 → st₁.regs r = st0.regs r := fun r a => by
      rw [hregs, Function.update_of_ne a]
    have hfl1 : Flags RL W st₁ := ⟨fun v => by
        have := v.2
        rw [hout _ (Or.inl (by omega))]; exact hfl.1 v,
      fun v => by rw [hrm]; exact hfl.2 v⟩
    have ht := tbuild_triple (w := w) (p := p) (ω := ω) (T := T) (RL := RL) (W := W) hn
      (by omega) hUB (by omega) hwU hwM ((rg 1 (by decide)).trans hr1)
      ((rg 8 (by decide)).trans h8) ((rg 9 (by decide)).trans h9)
      ((rg 14 (by decide)).trans h14) ((rg 15 (by decide)).trans h15) htab hfl1
    have hloop := triple_loop (w := w) (p := p) (ω := ω)
      (I := PQ T RL W UPB Lg UBB MNB AU AV AO q U V WQ) (e := .bin .lt (.reg 0) (.reg 7))
      (body := pmBody) (b := 240 * Lg + 240)
      (fun k st hI => ⟨1, by
        obtain ⟨_, _, _, _, _, _, _, _, hc, _, _, _, h7', _⟩ := hI
        have hlt : st.regs 0 < q := by omega
        rw [ev_lt (ev_reg' rfl) (ev_reg' h7') hw1]; simp [hlt], one_ne_zero⟩)
      (fun st hI => by
        obtain ⟨_, _, _, _, _, _, _, _, hc, _, _, _, h7', _⟩ := hI
        have : st.regs 0 = q := by omega
        rw [ev_lt (ev_reg' rfl) (ev_reg' h7') hw1]; simp [this])
      (pmBody_triple hLg hU4 hUB hUA hAV hAO hAOw hwM hLgw hn U V WQ) q
    have hrest : ∀ st₂, (st₂.regs 10 = Lg * n ∧
        (∀ r, r ≠ 10 → r ≠ 16 → st₂.regs r = st₁.regs r) ∧ st₂.rregs = st₁.rregs ∧
        (∀ a, a < UBB ∨ UBB + Lg * n ≤ a → st₂.mem a = st₁.mem a) ∧
        (∀ a, a < MNB ∨ MNB + Lg * n ≤ a → st₂.rmem a = st₁.rmem a) ∧
        UBTab T RL UBB Lg st₂ ∧ MNTab T W MNB Lg st₂) →
        Triple w p ω (fun st => st = st₂) (.seq (.assign 0 (.const 0)) pmLoop)
          (fun o st => o = .normal ∧
            ∀ i < q, st.mem (AO + i) = ind (∃ g ∈ T.pathEdges (U i) (V i), Bad RL W (WQ i) g))
          (q * (240 * Lg + 244) + 8) := by
      rintro st₂ ⟨_, hr2, _, hm2, hrm2, hub, hmn⟩
      refine triple_conseq (TreeDP.triple_seq_assign hloop) (fun st hst => ?_)
        (fun o st ⟨ho, hP⟩ => ⟨ho, fun i hi => ?_⟩) (by simp only [Expr.size]; ring_nf; omega)
      · subst st
        have rg2 : ∀ r, r ≠ 0 → r ≠ 10 → r ≠ 16 →
            Function.update st₂.regs 0 0 r = st0.regs r := fun r a b c => by
          rw [Function.update_of_ne a, hr2 r b c, rg r b]
        have mem2 : ∀ a, a < UBB ∨ UBB + Lg * n ≤ a → a < UPB ∨ UPB + Lg * n ≤ a →
            st₂.mem a = st0.mem a := fun a h h' => by rw [hm2 a h, hout a h']
        have hkn : ∀ kk < Lg, kk * n + n ≤ Lg * n := fun kk hkk => by
          have := Nat.mul_le_mul_right n (show kk + 1 ≤ Lg by omega)
          rw [add_mul, one_mul] at this
          exact this
        refine ⟨0, ev_const (by omega), ⟨⟨?_, fun x => ?_, fun x => ?_⟩, fun kk hkk x => ?_,
          hub, hmn, ?_, ?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_,
          fun i hi => ?_⟩⟩
        · show Function.update st₂.regs 0 0 1 = n
          rw [rg2 1 (by decide) (by decide) (by decide), hr1]
        · have := x.2
          show st₂.mem (n + x) = _
          rw [mem2 _ (Or.inl (by omega)) (Or.inl (by omega)), hpar]
        · have := x.2
          show st₂.mem (n + n + x) + _ = _
          rw [mem2 _ (Or.inl (by omega)) (Or.inl (by omega)), hdep]
        · have := x.2
          have := hkn kk hkk
          show st₂.mem (UPB + kk * n + x) = _
          rw [hm2 _ (Or.inl (by omega))]; exact htab kk hkk x
        · show Function.update st₂.regs 0 0 8 = UPB
          rw [rg2 8 (by decide) (by decide) (by decide), h8]
        · show Function.update st₂.regs 0 0 9 = Lg
          rw [rg2 9 (by decide) (by decide) (by decide), h9]
        · show Function.update st₂.regs 0 0 14 = UBB
          rw [rg2 14 (by decide) (by decide) (by decide), h14]
        · show Function.update st₂.regs 0 0 15 = MNB
          rw [rg2 15 (by decide) (by decide) (by decide), h15]
        · show Function.update st₂.regs 0 0 4 = AU
          rw [rg2 4 (by decide) (by decide) (by decide), h4]
        · show Function.update st₂.regs 0 0 5 = AV
          rw [rg2 5 (by decide) (by decide) (by decide), h5]
        · show Function.update st₂.regs 0 0 6 = AO
          rw [rg2 6 (by decide) (by decide) (by decide), h6]
        · show Function.update st₂.regs 0 0 7 = q
          rw [rg2 7 (by decide) (by decide) (by decide), h7]
        · show st₂.mem (AU + i) = _ ∧ st₂.mem (AV + i) = _
          rw [mem2 _ (Or.inr (by omega)) (Or.inr (by omega)),
            mem2 _ (Or.inr (by omega)) (Or.inr (by omega))]
          exact hq i hi
        · show st₂.rmem (n + i) = _
          rw [hrm2 _ (Or.inl (by omega)), hrm]; exact hqw i hi
        · simp at hi
      · obtain ⟨_, _, _, _, _, _, _, _, hc, _, _, _, _, _, _, hans⟩ := hP
        exact hans i (by omega)
    exact triple_cost_mono (OffLCA.triple_bind ht hrest) (by omega)
  obtain ⟨m, o, st', c, he, hQ, hc⟩ := OffLCA.triple_bind hb' hmid st0 rfl
  exact ⟨m, o, st', c, he, hQ, by nlinarith⟩

/-- **The `F`-light filter in `O((n + q) Lg)`.** With `F` the forest of flagged parent edges of `T`
in a multigraph `G` on `Fin n` and the queries edges `Q i ∈ X`, `pmAll` writes
`[Q i ∈ lightFor G F X w]` at `AO + i`, at cost `≤ 127 Lg n + q (240 Lg + 250) + 40`. -/
theorem pmAll_lightFor {E : Type*} [Fintype E] [DecidableEq E] {G : Multigraph (Fin n) E}
    {pe : Fin n → E} {RL : Fin n → Bool}
    (hpe : Light.ParentEdges T G pe (fun v => RL v = true)) (X : Finset E) (wt : E → ℝ)
    {UPB Lg UBB MNB AU AV AO q : ℕ}
    (hLg : n ≤ 2 ^ Lg) (hU4 : 4 * n ≤ UPB) (hUB : UPB + Lg * n ≤ UBB) (hUA : UBB + Lg * n ≤ AU)
    (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO) (hAOw : AO + q < 2 ^ w) (hMN : n + q ≤ MNB)
    (hwM : MNB + Lg * n < 2 ^ w) (hLgw : Lg < 2 ^ w) (hn : 0 < n) (Q : ℕ → E)
    (hQX : ∀ i < q, Q i ∈ X) :
    Triple w p ω
      (fun st => LCA.Tree T st ∧ Flags RL (fun v => wt (pe v)) st ∧ st.regs 4 = AU ∧
        st.regs 5 = AV ∧ st.regs 6 = AO ∧ st.regs 7 = q ∧ st.regs 8 = UPB ∧ st.regs 9 = Lg ∧
        st.regs 14 = UBB ∧ st.regs 15 = MNB ∧
        (∀ i < q, st.mem (AU + i) = (G.ends (Q i)).1 ∧ st.mem (AV + i) = (G.ends (Q i)).2) ∧
        ∀ i < q, st.rmem (n + i) = wt (Q i))
      pmAll
      (fun o st => o = .normal ∧
        ∀ i < q, st.mem (AO + i) =
          ind (Q i ∈ lightFor G (Light.forestOf T pe fun v => RL v = true) X wt))
      (127 * (Lg * n) + q * (240 * Lg + 250) + 40) := by
  refine triple_conseq (pmAll_triple (W := fun v => wt (pe v)) hLg hU4 hUB hUA hAV hAO hAOw hMN
    hwM hLgw hn (fun i => (G.ends (Q i)).1) (fun i => (G.ends (Q i)).2) (fun i => wt (Q i)))
    (fun _ h => h) (fun o st ⟨ho, hout⟩ => ⟨ho, fun i hi => ?_⟩) le_rfl
  rw [hout i hi]
  congr 1
  apply propext
  rw [Light.light_iff hpe X wt (Q i)]
  simp only [Bad, hQX i hi, true_and]

/-- **`O((n + q) log n)`.** With `Lg = ⌊log₂ n⌋ + 1`. -/
theorem pmAll_lightFor_log {E : Type*} [Fintype E] [DecidableEq E] {G : Multigraph (Fin n) E}
    {pe : Fin n → E} {RL : Fin n → Bool}
    (hpe : Light.ParentEdges T G pe (fun v => RL v = true)) (X : Finset E) (wt : E → ℝ)
    {UPB UBB MNB AU AV AO q : ℕ} (hU4 : 4 * n ≤ UPB)
    (hUB : UPB + (Nat.log 2 n + 1) * n ≤ UBB) (hUA : UBB + (Nat.log 2 n + 1) * n ≤ AU)
    (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO) (hAOw : AO + q < 2 ^ w) (hMN : n + q ≤ MNB)
    (hwM : MNB + (Nat.log 2 n + 1) * n < 2 ^ w) (hLgw : Nat.log 2 n + 1 < 2 ^ w) (hn : 0 < n)
    (Q : ℕ → E) (hQX : ∀ i < q, Q i ∈ X) :
    Triple w p ω
      (fun st => LCA.Tree T st ∧ Flags RL (fun v => wt (pe v)) st ∧ st.regs 4 = AU ∧
        st.regs 5 = AV ∧ st.regs 6 = AO ∧ st.regs 7 = q ∧ st.regs 8 = UPB ∧
        st.regs 9 = Nat.log 2 n + 1 ∧ st.regs 14 = UBB ∧ st.regs 15 = MNB ∧
        (∀ i < q, st.mem (AU + i) = (G.ends (Q i)).1 ∧ st.mem (AV + i) = (G.ends (Q i)).2) ∧
        ∀ i < q, st.rmem (n + i) = wt (Q i))
      pmAll
      (fun o st => o = .normal ∧
        ∀ i < q, st.mem (AO + i) =
          ind (Q i ∈ lightFor G (Light.forestOf T pe fun v => RL v = true) X wt))
      (127 * ((Nat.log 2 n + 1) * n) + q * (240 * (Nat.log 2 n + 1) + 250) + 40) :=
  pmAll_lightFor hpe X wt (Nat.lt_pow_succ_log_self (by norm_num) n).le hU4 hUB hUA hAV hAO hAOw
    hMN hwM hLgw hn Q hQX

end Loop

end

end ExactMinCut.Model.Programs.PathMin

/-! ### The KKT verification pipeline with the `O((n + m) log n)` filter -/

namespace ExactMinCut.Model.Programs.KKTV

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset

/-- Set the registers of `PathMin.pmAll` (tables at `4n` and `4n + Lg n`, `Lg` from register `28`,
segment minima at real address `n + m`) and run it. -/
def lightPartFast : Stmt :=
  .seq (.assign 1 (.reg 20)) (.seq (.assign 4 (.reg 22)) (.seq (.assign 5 (.reg 23))
    (.seq (.assign 6 (.reg 27)) (.seq (.assign 7 (.reg 21))
      (.seq (.assign 8 (.bin .mul (.const 4) (.reg 20))) (.seq (.assign 9 (.reg 28))
        (.seq (.assign 14 (.bin .add (.reg 8) (.bin .mul (.reg 28) (.reg 20))))
          (.seq (.assign 15 (.bin .add (.reg 20) (.reg 21))) PathMin.pmAll))))))))

/-- **The KKT verification pipeline in `O((n + m) log n)`.** -/
def kktVerifyFast : Stmt :=
  .seq (.assign 9 (.const 0))
    (.seq RootF.rootForest
      (.seq (.assign 30 (.const 0))
        (.seq loopA
          (.seq (.assign 30 (.const 0))
            (.seq loopB lightPartFast)))))

section MainFast

variable {w₀ w n m mF B Z : ℕ} {p : Program} {ω : ℕ → Bool} {G : Multigraph (Fin n) (Fin m)}
  {GF : Multigraph (Fin n) (Fin mF)} {ι : Fin mF → Fin m}

/-- **The KKT verification pipeline with binary lifting (correctness and cost).** The same input
as `kktVerify_triple` plus `Lg` in register `28` (`n ≤ 2^Lg`) and room `4n + 2 Lg n ≤ Z` for the
tables. `kktVerifyFast` writes `[i ∈ lightFor G (image ι univ) univ wt]` at `Z + 2m + i` for every
edge `i` of `G`, at cost `≤ 809 n + 640 m_F + 127 Lg n + m (240 Lg + 250) + 200`. -/
theorem kktVerifyFast_triple (wt : Fin m → ℝ) (hle : w₀ ≤ w) (hn : 0 < n) (hmF : 0 < mF)
    {Lg : ℕ} (hLg : n ≤ 2 ^ Lg) (hZL : 4 * n + 2 * (Lg * n) ≤ Z) (hLgw : Lg < 2 ^ w)
    (hF : GF.IsForest univ) (hι : ∀ j, G.ends (ι j) = GF.ends j) (hBm : 2 * mF + 4 * n ≤ B)
    (hW0 : B + 3 * n + 2 * mF + 2 < 2 ^ w₀) (hZ : 2 ^ w₀ ≤ Z)
    (hZw : Z + 3 * m + mF + 3 * n + 2 < 2 ^ w) :
    Triple w p ω (fun st => KIn n m mF B Z G GF ι wt st ∧ st.regs 28 = Lg) kktVerifyFast
      (fun o st => o = .normal ∧ ∀ i : Fin m,
        st.mem (Z + 2 * m + i) = Light.ind (i ∈ lightFor G (univ.image ι) univ wt))
      (809 * n + 640 * mF + 127 * (Lg * n) + m * (240 * Lg + 250) + 200) := by
  classical
  have h2w : 0 < 2 ^ w := by positivity
  have hn1 : 1 < 2 ^ w := by omega
  set Y := Z + 3 * m + mF with hY
  set Q : Outcome → State → Prop := fun o st => o = .normal ∧ ∀ i : Fin m,
    st.mem (Z + 2 * m + i) = Light.ind (i ∈ lightFor G (univ.image ι) univ wt) with hQ
  refine Boruvka.lift fun st0 hin => ?_
  obtain ⟨⟨h0, h1, h2, h20, h21, h22, h23, h24, h25, h26, h27, hE, hq, hidx, hwt⟩, h28⟩ := hin
  set S0 : State := { st0 with regs := Function.update st0.regs 9 0 } with hS0
  have t1 : Triple w p ω (· = st0) (.assign 9 (.const 0)) (fun o x => o = .normal ∧ x = S0) 2 :=
    CCLin.T_assign (by simp [Expr.eval, h2w])
  have t2 := rootForest_frame (p := p) (ω := ω) hle hn hF hBm hW0 S0
  have t2' : Triple w p ω (· = S0) RootF.rootForest
      (fun o st => o = .normal ∧ RootF.RootPost n mF GF st ∧
        (∀ x, 2 ^ w₀ ≤ x → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        ∀ r, 18 ≤ r → st.regs r = S0.regs r) (600 * n + 640 * mF + 60) :=
    triple_conseq t2 (fun st hst => ⟨hst, by simp [hS0, h0], by simp [hS0, h1], by simp [hS0, h2],
      by simpa [hS0] using hE, by simp [hS0]⟩) (fun _ _ h => h) le_rfl
  -- everything after the rooting
  have hrest2 : Triple w p ω (fun st => RootF.RootPost n mF GF st ∧
        (∀ x, 2 ^ w₀ ≤ x → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        ∀ r, 18 ≤ r → st.regs r = S0.regs r)
      (.seq (.assign 30 (.const 0)) (.seq loopA (.seq (.assign 30 (.const 0))
        (.seq loopB lightPartFast))))
      Q (209 * n + 127 * (Lg * n) + m * (240 * Lg + 250) + 130) := by
    refine Boruvka.lift fun S1 ⟨hRP, hhi, hrm, hrg⟩ => ?_
    obtain ⟨-, T, hroot, hpd, hedge, huniq⟩ := hRP
    have hrootF : T.root = ⟨0, hn⟩ := Fin.ext hroot
    have g : ∀ r, 18 ≤ r → r ≠ 9 → S1.regs r = st0.regs r := fun r hr h9 => by
      rw [hrg r hr]; simp [hS0, Function.update_of_ne h9]
    have mhi : ∀ x, 2 ^ w₀ ≤ x → S1.mem x = st0.mem x := fun x hx => by
      rw [hhi x hx]
    have rS1 : S1.rmem = st0.rmem := by rw [hrm]
    set S2 : State := { S1 with regs := Function.update S1.regs 30 0 } with hS2
    have t3 : Triple w p ω (· = S1) (.assign 30 (.const 0)) (fun o x => o = .normal ∧ x = S2) 2 :=
      CCLin.T_assign (by simp [Expr.eval, h2w])
    have hR20 : S1.regs 20 = n := by rw [g 20 (by norm_num) (by norm_num)]; exact h20
    have hR24 : S1.regs 24 = 2 * mF := by rw [g 24 (by norm_num) (by norm_num)]; exact h24
    have hR25 : S1.regs 25 = Y := by rw [g 25 (by norm_num) (by norm_num)]; exact h25
    have hR26 : S1.regs 26 = Z + 3 * m := by rw [g 26 (by norm_num) (by norm_num)]; exact h26
    have hPY : 2 * mF + 4 * n ≤ Y := by omega
    have hYw : Y + 3 * n + 2 < 2 ^ w := by omega
    have hfl : ∀ v < n, S1.mem (2 * mF + 2 * n + v) = 1 →
        Z + 3 * m + S1.mem (2 * mF + 3 * n + v) < Y ∧
          n + S1.mem (Z + 3 * m + S1.mem (2 * mF + 3 * n + v)) < 2 ^ w := by
      intro v hv hf
      have e1 : 2 * mF + 2 * n + v = 2 * mF + n + n + (⟨v, hv⟩ : Fin n) := by simp; ring
      have e2 : 2 * mF + 3 * n + v = 2 * mF + n + n + n + (⟨v, hv⟩ : Fin n) := by simp; ring
      rw [e1] at hf
      obtain ⟨-, hpm, -⟩ := hedge ⟨v, hv⟩ hf
      rw [e2]
      refine ⟨by omega, ?_⟩
      rw [mhi _ (by omega), (hidx ⟨_, hpm⟩)]
      have := (ι ⟨_, hpm⟩).2
      omega
    have hdep : ∀ v < n, S1.mem (2 * mF + n + v) - S1.mem (2 * mF + n) < 2 ^ w := by
      intro v hv
      have a1 := (hpd ⟨v, hv⟩).2.1
      have a0 := (hpd ⟨0, hn⟩).2.1
      simp only [add_zero] at a0
      rw [a1, a0, ← hrootF]
      have := LCA.rd_lt_card T ⟨v, hv⟩
      simp only [Fintype.card_fin] at this
      omega
    have tA := loopA_triple (w := w) (p := p) (ω := ω) (R := S1.regs) (M0 := S1.mem)
      (RM := S1.rmem) hR20 hR24 hR25 hR26 hPY hYw hfl hdep hn1
    have hJA0 : JA n (2 * mF) Y (Z + 3 * m) S1.regs S1.mem S1.rmem 0 0 S2 :=
      ⟨by simp [hS2], fun r h1 _ _ _ => by simp [hS2, Function.update_of_ne h1],
        fun x _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero _),
        fun v hv => absurd hv (Nat.not_lt_zero _), fun x _ => rfl⟩
    -- after loop A
    have hrest3 : Triple w p ω (JA n (2 * mF) Y (Z + 3 * m) S1.regs S1.mem S1.rmem n n)
        (.seq (.assign 30 (.const 0)) (.seq loopB lightPartFast)) Q
        (84 * n + 127 * (Lg * n) + m * (240 * Lg + 250) + 110) := by
      refine Boruvka.lift fun S3 hJ3 => ?_
      obtain ⟨-, hRA, hmA, hdA, hrmA, hhiA⟩ := hJ3
      set S4 : State := { S3 with regs := Function.update S3.regs 30 0 } with hS4
      have t5 : Triple w p ω (· = S3) (.assign 30 (.const 0)) (fun o x => o = .normal ∧ x = S4)
          2 := CCLin.T_assign (by simp [Expr.eval, h2w])
      have gA : ∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → 18 ≤ r → r ≠ 9 →
          S3.regs r = st0.regs r := fun r a b c d e f => by rw [hRA r a b c d]; exact g r e f
      have hR20B : S3.regs 20 = n := by
        rw [gA 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)]; exact h20
      have hR25B : S3.regs 25 = Y := by
        rw [gA 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)]; exact h25
      have tB := loopB_triple (w := w) (p := p) (ω := ω) (R := S3.regs) (M1 := S3.mem)
        (RM1 := S3.rmem) hR20B hR25B (by omega) hYw hn1
      have hJB0 : JB n Y S3.regs S3.mem S3.rmem 0 S4 :=
        ⟨by simp [hS4], fun r h1 _ _ _ => by simp [hS4, Function.update_of_ne h1],
          fun x _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero _), rfl⟩
      have hrest5 : Triple w p ω (JB n Y S3.regs S3.mem S3.rmem n) lightPartFast Q
          (127 * (Lg * n) + m * (240 * Lg + 250) + 90) := by
        refine Boruvka.lift fun S5 hJ5 => ?_
        obtain ⟨-, hRB, hmB, hdB, hrmB⟩ := hJ5
        -- the forest in `G`
        obtain ⟨pe, hpe, hfo, hpeq⟩ := RootF.forestOf_univ hmF T
          (fun v : Fin n => S1.mem (2 * mF + n + n + v))
          (fun v : Fin n => S1.mem (2 * mF + n + n + n + v))
          hedge huniq
        let RL : Fin n → Bool := fun v => decide (S1.mem (2 * mF + n + n + v) = 1)
        have hRL : (fun v : Fin n => RL v = true) =
            (fun v : Fin n => S1.mem (2 * mF + n + n + v) = 1) := by
          funext v; simp [RL]
        obtain ⟨hpeG, hfoG⟩ := forest_in_G hι hpe hfo
        rw [← hRL] at hpeG hfoG
        let W : Fin n → ℝ := fun v => S5.rmem v
        let U : ℕ → Fin n := fun i => if h : i < m then (G.ends ⟨i, h⟩).1 else T.root
        let V : ℕ → Fin n := fun i => if h : i < m then (G.ends ⟨i, h⟩).2 else T.root
        let WQ : ℕ → ℝ := fun i => if h : i < m then wt ⟨i, h⟩ else 0
        -- memory of `S5` in terms of `S1`
        have mem5lo : ∀ x, 4 * n ≤ x → x < Y → S5.mem x = S1.mem x := fun x h1 h2 => by
          rw [hmB x (Or.inr h1), hmA x (Or.inl h2)]
        have mem5Z : ∀ x, Z ≤ x → x < Y → S5.mem x = st0.mem x := fun x h1 h2 => by
          rw [mem5lo x (by omega) h2, mhi x (by omega)]
        have rmem5 : ∀ x, n ≤ x → S5.rmem x = st0.rmem x := fun x hx => by
          rw [hrmB, hhiA x hx, rS1]
        have hW : ∀ v, RL v = true → W v = wt (ι (pe v)) := by
          intro v hv
          have hv1 : S1.mem (2 * mF + n + n + v) = 1 := by simpa [RL] using hv
          have hv1' : S1.mem (2 * mF + 2 * n + v) = 1 := by
            rw [show 2 * mF + 2 * n + v = 2 * mF + n + n + v by ring]; exact hv1
          show S5.rmem v = _
          rw [hrmB, hrmA v v.2 hv1', rS1]
          have hp := hpeq v hv1
          have e3 : 2 * mF + 3 * n + v = 2 * mF + n + n + n + v := by ring
          rw [e3, ← hp, mhi _ (by omega), hidx (pe v), hwt]
        have hl := PathMin.pmAll_triple (w := w) (p := p) (ω := ω) (T := T) (RL := RL) (W := W)
          (UPB := 4 * n) (Lg := Lg) (UBB := 4 * n + Lg * n) (MNB := n + m) (AU := Z)
          (AV := Z + m) (AO := Z + 2 * m) (q := m) hLg le_rfl le_rfl (by omega) le_rfl
          (by omega) (by omega) le_rfl (by omega) hLgw hn U V WQ
        have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 1) (e := .reg 20)
          (TreeDP.triple_seq_assign (r := 4) (e := .reg 22)
            (TreeDP.triple_seq_assign (r := 5) (e := .reg 23)
              (TreeDP.triple_seq_assign (r := 6) (e := .reg 27)
                (TreeDP.triple_seq_assign (r := 7) (e := .reg 21)
                  (TreeDP.triple_seq_assign (r := 8) (e := .bin .mul (.const 4) (.reg 20))
                    (TreeDP.triple_seq_assign (r := 9) (e := .reg 28)
                      (TreeDP.triple_seq_assign (r := 14)
                        (e := .bin .add (.reg 8) (.bin .mul (.reg 28) (.reg 20)))
                        (TreeDP.triple_seq_assign (r := 15) (e := .bin .add (.reg 20) (.reg 21))
                          hl))))))))
        refine triple_conseq hb ?_ ?_ ?_
        · rintro st rfl
          have gB : ∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → 18 ≤ r → r ≠ 9 →
              st.regs r = st0.regs r := fun r a b c d e f => by rw [hRB r a b c d]; exact gA r a b c d e f
          have r20 := gB 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          have r21 := gB 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          have r22 := gB 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          have r23 := gB 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          have r27 := gB 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          have r28 := gB 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          have hw4 : 4 < 2 ^ w := by omega
          have hw4n : 4 * n < 2 ^ w := by omega
          have hwLn : Lg * n < 2 ^ w := by omega
          have hwULn : 4 * n + Lg * n < 2 ^ w := by omega
          have hwnm : n + m < 2 ^ w := by omega
          refine ⟨n, by simp [Expr.eval, r20, h20], Z, by simp [Expr.eval, r22, h22],
            Z + m, by simp [Expr.eval, r23, h23], Z + 2 * m, by simp [Expr.eval, r27, h27],
            m, by simp [Expr.eval, r21, h21], 4 * n,
            by simp [Expr.eval, BinOp.eval, r20, h20, hw4, hw4n], Lg,
            by simp [Expr.eval, r28, h28], 4 * n + Lg * n,
            by simp [Expr.eval, BinOp.eval, r20, h20, r28, h28, hwLn, hwULn], n + m,
            by simp [Expr.eval, BinOp.eval, r20, h20, r21, h21, hwnm], ?_⟩
          refine ⟨⟨by simp, fun v => ?_, fun v => ?_⟩, ⟨fun v => ?_, fun v => rfl⟩, by simp,
            by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun i hi => ?_,
            fun i hi => ?_⟩
          · show st.mem (n + v) = T.parent v
            rw [(hdB v v.2).1, (hdA v v.2).1]
            exact (hpd v).1
          · show st.mem (n + n + v) + T.depth T.root = T.depth v
            rw [(hdB v v.2).2.1, (hdA v v.2).2.1, (hpd v).2.1]
            have a0 := (hpd ⟨0, hn⟩).2.1
            simp only [add_zero] at a0
            rw [a0, ← hrootF]
            have := LCA.depth_root_le T v
            omega
          · show st.mem (n + n + n + v) = if RL v then 1 else 0
            rw [show n + n + n + (v : ℕ) = n + 2 * n + v by ring, (hdB v v.2).2.2,
              (hdA v v.2).2.2, show 2 * mF + 2 * n + (v : ℕ) = 2 * mF + n + n + v by ring]
            rcases (hpd v).2.2 with h | h <;> simp [RL, h]
          · have hi' : Z + i < Y := by omega
            have hi'' : Z + m + i < Y := by omega
            show st.mem (Z + i) = U i ∧ st.mem (Z + m + i) = V i
            rw [mem5Z _ (by omega) hi', mem5Z _ (by omega) hi'']
            simp [U, V, hi, (hq ⟨i, hi⟩).1, (hq ⟨i, hi⟩).2]
          · show st.rmem (n + i) = WQ i
            rw [rmem5 _ (by omega)]
            simp [WQ, hi, hwt ⟨i, hi⟩]
        · rintro o st ⟨ho, hout⟩
          refine ⟨ho, fun i => ?_⟩
          rw [hout i i.2]
          have hU : U i = (G.ends i).1 := by simp [U]
          have hV : V i = (G.ends i).2 := by simp [V]
          have hWQ : WQ i = wt i := by simp [WQ]
          rw [hU, hV, hWQ]
          exact light_bit wt hpeG hfoG hW i
        · simp [Expr.size]; ring_nf; omega
      refine triple_cost_mono (CCLin.T_seq t5 (triple_seq
        (triple_conseq tB (fun st hst => hst ▸ hJB0) (fun _ _ h => h) le_rfl) hrest5)) ?_
      ring_nf; omega
    refine triple_cost_mono (CCLin.T_seq t3 (triple_seq
      (triple_conseq tA (fun st hst => hst ▸ hJA0) (fun _ _ h => h) le_rfl) hrest3)) ?_
    ring_nf; omega
  refine triple_cost_mono (CCLin.T_seq t1 (triple_seq t2' hrest2)) ?_
  ring_nf; omega

/-- **`O((n + m) log n)`.** With `Lg = ⌊log₂ n⌋ + 1`. -/
theorem kktVerifyFast_log (wt : Fin m → ℝ) (hle : w₀ ≤ w) (hn : 0 < n) (hmF : 0 < mF)
    (hZL : 4 * n + 2 * ((Nat.log 2 n + 1) * n) ≤ Z) (hLgw : Nat.log 2 n + 1 < 2 ^ w)
    (hF : GF.IsForest univ) (hι : ∀ j, G.ends (ι j) = GF.ends j) (hBm : 2 * mF + 4 * n ≤ B)
    (hW0 : B + 3 * n + 2 * mF + 2 < 2 ^ w₀) (hZ : 2 ^ w₀ ≤ Z)
    (hZw : Z + 3 * m + mF + 3 * n + 2 < 2 ^ w) :
    Triple w p ω (fun st => KIn n m mF B Z G GF ι wt st ∧ st.regs 28 = Nat.log 2 n + 1)
      kktVerifyFast
      (fun o st => o = .normal ∧ ∀ i : Fin m,
        st.mem (Z + 2 * m + i) = Light.ind (i ∈ lightFor G (univ.image ι) univ wt))
      (809 * n + 640 * mF + 127 * ((Nat.log 2 n + 1) * n) +
        m * (240 * (Nat.log 2 n + 1) + 250) + 200) :=
  kktVerifyFast_triple wt hle hn hmF (Nat.lt_pow_succ_log_self (by norm_num) n).le hZL hLgw hF hι
    hBm hW0 hZ hZw

end MainFast

end ExactMinCut.Model.Programs.KKTV

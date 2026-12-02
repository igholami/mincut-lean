import Mathlib
import ExactMinCut.Model.Programs.LCAProgram

/-!
# Verified least common ancestors in `O((n + q) log n)` on the machine (binary lifting)

Paper reference: the least common ancestors used by §5.1/§5.4 (the charge `−2c(a)` at
`lca(u, v)`) and the path queries of §7. `LCAProgram.lean` verifies the naive climbing algorithm,
`O(q·n)`. This file replaces it by **binary lifting**, which answers `q` offline queries in
`O((n + q) log n)` operations. (Tarjan's offline algorithm needs a depth-first-search order and a
union–find whose correctness rests on the "current DFS path" invariant; binary lifting reaches the
same `O((n + q) log n)` bound with a much simpler invariant, so it is the variant implemented here.)

**Input layout** (that of `LCAProgram.Tree`, i.e. what `TreeDP.fwdLoop` writes): a rooted tree `T`
on `Fin n`; register `1` holds `n`; parents at `n + v`; relative depths at `2n + v`. Registers
`8, 9` hold the base `UPB` of the lifting table and the number of levels `Lg` (with `n ≤ 2^Lg`);
the queries `(U i, V i)` are at `AU + i`, `AV + i`, answers go to `AO + i`; registers
`4, 5, 6, 7` hold `AU, AV, AO, q`.

**Algorithm.**
* `build`: one flat loop over `j < Lg·n` writes the table `up[k][v] = parent^(2^k)(v)` at
  `UPB + k n + v`: level `0` copies the parent array, and `up[k][v] = up[k−1][up[k−1][v]]`.
* per query (`lcaB`): `d₁ = depth u − depth v`, `d₂ = depth v − depth u` (truncated); lift `u` by
  the bits of `d₁` and `v` by the bits of `d₂` (`lift`); then for `k = Lg − 1, …, 0` jump both by
  `2^k` while the jumped vertices differ (`meetB`); finally return the common parent (`finB`).

**Results.**
* `tabv_rec`: the table recurrence; `lift_bit1`, `lift_bit0`: one bit of the lifting.
* `lift_triple`: lifting by the bits of `d` gives `parent^d x` (cost `≤ 30 Lg + 10`).
* `meetB_triple`, `finB_triple`: the descending jumps stop just below the meeting point.
* `lcaB_triple`: one query leaves `lca(u, v)` in register `2` (cost `≤ 120 Lg + 100`), changing
  only registers `2, 3, 11, 12, 13`.
* `build_triple`: the table, cost `≤ 41 Lg n + 10`.
* **`offLCA_triple`**: all `q` queries answered, `mem (AO + i) = lca (U i) (V i)`, cost
  `≤ 41 Lg n + q (120 Lg + 144) + 20`; `offLCA_triple_log`: with `Lg = ⌊log₂ n⌋ + 1`, i.e.
  `O((n + q) log n)`.
-/

namespace ExactMinCut.Model.Programs.OffLCA

open ExactMinCut.Model ExactMinCut.Graph Finset Classical

noncomputable section

/-! ### Evaluation helpers -/

section Ev

variable {w : ℕ}

lemma ev_reg' {st : State} {r v : ℕ} (h : st.regs r = v) : (Expr.reg r).eval w st = some v := by
  rw [← h]; rfl

lemma ev_const {st : State} {c : ℕ} (h : c < 2 ^ w) : (Expr.const c).eval w st = some c := by
  simp [Expr.eval, h]

lemma ev_load {st : State} {a : Expr} {x : ℕ} (ha : a.eval w st = some x) :
    (Expr.load a).eval w st = some (st.mem x) := by
  simp [Expr.eval, ha]

lemma ev_bin {st : State} {op : BinOp} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : op.eval x y < 2 ^ w) :
    (Expr.bin op a b).eval w st = some (op.eval x y) := by
  simp [Expr.eval, ha, hb, h]

lemma ev_add {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : x + y < 2 ^ w) :
    (Expr.bin .add a b).eval w st = some (x + y) := ev_bin ha hb h

lemma ev_sub {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : x < 2 ^ w) :
    (Expr.bin .sub a b).eval w st = some (x - y) := ev_bin ha hb (by simp [BinOp.eval]; omega)

lemma ev_mul {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : x * y < 2 ^ w) :
    (Expr.bin .mul a b).eval w st = some (x * y) := ev_bin ha hb h

lemma ev_mod {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : x < 2 ^ w) :
    (Expr.bin .mod a b).eval w st = some (x % y) :=
  ev_bin ha hb (by simp only [BinOp.eval]; exact lt_of_le_of_lt (Nat.mod_le x y) h)

lemma ev_eq {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (hw : 1 < 2 ^ w) :
    (Expr.bin .eq a b).eval w st = some (if x = y then 1 else 0) :=
  ev_bin ha hb (by simp only [BinOp.eval]; split_ifs <;> omega)

lemma ev_lt {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (hw : 1 < 2 ^ w) :
    (Expr.bin .lt a b).eval w st = some (if x < y then 1 else 0) :=
  ev_bin ha hb (by simp only [BinOp.eval]; split_ifs <;> omega)

/-- The `k`-th bit of a word: `(x >>> k) &&& 1`. -/
lemma ev_bit {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (hw : 1 < 2 ^ w) (hx : x < 2 ^ w) :
    (Expr.bin .and (.bin .shiftRight a b) (.const 1)).eval w st = some ((x >>> y) &&& 1) := by
  have h1 : (Expr.bin .shiftRight a b).eval w st = some (x >>> y) :=
    ev_bin ha hb (by
      simp only [BinOp.eval]
      rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hx)
  exact ev_bin h1 (ev_const hw) (by
    simp only [BinOp.eval]
    rw [Nat.and_one_is_mod]
    have := Nat.mod_lt (x >>> y) (by norm_num : 0 < 2)
    omega)

end Ev

/-! ### Mathematics of binary lifting -/

section Math

variable {V : Type*} (T : RootedTree V)

lemma shr_bit (d k : ℕ) : (d >>> k) &&& 1 = d / 2 ^ k % 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

lemma mod_succ_split (d k : ℕ) : d % 2 ^ (k + 1) = d % 2 ^ k + 2 ^ k * (d / 2 ^ k % 2) := by
  rw [pow_succ, Nat.mod_mul]

/-- A set bit lifts by `2^k`. -/
lemma lift_bit1 {d k : ℕ} (h : (d >>> k) &&& 1 ≠ 0) (x : V) :
    T.parent^[d % 2 ^ (k + 1)] x = T.parent^[2 ^ k] (T.parent^[d % 2 ^ k] x) := by
  rw [shr_bit] at h
  have h1 : d / 2 ^ k % 2 = 1 := Nat.mod_two_ne_zero.mp h
  rw [mod_succ_split, h1, mul_one, ← Function.iterate_add_apply, add_comm]

/-- A clear bit does not lift. -/
lemma lift_bit0 {d k : ℕ} (h : (d >>> k) &&& 1 = 0) (x : V) :
    T.parent^[d % 2 ^ (k + 1)] x = T.parent^[d % 2 ^ k] x := by
  rw [shr_bit] at h
  rw [mod_succ_split, h, mul_zero, add_zero]

/-- Once two climbs meet they stay together, and before the first meeting they differ. -/
lemma meet_iff {a0 b0 : V} {m : ℕ} (hmin : ∀ j < m, T.parent^[j] a0 ≠ T.parent^[j] b0)
    (heq : T.parent^[m] a0 = T.parent^[m] b0) (j : ℕ) :
    T.parent^[j] a0 = T.parent^[j] b0 ↔ m ≤ j := by
  constructor
  · intro h
    by_contra hj
    exact hmin j (by omega) h
  · intro hj
    rw [show j = (j - m) + m by omega, Function.iterate_add_apply, Function.iterate_add_apply,
      heq]

end Math

/-! ### The lifting table -/

section Table

variable {n : ℕ} (T : RootedTree (Fin n))

/-- The table entry at flat index `j = k n + v`: `parent^(2^k)(v)`. -/
def tabv (hn : 0 < n) (j : ℕ) : ℕ :=
  ((T.parent^[2 ^ (j / n)] ⟨j % n, Nat.mod_lt _ hn⟩ : Fin n) : ℕ)

lemma tabv_lt (hn : 0 < n) (j : ℕ) : tabv T hn j < n := by
  unfold tabv; exact Fin.isLt _

lemma tabv_nk (hn : 0 < n) (k x : ℕ) (hx : x < n) :
    tabv T hn (n * k + x) = ((T.parent^[2 ^ k] ⟨x, hx⟩ : Fin n) : ℕ) := by
  have e1 : (n * k + x) % n = x := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have e2 : (n * k + x) / n = k := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hx, add_zero]
  have e3 : (⟨(n * k + x) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨x, hx⟩ := Fin.ext e1
  unfold tabv
  rw [e3, e2]

/-- **The table recurrence.** For `j = k n + v` with `k ≥ 1`,
`up[k][v] = up[k−1][up[k−1][v]]`, written on flat indices. -/
lemma tabv_rec (hn : 0 < n) {j : ℕ} (hj : n ≤ j) :
    tabv T hn (j - n - j % n + tabv T hn (j - n)) = tabv T hn j := by
  have hd := Nat.div_add_mod j n
  have h1 : 1 ≤ j / n := (Nat.one_le_div_iff hn).2 hj
  obtain ⟨k, hk⟩ : ∃ k, j / n = k + 1 := ⟨j / n - 1, by omega⟩
  have hv := Nat.mod_lt j hn
  rw [hk, mul_add, mul_one] at hd
  have e1 : j - n = n * k + j % n := by omega
  have e2 : j - n - j % n = n * k := by omega
  have e3 : tabv T hn j = ((T.parent^[2 ^ (k + 1)] ⟨j % n, hv⟩ : Fin n) : ℕ) := by
    unfold tabv; rw [hk]
  rw [e2, e1, tabv_nk T hn k (j % n) hv, tabv_nk T hn k _ (Fin.isLt _), e3, pow_succ, mul_two,
    Function.iterate_add_apply]

/-- The flat index stays below `j`. -/
lemma idx_lt (hn : 0 < n) {j : ℕ} (hj : n ≤ j) : j - n - j % n + tabv T hn (j - n) < j := by
  have hd := Nat.div_add_mod j n
  have h1 : 1 ≤ j / n := (Nat.one_le_div_iff hn).2 hj
  have h2 : n ≤ n * (j / n) := Nat.le_mul_of_pos_right n h1
  have h3 := tabv_lt T hn (j - n)
  omega

/-- The table in memory: `up[k][v]` at `UPB + k n + v`. -/
def Tab (UPB Lg : ℕ) (st : State) : Prop :=
  ∀ k < Lg, ∀ v : Fin n, st.mem (UPB + k * n + v) = ((T.parent^[2 ^ k] v : Fin n) : ℕ)

lemma tab_regs {UPB Lg : ℕ} {st : State} (h : Tab T UPB Lg st) (R : ℕ → ℕ) :
    Tab T UPB Lg { st with regs := R } := h

end Table

/-! ### The programs -/

/-- `2n` (register `1` holds `n`). -/
def two_n : Expr := .bin .add (.reg 1) (.reg 1)

/-- The table address `UPB + k n + x`, with `k` in register `13` and `x` in register `rx`. -/
def upA (rx : ℕ) : Expr :=
  .bin .add (.bin .add (.reg 8) (.bin .mul (.reg 13) (.reg 1))) (.reg rx)

/-- One lifting step: if bit `k` of `d` (register `rd`) is set, jump `rx` by `2^k`; `k := k+1`. -/
def liftBody (rx rd : ℕ) : Stmt :=
  .seq (.cond (.bin .and (.bin .shiftRight (.reg rd) (.reg 13)) (.const 1))
      (.assign rx (.load (upA rx))) .nop)
    (.assign 13 (.bin .add (.reg 13) (.const 1)))

/-- Lift `rx` by the value of `rd`, bit by bit. -/
def lift (rx rd : ℕ) : Stmt :=
  .seq (.assign 13 (.const 0)) (.loop (.bin .lt (.reg 13) (.reg 9)) (liftBody rx rd))

/-- One descending step: `k := k − 1`; jump both by `2^k` if the jumped vertices differ. -/
def meetBody : Stmt :=
  .seq (.assign 13 (.bin .sub (.reg 13) (.const 1)))
    (.cond (.bin .sub (.const 1) (.bin .eq (.load (upA 2)) (.load (upA 3))))
      (.seq (.assign 2 (.load (upA 2))) (.assign 3 (.load (upA 3)))) .nop)

/-- All descending steps `k = Lg − 1, …, 0`. -/
def meetB : Stmt := .seq (.assign 13 (.reg 9)) (.loop (.reg 13) meetBody)

/-- The answer: `a` if `a = b`, else `parent a`. -/
def finB : Stmt :=
  .cond (.bin .eq (.reg 2) (.reg 3)) .nop (.assign 2 (.load (.bin .add (.reg 1) (.reg 2))))

/-- One query, from `u, v` in registers `2, 3`. -/
def lcaB : Stmt :=
  .seq (.assign 11 (.bin .sub (.load (.bin .add two_n (.reg 2)))
      (.load (.bin .add two_n (.reg 3)))))
    (.seq (.assign 12 (.bin .sub (.load (.bin .add two_n (.reg 3)))
        (.load (.bin .add two_n (.reg 2)))))
      (.seq (lift 2 11) (.seq (lift 3 12) (.seq meetB finB))))

/-- One query iteration: load, answer, store, `i := i + 1`. -/
def qBody : Stmt :=
  .seq (.assign 2 (.load (.bin .add (.reg 4) (.reg 0))))
    (.seq (.assign 3 (.load (.bin .add (.reg 5) (.reg 0))))
      (.seq lcaB
        (.seq (.store (.bin .add (.reg 6) (.reg 0)) (.reg 2))
          (.assign 0 (.bin .add (.reg 0) (.const 1))))))

/-- All queries. -/
def qLoop : Stmt := .loop (.bin .lt (.reg 0) (.reg 7)) qBody

/-- The flat index `UPB + (j − n − j mod n) + up[j − n]` of the recurrence. -/
def buildIdx : Expr :=
  .bin .add (.reg 8) (.bin .add (.bin .sub (.bin .sub (.reg 10) (.reg 1)) (.bin .mod (.reg 10) (.reg 1)))
    (.load (.bin .add (.reg 8) (.bin .sub (.reg 10) (.reg 1)))))

/-- One table entry `j` (register `10`). -/
def buildBody : Stmt :=
  .seq (.cond (.bin .lt (.reg 10) (.reg 1))
      (.store (.bin .add (.reg 8) (.reg 10)) (.load (.bin .add (.reg 1) (.reg 10))))
      (.store (.bin .add (.reg 8) (.reg 10)) (.load buildIdx)))
    (.assign 10 (.bin .add (.reg 10) (.const 1)))

/-- The whole table. -/
def build : Stmt :=
  .seq (.assign 10 (.const 0)) (.loop (.bin .lt (.reg 10) (.bin .mul (.reg 9) (.reg 1))) buildBody)

/-- The whole algorithm. -/
def offLCA : Stmt := .seq build (.seq (.assign 0 (.const 0)) qLoop)

/-! ### Correctness -/

section Prog

variable {n : ℕ} {T : RootedTree (Fin n)} {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Sequencing with an arbitrary intermediate state. -/
theorem triple_bind {P M : State → Prop} {s t : Stmt} {Q : Outcome → State → Prop} {B₁ B₂ : ℕ}
    (h₁ : Triple w p ω P s (fun o st => o = .normal ∧ M st) B₁)
    (h₂ : ∀ st₁, M st₁ → Triple w p ω (fun st => st = st₁) t Q B₂) :
    Triple w p ω P (.seq s t) Q (B₁ + B₂ + 1) :=
  triple_seq h₁ (fun st hM => h₂ st hM st rfl)

/-- Looking up `up[k][v]`. -/
lemma upA_load {UPB Lg k : ℕ} (hw : UPB + Lg * n < 2 ^ w) (hk : k < Lg) {st : State}
    (htab : Tab T UPB Lg st) {rx : ℕ} {v : Fin n} (h8 : st.regs 8 = UPB) (h13 : st.regs 13 = k)
    (h1 : st.regs 1 = n) (hv : st.regs rx = v) :
    (Expr.load (upA rx)).eval w st = some ((T.parent^[2 ^ k] v : Fin n) : ℕ) := by
  have hvn := v.2
  have hkn : k * n + n ≤ Lg * n := by nlinarith
  unfold upA
  rw [ev_load (ev_add (ev_add (ev_reg' h8) (ev_mul (ev_reg' h13) (ev_reg' h1) (by omega))
    (by omega)) (ev_reg' hv) (by omega))]
  exact congrArg some (htab k hk v)

/-- The lifting invariant: counter `k` in register `13`, `rx` lifted by `d mod 2^j`. -/
def LI (T : RootedTree (Fin n)) (st0 : State) (rx : ℕ) (x : Fin n) (d j k : ℕ)
    (st : State) : Prop :=
  ∃ R : ℕ → ℕ, st = { st0 with regs := R } ∧ R 13 = k ∧
    R rx = ((T.parent^[d % 2 ^ j] x : Fin n) : ℕ) ∧ ∀ r, r ≠ rx → r ≠ 13 → R r = st0.regs r

/-- **One lifting step.** -/
theorem liftBody_step {UPB Lg : ℕ} (hw : UPB + Lg * n < 2 ^ w) (hw1 : 1 < 2 ^ w)
    (hLgw : Lg < 2 ^ w) {rx rd : ℕ} (h1 : rx ≠ 1) (h8 : rx ≠ 8) (h13 : rx ≠ 13)
    (hd13 : rd ≠ 13) (hdx : rd ≠ rx) {st0 : State} (hr1 : st0.regs 1 = n)
    (hr8 : st0.regs 8 = UPB) (htab : Tab T UPB Lg st0) {x : Fin n} {d : ℕ}
    (hd : st0.regs rd = d) (hdw : d < 2 ^ w) {kk : ℕ} (hkk : kk < Lg) {R : ℕ → ℕ}
    (hR13 : R 13 = kk) (hRx : R rx = ((T.parent^[d % 2 ^ kk] x : Fin n) : ℕ))
    (hfr : ∀ r, r ≠ rx → r ≠ 13 → R r = st0.regs r) :
    Triple w p ω (fun st => st = { st0 with regs := R }) (liftBody rx rd)
      (fun o st => o = .normal ∧ LI T st0 rx x d (kk + 1) (kk + 1) st) 25 := by
  have hR1 : R 1 = n := (hfr 1 (Ne.symm h1) (by decide)).trans hr1
  have hR8 : R 8 = UPB := (hfr 8 (Ne.symm h8) (by decide)).trans hr8
  have hRd : R rd = d := (hfr rd hdx hd13).trans hd
  have hload := upA_load (w := w) hw hkk (tab_regs T htab R) (st := { st0 with regs := R })
    (rx := rx) (v := T.parent^[d % 2 ^ kk] x) hR8 hR13 hR1 hRx
  have h2 : Triple w p ω (LI T st0 rx x d (kk + 1) kk)
      (.assign 13 (.bin .add (.reg 13) (.const 1)))
      (fun o st => o = .normal ∧ LI T st0 rx x d (kk + 1) (kk + 1) st) 4 := by
    refine triple_conseq (triple_assign 13 _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨R', rfl, a, b, c⟩ := hst
    refine ⟨kk + 1, ev_add (ev_reg' (st := { st0 with regs := R' }) a) (ev_const hw1)
      (by omega), rfl, Function.update R' 13 (kk + 1), rfl, by simp, ?_, ?_⟩
    · rw [Function.update_of_ne h13]; exact b
    · intro r hr hr'; rw [Function.update_of_ne hr']; exact c r hr hr'
  have hc : Triple w p ω (fun st => st = { st0 with regs := R })
      (.cond (.bin .and (.bin .shiftRight (.reg rd) (.reg 13)) (.const 1))
        (.assign rx (.load (upA rx))) .nop)
      (fun o st => o = .normal ∧ LI T st0 rx x d (kk + 1) kk st) 15 := by
    refine triple_conseq (TreeDP.triple_cond_wp
        (triple_assign rx (.load (upA rx))
          (fun o st => o = .normal ∧ LI T st0 rx x d (kk + 1) kk st))
        (triple_nop (fun o st => o = .normal ∧ LI T st0 rx x d (kk + 1) kk st)))
      (fun st hst => ?_) (fun _ _ h => h) (by norm_num [Expr.size, upA])
    subst st
    refine ⟨(d >>> kk) &&& 1, ev_bit (ev_reg' (st := { st0 with regs := R }) hRd)
      (ev_reg' (st := { st0 with regs := R }) hR13) hw1 hdw, fun hb => ?_, fun hb => ?_⟩
    · refine ⟨_, hload, rfl,
        Function.update R rx ((T.parent^[2 ^ kk] (T.parent^[d % 2 ^ kk] x) : Fin n) : ℕ), rfl,
        ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (Ne.symm h13)]; exact hR13
      · rw [Function.update_self, lift_bit1 T hb x]
      · intro r hr hr'; rw [Function.update_of_ne hr]; exact hfr r hr hr'
    · exact ⟨rfl, R, rfl, hR13, by rw [lift_bit0 T hb x]; exact hRx, hfr⟩
  exact triple_cost_mono (triple_seq hc h2) (by norm_num)

/-- **Lifting by the bits of `d`.** From `x` in `rx` and `d < 2^Lg` in `rd`, `lift rx rd` leaves
`parent^d x` in `rx`, changing only registers `rx` and `13`. -/
theorem lift_triple {UPB Lg : ℕ} (hw : UPB + Lg * n < 2 ^ w) (hw1 : 1 < 2 ^ w)
    (hLgw : Lg < 2 ^ w) {rx rd : ℕ} (h1 : rx ≠ 1) (h8 : rx ≠ 8) (h9 : rx ≠ 9) (h13 : rx ≠ 13)
    (hd13 : rd ≠ 13) (hdx : rd ≠ rx) {st0 : State} (hr1 : st0.regs 1 = n)
    (hr8 : st0.regs 8 = UPB) (hr9 : st0.regs 9 = Lg) (htab : Tab T UPB Lg st0) {x : Fin n}
    {d : ℕ} (hx : st0.regs rx = x) (hd : st0.regs rd = d) (hdl : d < 2 ^ Lg) (hdw : d < 2 ^ w) :
    Triple w p ω (fun st => st = st0) (lift rx rd)
      (fun o st => o = .normal ∧ ∃ R : ℕ → ℕ, st = { st0 with regs := R } ∧
        R rx = ((T.parent^[d] x : Fin n) : ℕ) ∧ ∀ r, r ≠ rx → r ≠ 13 → R r = st0.regs r)
      (30 * Lg + 10) := by
  have hR9 : ∀ R : ℕ → ℕ, (∀ r, r ≠ rx → r ≠ 13 → R r = st0.regs r) → R 9 = Lg :=
    fun R hfr => (hfr 9 (Ne.symm h9) (by decide)).trans hr9
  have hloop := triple_loop (w := w) (p := p) (ω := ω)
    (I := fun k st => k ≤ Lg ∧ LI T st0 rx x d (Lg - k) (Lg - k) st)
    (e := .bin .lt (.reg 13) (.reg 9)) (body := liftBody rx rd) (b := 25)
    (fun k st hI => by
      obtain ⟨hk, R, rfl, h13', _, hfr⟩ := hI
      refine ⟨1, ?_, one_ne_zero⟩
      have hlt : Lg - (k + 1) < Lg := by omega
      rw [ev_lt (ev_reg' (st := { st0 with regs := R }) h13')
        (ev_reg' (st := { st0 with regs := R }) (hR9 R hfr)) hw1]
      simp [hlt])
    (fun st hI => by
      obtain ⟨hk, R, rfl, h13', _, hfr⟩ := hI
      rw [ev_lt (ev_reg' (st := { st0 with regs := R }) h13')
        (ev_reg' (st := { st0 with regs := R }) (hR9 R hfr)) hw1]
      simp)
    (fun k st hI => by
      obtain ⟨hk, R, hst, h13', hRx, hfr⟩ := hI
      have hkk : Lg - (k + 1) < Lg := by omega
      obtain ⟨m, o, st', c, he, ⟨ho, hLI⟩, hc⟩ :=
        liftBody_step (p := p) (ω := ω) hw hw1 hLgw h1 h8 h13 hd13 hdx hr1 hr8 htab hd hdw hkk
          h13' hRx hfr st hst
      have e : Lg - (k + 1) + 1 = Lg - k := by omega
      rw [e] at hLI
      exact ⟨m, o, st', c, he, ⟨ho, by omega, hLI⟩, hc⟩)
    Lg
  have hinit : Triple w p ω (fun st => st = st0) (.assign 13 (.const 0))
      (fun o st => o = .normal ∧ (Lg ≤ Lg ∧ LI T st0 rx x d (Lg - Lg) (Lg - Lg) st)) 2 := by
    refine triple_conseq (triple_assign 13 _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst st
    refine ⟨0, ev_const (by omega), rfl, le_rfl, Function.update st0.regs 13 0, rfl, by simp,
      ?_, ?_⟩
    · rw [Function.update_of_ne h13, hx]; simp [Nat.mod_one]
    · intro r _ hr; rw [Function.update_of_ne hr]
  refine triple_conseq (triple_seq hinit hloop) (fun _ h => h)
    (fun o st ⟨ho, _, R, hst, _, hRx, hfr⟩ => ⟨ho, R, hst, ?_, hfr⟩) ?_
  · rw [hRx, Nat.sub_zero, Nat.mod_eq_of_lt hdl]
  · norm_num [Expr.size]; linarith

/-- The meeting invariant with counter `k`: both registers have climbed `t` steps, and either
the starting points already agree, or the meeting point is `≤ 2^k` steps ahead. -/
def MI (T : RootedTree (Fin n)) (st0 : State) (a0 b0 : Fin n) (m k : ℕ) (st : State) : Prop :=
  ∃ R : ℕ → ℕ, st = { st0 with regs := R } ∧ R 13 = k ∧
    (∃ t, R 2 = ((T.parent^[t] a0 : Fin n) : ℕ) ∧ R 3 = ((T.parent^[t] b0 : Fin n) : ℕ) ∧
      ((m = 0 ∧ t = 0) ∨ (t < m ∧ m - 1 - t < 2 ^ k))) ∧
    ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 13 → R r = st0.regs r

/-- **One descending step.** -/
theorem meetBody_step {UPB Lg : ℕ} (hw : UPB + Lg * n < 2 ^ w) (hw1 : 1 < 2 ^ w)
    (hLgw : Lg < 2 ^ w) {st0 : State} (hr1 : st0.regs 1 = n) (hr8 : st0.regs 8 = UPB)
    (htab : Tab T UPB Lg st0) {a0 b0 : Fin n} {m : ℕ}
    (hmin : ∀ j < m, T.parent^[j] a0 ≠ T.parent^[j] b0)
    (heq : T.parent^[m] a0 = T.parent^[m] b0) {k : ℕ} (hk : k + 1 ≤ Lg) :
    Triple w p ω (MI T st0 a0 b0 m (k + 1)) meetBody
      (fun o st => o = .normal ∧ MI T st0 a0 b0 m k st) 50 := by
  intro st hI
  obtain ⟨R, rfl, h13', ⟨t, h2', h3', hC⟩, hfr⟩ := hI
  have hkL : k < Lg := by omega
  have hR1 : R 1 = n := (hfr 1 (by decide) (by decide) (by decide)).trans hr1
  have hR8 : R 8 = UPB := (hfr 8 (by decide) (by decide) (by decide)).trans hr8
  have hiff := meet_iff T hmin heq (2 ^ k + t)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have s8 : ({ st0 with regs := Function.update R 13 k } : State).regs 8 = UPB := by
    simp [hR8]
  have s13 : ({ st0 with regs := Function.update R 13 k } : State).regs 13 = k := by simp
  have s1 : ({ st0 with regs := Function.update R 13 k } : State).regs 1 = n := by
    simp [hR1]
  have s2 : ({ st0 with regs := Function.update R 13 k } : State).regs 2 =
      ((T.parent^[t] a0 : Fin n) : ℕ) := by simp [h2']
  have s3 : ({ st0 with regs := Function.update R 13 k } : State).regs 3 =
      ((T.parent^[t] b0 : Fin n) : ℕ) := by simp [h3']
  have hL2 := upA_load (w := w) hw hkL (tab_regs T htab _) s8 s13 s1 s2
  have hL3 := upA_load (w := w) hw hkL (tab_regs T htab _) s8 s13 s1 s3
  -- after the assignment to register `2`, register `3` is still read correctly
  have hL3' := upA_load (w := w) hw hkL (tab_regs T htab _)
    (st := { st0 with regs := Function.update (Function.update R 13 k) 2
                                ((T.parent^[2 ^ k] (T.parent^[t] a0) : Fin n) : ℕ) })
    (rx := 3) (v := T.parent^[t] b0)
    (by simp [hR8]) (by simp)
    (by simp [hR1]) (by simp [h3'])
  obtain ⟨A, hA⟩ : ∃ A, T.parent^[2 ^ k] (T.parent^[t] a0) = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, T.parent^[2 ^ k] (T.parent^[t] b0) = B := ⟨_, rfl⟩
  have hA' : A = T.parent^[2 ^ k + t] a0 := by rw [← hA, Function.iterate_add_apply]
  have hB' : B = T.parent^[2 ^ k + t] b0 := by rw [← hB, Function.iterate_add_apply]
  rw [hA] at hL2 hL3'
  rw [hB] at hL3 hL3'
  have hcond : Triple w p ω (fun st => st = { st0 with regs := Function.update R 13 k })
      (.cond (.bin .sub (.const 1) (.bin .eq (.load (upA 2)) (.load (upA 3))))
        (.seq (.assign 2 (.load (upA 2))) (.assign 3 (.load (upA 3)))) .nop)
      (fun o st => o = .normal ∧ MI T st0 a0 b0 m k st) 40 := by
    refine triple_conseq (TreeDP.triple_cond_wp (TreeDP.triple_seq_assign
        (triple_assign 3 (.load (upA 3)) (fun o st => o = .normal ∧ MI T st0 a0 b0 m k st)))
        (triple_nop (fun o st => o = .normal ∧ MI T st0 a0 b0 m k st)))
      (fun st hst => ?_) (fun _ _ h => h) (by norm_num [Expr.size, upA])
    subst st
    by_cases hAB : A = B
    · have hv : ((A : ℕ) = (B : ℕ)) := by rw [hAB]
      refine ⟨0, ?_, fun h => absurd rfl h, fun _ => ⟨rfl, Function.update R 13 k, rfl, by simp,
        ⟨t, by simp [h2'], by simp [h3'], ?_⟩, ?_⟩⟩
      · rw [ev_sub (ev_const hw1) (ev_eq hL2 hL3 hw1) hw1]; simp [hv]
      · rcases hC with hC | ⟨htm, hgap⟩
        · exact Or.inl hC
        · right
          refine ⟨htm, ?_⟩
          have : m ≤ 2 ^ k + t := hiff.1 (by rw [← hA', ← hB']; exact hAB)
          omega
      · intro r a b c; rw [Function.update_of_ne c]; exact hfr r a b c
    · have hv : ((A : ℕ) ≠ (B : ℕ)) := fun h => hAB (Fin.ext h)
      refine ⟨1, ?_, fun _ => ?_, fun h => absurd h one_ne_zero⟩
      · rw [ev_sub (ev_const hw1) (ev_eq hL2 hL3 hw1) hw1]; simp [hv]
      · refine ⟨(A : ℕ), hL2, (B : ℕ), hL3', rfl,
          Function.update (Function.update (Function.update R 13 k) 2 A) 3 B, rfl,
          by simp,
          ⟨2 ^ k + t, by simp [hA'], by simp [hB'],
            ?_⟩, ?_⟩
        · have hlt : ¬ m ≤ 2 ^ k + t := fun h => hAB (by rw [hA', hB']; exact hiff.2 h)
          rcases hC with ⟨rfl, rfl⟩ | ⟨htm, hgap⟩
          · omega
          · right; constructor <;> omega
        · intro r a b c
          rw [Function.update_of_ne b, Function.update_of_ne a, Function.update_of_ne c]
          exact hfr r a b c
  have hall : Triple w p ω (fun st => st = { st0 with regs := R }) meetBody
      (fun o st => o = .normal ∧ MI T st0 a0 b0 m k st) 50 := by
    refine triple_conseq (TreeDP.triple_seq_assign hcond) (fun st hst => ?_) (fun _ _ h => h)
      (by norm_num [Expr.size])
    subst st
    refine ⟨k, ?_, rfl⟩
    rw [ev_sub (ev_reg' (st := { st0 with regs := R }) h13') (ev_const hw1) (by omega)]
    simp
  exact hall _ rfl

/-- **The descending phase.** -/
theorem meetB_triple {UPB Lg : ℕ} (hw : UPB + Lg * n < 2 ^ w) (hw1 : 1 < 2 ^ w)
    (hLgw : Lg < 2 ^ w) {st0 : State} (hr1 : st0.regs 1 = n) (hr8 : st0.regs 8 = UPB)
    (hr9 : st0.regs 9 = Lg) (htab : Tab T UPB Lg st0) {a0 b0 : Fin n} {m : ℕ}
    (hmin : ∀ j < m, T.parent^[j] a0 ≠ T.parent^[j] b0)
    (heq : T.parent^[m] a0 = T.parent^[m] b0) (hm : m ≤ 2 ^ Lg)
    (h2 : st0.regs 2 = a0) (h3 : st0.regs 3 = b0) :
    Triple w p ω (fun st => st = st0) meetB
      (fun o st => o = .normal ∧ MI T st0 a0 b0 m 0 st) (60 * Lg + 10) := by
  have hloop := triple_loop (w := w) (p := p) (ω := ω)
    (I := fun k st => k ≤ Lg ∧ MI T st0 a0 b0 m k st) (e := .reg 13) (body := meetBody) (b := 50)
    (fun k st hI => by
      obtain ⟨_, R, rfl, h13', _⟩ := hI
      exact ⟨k + 1, ev_reg' (st := { st0 with regs := R }) h13', by omega⟩)
    (fun st hI => by
      obtain ⟨_, R, rfl, h13', _⟩ := hI
      exact ev_reg' (st := { st0 with regs := R }) h13')
    (fun k st hI => by
      obtain ⟨hk, hM⟩ := hI
      obtain ⟨m', o, st', c, he, ⟨ho, hM'⟩, hc⟩ :=
        meetBody_step (p := p) (ω := ω) hw hw1 hLgw hr1 hr8 htab hmin heq hk st hM
      exact ⟨m', o, st', c, he, ⟨ho, by omega, hM'⟩, hc⟩)
    Lg
  have hinit : Triple w p ω (fun st => st = st0) (.assign 13 (.reg 9))
      (fun o st => o = .normal ∧ (Lg ≤ Lg ∧ MI T st0 a0 b0 m Lg st)) 2 := by
    refine triple_conseq (triple_assign 13 _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst st
    refine ⟨Lg, ev_reg' hr9, rfl, le_rfl, Function.update st0.regs 13 Lg, rfl, by simp,
      ⟨0, by simp [h2], by simp [h3], ?_⟩, ?_⟩
    · by_cases hm0 : m = 0
      · exact Or.inl ⟨hm0, rfl⟩
      · right; omega
    · intro r _ _ hr; rw [Function.update_of_ne hr]
  refine triple_conseq (triple_seq hinit hloop) (fun _ h => h)
    (fun o st ⟨ho, _, hM⟩ => ⟨ho, hM⟩) ?_
  norm_num [Expr.size]; linarith

/-- **The answer.** -/
theorem finB_triple (hw : n + n < 2 ^ w) (hw1 : 1 < 2 ^ w) {st0 : State}
    (hr1 : st0.regs 1 = n)
    (hpar : ∀ v : Fin n, st0.mem (n + v) = T.parent v) {a0 b0 : Fin n} {m t : ℕ}
    (hmin : ∀ j < m, T.parent^[j] a0 ≠ T.parent^[j] b0)
    (heq : T.parent^[m] a0 = T.parent^[m] b0)
    (h2 : st0.regs 2 = ((T.parent^[t] a0 : Fin n) : ℕ))
    (h3 : st0.regs 3 = ((T.parent^[t] b0 : Fin n) : ℕ))
    (hC : (m = 0 ∧ t = 0) ∨ t + 1 = m) :
    Triple w p ω (fun st => st = st0) finB
      (fun o st => o = .normal ∧ ∃ R : ℕ → ℕ, st = { st0 with regs := R } ∧
        R 2 = ((T.parent^[m] a0 : Fin n) : ℕ) ∧ ∀ r, r ≠ 2 → R r = st0.regs r) 10 := by
  refine triple_conseq (TreeDP.triple_cond_wp (triple_nop _) (triple_assign 2
      (.load (.bin .add (.reg 1) (.reg 2))) _)) (fun st hst => ?_) (fun _ _ h => h)
    (by norm_num [Expr.size])
  subst st
  rcases hC with ⟨rfl, rfl⟩ | hmt
  · have hab : a0 = b0 := heq
    refine ⟨1, ?_, fun _ => ⟨rfl, st0.regs, rfl, h2, fun _ _ => rfl⟩,
      fun h => absurd h one_ne_zero⟩
    rw [ev_eq (ev_reg' h2) (ev_reg' h3) hw1]; simp [hab]
  · have hne : T.parent^[t] a0 ≠ T.parent^[t] b0 := hmin t (by omega)
    have hv : ((T.parent^[t] a0 : Fin n) : ℕ) ≠ ((T.parent^[t] b0 : Fin n) : ℕ) :=
      fun h => hne (Fin.ext h)
    have hb := (T.parent^[t] a0).2
    refine ⟨0, ?_, fun h => absurd rfl h, fun _ => ⟨((T.parent^[m] a0 : Fin n) : ℕ), ?_, rfl,
      Function.update st0.regs 2 ((T.parent^[m] a0 : Fin n) : ℕ), rfl, by simp,
      fun r hr => by rw [Function.update_of_ne hr]⟩⟩
    · rw [ev_eq (ev_reg' h2) (ev_reg' h3) hw1]; simp [hv]
    · rw [ev_load (ev_add (ev_reg' hr1) (ev_reg' h2) (by omega)), hpar, ← hmt,
        Function.iterate_succ_apply']

/-- **One query.** From `u, v` in registers `2, 3`, `lcaB` leaves `lca(u, v)` in register `2`,
changing only registers `2, 3, 11, 12, 13`, at cost `≤ 120 Lg + 100`. -/
theorem lcaB_triple {UPB Lg : ℕ} (hLg : n ≤ 2 ^ Lg) (hU : 3 * n ≤ UPB)
    (hw : UPB + Lg * n < 2 ^ w) (hLgw : Lg < 2 ^ w) {st0 : State} (htree : LCA.Tree T st0)
    (hr8 : st0.regs 8 = UPB) (hr9 : st0.regs 9 = Lg) (htab : Tab T UPB Lg st0) {u v : Fin n}
    (h2 : st0.regs 2 = u) (h3 : st0.regs 3 = v) :
    Triple w p ω (fun st => st = st0) lcaB
      (fun o st => o = .normal ∧ ∃ R : ℕ → ℕ, st = { st0 with regs := R } ∧
        R 2 = (T.lca u v : ℕ) ∧
        ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 → R r = st0.regs r)
      (120 * Lg + 100) := by
  obtain ⟨hr1, hpar, hdep⟩ := htree
  have hun := u.2
  have hnn : n + n < 2 ^ w := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have hru := LCA.depth_root_le T u
  have hrv := LCA.depth_root_le T v
  have hcu := LCA.rd_lt_card T u
  have hcv := LCA.rd_lt_card T v
  simp only [Fintype.card_fin] at hcu hcv
  have hdu := hdep u
  have hdv := hdep v
  set a0 := T.parent^[T.depth u - T.depth v] u with ha0
  set b0 := T.parent^[T.depth v - T.depth u] v with hb0
  have hda : T.depth a0 = min (T.depth u) (T.depth v) := by
    rw [ha0, LCA.depth_iterate T (by omega)]; omega
  have hdb : T.depth b0 = min (T.depth u) (T.depth v) := by
    rw [hb0, LCA.depth_iterate T (by omega)]; omega
  have hex : ∃ j, T.parent^[j] a0 = T.parent^[j] b0 := by
    refine ⟨min (T.depth u) (T.depth v) - T.depth T.root, ?_⟩
    have e1 := LCA.iterate_rd T a0
    have e2 := LCA.iterate_rd T b0
    rw [hda] at e1; rw [hdb] at e2
    rw [e1, e2]
  set m := Nat.find hex
  have hmin : ∀ j < m, T.parent^[j] a0 ≠ T.parent^[j] b0 := fun j hj => Nat.find_min hex hj
  have heq : T.parent^[m] a0 = T.parent^[m] b0 := Nat.find_spec hex
  have hlca : T.parent^[m] a0 = T.lca u v := LCA.climb_lca T u v m hmin heq
  have hmle := LCA.meet_le T u v m hmin
  have hm : m ≤ 2 ^ Lg := by omega
  have eld : ∀ (st : State) (r : ℕ) (x : Fin n), st.regs 1 = n → st.regs r = x →
      (Expr.load (.bin .add two_n (.reg r))).eval w st = some (st.mem (n + n + x)) :=
    fun st r x h1 hx => ev_load (ev_add (ev_add (ev_reg' h1) (ev_reg' h1) hnn) (ev_reg' hx)
      (by have := x.2; omega))
  refine triple_cost_mono (B := 14 + (120 * Lg + 58) + 1) (triple_bind (B₁ := 14)
    (B₂ := 120 * Lg + 58)
    (M := fun st => st = { st0 with regs := Function.update st0.regs 11
                                                (T.depth u - T.depth v) }) ?_ (fun st₁ hs₁ => ?_))
    (by omega)
  · refine triple_conseq (triple_assign 11 _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size, two_n])
    subst st
    refine ⟨T.depth u - T.depth v, ?_, rfl, rfl⟩
    rw [ev_sub (eld st0 2 u hr1 h2) (eld st0 3 v hr1 h3) (by omega)]
    congr 1; omega
  · subst st₁
    refine triple_cost_mono (triple_bind (B₁ := 14) (B₂ := 120 * Lg + 43)
      (M := fun st => st = { st0 with regs := Function.update (Function.update st0.regs 11
                                (T.depth u - T.depth v)) 12 (T.depth v - T.depth u) })
      ?_ (fun st₂ hs₂ => ?_)) (by omega)
    · refine triple_conseq (triple_assign 12 _ _) (fun st hst => ?_) (fun _ _ h => h)
        (by simp [Expr.size, two_n])
      subst st
      have e3 := eld { st0 with regs := Function.update st0.regs 11 (T.depth u - T.depth v) } 3 v
        (by simp [hr1]) (by simp [h3])
      have e2 := eld { st0 with regs := Function.update st0.regs 11 (T.depth u - T.depth v) } 2 u
        (by simp [hr1]) (by simp [h2])
      refine ⟨T.depth v - T.depth u, ?_, rfl, rfl⟩
      rw [ev_sub e3 e2 (by dsimp only; omega)]
      dsimp only
      congr 1; omega
    · subst st₂
      refine triple_cost_mono (triple_bind (B₂ := 90 * Lg + 32)
        (lift_triple (w := w) (p := p) (ω := ω) hw hw1 hLgw (rx := 2)
        (rd := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [hr1]) (by simp [hr8])
        (by simp [hr9]) (tab_regs T htab _) (x := u)
        (d := T.depth u - T.depth v)
        (by simp [h2]) (by simp) (by omega)
        (by omega)) (fun st₃ hs₃ => ?_)) (by omega)
      obtain ⟨Ra, rfl, hRa2, hfa⟩ := hs₃
      have fa : ∀ r, r ≠ 2 → r ≠ 13 → r ≠ 11 → r ≠ 12 → Ra r = st0.regs r :=
        fun r a b c d => by rw [hfa r a b]; simp [c, d]
      refine triple_cost_mono (triple_bind (B₂ := 60 * Lg + 21)
        (lift_triple (w := w) (p := p) (ω := ω) hw hw1 hLgw (rx := 3)
        (rd := 12) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ((fa 1 (by decide) (by decide) (by decide) (by decide)).trans hr1)
        ((fa 8 (by decide) (by decide) (by decide) (by decide)).trans hr8)
        ((fa 9 (by decide) (by decide) (by decide) (by decide)).trans hr9)
        (tab_regs T htab _) (x := v) (d := T.depth v - T.depth u)
        ((fa 3 (by decide) (by decide) (by decide) (by decide)).trans h3)
        ((hfa 12 (by decide) (by decide)).trans (by simp))
        (by omega) (by omega)) (fun st₄ hs₄ => ?_)) (by omega)
      obtain ⟨Rb, rfl, hRb3, hfb⟩ := hs₄
      have hRb2 : Rb 2 = (a0 : ℕ) := (hfb 2 (by decide) (by decide)).trans hRa2
      have fb : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 13 → r ≠ 11 → r ≠ 12 → Rb r = st0.regs r :=
        fun r a b c d e => (hfb r b c).trans (fa r a c d e)
      refine triple_cost_mono (triple_bind (B₂ := 10)
        (meetB_triple (w := w) (p := p) (ω := ω) hw hw1 hLgw
        ((fb 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1)
        ((fb 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr8)
        ((fb 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr9)
        (tab_regs T htab _) hmin heq hm hRb2 hRb3) (fun st₅ hs₅ => ?_)) (by omega)
      obtain ⟨Rc, hst5, _, ⟨t, hc2, hc3, hC⟩, hfc⟩ := hs₅
      have hC' : (m = 0 ∧ t = 0) ∨ t + 1 = m := by
        rcases hC with h | ⟨h1, h2⟩
        · exact Or.inl h
        · right; simp only [pow_zero] at h2; omega
      have q1 : st₅.regs 1 = n := by
        rw [hst5]
        show Rc 1 = n
        exact (hfc 1 (by decide) (by decide) (by decide)).trans
          ((fb 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1)
      have qp : ∀ x : Fin n, st₅.mem (n + x) = T.parent x := by rw [hst5]; exact hpar
      have q2 : st₅.regs 2 = ((T.parent^[t] a0 : Fin n) : ℕ) := by rw [hst5]; exact hc2
      have q3 : st₅.regs 3 = ((T.parent^[t] b0 : Fin n) : ℕ) := by rw [hst5]; exact hc3
      refine triple_conseq (finB_triple (w := w) (p := p) (ω := ω) hnn hw1 q1 qp hmin heq q2 q3
        hC') (fun _ h => h) ?_ le_rfl
      rintro o st ⟨ho, Rd, rfl, hRd2, hfd⟩
      subst hst5
      refine ⟨ho, Rd, rfl, by rw [hRd2, hlca], fun r a b c d e => ?_⟩
      exact (hfd r a).trans ((hfc r a b e).trans (fb r a b e c d))

/-- The query-loop invariant with `k` queries remaining. -/
def QI (T : RootedTree (Fin n)) (UPB Lg AU AV AO q : ℕ) (U V : ℕ → Fin n) (k : ℕ)
    (st : State) : Prop :=
  LCA.Tree T st ∧ Tab T UPB Lg st ∧ st.regs 8 = UPB ∧ st.regs 9 = Lg ∧ st.regs 0 + k = q ∧
    st.regs 4 = AU ∧ st.regs 5 = AV ∧ st.regs 6 = AO ∧ st.regs 7 = q ∧
    (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
    ∀ i < st.regs 0, st.mem (AO + i) = T.lca (U i) (V i)

/-- **One query iteration.** -/
theorem qBody_triple {UPB Lg AU AV AO q : ℕ} (hLg : n ≤ 2 ^ Lg) (hU : 3 * n ≤ UPB)
    (hUA : UPB + Lg * n ≤ AU) (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO) (hAOw : AO + q < 2 ^ w)
    (hLgw : Lg < 2 ^ w) (U V : ℕ → Fin n) (k : ℕ) :
    Triple w p ω (QI T UPB Lg AU AV AO q U V (k + 1)) qBody
      (fun o st => o = .normal ∧ QI T UPB Lg AU AV AO q U V k st) (120 * Lg + 140) := by
  intro st hI
  obtain ⟨htree, htab, h8, h9, hcnt, h4, h5, h6, h7, hq, hout⟩ := hI
  obtain ⟨hr1, hpar, hdep⟩ := htree
  set i := q - (k + 1)
  have hr0 : st.regs 0 = i := by omega
  have hiq : i < q := by omega
  have hw : UPB + Lg * n < 2 ^ w := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have hqU := (hq i hiq).1
  have hqV := (hq i hiq).2
  obtain ⟨S, hS0⟩ : ∃ S : State,
      S = { st with regs := Function.update (Function.update st.regs 2 (U i)) 3 (V i) } :=
    ⟨_, rfl⟩
  have hS : LCA.Tree T S := by rw [hS0]; exact ⟨by simp [hr1], hpar, hdep⟩
  have hl := lcaB_triple (w := w) (p := p) (ω := ω) (st0 := S) hLg hU hw hLgw hS
    (by rw [hS0]; simp [h8]) (by rw [hS0]; simp [h9])
    (by rw [hS0]; exact tab_regs T htab _) (u := U i) (v := V i) (by rw [hS0]; simp)
    (by rw [hS0]; simp)
  have htail : ∀ st₁, (∃ R : ℕ → ℕ, st₁ = { S with regs := R } ∧
      R 2 = (T.lca (U i) (V i) : ℕ) ∧ ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 →
        R r = S.regs r) →
      Triple w p ω (fun s => s = st₁)
        (.seq (.store (.bin .add (.reg 6) (.reg 0)) (.reg 2))
          (.assign 0 (.bin .add (.reg 0) (.const 1))))
        (fun o s => o = .normal ∧ QI T UPB Lg AU AV AO q U V k s) 10 := by
    rintro st₁ ⟨R, rfl, hR2, hfr⟩
    subst hS0
    have fr : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 → R r = st.regs r :=
      fun r a b c d e => by rw [hfr r a b c d e]; simp [a, b]
    have R6 : R 6 = AO := by
      rw [fr 6 (by decide) (by decide) (by decide) (by decide) (by decide), h6]
    have R0 : R 0 = i := by
      rw [fr 0 (by decide) (by decide) (by decide) (by decide) (by decide), hr0]
    refine triple_conseq (TreeDP.triple_seq_store (a := .bin .add (.reg 6) (.reg 0))
        (e := .reg 2) (triple_assign 0 (.bin .add (.reg 0) (.const 1)) _))
      (fun s hs => ?_) (fun _ _ h => h) (by norm_num [Expr.size])
    subst s
    refine ⟨AO + i, (T.lca (U i) (V i) : ℕ), ev_add (ev_reg' R6) (ev_reg' R0) (by omega),
      ev_reg' hR2, i + 1, ev_add (ev_reg' R0) (ev_const hw1) (by omega), rfl, ?_⟩
    have hne : ∀ a, a < AO → a ≠ AO + i := fun a ha => by omega
    have fr' : ∀ r, r ≠ 0 → r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 12 → r ≠ 13 →
        Function.update R 0 (i + 1) r = st.regs r :=
      fun r z a b c d e => by rw [Function.update_of_ne z]; exact fr r a b c d e
    refine ⟨⟨?_, fun x => ?_, fun x => ?_⟩, fun kk hkk x => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun j hj => ?_⟩
    · show Function.update R 0 (i + 1) 1 = n
      rw [fr' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr1]
    · have := x.2
      show Function.update st.mem (AO + i) _ (n + x) = _
      rw [Function.update_of_ne (hne _ (by omega)), hpar]
    · have := x.2
      show Function.update st.mem (AO + i) _ (n + n + x) + _ = _
      rw [Function.update_of_ne (hne _ (by omega)), hdep]
    · have := x.2
      have hkn : kk * n + n ≤ Lg * n := by nlinarith
      show Function.update st.mem (AO + i) _ (UPB + kk * n + x) = _
      rw [Function.update_of_ne (hne _ (by omega)), htab kk hkk x]
    · show Function.update R 0 (i + 1) 8 = UPB
      rw [fr' 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h8]
    · show Function.update R 0 (i + 1) 9 = Lg
      rw [fr' 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9]
    · show Function.update R 0 (i + 1) 0 + k = q
      rw [Function.update_self]; omega
    · show Function.update R 0 (i + 1) 4 = AU
      rw [fr' 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4]
    · show Function.update R 0 (i + 1) 5 = AV
      rw [fr' 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5]
    · show Function.update R 0 (i + 1) 6 = AO
      rw [fr' 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6]
    · show Function.update R 0 (i + 1) 7 = q
      rw [fr' 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7]
    · intro j hj
      show Function.update st.mem (AO + i) _ (AU + j) = _ ∧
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
      (triple_bind hl htail))
  refine (triple_cost_mono hall ?_) st ⟨(U i : ℕ), ?_, (V i : ℕ), ?_, hS0.symm⟩
  · norm_num [Expr.size]; linarith
  · rw [ev_load (ev_add (ev_reg' h4) (ev_reg' hr0) (by omega)), hqU]
  · rw [ev_load (ev_add (ev_reg' (st := { st with regs := Function.update st.regs 2 (U i) })
      (v := AV) (by simp [h5]))
      (ev_reg' (v := i) (by simp [hr0])) (by omega))]
    exact congrArg some hqV

/-- The table-building invariant with `k` entries remaining. -/
def BI (T : RootedTree (Fin n)) (hn : 0 < n) (st0 : State) (UPB L k : ℕ) (st : State) : Prop :=
  k ≤ L ∧ st.regs = Function.update st0.regs 10 (L - k) ∧
    (∀ a, a < UPB ∨ UPB + L ≤ a → st.mem a = st0.mem a) ∧
    ∀ j < L - k, st.mem (UPB + j) = tabv T hn j

/-- **One table entry.** -/
theorem buildBody_step (hn : 0 < n) {UPB Lg : ℕ} (hU : 3 * n ≤ UPB)
    (hw : UPB + Lg * n < 2 ^ w) {st0 : State} (hr1 : st0.regs 1 = n) (hr8 : st0.regs 8 = UPB)
    (hpar : ∀ v : Fin n, st0.mem (n + v) = T.parent v) (k : ℕ) :
    Triple w p ω (BI T hn st0 UPB (Lg * n) (k + 1)) buildBody
      (fun o st => o = .normal ∧ BI T hn st0 UPB (Lg * n) k st) 35 := by
  intro st hI
  obtain ⟨hk, hregs, hout, hpre⟩ := hI
  have hw1 : 1 < 2 ^ w := by omega
  obtain ⟨j, hjdef⟩ : ∃ j, Lg * n - (k + 1) = j := ⟨_, rfl⟩
  rw [hjdef] at hpre
  have hjL : j < Lg * n := by omega
  have s10 : st.regs 10 = j := by rw [hregs, Function.update_self, hjdef]
  have s1 : st.regs 1 = n := by rw [hregs, Function.update_of_ne (by decide), hr1]
  have s8 : st.regs 8 = UPB := by rw [hregs, Function.update_of_ne (by decide), hr8]
  have h2 : Triple w p ω (fun s => s.regs = st.regs ∧
        (∀ a, a < UPB ∨ UPB + Lg * n ≤ a → s.mem a = st0.mem a) ∧
        ∀ j' < j + 1, s.mem (UPB + j') = tabv T hn j')
      (.assign 10 (.bin .add (.reg 10) (.const 1)))
      (fun o s => o = .normal ∧ BI T hn st0 UPB (Lg * n) k s) 4 := by
    refine triple_conseq (triple_assign 10 _ _) (fun s hs => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨hsr, hso, hsp⟩ := hs
    refine ⟨j + 1, ev_add (ev_reg' (v := j) (by rw [hsr]; exact s10)) (ev_const hw1) (by omega),
      rfl, by omega, ?_, hso, fun j' hj' => hsp j' (by omega)⟩
    show Function.update s.regs 10 (j + 1) = _
    rw [hsr, hregs, Function.update_idem]
    congr 1; omega
  have hst : ∀ (x v : ℕ), x = UPB + j → v = tabv T hn j →
      (fun o s => o = .normal ∧ (s.regs = st.regs ∧
        (∀ a, a < UPB ∨ UPB + Lg * n ≤ a → s.mem a = st0.mem a) ∧
        ∀ j' < j + 1, s.mem (UPB + j') = tabv T hn j')) Outcome.normal
        { st with mem := Function.update st.mem x v, touched := st.touch x } := by
    rintro x v rfl rfl
    dsimp only
    refine ⟨rfl, rfl, fun a ha => ?_, fun j' hj' => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hout a ha
    · by_cases hjj : j' = j
      · rw [hjj, Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact hpre j' (by omega)
  have hc : Triple w p ω (fun s => s = st)
      (.cond (.bin .lt (.reg 10) (.reg 1))
        (.store (.bin .add (.reg 8) (.reg 10)) (.load (.bin .add (.reg 1) (.reg 10))))
        (.store (.bin .add (.reg 8) (.reg 10)) (.load buildIdx)))
      (fun o s => o = .normal ∧ (s.regs = st.regs ∧
        (∀ a, a < UPB ∨ UPB + Lg * n ≤ a → s.mem a = st0.mem a) ∧
        ∀ j' < j + 1, s.mem (UPB + j') = tabv T hn j')) 25 := by
    refine triple_conseq (TreeDP.triple_cond_wp (triple_store _ _ _) (triple_store _ _ _))
      (fun s hs => ?_) (fun _ _ h => h) (by norm_num [Expr.size, buildIdx])
    subst s
    have haddr : (Expr.bin .add (.reg 8) (.reg 10)).eval w st = some (UPB + j) :=
      ev_add (ev_reg' s8) (ev_reg' s10) (by omega)
    refine ⟨if j < n then 1 else 0, ev_lt (ev_reg' s10) (ev_reg' s1) hw1, fun hb => ?_,
      fun hb => ?_⟩
    · have hjn : j < n := by
        by_contra h
        simp [h] at hb
      refine ⟨UPB + j, tabv T hn j, haddr, ?_, hst _ _ rfl rfl⟩
      rw [ev_load (ev_add (ev_reg' s1) (ev_reg' s10) (by omega)),
        hout (n + j) (Or.inl (by omega))]
      have h0 := tabv_nk T hn 0 j hjn
      rw [mul_zero, zero_add] at h0
      rw [h0, pow_zero, Function.iterate_one]
      exact congrArg some (hpar ⟨j, hjn⟩)
    · have hjn : n ≤ j := by
        by_contra h
        have h' : j < n := by omega
        simp [h'] at hb
      have hlt := idx_lt T hn hjn
      have hj1 := hpre (j - n) (by omega)
      have htl := tabv_lt T hn (j - n)
      have hmodle := Nat.mod_le j n
      refine ⟨UPB + j, tabv T hn j, haddr, ?_, hst _ _ rfl rfl⟩
      have hinner : (Expr.load (.bin .add (.reg 8) (.bin .sub (.reg 10) (.reg 1)))).eval w st =
          some (tabv T hn (j - n)) := by
        rw [ev_load (ev_add (ev_reg' s8) (ev_sub (ev_reg' s10) (ev_reg' s1) (by omega))
          (by omega)), hj1]
      have hidx : buildIdx.eval w st =
          some (UPB + (j - n - j % n + tabv T hn (j - n))) :=
        ev_add (ev_reg' s8) (ev_add (ev_sub (ev_sub (ev_reg' s10) (ev_reg' s1) (by omega))
          (ev_mod (ev_reg' s10) (ev_reg' s1) (by omega)) (by omega)) hinner (by omega))
          (by omega)
      rw [ev_load hidx, hpre _ hlt, tabv_rec T hn hjn]
  exact triple_cost_mono (triple_seq hc h2) (by norm_num) st rfl

/-- **The table.** -/
theorem build_triple (hn : 0 < n) {UPB Lg : ℕ} (hU : 3 * n ≤ UPB)
    (hw : UPB + Lg * n < 2 ^ w) {st0 : State} (hr1 : st0.regs 1 = n) (hr8 : st0.regs 8 = UPB)
    (hr9 : st0.regs 9 = Lg) (hpar : ∀ v : Fin n, st0.mem (n + v) = T.parent v) :
    Triple w p ω (fun st => st = st0) build
      (fun o st => o = .normal ∧ st.regs = Function.update st0.regs 10 (Lg * n) ∧
        (∀ a, a < UPB ∨ UPB + Lg * n ≤ a → st.mem a = st0.mem a) ∧ Tab T UPB Lg st)
      (41 * (Lg * n) + 10) := by
  have hw1 : 1 < 2 ^ w := by omega
  have hguard : ∀ k st, BI T hn st0 UPB (Lg * n) k st →
      (Expr.bin .lt (.reg 10) (.bin .mul (.reg 9) (.reg 1))).eval w st =
        some (if Lg * n - k < Lg * n then 1 else 0) := by
    intro k st hI
    obtain ⟨_, hregs, _⟩ := hI
    exact ev_lt (ev_reg' (by rw [hregs, Function.update_self]))
      (ev_mul (ev_reg' (by rw [hregs, Function.update_of_ne (by decide), hr9]))
        (ev_reg' (by rw [hregs, Function.update_of_ne (by decide), hr1])) (by omega)) hw1
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := BI T hn st0 UPB (Lg * n))
    (e := .bin .lt (.reg 10) (.bin .mul (.reg 9) (.reg 1))) (body := buildBody) (b := 35)
    (fun k st hI => ⟨1, by
      have hk := hI.1
      have hlt : Lg * n - (k + 1) < Lg * n := by omega
      rw [hguard _ _ hI]; simp [hlt], one_ne_zero⟩)
    (fun st hI => by rw [hguard _ _ hI]; simp)
    (buildBody_step hn hU hw hr1 hr8 hpar) (Lg * n)
  have hinit : Triple w p ω (fun st => st = st0) (.assign 10 (.const 0))
      (fun o st => o = .normal ∧ BI T hn st0 UPB (Lg * n) (Lg * n) st) 2 := by
    refine triple_conseq (triple_assign 10 _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst st
    exact ⟨0, ev_const (by omega), rfl, le_rfl, by simp, fun _ _ => rfl,
      fun j hj => absurd hj (by omega)⟩
  refine triple_conseq (triple_seq hinit hloop) (fun _ h => h)
    (fun o st ⟨ho, _, hregs, hout, hpre⟩ => ⟨ho, by rw [hregs, Nat.sub_zero], hout, ?_⟩) ?_
  · intro kk hkk x
    have hx := x.2
    have hkn : kk * n + n ≤ Lg * n := by nlinarith
    rw [add_assoc, hpre (kk * n + x) (by omega), mul_comm, tabv_nk T hn kk x hx]
  · norm_num [Expr.size]; linarith

/-- **All queries in `O((n + q) Lg)`.** From the tree layout (`LCAProgram.Tree`), registers
`4, …, 9 = AU, AV, AO, q, UPB, Lg` and the queries `(U i, V i)` in memory, `offLCA` halts with
`mem (AO + i) = lca (U i) (V i)` for every `i < q`, the tree and the queries unchanged, at cost
`≤ 41 Lg n + q (120 Lg + 144) + 20`. -/
theorem offLCA_triple {UPB Lg AU AV AO q : ℕ} (hLg : n ≤ 2 ^ Lg) (hU : 3 * n ≤ UPB)
    (hUA : UPB + Lg * n ≤ AU) (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO) (hAOw : AO + q < 2 ^ w)
    (hLgw : Lg < 2 ^ w) (hn : 0 < n) (U V : ℕ → Fin n) :
    Triple w p ω
      (fun st => LCA.Tree T st ∧ st.regs 4 = AU ∧ st.regs 5 = AV ∧ st.regs 6 = AO ∧
        st.regs 7 = q ∧ st.regs 8 = UPB ∧ st.regs 9 = Lg ∧
        ∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i)
      offLCA
      (fun o st => o = .normal ∧ LCA.Tree T st ∧
        (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
        ∀ i < q, st.mem (AO + i) = T.lca (U i) (V i))
      (41 * (Lg * n) + q * (120 * Lg + 144) + 20) := by
  have hw : UPB + Lg * n < 2 ^ w := by omega
  have hw1 : 1 < 2 ^ w := by omega
  intro st0 ⟨⟨hr1, hpar, hdep⟩, h4, h5, h6, h7, h8, h9, hq⟩
  have hb := build_triple (w := w) (p := p) (ω := ω) (T := T) hn hU hw hr1 h8 h9 hpar
  have hloop := triple_loop (w := w) (p := p) (ω := ω)
    (I := QI T UPB Lg AU AV AO q U V) (e := .bin .lt (.reg 0) (.reg 7)) (body := qBody)
    (b := 120 * Lg + 140)
    (fun k st hI => ⟨1, by
      obtain ⟨_, _, _, _, hc, _, _, _, h7', _⟩ := hI
      have hlt : st.regs 0 < q := by omega
      rw [ev_lt (ev_reg' rfl) (ev_reg' h7') hw1]; simp [hlt], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨_, _, _, _, hc, _, _, _, h7', _⟩ := hI
      have : st.regs 0 = q := by omega
      rw [ev_lt (ev_reg' rfl) (ev_reg' h7') hw1]; simp [this])
    (qBody_triple hLg hU hUA hAV hAO hAOw hLgw U V) q
  have hmid : ∀ st₁, (st₁.regs = Function.update st0.regs 10 (Lg * n) ∧
      (∀ a, a < UPB ∨ UPB + Lg * n ≤ a → st₁.mem a = st0.mem a) ∧ Tab T UPB Lg st₁) →
      Triple w p ω (fun st => st = st₁) (.seq (.assign 0 (.const 0)) qLoop)
        (fun o st => o = .normal ∧ LCA.Tree T st ∧
          (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
          ∀ i < q, st.mem (AO + i) = T.lca (U i) (V i))
        (q * (120 * Lg + 144) + 8) := by
    rintro st₁ ⟨hregs, hout, htab⟩
    refine triple_conseq (TreeDP.triple_seq_assign hloop) (fun st hst => ?_)
      (fun o st ⟨ho, ⟨htr, _, _, _, hc, _, _, _, _, hq', hans⟩⟩ =>
        ⟨ho, htr, hq', fun i hi => hans i (by omega)⟩) (by norm_num [Expr.size]; linarith)
    subst st
    have rg : ∀ r, r ≠ 0 → r ≠ 10 → Function.update st₁.regs 0 0 r = st0.regs r :=
      fun r a b => by rw [Function.update_of_ne a, hregs, Function.update_of_ne b]
    refine ⟨0, ev_const (by omega), ⟨⟨?_, fun x => ?_, fun x => ?_⟩, htab, ?_, ?_, by simp, ?_,
      ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
    · show Function.update st₁.regs 0 0 1 = n
      rw [rg 1 (by decide) (by decide), hr1]
    · have := x.2
      show st₁.mem (n + x) = _
      rw [hout _ (Or.inl (by omega)), hpar]
    · have := x.2
      show st₁.mem (n + n + x) + _ = _
      rw [hout _ (Or.inl (by omega)), hdep]
    · show Function.update st₁.regs 0 0 8 = UPB
      rw [rg 8 (by decide) (by decide), h8]
    · show Function.update st₁.regs 0 0 9 = Lg
      rw [rg 9 (by decide) (by decide), h9]
    · show Function.update st₁.regs 0 0 4 = AU
      rw [rg 4 (by decide) (by decide), h4]
    · show Function.update st₁.regs 0 0 5 = AV
      rw [rg 5 (by decide) (by decide), h5]
    · show Function.update st₁.regs 0 0 6 = AO
      rw [rg 6 (by decide) (by decide), h6]
    · show Function.update st₁.regs 0 0 7 = q
      rw [rg 7 (by decide) (by decide), h7]
    · show st₁.mem (AU + i) = _ ∧ st₁.mem (AV + i) = _
      rw [hout _ (Or.inr (by omega)), hout _ (Or.inr (by omega))]
      exact hq i hi
    · simp at hi
  obtain ⟨m, o, st', c, he, hQ, hc⟩ := triple_bind hb hmid st0 rfl
  exact ⟨m, o, st', c, he, hQ, by linarith⟩

/-- **`O((n + q) log n)`.** With `Lg = ⌊log₂ n⌋ + 1` levels (so `n < 2^Lg`), the cost is
`≤ 41 (⌊log₂ n⌋ + 1) n + q (120 (⌊log₂ n⌋ + 1) + 144) + 20`. -/
theorem offLCA_triple_log {UPB AU AV AO q : ℕ} (hU : 3 * n ≤ UPB)
    (hUA : UPB + (Nat.log 2 n + 1) * n ≤ AU) (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO)
    (hAOw : AO + q < 2 ^ w) (hLgw : Nat.log 2 n + 1 < 2 ^ w) (hn : 0 < n) (U V : ℕ → Fin n) :
    Triple w p ω
      (fun st => LCA.Tree T st ∧ st.regs 4 = AU ∧ st.regs 5 = AV ∧ st.regs 6 = AO ∧
        st.regs 7 = q ∧ st.regs 8 = UPB ∧ st.regs 9 = Nat.log 2 n + 1 ∧
        ∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i)
      offLCA
      (fun o st => o = .normal ∧ LCA.Tree T st ∧
        (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
        ∀ i < q, st.mem (AO + i) = T.lca (U i) (V i))
      (41 * ((Nat.log 2 n + 1) * n) + q * (120 * (Nat.log 2 n + 1) + 144) + 20) :=
  offLCA_triple (Nat.lt_pow_succ_log_self (by norm_num) n).le hU hUA hAV hAO hAOw hLgw hn U V

end Prog

end

end ExactMinCut.Model.Programs.OffLCA

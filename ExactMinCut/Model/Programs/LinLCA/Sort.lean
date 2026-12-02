import Mathlib
import ExactMinCut.Model.Programs.LinLCA.Basic
import ExactMinCut.Model.Programs.LinLCA.TreeMath

/-!
# Linear-time LCA on the machine, part 1: layout, setup and the counting sort by depth

Paper reference: §5.1 (linear-time least common ancestors, [10, §5]).

**Input layout** (that of `LCA.Tree`, the same as for `OffLCA.offLCA`): register `1` holds `n`,
the parents are at `n + v`, the relative depths at `2n + v`; registers `4, 5, 6, 7` hold
`AU, AV, AO, q` (queries at `AU + i`, `AV + i`, answers to `AO + i`); register `8` holds the base
`W` of a work area and register `9` holds `Lg` (block size and number of sparse-table levels,
with `n ≤ 2^Lg`).

**Work area** (`W + …`): `CNT` (`n`), `ORD` (`n`), `SZ` (`n`), `NX` (`n`), `PRE` (`n`), `CC`
(`n`), `MK` (`n`), the tables `LO`, `HI` (`2^Lg` each) and the sparse table `ST`
(`Lg · ⌈n / Lg⌉`). Their bases are kept in registers `11, …, 21`, and `⌈n / Lg⌉` in register
`22` (`setup`).

**This file.** The layout predicates and `setup` (`setup_run`: the base registers are set in at
most `61` operations, memory unchanged). The counting sort by relative depth (`ORD[rank x] = x`,
`TreeMath.rank`) is **not** yet written.
-/

namespace ExactMinCut.Model.Programs.LinLCA

open ExactMinCut.Model ExactMinCut.Graph Finset Classical

noncomputable section

/-! ### Layout -/

/-- The number of blocks `⌈n / Lg⌉`. -/
def nbk (n Lg : ℕ) : ℕ := (n + Lg - 1) / Lg

/-- Layout and word-size hypotheses. -/
structure Lay (n W Lg AU AV AO q w : ℕ) : Prop where
  hn : 0 < n
  lg1 : 1 ≤ Lg
  lgn : n ≤ 2 ^ Lg
  w3 : 3 * n ≤ W
  ws : W + 7 * n + 2 * 2 ^ Lg + Lg * nbk n Lg ≤ AU
  av : AU + q ≤ AV
  ao : AV + q ≤ AO
  hw : AO + q + n * n < 2 ^ w

/-- The fixed registers. -/
def FR (n W Lg AU AV AO q : ℕ) (R : ℕ → ℕ) : Prop :=
  R 1 = n ∧ R 4 = AU ∧ R 5 = AV ∧ R 6 = AO ∧ R 7 = q ∧ R 8 = W ∧ R 9 = Lg ∧
  R 11 = W ∧ R 12 = W + n ∧ R 13 = W + 2 * n ∧ R 14 = W + 3 * n ∧ R 15 = W + 4 * n ∧
  R 16 = W + 5 * n ∧ R 17 = W + 6 * n ∧ R 18 = 2 ^ Lg ∧ R 19 = W + 7 * n ∧
  R 20 = W + 7 * n + 2 ^ Lg ∧ R 21 = W + 7 * n + 2 * 2 ^ Lg ∧ R 22 = nbk n Lg

/-- Updating a scratch register keeps the fixed registers. -/
lemma FR.upd {n W Lg AU AV AO q : ℕ} {R : ℕ → ℕ} (h : FR n W Lg AU AV AO q R) {r : ℕ}
    (hr : r = 0 ∨ 23 ≤ r) (v : ℕ) : FR n W Lg AU AV AO q (Function.update R r v) := by
  obtain ⟨h1, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩ :=
    h
  have hn : ∀ k, k ≠ 0 → k < 23 → Function.update R r v k = R k := fun k hk hk' =>
    Function.update_of_ne (by omega) _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rwa [hn _ (by norm_num) (by norm_num)])

/-- The input data: parents, relative depths, queries. -/
def Inp {n : ℕ} (T : RootedTree (Fin n)) (AU AV q : ℕ) (U V : ℕ → Fin n) (M : ℕ → ℕ) : Prop :=
  (∀ v : Fin n, M (n + v) = T.parent v) ∧ (∀ v : Fin n, M (n + n + v) = rd T v) ∧
    ∀ i < q, M (AU + i) = U i ∧ M (AV + i) = V i

lemma Inp.frame {n : ℕ} {T : RootedTree (Fin n)} {AU AV q : ℕ} {U V : ℕ → Fin n} {M M' : ℕ → ℕ}
    (h : Inp T AU AV q U V M) (hq : AU + q ≤ AV) (hM : ∀ a, (n ≤ a ∧ a < 3 * n) ∨ (AU ≤ a ∧ a < AV + q) → M' a = M a) :
    Inp T AU AV q U V M' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun v => ?_, fun v => ?_, fun i hi => ?_⟩
  · rw [hM _ (Or.inl ⟨by omega, by have := v.2; omega⟩)]; exact h1 v
  · rw [hM _ (Or.inl ⟨by omega, by have := v.2; omega⟩)]; exact h2 v
  · rw [hM _ (Or.inr ⟨by omega, by omega⟩), hM (AV + i) (Or.inr ⟨by omega, by omega⟩)]
    exact h3 i hi

/-- Memory outside `[a, a + l)` is unchanged. -/
def Out (a l x : ℕ) : Prop := x < a ∨ a + l ≤ x

/-! ### Setup -/

/-- Base registers. -/
def setup : Stmt :=
  .seq (.assign 11 (.reg 8)) <|
  .seq (.assign 12 (.bin .add (.reg 11) (.reg 1))) <|
  .seq (.assign 13 (.bin .add (.reg 12) (.reg 1))) <|
  .seq (.assign 14 (.bin .add (.reg 13) (.reg 1))) <|
  .seq (.assign 15 (.bin .add (.reg 14) (.reg 1))) <|
  .seq (.assign 16 (.bin .add (.reg 15) (.reg 1))) <|
  .seq (.assign 17 (.bin .add (.reg 16) (.reg 1))) <|
  .seq (.assign 18 (.bin .shiftLeft (.const 1) (.reg 9))) <|
  .seq (.assign 19 (.bin .add (.reg 17) (.reg 1))) <|
  .seq (.assign 20 (.bin .add (.reg 19) (.reg 18))) <|
  .seq (.assign 21 (.bin .add (.reg 20) (.reg 18))) <|
  .assign 22 (.bin .div (.bin .sub (.bin .add (.reg 1) (.reg 9)) (.const 1)) (.reg 9))

section Prog

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n W Lg AU AV AO q : ℕ}

lemma one_shl (k : ℕ) : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]

lemma lay_lt (L : Lay n W Lg AU AV AO q w) : AO + q < 2 ^ w := by have := L.hw; omega

lemma lg_lt (Lg : ℕ) : Lg < 2 ^ Lg := Nat.lt_two_pow_self

set_option maxHeartbeats 1000000 in
theorem setup_run (L : Lay n W Lg AU AV AO q w) (st : State) (h1 : st.regs 1 = n)
    (h4 : st.regs 4 = AU) (h5 : st.regs 5 = AV) (h6 : st.regs 6 = AO) (h7 : st.regs 7 = q)
    (h8 : st.regs 8 = W) (h9 : st.regs 9 = Lg) :
    ∃ st' c, Run w p ω setup st st' c ∧ FR n W Lg AU AV AO q st'.regs ∧ st'.mem = st.mem ∧
      (∀ r, r < 11 → st'.regs r = st.regs r) ∧ c ≤ 61 := by
  have hw := lay_lt L
  have := L.ws; have := L.lg1; have hP := lg_lt Lg; have := L.av; have := L.ao; have := L.hn
  obtain ⟨st', c, hr, hQ, hc⟩ := wp_run (w := w) (p := p) (ω := ω) setup
    (fun st' => FR n W Lg AU AV AO q st'.regs ∧ st'.mem = st.mem ∧
      ∀ r, r < 11 → st'.regs r = st.regs r) st (by
    simp [setup, wp, Function.update_apply, BinOp.eval, h1, h8, h9, one_shl]
    have hw0 : w ≠ 0 := by
      have := L.av; have := L.ao; have := L.ws; have := L.hn; rintro rfl; simp at hw; omega
    have hdiv : (n + Lg - 1) / Lg ≤ n + Lg := Nat.le_trans (Nat.div_le_self _ _) (by omega)
    repeat' (first | apply And.intro | trivial | omega)
    all_goals (try intro r hr)
    all_goals (first | omega | (simp; try omega) | skip)
    all_goals (split_ifs <;> first | rfl | omega))
  refine ⟨st', c, hr, hQ.1, hQ.2.1, hQ.2.2, ?_⟩
  simp [setup, scost, Expr.size] at hc
  omega

end Prog

end

end ExactMinCut.Model.Programs.LinLCA

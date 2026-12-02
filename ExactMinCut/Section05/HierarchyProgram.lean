import Mathlib
import ExactMinCut.Section05.EvalProgram
import ExactMinCut.Model.Programs.TopoOrder

/-!
# Building the hierarchy of a laminar family on the machine

Paper reference: §5.4, Lemma 5.7 (the hierarchy of the laminar candidate shores, "parent = the
smallest strictly larger shore") and Algorithm 1, step 4. `Section05/EvalProgram.lean` evaluates
the candidates from the hierarchy's parent array and a topological order *assumed in memory*;
this file builds both on the machine.

**Input encoding.** The family is given abstractly by `k` sets `S 0, …, S (k−1)` of elements
`0, …, n−1`, as membership bitmaps: word memory `B + 2k + j·n + v` holds `1` if `v ∈ S j` and `0`
otherwise. Registers `1, 2, 3` hold `k, n, B`. (The shores are *not* encoded as tree intervals:
`sub2 e f` oriented away from the root is in general a difference of two subtrees, so the
interval-and-stack construction does not apply directly; the bitmap encoding handles any laminar
family.)

**Algorithm.**
* Phase 1 (one pass over each bitmap): the cardinality `c_j = |S j|` and a representative
  element `r_j ∈ S j` are written at `B + j` and `B + k + j`.
* Phase 2: for each `i`, one pass over all `j` keeps the `j` of least cardinality among those with
  `r_i ∈ S j` and `c_i < c_j`; the result (or `i` itself if there is none) is written at `k + i`.
For a laminar family of distinct nonempty sets these `j` are exactly the strict supersets of
`S i` (`cand_iff`), which form a chain, so the least one is the minimal strict superset
(`spec_of_final`). All arithmetic is branch-free (`0/1` products).

**Results.**
* `hierProg_triple`: for any laminar family of `k` distinct nonempty subsets of `{0, …, n−1}`
  (`Fam`), the program halts with `Spec i (mem (k + i))` for every `i < k`: the stored index is
  the minimal strict superset of `S i`, or `i` itself if there is none. Cost
  `≤ 38 k n + 64 k² + 98 k + 15` (`O(k n + k²)`, not linear).
* `hierProg_famTree`: instantiated with the members of `fam L` (Lemma 5.7's family plus `univ`)
  numbered as in `EvalProgram.famTree`, the program writes exactly `famTree`'s parent array
  (`mem (N + i) = parent i`).
* `hierTopo_triple`: followed by `TopoOrder.topoProg`, the machine holds
  `∃ σ, TreeDP.Layout (famTree L) σ st ∧ TreeDP.Topo (famTree L) σ` — exactly the layout
  `evalProg_family` assumes (apart from the home values in real memory, whose computation needs
  the LCA queries of `Model/Programs/LCAProgram.lean` and is not linked here).
-/

namespace ExactMinCut.Section05.Hierarchy

open Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs

/-! ### Pure mathematics -/

section Pure

variable (N n : ℕ) (S : ℕ → Finset ℕ)

/-- The input family: `N` distinct nonempty laminar subsets of `{0, …, n − 1}`. -/
structure Fam : Prop where
  sub : ∀ j < N, S j ⊆ range n
  ne : ∀ j < N, (S j).Nonempty
  lam : ∀ a < N, ∀ b < N, S a ⊆ S b ∨ S b ⊆ S a ∨ Disjoint (S a) (S b)
  inj : ∀ a < N, ∀ b < N, S a = S b → a = b

/-- The output specification at node `i`: `q` indexes the minimal strict superset of `S i`, or
`q = i` if there is none. -/
def Spec (i q : ℕ) : Prop :=
  q < N ∧ ((q = i ∧ ∀ j < N, ¬ S i ⊂ S j) ∨ (S i ⊂ S q ∧ ∀ j < N, S i ⊂ S j → S q ⊆ S j))

/-- The running state of the phase-2 scan over `j < t` for node `i` with representative `r`. -/
def BInv (i r t best bc : ℕ) : Prop :=
  (best = i ∧ bc = n + 1 ∧ ∀ j < t, ¬ (r ∈ S j ∧ (S i).card < (S j).card)) ∨
  (r ∈ S best ∧ (S i).card < (S best).card ∧ best < t ∧ bc = (S best).card ∧
    ∀ j < t, r ∈ S j → (S i).card < (S j).card → (S best).card ≤ (S j).card)

variable {N n S}

lemma card_le_of_fam (hF : Fam N n S) {j : ℕ} (hj : j < N) : (S j).card ≤ n := by
  simpa using card_le_card (hF.sub j hj)

lemma lt_of_mem (hF : Fam N n S) {j v : ℕ} (hj : j < N) (hv : v ∈ S j) : v < n :=
  mem_range.1 (hF.sub j hj hv)

/-- Counting the elements below `v + 1`. -/
lemma card_filter_succ (A : Finset ℕ) (v : ℕ) :
    (A.filter (· < v + 1)).card = (A.filter (· < v)).card + if v ∈ A then 1 else 0 := by
  by_cases hv : v ∈ A
  · have : A.filter (· < v + 1) = insert v (A.filter (· < v)) := by
      ext x; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨hx, hxv⟩
        rcases Nat.lt_or_ge x v with h | h
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl (by omega)
      · rintro (rfl | ⟨hx, hxv⟩)
        · exact ⟨hv, by omega⟩
        · exact ⟨hx, by omega⟩
    rw [this, card_insert_of_notMem (by simp)]; simp [hv]
  · have : A.filter (· < v + 1) = A.filter (· < v) := by
      ext x; simp only [mem_filter]; constructor
      · rintro ⟨hx, hxv⟩
        refine ⟨hx, ?_⟩
        rcases Nat.lt_or_ge x v with h | h
        · exact h
        · exact absurd (show x = v by omega ▸ hx) hv
      · rintro ⟨hx, hxv⟩; exact ⟨hx, by omega⟩
    rw [this]; simp [hv]

/-- The candidates of the scan are exactly the strict supersets. -/
lemma cand_iff (hF : Fam N n S) {i r j : ℕ} (hi : i < N) (hr : r ∈ S i) (hj : j < N) :
    (r ∈ S j ∧ (S i).card < (S j).card) ↔ S i ⊂ S j := by
  constructor
  · rintro ⟨hrj, hc⟩
    rcases hF.lam i hi j hj with h | h | h
    · exact ssubset_of_subset_of_ne h (fun he => by rw [he] at hc; omega)
    · exact absurd (card_le_card h) (by omega)
    · exact absurd hrj (disjoint_left.1 h hr)
  · intro h
    exact ⟨h.subset hr, card_lt_card h⟩

/-- **The scan's result is the minimal strict superset.** -/
lemma spec_of_final (hF : Fam N n S) {i r q bc : ℕ} (hi : i < N) (hr : r ∈ S i)
    (h : BInv n S i r N q bc) : Spec N S i q := by
  rcases h with ⟨rfl, -, hno⟩ | ⟨hrq, hcq, hqN, -, hmin⟩
  · exact ⟨hi, Or.inl ⟨rfl, fun j hj hs => hno j hj ((cand_iff hF hi hr hj).2 hs)⟩⟩
  · refine ⟨hqN, Or.inr ⟨(cand_iff hF hi hr hqN).1 ⟨hrq, hcq⟩, fun j hj hs => ?_⟩⟩
    obtain ⟨hrj, hcj⟩ := (cand_iff hF hi hr hj).2 hs
    have hle := hmin j hj hrj hcj
    rcases hF.lam q hqN j hj with h | h | h
    · exact h
    · have : S j = S q := eq_of_subset_of_card_le h hle
      rw [this]
    · exact absurd hrj (disjoint_left.1 h hrq)

/-- `0/1` indicator. -/
def ind (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

/-- **One step of the phase-2 scan.** -/
lemma binv_step (hF : Fam N n S) {i r t best bc : ℕ} (ht : t < N)
    (h : BInv n S i r t best bc) :
    let c := ind (r ∈ S t) * ind ((S i).card < (S t).card) * ind ((S t).card < bc)
    BInv n S i r (t + 1) (best * (1 - c) + t * c) (bc * (1 - c) + (S t).card * c) := by
  intro c
  have hct := card_le_of_fam hF ht
  by_cases hc : r ∈ S t ∧ (S i).card < (S t).card ∧ (S t).card < bc
  · have hc1 : c = 1 := by simp [c, ind, hc.1, hc.2.1, hc.2.2]
    rw [hc1]
    simp only [Nat.sub_self, mul_zero, mul_one, zero_add]
    refine Or.inr ⟨hc.1, hc.2.1, by omega, rfl, fun j hj hrj hcj => ?_⟩
    rcases Nat.lt_or_ge j t with hjt | hjt
    · rcases h with ⟨-, -, hno⟩ | ⟨-, -, -, hbc, hmin⟩
      · exact absurd ⟨hrj, hcj⟩ (hno j hjt)
      · have := hmin j hjt hrj hcj; omega
    · have : j = t := by omega
      subst this; exact le_rfl
  · have hc0 : c = 0 := by
      simp only [c, ind]
      by_cases h1 : r ∈ S t <;> by_cases h2 : (S i).card < (S t).card <;>
        by_cases h3 : (S t).card < bc <;> simp_all
    rw [hc0]
    simp only [Nat.sub_zero, mul_one, mul_zero, add_zero]
    rcases h with ⟨hb, hbc, hno⟩ | ⟨h1, h2, h3, h4, hmin⟩
    · refine Or.inl ⟨hb, hbc, fun j hj hcand => ?_⟩
      rcases Nat.lt_or_ge j t with hjt | hjt
      · exact hno j hjt hcand
      · have : j = t := by omega
        subst this
        exact hc ⟨hcand.1, hcand.2, by omega⟩
    · refine Or.inr ⟨h1, h2, by omega, h4, fun j hj hrj hcj => ?_⟩
      rcases Nat.lt_or_ge j t with hjt | hjt
      · exact hmin j hjt hrj hcj
      · have : j = t := by omega
        subst this
        by_contra hlt
        exact hc ⟨hrj, hcj, by omega⟩

end Pure

/-! ### The machine program -/

/-- Address of `c_j`: `B + j` (register `3` holds `B`). -/
def eCard (j : Expr) : Expr := .bin .add (.reg 3) j

/-- Address of `r_j`: `B + k + j` (register `1` holds `k`). -/
def eRep (j : Expr) : Expr := .bin .add (.bin .add (.reg 3) (.reg 1)) j

/-- Address of the bit `[v ∈ S j]`: `B + 2k + j·n + v` (register `2` holds `n`). -/
def eBit (j v : Expr) : Expr :=
  .bin .add (.bin .add (.bin .add (.bin .add (.reg 3) (.reg 1)) (.reg 1)) (.bin .mul j (.reg 2))) v

/-- Phase 1, inner step at element `v` (register `4`) of set `i` (register `0`):
`b := bit; cnt := cnt + b; rep := rep·(1−b) + v·b; v := v + 1`. -/
def in1Body : Stmt :=
  .seq (.assign 7 (.load (eBit (.reg 0) (.reg 4))))
    (.seq (.assign 5 (.bin .add (.reg 5) (.reg 7)))
      (.seq (.assign 6 (.bin .add (.bin .mul (.reg 6) (.bin .sub (.const 1) (.reg 7)))
          (.bin .mul (.reg 4) (.reg 7))))
        (.assign 4 (.bin .add (.reg 4) (.const 1)))))

/-- Phase 1, inner loop over the elements. -/
def in1 : Stmt := .loop (.bin .lt (.reg 4) (.reg 2)) in1Body

/-- Phase 1, the storing tail: `c_i := cnt; r_i := rep; i := i + 1`. -/
def tail1 : Stmt :=
  .seq (.store (eCard (.reg 0)) (.reg 5))
    (.seq (.store (eRep (.reg 0)) (.reg 6)) (.assign 0 (.bin .add (.reg 0) (.const 1))))

/-- Phase 1, one set. -/
def out1Body : Stmt :=
  .seq (.assign 4 (.const 0)) (.seq (.assign 5 (.const 0)) (.seq (.assign 6 (.const 0))
    (.seq in1 tail1)))

/-- Phase 1. -/
def loop1 : Stmt := .loop (.bin .lt (.reg 0) (.reg 1)) out1Body

/-- The test of phase 2 at `j` (register `4`) for `i` (rep in register `8`, card in `9`, current
best card in `6`): `[r_i ∈ S j]·[c_i < c_j]·[c_j < bc]`. -/
def eTest : Expr :=
  .bin .mul (.bin .mul (.load (eBit (.reg 4) (.reg 8))) (.bin .lt (.reg 9) (.load (eCard (.reg 4)))))
    (.bin .lt (.load (eCard (.reg 4))) (.reg 6))

/-- Phase 2, inner step: `t := test; best := best·(1−t) + j·t; bc := bc·(1−t) + c_j·t;
j := j + 1`. -/
def in2Body : Stmt :=
  .seq (.assign 7 eTest)
    (.seq (.assign 5 (.bin .add (.bin .mul (.reg 5) (.bin .sub (.const 1) (.reg 7)))
        (.bin .mul (.reg 4) (.reg 7))))
      (.seq (.assign 6 (.bin .add (.bin .mul (.reg 6) (.bin .sub (.const 1) (.reg 7)))
          (.bin .mul (.load (eCard (.reg 4))) (.reg 7))))
        (.assign 4 (.bin .add (.reg 4) (.const 1)))))

/-- Phase 2, inner loop over the sets. -/
def in2 : Stmt := .loop (.bin .lt (.reg 4) (.reg 1)) in2Body

/-- Phase 2, the storing tail: `parent[i] := best` at `k + i`; `i := i + 1`. -/
def tail2 : Stmt :=
  .seq (.store (.bin .add (.reg 1) (.reg 0)) (.reg 5)) (.assign 0 (.bin .add (.reg 0) (.const 1)))

/-- Phase 2, one node: `rep := r_i; ci := c_i; best := i; bc := n + 1; j := 0`; scan; store. -/
def out2Body : Stmt :=
  .seq (.assign 8 (.load (eRep (.reg 0)))) (.seq (.assign 9 (.load (eCard (.reg 0))))
    (.seq (.assign 5 (.reg 0)) (.seq (.assign 6 (.bin .add (.reg 2) (.const 1)))
      (.seq (.assign 4 (.const 0)) (.seq in2 tail2)))))

/-- Phase 2. -/
def loop2 : Stmt := .loop (.bin .lt (.reg 0) (.reg 1)) out2Body

/-- **The hierarchy program.** -/
def hierProg : Stmt :=
  .seq (.assign 0 (.const 0)) (.seq loop1 (.seq (.assign 0 (.const 0)) loop2))

/-! ### Invariants -/

section Inv

variable (N n B : ℕ) (S : ℕ → Finset ℕ)

/-- The membership bitmaps. -/
def Bits (st : State) : Prop :=
  ∀ j < N, ∀ v < n, st.mem (B + N + N + j * n + v) = if v ∈ S j then 1 else 0

/-- The frame: registers `1, 2, 3` and the bitmaps. -/
def Fr (st : State) : Prop := st.regs 1 = N ∧ st.regs 2 = n ∧ st.regs 3 = B ∧ Bits N n B S st

/-- Phase-1 results for the sets `j < i`. -/
def D1 (i : ℕ) (st : State) : Prop :=
  ∀ j < i, st.mem (B + j) = (S j).card ∧ st.mem (B + N + j) ∈ S j

/-- Phase 1, inner loop at set `i` with `k` elements remaining. -/
def J1 (i k : ℕ) (st : State) : Prop :=
  Fr N n B S st ∧ st.regs 0 = i ∧ i < N ∧ D1 N B S i st ∧ st.regs 4 + k = n ∧
    st.regs 5 = ((S i).filter (· < st.regs 4)).card ∧ (0 < st.regs 5 → st.regs 6 ∈ S i) ∧
    st.regs 6 ≤ n

/-- Phase 1, outer loop with `k` sets remaining. -/
def I1 (k : ℕ) (st : State) : Prop :=
  Fr N n B S st ∧ st.regs 0 + k = N ∧ D1 N B S (st.regs 0) st

end Inv

section Inv2

variable (N n B : ℕ) (S : ℕ → Finset ℕ)

/-- Phase-2 results for the nodes `i' < i`. -/
def D2 (i : ℕ) (st : State) : Prop := ∀ i' < i, Spec N S i' (st.mem (N + i'))

/-- Phase-2 frame: the bitmaps and all phase-1 results. -/
def P2 (st : State) : Prop := Fr N n B S st ∧ D1 N B S N st

/-- Phase 2, inner loop at node `i` with `k` sets remaining. -/
def J2 (i k : ℕ) (st : State) : Prop :=
  P2 N n B S st ∧ st.regs 0 = i ∧ i < N ∧ D2 N S i st ∧ st.regs 8 = st.mem (B + N + i) ∧
    st.regs 9 = (S i).card ∧ st.regs 4 + k = N ∧
    BInv n S i (st.regs 8) (st.regs 4) (st.regs 5) (st.regs 6)

/-- Phase 2, outer loop with `k` nodes remaining. -/
def I2 (k : ℕ) (st : State) : Prop :=
  P2 N n B S st ∧ st.regs 0 + k = N ∧ D2 N S (st.regs 0) st

end Inv2

section Prog

variable {N n B : ℕ} {S : ℕ → Finset ℕ} {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma card_filter_lt_le (A : Finset ℕ) (v : ℕ) : (A.filter (· < v)).card ≤ v := by
  calc (A.filter (· < v)).card ≤ (range v).card :=
        card_le_card (fun x hx => mem_range.2 (mem_filter.1 hx).2)
    _ = v := card_range v

lemma mul_add_lt {i v : ℕ} (hi : i < N) (hv : v < n) : i * n + v < N * n := by
  have : (i + 1) * n ≤ N * n := Nat.mul_le_mul_right n hi
  rw [add_mul, one_mul] at this
  omega

/-- **Phase 1, one inner step.** -/
theorem in1Body_triple (hw : B + N + N + N * n + n + 2 < 2 ^ w) (i k : ℕ) :
    Triple w p ω (J1 N n B S i (k + 1)) in1Body (fun o st => o = .normal ∧ J1 N n B S i k st)
      34 := by
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 7)
    (e := .load (eBit (.reg 0) (.reg 4)))
    (TreeDP.triple_seq_assign (r := 5) (e := .bin .add (.reg 5) (.reg 7))
      (TreeDP.triple_seq_assign (r := 6) (e := .bin .add (.bin .mul (.reg 6)
          (.bin .sub (.const 1) (.reg 7))) (.bin .mul (.reg 4) (.reg 7)))
        (triple_assign 4 (.bin .add (.reg 4) (.const 1))
          (fun o st => o = .normal ∧ J1 N n B S i k st))))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size, eBit])
  rintro st ⟨⟨h1, h2, h3, hbits⟩, h0, hiN, hD, h4, h5, h6, h6n⟩
  have hv : st.regs 4 < n := by omega
  have hbit := hbits i hiN (st.regs 4) hv
  have hin : i * n ≤ N * n := Nat.mul_le_mul_right n hiN.le
  have hiv := mul_add_lt hiN hv
  have hc5 := card_filter_lt_le (S i) (st.regs 4)
  have b1 : B + N < 2 ^ w := by omega
  have b2 : B + N + N < 2 ^ w := by omega
  have b3 : i * n < 2 ^ w := by omega
  have b4 : B + N + N + i * n < 2 ^ w := by omega
  have b5 : B + N + N + i * n + st.regs 4 < 2 ^ w := by omega
  have b6 : (1 : ℕ) < 2 ^ w := by omega
  have b7 : st.regs 4 + 1 < 2 ^ w := by omega
  have b8 : st.regs 5 + 1 < 2 ^ w := by omega
  have b9 : st.regs 4 < 2 ^ w := by omega
  have b10 : st.regs 6 < 2 ^ w := by omega
  have b11 : st.regs 5 < 2 ^ w := by omega
  have b12 : (0 : ℕ) < 2 ^ w := by omega
  by_cases hvi : st.regs 4 ∈ S i
  · simp only [hvi, ↓reduceIte] at hbit
    refine ⟨1, by simp [Expr.eval, BinOp.eval, eBit, h0, h1, h2, h3, b1, b2, b3, b4, b5, hbit],
      st.regs 5 + 1, by simp [Expr.eval, BinOp.eval, b8],
      st.regs 4, by simp [Expr.eval, BinOp.eval, b6, b9, b12],
      st.regs 4 + 1, by simp [Expr.eval, BinOp.eval, b6, b7], rfl, ?_⟩
    refine ⟨⟨by simp [h1], by simp [h2], by simp [h3], hbits⟩, by simp [h0], hiN, hD,
      by simp; omega, ?_, fun _ => by simpa using hvi, by simp; omega⟩
    have hc := card_filter_succ (S i) (st.regs 4)
    simp only [Nat.lt_add_one_iff, hvi, ↓reduceIte] at hc
    simp [h5]; omega
  · simp only [hvi, ↓reduceIte] at hbit
    refine ⟨0, by simp [Expr.eval, BinOp.eval, eBit, h0, h1, h2, h3, b1, b2, b3, b4, b5, hbit],
      st.regs 5, by simp [Expr.eval, BinOp.eval, b11],
      st.regs 6, by simp [Expr.eval, BinOp.eval, b6, b10, b12],
      st.regs 4 + 1, by simp [Expr.eval, BinOp.eval, b6, b7], rfl, ?_⟩
    refine ⟨⟨by simp [h1], by simp [h2], by simp [h3], hbits⟩, by simp [h0], hiN, hD,
      by simp; omega, ?_, fun h => ?_, by simp; omega⟩
    · have hc := card_filter_succ (S i) (st.regs 4)
      simp only [Nat.lt_add_one_iff, hvi, ↓reduceIte] at hc
      simp [h5]; omega
    · simp only [Function.update_apply] at h ⊢
      simp at h ⊢
      exact h6 h

lemma pow_pos' (hw : B + N + N + N * n + n + 2 < 2 ^ w) : (0 : ℕ) < 2 ^ w ∧ (1 : ℕ) < 2 ^ w :=
  ⟨by omega, by omega⟩

/-- **Phase 1, inner loop** (cost `≤ 38 n + 4`). -/
theorem in1_triple (hw : B + N + N + N * n + n + 2 < 2 ^ w) (i : ℕ) :
    Triple w p ω (J1 N n B S i n) in1 (fun o st => o = .normal ∧ J1 N n B S i 0 st)
      (n * (34 + 3 + 1) + 3 + 1) := by
  obtain ⟨h0w, h1w⟩ := pow_pos' hw
  exact triple_loop (I := J1 N n B S i) (e := .bin .lt (.reg 4) (.reg 2)) (b := 34)
    (fun k st h => ⟨1, by
      obtain ⟨⟨_, h2, _⟩, _, _, _, h4, _⟩ := h
      have : st.regs 4 < n := by omega
      simp [Expr.eval, BinOp.eval, h2, this, h1w], one_ne_zero⟩)
    (fun st h => by
      obtain ⟨⟨_, h2, _⟩, _, _, _, h4, _⟩ := h
      have : st.regs 4 = n := by omega
      simp [Expr.eval, BinOp.eval, h2, this, h0w])
    (in1Body_triple hw i) n

/-- **Phase 1, storing tail.** -/
theorem tail1_triple (hF : Fam N n S) (hw : B + N + N + N * n + n + 2 < 2 ^ w) (i k : ℕ)
    (hik : i + 1 + k = N) :
    Triple w p ω (J1 N n B S i 0) tail1 (fun o st => o = .normal ∧ I1 N n B S k st) 18 := by
  obtain ⟨h0w, h1w⟩ := pow_pos' hw
  have hb := TreeDP.triple_seq_store (w := w) (p := p) (ω := ω) (a := eCard (.reg 0))
    (e := .reg 5) (TreeDP.triple_seq_store (a := eRep (.reg 0)) (e := .reg 6)
      (triple_assign 0 (.bin .add (.reg 0) (.const 1))
        (fun o st => o = .normal ∧ I1 N n B S k st)))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size, eCard, eRep])
  rintro st ⟨⟨h1, h2, h3, hbits⟩, h0, hiN, hD, h4, h5, h6, h6n⟩
  have hfil : (S i).filter (· < st.regs 4) = S i :=
    filter_true_of_mem fun x hx => by have := lt_of_mem hF hiN hx; omega
  rw [hfil] at h5
  have hpos : 0 < st.regs 5 := by rw [h5]; exact card_pos.2 (hF.ne i hiN)
  have hri := h6 hpos
  have b1 : B + i < 2 ^ w := by omega
  have b2 : B + N < 2 ^ w := by omega
  have b3 : B + N + i < 2 ^ w := by omega
  have b4 : i + 1 < 2 ^ w := by omega
  refine ⟨B + i, st.regs 5, by simp [Expr.eval, BinOp.eval, eCard, h0, h3, b1], by simp [Expr.eval],
    B + N + i, st.regs 6, by simp [Expr.eval, BinOp.eval, eRep, h0, h1, h3, b2, b3],
    by simp [Expr.eval], i + 1, by simp [Expr.eval, BinOp.eval, h0, b4, h1w], rfl, ?_⟩
  refine ⟨⟨by simp [h1], by simp [h2], by simp [h3], fun j hj v hv => ?_⟩, by simp; omega,
    fun j hj => ?_⟩
  · have := hbits j hj v hv
    simp only [Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact this
  · simp only [Function.update_self] at hj
    simp only [Function.update_apply]
    rcases Nat.lt_or_ge j i with hji | hji
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hD j hji
    · have hje : j = i := by omega
      subst hje
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨h5, hri⟩

/-- **Phase 1, one set** (cost `≤ 38 n + 40`). -/
theorem out1_triple_at (hF : Fam N n S) (hw : B + N + N + N * n + n + 2 < 2 ^ w) (i k : ℕ)
    (hik : i + 1 + k = N) :
    Triple w p ω (fun st => Fr N n B S st ∧ st.regs 0 = i ∧ D1 N B S i st) out1Body
      (fun o st => o = .normal ∧ I1 N n B S k st) (38 * n + 40) := by
  obtain ⟨h0w, h1w⟩ := pow_pos' hw
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 4) (e := .const 0)
    (TreeDP.triple_seq_assign (r := 5) (e := .const 0) (TreeDP.triple_seq_assign (r := 6)
      (e := .const 0) (triple_seq (in1_triple (S := S) hw i) (tail1_triple hF hw i k hik))))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size]; omega)
  rintro st ⟨⟨h1, h2, h3, hbits⟩, h0, hD⟩
  refine ⟨0, by simp [Expr.eval, h0w], 0, by simp [Expr.eval, h0w], 0, by simp [Expr.eval, h0w],
    ⟨by simp [h1], by simp [h2], by simp [h3], hbits⟩, by simp [h0], by omega, hD,
    by simp, by simp, by simp, by simp⟩

/-- **Phase 1.** -/
theorem loop1_triple (hF : Fam N n S) (hw : B + N + N + N * n + n + 2 < 2 ^ w) :
    Triple w p ω (I1 N n B S N) loop1 (fun o st => o = .normal ∧ I1 N n B S 0 st)
      (N * (38 * n + 40 + 3 + 1) + 3 + 1) := by
  obtain ⟨h0w, h1w⟩ := pow_pos' hw
  exact triple_loop (I := I1 N n B S) (e := .bin .lt (.reg 0) (.reg 1)) (b := 38 * n + 40)
    (fun k st h => ⟨1, by
      obtain ⟨⟨h1, _⟩, h0, _⟩ := h
      have : st.regs 0 < N := by omega
      simp [Expr.eval, BinOp.eval, h1, this, h1w], one_ne_zero⟩)
    (fun st h => by
      obtain ⟨⟨h1, _⟩, h0, _⟩ := h
      have : st.regs 0 = N := by omega
      simp [Expr.eval, BinOp.eval, h1, this, h0w])
    (fun k st h => out1_triple_at hF hw (st.regs 0) k (by obtain ⟨_, h0, _⟩ := h; omega) st
      ⟨h.1, rfl, h.2.2⟩) N

/-- **Phase 2, one inner step.** -/
theorem in2Body_triple (hF : Fam N n S) (hw : B + N + N + N * n + n + 2 < 2 ^ w) (i k : ℕ) :
    Triple w p ω (J2 N n B S i (k + 1)) in2Body (fun o st => o = .normal ∧ J2 N n B S i k st)
      60 := by
  obtain ⟨h0w, h1w⟩ := pow_pos' hw
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 7) (e := eTest)
    (TreeDP.triple_seq_assign (r := 5) (e := .bin .add (.bin .mul (.reg 5)
        (.bin .sub (.const 1) (.reg 7))) (.bin .mul (.reg 4) (.reg 7)))
      (TreeDP.triple_seq_assign (r := 6) (e := .bin .add (.bin .mul (.reg 6)
          (.bin .sub (.const 1) (.reg 7))) (.bin .mul (.load (eCard (.reg 4))) (.reg 7)))
        (triple_assign 4 (.bin .add (.reg 4) (.const 1))
          (fun o st => o = .normal ∧ J2 N n B S i k st))))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size, eTest, eBit, eCard])
  rintro st ⟨⟨⟨h1, h2, h3, hbits⟩, hD1⟩, h0, hiN, hD2, h8, h9, h4, hB⟩
  have hjN : st.regs 4 < N := by omega
  have hr : st.regs 8 ∈ S i := by rw [h8]; exact (hD1 i hiN).2
  have hrn : st.regs 8 < n := lt_of_mem hF hiN hr
  have hcj : st.mem (B + st.regs 4) = (S (st.regs 4)).card := (hD1 _ hjN).1
  have hcjn := card_le_of_fam hF hjN
  have hbit := hbits (st.regs 4) hjN (st.regs 8) hrn
  have hstep := binv_step hF hjN hB
  have hbest : st.regs 5 < N ∧ st.regs 6 ≤ n + 1 := by
    rcases hB with ⟨hb1, hb2, -⟩ | ⟨-, -, hb3, hb4, -⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by have := card_le_of_fam hF (show st.regs 5 < N by omega); omega⟩
  have hin : st.regs 4 * n ≤ N * n := Nat.mul_le_mul_right n hjN.le
  have hiv := mul_add_lt hjN hrn
  have b1 : B + N < 2 ^ w := by omega
  have b2 : B + N + N < 2 ^ w := by omega
  have b3 : st.regs 4 * n < 2 ^ w := by omega
  have b4 : B + N + N + st.regs 4 * n < 2 ^ w := by omega
  have b5 : B + N + N + st.regs 4 * n + st.regs 8 < 2 ^ w := by omega
  have b6 : B + st.regs 4 < 2 ^ w := by omega
  have b7 : st.regs 4 + 1 < 2 ^ w := by omega
  have b8 : st.regs 4 < 2 ^ w := by omega
  have b9 : st.regs 5 < 2 ^ w := by omega
  have b10 : st.regs 6 < 2 ^ w := by omega
  have b11 : (S (st.regs 4)).card < 2 ^ w := by omega
  set c := ind (st.regs 8 ∈ S (st.regs 4)) * ind ((S i).card < (S (st.regs 4)).card) *
    ind ((S (st.regs 4)).card < st.regs 6) with hcdef
  have hc01 : c = 0 ∨ c = 1 := by
    simp only [hcdef, ind]; split_ifs <;> simp
  refine ⟨c, ?_, st.regs 5 * (1 - c) + st.regs 4 * c, ?_,
    st.regs 6 * (1 - c) + (S (st.regs 4)).card * c, ?_, st.regs 4 + 1, ?_, rfl, ?_⟩
  · simp only [hcdef, ind]
    by_cases ha : st.regs 8 ∈ S (st.regs 4) <;>
      by_cases hb' : (S i).card < (S (st.regs 4)).card <;>
      by_cases hc' : (S (st.regs 4)).card < st.regs 6 <;>
      simp [Expr.eval, BinOp.eval, eTest, eBit, eCard, h1, h2, h3, h9, hcj, hbit, ha, hb', hc',
        b1, b2, b3, b4, b5, b6, h1w, h0w]
  · rcases hc01 with hc | hc <;> simp [Expr.eval, BinOp.eval, hc, b8, b9, h1w, h0w]
  · rcases hc01 with hc | hc <;>
      simp [Expr.eval, BinOp.eval, eCard, hc, h3, hcj, b6, b10, b11, h1w, h0w]
  · simp [Expr.eval, BinOp.eval, b7, h1w]
  · refine ⟨⟨⟨by simp [h1], by simp [h2], by simp [h3], hbits⟩, hD1⟩, by simp [h0], hiN, hD2,
      by simp [h8], by simp [h9], by simp; omega, ?_⟩
    simpa [Function.update_apply] using hstep

/-- **Phase 2, inner loop** (cost `≤ 64 N + 4`). -/
theorem in2_triple (hF : Fam N n S) (hw : B + N + N + N * n + n + 2 < 2 ^ w) (i : ℕ) :
    Triple w p ω (J2 N n B S i N) in2 (fun o st => o = .normal ∧ J2 N n B S i 0 st)
      (N * (60 + 3 + 1) + 3 + 1) := by
  obtain ⟨h0w, h1w⟩ := pow_pos' hw
  exact triple_loop (I := J2 N n B S i) (e := .bin .lt (.reg 4) (.reg 1)) (b := 60)
    (fun k st h => ⟨1, by
      obtain ⟨⟨⟨h1, _⟩, _⟩, _, _, _, _, _, h4, _⟩ := h
      have : st.regs 4 < N := by omega
      simp [Expr.eval, BinOp.eval, h1, this, h1w], one_ne_zero⟩)
    (fun st h => by
      obtain ⟨⟨⟨h1, _⟩, _⟩, _, _, _, _, _, h4, _⟩ := h
      have : st.regs 4 = N := by omega
      simp [Expr.eval, BinOp.eval, h1, this, h0w])
    (in2Body_triple hF hw i) N

/-- **Phase 2, storing tail.** -/
theorem tail2_triple (hF : Fam N n S) (hw : B + N + N + N * n + n + 2 < 2 ^ w)
    (hBN : N + N ≤ B) (i k : ℕ) (hik : i + 1 + k = N) :
    Triple w p ω (J2 N n B S i 0) tail2 (fun o st => o = .normal ∧ I2 N n B S k st) 10 := by
  obtain ⟨h0w, h1w⟩ := pow_pos' hw
  have hb := TreeDP.triple_seq_store (w := w) (p := p) (ω := ω) (a := .bin .add (.reg 1) (.reg 0))
    (e := .reg 5) (triple_assign 0 (.bin .add (.reg 0) (.const 1))
      (fun o st => o = .normal ∧ I2 N n B S k st))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size])
  rintro st ⟨⟨⟨h1, h2, h3, hbits⟩, hD1⟩, h0, hiN, hD2, h8, h9, h4, hB⟩
  have hr : st.regs 8 ∈ S i := by rw [h8]; exact (hD1 i hiN).2
  have h4' : st.regs 4 = N := by omega
  rw [h4'] at hB
  have hspec := spec_of_final hF hiN hr hB
  have b1 : N + i < 2 ^ w := by omega
  have b2 : i + 1 < 2 ^ w := by omega
  refine ⟨N + i, st.regs 5, by simp [Expr.eval, BinOp.eval, h0, h1, b1], by simp [Expr.eval],
    i + 1, by simp [Expr.eval, BinOp.eval, h0, b2, h1w], rfl, ?_⟩
  refine ⟨⟨⟨by simp [h1], by simp [h2], by simp [h3], fun j hj v hv => ?_⟩, fun j hj => ?_⟩,
    by simp; omega, fun i' hi' => ?_⟩
  · simp only [Function.update_apply]
    rw [ite_eq_right (by omega)]
    exact hbits j hj v hv
  · simp only [Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hD1 j hj
  · simp only [Function.update_self] at hi'
    simp only [Function.update_apply]
    rcases Nat.lt_or_ge i' i with hii | hii
    · rw [ite_eq_right (by omega)]
      exact hD2 i' hii
    · have hie : i' = i := by omega
      subst hie
      rw [ite_eq_left rfl]
      exact hspec

/-- **Phase 2, one node** (cost `≤ 64 N + 50`). -/
theorem out2_triple_at (hF : Fam N n S) (hw : B + N + N + N * n + n + 2 < 2 ^ w)
    (hBN : N + N ≤ B) (i k : ℕ) (hik : i + 1 + k = N) :
    Triple w p ω (fun st => P2 N n B S st ∧ st.regs 0 = i ∧ D2 N S i st) out2Body
      (fun o st => o = .normal ∧ I2 N n B S k st) (64 * N + 50) := by
  obtain ⟨h0w, h1w⟩ := pow_pos' hw
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 8)
    (e := .load (eRep (.reg 0)))
    (TreeDP.triple_seq_assign (r := 9) (e := .load (eCard (.reg 0)))
      (TreeDP.triple_seq_assign (r := 5) (e := .reg 0)
        (TreeDP.triple_seq_assign (r := 6) (e := .bin .add (.reg 2) (.const 1))
          (TreeDP.triple_seq_assign (r := 4) (e := .const 0)
            (triple_seq (in2_triple hF hw i) (tail2_triple hF hw hBN i k hik))))))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size, eRep, eCard]; omega)
  rintro st ⟨⟨⟨h1, h2, h3, hbits⟩, hD1⟩, h0, hD2⟩
  have hiN : i < N := by omega
  have b1 : B + N < 2 ^ w := by omega
  have b2 : B + N + i < 2 ^ w := by omega
  have b3 : B + i < 2 ^ w := by omega
  have b4 : n + 1 < 2 ^ w := by omega
  refine ⟨st.mem (B + N + i), by simp [Expr.eval, BinOp.eval, eRep, h0, h1, h3, b1, b2],
    (S i).card, by simp [Expr.eval, BinOp.eval, eCard, h0, h3, b3, (hD1 i hiN).1],
    i, by simp [Expr.eval, h0], n + 1, by simp [Expr.eval, BinOp.eval, h2, b4, h1w],
    0, by simp [Expr.eval, h0w], ?_⟩
  refine ⟨⟨⟨by simp [h1], by simp [h2], by simp [h3], hbits⟩, hD1⟩, by simp [h0], hiN, hD2,
    by simp, by simp, by simp, ?_⟩
  simp only [Function.update_apply]
  simp only [show (5 : ℕ) ≠ 4 by norm_num, show (6 : ℕ) ≠ 4 by norm_num,
    show (8 : ℕ) ≠ 4 by norm_num, show (8 : ℕ) ≠ 5 by norm_num,
    show (8 : ℕ) ≠ 6 by norm_num, ↓reduceIte]
  exact Or.inl ⟨rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

/-- **Phase 2.** -/
theorem loop2_triple (hF : Fam N n S) (hw : B + N + N + N * n + n + 2 < 2 ^ w)
    (hBN : N + N ≤ B) :
    Triple w p ω (I2 N n B S N) loop2 (fun o st => o = .normal ∧ I2 N n B S 0 st)
      (N * (64 * N + 50 + 3 + 1) + 3 + 1) := by
  obtain ⟨h0w, h1w⟩ := pow_pos' hw
  exact triple_loop (I := I2 N n B S) (e := .bin .lt (.reg 0) (.reg 1)) (b := 64 * N + 50)
    (fun k st h => ⟨1, by
      obtain ⟨⟨⟨h1, _⟩, _⟩, h0, _⟩ := h
      have : st.regs 0 < N := by omega
      simp [Expr.eval, BinOp.eval, h1, this, h1w], one_ne_zero⟩)
    (fun st h => by
      obtain ⟨⟨⟨h1, _⟩, _⟩, h0, _⟩ := h
      have : st.regs 0 = N := by omega
      simp [Expr.eval, BinOp.eval, h1, this, h0w])
    (fun k st h => out2_triple_at hF hw hBN (st.regs 0) k (by obtain ⟨_, h0, _⟩ := h; omega) st
      ⟨h.1, rfl, h.2.2⟩) N

/-- **The hierarchy program.** For a laminar family of `N` distinct nonempty subsets of
`{0, …, n − 1}` given as bitmaps, `hierProg` halts with `Spec i (mem (N + i))` for every `i < N`
(the stored index is the minimal strict superset of `S i`, or `i` if there is none), leaving the
bitmaps intact; cost `≤ 38 N n + 64 N² + 98 N + 15`. -/
theorem hierProg_triple (hF : Fam N n S) (hw : B + N + N + N * n + n + 2 < 2 ^ w)
    (hBN : N + N ≤ B) :
    Triple w p ω (Fr N n B S) hierProg
      (fun o st => o = .normal ∧ Fr N n B S st ∧ ∀ i < N, Spec N S i (st.mem (N + i)))
      (38 * N * n + 64 * N * N + 98 * N + 15) := by
  obtain ⟨h0w, h1w⟩ := pow_pos' hw
  have h2 := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 0) (e := .const 0)
    (loop2_triple hF hw hBN)
  refine triple_conseq (TreeDP.triple_seq_assign (r := 0) (e := .const 0)
    (triple_seq (triple_conseq (loop1_triple (p := p) (ω := ω) hF hw) (fun _ h => h) ?_ le_rfl)
      h2)) ?_ ?_ ?_
  · rintro o st ⟨ho, ⟨hFr, h0, hD⟩⟩
    refine ⟨ho, 0, by simp [Expr.eval, h0w], ?_⟩
    obtain ⟨g1, g2, g3, gb⟩ := hFr
    have h0' : st.regs 0 = N := by omega
    rw [h0'] at hD
    exact ⟨⟨⟨by simp [g1], by simp [g2], by simp [g3], gb⟩, hD⟩, by simp,
      fun i' hi' => by simp at hi'⟩
  · rintro st ⟨g1, g2, g3, gb⟩
    exact ⟨0, by simp [Expr.eval, h0w], ⟨by simp [g1], by simp [g2], by simp [g3], gb⟩, by simp,
      fun j hj => by simp at hj⟩
  · rintro o st ⟨ho, ⟨hFr, -⟩, h0, hD2⟩
    exact ⟨ho, hFr, fun i hi => hD2 i (by omega)⟩
  · simp only [Expr.size]
    nlinarith

end Prog

/-! ### The hierarchy of a laminar family of vertex sets -/

section FamTree

variable {n : ℕ} (L : Finset (Finset (Fin n)))

/-- The members of `fam L`, numbered as in `famTree`, as sets of element numbers. -/
noncomputable def encS (j : ℕ) : Finset ℕ :=
  if h : j < hN L then (nodeSet L ⟨j, h⟩).map Fin.valEmbedding else ∅

lemma encS_fin (j : Fin (hN L)) : encS L j = (nodeSet L j).map Fin.valEmbedding := by
  simp [encS, j.2]

variable {L}

lemma fam_encS (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty) (hn : 0 < n) :
    Fam (hN L) n (encS L) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun a ha b hb => ?_, fun a ha b hb hab => ?_⟩
  · rw [encS_fin L ⟨j, hj⟩]
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact mem_range.2 y.2
  · rw [encS_fin L ⟨j, hj⟩, map_nonempty]
    rcases mem_insert.1 (nodeSet_mem L ⟨j, hj⟩) with h | h
    · rw [h]; exact ⟨⟨0, hn⟩, mem_univ _⟩
    · exact hne _ h
  · rw [encS_fin L ⟨a, ha⟩, encS_fin L ⟨b, hb⟩, map_subset_map, map_subset_map, disjoint_map]
    exact laminar_fam hL _ (nodeSet_mem L _) _ (nodeSet_mem L _)
  · rw [encS_fin L ⟨a, ha⟩, encS_fin L ⟨b, hb⟩, map_inj] at hab
    have := nodeSet_inj L hab
    exact congrArg Fin.val this

/-- **The specification determines `famTree`'s parent.** -/
lemma spec_parent (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty) (i : Fin (hN L)) {q : ℕ}
    (h : Spec (hN L) (encS L) i q) : q = ((famTree L hL hne).parent i : ℕ) := by
  obtain ⟨hq, h⟩ := h
  have hss : ∀ a b : Fin (hN L), encS L a ⊂ encS L b ↔ nodeSet L a ⊂ nodeSet L b := by
    intro a b; rw [encS_fin, encS_fin, map_ssubset_map]
  have hsub : ∀ a b : Fin (hN L), encS L a ⊆ encS L b ↔ nodeSet L a ⊆ nodeSet L b := by
    intro a b; rw [encS_fin, encS_fin, map_subset_map]
  change q = (fParent L i : ℕ)
  by_cases hu : nodeSet L i = univ
  · have hpi : fParent L i = i := by unfold fParent; simp [hu]
    rw [hpi]
    rcases h with ⟨rfl, -⟩ | ⟨hs, -⟩
    · rfl
    · exfalso
      rw [show (q : ℕ) = ((⟨q, hq⟩ : Fin (hN L)) : ℕ) from rfl, hss, hu] at hs
      exact hs.2 (subset_univ _)
  · rcases h with ⟨-, hno⟩ | ⟨hs, hmin⟩
    · exfalso
      have hr := hno (fRoot L) (fRoot L).2
      rw [show ((fRoot L : Fin (hN L)) : ℕ) = ((fRoot L : Fin (hN L)) : ℕ) from rfl, hss] at hr
      apply hr
      rw [fRoot, nodeSet_nodeOf]
      exact ssubset_univ_iff.2 hu
    · set q' : Fin (hN L) := ⟨q, hq⟩
      rw [show (q : ℕ) = (q' : ℕ) from rfl, hss] at hs
      obtain ⟨hP, hPmin⟩ := pick_spec (above_nonempty (L := L) hu)
      have hPf := mem_filter.1 hP
      set j0 := nodeOf L (pick (above L (nodeSet L i))) hPf.1
      have hj0 : nodeSet L j0 = pick (above L (nodeSet L i)) := nodeSet_nodeOf _ _ _
      have h1 := hmin j0 j0.2 (by rw [hss, hj0]; exact hPf.2)
      rw [show (q : ℕ) = (q' : ℕ) from rfl, hsub, hj0] at h1
      have h2 := hPmin _ (mem_filter.2 ⟨nodeSet_mem L q', hs⟩)
      have heq : nodeSet L q' = pick (above L (nodeSet L i)) := eq_of_subset_of_card_le h1 h2
      rw [fParent_of_ne hu]
      have : nodeOf L (pick (above L (nodeSet L i))) (above_subset _ hP) = q' :=
        (nodeOf_eq_iff L).2 heq.symm
      rw [this]

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {B : ℕ}

/-- **The hierarchy's parent array on the machine.** With the members of `fam L` (Lemma 5.7's
laminar family plus `univ`) given as bitmaps in the numbering of `famTree`, `hierProg` writes
`famTree`'s parent array at `N + u`. -/
theorem hierProg_famTree (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty) (hn : 0 < n)
    (hw : B + hN L + hN L + hN L * n + n + 2 < 2 ^ w) (hBN : hN L + hN L ≤ B) :
    Triple w p ω (fun st => st.regs 1 = hN L ∧ st.regs 2 = n ∧ st.regs 3 = B ∧
        ∀ (j : Fin (hN L)) (v : Fin n),
          st.mem (B + hN L + hN L + j * n + v) = if v ∈ nodeSet L j then 1 else 0)
      hierProg
      (fun o st => o = .normal ∧ st.regs 1 = hN L ∧
        ∀ u : Fin (hN L), st.mem (hN L + u) = (famTree L hL hne).parent u)
      (38 * hN L * n + 64 * hN L * hN L + 98 * hN L + 15) := by
  refine triple_conseq (hierProg_triple (fam_encS hL hne hn) hw hBN) ?_ ?_ le_rfl
  · rintro st ⟨g1, g2, g3, gb⟩
    refine ⟨g1, g2, g3, fun j hj v hv => ?_⟩
    have := gb ⟨j, hj⟩ ⟨v, hv⟩
    simp only at this
    rw [this, encS_fin L ⟨j, hj⟩]
    have hiff : ((⟨v, hv⟩ : Fin n) ∈ nodeSet L ⟨j, hj⟩) ↔
        (v ∈ (nodeSet L ⟨j, hj⟩).map Fin.valEmbedding) := by
      rw [mem_map]
      constructor
      · intro h; exact ⟨_, h, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rfl
  · rintro o st ⟨ho, ⟨g1, -⟩, hsp⟩
    exact ⟨ho, g1, fun u => spec_parent hL hne u (hsp u u.2)⟩

/-- The hierarchy program followed by the topological order. -/
def hierTopo : Stmt := .seq hierProg (.seq (.assign 0 (.const 0)) TopoOrder.topoProg)

/-- **The hierarchy layout on the machine.** From the bitmaps of the members of `fam L`, the
machine builds the parent array of `famTree` and a topological order of it: the postcondition is
exactly the layout assumed by `evalProg_family` (`TreeDP.Layout` with `TreeDP.Topo`). Cost
`O(N n + N²)`. -/
theorem hierTopo_triple (hL : Laminar L) (hne : ∀ A ∈ L, A.Nonempty) (hn : 0 < n)
    (hw : B + hN L + hN L + hN L * n + n + 2 < 2 ^ w) (hBN : hN L + hN L ≤ B) :
    Triple w p ω (fun st => st.regs 1 = hN L ∧ st.regs 2 = n ∧ st.regs 3 = B ∧
        ∀ (j : Fin (hN L)) (v : Fin n),
          st.mem (B + hN L + hN L + j * n + v) = if v ∈ nodeSet L j then 1 else 0)
      hierTopo
      (fun o st => o = .normal ∧ ∃ σ : Fin (hN L) ≃ Fin (hN L),
        TreeDP.Layout (famTree L hL hne) σ st ∧ TreeDP.Topo (famTree L hL hne) σ)
      (38 * hN L * n + 64 * hN L * hN L + 249 * hN L + 49) := by
  have h4 : 4 * hN L + 2 < 2 ^ w := by omega
  have h0w : (0 : ℕ) < 2 ^ w := by omega
  have ht := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 0) (e := .const 0)
    (TopoOrder.topoProg_triple (T := famTree L hL hne) h4)
  have h := triple_seq (triple_conseq (hierProg_famTree (p := p) (ω := ω) hL hne hn hw hBN)
    (fun _ h => h) (fun o st ⟨ho, g1, gp⟩ => ⟨ho, 0, by simp [Expr.eval, h0w],
      by simp [g1], fun u => by simpa using gp u, by simp⟩) le_rfl) ht
  exact triple_cost_mono h (by simp [Expr.size]; omega)

end FamTree

end ExactMinCut.Section05.Hierarchy

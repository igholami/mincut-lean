import Mathlib
import ExactMinCut.Model.Programs.ConnectedComponents
import ExactMinCut.Section08.ForestProcess

/-!
# One event of the nested-partition process, as a verified machine program

Paper reference: §8.3 ("The conceptual process maintains `K` nested partitions … An initial-tree
representative is inserted into every partition. An ordinary occurrence joins only the first
partition separating its endpoints, and is discarded if no such partition exists.").

This file implements **one step** of `Section08.step` on the machine model (`Model/Machine.lean`)
and proves that it refines the mathematical step exactly, with explicit costs.

**Data representation** (graph `G` on vertices `Fin n` with edges `Fin m`, `K` partitions):
* the edge array: endpoints of edge `j` at word addresses `2j`, `2j+1` (`EdgesIn`);
* tree flags: `mem (T + f) = 1 ↔ f ∈ tree` (`TreeRep`);
* accepted-occurrence flags (the forests' edge sets): `mem (A + i·m + f) = 1 ↔ f ∈ acc i` for
  `i < K` (`AccRep`);
* partition labels (quick-find): `mem (B + i·n + x) = mem (B + i·n + y) ↔ joinedAt i x y` for
  `i < K` (`LabRep`).
`Enc G K B A T st mem` bundles the four. The layout `2m ≤ T`, `T + m ≤ A`, `A + K·m ≤ B`,
`B + (K+1)·n < 2^w` keeps the regions disjoint and every address a word.

**Registers.** `0 = n`, `1 = m`, `10 = B`, `11 = K`, `12 = A`, `13 = T`, `14 = e` (the event's
edge). Scratch: `2, 4, 5, 6, 15, 16, 17`; every other register is preserved.

**Programs.**
* `treeProg` (initial-tree insertion of `e`): set the tree flag, then in every partition merge the
  label class of `v` into that of `u` (`(u, v)` the ends of `e`).
* `occProg` (ordinary occurrence of `e`): scan `i = 0, 1, …` while `i < K` and the labels of `u`
  and `v` agree in partition `i`; if the scan stops at `i < K`, set the flag of `e` in forest `i`
  and merge in partition `i` only; otherwise do nothing.

**Results.**
* `treeProg_triple`: from a state encoding `S`, `treeProg` halts normally in a state encoding
  `step G K S (.tree e)`, preserving the non-scratch registers, at cost `≤ K(21n + 39) + 30`.
* `occProg_triple`: the same for `step G K S (.occ e)`, at cost `≤ 26K + 21n + 90`.
* `step_occ_spec`: the mathematical step for an occurrence, restated through the least separating
  index (used to match the scan).

Quick-find makes a merge cost `O(n)`; the near-linear union–find of the paper's running-time
analysis is not implemented here. Running a whole event list (and the per-cell event generation)
is not covered.
-/

namespace ExactMinCut.Section08.StepProgram

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08 Finset

/-! ### The mathematical occurrence step through the least separating index -/

open Classical in
/-- An occurrence of `e` is accepted at the least index `i < K` whose partition separates its
ends (and discarded when there is none, `i = K`). -/
lemma step_occ_spec {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (K : ℕ) (S : PState E) (e : E) :
    ∃ i ≤ K, (∀ j < i, joinedAt G S j (G.ends e).1 (G.ends e).2) ∧
      (i < K → ¬ joinedAt G S i (G.ends e).1 (G.ends e).2) ∧
      step G K S (.occ e) = if i < K then
        { S with acc := Function.update S.acc i (insert e (S.acc i)) } else S := by
  by_cases h : ∃ i, i < K ∧ ¬ joinedAt G S i (G.ends e).1 (G.ends e).2
  · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun j hj => ?_, fun _ => (Nat.find_spec h).2, ?_⟩
    · by_contra hc
      exact Nat.find_min h hj ⟨lt_trans hj (Nat.find_spec h).1, hc⟩
    · rw [ite_eq_left ((Nat.find_spec h).1), step, dite_eq_left (h)]
  · refine ⟨K, le_rfl, fun j hj => ?_, fun h' => absurd h' (lt_irrefl K), ?_⟩
    · by_contra hc; exact h ⟨j, hj, hc⟩
    · rw [ite_eq_right ((lt_irrefl K)), step, dite_eq_right (h)]

/-! ### Address arithmetic -/

lemma blk_lt {i j m x : ℕ} (hij : i < j) (hx : x < m) : i * m + x < j * m := by
  have h := Nat.mul_le_mul_right m (show i + 1 ≤ j from hij)
  rw [add_mul, one_mul] at h; omega

lemma blk_eq_iff {i j m x y : ℕ} (hx : x < m) (hy : y < m) :
    i * m + x = j * m + y ↔ i = j ∧ x = y := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hij | rfl | hij
    · have := blk_lt (j := j) hij hx; omega
    · omega
    · have := blk_lt (j := i) hij hy; omega
  · rintro ⟨rfl, rfl⟩; rfl

lemma blk_mem_iff {i j m x : ℕ} (hx : x < m) :
    (j * m ≤ i * m + x ∧ i * m + x < j * m + m) ↔ i = j := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · have := blk_lt (j := j) hij hx; omega
    · rfl
    · have h := Nat.mul_le_mul_right m (show j + 1 ≤ i from hij)
      rw [add_mul, one_mul] at h; omega
  · rintro rfl; omega

/-- Relabelling block `j` reads, at block `i`, the merged label when `i = j` and the old label
otherwise. -/
lemma relMem_blk (M : ℕ → ℕ) (B n j a b i x : ℕ) (hx : x < n) :
    relMem M (B + j * n) a b n (B + i * n + x) =
      if i = j then (if M (B + i * n + x) = b then a else M (B + i * n + x))
      else M (B + i * n + x) := by
  by_cases hij : i = j
  · subst hij
    simp only [relMem]
    rw [ite_eq_left trivial]
    by_cases hb : M (B + i * n + x) = b
    · have hc : B + i * n ≤ B + i * n + x ∧ B + i * n + x < B + i * n + n ∧
          M (B + i * n + x) = b := ⟨by omega, by omega, hb⟩
      rw [ite_eq_left hc, ite_eq_left hb]
    · have hc : ¬ (B + i * n ≤ B + i * n + x ∧ B + i * n + x < B + i * n + n ∧
          M (B + i * n + x) = b) := fun h => hb h.2.2
      rw [ite_eq_right hc, ite_eq_right hb]
  · have hc : ¬ (B + j * n ≤ B + i * n + x ∧ B + i * n + x < B + j * n + n ∧
        M (B + i * n + x) = b) := fun h =>
      hij ((blk_mem_iff hx).1 ⟨by omega, by omega⟩)
    simp only [relMem]
    rw [ite_eq_right hc, ite_eq_right hij]

lemma relMem_below (M : ℕ → ℕ) {B' a b n x : ℕ} (hx : x < B') : relMem M B' a b n x = M x := by
  simp only [relMem]; rw [ite_eq_right ((fun h => by omega))]

/-! ### Representation -/

variable {n m : ℕ}

/-- Partition labels: block `i` of the label array represents `J i`. -/
def LabRep (K B : ℕ) (J : ℕ → Fin n → Fin n → Prop) (mem : ℕ → ℕ) : Prop :=
  ∀ i < K, ∀ x y : Fin n, mem (B + i * n + x) = mem (B + i * n + y) ↔ J i x y

/-- Accepted-occurrence flags (the edge sets of the `K` forests). -/
def AccRep (K A : ℕ) (acc : ℕ → Finset (Fin m)) (mem : ℕ → ℕ) : Prop :=
  ∀ i < K, ∀ f : Fin m, mem (A + i * m + f) = 1 ↔ f ∈ acc i

/-- Initial-tree flags. -/
def TreeRep (T : ℕ) (tree : Finset (Fin m)) (mem : ℕ → ℕ) : Prop :=
  ∀ f : Fin m, mem (T + f) = 1 ↔ f ∈ tree

/-- The memory encodes the process state `st`. -/
def Enc (G : Multigraph (Fin n) (Fin m)) (K B A T : ℕ) (st : PState (Fin m)) (mem : ℕ → ℕ) :
    Prop :=
  EdgesIn G mem ∧ LabRep K B (joinedAt G st) mem ∧ AccRep K A st.acc mem ∧ TreeRep T st.tree mem

/-- The memory layout: edge array, tree flags, forest flags and labels in disjoint regions. -/
def Layout (w n m K B A T : ℕ) : Prop :=
  2 * m ≤ T ∧ T + m ≤ A ∧ A + K * m ≤ B ∧ B + (K + 1) * n < 2 ^ w

/-- The parameter registers. -/
def Regs (n m K B A T e : ℕ) (regs : ℕ → ℕ) : Prop :=
  regs 0 = n ∧ regs 1 = m ∧ regs 10 = B ∧ regs 11 = K ∧ regs 12 = A ∧ regs 13 = T ∧ regs 14 = e

/-- Non-scratch registers. -/
def Keep (r : ℕ) : Prop :=
  r ≠ 2 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17

/-! ### The programs -/

/-- `B + i·n`, the base of partition `i`'s labels (`i` in register `17`). -/
def bbase : Expr := .bin .add (.reg 10) (.bin .mul (.reg 17) (.reg 0))

/-- `mem[2e]`, the first end of `e`. -/
def loadU : Expr := .load (.bin .mul (.const 2) (.reg 14))

/-- `mem[2e+1]`, the second end of `e`. -/
def loadV : Expr := .load (.bin .add (.bin .mul (.const 2) (.reg 14)) (.const 1))

/-- In partition `i`: merge the class of `v` (register `16`) into that of `u` (register `15`). -/
def blockRel : Stmt :=
  .seq (.assign 2 bbase) (.seq (.assign 5 (.load (.bin .add (.reg 2) (.reg 15))))
    (.seq (.assign 6 (.load (.bin .add (.reg 2) (.reg 16)))) relabel))

/-- One partition of a tree insertion. -/
def treeBody : Stmt := .seq blockRel (.assign 17 (.bin .add (.reg 17) (.const 1)))

/-- `while i < K: treeBody`. -/
def treeLoop : Stmt := .loop (.bin .lt (.reg 17) (.reg 11)) treeBody

/-- **Initial-tree insertion** of the edge in register `14`. -/
def treeProg : Stmt :=
  .seq (.store (.bin .add (.reg 13) (.reg 14)) (.const 1))
    (.seq (.assign 15 loadU) (.seq (.assign 16 loadV) (.seq (.assign 17 (.const 0)) treeLoop)))

/-- `[i < K] · [L_i(u) = L_i(v)]`. -/
def searchGuard : Expr :=
  .bin .mul (.bin .lt (.reg 17) (.reg 11))
    (.bin .eq (.load (.bin .add bbase (.reg 15))) (.load (.bin .add bbase (.reg 16))))

/-- Scan for the first partition separating `u` and `v`. -/
def searchLoop : Stmt := .loop searchGuard (.assign 17 (.bin .add (.reg 17) (.const 1)))

/-- `A + i·m + e`, the flag of `e` in forest `i`. -/
def accAddr : Expr := .bin .add (.bin .add (.reg 12) (.bin .mul (.reg 17) (.reg 1))) (.reg 14)

/-- Accept at index `i`: set the flag and merge in partition `i`. -/
def occAcc : Stmt := .seq (.store accAddr (.const 1)) blockRel

/-- **Ordinary occurrence** of the edge in register `14`. -/
def occProg : Stmt :=
  .seq (.assign 15 loadU) (.seq (.assign 16 loadV) (.seq (.assign 17 (.const 0))
    (.seq searchLoop (.cond (.bin .lt (.reg 17) (.reg 11)) occAcc .nop))))

/-! ### Merging inside one partition -/

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem blockRel_triple (st0 : State) {B i u v : ℕ} (hw : 1 < 2 ^ w) (h0 : st0.regs 0 = n)
    (h10 : st0.regs 10 = B) (h17 : st0.regs 17 = i) (h15 : st0.regs 15 = u)
    (h16 : st0.regs 16 = v) (hu : u < n) (hv : v < n) (hfit : B + i * n + n < 2 ^ w) :
    Triple w p ω (· = st0) blockRel
      (fun o st => o = .normal ∧
        ((∀ r, r ≠ 2 → r ≠ 4 → r ≠ 5 → r ≠ 6 → st.regs r = st0.regs r) ∧
        st.mem = relMem st0.mem (B + i * n) (st0.mem (B + i * n + u))
          (st0.mem (B + i * n + v)) n))
      (n * 21 + 30) := by
  set a := st0.mem (B + i * n + u)
  set b := st0.mem (B + i * n + v)
  let st1 : State := { st0 with regs := Function.update st0.regs 2 (B + i * n) }
  let st2 : State := { st1 with regs := Function.update st1.regs 5 a }
  let st3 : State := { st2 with regs := Function.update st2.regs 6 b }
  have hin : i * n < 2 ^ w := by omega
  have hbn : B + i * n < 2 ^ w := by omega
  have hbu : B + i * n + u < 2 ^ w := by omega
  have hbv : B + i * n + v < 2 ^ w := by omega
  have t1 : Triple w p ω (· = st0) (.assign 2 bbase) (fun o st => o = .normal ∧ st = st1) 6 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [bbase, Expr.size])
    subst hst
    exact ⟨B + i * n, by simp [bbase, Expr.eval, BinOp.eval, h10, h17, h0, hin, hbn], rfl, rfl⟩
  have t2 : Triple w p ω (· = st1) (.assign 5 (.load (.bin .add (.reg 2) (.reg 15))))
      (fun o st => o = .normal ∧ st = st2) 5 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst hst
    exact ⟨a, by simp [st1, Expr.eval, BinOp.eval, h15, hbu, a], rfl, rfl⟩
  have t3 : Triple w p ω (· = st2) (.assign 6 (.load (.bin .add (.reg 2) (.reg 16))))
      (fun o st => o = .normal ∧ st = st3) 5 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst hst
    exact ⟨b, by simp [st2, st1, Expr.eval, BinOp.eval, h16, hbv, b], rfl, rfl⟩
  have hR0 : st3.regs 0 = n := by simp [st3, st2, st1, h0]
  have hR2 : st3.regs 2 = B + i * n := by simp [st3, st2, st1]
  have hR5 : st3.regs 5 = a := by simp [st3, st2]
  have hR6 : st3.regs 6 = b := by simp [st3]
  have t4 := relabel_triple (p := p) (ω := ω) (M := st0.mem) (R := st3.regs) hw
    (by omega) hR0 hR2 hR5 hR6
  have t4' : Triple w p ω (· = st3) relabel
      (fun o st => o = .normal ∧ (∀ r, r ≠ 4 → st.regs r = st3.regs r) ∧
        st.mem = relMem st0.mem (B + i * n) a b n) (n * 21 + 7) :=
    triple_conseq t4 (fun st hst => by subst hst; exact ⟨fun _ _ => rfl, rfl⟩)
      (fun _ _ h => h) le_rfl
  refine triple_conseq (triple_seq t1 (triple_seq t2 (triple_seq t3 t4'))) (fun _ h => h)
    (fun o st h => ?_) (by omega)
  obtain ⟨ho, hr, hm⟩ := h
  refine ⟨ho, fun r h2 h4 h5 h6 => ?_, hm⟩
  rw [hr r h4]
  simp [st3, st2, st1, h2, h5, h6]

/-! ### Tree insertion -/

section Tree

variable (G : Multigraph (Fin n) (Fin m)) (K B A T : ℕ) (R : ℕ → ℕ) (S : PState (Fin m))
  (e : Fin m)

/-- Invariant of the tree loop with `k` partitions remaining: the first `K - k` partitions hold
the new connectivity, the others the old one. -/
def TInv (k : ℕ) (st : State) : Prop :=
  k ≤ K ∧ (∀ r, r ≠ 2 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 17 → st.regs r = R r) ∧
    st.regs 17 = K - k ∧ EdgesIn G st.mem ∧ AccRep K A S.acc st.mem ∧
    TreeRep T (insert e S.tree) st.mem ∧
    LabRep K B (fun i => if i < K - k then joinedAt G (step G K S (.tree e)) i
      else joinedAt G S i) st.mem

variable {G K B A T R S e}

/-- Joining by the inserted tree edge. -/
lemma joinedAt_tree (i : ℕ) (x y : Fin n) :
    joinedAt G (step G K S (.tree e)) i x y ↔
      G.Joined (insert e (S.tree ∪ S.acc i)) x y := by
  simp only [joinedAt, step, Finset.insert_union]

/-- Merging the classes of the ends of `e` in a label block representing `J` gives labels
representing `J` with `e` added. -/
lemma merge_rep (L : Fin n → ℕ) (F : Finset (Fin m))
    (hL : ∀ x y, L x = L y ↔ G.Joined F x y) (x y : Fin n) :
    ((if L x = L (G.ends e).2 then L (G.ends e).1 else L x) =
      (if L y = L (G.ends e).2 then L (G.ends e).1 else L y)) ↔
      G.Joined (insert e F) x y := by
  rw [relabel_iff L (G.Joined F) hL _ _ x y, joined_insert_iff]

theorem treeBody_triple (hw : 1 < 2 ^ w) (hL : Layout w n m K B A T) (hR0 : R 0 = n)
    (hR10 : R 10 = B) (hR15 : R 15 = (G.ends e).1) (hR16 : R 16 = (G.ends e).2) (k : ℕ) :
    Triple w p ω (TInv G K B A T R S e (k + 1)) treeBody
      (fun o st => o = .normal ∧ TInv G K B A T R S e k st) (n * 21 + 35) := by
  intro st0 hI
  obtain ⟨hk, hR, h17, hE, hA, hT, hLab⟩ := hI
  obtain ⟨hTm, hTA, hAB, hBw⟩ := hL
  set j := K - (k + 1) with hjdef
  have hjK : j < K := by omega
  have hjn : B + j * n + n < 2 ^ w := by
    have := Nat.mul_le_mul_right n hjK.le
    have h2 : (K + 1) * n = K * n + n := by ring
    omega
  set u := (G.ends e).1
  set v := (G.ends e).2
  have t1 := blockRel_triple (p := p) (ω := ω) st0 (B := B) (i := j) (u := u) (v := v) hw
    (by rw [hR 0 (by decide) (by decide) (by decide) (by decide) (by decide), hR0])
    (by rw [hR 10 (by decide) (by decide) (by decide) (by decide) (by decide), hR10]) h17
    (by rw [hR 15 (by decide) (by decide) (by decide) (by decide) (by decide), hR15])
    (by rw [hR 16 (by decide) (by decide) (by decide) (by decide) (by decide), hR16])
    u.2 v.2 hjn
  set M' := relMem st0.mem (B + j * n) (st0.mem (B + j * n + u)) (st0.mem (B + j * n + v)) n
    with hM'
  have hbelow : ∀ x, x < B → M' x = st0.mem x := fun x hx =>
    relMem_below _ (by omega)
  have t2 : Triple w p ω (fun st => (∀ r, r ≠ 2 → r ≠ 4 → r ≠ 5 → r ≠ 6 →
        st.regs r = st0.regs r) ∧ st.mem = M')
      (.assign 17 (.bin .add (.reg 17) (.const 1)))
      (fun o st => o = .normal ∧ TInv G K B A T R S e k st) 4 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨hr, hm⟩ := hst
    have hr17 : st.regs 17 = j := by
      rw [hr 17 (by decide) (by decide) (by decide) (by decide), h17]
    have hKm : K ≤ K * m := Nat.le_mul_of_pos_right K (Nat.pos_of_ne_zero (fun h => by
      subst h; exact e.elim0))
    have hlt : j + 1 < 2 ^ w := by omega
    refine ⟨j + 1, by simp [Expr.eval, BinOp.eval, hr17, hw, hlt], rfl, by omega,
      fun r h2 h4 h5 h6 h17' => ?_, by simp; omega, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_of_ne h17']
      rw [hr r h2 h4 h5 h6, hR r h2 h4 h5 h6 h17']
    · intro f
      have hf := f.2
      simp only [hm]
      rw [hbelow _ (by omega), hbelow _ (by omega)]
      exact hE f
    · intro i hi f
      have hf := f.2
      have := blk_lt (m := m) hi hf
      simp only [hm]
      rw [hbelow _ (by omega)]
      exact hA i hi f
    · intro f
      have hf := f.2
      simp only [hm]
      rw [hbelow _ (by omega)]
      exact hT f
    · intro i hi x y
      simp only [hm, hM']
      rw [relMem_blk _ _ _ _ _ _ _ _ x.2, relMem_blk _ _ _ _ _ _ _ _ y.2]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left (rfl), ite_eq_left (rfl)]
        have hold : ∀ x y : Fin n, st0.mem (B + j * n + x) = st0.mem (B + j * n + y) ↔
            G.Joined (S.tree ∪ S.acc j) x y := by
          intro x y
          rw [hLab j hjK x y]
          simp only [lt_irrefl, ite_false, joinedAt]
        have := merge_rep (G := G) (e := e) (fun z => st0.mem (B + j * n + z)) _ hold x y
        rw [this, show K - k = j + 1 by omega]
        simp only [show j < j + 1 by omega, ite_true, joinedAt_tree]
      · rw [ite_eq_right (hij), ite_eq_right (hij),
          hLab i hi x y]
        have hc : (i < j) ↔ (i < K - k) := by omega
        simp only [hc]
  have hall := triple_seq t1 t2
  obtain ⟨N, o, st', c, hex, hQ, hc⟩ := hall st0 rfl
  exact ⟨N, o, st', c, hex, hQ, by omega⟩

theorem treeLoop_triple (hw : 1 < 2 ^ w) (hL : Layout w n m K B A T) (hR0 : R 0 = n)
    (hR10 : R 10 = B) (hR11 : R 11 = K) (hR15 : R 15 = (G.ends e).1)
    (hR16 : R 16 = (G.ends e).2) (k : ℕ) :
    Triple w p ω (TInv G K B A T R S e k) treeLoop
      (fun o st => o = .normal ∧ TInv G K B A T R S e 0 st) (k * (n * 21 + 39) + 4) := by
  have h := triple_loop (I := TInv G K B A T R S e) (e := .bin .lt (.reg 17) (.reg 11))
    (b := n * 21 + 35) (fun k st hst => ?_) (fun st hst => ?_)
    (treeBody_triple (p := p) (ω := ω) hw hL hR0 hR10 hR15 hR16) k
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨hk, hr, h17, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    rw [eval_lt hw, h17, hr 11 (by decide) (by decide) (by decide) (by decide) (by decide), hR11]
    simp; omega
  · obtain ⟨-, hr, h17, -⟩ := hst
    rw [eval_lt hw, h17, hr 11 (by decide) (by decide) (by decide) (by decide) (by decide), hR11]
    simp

/-- **Initial-tree insertion refines the process step.** From a state whose memory encodes `S`
(and with the parameter registers and the layout), `treeProg` halts normally in a state encoding
`step G K S (.tree e)`, with every non-scratch register unchanged, at cost at most
`K(21n + 39) + 30`. -/
theorem treeProg_triple (st0 : State) (hw : 2 < 2 ^ w) (hL : Layout w n m K B A T)
    (hreg : Regs n m K B A T e st0.regs) (henc : Enc G K B A T S st0.mem) :
    Triple w p ω (· = st0) treeProg
      (fun o st => o = .normal ∧ (∀ r, Keep r → st.regs r = st0.regs r) ∧
        Enc G K B A T (step G K S (.tree e)) st.mem)
      (K * (n * 21 + 39) + 30) := by
  obtain ⟨h0, h1, h10, h11, h12, h13, h14⟩ := hreg
  obtain ⟨hE, hLab, hA, hT⟩ := henc
  have hL' := hL
  obtain ⟨hTm, hTA, hAB, hBw⟩ := hL
  have hw1 : 1 < 2 ^ w := by omega
  have he := e.2
  have hKn : B + K * n + n < 2 ^ w := by
    have h2 : (K + 1) * n = K * n + n := by ring
    omega
  set u := (G.ends e).1
  set v := (G.ends e).2
  let M1 := Function.update st0.mem (T + e) 1
  have hM1 : ∀ x, x ≠ T + e → M1 x = st0.mem x := fun x hx => Function.update_of_ne hx _ _
  let st1 : State := { st0 with mem := M1, touched := st0.touch (T + e) }
  let st2 : State := { st1 with regs := Function.update st1.regs 15 u }
  let st3 : State := { st2 with regs := Function.update st2.regs 16 v }
  let st4 : State := { st3 with regs := Function.update st3.regs 17 0 }
  have hu1 : M1 (2 * e) = u := by rw [hM1 _ (by omega)]; exact (hE e).1
  have hv1 : M1 (2 * e + 1) = v := by rw [hM1 _ (by omega)]; exact (hE e).2
  have t1 : Triple w p ω (· = st0) (.store (.bin .add (.reg 13) (.reg 14)) (.const 1))
      (fun o st => o = .normal ∧ st = st1) 5 := by
    refine triple_conseq (triple_store _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst hst
    refine ⟨T + e, 1, ?_, by simp [Expr.eval, hw1], rfl, rfl⟩
    have : T + (e : ℕ) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h13, h14, this]
  have t2 : Triple w p ω (· = st1) (.assign 15 loadU) (fun o st => o = .normal ∧ st = st2) 5 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [loadU, Expr.size])
    subst hst
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    exact ⟨u, by simp [loadU, st1, Expr.eval, BinOp.eval, h14, hw, this, hu1], rfl, rfl⟩
  have t3 : Triple w p ω (· = st2) (.assign 16 loadV) (fun o st => o = .normal ∧ st = st3) 7 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [loadV, Expr.size])
    subst hst
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    have h' : 2 * (e : ℕ) + 1 < 2 ^ w := by omega
    exact ⟨v, by simp [loadV, st2, st1, Expr.eval, BinOp.eval, h14, hw, hw1, this, h', hv1],
      rfl, rfl⟩
  have t4 : Triple w p ω (· = st3) (.assign 17 (.const 0))
      (fun o st => o = .normal ∧ TInv G K B A T st4.regs S e K st) 2 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst hst
    refine ⟨0, by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega], rfl, le_rfl, fun r _ _ _ _ _ => rfl, by simp, ?_, ?_,
      ?_, ?_⟩
    · intro f
      have hf := f.2
      simp only [st3, st2, st1]
      rw [hM1 _ (by omega), hM1 _ (by omega)]
      exact hE f
    · intro i hi f
      have hf := f.2
      have := blk_lt (m := m) hi hf
      simp only [st3, st2, st1]
      rw [hM1 _ (by omega)]
      exact hA i hi f
    · intro f
      simp only [st3, st2, st1, M1, Function.update_apply, Finset.mem_insert]
      by_cases hfe : f = e
      · subst hfe; simp
      · have : T + (f : ℕ) ≠ T + e := by
          intro h; exact hfe (Fin.ext (by omega))
        rw [ite_eq_right (this), hT f]
        simp [hfe]
    · intro i hi x y
      have hx := x.2
      have hy := y.2
      have hix := blk_lt (m := n) hi hx
      have hiy := blk_lt (m := n) hi hy
      simp only [st3, st2, st1]
      rw [hM1 _ (by omega), hM1 _ (by omega), hLab i hi x y]
      simp
  have hR0 : st4.regs 0 = n := by simp [st4, st3, st2, st1, h0]
  have hR10 : st4.regs 10 = B := by simp [st4, st3, st2, st1, h10]
  have hR11 : st4.regs 11 = K := by simp [st4, st3, st2, st1, h11]
  have hR15 : st4.regs 15 = u := by simp [st4, st3, st2]
  have hR16 : st4.regs 16 = v := by simp [st4, st3]
  have t5 := treeLoop_triple (p := p) (ω := ω) (S := S) hw1 hL' hR0 hR10 hR11 hR15 hR16 K
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4 t5)))
  refine triple_conseq hall (fun _ h => h) (fun o st h => ?_) (by omega)
  obtain ⟨ho, -, hr, -, hE', hA', hT', hLab'⟩ := h
  refine ⟨ho, fun r ⟨h2, h4, h5, h6, h15, h16, h17⟩ => ?_, hE', ?_, hA', hT'⟩
  · rw [hr r h2 h4 h5 h6 h17]
    simp [st4, st3, st2, st1, h15, h16, h17]
  · intro i hi x y
    rw [hLab' i hi x y]
    simp [hi]

end Tree

/-! ### Ordinary occurrence -/

section Occ

variable (G : Multigraph (Fin n) (Fin m)) (K B : ℕ) (R : ℕ → ℕ) (M : ℕ → ℕ) (istar : ℕ)

/-- Invariant of the scan with `k` steps remaining (it stops at `istar`). -/
def SInv (k : ℕ) (st : State) : Prop :=
  k ≤ istar ∧ (∀ r, r ≠ 17 → st.regs r = R r) ∧ st.regs 17 = istar - k ∧ st.mem = M

variable {G K B R M istar}

/-- The scan guard evaluates to `[i < K] · [L_i(u) = L_i(v)]`. -/
lemma eval_searchGuard {st : State} {i u v : ℕ} (hw : 1 < 2 ^ w) (h0 : st.regs 0 = n)
    (h10 : st.regs 10 = B) (h11 : st.regs 11 = K) (h17 : st.regs 17 = i)
    (h15 : st.regs 15 = u) (h16 : st.regs 16 = v) (hi : i ≤ K) (hu : u < n) (hv : v < n)
    (hfit : B + (K + 1) * n < 2 ^ w) :
    searchGuard.eval w st = some ((if i < K then 1 else 0) *
      (if st.mem (B + i * n + u) = st.mem (B + i * n + v) then 1 else 0)) := by
  have h1 := Nat.mul_le_mul_right n hi
  have h2 : (K + 1) * n = K * n + n := by ring
  have hin : i * n < 2 ^ w := by omega
  have hbn : B + i * n < 2 ^ w := by omega
  have hbu : B + i * n + u < 2 ^ w := by omega
  have hbv : B + i * n + v < 2 ^ w := by omega
  have hpos : 0 < 2 ^ w := by omega
  by_cases hc1 : i < K <;>
    by_cases hc2 : st.mem (B + i * n + u) = st.mem (B + i * n + v) <;>
    simp [searchGuard, bbase, Expr.eval, BinOp.eval, h0, h10, h11, h17, h15, h16, hin, hbn, hbu,
      hbv, hc1, hc2, hw, hpos]

theorem searchLoop_triple (hw : 1 < 2 ^ w) (hfit : B + (K + 1) * n < 2 ^ w) {u v : Fin n}
    (hR0 : R 0 = n) (hR10 : R 10 = B) (hR11 : R 11 = K) (hR15 : R 15 = u) (hR16 : R 16 = v)
    (hK : istar ≤ K)
    (hbefore : ∀ j < istar, M (B + j * n + u) = M (B + j * n + v))
    (hstop : istar < K → M (B + istar * n + u) ≠ M (B + istar * n + v)) (k : ℕ) :
    Triple w p ω (SInv R M istar k) searchLoop
      (fun o st => o = .normal ∧ SInv R M istar 0 st) (k * 26 + 22) := by
  have hbody : ∀ k, Triple w p ω (SInv R M istar (k + 1))
      (.assign 17 (.bin .add (.reg 17) (.const 1)))
      (fun o st => o = .normal ∧ SInv R M istar k st) 4 := by
    intro k
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨hk, hr, h17, hm⟩ := hst
    have hlt : istar - (k + 1) + 1 < 2 ^ w := by
      have := Nat.mul_le_mul_right n hK
      have h2 : (K + 1) * n = K * n + n := by ring
      have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact u.elim0)
      have : K ≤ K * n := Nat.le_mul_of_pos_right K hnpos
      omega
    refine ⟨istar - (k + 1) + 1, by simp [Expr.eval, BinOp.eval, h17, hw, hlt], rfl, by omega,
      fun r hr17 => ?_, by simp; omega, hm⟩
    simp [hr17, hr r hr17]
  have h := triple_loop (I := SInv R M istar) (e := searchGuard) (b := 4)
    (fun k st hst => ?_) (fun st hst => ?_) hbody k
  · exact triple_cost_mono h (by simp [searchGuard, bbase, Expr.size])
  · obtain ⟨hk, hr, h17, hm⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    rw [eval_searchGuard hw (by rw [hr 0 (by decide), hR0]) (by rw [hr 10 (by decide), hR10])
      (by rw [hr 11 (by decide), hR11]) h17 (by rw [hr 15 (by decide), hR15])
      (by rw [hr 16 (by decide), hR16]) (by omega) u.2 v.2 hfit, hm,
      hbefore _ (by omega)]
    simp; omega
  · obtain ⟨hk, hr, h17, hm⟩ := hst
    rw [eval_searchGuard hw (by rw [hr 0 (by decide), hR0]) (by rw [hr 10 (by decide), hR10])
      (by rw [hr 11 (by decide), hR11]) h17 (by rw [hr 15 (by decide), hR15])
      (by rw [hr 16 (by decide), hR16]) (by omega) u.2 v.2 hfit, hm]
    simp only [Nat.sub_zero]
    by_cases hlt : istar < K
    · rw [ite_eq_right ((hstop hlt))]; simp
    · rw [ite_eq_right (hlt)]; simp

end Occ

/-- **An ordinary occurrence refines the process step.** From a state whose memory encodes `S`
(and with the parameter registers and the layout), `occProg` halts normally in a state encoding
`step G K S (.occ e)`, with every non-scratch register unchanged, at cost at most
`26K + 21n + 90`. -/
theorem occProg_triple (G : Multigraph (Fin n) (Fin m)) {K B A T : ℕ} {S : PState (Fin m)}
    {e : Fin m} (st0 : State) (hw : 2 < 2 ^ w) (hL : Layout w n m K B A T)
    (hreg : Regs n m K B A T e st0.regs) (henc : Enc G K B A T S st0.mem) :
    Triple w p ω (· = st0) occProg
      (fun o st => o = .normal ∧ (∀ r, Keep r → st.regs r = st0.regs r) ∧
        Enc G K B A T (step G K S (.occ e)) st.mem)
      (K * 26 + n * 21 + 90) := by
  obtain ⟨h0, h1, h10, h11, h12, h13, h14⟩ := hreg
  obtain ⟨hE, hLab, hA, hT⟩ := henc
  obtain ⟨hTm, hTA, hAB, hBw⟩ := hL
  have hw1 : 1 < 2 ^ w := by omega
  have he := e.2
  set u := (G.ends e).1
  set v := (G.ends e).2
  obtain ⟨istar, hK, hbef, hst, hstep⟩ := step_occ_spec G K S e
  -- the scan's facts in terms of labels
  have hbefore : ∀ j < istar, st0.mem (B + j * n + u) = st0.mem (B + j * n + v) :=
    fun j hj => (hLab j (by omega) u v).2 (hbef j hj)
  have hstop : istar < K → st0.mem (B + istar * n + u) ≠ st0.mem (B + istar * n + v) :=
    fun h hc => hst h ((hLab istar h u v).1 hc)
  let st1 : State := { st0 with regs := Function.update st0.regs 15 u }
  let st2 : State := { st1 with regs := Function.update st1.regs 16 v }
  let st3 : State := { st2 with regs := Function.update st2.regs 17 0 }
  have t1 : Triple w p ω (· = st0) (.assign 15 loadU) (fun o st => o = .normal ∧ st = st1) 5 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [loadU, Expr.size])
    subst hst
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    exact ⟨u, by simp [loadU, Expr.eval, BinOp.eval, h14, hw, this, (hE e).1]; rfl, rfl, rfl⟩
  have t2 : Triple w p ω (· = st1) (.assign 16 loadV) (fun o st => o = .normal ∧ st = st2) 7 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [loadV, Expr.size])
    subst hst
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    have h' : 2 * (e : ℕ) + 1 < 2 ^ w := by omega
    exact ⟨v, by simp [loadV, st1, Expr.eval, BinOp.eval, h14, hw, hw1, this, h', (hE e).2]; rfl,
      rfl, rfl⟩
  have t3 : Triple w p ω (· = st2) (.assign 17 (.const 0))
      (fun o st => o = .normal ∧ SInv st3.regs st0.mem istar istar st) 2 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst hst
    refine ⟨0, by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega], rfl, le_rfl, fun r hr => ?_, by simp, rfl⟩
    simp [st3, hr]
  have hR0 : st3.regs 0 = n := by simp [st3, st2, st1, h0]
  have hR10 : st3.regs 10 = B := by simp [st3, st2, st1, h10]
  have hR11 : st3.regs 11 = K := by simp [st3, st2, st1, h11]
  have hR15 : st3.regs 15 = u := by simp [st3, st2, st1]
  have hR16 : st3.regs 16 = v := by simp [st3, st2]
  have t4 := searchLoop_triple (p := p) (ω := ω) hw1 hBw hR0 hR10 hR11 hR15 hR16 hK
    hbefore hstop istar
  -- the final conditional
  have hfinal : Triple w p ω (SInv st3.regs st0.mem istar 0)
      (.cond (.bin .lt (.reg 17) (.reg 11)) occAcc .nop)
      (fun o st => o = .normal ∧ (∀ r, Keep r → st.regs r = st0.regs r) ∧
        Enc G K B A T (step G K S (.occ e)) st.mem) (n * 21 + 44) := by
    intro sA hsA
    obtain ⟨-, hrA, h17A, hmA⟩ := hsA
    have hregA : ∀ r, r ≠ 17 → sA.regs r = st3.regs r := hrA
    have hg : (Expr.bin .lt (.reg 17) (.reg 11)).eval w sA =
        some (if istar < K then 1 else 0) := by
      rw [eval_lt hw1, h17A, hregA 11 (by decide), hR11]; simp
    by_cases hlt : istar < K
    · -- accept at `istar`
      rw [hstep, ite_eq_left (hlt)]
      have hacc : A + istar * m + e < B := by
        have := blk_lt (m := m) hlt he; omega
      let M1 := Function.update st0.mem (A + istar * m + e) 1
      have hM1 : ∀ x, x ≠ A + istar * m + e → M1 x = st0.mem x :=
        fun x hx => Function.update_of_ne hx _ _
      let sB : State := { sA with mem := M1, touched := sA.touch (A + istar * m + e) }
      have tS : Triple w p ω (· = sA) (.store accAddr (.const 1))
          (fun o st => o = .normal ∧ st = sB) 9 := by
        refine triple_conseq (triple_store _ _ _) (fun st hst => ?_) (fun _ _ h => h)
          (by simp [accAddr, Expr.size])
        subst hst
        have hm1 : istar * m < 2 ^ w := by omega
        have hm2 : A + istar * m < 2 ^ w := by omega
        have hm3 : A + istar * m + (e : ℕ) < 2 ^ w := by omega
        refine ⟨A + istar * m + e, 1, ?_, by simp [Expr.eval, hw1], rfl, by simp [sB, M1, hmA]⟩
        simp [accAddr, Expr.eval, BinOp.eval, hregA 12 (by decide), hregA 1 (by decide),
          hregA 14 (by decide), h17A, st3, st2, st1, h12, h1, h14, hm1, hm2, hm3]
      have hfitI : B + istar * n + n < 2 ^ w := by
        have := Nat.mul_le_mul_right n hlt.le
        have h2 : (K + 1) * n = K * n + n := by ring
        omega
      have tR := blockRel_triple (p := p) (ω := ω) sB (B := B) (i := istar) (u := u) (v := v)
        hw1 (by simp [sB, hregA 0 (by decide), hR0]) (by simp [sB, hregA 10 (by decide), hR10])
        (by simp [sB, h17A]) (by simp [sB, hregA 15 (by decide), hR15])
        (by simp [sB, hregA 16 (by decide), hR16]) u.2 v.2 hfitI
      have tA : Triple w p ω (fun st => st = sA ∧
          ∃ x, (Expr.bin .lt (.reg 17) (.reg 11)).eval w st = some x ∧ x ≠ 0) occAcc
          (fun o st => o = .normal ∧ (∀ r, Keep r → st.regs r = st0.regs r) ∧
            Enc G K B A T { S with acc := Function.update S.acc istar (insert e (S.acc istar)) }
              st.mem) (n * 21 + 40) := by
        refine triple_conseq (triple_seq tS tR) (fun st h => h.1) (fun o st h => ?_) (by omega)
        obtain ⟨ho, hr, hm⟩ := h
        set Mf := relMem sB.mem (B + istar * n) (sB.mem (B + istar * n + u))
          (sB.mem (B + istar * n + v)) n with hMf
        have hbelow : ∀ x, x < B → Mf x = M1 x := fun x hx => relMem_below _ (by omega)
        refine ⟨ho, fun r ⟨h2, h4, h5, h6, h15, h16, h17⟩ => ?_, ?_, ?_, ?_, ?_⟩
        · rw [hr r h2 h4 h5 h6]
          simp [sB, hregA r h17, st3, st2, st1, h15, h16, h17]
        · intro f
          have hf := f.2
          rw [hm, hbelow _ (by omega), hbelow _ (by omega), hM1 _ (by omega), hM1 _ (by omega)]
          exact hE f
        · intro i hi x y
          have hx := x.2
          have hy := y.2
          have hix := blk_lt (m := n) hi hx
          have hiy := blk_lt (m := n) hi hy
          rw [hm, hMf, relMem_blk _ _ _ _ _ _ _ _ x.2, relMem_blk _ _ _ _ _ _ _ _ y.2]
          have hsB : ∀ z : Fin n, sB.mem (B + i * n + z) = st0.mem (B + i * n + z) := by
            intro z
            have := blk_lt (m := n) hi z.2
            exact hM1 _ (by omega)
          have hsB' : ∀ z : Fin n, sB.mem (B + istar * n + z) = st0.mem (B + istar * n + z) := by
            intro z
            have := blk_lt (m := n) hlt z.2
            exact hM1 _ (by omega)
          by_cases hij : i = istar
          · subst hij
            rw [ite_eq_left (rfl), ite_eq_left (rfl),
              hsB x, hsB y, hsB' u, hsB' v]
            have hold : ∀ x y : Fin n, st0.mem (B + i * n + x) = st0.mem (B + i * n + y) ↔
                G.Joined (S.tree ∪ S.acc i) x y := fun x y => hLab i hi x y
            have := merge_rep (G := G) (e := e) (fun z => st0.mem (B + i * n + z)) _ hold x y
            rw [this]
            simp only [joinedAt, Function.update_self, Finset.union_insert]
          · rw [ite_eq_right (hij), ite_eq_right (hij),
              hsB x, hsB y, hLab i hi x y]
            simp only [joinedAt, Function.update_of_ne hij]
        · intro i hi f
          have hf := f.2
          have := blk_lt (m := m) hi hf
          rw [hm, hbelow _ (by omega)]
          simp only [M1, Function.update_apply]
          by_cases hif : i = istar ∧ f = e
          · obtain ⟨rfl, rfl⟩ := hif
            simp
          · have hne : A + i * m + (f : ℕ) ≠ A + istar * m + e := by
              intro h
              have h' : i * m + (f : ℕ) = istar * m + e := by omega
              rw [blk_eq_iff hf he] at h'
              exact hif ⟨h'.1, Fin.ext h'.2⟩
            rw [ite_eq_right (hne), hA i hi f]
            by_cases hi' : i = istar
            · subst hi'
              have hfe : f ≠ e := fun h => hif ⟨rfl, h⟩
              simp [hfe]
            · simp [hi']
        · intro f
          have hf := f.2
          rw [hm, hbelow _ (by omega), hM1 _ (by omega)]
          exact hT f
      have hc := triple_cond (P := (· = sA)) (e := .bin .lt (.reg 17) (.reg 11)) tA
        (triple_conseq (triple_nop (fun o st => o = .normal ∧
          (∀ r, Keep r → st.regs r = st0.regs r) ∧
          Enc G K B A T { S with acc := Function.update S.acc istar (insert e (S.acc istar)) }
            st.mem)) (fun st ⟨hs, h⟩ => by
              subst hs; rw [hg, ite_eq_left (hlt)] at h; cases h) (fun _ _ h => h) le_rfl)
        (fun st hst => by subst hst; exact ⟨_, hg⟩)
      obtain ⟨N, o, st', c, hex, hQ, hcst⟩ := hc sA rfl
      exact ⟨N, o, st', c, hex, hQ, by simp [Expr.size] at hcst; omega⟩
    · -- discard
      rw [hstep, ite_eq_right (hlt)]
      have tN : Triple w p ω (fun st => st = sA ∧ (Expr.bin .lt (.reg 17) (.reg 11)).eval w st =
          some 0) .nop
          (fun o st => o = .normal ∧ (∀ r, Keep r → st.regs r = st0.regs r) ∧
            Enc G K B A T S st.mem) 1 := by
        refine triple_conseq (triple_nop _) (fun st ⟨hs, _⟩ => ?_) (fun _ _ h => h) le_rfl
        subst hs
        refine ⟨rfl, fun r ⟨h2, h4, h5, h6, h15, h16, h17⟩ => ?_, ?_⟩
        · rw [hregA r h17]; simp [st3, st2, st1, h15, h16, h17]
        · rw [hmA]; exact ⟨hE, hLab, hA, hT⟩
      have hc := triple_cond (P := (· = sA)) (e := .bin .lt (.reg 17) (.reg 11))
        (s := occAcc) (B₁ := 0)
        (fun st ⟨hs, x, hx, hx0⟩ => by
          subst hs; rw [hg, ite_eq_right (hlt)] at hx; cases hx
          exact absurd rfl hx0) tN
        (fun st hst => by subst hst; exact ⟨_, hg⟩)
      obtain ⟨N, o, st', c, hex, hQ, hcst⟩ := hc sA rfl
      exact ⟨N, o, st', c, hex, hQ, by simp [Expr.size] at hcst; omega⟩
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4 hfinal)))
  refine triple_cost_mono hall ?_
  have : istar * 26 ≤ K * 26 := Nat.mul_le_mul_right 26 hK
  omega

end ExactMinCut.Section08.StepProgram

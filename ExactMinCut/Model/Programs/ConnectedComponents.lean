import Mathlib
import ExactMinCut.Model.Logic
import ExactMinCut.Graph.Components

/-!
# A verified machine program: connected-component labels

The first deterministic graph program verified against the machine model (`Model/Machine.lean`)
with the cost-annotated program logic (`Model/Logic.lean`).

**Input layout.** A multigraph `G` on vertices `Fin n` with edges `Fin m`. Edge `j` has its two
endpoints in word memory at addresses `2j` and `2j+1`. Registers: `0 = n`, `1 = m`, `2 = B` (the
base address of the label array, `B ≥ 2m`). Registers `3, 4, 5, 6` are scratch.

**Algorithm (quick-find relabelling).** Set `L[x] := x` for every vertex. For each edge
`j = (u, v)`: read `a := L[u]`, `b := L[v]` and replace every label equal to `b` by `a`. The
invariant after `k` edges is: `L[x] = L[y]` iff `x` and `y` are joined by the first `k` edges.

**Results.**
* `components_triple`: from any state holding the input (and word size with `2m + 2 < 2^w`,
  `B + n < 2^w`), the program halts normally, with
  - **correctness**: `mem (B + x) = mem (B + y) ↔ G.Joined univ x y` for all vertices `x, y`;
  - the edge array unchanged and registers `0, 1, 2` preserved;
  - **cost** at most `21nm + 36m + 14n + 15` unit operations (the bound is `O(nm)`; this is a
    simple first program, not the near-linear union–find).
* `relabel_iff`: the label-merging step, as a statement about label functions.
-/

namespace ExactMinCut.Model.Programs

open ExactMinCut.Model ExactMinCut.Graph Finset

/-! ### The program -/

/-- `while x < n: L[x] := x; x := x + 1`. -/
def initLoop : Stmt :=
  .loop (.bin .lt (.reg 4) (.reg 0))
    (.seq (.store (.bin .add (.reg 2) (.reg 4)) (.reg 4))
      (.assign 4 (.bin .add (.reg 4) (.const 1))))

/-- `x := 0; while x < n: L[x] := x; x := x + 1`. -/
def initLabels : Stmt := .seq (.assign 4 (.const 0)) initLoop

/-- `while x < n: (if L[x] = b then L[x] := a); x := x + 1`. -/
def relabelLoop : Stmt :=
  .loop (.bin .lt (.reg 4) (.reg 0))
    (.seq (.cond (.bin .eq (.load (.bin .add (.reg 2) (.reg 4))) (.reg 6))
        (.store (.bin .add (.reg 2) (.reg 4)) (.reg 5)) .nop)
      (.assign 4 (.bin .add (.reg 4) (.const 1))))

/-- `x := 0; relabelLoop`. -/
def relabel : Stmt := .seq (.assign 4 (.const 0)) relabelLoop

/-- One edge `j`: `a := L[mem[2j]]; b := L[mem[2j+1]]; relabel; j := j + 1`. -/
def edgeBody : Stmt :=
  .seq (.assign 5 (.load (.bin .add (.reg 2) (.load (.bin .mul (.const 2) (.reg 3))))))
    (.seq (.assign 6 (.load (.bin .add (.reg 2)
        (.load (.bin .add (.bin .mul (.const 2) (.reg 3)) (.const 1))))))
      (.seq relabel (.assign 3 (.bin .add (.reg 3) (.const 1)))))

/-- `while j < m: edgeBody`. -/
def mainLoop : Stmt := .loop (.bin .lt (.reg 3) (.reg 1)) edgeBody

/-- The whole program. -/
def components : Stmt := .seq initLabels (.seq (.assign 3 (.const 0)) mainLoop)

/-! ### Memory images -/

/-- Memory after initializing the first `i` labels. -/
def initMem (M : ℕ → ℕ) (B i : ℕ) : ℕ → ℕ :=
  fun a => if B ≤ a ∧ a < B + i then a - B else M a

/-- Memory after relabelling the first `i` labels (`b ↦ a`). -/
def relMem (M : ℕ → ℕ) (B a b i : ℕ) : ℕ → ℕ :=
  fun x => if B ≤ x ∧ x < B + i ∧ M x = b then a else M x

lemma initMem_zero (M : ℕ → ℕ) (B : ℕ) : initMem M B 0 = M := by
  funext x; simp only [initMem]; split_ifs <;> first | rfl | omega

lemma initMem_succ (M : ℕ → ℕ) (B i : ℕ) :
    Function.update (initMem M B i) (B + i) i = initMem M B (i + 1) := by
  funext x
  simp only [Function.update_apply, initMem]
  split_ifs <;> omega

lemma relMem_zero (M : ℕ → ℕ) (B a b : ℕ) : relMem M B a b 0 = M := by
  funext x; simp only [relMem]; split_ifs <;> first | rfl | omega

lemma relMem_read (M : ℕ → ℕ) (B a b i : ℕ) : relMem M B a b i (B + i) = M (B + i) := by
  simp only [relMem]; split_ifs <;> first | rfl | omega

lemma relMem_succ_eq (M : ℕ → ℕ) (B a b i : ℕ) (h : M (B + i) = b) :
    Function.update (relMem M B a b i) (B + i) a = relMem M B a b (i + 1) := by
  funext x
  by_cases hx : x = B + i
  · subst hx; simp [relMem, h]
  · rw [Function.update_of_ne hx]
    simp only [relMem]
    have : x < B + i ↔ x < B + (i + 1) := by omega
    simp only [this]

lemma relMem_succ_ne (M : ℕ → ℕ) (B a b i : ℕ) (h : M (B + i) ≠ b) :
    relMem M B a b i = relMem M B a b (i + 1) := by
  funext x
  simp only [relMem]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.1, by omega, h1.2.2⟩ h2
  · obtain ⟨h3, h4, h5⟩ := h2
    have : x = B + i := by omega
    subst this; exact absurd h5 h
  · rfl

/-! ### The label-merging step -/

/-- Merging the class of `v` into the class of `u`: if labels represent `J`, the relabelled
labels represent `J` with the edge `u — v` added. -/
theorem relabel_iff {V : Type*} (L : V → ℕ) (J : V → V → Prop)
    (hL : ∀ x y, L x = L y ↔ J x y) (u v x y : V) :
    ((if L x = L v then L u else L x) = (if L y = L v then L u else L y)) ↔
      J x y ∨ (J x u ∧ J v y) ∨ (J x v ∧ J u y) := by
  simp only [← hL]
  split_ifs <;> omega

/-! ### Correctness and cost -/

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The loop guard `x < n` evaluates to `1` or `0`. -/
lemma eval_lt {st : State} {r s : ℕ} (hw : 1 < 2 ^ w) :
    (Expr.bin .lt (.reg r) (.reg s)).eval w st =
      some (if st.regs r < st.regs s then 1 else 0) := by
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  simp only [Expr.eval, BinOp.eval]
  split_ifs <;> simp_all

section Init

variable (n B : ℕ) (M : ℕ → ℕ) (R : ℕ → ℕ)

/-- Invariant of the initialization loop with `k` iterations remaining. -/
def InitInv (k : ℕ) (st : State) : Prop :=
  k ≤ n ∧ (∀ r, r ≠ 4 → st.regs r = R r) ∧ st.regs 4 = n - k ∧ st.mem = initMem M B (n - k)

variable {n B M R}

theorem initLoop_triple (hw : 1 < 2 ^ w) (hB : B + n < 2 ^ w) (hR0 : R 0 = n) (hR2 : R 2 = B)
    (k : ℕ) :
    Triple w p ω (InitInv n B M R k) initLoop
      (fun o st => o = .normal ∧ InitInv n B M R 0 st) (k * 14 + 4) := by
  have hbody : ∀ k, Triple w p ω (InitInv n B M R (k + 1))
      (.seq (.store (.bin .add (.reg 2) (.reg 4)) (.reg 4))
        (.assign 4 (.bin .add (.reg 4) (.const 1))))
      (fun o st => o = .normal ∧ InitInv n B M R k st) 10 := by
    intro k
    let Mid : State → Prop := fun st => k + 1 ≤ n ∧ (∀ r, r ≠ 4 → st.regs r = R r) ∧
      st.regs 4 = n - (k + 1) ∧ st.mem = initMem M B (n - k)
    have h1 : Triple w p ω (InitInv n B M R (k + 1))
        (.store (.bin .add (.reg 2) (.reg 4)) (.reg 4)) (fun o st => o = .normal ∧ Mid st) 5 := by
      refine triple_conseq (triple_store _ _ _) (fun st hst => ?_) (fun _ _ h => h)
        (by simp [Expr.size])
      obtain ⟨hk, hr, h4, hm⟩ := hst
      have h2 : st.regs 2 = B := by rw [hr 2 (by decide), hR2]
      have hlt : B + (n - (k + 1)) < 2 ^ w := by omega
      refine ⟨B + (n - (k + 1)), n - (k + 1), ?_, ?_, rfl, hk, fun r hr4 => hr r hr4, h4, ?_⟩
      · simp [Expr.eval, BinOp.eval, h2, h4, hlt]
      · simp [Expr.eval, h4]
      · simp only [hm]
        rw [initMem_succ]; congr 1; omega
    have h2 : Triple w p ω Mid (.assign 4 (.bin .add (.reg 4) (.const 1)))
        (fun o st => o = .normal ∧ InitInv n B M R k st) 4 := by
      refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
        (by simp [Expr.size])
      obtain ⟨hk, hr, h4, hm⟩ := hst
      have hlt : n - (k + 1) + 1 < 2 ^ w := by omega
      refine ⟨n - (k + 1) + 1, ?_, rfl, by omega, fun r hr4 => ?_, ?_, ?_⟩
      · simp [Expr.eval, BinOp.eval, h4, hw, hlt]
      · simp [hr4, hr r hr4]
      · simp only [Function.update_self]; omega
      · simpa using hm
    exact triple_seq h1 h2
  have h := triple_loop (I := InitInv n B M R) (e := .bin .lt (.reg 4) (.reg 0)) (b := 10)
    (fun k st hst => ?_) (fun st hst => ?_) hbody k
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨hk, hr, h4, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    rw [eval_lt hw, h4, hr 0 (by decide), hR0]; simp; omega
  · obtain ⟨-, hr, h4, -⟩ := hst
    rw [eval_lt hw, h4, hr 0 (by decide), hR0]; simp

end Init

/-- The relabelling guard `L[x] = b`. -/
lemma eval_guard {st : State} (hw : 1 < 2 ^ w) (h : st.regs 2 + st.regs 4 < 2 ^ w) :
    (Expr.bin .eq (.load (.bin .add (.reg 2) (.reg 4))) (.reg 6)).eval w st =
      some (if st.mem (st.regs 2 + st.regs 4) = st.regs 6 then 1 else 0) := by
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  simp only [Expr.eval, BinOp.eval, h, ite_true, Option.map_some]
  split_ifs <;> simp_all

section Relabel

variable (n B a b : ℕ) (M : ℕ → ℕ) (R : ℕ → ℕ)

/-- Invariant of the relabelling loop with `k` iterations remaining. -/
def RelInv (k : ℕ) (st : State) : Prop :=
  k ≤ n ∧ (∀ r, r ≠ 4 → st.regs r = R r) ∧ st.regs 4 = n - k ∧
    st.mem = relMem M B a b (n - k)

variable {n B a b M R}

theorem relabelLoop_triple (hw : 1 < 2 ^ w) (hB : B + n < 2 ^ w) (hR0 : R 0 = n) (hR2 : R 2 = B)
    (hR5 : R 5 = a) (hR6 : R 6 = b) (k : ℕ) :
    Triple w p ω (RelInv n B a b M R k) relabelLoop
      (fun o st => o = .normal ∧ RelInv n B a b M R 0 st) (k * 21 + 4) := by
  have hbody : ∀ k, Triple w p ω (RelInv n B a b M R (k + 1))
      (.seq (.cond (.bin .eq (.load (.bin .add (.reg 2) (.reg 4))) (.reg 6))
          (.store (.bin .add (.reg 2) (.reg 4)) (.reg 5)) .nop)
        (.assign 4 (.bin .add (.reg 4) (.const 1))))
      (fun o st => o = .normal ∧ RelInv n B a b M R k st) 17 := by
    intro k
    let Mid : State → Prop := fun st => k + 1 ≤ n ∧ (∀ r, r ≠ 4 → st.regs r = R r) ∧
      st.regs 4 = n - (k + 1) ∧ st.mem = relMem M B a b (n - k)
    have hguard : ∀ st, RelInv n B a b M R (k + 1) st →
        (Expr.bin .eq (.load (.bin .add (.reg 2) (.reg 4))) (.reg 6)).eval w st =
          some (if M (B + (n - (k + 1))) = b then 1 else 0) := by
      intro st ⟨hk, hr, h4, hm⟩
      have h2 : st.regs 2 = B := by rw [hr 2 (by decide), hR2]
      rw [eval_guard hw (by rw [h2, h4]; omega), h2, h4, hr 6 (by decide), hR6, hm, relMem_read]
    have hs : Triple w p ω (fun st => RelInv n B a b M R (k + 1) st ∧
        ∃ v, (Expr.bin .eq (.load (.bin .add (.reg 2) (.reg 4))) (.reg 6)).eval w st = some v ∧
          v ≠ 0)
        (.store (.bin .add (.reg 2) (.reg 4)) (.reg 5)) (fun o st => o = .normal ∧ Mid st) 5 := by
      refine triple_conseq (triple_store _ _ _) (fun st hst => ?_) (fun _ _ h => h)
        (by simp [Expr.size])
      obtain ⟨hI, v, hv, hv0⟩ := hst
      have hMb : M (B + (n - (k + 1))) = b := by
        rw [hguard st hI] at hv
        by_contra hc; simp [hc] at hv; exact hv0 hv.symm
      obtain ⟨hk, hr, h4, hm⟩ := hI
      have h2 : st.regs 2 = B := by rw [hr 2 (by decide), hR2]
      have h5 : st.regs 5 = a := by rw [hr 5 (by decide), hR5]
      have hlt : B + (n - (k + 1)) < 2 ^ w := by omega
      refine ⟨B + (n - (k + 1)), a, ?_, ?_, rfl, hk, fun r hr4 => hr r hr4, h4, ?_⟩
      · simp [Expr.eval, BinOp.eval, h2, h4, hlt]
      · simp [Expr.eval, h5]
      · simp only [hm]
        rw [relMem_succ_eq M B a b _ hMb]; congr 1; omega
    have ht : Triple w p ω (fun st => RelInv n B a b M R (k + 1) st ∧
        (Expr.bin .eq (.load (.bin .add (.reg 2) (.reg 4))) (.reg 6)).eval w st = some 0)
        .nop (fun o st => o = .normal ∧ Mid st) 1 := by
      refine triple_conseq (triple_nop _) (fun st hst => ?_) (fun _ _ h => h) le_rfl
      obtain ⟨hI, hv⟩ := hst
      have hMb : M (B + (n - (k + 1))) ≠ b := by
        rw [hguard st hI] at hv
        intro hc; simp [hc] at hv
      obtain ⟨hk, hr, h4, hm⟩ := hI
      refine ⟨rfl, hk, hr, h4, ?_⟩
      rw [hm, relMem_succ_ne M B a b _ hMb]; congr 1; omega
    have h1 := triple_cond hs ht (fun st hst => ⟨_, hguard st hst⟩)
    have h2 : Triple w p ω Mid (.assign 4 (.bin .add (.reg 4) (.const 1)))
        (fun o st => o = .normal ∧ RelInv n B a b M R k st) 4 := by
      refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
        (by simp [Expr.size])
      obtain ⟨hk, hr, h4, hm⟩ := hst
      have hlt : n - (k + 1) + 1 < 2 ^ w := by omega
      refine ⟨n - (k + 1) + 1, ?_, rfl, by omega, fun r hr4 => ?_, ?_, ?_⟩
      · simp [Expr.eval, BinOp.eval, h4, hw, hlt]
      · simp [hr4, hr r hr4]
      · simp only [Function.update_self]; omega
      · simpa using hm
    exact triple_cost_mono (triple_seq h1 h2) (by simp [Expr.size])
  have h := triple_loop (I := RelInv n B a b M R) (e := .bin .lt (.reg 4) (.reg 0)) (b := 17)
    (fun k st hst => ?_) (fun st hst => ?_) hbody k
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨hk, hr, h4, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    rw [eval_lt hw, h4, hr 0 (by decide), hR0]; simp; omega
  · obtain ⟨-, hr, h4, -⟩ := hst
    rw [eval_lt hw, h4, hr 0 (by decide), hR0]; simp

/-- `relabel`: from any state with the frame registers, all labels `b` among the first `n`
become `a`; registers other than `4` are unchanged. -/
theorem relabel_triple (hw : 1 < 2 ^ w) (hB : B + n < 2 ^ w) (hR0 : R 0 = n) (hR2 : R 2 = B)
    (hR5 : R 5 = a) (hR6 : R 6 = b) :
    Triple w p ω (fun st => (∀ r, r ≠ 4 → st.regs r = R r) ∧ st.mem = M) relabel
      (fun o st => o = .normal ∧ (∀ r, r ≠ 4 → st.regs r = R r) ∧
        st.mem = relMem M B a b n) (n * 21 + 7) := by
  have h1 : Triple w p ω (fun st => (∀ r, r ≠ 4 → st.regs r = R r) ∧ st.mem = M)
      (.assign 4 (.const 0)) (fun o st => o = .normal ∧ RelInv n B a b M R n st) 2 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨hr, hm⟩ := hst
    have h0 : (0 : ℕ) < 2 ^ w := by omega
    refine ⟨0, by simp [Expr.eval, h0], rfl, le_rfl, fun r hr4 => ?_, by simp, ?_⟩
    · simp [hr4, hr r hr4]
    · simp [hm, relMem_zero]
  have h2 := relabelLoop_triple (p := p) (ω := ω) (M := M) hw hB hR0 hR2 hR5 hR6 n
  refine triple_conseq (triple_seq h1 h2) (fun _ h => h) (fun o st h => ?_) (by omega)
  obtain ⟨ho, -, hr, -, hm⟩ := h
  exact ⟨ho, hr, by simpa using hm⟩

end Relabel

/-! ### The main loop -/

section Main

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (B : ℕ)

/-- The edge array: endpoints of edge `j` at addresses `2j`, `2j+1`. -/
def EdgesIn (mem : ℕ → ℕ) : Prop :=
  ∀ j : Fin m, mem (2 * j) = (G.ends j).1 ∧ mem (2 * j + 1) = (G.ends j).2

/-- The first `k` edges. -/
def pre (m k : ℕ) : Finset (Fin m) := univ.filter fun e : Fin m => (e : ℕ) < k

/-- Labels represent connectivity by the edge set `F`. -/
def LabelsRep (F : Finset (Fin m)) (mem : ℕ → ℕ) : Prop :=
  ∀ x y : Fin n, mem (B + x) = mem (B + y) ↔ G.Joined F x y

/-- Invariant of the main loop with `k` edges remaining. -/
def OutInv (k : ℕ) (st : State) : Prop :=
  k ≤ m ∧ st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 2 = B ∧ st.regs 3 = m - k ∧
    EdgesIn G st.mem ∧ LabelsRep G B (pre m (m - k)) st.mem

variable {G B}

lemma pre_succ {k : ℕ} (hk : k < m) : pre m (k + 1) = insert ⟨k, hk⟩ (pre m k) := by
  ext e
  simp only [pre, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

lemma pre_zero : pre m 0 = ∅ := by ext e; simp [pre]

lemma pre_all : pre m m = univ := by ext e; simp [pre]

lemma joined_empty' {x y : Fin n} : G.Joined (∅ : Finset (Fin m)) x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hab _ => obtain ⟨e, he, -⟩ := hab; simp at he
  · rintro rfl; exact Relation.ReflTransGen.refl

lemma edgesIn_relMem {M : ℕ → ℕ} {a b i : ℕ} (hB : 2 * m ≤ B) (h : EdgesIn G M) :
    EdgesIn G (relMem M B a b i) := by
  intro j
  have hj := j.2
  simp only [relMem]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact h j

lemma edgesIn_initMem {M : ℕ → ℕ} {i : ℕ} (hB : 2 * m ≤ B) (h : EdgesIn G M) :
    EdgesIn G (initMem M B i) := by
  intro j
  have hj := j.2
  simp only [initMem]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact h j

/-- One edge: labels for `pre j` become labels for `pre (j+1)`. -/
lemma labelsRep_step {M : ℕ → ℕ} {j : ℕ} (hj : j < m) (h : LabelsRep G B (pre m j) M) :
    LabelsRep G B (pre m (j + 1))
      (relMem M B (M (B + (G.ends ⟨j, hj⟩).1)) (M (B + (G.ends ⟨j, hj⟩).2)) n) := by
  intro x y
  have hread : ∀ z : Fin n, relMem M B (M (B + (G.ends ⟨j, hj⟩).1))
      (M (B + (G.ends ⟨j, hj⟩).2)) n (B + z) =
      if M (B + z) = M (B + (G.ends ⟨j, hj⟩).2) then M (B + (G.ends ⟨j, hj⟩).1)
        else M (B + z) := by
    intro z
    have := z.2
    simp only [relMem]
    by_cases hz : M (B + z) = M (B + (G.ends ⟨j, hj⟩).2)
    · rw [ite_eq_left ⟨by omega, by omega, hz⟩, ite_eq_left hz]
    · rw [ite_eq_right (fun h => hz h.2.2), ite_eq_right hz]
  rw [hread, hread, pre_succ hj, joined_insert_iff]
  exact relabel_iff (fun z : Fin n => M (B + z)) (G.Joined (pre m j)) h _ _ x y

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem edgeBody_triple (hw : 2 * m + 2 < 2 ^ w) (hB : B + n < 2 ^ w) (hBm : 2 * m ≤ B) (k : ℕ) :
    Triple w p ω (OutInv G B (k + 1)) edgeBody
      (fun o st => o = .normal ∧ OutInv G B k st) (n * 21 + 32) := by
  intro st0 hI
  obtain ⟨hk, h0, h1, h2, h3, hE, hL⟩ := hI
  set j := m - (k + 1) with hjdef
  have hj : j < m := by omega
  set u := (G.ends ⟨j, hj⟩).1
  set v := (G.ends ⟨j, hj⟩).2
  have hu : st0.mem (2 * j) = u := (hE ⟨j, hj⟩).1
  have hv : st0.mem (2 * j + 1) = v := (hE ⟨j, hj⟩).2
  set a := st0.mem (B + u)
  set b := st0.mem (B + v)
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have hmul : 2 * j < 2 ^ w := by omega
  have hmul1 : 2 * j + 1 < 2 ^ w := by omega
  have hBu : B + (u : ℕ) < 2 ^ w := by have := u.2; omega
  have hBv : B + (v : ℕ) < 2 ^ w := by have := v.2; omega
  let st1 : State := { st0 with regs := Function.update st0.regs 5 a }
  let st2 : State := { st1 with regs := Function.update st1.regs 6 b }
  have t1 : Triple w p ω (· = st0)
      (.assign 5 (.load (.bin .add (.reg 2) (.load (.bin .mul (.const 2) (.reg 3))))))
      (fun o st => o = .normal ∧ st = st1) 8 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst hst
    refine ⟨a, ?_, rfl, rfl⟩
    simp [Expr.eval, BinOp.eval, h2, h3, hw2, hmul, hu, hBu, a]
  have t2 : Triple w p ω (· = st1)
      (.assign 6 (.load (.bin .add (.reg 2)
        (.load (.bin .add (.bin .mul (.const 2) (.reg 3)) (.const 1))))))
      (fun o st => o = .normal ∧ st = st2) 10 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst hst
    refine ⟨b, ?_, rfl, rfl⟩
    simp [st1, Expr.eval, BinOp.eval, h2, h3, hw2, hw1, hmul, hmul1, hv, hBv, b]
  have hR0 : st2.regs 0 = n := by simp [st2, st1, h0]
  have hR2 : st2.regs 2 = B := by simp [st2, st1, h2]
  have hR5 : st2.regs 5 = a := by simp [st2, st1]
  have hR6 : st2.regs 6 = b := by simp [st2, st1]
  have t3 := relabel_triple (p := p) (ω := ω) (M := st0.mem) hw1 hB hR0 hR2 hR5 hR6
  have t3' : Triple w p ω (· = st2) relabel
      (fun o st => o = .normal ∧ (∀ r, r ≠ 4 → st.regs r = st2.regs r) ∧
        st.mem = relMem st0.mem B a b n) (n * 21 + 7) :=
    triple_conseq t3 (fun st hst => by subst hst; exact ⟨fun _ _ => rfl, rfl⟩)
      (fun _ _ h => h) le_rfl
  have t4 : Triple w p ω (fun st => (∀ r, r ≠ 4 → st.regs r = st2.regs r) ∧
        st.mem = relMem st0.mem B a b n)
      (.assign 3 (.bin .add (.reg 3) (.const 1)))
      (fun o st => o = .normal ∧ OutInv G B k st) 4 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨hr, hm⟩ := hst
    have hr3 : st.regs 3 = j := by rw [hr 3 (by decide)]; simp [st2, st1, h3]
    have hlt : j + 1 < 2 ^ w := by omega
    refine ⟨j + 1, ?_, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Expr.eval, BinOp.eval, hr3, hw1, hlt]
    · simp [hr 0 (by decide), hR0]
    · simp [hr 1 (by decide), st2, st1, h1]
    · simp [hr 2 (by decide), hR2]
    · simp; omega
    · simpa [hm] using edgesIn_relMem hBm hE
    · have hmk : m - k = j + 1 := by omega
      simp only [hmk, hm]
      exact labelsRep_step hj hL
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3' t4))
  obtain ⟨N, o, st', c, hex, hQ, hc⟩ := hall st0 rfl
  exact ⟨N, o, st', c, hex, hQ, by omega⟩

theorem mainLoop_triple (hw : 2 * m + 2 < 2 ^ w) (hB : B + n < 2 ^ w) (hBm : 2 * m ≤ B)
    (k : ℕ) :
    Triple w p ω (OutInv G B k) mainLoop (fun o st => o = .normal ∧ OutInv G B 0 st)
      (k * (n * 21 + 36) + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have h := triple_loop (I := OutInv G B) (e := .bin .lt (.reg 3) (.reg 1)) (b := n * 21 + 32)
    (fun k st hst => ?_) (fun st hst => ?_) (edgeBody_triple (p := p) (ω := ω) hw hB hBm) k
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨hk, -, h1, -, h3, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    rw [eval_lt hw1, h3, h1]; simp; omega
  · obtain ⟨-, -, h1, -, h3, -⟩ := hst
    rw [eval_lt hw1, h3, h1]; simp

/-- **Connected components (correctness and cost).** From any state holding the input — registers
`0 = n`, `1 = m`, `2 = B`, the edge array at addresses `< 2m ≤ B` — the program halts normally;
afterwards, for all vertices `x, y`, `mem (B + x) = mem (B + y)` iff `x` and `y` are joined in
`G`; the edge array and registers `0, 1, 2` are unchanged; the cost is at most
`21nm + 36m + 14n + 15`. -/
theorem components_triple (hw : 2 * m + 2 < 2 ^ w) (hB : B + n < 2 ^ w) (hBm : 2 * m ≤ B) :
    Triple w p ω
      (fun st => st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 2 = B ∧ EdgesIn G st.mem)
      components
      (fun o st => o = .normal ∧ st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 2 = B ∧
        EdgesIn G st.mem ∧ ∀ x y : Fin n, st.mem (B + x) = st.mem (B + y) ↔ G.Joined univ x y)
      (21 * n * m + 36 * m + 14 * n + 15) := by
  intro st0 hpre
  obtain ⟨h0, h1, h2, hE⟩ := hpre
  have hw1 : 1 < 2 ^ w := by omega
  have h0w : (0 : ℕ) < 2 ^ w := by omega
  let st1 : State := { st0 with regs := Function.update st0.regs 4 0 }
  have t1 : Triple w p ω (· = st0) (.assign 4 (.const 0))
      (fun o st => o = .normal ∧ InitInv n B st0.mem st0.regs n st) 2 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst hst
    refine ⟨0, by simp [Expr.eval, h0w], rfl, le_rfl, fun r hr4 => by simp [hr4], by simp, ?_⟩
    simp [initMem_zero]
  have t2 := initLoop_triple (p := p) (ω := ω) (M := st0.mem) (R := st0.regs) hw1 hB h0 h2 n
  have t3 : Triple w p ω (fun st => InitInv n B st0.mem st0.regs 0 st) (.assign 3 (.const 0))
      (fun o st => o = .normal ∧ OutInv G B m st) 2 := by
    refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨-, hr, -, hm⟩ := hst
    refine ⟨0, by simp [Expr.eval, h0w], rfl, le_rfl, ?_, ?_, ?_, by simp, ?_, ?_⟩
    · simp [hr 0 (by decide), h0]
    · simp [hr 1 (by decide), h1]
    · simp [hr 2 (by decide), h2]
    · simpa [hm] using edgesIn_initMem hBm hE
    · intro x y
      have hx := x.2
      have hy := y.2
      simp only [Nat.sub_self, pre_zero, joined_empty', hm, Nat.sub_zero, initMem]
      rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, Fin.ext_iff]
      omega
  have t4 := mainLoop_triple (p := p) (ω := ω) (G := G) hw hB hBm m
  have hall := triple_seq (triple_seq t1 t2) (triple_seq t3 t4)
  obtain ⟨N, o, st', c, hex, ⟨ho, hO⟩, hc⟩ := hall st0 rfl
  obtain ⟨-, h0', h1', h2', -, hE', hL'⟩ := hO
  refine ⟨N, o, st', c, hex, ⟨ho, h0', h1', h2', hE', ?_⟩, ?_⟩
  · intro x y
    rw [hL' x y, Nat.sub_zero, pre_all]
  · have : c ≤ n * 14 + 4 + 2 + 1 + (2 + (m * (n * 21 + 36) + 4) + 1) + 1 := by omega
    nlinarith

end Main

end ExactMinCut.Model.Programs

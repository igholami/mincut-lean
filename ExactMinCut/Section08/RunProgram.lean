import Mathlib
import ExactMinCut.Section08.StepProgram

/-!
# Running a whole event list of the nested-partition process on the machine

Paper reference: §8.3 (the conceptual process over a list of events). This file extends the
single-event programs of `StepProgram.lean` to

* `initProg`: set every partition's labels to the identity (`label_i(x) = x`), clear the tree
  flags and the forest flags. It establishes the encoding of the empty state `PState.empty`
  (`initProg_triple`, cost `12m + 12Km + 16Kn + 42`).
* `runProg`: the events are stored in memory as word pairs `(kind, edge)` at `Ev + 2i`,
  `Ev + 2i + 1` (`kind = 0` for an initial-tree insertion, `1` for an ordinary occurrence);
  a loop dispatches every event to `treeProg` or `occProg`. From an encoding of `S` it reaches an
  encoding of `runEvents G K S evs` (`runProg_triple`), at cost `q (C + 26) + 10` where `q` is the
  number of events and `C = K(21n + 39) + 21n + 90` bounds both single-event costs.
* `runAll_triple`: `initProg` followed by `runProg` encodes `runEvents G K PState.empty evs`.

**Memory frame.** The single-event triples do not state which memory they leave unchanged. The
event list is kept below the flag/label regions (`Ev + 2q ≤ T`), and a generic, syntactic frame
lemma (`above_frame`) shows that a statement whose store addresses all have the form
`r + …` with `r` in a set of registers kept `≥ L` never writes below `L`. Both event programs
satisfy it with the registers `{2, 10, 12, 13}` and `L = T` (`above_treeProg`, `above_occProg`).

The quick-find labels make each merge `O(n)`; the near-linear union–find of the paper's
running-time analysis is not implemented. Generating the event list from the per-cell counts is
not covered.
-/

namespace ExactMinCut.Section08.RunProgram

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08
open ExactMinCut.Section08.StepProgram Finset

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-! ### A syntactic lower bound on store addresses -/

/-- The leading register of an address of the form `r`, `r + a` or `(r + a) + b`. -/
def lead : Expr → Option ℕ
  | .reg r => some r
  | .bin .add (.reg r) _ => some r
  | .bin .add (.bin .add (.reg r) _) _ => some r
  | _ => none

lemma eval_add_le (st : State) {a b : Expr} {x : ℕ}
    (h : (Expr.bin .add a b).eval w st = some x) : ∃ y, a.eval w st = some y ∧ y ≤ x := by
  simp only [Expr.eval] at h
  split at h
  · rename_i y z hy hz
    simp only [BinOp.eval] at h
    by_cases hc : y + z < 2 ^ w
    · simp only [hc, ite_true, Option.some.injEq] at h
      exact ⟨y, hy, by omega⟩
    · simp [hc] at h
  · simp at h

lemma lead_le (st : State) {e : Expr} {r x : ℕ} (h : lead e = some r)
    (he : e.eval w st = some x) : st.regs r ≤ x := by
  match e, h, he with
  | .reg r', h, he =>
    simp only [lead, Option.some.injEq] at h; subst h
    simp only [Expr.eval] at he; simp at he; omega
  | .bin .add (.reg r') b, h, he =>
    simp only [lead, Option.some.injEq] at h; subst h
    obtain ⟨y, hy, hle⟩ := eval_add_le st he
    simp only [Expr.eval] at hy; simp at hy; omega
  | .bin .add (.bin .add (.reg r') a) b, h, he =>
    simp only [lead, Option.some.injEq] at h; subst h
    obtain ⟨y, hy, hle⟩ := eval_add_le st he
    obtain ⟨z, hz, hle'⟩ := eval_add_le st hy
    simp only [Expr.eval] at hz; simp at hz; omega

/-- Every store address leads with a register of `Rs`, every assignment to a register of `Rs`
leads with a register of `Rs`, no flip writes `Rs`, and there are no calls. -/
def Above (Rs : ℕ → Prop) : Stmt → Prop
  | .nop => True
  | .assign r e => Rs r → ∃ r', lead e = some r' ∧ Rs r'
  | .rassign _ _ => True
  | .store a _ => ∃ r', lead a = some r' ∧ Rs r'
  | .rstore _ _ => True
  | .flip r => ¬ Rs r
  | .seq s t => Above Rs s ∧ Above Rs t
  | .cond _ s t => Above Rs s ∧ Above Rs t
  | .loop _ b => Above Rs b
  | .call _ _ _ => False
  | .ret _ => True

/-- **Frame below `L`.** If the registers of `Rs` start `≥ L` and `s` satisfies `Above Rs`, they
stay `≥ L` and no memory cell below `L` changes. -/
theorem above_frame (Rs : ℕ → Prop) (L : ℕ) : ∀ (N : ℕ) (s : Stmt) (st : State) (o : Outcome)
    (st' : State) (c : ℕ), exec w p ω N s st = some (o, st', c) → Above Rs s →
    (∀ r, Rs r → L ≤ st.regs r) →
    (∀ r, Rs r → L ≤ st'.regs r) ∧ ∀ x, x < L → st'.mem x = st.mem x := by
  intro N
  induction N with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ N ih =>
    intro s st o st' c h hs hR
    cases s with
    | nop =>
      simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩
    | assign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · rename_i v hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        refine ⟨fun r' hr' => ?_, fun _ _ => rfl⟩
        by_cases hrr : r' = r
        · subst hrr
          obtain ⟨r'', hl, hr''⟩ := hs hr'
          have := lead_le st hl hv
          simp only [Function.update_self]
          exact (hR r'' hr'').trans this
        · simp only [Function.update_of_ne hrr]; exact hR r' hr'
    | rassign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩
    | store a e =>
      simp only [exec] at h
      split at h
      · rename_i x v ha hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        obtain ⟨r', hl, hr'⟩ := hs
        have hx := (hR r' hr').trans (lead_le st hl ha)
        refine ⟨hR, fun y hy => ?_⟩
        have : y ≠ x := by omega
        simp [Function.update_of_ne this]
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩
      · simp at h
    | flip r =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        refine ⟨fun r' hr' => ?_, fun _ _ => rfl⟩
        have : r' ≠ r := fun h => hs (h ▸ hr')
        simp only [Function.update_of_ne this]; exact hR r' hr'
      · simp at h
    | seq s t =>
      obtain ⟨hs1, hs2⟩ := hs
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hs1 hR
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          obtain ⟨hR1, hm1⟩ := ih s st _ _ _ h1 hs1 hR
          obtain ⟨hR2, hm2⟩ := ih t st1 _ _ _ h2 hs2 hR1
          exact ⟨hR2, fun x hx => (hm2 x hx).trans (hm1 x hx)⟩
    | cond e s t =>
      obtain ⟨hs1, hs2⟩ := hs
      rw [exec_cond_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split at h
        · simp at h
        · rename_i o1 st1 c1 h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hs2 hR
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hs1 hR
    | loop e b =>
      have hsb : Above Rs b := hs
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ h1 hsb hR
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              obtain ⟨hR1, hm1⟩ := ih b st _ _ _ h1 hsb hR
              obtain ⟨hR2, hm2⟩ := ih (.loop e b) st1 _ _ _ h2 hs hR1
              exact ⟨hR2, fun x hx => (hm2 x hx).trans (hm1 x hx)⟩
    | call r f args => exact absurd hs (by simp [Above])
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩

/-- Strengthen a triple from a fixed start state with the frame below `L`. -/
theorem triple_above {Rs : ℕ → Prop} {L : ℕ} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (st0 : State) (h : Triple w p ω (· = st0) s Q B) (hs : Above Rs s)
    (h0 : ∀ r, Rs r → L ≤ st0.regs r) :
    Triple w p ω (· = st0) s
      (fun o st => Q o st ∧ (∀ r, Rs r → L ≤ st.regs r) ∧ ∀ x, x < L → st.mem x = st0.mem x)
      B := by
  rintro st rfl
  obtain ⟨N, o, st', c, he, hQ, hc⟩ := h st rfl
  exact ⟨N, o, st', c, he, ⟨hQ, above_frame Rs L N s st o st' c he hs h0⟩, hc⟩

/-- The registers that carry region bases in the event programs. -/
def Rs : ℕ → Prop := fun r => r = 2 ∨ r = 10 ∨ r = 12 ∨ r = 13

lemma above_treeProg : Above Rs treeProg := by
  simp [Above, Rs, treeProg, treeLoop, treeBody, blockRel, relabel, relabelLoop, bbase, lead,
    loadU, loadV]

lemma above_occProg : Above Rs occProg := by
  simp [Above, Rs, occProg, searchLoop, occAcc, accAddr, blockRel, relabel, relabelLoop, bbase,
    lead, loadU, loadV]

/-! ### Conditionals with a known guard -/

theorem triple_cond_zero {P : State → Prop} {e : Expr} {s t : Stmt}
    {Q : Outcome → State → Prop} {B : ℕ} (h : Triple w p ω P t Q B)
    (he : ∀ st, P st → e.eval w st = some 0) :
    Triple w p ω P (.cond e s t) Q (e.size + B + 1) := by
  have := triple_cond (w := w) (p := p) (ω := ω) (P := P) (e := e) (s := s) (t := t) (Q := Q)
    (B₁ := 0) (B₂ := B)
    (fun st ⟨hP, v, hv, hv0⟩ => by rw [he st hP] at hv; cases hv; exact absurd rfl hv0)
    (triple_conseq h (fun _ h => h.1) (fun _ _ h => h) le_rfl)
    (fun st hP => ⟨0, he st hP⟩)
  exact triple_cost_mono this (by simp)

theorem triple_cond_one {P : State → Prop} {e : Expr} {s t : Stmt}
    {Q : Outcome → State → Prop} {B : ℕ} (h : Triple w p ω P s Q B)
    (he : ∀ st, P st → e.eval w st = some 1) :
    Triple w p ω P (.cond e s t) Q (e.size + B + 1) := by
  have := triple_cond (w := w) (p := p) (ω := ω) (P := P) (e := e) (s := s) (t := t) (Q := Q)
    (B₁ := B) (B₂ := 0)
    (triple_conseq h (fun _ h => h.1) (fun _ _ h => h) le_rfl)
    (fun st ⟨hP, hv⟩ => by rw [he st hP] at hv; cases hv)
    (fun st hP => ⟨1, he st hP⟩)
  exact triple_cost_mono this (by simp)

/-! ### Filling a memory range -/

/-- `while r17 < r18: mem[r17] := val; r17 := r17 + 1`. -/
def fill (val : Expr) : Stmt :=
  .loop (.bin .lt (.reg 17) (.reg 18))
    (.seq (.store (.reg 17) val) (.assign 17 (.bin .add (.reg 17) (.const 1))))

/-- Memory after filling `[a, j)` with `f`. -/
def fillMem (M : ℕ → ℕ) (a j : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  fun x => if a ≤ x ∧ x < j then f x else M x

lemma fillMem_self (M : ℕ → ℕ) (a : ℕ) (f : ℕ → ℕ) : fillMem M a a f = M := by
  funext x; simp only [fillMem]; split_ifs <;> first | rfl | omega

lemma fillMem_succ (M : ℕ → ℕ) {a j : ℕ} (f : ℕ → ℕ) (h : a ≤ j) :
    Function.update (fillMem M a j f) j (f j) = fillMem M a (j + 1) f := by
  funext x
  simp only [Function.update_apply, fillMem]
  by_cases hx : x = j
  · subst hx; simp [h]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]; split_ifs <;> first | rfl | omega

/-- Fill invariant with `k` cells remaining. -/
def FInv (a b : ℕ) (f : ℕ → ℕ) (R M : ℕ → ℕ) (k : ℕ) (st : State) : Prop :=
  k ≤ b - a ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧ st.regs 18 = b ∧
    st.regs 17 = b - k ∧ st.mem = fillMem M a (b - k) f

theorem fill_triple {val : Expr} {a b : ℕ} {f : ℕ → ℕ} {R M : ℕ → ℕ} (hw : 1 < 2 ^ w)
    (hb : b < 2 ^ w) (hab : a ≤ b)
    (hval : ∀ (st : State) (j : ℕ), (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) →
      st.regs 17 = j → a ≤ j → j < b → val.eval w st = some (f j)) :
    Triple w p ω (fun st => (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧ st.regs 18 = b ∧
        st.regs 17 = a ∧ st.mem = M) (fill val)
      (fun o st => o = .normal ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧
        st.regs 18 = b ∧ st.regs 17 = b ∧ st.mem = fillMem M a b f)
      ((b - a) * (val.size + 11) + 4) := by
  have hbody : ∀ k, Triple w p ω (FInv a b f R M (k + 1))
      (.seq (.store (.reg 17) val) (.assign 17 (.bin .add (.reg 17) (.const 1))))
      (fun o st => o = .normal ∧ FInv a b f R M k st) (val.size + 7) := by
    intro k st hI
    obtain ⟨hk, hR, h18, h17, hM⟩ := hI
    set j := b - (k + 1) with hj
    let st1 : State := { st with mem := Function.update st.mem j (f j), touched := st.touch j }
    have t1 : Triple w p ω (· = st) (.store (.reg 17) val) (fun o s => o = .normal ∧ s = st1)
        (val.size + 2) := by
      refine triple_conseq (triple_store _ _ _) (fun s hs => ?_) (fun _ _ h => h)
        (by simp [Expr.size]; omega)
      subst hs
      exact ⟨j, f j, by simp [Expr.eval, h17], hval s j hR h17 (by omega) (by omega), rfl, rfl⟩
    have t2 : Triple w p ω (· = st1) (.assign 17 (.bin .add (.reg 17) (.const 1)))
        (fun o s => o = .normal ∧ FInv a b f R M k s) 4 := by
      refine triple_conseq (triple_assign _ _ _) (fun s hs => ?_) (fun _ _ h => h)
        (by simp [Expr.size])
      subst hs
      have h1 : j + 1 < 2 ^ w := by omega
      refine ⟨j + 1, by simp [st1, Expr.eval, BinOp.eval, h17, hw, h1], rfl, by omega,
        fun r h1' h2' => ?_, ?_, ?_, ?_⟩
      · simp [st1, Function.update_of_ne h1', hR r h1' h2']
      · simp [st1, h18]
      · simp; omega
      · simp only [st1, hM]
        rw [fillMem_succ M f (by omega)]
        congr 1; omega
    exact triple_cost_mono (triple_seq t1 t2) (by omega) st rfl
  have hloop := triple_loop (I := FInv a b f R M) (e := .bin .lt (.reg 17) (.reg 18))
    (fun k st hst => ?_) (fun st hst => ?_) hbody (b - a)
  · refine triple_conseq hloop (fun st ⟨hR, h18, h17, hM⟩ => ⟨le_rfl, hR, h18, by omega, ?_⟩)
      (fun o st ⟨ho, _, hR, h18, h17, hM⟩ => ⟨ho, hR, h18, by omega, by simpa using hM⟩)
      (by simp [Expr.size])
    rw [hM, show b - (b - a) = a by omega, fillMem_self]
  · obtain ⟨hk, -, h18, h17, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    rw [eval_lt hw, h17, h18]; simp; omega
  · obtain ⟨-, -, h18, h17, -⟩ := hst
    rw [eval_lt hw, h17, h18]; simp

/-! ### Initialisation -/

/-- The label of `x` in every block: `(addr − B) mod n`. -/
def labVal : Expr := .bin .mod (.bin .sub (.reg 17) (.reg 10)) (.reg 0)

/-- Clear the tree flags `[T, T+m)`, the forest flags `[A, A+Km)`, and set the labels
`[B, B+Kn)` to the identity in every block. -/
def initProg : Stmt :=
  .seq (.seq (.assign 17 (.reg 13)) (.assign 18 (.bin .add (.reg 13) (.reg 1))))
    (.seq (fill (.const 0))
      (.seq (.seq (.assign 17 (.reg 12)) (.assign 18 (.bin .add (.reg 12)
          (.bin .mul (.reg 11) (.reg 1)))))
        (.seq (fill (.const 0))
          (.seq (.seq (.assign 17 (.reg 10)) (.assign 18 (.bin .add (.reg 10)
              (.bin .mul (.reg 11) (.reg 0)))))
            (fill labVal)))))

variable {n m : ℕ}

/-- The parameter registers of the initialisation. -/
def InitRegs (n m K B A T : ℕ) (regs : ℕ → ℕ) : Prop :=
  regs 0 = n ∧ regs 1 = m ∧ regs 10 = B ∧ regs 11 = K ∧ regs 12 = A ∧ regs 13 = T

/-- Memory after `initProg`. -/
def initMem3 (M : ℕ → ℕ) (n m K B A T : ℕ) : ℕ → ℕ :=
  fillMem (fillMem (fillMem M T (T + m) (fun _ => 0)) A (A + K * m) (fun _ => 0)) B (B + K * n)
    (fun x => (x - B) % n)

lemma joinedAt_empty (G : Multigraph (Fin n) (Fin m)) (i : ℕ) (x y : Fin n) :
    joinedAt G (PState.empty : PState (Fin m)) i x y ↔ x = y := by
  constructor
  · intro h
    simp only [joinedAt, PState.empty, Finset.empty_union, Multigraph.Joined] at h
    induction h with
    | refl => rfl
    | tail _ hab ih => obtain ⟨e, he, _⟩ := hab; simp at he
  · rintro rfl; exact Relation.ReflTransGen.refl

/-- The memory after `initProg` encodes the empty state (with the edge array kept). -/
lemma enc_initMem3 (G : Multigraph (Fin n) (Fin m)) {K B A T : ℕ} {M : ℕ → ℕ}
    (hL : Layout w n m K B A T) (hE : EdgesIn G M) :
    Enc G K B A T PState.empty (initMem3 M n m K B A T) := by
  obtain ⟨hTm, hTA, hAB, hBw⟩ := hL
  refine ⟨fun j => ?_, fun i hi x y => ?_, fun i hi f => ?_, fun f => ?_⟩
  · have hj := j.2
    have h1 : initMem3 M n m K B A T (2 * j) = M (2 * j) := by
      simp only [initMem3, fillMem]; split_ifs <;> first | rfl | omega
    have h2 : initMem3 M n m K B A T (2 * j + 1) = M (2 * j + 1) := by
      simp only [initMem3, fillMem]; split_ifs <;> first | rfl | omega
    rw [h1, h2]; exact hE j
  · have hx := x.2
    have hy := y.2
    have hix := blk_lt (m := n) hi hx
    have hiy := blk_lt (m := n) hi hy
    have lab : ∀ z : Fin n, initMem3 M n m K B A T (B + i * n + z) = z := by
      intro z
      have hz := z.2
      have hiz := blk_lt (m := n) hi hz
      have : B ≤ B + i * n + z ∧ B + i * n + z < B + K * n := ⟨by omega, by omega⟩
      simp only [initMem3, fillMem, this, and_self, ite_true]
      rw [show B + i * n + (z : ℕ) - B = i * n + z by omega, Nat.mul_comm,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
    rw [lab x, lab y, joinedAt_empty, Fin.val_inj]
  · have hf := f.2
    have := blk_lt (m := m) hi hf
    have : initMem3 M n m K B A T (A + i * m + f) = 0 := by
      simp only [initMem3, fillMem]; split_ifs <;> first | rfl | omega
    rw [this]; simp [PState.empty]
  · have hf := f.2
    have : initMem3 M n m K B A T (T + f) = 0 := by
      simp only [initMem3, fillMem]; split_ifs <;> first | rfl | omega
    rw [this]; simp [PState.empty]

/-- **Initialisation.** From the parameter registers and the layout, `initProg` halts normally
with the empty-state labels and flags written, every register other than `17, 18` unchanged and
memory below `T` unchanged, at cost `12m + 12Km + 16Kn + 42`. -/
theorem initProg_triple (st0 : State) {K B A T : ℕ} (hw : 1 < 2 ^ w)
    (hL : Layout w n m K B A T) (hreg : InitRegs n m K B A T st0.regs) :
    Triple w p ω (· = st0) initProg
      (fun o st => o = .normal ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = st0.regs r) ∧
        st.mem = initMem3 st0.mem n m K B A T)
      (m * 12 + K * m * 12 + K * n * 16 + 42) := by
  obtain ⟨h0, h1, h10, h11, h12, h13⟩ := hreg
  obtain ⟨hTm, hTA, hAB, hBw⟩ := hL
  have hKn : B + K * n < 2 ^ w := by
    have : (K + 1) * n = K * n + n := by ring
    omega
  set R := st0.regs
  set M0 := st0.mem
  set M1 := fillMem M0 T (T + m) (fun _ => 0)
  set M2 := fillMem M1 A (A + K * m) (fun _ => 0)
  -- the generic pre/post shape between fills
  let Pre (a b : ℕ) (M : ℕ → ℕ) (st : State) : Prop :=
    (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧ st.regs 18 = b ∧ st.regs 17 = a ∧ st.mem = M
  let Post (b : ℕ) (M : ℕ → ℕ) (st : State) : Prop :=
    (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧ st.mem = M ∧ st.regs 18 = b
  have hc0 : (0 : ℕ) < 2 ^ w := by omega
  -- two assignments setting `17 := a`, `18 := b`
  have setup : ∀ (Mx : ℕ → ℕ) (b0 : ℕ) (ea eb : Expr) (a b : ℕ),
      (∀ st : State, (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) → ea.eval w st = some a) →
      (∀ st : State, (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) → eb.eval w st = some b) →
      Triple w p ω (fun st => (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧ st.mem = Mx ∧
          st.regs 18 = b0)
        (.seq (.assign 17 ea) (.assign 18 eb))
        (fun o st => o = .normal ∧ Pre a b Mx st) (ea.size + eb.size + 3) := by
    intro Mx b0 ea eb a b ha hb
    refine triple_cost_mono (triple_seq (B₁ := ea.size + 1) (B₂ := eb.size + 1)
      (M := fun st => (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧ st.mem = Mx ∧
        st.regs 17 = a) ?_ ?_) (by omega)
    · refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h) le_rfl
      obtain ⟨hR, hM, -⟩ := hst
      refine ⟨a, ha st hR, rfl, fun r h1 h2 => ?_, hM, by simp⟩
      simp [Function.update_of_ne h1, hR r h1 h2]
    · refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h) le_rfl
      obtain ⟨hR, hM, h17⟩ := hst
      have hR' : ∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r := hR
      refine ⟨b, hb st hR', rfl, fun r h1 h2 => ?_, by simp, ?_, hM⟩
      · simp [Function.update_of_ne h2, hR r h1 h2]
      · simp [h17]
  -- the three phases
  have hT1 : T + m < 2 ^ w := by omega
  have hA1 : A + K * m < 2 ^ w := by omega
  have ph1 := setup M0 (R 18) (.reg 13) (.bin .add (.reg 13) (.reg 1)) T (T + m)
    (fun st hR => by simp [Expr.eval, hR 13 (by omega) (by omega), h13])
    (fun st hR => by
      simp [Expr.eval, BinOp.eval, hR 13 (by omega) (by omega), hR 1 (by omega) (by omega),
        h13, h1, hT1])
  have fl1 := fill_triple (w := w) (p := p) (ω := ω) (val := .const 0) (a := T) (b := T + m)
    (f := fun _ => 0) (R := R) (M := M0) hw hT1 (by omega)
    (fun st j _ _ _ _ => by simp [Expr.eval, hc0])
  have ph2 := setup M1 (T + m) (.reg 12) (.bin .add (.reg 12) (.bin .mul (.reg 11) (.reg 1)))
    A (A + K * m)
    (fun st hR => by simp [Expr.eval, hR 12 (by omega) (by omega), h12])
    (fun st hR => by
      have : K * m < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hR 12 (by omega) (by omega), hR 11 (by omega) (by omega),
        hR 1 (by omega) (by omega), h12, h11, h1, hA1, this])
  have fl2 := fill_triple (w := w) (p := p) (ω := ω) (val := .const 0) (a := A)
    (b := A + K * m) (f := fun _ => 0) (R := R) (M := M1) hw hA1 (by omega)
    (fun st j _ _ _ _ => by simp [Expr.eval, hc0])
  have ph3 := setup M2 (A + K * m) (.reg 10) (.bin .add (.reg 10) (.bin .mul (.reg 11) (.reg 0)))
    B (B + K * n)
    (fun st hR => by simp [Expr.eval, hR 10 (by omega) (by omega), h10])
    (fun st hR => by
      have : K * n < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hR 10 (by omega) (by omega), hR 11 (by omega) (by omega),
        hR 0 (by omega) (by omega), h10, h11, h0, hKn, this])
  have fl3 := fill_triple (w := w) (p := p) (ω := ω) (val := labVal) (a := B) (b := B + K * n)
    (f := fun x => (x - B) % n) (R := R) (M := M2) hw hKn (by omega)
    (fun st j hR h17 _ hj => by
      have e1 : j - B < 2 ^ w := by omega
      have e2 : (j - B) % n < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) e1
      simp [labVal, Expr.eval, BinOp.eval, h17, hR 10 (by omega) (by omega),
        hR 0 (by omega) (by omega), h10, h0, e1, e2])
  -- glue: fill post ⇒ next setup pre
  have g1 : Triple w p ω (fun st => Pre T (T + m) M0 st) (fill (.const 0))
      (fun o st => o = .normal ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧ st.mem = M1 ∧
        st.regs 18 = T + m) ((T + m - T) * ((Expr.const 0).size + 11) + 4) :=
    triple_conseq fl1 (fun _ h => h) (fun o st ⟨ho, hR, h18, _, hM⟩ => ⟨ho, hR, hM, h18⟩) le_rfl
  have g2 : Triple w p ω (fun st => Pre A (A + K * m) M1 st) (fill (.const 0))
      (fun o st => o = .normal ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧ st.mem = M2 ∧
        st.regs 18 = A + K * m) ((A + K * m - A) * ((Expr.const 0).size + 11) + 4) :=
    triple_conseq fl2 (fun _ h => h) (fun o st ⟨ho, hR, h18, _, hM⟩ => ⟨ho, hR, hM, h18⟩) le_rfl
  have g3 : Triple w p ω (fun st => Pre B (B + K * n) M2 st) (fill labVal)
      (fun o st => o = .normal ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧
        st.mem = initMem3 M0 n m K B A T) ((B + K * n - B) * (labVal.size + 11) + 4) :=
    triple_conseq fl3 (fun _ h => h) (fun o st ⟨ho, hR, _, _, hM⟩ => ⟨ho, hR, hM⟩) le_rfl
  have all := triple_seq ph1 (triple_seq g1 (triple_seq ph2 (triple_seq g2
    (triple_seq ph3 g3))))
  refine triple_conseq all (fun st hst => ?_) (fun o st h => ?_) ?_
  · subst hst; exact ⟨fun _ _ _ => rfl, rfl, rfl⟩
  · exact h
  · simp only [Expr.size, labVal, Nat.add_sub_cancel_left]
    ring_nf; omega

/-! ### The event list in memory -/

/-- `0` for an initial-tree insertion, `1` for an ordinary occurrence. -/
def kindOf {E : Type*} : Event E → ℕ
  | .tree _ => 0
  | .occ _ => 1

/-- The edge of an event. -/
def edgeOf {E : Type*} : Event E → E
  | .tree e => e
  | .occ e => e

/-- The events are stored as `(kind, edge)` word pairs at `Ev + 2i`, `Ev + 2i + 1`. -/
def EvIn (Ev : ℕ) (evs : List (Event (Fin m))) (mem : ℕ → ℕ) : Prop :=
  ∀ i (h : i < evs.length), mem (Ev + 2 * i) = kindOf evs[i] ∧
    mem (Ev + 2 * i + 1) = edgeOf evs[i]

/-- `Ev + 2i` (`Ev` in register `21`, `i` in register `19`). -/
def evAddr : Expr := .bin .add (.reg 21) (.bin .mul (.const 2) (.reg 19))

/-- One event: load its edge into register `14`, dispatch on its kind, `i := i + 1`. -/
def runBody : Stmt :=
  .seq (.assign 14 (.load (.bin .add evAddr (.const 1))))
    (.seq (.cond (.load evAddr) occProg treeProg) (.assign 19 (.bin .add (.reg 19) (.const 1))))

/-- `while i < q: runBody` (`q` in register `20`). -/
def runLoop : Stmt := .loop (.bin .lt (.reg 19) (.reg 20)) runBody

/-- **The event-list program.** `r2 := T` (a region base, as the frame lemma requires),
`i := 0`, then the loop. -/
def runProg : Stmt := .seq (.assign 2 (.reg 13)) (.seq (.assign 19 (.const 0)) runLoop)

/-- The parameter registers of the event-list program. -/
def RunRegs (n m K B A T q Ev : ℕ) (regs : ℕ → ℕ) : Prop :=
  regs 0 = n ∧ regs 1 = m ∧ regs 10 = B ∧ regs 11 = K ∧ regs 12 = A ∧ regs 13 = T ∧
    regs 20 = q ∧ regs 21 = Ev

/-- The layout, with the event list between the edge array and the flag regions. -/
def RunLayout (w n m K B A T q Ev : ℕ) : Prop :=
  Layout w n m K B A T ∧ 2 * m ≤ Ev ∧ Ev + 2 * q ≤ T

/-- A uniform bound on the cost of one event (`treeProg` or `occProg`). -/
def evCost (n K : ℕ) : ℕ := K * (n * 21 + 39) + n * 21 + 90

lemma runEvents_take_succ (G : Multigraph (Fin n) (Fin m)) (K : ℕ) (S : PState (Fin m))
    (evs : List (Event (Fin m))) (j : ℕ) (hj : j < evs.length) :
    runEvents G K S (evs.take (j + 1)) = step G K (runEvents G K S (evs.take j)) evs[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [runEvents, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **One event dispatched.** From a state with the step registers (edge `edgeOf ev` in register
`14`), an encoding of `S'`, the event's kind at `Ev + 2j` and `r2 ≥ T`, the conditional runs the
right single-event program: it ends in an encoding of `step G K S' ev`, keeps the non-scratch
registers and `r2 ≥ T`, and changes no memory below `T`. -/
theorem dispatch_triple (G : Multigraph (Fin n) (Fin m)) {K B A T Ev j : ℕ}
    (S' : PState (Fin m)) (ev : Event (Fin m)) (st1 : State) (hw : 2 < 2 ^ w)
    (hL : Layout w n m K B A T) (hreg : Regs n m K B A T ((edgeOf ev : Fin m) : ℕ) st1.regs)
    (hEnc : Enc G K B A T S' st1.mem) (hkind : st1.mem (Ev + 2 * j) = kindOf ev)
    (h19 : st1.regs 19 = j) (h21 : st1.regs 21 = Ev) (haddr : Ev + 2 * j < 2 ^ w)
    (h2 : T ≤ st1.regs 2) :
    Triple w p ω (· = st1) (.cond (.load evAddr) occProg treeProg)
      (fun o st => o = .normal ∧ (∀ r, Keep r → st.regs r = st1.regs r) ∧
        Enc G K B A T (step G K S' ev) st.mem ∧ T ≤ st.regs 2 ∧
        ∀ x, x < T → st.mem x = st1.mem x)
      (evCost n K + 7) := by
  obtain ⟨hTm, hTA, hAB, hBw⟩ := hL
  have hRs : ∀ r, Rs r → T ≤ st1.regs r := by
    obtain ⟨-, -, h10, -, h12, h13, -⟩ := hreg
    rintro r (rfl | rfl | rfl | rfl)
    · exact h2
    · rw [h10]; omega
    · rw [h12]; omega
    · rw [h13]
  have h2j : 2 * j < 2 ^ w := by omega
  have hg : (Expr.load evAddr).eval w st1 = some (kindOf ev) := by
    simp [evAddr, Expr.eval, BinOp.eval, h21, h19, hw, h2j, haddr, hkind]
  cases ev with
  | tree e =>
    have h := triple_above (Rs := Rs) (L := T) st1
      (treeProg_triple (G := G) (S := S') (e := e) (p := p) (ω := ω) st1 hw ⟨hTm, hTA, hAB, hBw⟩
        hreg hEnc) above_treeProg hRs
    refine triple_cost_mono (triple_conseq (triple_cond_zero (s := occProg) h
      (fun st hst => by subst hst; simpa [kindOf] using hg)) (fun _ h => h)
      (fun o st ⟨⟨ho, hK, hE⟩, hR, hm⟩ => ⟨ho, hK, hE, hR 2 (Or.inl rfl), hm⟩) le_rfl) ?_
    simp only [evCost, evAddr, Expr.size]; omega
  | occ e =>
    have h := triple_above (Rs := Rs) (L := T) st1
      (occProg_triple (p := p) (ω := ω) G (S := S') (e := e) st1 hw ⟨hTm, hTA, hAB, hBw⟩
        hreg hEnc) above_occProg hRs
    refine triple_cost_mono (triple_conseq (triple_cond_one (t := treeProg) h
      (fun st hst => by subst hst; simpa [kindOf] using hg)) (fun _ h => h)
      (fun o st ⟨⟨ho, hK, hE⟩, hR, hm⟩ => ⟨ho, hK, hE, hR 2 (Or.inl rfl), hm⟩) le_rfl) ?_
    simp only [evCost, evAddr, Expr.size]
    nlinarith

section Run

variable (G : Multigraph (Fin n) (Fin m)) (K B A T Ev : ℕ) (S : PState (Fin m))
  (evs : List (Event (Fin m)))

/-- Invariant of the event loop with `k` events remaining. -/
def RInv (k : ℕ) (st : State) : Prop :=
  k ≤ evs.length ∧ RunRegs n m K B A T evs.length Ev st.regs ∧
    st.regs 19 = evs.length - k ∧ T ≤ st.regs 2 ∧ EvIn Ev evs st.mem ∧
    Enc G K B A T (runEvents G K S (evs.take (evs.length - k))) st.mem

variable {G K B A T Ev S evs}

theorem runBody_triple (hw : 2 < 2 ^ w) (hL : RunLayout w n m K B A T evs.length Ev) (k : ℕ) :
    Triple w p ω (RInv G K B A T Ev S evs (k + 1)) runBody
      (fun o st => o = .normal ∧ RInv G K B A T Ev S evs k st) (evCost n K + 22) := by
  intro st hI
  obtain ⟨hk, hreg, h19, h2, hEv, hEnc⟩ := hI
  obtain ⟨h0, h1, h10, h11, h12, h13, h20, h21⟩ := hreg
  obtain ⟨hL', hmEv, hEvT⟩ := hL
  have hL'' := hL'
  obtain ⟨hTm, hTA, hAB, hBw⟩ := hL'
  set q := evs.length with hq
  set j := q - (k + 1) with hjdef
  have hj : j < q := by omega
  obtain ⟨hkind, hedge⟩ := hEv j hj
  let st1 : State := { st with regs := Function.update st.regs 14 ((edgeOf evs[j] : Fin m) : ℕ) }
  have hEvw : Ev + 2 * j + 1 < 2 ^ w := by omega
  have t1 : Triple w p ω (· = st) (.assign 14 (.load (.bin .add evAddr (.const 1))))
      (fun o s => o = .normal ∧ s = st1) 9 := by
    refine triple_conseq (triple_assign _ _ _) (fun s hs => ?_) (fun _ _ h => h)
      (by simp [evAddr, Expr.size])
    subst hs
    have h2j : 2 * j < 2 ^ w := by omega
    have hEj : Ev + 2 * j < 2 ^ w := by omega
    have hw1 : 1 < 2 ^ w := by omega
    exact ⟨((edgeOf evs[j] : Fin m) : ℕ), by simp [evAddr, Expr.eval, BinOp.eval, h21, h19, hw, hw1, h2j, hEj,
      hEvw, hedge], rfl, rfl⟩
  have hreg1 : Regs n m K B A T ((edgeOf evs[j] : Fin m) : ℕ) st1.regs := by
    simp [Regs, st1, h0, h1, h10, h11, h12, h13]
  have t2 := dispatch_triple (p := p) (ω := ω) G (Ev := Ev) (j := j)
    (runEvents G K S (evs.take j)) evs[j] st1 hw hL'' hreg1 hEnc hkind
    (by simp [st1, h19]) (by simp [st1, h21]) (by omega) (by simpa [st1] using h2)
  have t3 : Triple w p ω (fun st' => (∀ r, Keep r → st'.regs r = st1.regs r) ∧
        Enc G K B A T (step G K (runEvents G K S (evs.take j)) evs[j]) st'.mem ∧
        T ≤ st'.regs 2 ∧ ∀ x, x < T → st'.mem x = st1.mem x)
      (.assign 19 (.bin .add (.reg 19) (.const 1)))
      (fun o s => o = .normal ∧ RInv G K B A T Ev S evs k s) 4 := by
    refine triple_conseq (triple_assign _ _ _) (fun s hs => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨hK, hE, hR2, hm⟩ := hs
    have k19 : s.regs 19 = j := by rw [hK 19 (by simp [Keep])]; simp [st1, h19]
    have hj1 : j + 1 < 2 ^ w := by omega
    have hw1 : 1 < 2 ^ w := by omega
    refine ⟨j + 1, by simp [Expr.eval, BinOp.eval, k19, hw1, hj1], rfl, by omega, ?_, ?_, ?_, ?_,
      ?_⟩
    · have kr : ∀ r, Keep r → r ≠ 14 → r ≠ 19 →
          (Function.update s.regs 19 (j + 1)) r = st.regs r := by
        intro r hr h14 h19'
        rw [Function.update_of_ne h19', hK r hr]
        simp [st1, Function.update_of_ne h14]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (kr 0 (by simp [Keep]) (by omega) (by omega)).trans h0
      · exact (kr 1 (by simp [Keep]) (by omega) (by omega)).trans h1
      · exact (kr 10 (by simp [Keep]) (by omega) (by omega)).trans h10
      · exact (kr 11 (by simp [Keep]) (by omega) (by omega)).trans h11
      · exact (kr 12 (by simp [Keep]) (by omega) (by omega)).trans h12
      · exact (kr 13 (by simp [Keep]) (by omega) (by omega)).trans h13
      · exact (kr 20 (by simp [Keep]) (by omega) (by omega)).trans h20
      · exact (kr 21 (by simp [Keep]) (by omega) (by omega)).trans h21
    · simp; omega
    · simpa using hR2
    · intro i hi
      have hi1 : Ev + 2 * i + 1 < T := by omega
      rw [hm _ (by omega), hm _ hi1]
      exact hEv i hi
    · rw [show q - k = j + 1 by omega, runEvents_take_succ G K S evs j hj]
      exact hE
  exact triple_cost_mono (triple_seq t1 (triple_seq t2 t3)) (by omega) st rfl

theorem runLoop_triple (hw : 2 < 2 ^ w) (hL : RunLayout w n m K B A T evs.length Ev) (k : ℕ) :
    Triple w p ω (RInv G K B A T Ev S evs k) runLoop
      (fun o st => o = .normal ∧ RInv G K B A T Ev S evs 0 st)
      (k * (evCost n K + 26) + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have h := triple_loop (I := RInv G K B A T Ev S evs) (e := .bin .lt (.reg 19) (.reg 20))
    (b := evCost n K + 22) (fun k st hst => ?_) (fun st hst => ?_)
    (runBody_triple (p := p) (ω := ω) hw hL) k
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨hk, ⟨-, -, -, -, -, -, h20, -⟩, h19, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    have hlt : st.regs 19 < st.regs 20 := by rw [h19, h20]; omega
    rw [eval_lt hw1]; simp [hlt]
  · obtain ⟨-, ⟨-, -, -, -, -, -, h20, -⟩, h19, -⟩ := hst
    rw [eval_lt hw1, h19, h20]; simp

/-- **A whole event list refines the process.** From a state with the parameter registers, the
event list in memory and an encoding of `S`, `runProg` halts normally in a state encoding
`runEvents G K S evs`, at cost `q (C + 26) + 10` (`q` events, `C = evCost n K`). -/
theorem runProg_triple (st0 : State) (hw : 2 < 2 ^ w)
    (hL : RunLayout w n m K B A T evs.length Ev)
    (hreg : RunRegs n m K B A T evs.length Ev st0.regs) (hEv : EvIn Ev evs st0.mem)
    (hEnc : Enc G K B A T S st0.mem) :
    Triple w p ω (· = st0) runProg
      (fun o st => o = .normal ∧ Enc G K B A T (runEvents G K S evs) st.mem)
      (evs.length * (evCost n K + 26) + 10) := by
  have hw1 : 1 < 2 ^ w := by omega
  obtain ⟨h0, h1, h10, h11, h12, h13, h20, h21⟩ := hreg
  let st1 : State := { st0 with regs := Function.update st0.regs 2 T }
  let st2 : State := { st1 with regs := Function.update st1.regs 19 0 }
  have t1 : Triple w p ω (· = st0) (.assign 2 (.reg 13)) (fun o s => o = .normal ∧ s = st1) 2 := by
    refine triple_conseq (triple_assign _ _ _) (fun s hs => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst hs
    exact ⟨T, by simp [Expr.eval, h13], rfl, rfl⟩
  have t2 : Triple w p ω (· = st1) (.assign 19 (.const 0))
      (fun o s => o = .normal ∧ RInv G K B A T Ev S evs evs.length s) 2 := by
    refine triple_conseq (triple_assign _ _ _) (fun s hs => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    subst hs
    refine ⟨0, by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega], rfl, le_rfl, ?_, by simp, by simp [st1], ?_, ?_⟩
    · simp [RunRegs, st1, h0, h1, h10, h11, h12, h13, h20, h21]
    · simpa [st1] using hEv
    · simpa [st1, runEvents] using hEnc
  have t3 := runLoop_triple (p := p) (ω := ω) (G := G) (S := S) hw hL evs.length
  refine triple_conseq (triple_seq t1 (triple_seq t2 t3)) (fun _ h => h) (fun o st h => ?_)
    (by omega)
  obtain ⟨ho, -, -, -, -, -, hE⟩ := h
  exact ⟨ho, by simpa using hE⟩

end Run

/-! ### Initialisation followed by the event list -/

lemma initMem3_below (M : ℕ → ℕ) {n m K B A T x : ℕ} (hTA : T + m ≤ A) (hAB : A + K * m ≤ B)
    (hx : x < T) : initMem3 M n m K B A T x = M x := by
  simp only [initMem3, fillMem]; split_ifs <;> first | rfl | omega

/-- **Initialise, then run the events.** From the parameter registers, the edge array and the
event list in memory, `initProg; runProg` halts normally in a state encoding
`runEvents G K PState.empty evs`, at cost `12m + 12Km + 16Kn + q (C + 26) + 53`. -/
theorem runAll_triple (G : Multigraph (Fin n) (Fin m)) {K B A T Ev : ℕ}
    (evs : List (Event (Fin m))) (st0 : State) (hw : 2 < 2 ^ w)
    (hL : RunLayout w n m K B A T evs.length Ev)
    (hreg : RunRegs n m K B A T evs.length Ev st0.regs) (hE : EdgesIn G st0.mem)
    (hEv : EvIn Ev evs st0.mem) :
    Triple w p ω (· = st0) (.seq initProg runProg)
      (fun o st => o = .normal ∧
        Enc G K B A T (runEvents G K (PState.empty : PState (Fin m)) evs) st.mem)
      (m * 12 + K * m * 12 + K * n * 16 + evs.length * (evCost n K + 26) + 53) := by
  have hw1 : 1 < 2 ^ w := by omega
  have hL' := hL
  obtain ⟨hLay, hmEv, hEvT⟩ := hL'
  have hLay' := hLay
  obtain ⟨hTm, hTA, hAB, hBw⟩ := hLay'
  obtain ⟨h0, h1, h10, h11, h12, h13, h20, h21⟩ := hreg
  have t1 := initProg_triple (p := p) (ω := ω) st0 hw1 hLay ⟨h0, h1, h10, h11, h12, h13⟩
  have t2 : Triple w p ω (fun st => (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = st0.regs r) ∧
        st.mem = initMem3 st0.mem n m K B A T) runProg
      (fun o st => o = .normal ∧
        Enc G K B A T (runEvents G K (PState.empty : PState (Fin m)) evs) st.mem)
      (evs.length * (evCost n K + 26) + 10) := by
    rintro st ⟨hR, hM⟩
    refine runProg_triple (G := G) (S := PState.empty) st hw hL ?_ ?_ ?_ st rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [hR _ (by omega) (by omega)] <;> assumption
    · intro i hi
      have hi1 : Ev + 2 * i + 1 < T := by omega
      rw [hM, initMem3_below _ hTA hAB (by omega), initMem3_below _ hTA hAB hi1]
      exact hEv i hi
    · rw [hM]; exact enc_initMem3 G hLay hE
  refine triple_cost_mono (triple_seq (triple_conseq t1 (fun _ h => h)
    (fun o st ⟨ho, hR, hM⟩ => ⟨ho, hR, hM⟩) le_rfl) t2) (by omega)

end ExactMinCut.Section08.RunProgram

import Mathlib
import ExactMinCut.Section08.RunProgram
import ExactMinCut.Section09.SlotTarget
import ExactMinCut.Model.Programs.ComponentsLinear
import ExactMinCut.Model.Programs.LCAProgram

/-!
# Generating the §8.3 event list from slot counts on the machine

Paper reference: §8.3 / §9.2. The slot process (`SlotDrift.lean`) is a run of the conceptual
process on the explicit event list `evsOf S h` (`stOf_eq_run`): slot `k` (batch `k / m`, edge
`slotEdge k`) contributes, at the start of a batch, the initial-tree insertions of that batch, then
`h[k]` occurrences of its edge. This file writes that list into memory with a verified machine
program, in the `(kind, edge)` word-pair format of `RunProgram.EvIn`, and chains it with the
verified event-list program `RunProgram.runAll_triple`.

**Input** (`GenIn`, word memory below the output base `Ev`, edges are `Fin m`):
* slot counts `h[k]` at `H + k` (`k < L = h.length`);
* the slot-edge table `(slotEdge j : ℕ)` at `OR + j` (`j < m`) — `slotEdge` is defined through
  `Fintype.equivFin`, so its order is an input table rather than the identity;
* for every batch start `k` (`k % m = 0`), batch `b = k / m`: offsets `TO + b`, `TO + b + 1` and the
  batch's initial-tree list `S.trees b` at `TL + mem(TO + b) + t`.

Registers: `1 = m`, `21 = Ev`, `30 = L`, `31 = H`, `32 = TO`, `33 = TL`, `34 = OR`;
scratch `20` (number of events written), `35`–`39`.

**Results.**
* `genProg_triple`: `genProg` halts normally having written exactly `evsOf S h` at `Ev`
  (`EvIn`), with register `20 = (evsOf S h).length`, every non-scratch register and all memory
  below `Ev` unchanged; cost `≤ 54 L + 34 q + 10`, `q = (evsOf S h).length` (`O(L + q)`).
* `genRun_triple`: generation, then initialisation and the event loop of `RunProgram`, ends in a
  memory encoding `stOf G K S h`, the state of the slot model (`Enc`).
-/

namespace ExactMinCut.Section09.EventGen

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08
open ExactMinCut.Section08.StepProgram ExactMinCut.Section08.RunProgram
open ExactMinCut.Model.Programs.CCLin (T_assign T_store T_seq T_condT T_condF T_nop T_fin)
open Finset

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {m : ℕ}

/-! ### The program -/

/-- `Ev + 2c` (`Ev` in register `21`, `c` in register `20`). -/
def addrK : Expr := .bin .add (.reg 21) (.bin .mul (.const 2) (.reg 20))

/-- `Ev + 2c + 1`. -/
def addrE : Expr := .bin .add addrK (.const 1)

/-- `c := c + 1`. -/
def incC : Stmt := .assign 20 (.bin .add (.reg 20) (.const 1))

/-- Append the event `(kind, edge)` to the list. -/
def emit (kE eE : Expr) : Stmt := .seq (.store addrK kE) (.seq (.store addrE eE) incC)

/-- The tree edge `mem[TL + t]`. -/
def treeEdgeE : Expr := .load (.bin .add (.reg 33) (.reg 36))

/-- One initial-tree insertion. -/
def treeBody : Stmt :=
  .seq (emit (.const 0) treeEdgeE) (.assign 36 (.bin .add (.reg 36) (.const 1)))

/-- `while t < tend: emit tree`. -/
def treeLoop : Stmt := .loop (.bin .lt (.reg 36) (.reg 37)) treeBody

/-- One occurrence of the slot's edge. -/
def copyBody : Stmt :=
  .seq (emit (.const 1) (.reg 39)) (.assign 38 (.bin .sub (.reg 38) (.const 1)))

/-- `while j ≠ 0: emit occurrence`. -/
def copyLoop : Stmt := .loop (.reg 38) copyBody

/-- The batch `k / m`. -/
def batchE : Expr := .bin .div (.reg 35) (.reg 1)

/-- The initial trees of the batch. -/
def treesPart : Stmt :=
  .seq (.assign 36 (.load (.bin .add (.reg 32) batchE)))
    (.seq (.assign 37 (.load (.bin .add (.bin .add (.reg 32) batchE) (.const 1)))) treeLoop)

/-- `k % m = 0`. -/
def isStart : Expr := .bin .eq (.bin .mod (.reg 35) (.reg 1)) (.const 0)

/-- One slot `k`. -/
def slotBody : Stmt :=
  .seq (.cond isStart treesPart .nop)
    (.seq (.assign 38 (.load (.bin .add (.reg 31) (.reg 35))))
      (.seq (.assign 39 (.load (.bin .add (.reg 34) (.bin .mod (.reg 35) (.reg 1)))))
        (.seq copyLoop (.assign 35 (.bin .add (.reg 35) (.const 1))))))

/-- `while k < L: slot k`. -/
def genLoop : Stmt := .loop (.bin .lt (.reg 35) (.reg 30)) slotBody

/-- **The generator.** -/
def genProg : Stmt := .seq (.assign 20 (.const 0)) (.seq (.assign 35 (.const 0)) genLoop)

/-! ### Generator states -/

/-- Scratch registers. -/
def Scr (r : ℕ) : Prop := r = 20 ∨ r = 35 ∨ r = 36 ∨ r = 37 ∨ r = 38 ∨ r = 39

/-- Parameters untouched, memory below `Ev` untouched, and the list `l` written at `Ev`. -/
def Base (R M0 : ℕ → ℕ) (Ev : ℕ) (l : List (Event (Fin m))) (st : State) : Prop :=
  (∀ r, ¬ Scr r → st.regs r = R r) ∧ st.regs 20 = l.length ∧ (∀ x < Ev, st.mem x = M0 x) ∧
    EvIn Ev l st.mem

lemma not_scr {r : ℕ} (h20 : r ≠ 20) (h35 : r ≠ 35) (h36 : r ≠ 36) (h37 : r ≠ 37)
    (h38 : r ≠ 38) (h39 : r ≠ 39) : ¬ Scr r := by
  rintro (h | h | h | h | h | h) <;> contradiction

/-- **Appending one event.** -/
theorem emit_triple {R M0 : ℕ → ℕ} {Ev : ℕ} {l : List (Event (Fin m))} {st : State}
    (hB : Base R M0 Ev l st) (hEv : R 21 = Ev) (hw : 2 < 2 ^ w)
    (hW : Ev + 2 * l.length + 1 < 2 ^ w) {kE eE : Expr} (ev : Event (Fin m))
    (hk : kE.eval w st = some (kindOf ev))
    (he : ∀ st' : State, st'.regs = st.regs → (∀ x < Ev, st'.mem x = st.mem x) →
      eE.eval w st' = some ((edgeOf ev : Fin m) : ℕ)) :
    Triple w p ω (· = st) (emit kE eE)
      (fun o st' => o = .normal ∧ Base R M0 Ev (l ++ [ev]) st' ∧
        ∀ r, r ≠ 20 → st'.regs r = st.regs r)
      (kE.size + eE.size + 20) := by
  obtain ⟨hR, h20, hM, hI⟩ := hB
  have h21 : st.regs 21 = Ev := by rw [hR 21 (by simp [Scr])]; exact hEv
  have hw1 : 1 < 2 ^ w := by omega
  have c1 : 2 * l.length < 2 ^ w := by omega
  have c2 : Ev + 2 * l.length < 2 ^ w := by omega
  have eK : addrK.eval w st = some (Ev + 2 * l.length) := by
    simp [addrK, Expr.eval, BinOp.eval, h21, h20, hw, c1, c2]
  let st1 : State := { st with
    mem := Function.update st.mem (Ev + 2 * l.length) (kindOf ev)
    touched := st.touch (Ev + 2 * l.length) }
  have eE1 : addrE.eval w st1 = some (Ev + 2 * l.length + 1) := by
    simp [addrE, addrK, Expr.eval, BinOp.eval, st1, h21, h20, hw, hw1, c1, c2, hW]
  have eV1 : eE.eval w st1 = some ((edgeOf ev : Fin m) : ℕ) :=
    he st1 rfl (fun x hx => by
      simp [st1, Function.update_of_ne (show x ≠ Ev + 2 * l.length by omega)])
  let st2 : State := { st1 with
    mem := Function.update st1.mem (Ev + 2 * l.length + 1) ((edgeOf ev : Fin m) : ℕ),
    touched := st1.touch (Ev + 2 * l.length + 1) }
  have c3 : l.length + 1 < 2 ^ w := by omega
  have eC : (Expr.bin .add (.reg 20) (.const 1)).eval w st2 = some (l.length + 1) := by
    simp [Expr.eval, BinOp.eval, st2, st1, h20, hw1, c3]
  refine triple_cost_mono (T_seq (T_store eK hk) (T_seq (T_store eE1 eV1)
    (T_fin (T_assign (r := 20) eC) ?_))) (by simp [addrK, addrE, Expr.size]; omega)
  refine ⟨rfl, ⟨fun r hr => ?_, ?_, fun x hx => ?_, fun i hi => ?_⟩, fun r hr => ?_⟩
  · have : r ≠ 20 := fun h => hr (Or.inl h)
    simp [Function.update_of_ne this, hR r hr]
  · simp
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hM x hx]
  · simp only [List.length_append, List.length_singleton] at hi
    dsimp only
    rcases Nat.lt_or_ge i l.length with hil | hil
    · rw [List.getElem_append_left hil]
      obtain ⟨a1, a2⟩ := hI i hil
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ⟨a1, a2⟩
    · have hil' : i = l.length := by omega
      subst hil'
      rw [List.getElem_append_right le_rfl]
      simp
  · simp [Function.update_of_ne hr]


lemma base_upd {R M0 : ℕ → ℕ} {Ev : ℕ} {l : List (Event (Fin m))} {st : State}
    (hB : Base R M0 Ev l st) {r v : ℕ} (hr : Scr r) (hr20 : r ≠ 20) :
    Base R M0 Ev l { st with regs := Function.update st.regs r v } := by
  obtain ⟨hR, h20, hM, hI⟩ := hB
  refine ⟨fun r' hr' => ?_, ?_, hM, hI⟩
  · show Function.update st.regs r v r' = R r'
    rw [Function.update_of_ne (fun h => by subst h; exact hr' hr), hR r' hr']
  · show Function.update st.regs r v 20 = l.length
    rw [Function.update_of_ne (Ne.symm hr20), h20]

/-! ### The initial-tree loop -/

section TreeLoop

variable (R M0 : ℕ → ℕ) (Ev q k s0 TL : ℕ) (Ts : List (Fin m)) (l0 : List (Event (Fin m)))

/-- Tree-loop invariant with `r` insertions remaining. -/
def TInv (r : ℕ) (st : State) : Prop :=
  r ≤ Ts.length ∧ st.regs 36 = s0 + (Ts.length - r) ∧ st.regs 37 = s0 + Ts.length ∧
    st.regs 35 = k ∧ Base R M0 Ev (l0 ++ (Ts.take (Ts.length - r)).map Event.tree) st

variable {R M0 Ev q k s0 TL Ts l0}

/-- After the insertion: `t := t + 1`. -/
theorem tree_tail {st : State} {r : ℕ} (hr : r + 1 ≤ Ts.length)
    (h36 : st.regs 36 = s0 + (Ts.length - (r + 1))) (h37 : st.regs 37 = s0 + Ts.length)
    (h35 : st.regs 35 = k) (hdl : Ts.length - (r + 1) < Ts.length) (hw1 : 1 < 2 ^ w)
    (hv : s0 + Ts.length < 2 ^ w) :
    Triple w p ω (fun st' => Base R M0 Ev
        ((l0 ++ (Ts.take (Ts.length - (r + 1))).map Event.tree) ++
          [.tree Ts[Ts.length - (r + 1)]]) st' ∧ ∀ r, r ≠ 20 → st'.regs r = st.regs r)
      (.assign 36 (.bin .add (.reg 36) (.const 1)))
      (fun o st => o = .normal ∧ TInv R M0 Ev k s0 Ts l0 r st) 4 := by
  rintro st' ⟨hB', hr'⟩
  have hv' : s0 + (Ts.length - (r + 1)) + 1 < 2 ^ w := by omega
  refine (T_fin (T_assign (r := 36) (v := s0 + (Ts.length - (r + 1)) + 1) ?_) ?_) st' rfl
  · simp [Expr.eval, BinOp.eval, hr' 36 (by decide), h36, hw1, hv']
  · refine ⟨rfl, by omega, by simp; omega, ?_, ?_, ?_⟩
    · simp [Function.update_of_ne, hr' 37 (by decide), h37]
    · simp [Function.update_of_ne, hr' 35 (by decide), h35]
    · have hl : l0 ++ (Ts.take (Ts.length - r)).map Event.tree =
          (l0 ++ (Ts.take (Ts.length - (r + 1))).map Event.tree) ++
            [.tree Ts[Ts.length - (r + 1)]] := by
        rw [show Ts.length - r = Ts.length - (r + 1) + 1 by omega,
          List.take_succ_eq_append_getElem hdl]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      rw [hl]
      exact base_upd hB' (by simp [Scr]) (by decide)

theorem treeBody_triple (hEv : R 21 = Ev) (hTL : R 33 = TL) (hw : 2 < 2 ^ w)
    (hW : Ev + 2 * q < 2 ^ w) (hq : l0.length + Ts.length ≤ q)
    (hLay : TL + (s0 + Ts.length) ≤ Ev)
    (hdat : ∀ t (ht : t < Ts.length), M0 (TL + (s0 + t)) = (Ts[t] : ℕ)) (r : ℕ) :
    Triple w p ω (TInv R M0 Ev k s0 Ts l0 (r + 1)) treeBody
      (fun o st => o = .normal ∧ TInv R M0 Ev k s0 Ts l0 r st) 30 := by
  rintro st ⟨hr, h36, h37, h35, hB⟩
  have hdl : Ts.length - (r + 1) < Ts.length := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have hR33 : st.regs 33 = TL := by rw [hB.1 33 (by simp [Scr])]; exact hTL
  have hlen : (l0 ++ (Ts.take (Ts.length - (r + 1))).map Event.tree).length =
      l0.length + (Ts.length - (r + 1)) := by
    simp [List.length_take]
  have hW' : Ev + 2 * (l0 ++ (Ts.take (Ts.length - (r + 1))).map Event.tree).length + 1 <
      2 ^ w := by rw [hlen]; omega
  have hA : TL + (s0 + (Ts.length - (r + 1))) < 2 ^ w := by omega
  have t1 := emit_triple (p := p) (ω := ω) hB hEv hw hW' (kE := .const 0) (eE := treeEdgeE)
    (.tree Ts[Ts.length - (r + 1)]) (by simp [Expr.eval, kindOf]) (fun st' hr' hm' => by
      have hx : st'.mem (TL + (s0 + (Ts.length - (r + 1)))) = (Ts[Ts.length - (r + 1)] : ℕ) := by
        rw [hm' _ (by omega), hB.2.2.1 _ (by omega), hdat _ hdl]
      simp [treeEdgeE, Expr.eval, BinOp.eval, hr', hR33, h36, hA, edgeOf, hx])
  have key : Triple w p ω (· = st) treeBody
      (fun o st => o = .normal ∧ TInv R M0 Ev k s0 Ts l0 r st) 30 := by
    refine triple_cost_mono (triple_seq (M := fun st' => Base R M0 Ev
        ((l0 ++ (Ts.take (Ts.length - (r + 1))).map Event.tree) ++
          [.tree Ts[Ts.length - (r + 1)]]) st' ∧
        ∀ r, r ≠ 20 → st'.regs r = st.regs r)
      (triple_conseq t1 (fun _ h => h) (fun o x ⟨ho, hx, hy⟩ => ⟨ho, hx, hy⟩) le_rfl)
      (tree_tail hr h36 h37 h35 hdl hw1 (by omega)))
      (by simp [Expr.size, treeEdgeE])
  exact key st rfl

theorem treeLoop_triple (hEv : R 21 = Ev) (hTL : R 33 = TL) (hw : 2 < 2 ^ w)
    (hW : Ev + 2 * q < 2 ^ w) (hq : l0.length + Ts.length ≤ q)
    (hLay : TL + (s0 + Ts.length) ≤ Ev)
    (hdat : ∀ t (ht : t < Ts.length), M0 (TL + (s0 + t)) = (Ts[t] : ℕ)) :
    Triple w p ω (TInv R M0 Ev k s0 Ts l0 Ts.length) treeLoop
      (fun o st => o = .normal ∧ TInv R M0 Ev k s0 Ts l0 0 st) (34 * Ts.length + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have := triple_loop (p := p) (ω := ω) (I := TInv R M0 Ev k s0 Ts l0)
    (e := .bin .lt (.reg 36) (.reg 37)) (b := 30)
    (fun r st ⟨hr, h36, h37, _⟩ => ⟨1, by
      rw [eval_lt hw1, h36, h37]
      simp [show s0 + (Ts.length - (r + 1)) < s0 + Ts.length by omega], one_ne_zero⟩)
    (fun st ⟨_, h36, h37, _⟩ => by rw [eval_lt hw1, h36, h37]; simp)
    (treeBody_triple hEv hTL hw hW hq hLay hdat) Ts.length
  exact triple_cost_mono this (by simp [Expr.size]; omega)

end TreeLoop

/-! ### The occurrence loop -/

section CopyLoop

variable (R M0 : ℕ → ℕ) (Ev q k x : ℕ) (e : Fin m) (l1 : List (Event (Fin m)))

/-- Copy-loop invariant with `r` occurrences remaining. -/
def CInv (r : ℕ) (st : State) : Prop :=
  r ≤ x ∧ st.regs 38 = r ∧ st.regs 39 = (e : ℕ) ∧ st.regs 35 = k ∧
    Base R M0 Ev (l1 ++ List.replicate (x - r) (Event.occ e)) st

variable {R M0 Ev q k x e l1}

/-- After the occurrence: `j := j - 1`. -/
theorem copy_tail {st : State} {r : ℕ} (hr : r + 1 ≤ x) (h38 : st.regs 38 = r + 1)
    (h39 : st.regs 39 = (e : ℕ)) (h35 : st.regs 35 = k) (hw1 : 1 < 2 ^ w) (hv : r < 2 ^ w) :
    Triple w p ω (fun st' => Base R M0 Ev
        ((l1 ++ List.replicate (x - (r + 1)) (Event.occ e)) ++ [.occ e]) st' ∧
        ∀ r, r ≠ 20 → st'.regs r = st.regs r)
      (.assign 38 (.bin .sub (.reg 38) (.const 1)))
      (fun o st => o = .normal ∧ CInv R M0 Ev k x e l1 r st) 4 := by
  rintro st' ⟨hB', hr'⟩
  refine (T_fin (T_assign (r := 38) (v := r) ?_) ?_) st' rfl
  · simp [Expr.eval, BinOp.eval, hr' 38 (by decide), h38, hw1, hv]
  · refine ⟨rfl, by omega, by simp, ?_, ?_, ?_⟩
    · simp [Function.update_of_ne, hr' 39 (by decide), h39]
    · simp [Function.update_of_ne, hr' 35 (by decide), h35]
    · have hl : l1 ++ List.replicate (x - r) (Event.occ e) =
          (l1 ++ List.replicate (x - (r + 1)) (Event.occ e)) ++ [.occ e] := by
        rw [show x - r = x - (r + 1) + 1 by omega, List.replicate_succ']
        simp
      rw [hl]
      exact base_upd hB' (by simp [Scr]) (by decide)

theorem copyBody_triple (hEv : R 21 = Ev) (hw : 2 < 2 ^ w) (hW : Ev + 2 * q < 2 ^ w)
    (hq : l1.length + x ≤ q) (r : ℕ) :
    Triple w p ω (CInv R M0 Ev k x e l1 (r + 1)) copyBody
      (fun o st => o = .normal ∧ CInv R M0 Ev k x e l1 r st) 27 := by
  rintro st ⟨hr, h38, h39, h35, hB⟩
  have hw1 : 1 < 2 ^ w := by omega
  have hlen : (l1 ++ List.replicate (x - (r + 1)) (Event.occ e)).length =
      l1.length + (x - (r + 1)) := by simp
  have hW' : Ev + 2 * (l1 ++ List.replicate (x - (r + 1)) (Event.occ e)).length + 1 < 2 ^ w := by
    rw [hlen]; omega
  have t1 := emit_triple (p := p) (ω := ω) hB hEv hw hW' (kE := .const 1) (eE := .reg 39)
    (.occ e) (by simp [Expr.eval, kindOf, hw1])
    (fun st' hr' _ => by simp [Expr.eval, hr', h39, edgeOf])
  have key : Triple w p ω (· = st) copyBody
      (fun o st => o = .normal ∧ CInv R M0 Ev k x e l1 r st) 27 := by
    refine triple_cost_mono (triple_seq (M := fun st' => Base R M0 Ev
        ((l1 ++ List.replicate (x - (r + 1)) (Event.occ e)) ++ [.occ e]) st' ∧
        ∀ r, r ≠ 20 → st'.regs r = st.regs r)
      (triple_conseq t1 (fun _ h => h) (fun o x ⟨ho, hx, hy⟩ => ⟨ho, hx, hy⟩) le_rfl)
      (copy_tail hr h38 h39 h35 hw1 (by omega)))
      (by simp [Expr.size])
  exact key st rfl

theorem copyLoop_triple (hEv : R 21 = Ev) (hw : 2 < 2 ^ w) (hW : Ev + 2 * q < 2 ^ w)
    (hq : l1.length + x ≤ q) :
    Triple w p ω (CInv R M0 Ev k x e l1 x) copyLoop
      (fun o st => o = .normal ∧ CInv R M0 Ev k x e l1 0 st) (29 * x + 2) := by
  have := triple_loop (p := p) (ω := ω) (I := CInv R M0 Ev k x e l1)
    (e := .reg 38) (b := 27)
    (fun r st ⟨_, h38, _⟩ => ⟨r + 1, by simp [Expr.eval, h38], Nat.succ_ne_zero r⟩)
    (fun st ⟨_, h38, _⟩ => by simp [Expr.eval, h38])
    (copyBody_triple hEv hw hW hq) x
  exact triple_cost_mono this (by simp [Expr.size]; omega)

end CopyLoop

/-! ### List facts -/

section Lists

variable [Nonempty (Fin m)] (S : Schedule (Fin m))

/-- The initial-tree insertions of slot `k`. -/
def tl (k : ℕ) : List (Event (Fin m)) :=
  if k % m = 0 then (S.trees (k / m)).map Event.tree else []

lemma slotEdge_mod (k : ℕ) : slotEdge (E := Fin m) (k % m) = slotEdge (E := Fin m) k := by
  unfold slotEdge
  congr 2
  simp [Fintype.card_fin]

lemma slotEvents_eq (k x : ℕ) :
    slotEvents S k x = tl S k ++ List.replicate x (.occ (slotEdge (E := Fin m) k)) := by
  simp [slotEvents, tl, slotBatch, Fintype.card_fin]

lemma evsOf_take_succ (h : List ℕ) {k : ℕ} (hk : k < h.length) :
    evsOf S (h.take (k + 1)) = evsOf S (h.take k) ++ slotEvents S k h[k] := by
  rw [List.take_succ_eq_append_getElem hk, evsOf_snoc, List.length_take,
    Nat.min_eq_left hk.le]

lemma length_evsOf_take (h : List ℕ) :
    ∀ j, j ≤ h.length → (evsOf S (h.take j)).length =
      ∑ k ∈ range j, (slotEvents S k (h.getD k 0)).length
  | 0, _ => by simp [evsOf]
  | j + 1, hj => by
    rw [evsOf_take_succ S h (by omega), List.length_append, length_evsOf_take h j (by omega),
      sum_range_succ, List.getD_eq_getElem _ _ (by omega)]

lemma length_evsOf (h : List ℕ) :
    (evsOf S h).length = ∑ k ∈ range h.length, (slotEvents S k (h.getD k 0)).length := by
  rw [← length_evsOf_take S h h.length le_rfl, List.take_length]

lemma length_evsOf_take_le (h : List ℕ) {j : ℕ} (hj : j ≤ h.length) :
    (evsOf S (h.take j)).length ≤ (evsOf S h).length := by
  rw [length_evsOf_take S h j hj, length_evsOf]
  exact sum_le_sum_of_subset (range_subset_range.2 hj)

end Lists

/-! ### Input layout -/

/-- The generator's input in memory `M`, all below the output base `Ev`. -/
structure GenIn [Nonempty (Fin m)] (S : Schedule (Fin m)) (h : List ℕ) (Ev H TO TL OR : ℕ)
    (M : ℕ → ℕ) : Prop where
  cnt : ∀ k (hk : k < h.length), M (H + k) = h[k]
  cntLay : H + h.length ≤ Ev
  ord : ∀ j < m, M (OR + j) = (slotEdge (E := Fin m) j : ℕ)
  ordLay : OR + m ≤ Ev
  toLay : ∀ k < h.length, k % m = 0 → TO + k / m + 1 < Ev
  trLen : ∀ k < h.length, k % m = 0 →
    M (TO + k / m + 1) = M (TO + k / m) + (S.trees (k / m)).length
  trLay : ∀ k < h.length, k % m = 0 → TL + M (TO + k / m + 1) ≤ Ev
  trDat : ∀ k < h.length, k % m = 0 → ∀ t (ht : t < (S.trees (k / m)).length),
    M (TL + (M (TO + k / m) + t)) = ((S.trees (k / m))[t] : ℕ)

/-- The parameter registers of the generator. -/
def GenRegs (m Ev L H TO TL OR : ℕ) (R : ℕ → ℕ) : Prop :=
  R 1 = m ∧ R 21 = Ev ∧ R 30 = L ∧ R 31 = H ∧ R 32 = TO ∧ R 33 = TL ∧ R 34 = OR

/-! ### One slot -/

section Slot

variable [Nonempty (Fin m)] {S : Schedule (Fin m)} {h : List ℕ} {R M0 : ℕ → ℕ}
  {Ev H TO TL OR q : ℕ}

/-- The initial trees of slot `k` (nothing unless `k` starts a batch). -/
theorem treesCond_triple (hin : GenIn S h Ev H TO TL OR M0)
    (hR : GenRegs m Ev h.length H TO TL OR R) (hw : 2 < 2 ^ w) (hW : Ev + 2 * q < 2 ^ w)
    {k : ℕ} (hk : k < h.length) {l : List (Event (Fin m))}
    (hq : l.length + (tl S k).length ≤ q) :
    Triple w p ω (fun st => Base R M0 Ev l st ∧ st.regs 35 = k) (.cond isStart treesPart .nop)
      (fun o st => o = .normal ∧ Base R M0 Ev (l ++ tl S k) st ∧ st.regs 35 = k)
      (34 * (tl S k).length + 28) := by
  rintro st ⟨hB, h35⟩
  obtain ⟨r1, r21, r30, r31, r32, r33, r34⟩ := hR
  have hw1 : 1 < 2 ^ w := by omega
  have h1 : st.regs 1 = m := by rw [hB.1 1 (by simp [Scr])]; exact r1
  have h32 : st.regs 32 = TO := by rw [hB.1 32 (by simp [Scr])]; exact r32
  have hkw : k < 2 ^ w := by have := hin.cntLay; omega
  have hmodw : k % m < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) hkw
  have hdivw : k / m < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hkw
  by_cases hs : k % m = 0
  · have eS : isStart.eval w st = some 1 := by
      simp [isStart, Expr.eval, BinOp.eval, h35, h1, hw1, hs]
    have htl : tl S k = (S.trees (k / m)).map Event.tree := by simp [tl, hs]
    have hToL := hin.toLay k hk hs
    have hA1 : TO + k / m < 2 ^ w := by omega
    have hA2 : TO + k / m + 1 < 2 ^ w := by omega
    have e1 : (Expr.load (.bin .add (.reg 32) batchE)).eval w st = some (M0 (TO + k / m)) := by
      simp [batchE, Expr.eval, BinOp.eval, h32, h35, h1, hdivw, hA1, hB.2.2.1 (TO + k / m) (by omega)]
    let st1 : State := { st with regs := Function.update st.regs 36 (M0 (TO + k / m)) }
    have e2 : (Expr.load (.bin .add (.bin .add (.reg 32) batchE) (.const 1))).eval w st1 =
        some (M0 (TO + k / m) + (S.trees (k / m)).length) := by
      simp [st1, batchE, Expr.eval, BinOp.eval, h32, h35, h1, hdivw, hA1, hA2, hw1,
        hB.2.2.1 _ hToL, hin.trLen k hk hs]
    let st2 : State := { st1 with
      regs := Function.update st1.regs 37 (M0 (TO + k / m) + (S.trees (k / m)).length) }
    have hI : TInv R M0 Ev k (M0 (TO + k / m)) (S.trees (k / m)) l (S.trees (k / m)).length
        st2 := by
      refine ⟨le_rfl, by simp [st2, st1], by simp [st2], by simp [st2, st1, h35], ?_⟩
      simp only [Nat.sub_self, List.take_zero, List.map_nil, List.append_nil]
      exact base_upd (base_upd hB (by simp [Scr]) (by decide)) (by simp [Scr]) (by decide)
    have tL := treeLoop_triple (p := p) (ω := ω) (q := q) r21 r33 hw hW
      (by rw [htl, List.length_map] at hq; exact hq)
      (by have := hin.trLay k hk hs; rw [hin.trLen k hk hs] at this; omega)
      (hin.trDat k hk hs) (l0 := l) (k := k)
    have key : Triple w p ω (· = st) (.cond isStart treesPart .nop)
        (fun o st => o = .normal ∧ Base R M0 Ev (l ++ tl S k) st ∧ st.regs 35 = k)
        (34 * (tl S k).length + 28) := by
      refine triple_cost_mono (T_condT (v := 1) eS one_ne_zero
        (T_seq (T_assign e1) (T_seq (T_assign e2)
          (triple_conseq tL (fun s hs' => hs' ▸ hI) (fun o s ⟨ho, hI0⟩ => ⟨ho, ?_, hI0.2.2.2.1⟩)
            le_rfl)))) ?_
      · have := hI0.2.2.2.2
        rwa [Nat.sub_zero, List.take_length, ← htl] at this
      · simp [isStart, batchE, Expr.size, htl]; omega
    exact key st rfl
  · have eS : isStart.eval w st = some 0 := by
      simp [isStart, Expr.eval, BinOp.eval, h35, h1, hmodw, hs]
    have key : Triple w p ω (· = st) (.cond isStart treesPart .nop)
        (fun o st => o = .normal ∧ Base R M0 Ev (l ++ tl S k) st ∧ st.regs 35 = k)
        (34 * (tl S k).length + 28) := by
      refine triple_cost_mono (T_condF eS (T_fin T_nop ⟨rfl, by simpa [tl, hs] using hB, h35⟩))
        (by simp [isStart, Expr.size])
    exact key st rfl

/-- The occurrences of slot `k`, then `k := k + 1`. -/
theorem slotRest_triple (hin : GenIn S h Ev H TO TL OR M0)
    (hR : GenRegs m Ev h.length H TO TL OR R) (hw : 2 < 2 ^ w) (hW : Ev + 2 * q < 2 ^ w)
    {k : ℕ} (hk : k < h.length) {l : List (Event (Fin m))} (hq : l.length + h[k] ≤ q) :
    Triple w p ω (fun st => Base R M0 Ev l st ∧ st.regs 35 = k)
      (.seq (.assign 38 (.load (.bin .add (.reg 31) (.reg 35))))
        (.seq (.assign 39 (.load (.bin .add (.reg 34) (.bin .mod (.reg 35) (.reg 1)))))
          (.seq copyLoop (.assign 35 (.bin .add (.reg 35) (.const 1))))))
      (fun o st => o = .normal ∧
        Base R M0 Ev (l ++ List.replicate h[k] (.occ (slotEdge (E := Fin m) k))) st ∧
        st.regs 35 = k + 1)
      (29 * h[k] + 21) := by
  rintro st ⟨hB, h35⟩
  obtain ⟨r1, r21, r30, r31, r32, r33, r34⟩ := hR
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr inferInstance
  have hw1 : 1 < 2 ^ w := by omega
  have h1 : st.regs 1 = m := by rw [hB.1 1 (by simp [Scr])]; exact r1
  have h31 : st.regs 31 = H := by rw [hB.1 31 (by simp [Scr])]; exact r31
  have h34 : st.regs 34 = OR := by rw [hB.1 34 (by simp [Scr])]; exact r34
  have hLay := hin.cntLay
  have hOL := hin.ordLay
  have hkm : k % m < m := Nat.mod_lt _ hm
  have hA1 : H + k < 2 ^ w := by omega
  have hA2 : OR + k % m < 2 ^ w := by omega
  have hmodw : k % m < 2 ^ w := by omega
  have e1 : (Expr.load (.bin .add (.reg 31) (.reg 35))).eval w st = some h[k] := by
    simp [Expr.eval, BinOp.eval, h31, h35, hA1, hB.2.2.1 _ (show H + k < Ev by omega),
      hin.cnt k hk]
  let st1 : State := { st with regs := Function.update st.regs 38 h[k] }
  have e2 : (Expr.load (.bin .add (.reg 34) (.bin .mod (.reg 35) (.reg 1)))).eval w st1 =
      some (slotEdge (E := Fin m) k : ℕ) := by
    simp [st1, Expr.eval, BinOp.eval, h34, h35, h1, hmodw, hA2,
      hB.2.2.1 _ (show OR + k % m < Ev by omega), hin.ord _ hkm, slotEdge_mod]
  let st2 : State := { st1 with regs := Function.update st1.regs 39 (slotEdge (E := Fin m) k) }
  have hI : CInv R M0 Ev k h[k] (slotEdge (E := Fin m) k) l h[k] st2 := by
    refine ⟨le_rfl, by simp [st2, st1], by simp [st2], by simp [st2, st1, h35], ?_⟩
    simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
    exact base_upd (base_upd hB (by simp [Scr]) (by decide)) (by simp [Scr]) (by decide)
  have tC := copyLoop_triple (p := p) (ω := ω) (R := R) (M0 := M0) (k := k)
    (e := slotEdge (E := Fin m) k) r21 hw hW hq
  have tInc : Triple w p ω (CInv R M0 Ev k h[k] (slotEdge (E := Fin m) k) l 0)
      (.assign 35 (.bin .add (.reg 35) (.const 1)))
      (fun o st => o = .normal ∧
        Base R M0 Ev (l ++ List.replicate h[k] (.occ (slotEdge (E := Fin m) k))) st ∧
        st.regs 35 = k + 1) 4 := by
    rintro s ⟨-, -, -, h35', hB'⟩
    have hv : k + 1 < 2 ^ w := by omega
    refine (T_fin (T_assign (r := 35) (v := k + 1) ?_) ⟨rfl, ?_, by simp⟩) s rfl
    · simp [Expr.eval, BinOp.eval, h35', hw1, hv]
    · rw [Nat.sub_zero] at hB'
      exact base_upd hB' (by simp [Scr]) (by decide)
  have key : Triple w p ω (· = st)
      (.seq (.assign 38 (.load (.bin .add (.reg 31) (.reg 35))))
        (.seq (.assign 39 (.load (.bin .add (.reg 34) (.bin .mod (.reg 35) (.reg 1)))))
          (.seq copyLoop (.assign 35 (.bin .add (.reg 35) (.const 1))))))
      (fun o st => o = .normal ∧
        Base R M0 Ev (l ++ List.replicate h[k] (.occ (slotEdge (E := Fin m) k))) st ∧
        st.regs 35 = k + 1)
      (29 * h[k] + 21) :=
    triple_cost_mono (T_seq (T_assign e1) (T_seq (T_assign e2)
      (triple_seq (triple_conseq tC (fun s hs => hs ▸ hI) (fun _ _ h => h) le_rfl) tInc)))
      (by simp [Expr.size]; omega)
  exact key st rfl

/-- **One slot.** -/
theorem slotBody_triple (hin : GenIn S h Ev H TO TL OR M0)
    (hR : GenRegs m Ev h.length H TO TL OR R) (hw : 2 < 2 ^ w)
    (hW : Ev + 2 * (evsOf S h).length < 2 ^ w) {k : ℕ} (hk : k < h.length) :
    Triple w p ω (fun st => Base R M0 Ev (evsOf S (h.take k)) st ∧ st.regs 35 = k) slotBody
      (fun o st => o = .normal ∧ Base R M0 Ev (evsOf S (h.take (k + 1))) st ∧
        st.regs 35 = k + 1)
      (34 * (slotEvents S k h[k]).length + 50) := by
  have hsl := evsOf_take_succ S h hk
  rw [slotEvents_eq] at hsl
  have hle := length_evsOf_take_le S h (show k + 1 ≤ h.length by omega)
  rw [hsl] at hle
  simp only [List.length_append, List.length_replicate] at hle
  have t1 := treesCond_triple (p := p) (ω := ω) hin hR hw hW hk
    (l := evsOf S (h.take k)) (by omega)
  have t2 := slotRest_triple (p := p) (ω := ω) hin hR hw hW hk
    (l := evsOf S (h.take k) ++ tl S k) (by simp only [List.length_append]; omega)
  refine triple_cost_mono (triple_seq t1 (triple_conseq t2 (fun _ h => h)
    (fun o st ⟨ho, hB, h35⟩ => ⟨ho, by rw [hsl, ← List.append_assoc]; exact hB, h35⟩) le_rfl))
    ?_
  rw [slotEvents_eq]; simp only [List.length_append, List.length_replicate]; omega

end Slot

/-! ### The generator -/

section Gen

variable [Nonempty (Fin m)] (S : Schedule (Fin m)) (h : List ℕ)

/-- The number of events of slot `k`. -/
noncomputable def sl (k : ℕ) : ℕ := (slotEvents S k (h.getD k 0)).length

variable (R M0 : ℕ → ℕ) (Ev : ℕ)

/-- Main-loop invariant with `r` slots remaining. -/
def MInv (r : ℕ) (st : State) : Prop :=
  r ≤ h.length ∧ st.regs 35 = h.length - r ∧
    Base R M0 Ev (evsOf S (h.take (h.length - r))) st

variable {S h R M0 Ev} {H TO TL OR : ℕ}

theorem genLoop_triple (hin : GenIn S h Ev H TO TL OR M0)
    (hR : GenRegs m Ev h.length H TO TL OR R) (hw : 2 < 2 ^ w)
    (hW : Ev + 2 * (evsOf S h).length < 2 ^ w) :
    Triple w p ω (MInv S h R M0 Ev h.length) genLoop
      (fun o st => o = .normal ∧ MInv S h R M0 Ev 0 st)
      (54 * h.length + 34 * (evsOf S h).length + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have r30 : R 30 = h.length := hR.2.2.1
  have hbody : ∀ r, Triple w p ω (MInv S h R M0 Ev (r + 1)) slotBody
      (fun o st => o = .normal ∧ MInv S h R M0 Ev r st)
      (34 * sl S h (h.length - (r + 1)) + 50) := by
    intro r st ⟨hr, h35, hB⟩
    have hk : h.length - (r + 1) < h.length := by omega
    have t := slotBody_triple (p := p) (ω := ω) hin hR hw hW hk
    refine (triple_conseq t (fun _ h => h)
      (fun o s ⟨ho, hB', h35'⟩ => ⟨ho, by omega, by rw [h35']; omega, by
        rw [show h.length - r = h.length - (r + 1) + 1 by omega]; exact hB'⟩)
      (by simp only [sl]; rw [List.getD_eq_getElem _ _ hk])) st ⟨hB, h35⟩
  have hloop := LCA.triple_loop_var (p := p) (ω := ω) (I := MInv S h R M0 Ev)
    (e := .bin .lt (.reg 35) (.reg 30))
    (fun r st ⟨hr, h35, hB⟩ => ⟨1, by
      rw [eval_lt hw1, h35, hB.1 30 (by simp [Scr]), r30]
      simp [show h.length - (r + 1) < h.length by omega], one_ne_zero⟩)
    (fun st ⟨_, h35, hB⟩ => by
      rw [eval_lt hw1, h35, hB.1 30 (by simp [Scr]), r30]; simp)
    hbody h.length
  refine triple_cost_mono hloop ?_
  have hsum : ∑ j ∈ range h.length, (34 * sl S h (h.length - (j + 1)) + 50 +
      (Expr.bin .lt (.reg 35) (.reg 30)).size + 1) =
      54 * h.length + 34 * (evsOf S h).length := by
    rw [sum_congr rfl (fun j _ => show 34 * sl S h (h.length - (j + 1)) + 50 +
      (Expr.bin .lt (.reg 35) (.reg 30)).size + 1 = 34 * sl S h (h.length - 1 - j) + 54 by
        simp [Expr.size, show h.length - (j + 1) = h.length - 1 - j by omega])]
    rw [sum_add_distrib, ← mul_sum, sum_range_reflect (fun k => sl S h k) h.length,
      length_evsOf]
    simp [sl]; ring
  rw [hsum]; simp [Expr.size]

/-- **The generator writes the slot model's event list.** -/
theorem genProg_triple (st0 : State) (hw : 2 < 2 ^ w)
    (hW : Ev + 2 * (evsOf S h).length < 2 ^ w)
    (hR : GenRegs m Ev h.length H TO TL OR st0.regs) (hin : GenIn S h Ev H TO TL OR st0.mem) :
    Triple w p ω (· = st0) genProg
      (fun o st => o = .normal ∧ Base st0.regs st0.mem Ev (evsOf S h) st)
      (54 * h.length + 34 * (evsOf S h).length + 10) := by
  have hw1 : 1 < 2 ^ w := by omega
  have tL := genLoop_triple (p := p) (ω := ω) hin hR hw hW
  let st1 : State := { st0 with regs := Function.update st0.regs 20 0 }
  let st2 : State := { st1 with regs := Function.update st1.regs 35 0 }
  have hI : MInv S h st0.regs st0.mem Ev h.length st2 := by
    refine ⟨le_rfl, by simp [st2], ⟨fun r hr => ?_, ?_, fun x _ => rfl, ?_⟩⟩
    · have h20 : r ≠ 20 := fun e => hr (Or.inl e)
      have h35 : r ≠ 35 := fun e => hr (Or.inr (Or.inl e))
      simp [st2, st1, Function.update_of_ne h20, Function.update_of_ne h35]
    · simp [st2, st1, evsOf]
    · intro i hi; simp [evsOf] at hi
  refine triple_cost_mono (T_seq (T_assign (r := 20) (v := 0) (by simp [Expr.eval]))
    (T_seq (T_assign (r := 35) (v := 0) (by simp [Expr.eval]))
      (triple_conseq tL (fun s hs => hs ▸ hI)
        (fun o s ⟨ho, _, _, hB⟩ => ⟨ho, by simpa using hB⟩) le_rfl))) ?_
  simp [Expr.size]; omega

end Gen

/-! ### Generation followed by the event-list program -/

/-- **Generate, initialise, run.** From the slot counts and the initial-tree lists in memory, the
generator writes `evsOf S h`, and `RunProgram`'s initialisation and event loop then leave a
memory encoding `stOf G K S h`, the slot model's state after the history `h`. -/
theorem genRun_triple {n : ℕ} [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) (h : List ℕ) {K B A T Ev H TO TL OR : ℕ} (st0 : State)
    (hw : 2 < 2 ^ w) (hL : RunLayout w n m K B A T (evsOf S h).length Ev)
    (hreg : st0.regs 0 = n ∧ st0.regs 10 = B ∧ st0.regs 11 = K ∧ st0.regs 12 = A ∧
      st0.regs 13 = T)
    (hR : GenRegs m Ev h.length H TO TL OR st0.regs) (hE : EdgesIn G st0.mem)
    (hin : GenIn S h Ev H TO TL OR st0.mem) :
    Triple w p ω (· = st0) (.seq genProg (.seq initProg runProg))
      (fun o st => o = .normal ∧ Enc G K B A T (stOf G K S h) st.mem)
      (54 * h.length + 34 * (evsOf S h).length + 10 +
        (m * 12 + K * m * 12 + K * n * 16 + (evsOf S h).length * (evCost n K + 26) + 53) + 1) := by
  obtain ⟨⟨hTm, hTA, hAB, hBw⟩, hmEv, hEvT⟩ := hL
  have hAB' : A ≤ B := le_trans (Nat.le_add_right _ _) hAB
  have hBw' : B < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hBw
  have hW : Ev + 2 * (evsOf S h).length < 2 ^ w := by omega
  have t1 := genProg_triple (p := p) (ω := ω) st0 hw hW hR hin
  refine triple_seq t1 ?_
  intro st hB
  obtain ⟨h0, h10, h11, h12, h13⟩ := hreg
  obtain ⟨r1, r21, -⟩ := hR
  have hreg' : RunRegs n m K B A T (evsOf S h).length Ev st.regs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hB.2.1, ?_⟩ <;>
      rw [hB.1 _ (by simp [Scr])] <;> assumption
  have hE' : EdgesIn G st.mem := by
    intro j
    have hj := j.isLt
    rw [hB.2.2.1 _ (by omega), hB.2.2.1 _ (by omega)]
    exact hE j
  have := runAll_triple (p := p) (ω := ω) G (evsOf S h) st hw
    ⟨⟨hTm, hTA, hAB, hBw⟩, hmEv, hEvT⟩ hreg' hE' hB.2.2.2
  rw [stOf_eq_run]
  exact this st rfl

end ExactMinCut.Section09.EventGen

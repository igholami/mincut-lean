import Mathlib
import ExactMinCut.Section10.DepthSpan
import ExactMinCut.Model.Programs.ComponentsLinear

/-!
# The copy and lift stages of the depth program: deterministic runs, decoded outputs

Paper reference: §10.1 (the recursive call on the contracted graph and the lift `F ∪ T'`).

The interfaces `DepthRun.DepthHyp`, `DepthStep.LevelInst` and `StepDecomp.LevelRun` require the
copy and the lift to be **deterministic**: from a state, every bit stream gives the same normal halt.
`DepthProgram.copyProg_triple` and `RecursionProgram.liftProg_triple` are Hoare triples at one bit
stream, with their parameters in fixed registers. This file
* `NoFlip`, **`exec_noFlip`**: a statement without `flip` and `call` runs the same on every bit
  stream; **`runS_det_of_triple`**: a triple of such a statement gives a deterministic normal halt;
* `copyStage N Q D` (registers `96–98` set, then `copyProg`) and **`copyStage_run`**: deterministic,
  `D + j ↦ M (Q + j)` for `j < N`, memory outside `[D, D + N)` unchanged;
* `liftStage m REC TF OUT` (registers `91–94` set, then `liftProg`), `flagDec`, and
  **`liftStage_run`**: deterministic, the decoded output flags at `OUT` are the union of the decoded
  flags at `REC` (the selected forest) and at `TF` (the inner tree), memory outside `[OUT, OUT + m)`
  unchanged. Setting the registers inside the stage makes the lift independent of what the inner
  call left in the registers (only the memory frame of `REC` and `TF` is needed).
-/

namespace ExactMinCut.Section10.DepthStages

open Finset MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Section10.DepthRun
  ExactMinCut.Section10.DepthProgram ExactMinCut.Section10.RecursionProgram
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-! ### Statements without coin flips -/

/-- No `flip` and no `call` (a call could reach a `flip` in a procedure body). -/
def NoFlip : Stmt → Prop
  | .nop => True
  | .assign _ _ => True
  | .rassign _ _ => True
  | .store _ _ => True
  | .rstore _ _ => True
  | .flip _ => False
  | .seq s t => NoFlip s ∧ NoFlip t
  | .cond _ s t => NoFlip s ∧ NoFlip t
  | .loop _ b => NoFlip b
  | .call _ _ _ => False
  | .ret _ => True

/-- **A flip-free statement runs the same on every bit stream.** -/
theorem exec_noFlip (ω ω' : ℕ → Bool) (n : ℕ) :
    ∀ (s : Stmt), NoFlip s → ∀ st, exec w p ω n s st = exec w p ω' n s st := by
  induction n with
  | zero => intro s _ st; rfl
  | succ n ih =>
    intro s hs st
    cases s with
    | nop => rfl
    | assign r e => rfl
    | rassign r e => rfl
    | store a e => rfl
    | rstore a e => rfl
    | flip r => exact hs.elim
    | call r f args => exact hs.elim
    | ret e => rfl
    | seq s t =>
      simp only [exec, ih s hs.1, ih t hs.2]
    | cond e s t =>
      have hif : ∀ v st', exec w p ω n (if v = 0 then t else s) st' =
          exec w p ω' n (if v = 0 then t else s) st' := fun v st' => by
        split
        · exact ih t hs.2 st'
        · exact ih s hs.1 st'
      simp only [exec, hif]
    | loop e b =>
      have hl : NoFlip (.loop e b) := hs
      simp only [exec, ih b hs, ih (.loop e b) hl]

/-- **A triple of a flip-free statement gives a deterministic normal halt.** -/
theorem runS_det_of_triple {s : Stmt} (hs : NoFlip s) {ω₀ : ℕ → Bool} {P : State → Prop}
    {Q : Outcome → State → Prop} {B : ℕ} (h : Triple w p ω₀ P s Q B) {st : State} (hP : P st)
    (hQ : ∀ o st', Q o st' → o = .normal) :
    ∃ st' c, Q .normal st' ∧ ∀ ω, runS w p s st ω = some (.normal, st', c) := by
  obtain ⟨n, o, st', c, he, hq, -⟩ := h st hP
  obtain rfl := hQ o st' hq
  exact ⟨st', c, hq, fun ω => runS_of_exec (by rw [exec_noFlip ω ω₀ n s hs st]; exact he)⟩

lemma noFlip_copyProg : NoFlip copyProg := by
  simp [NoFlip, copyProg, copyBody]

lemma noFlip_liftProg : NoFlip liftProg := by
  simp [NoFlip, liftProg, liftBody]

/-! ### The copy stage -/

/-- **The copy stage**: set `96 = N`, `97 = Q`, `98 = D`, then copy. -/
def copyStage (N Q D : ℕ) : Stmt :=
  .seq (.assign 96 (.const N)) (.seq (.assign 97 (.const Q)) (.seq (.assign 98 (.const D)) copyProg))

/-- **The copy stage runs deterministically**: `D + j` receives `M (Q + j)`, the rest of memory is
unchanged. -/
theorem copyStage_run {N Q D : ℕ} (hw1 : 1 < 2 ^ w) (hdisj : Q + N ≤ D ∨ D + N ≤ Q)
    (hD : D + N < 2 ^ w) (hQ : Q + N < 2 ^ w) (st : State) :
    ∃ st' c, ((∀ j < N, st'.mem (D + j) = st.mem (Q + j)) ∧
        ∀ a, (a < D ∨ D + N ≤ a) → st'.mem a = st.mem a) ∧
      ∀ ω, runS w p (copyStage N Q D) st ω = some (.normal, st', c) := by
  have hN : N < 2 ^ w := by omega
  have hQw : Q < 2 ^ w := by omega
  have hDw : D < 2 ^ w := by omega
  set st1 : State := { st with regs := Function.update st.regs 96 N }
  set st2 : State := { st1 with regs := Function.update st1.regs 97 Q }
  set st3 : State := { st2 with regs := Function.update st2.regs 98 D }
  have hc := copyProg_triple (w := w) (p := p) (ω := fun _ => false) (M0 := st.mem) hw1 hdisj hD hQ
  have hT : Triple w p (fun _ => false) (· = st) (copyStage N Q D)
      (fun o st' => o = .normal ∧ (∀ j < N, st'.mem (D + j) = st.mem (Q + j)) ∧
        ∀ a, (a < D ∨ D + N ≤ a) → st'.mem a = st.mem a) _ :=
    CCLin.T_seq (CCLin.T_assign (r := 96) (v := N) (by simp [Expr.eval, hN]))
      (CCLin.T_seq (st₁ := st2) (CCLin.T_assign (r := 97) (v := Q) (by simp [Expr.eval, hQw]))
        (CCLin.T_seq (st₁ := st3) (CCLin.T_assign (r := 98) (v := D) (by simp [Expr.eval, hDw]))
          (triple_conseq hc (fun x hx => by
            subst hx
            refine ⟨?_, ?_, ?_, rfl⟩ <;> simp [st3, st2, st1, Function.update])
            (fun _ _ h => h) le_rfl)))
  obtain ⟨st', c, hq, hrun⟩ := runS_det_of_triple
    (show NoFlip (copyStage N Q D) from ⟨trivial, trivial, trivial, noFlip_copyProg⟩) hT rfl
    (fun o _ h => h.1)
  exact ⟨st', c, hq.2, hrun⟩

/-! ### The lift stage -/

/-- **The lift stage**: set `91 = m`, `92 = REC`, `93 = TF`, `94 = OUT`, then lift. -/
def liftStage (m REC TF OUT : ℕ) : Stmt :=
  .seq (.assign 91 (.const m)) (.seq (.assign 92 (.const REC)) (.seq (.assign 93 (.const TF))
    (.seq (.assign 94 (.const OUT)) liftProg)))

/-- The edge set decoded from `0/1` flags at `B, …, B + m − 1`. -/
def flagDec (B m : ℕ) (st : State) : Finset (Fin m) :=
  univ.filter fun f : Fin m => st.mem (B + f) = 1

/-- The flags at `B` as a set of indices. -/
def flagSet (B m : ℕ) (st : State) : Finset ℕ := (range m).filter fun f => st.mem (B + f) = 1

lemma flagOf_flagSet {B m : ℕ} {st : State} (h : ∀ f < m, st.mem (B + f) ≤ 1) {f : ℕ}
    (hf : f < m) : st.mem (B + f) = flagOf (flagSet B m st) f := by
  unfold flagOf flagSet
  have := h f hf
  by_cases h1 : st.mem (B + f) = 1
  · simp [h1, hf]
  · simp only [mem_filter, mem_range, hf, h1, and_false, ite_false]
    omega

/-- **The lift stage runs deterministically**, and its decoded output is the union of the decoded
selected forest (`REC`) and the decoded inner tree (`TF`). -/
theorem liftStage_run {m REC TF OUT : ℕ} (hw1 : 1 < 2 ^ w) (hR : REC + m ≤ OUT) (hTF : TF + m ≤ OUT)
    (hO : OUT + m < 2 ^ w) (st : State) (hRf : ∀ f < m, st.mem (REC + f) ≤ 1)
    (hTf : ∀ f < m, st.mem (TF + f) ≤ 1) :
    ∃ st' c, (flagDec OUT m st' = flagDec REC m st ∪ flagDec TF m st ∧
        ∀ a, (a < OUT ∨ OUT + m ≤ a) → st'.mem a = st.mem a) ∧
      ∀ ω, runS w p (liftStage m REC TF OUT) st ω = some (.normal, st', c) := by
  have hm : m < 2 ^ w := by omega
  have hRw : REC < 2 ^ w := by omega
  have hTw : TF < 2 ^ w := by omega
  have hOw : OUT < 2 ^ w := by omega
  set st1 : State := { st with regs := Function.update st.regs 91 m }
  set st2 : State := { st1 with regs := Function.update st1.regs 92 REC }
  set st3 : State := { st2 with regs := Function.update st2.regs 93 TF }
  set st4 : State := { st3 with regs := Function.update st3.regs 94 OUT }
  have hc := liftProg_triple (w := w) (p := p) (ω := fun _ => false) (M0 := st.mem)
    (F := flagSet REC m st) (T := flagSet TF m st) hw1 hR hTF hO
    (fun f hf => flagOf_flagSet hRf hf) (fun f hf => flagOf_flagSet hTf hf)
  have hT : Triple w p (fun _ => false) (· = st) (liftStage m REC TF OUT)
      (fun o st' => o = .normal ∧
        (∀ f < m, st'.mem (OUT + f) = flagOf (flagSet REC m st ∪ flagSet TF m st) f) ∧
        ∀ a, (a < OUT ∨ OUT + m ≤ a) → st'.mem a = st.mem a) _ :=
    CCLin.T_seq (CCLin.T_assign (r := 91) (v := m) (by simp [Expr.eval, hm]))
      (CCLin.T_seq (st₁ := st2) (CCLin.T_assign (r := 92) (v := REC) (by simp [Expr.eval, hRw]))
        (CCLin.T_seq (st₁ := st3) (CCLin.T_assign (r := 93) (v := TF) (by simp [Expr.eval, hTw]))
          (CCLin.T_seq (st₁ := st4) (CCLin.T_assign (r := 94) (v := OUT)
            (by simp [Expr.eval, hOw]))
            (triple_conseq hc (fun x hx => by
              subst hx
              refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> simp [st4, st3, st2, st1, Function.update])
              (fun _ _ h => h) le_rfl))))
  obtain ⟨st', c, hq, hrun⟩ := runS_det_of_triple
    (show NoFlip (liftStage m REC TF OUT) from
      ⟨trivial, trivial, trivial, trivial, noFlip_liftProg⟩) hT rfl (fun o _ h => h.1)
  refine ⟨st', c, ⟨?_, hq.2.2⟩, hrun⟩
  ext f
  simp only [flagDec, mem_union, mem_filter, mem_univ, true_and]
  rw [hq.2.1 f f.isLt]
  simp only [flagOf, flagSet, mem_union, mem_filter, mem_range, f.isLt, true_and]
  split_ifs <;> tauto

end

end ExactMinCut.Section10.DepthStages

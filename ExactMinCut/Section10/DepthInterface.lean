import Mathlib
import ExactMinCut.Section10.DepthClose
import ExactMinCut.Section06.ScaleChain

/-!
# The copy and lift fields of `DepthHypClose` for concrete stages

Paper reference: §10 (one level of the recursion: run the level, hand the quotient to the inner
call, lift its tree back through the selected forest).

`DepthClose.DepthHypClose` has two deterministic fields, `copy_run` and `lift_run`. This file
provides the generic reductions of these fields to Hoare triples, and the concrete copy and lift
stages with constant-loaded registers.

* **Determinism without flips** (`det_runS`, `triple_runS`): a statement without `flip` reads no
  bits, so a halting run from a state is the same halting run for *every* bit stream. This turns a
  `Triple` into the `∀ ω', runS … = some …` form the interface requires.
* **Generic discharges.** `copy_run_of_triple` derives the `copy_run` field from a flip-free copy
  stage with a triple that establishes the inner input invariant. `lift_run_of_frame` derives the
  `lift_run` field from a memory frame of the inner depth program (`DepthRun.lift_hyp_of_frame`)
  and a flip-free lift stage with a triple on every state agreeing with the copy's output on the
  outer region.
* **Concrete stages.** `copyStage N Q D` loads registers `96, 97, 98` with the constants
  `N, Q, D` and runs `DepthProgram.copyProg`; `liftStage m REC TF OUT` loads `91–94` and runs
  `RecursionProgram.liftProg`. Because the addresses come from constants:
  - `copyStage_run`: from *every* state the stage halts normally for every bit stream, copies
    `[Q, Q+N)` to `[D, D+N)`, leaves every other word address, the real memory, the position and
    every register outside `95–98` unchanged;
  - `copyStage_preserves`: hence `Preserves (AgreeOn {a | a < D ∨ D + N ≤ a})` with no
    precondition;
  - `liftStage_run`: from every state whose `REC` and `TF` blocks hold the flags of `F` and `T`,
    the stage halts for every bit stream with the flags of `F ∪ T` at `OUT`, and the analogous
    frames.
* **Per-depth regions** (`regBase`, `regBase_disj`): depth `r` uses `[B + r·S, B + (r+1)·S)`;
  regions of different depths are disjoint.

**Not covered.** (1) A memory frame for the concrete `LevelFull.levelAll`: its store addresses
are register-relative with registers loaded from the *input* state, so `Preserves` (which
quantifies over all start states) needs register invariants; therefore `lift_run` is reduced to,
not discharged from, a frame of the inner depth program. (2) The inner input invariant `In r` on
the quotient includes the schedule tables (`ScheduleProgram.meanProg`/`tabProg` need the cell left
ends `lp`, the reciprocal capacities and the tree batches as inputs) and the initial trees (drawn
from the predecessor law, i.e. another inner run); neither is computed by the copy stage here.
-/

namespace ExactMinCut.Section10.DepthInterface

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Section10.DepthRun ExactMinCut.Section10.DepthClose
open scoped ENNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-! ### Determinism without flips -/

/-- A flip-free statement reads no bits: a halting run for one bit stream is the same halting run
for every bit stream. -/
theorem det_runS {s : Stmt} (hs : Section06.ScaleChain.NoFlip s) {st : State} {o : Outcome}
    {st' : State} {c n : ℕ} {ω : ℕ → Bool} (h : exec w p ω n s st = some (o, st', c)) :
    ∀ ω', runS w p s st ω' = some (o, st', c) := by
  have hr := runS_of_exec h
  have hpos : st'.pos = st.pos := Section06.ScaleChain.pos_frame (ω := ω) n s st o st' c h hs
  intro ω'
  exact (runS_window hr).2 ω' fun i hi hi' => by omega

/-- A triple from a single state for a flip-free statement gives a bit-independent run. -/
theorem triple_runS {s : Stmt} (hs : Section06.ScaleChain.NoFlip s) {st : State}
    {Q : Outcome → State → Prop} {B : ℕ} {ω : ℕ → Bool}
    (h : Triple w p ω (· = st) s Q B) :
    ∃ o st' c, Q o st' ∧ c ≤ B ∧ ∀ ω', runS w p s st ω' = some (o, st', c) := by
  obtain ⟨n, o, st', c, he, hQ, hc⟩ := h st rfl
  exact ⟨o, st', c, hQ, hc, det_runS hs he⟩

/-! ### Generic discharges of the two fields -/

section Generic

variable {ι β γ : Type} {base : Stmt} {level copy lift : ℕ → Stmt}
  {In : ℕ → ι → State → Prop} {dec : ℕ → ι → State → β} {absL : ℕ → ι → State → γ}
  {q : ι → γ → ι} {liftF : ι → γ → β → β}

/-- **`copy_run` from a triple.** If every copy stage is flip-free, and from every state that a
level reaches normally from an input state the copy stage has a triple ending normally in an
input state of the inner depth on the quotient instance, then the `copy_run` field holds. -/
theorem copy_run_of_triple (hnf : ∀ r, Section06.ScaleChain.NoFlip (copy r)) {ω₀ : ℕ → Bool}
    {B : ℕ → ℕ}
    (hT : ∀ r g st ω st1 c, In (r + 1) g st → runS w p (level r) st ω = some (.normal, st1, c) →
      Triple w p ω₀ (· = st1) (copy r)
        (fun o st2 => o = .normal ∧ In r (q g (absL r g st1)) st2) (B r)) :
    ∀ r g st ω st1 c, In (r + 1) g st →
      runS w p (level r) st ω = some (.normal, st1, c) →
      ∃ st2 c2, In r (q g (absL r g st1)) st2 ∧
        ∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2) := by
  intro r g st ω st1 c hin hrun
  obtain ⟨o, st2, c2, ⟨ho, hIn⟩, -, hall⟩ := triple_runS (hnf r) (hT r g st ω st1 c hin hrun)
  subst ho
  exact ⟨st2, c2, hIn, hall⟩

/-- **`lift_run` from a frame.** If the inner depth program preserves the outer region `D r` of
the copy's output, every lift stage is flip-free, and from every state agreeing with the copy's
output on `D r` the lift stage has a triple ending normally in a state that decodes to the lifted
inner output, then the `lift_run` field holds. -/
theorem lift_run_of_frame (hnf : ∀ r, Section06.ScaleChain.NoFlip (lift r)) {ω₀ : ℕ → Bool}
    {D : ℕ → Set ℕ} {B : ℕ → ℕ}
    (hfr : ∀ r, Preserves w p (AgreeOn (D r)) (DepthProgram.depthProg base level copy lift r))
    (hT : ∀ r g st ω st1 c st2 c2, In (r + 1) g st →
      runS w p (level r) st ω = some (.normal, st1, c) →
      (∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2)) →
      ∀ st3, AgreeOn (D r) st2 st3 →
        Triple w p ω₀ (· = st3) (lift r)
          (fun o st4 => o = .normal ∧
            dec (r + 1) g st4 = liftF g (absL r g st1) (dec r (q g (absL r g st1)) st3)) (B r)) :
    ∀ r g st ω st1 c st2 c2, In (r + 1) g st →
      runS w p (level r) st ω = some (.normal, st1, c) →
      (∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2)) →
      ∀ ω' st3 c3, runS w p (DepthProgram.depthProg base level copy lift r) st2 ω' =
        some (.normal, st3, c3) →
        ∃ st4 c4, (∀ ω'', runS w p (lift r) st3 ω'' = some (.normal, st4, c4)) ∧
          dec (r + 1) g st4 = liftF g (absL r g st1) (dec r (q g (absL r g st1)) st3) := by
  intro r g st ω st1 c st2 c2 hin hrun hcopy
  refine lift_hyp_of_frame (hfr r) (decOut := dec (r + 1) g)
    (y := fun st3 => liftF g (absL r g st1) (dec r (q g (absL r g st1)) st3)) fun st3 hag => ?_
  obtain ⟨o, st4, c4, ⟨ho, hd⟩, -, hall⟩ :=
    triple_runS (hnf r) (hT r g st ω st1 c st2 c2 hin hrun hcopy st3 hag)
  subst ho
  exact ⟨st4, c4, hall, hd⟩

end Generic

/-! ### Per-depth regions -/

/-- The base address of depth `r`'s region. -/
def regBase (B S r : ℕ) : ℕ := B + r * S

/-- Regions of different depths are disjoint: depth `r`'s region ends before depth `r'`'s
starts. -/
lemma regBase_disj {B S r r' : ℕ} (h : r < r') : regBase B S r + S ≤ regBase B S r' := by
  unfold regBase
  have : (r + 1) * S ≤ r' * S := Nat.mul_le_mul_right S h
  nlinarith

/-! ### The concrete copy stage -/

/-- Copy `[Q, Q+N)` to `[D, D+N)` with the copy program's registers loaded from constants. -/
def copyStage (N Q D : ℕ) : Stmt :=
  .seq (.assign 96 (.const N)) (.seq (.assign 97 (.const Q))
    (.seq (.assign 98 (.const D)) DepthProgram.copyProg))

lemma copyStage_noFlip (N Q D : ℕ) : Section06.ScaleChain.NoFlip (copyStage N Q D) := by
  simp [copyStage, DepthProgram.copyProg, DepthProgram.copyBody, Section06.ScaleChain.NoFlip]

lemma copyStage_writes {N Q D r : ℕ} (hr : r ≠ 95 ∧ r ≠ 96 ∧ r ≠ 97 ∧ r ≠ 98) :
    ¬ (copyStage N Q D).Writes r := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  simp [copyStage, DepthProgram.copyProg, DepthProgram.copyBody, Stmt.Writes]
  omega

lemma copyStage_rstores (N Q D : ℕ) : ¬ (copyStage N Q D).RStores := by
  simp [copyStage, DepthProgram.copyProg, DepthProgram.copyBody, Stmt.RStores]

/-- The copy stage's triple from a single state. -/
theorem copyStage_triple {ω : ℕ → Bool} {N Q D : ℕ} (hw1 : 1 < 2 ^ w)
    (hdisj : Q + N ≤ D ∨ D + N ≤ Q) (hD : D + N < 2 ^ w) (hQ : Q + N < 2 ^ w) (st : State) :
    Triple w p ω (· = st) (copyStage N Q D)
      (fun o st' => o = .normal ∧ (∀ j < N, st'.mem (D + j) = st.mem (Q + j)) ∧
        ∀ a, (a < D ∨ D + N ≤ a) → st'.mem a = st.mem a)
      (1 + 1 + (1 + 1 + (1 + 1 + (N * 22 + 7) + 1) + 1) + 1) := by
  have hN : N < 2 ^ w := by omega
  have hQ' : Q < 2 ^ w := by omega
  have hD' : D < 2 ^ w := by omega
  refine CCLin.T_seq (CCLin.T_assign (r := 96) (v := N) (by simp [Expr.eval, hN]))
    (CCLin.T_seq (CCLin.T_assign (r := 97) (v := Q) (by simp [Expr.eval, hQ']))
      (CCLin.T_seq (CCLin.T_assign (r := 98) (v := D) (by simp [Expr.eval, hD'])) ?_))
  refine triple_conseq (DepthProgram.copyProg_triple (M0 := st.mem) hw1 hdisj hD hQ)
    (fun x hx => ?_) (fun o x hx => hx) le_rfl
  subst hx
  simp

/-- **The copy stage runs from every state, for every bit stream**, with its memory effect and
frames. -/
theorem copyStage_run {N Q D : ℕ} (hw1 : 1 < 2 ^ w) (hdisj : Q + N ≤ D ∨ D + N ≤ Q)
    (hD : D + N < 2 ^ w) (hQ : Q + N < 2 ^ w) (st : State) :
    ∃ st' c, (∀ ω', runS w p (copyStage N Q D) st ω' = some (.normal, st', c)) ∧
      (∀ j < N, st'.mem (D + j) = st.mem (Q + j)) ∧
      (∀ a, (a < D ∨ D + N ≤ a) → st'.mem a = st.mem a) ∧
      (∀ r, r ≠ 95 ∧ r ≠ 96 ∧ r ≠ 97 ∧ r ≠ 98 → st'.regs r = st.regs r) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos := by
  obtain ⟨n, o, st', c, he, ⟨ho, hcp, hfr⟩, -⟩ :=
    copyStage_triple (p := p) (ω := fun _ => false) hw1 hdisj hD hQ st st rfl
  subst ho
  refine ⟨st', c, det_runS (copyStage_noFlip N Q D) he, hcp, hfr, fun r hr => ?_,
    rmem_frame n _ st _ st' c he (copyStage_rstores N Q D),
    Section06.ScaleChain.pos_frame n _ st _ st' c he (copyStage_noFlip N Q D)⟩
  exact regs_frame r n _ st _ st' c he (copyStage_writes hr)

/-- **Frame of the copy stage.** Every halting run leaves every word address outside
`[D, D+N)` unchanged, from every start state. -/
theorem copyStage_preserves {N Q D : ℕ} (hw1 : 1 < 2 ^ w) (hdisj : Q + N ≤ D ∨ D + N ≤ Q)
    (hD : D + N < 2 ^ w) (hQ : Q + N < 2 ^ w) :
    Preserves w p (AgreeOn {a | a < D ∨ D + N ≤ a}) (copyStage N Q D) := by
  intro ω n st o st' c he a ha
  obtain ⟨st2, c2, hall, -, hfr, -⟩ := copyStage_run (p := p) hw1 hdisj hD hQ st
  have h1 := runS_of_exec he
  rw [hall ω] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨-, rfl, -⟩ := h1
  exact hfr a ha

/-! ### The concrete lift stage -/

/-- Lift with the lift program's registers loaded from constants. -/
def liftStage (m REC TF OUT : ℕ) : Stmt :=
  .seq (.assign 91 (.const m)) (.seq (.assign 92 (.const REC)) (.seq (.assign 93 (.const TF))
    (.seq (.assign 94 (.const OUT)) RecursionProgram.liftProg)))

lemma liftStage_noFlip (m REC TF OUT : ℕ) :
    Section06.ScaleChain.NoFlip (liftStage m REC TF OUT) := by
  simp [liftStage, RecursionProgram.liftProg, RecursionProgram.liftBody,
    Section06.ScaleChain.NoFlip]

lemma liftStage_writes {m REC TF OUT r : ℕ}
    (hr : r ≠ 90 ∧ r ≠ 91 ∧ r ≠ 92 ∧ r ≠ 93 ∧ r ≠ 94) : ¬ (liftStage m REC TF OUT).Writes r := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hr
  simp [liftStage, RecursionProgram.liftProg, RecursionProgram.liftBody, Stmt.Writes]
  omega

lemma liftStage_rstores (m REC TF OUT : ℕ) : ¬ (liftStage m REC TF OUT).RStores := by
  simp [liftStage, RecursionProgram.liftProg, RecursionProgram.liftBody, Stmt.RStores]

/-- The lift stage's triple from a single state. -/
theorem liftStage_triple {ω : ℕ → Bool} {m REC TF OUT : ℕ} {F T : Finset ℕ} (hw1 : 1 < 2 ^ w)
    (hR : REC + m ≤ OUT) (hTF : TF + m ≤ OUT) (hO : OUT + m < 2 ^ w) (st : State)
    (hF : ∀ f < m, st.mem (REC + f) = RecursionProgram.flagOf F f)
    (hT : ∀ f < m, st.mem (TF + f) = RecursionProgram.flagOf T f) :
    Triple w p ω (· = st) (liftStage m REC TF OUT)
      (fun o st' => o = .normal ∧ (∀ f < m, st'.mem (OUT + f) = RecursionProgram.flagOf (F ∪ T) f) ∧
        ∀ a, (a < OUT ∨ OUT + m ≤ a) → st'.mem a = st.mem a)
      (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + (m * 22 + 7) + 1) + 1) + 1) + 1) := by
  have hm : m < 2 ^ w := by omega
  have hRw : REC < 2 ^ w := by omega
  have hTw : TF < 2 ^ w := by omega
  have hOw : OUT < 2 ^ w := by omega
  refine CCLin.T_seq (CCLin.T_assign (r := 91) (v := m) (by simp [Expr.eval, hm]))
    (CCLin.T_seq (CCLin.T_assign (r := 92) (v := REC) (by simp [Expr.eval, hRw]))
      (CCLin.T_seq (CCLin.T_assign (r := 93) (v := TF) (by simp [Expr.eval, hTw]))
        (CCLin.T_seq (CCLin.T_assign (r := 94) (v := OUT) (by simp [Expr.eval, hOw])) ?_)))
  refine triple_conseq (RecursionProgram.liftProg_triple (M0 := st.mem) hw1 hR hTF hO hF hT)
    (fun x hx => ?_) (fun o x hx => hx) le_rfl
  subst hx
  simp

/-- **The lift stage runs for every bit stream** from any state whose `REC` and `TF` blocks hold
the flags of `F` and `T`, with the flags of `F ∪ T` at `OUT` and its frames. -/
theorem liftStage_run {m REC TF OUT : ℕ} {F T : Finset ℕ} (hw1 : 1 < 2 ^ w)
    (hR : REC + m ≤ OUT) (hTF : TF + m ≤ OUT) (hO : OUT + m < 2 ^ w) (st : State)
    (hF : ∀ f < m, st.mem (REC + f) = RecursionProgram.flagOf F f)
    (hT : ∀ f < m, st.mem (TF + f) = RecursionProgram.flagOf T f) :
    ∃ st' c, (∀ ω', runS w p (liftStage m REC TF OUT) st ω' = some (.normal, st', c)) ∧
      (∀ f < m, st'.mem (OUT + f) = RecursionProgram.flagOf (F ∪ T) f) ∧
      (∀ a, (a < OUT ∨ OUT + m ≤ a) → st'.mem a = st.mem a) ∧
      (∀ r, r ≠ 90 ∧ r ≠ 91 ∧ r ≠ 92 ∧ r ≠ 93 ∧ r ≠ 94 → st'.regs r = st.regs r) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos := by
  obtain ⟨n, o, st', c, he, ⟨ho, hl, hfr⟩, -⟩ :=
    liftStage_triple (p := p) (ω := fun _ => false) hw1 hR hTF hO st hF hT st rfl
  subst ho
  refine ⟨st', c, det_runS (liftStage_noFlip m REC TF OUT) he, hl, hfr, fun r hr => ?_,
    rmem_frame n _ st _ st' c he (liftStage_rstores m REC TF OUT),
    Section06.ScaleChain.pos_frame n _ st _ st' c he (liftStage_noFlip m REC TF OUT)⟩
  exact regs_frame r n _ st _ st' c he (liftStage_writes hr)

end

end ExactMinCut.Section10.DepthInterface

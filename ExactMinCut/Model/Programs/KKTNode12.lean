import Mathlib
import ExactMinCut.Model.Programs.KKTNode11
import ExactMinCut.Section06.ScaleChain

/-!
# Compacted-list KKT, part 12: the light-filter stage with run-time sizes and frames

**Constant-to-register agreement.** `EAg T e e'` / `SAg T s s'`: `s'` is `s` with some word
constants `c` replaced by registers `r` with `T c r`. `sag_exec`: from a state where every such
register holds its constant (a word), and if `s` writes none of them, `s` and `s'` have identical
executions at every fuel (equal sizes, so equal costs).

**The register-size stage.** `lightNodeB` is `KKTNode9.lightNode` with every occurrence of the
sizes `n'`, `M` and of `Z + M`, `Z + 2M`, `Z + 3M` read from registers `210`–`214`;
`lightNodeR` first loads those registers from `200` (`n'`) and `201` (`M`). `lightNode_sag`:
`SAg` relates `lightNode … M n' …` and `lightNodeB …` for every `M`, `n'`.

**Frames.** `lightNodeF_triple` is `lightNode_triple` with frames: word and real memory at
addresses `≥ 2^{w₁}` outside the output region are unchanged, the stream position is unchanged,
register 200 is kept and register 201 ends at `M`. `lightNodeR_triple` transfers this to the
register-size program.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### Constant-to-register agreement -/

section Agree

/-- `e'` is `e` with some constants `c` replaced by registers `r`, `T c r`. -/
inductive EAg (T : ℕ → ℕ → Prop) : Expr → Expr → Prop
  | refl (e : Expr) : EAg T e e
  | creg {c r : ℕ} : T c r → EAg T (.const c) (.reg r)
  | load {a a' : Expr} : EAg T a a' → EAg T (.load a) (.load a')
  | bin {op : BinOp} {a a' b b' : Expr} : EAg T a a' → EAg T b b' →
      EAg T (.bin op a b) (.bin op a' b')

/-- The statement form of `EAg`. -/
inductive SAg (T : ℕ → ℕ → Prop) : Stmt → Stmt → Prop
  | refl (s : Stmt) : SAg T s s
  | assign {r : ℕ} {e e' : Expr} : EAg T e e' → SAg T (.assign r e) (.assign r e')
  | store {a a' v v' : Expr} : EAg T a a' → EAg T v v' → SAg T (.store a v) (.store a' v')
  | rstore {a a' : Expr} {v : RExpr} : EAg T a a' → SAg T (.rstore a v) (.rstore a' v)
  | seq {s s' t t' : Stmt} : SAg T s s' → SAg T t t' → SAg T (.seq s t) (.seq s' t')
  | cond {e e' : Expr} {s s' t t' : Stmt} : EAg T e e' → SAg T s s' → SAg T t t' →
      SAg T (.cond e s t) (.cond e' s' t')
  | loop {e e' : Expr} {b b' : Stmt} : EAg T e e' → SAg T b b' → SAg T (.loop e b) (.loop e' b')

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The registers of `T` hold their constants (words). -/
def TInv (w : ℕ) (T : ℕ → ℕ → Prop) (st : State) : Prop :=
  ∀ c r, T c r → st.regs r = c ∧ c < 2 ^ w

theorem eag_eval {T : ℕ → ℕ → Prop} {st : State} (hI : TInv w T st) {e e' : Expr}
    (h : EAg T e e') : e.eval w st = e'.eval w st ∧ e.size = e'.size := by
  induction h with
  | refl e => exact ⟨rfl, rfl⟩
  | creg hT =>
    obtain ⟨h1, h2⟩ := hI _ _ hT
    simp [Expr.eval, Expr.size, h1, h2]
  | load _ ih => simp [Expr.eval, Expr.size, ih.1, ih.2]
  | bin _ _ iha ihb => simp only [Expr.eval, Expr.size, iha.1, ihb.1, iha.2, ihb.2]; trivial

/-- `s` writes no register of `T`. -/
def NoWr (T : ℕ → ℕ → Prop) (s : Stmt) : Prop := ∀ c r, T c r → ¬ s.Writes r

lemma tinv_after {T : ℕ → ℕ → Prop} {s : Stmt} {st st' : State} {n : ℕ} {o : Outcome} {c : ℕ}
    (hI : TInv w T st) (hw : NoWr T s) (he : exec w p ω n s st = some (o, st', c)) :
    TInv w T st' := fun c' r hT =>
  ⟨(regs_frame r n s st o st' c he (hw c' r hT)).trans (hI c' r hT).1, (hI c' r hT).2⟩

/-- **Agreement gives identical executions.** -/
theorem sag_exec {T : ℕ → ℕ → Prop} : ∀ (n : ℕ) {s s' : Stmt} (st : State), SAg T s s' →
    NoWr T s → TInv w T st → exec w p ω n s st = exec w p ω n s' st := by
  intro n
  induction n with
  | zero => intro s s' st _ _ _; rfl
  | succ n ih =>
    intro s s' st h hw hI
    cases h with
    | refl => rfl
    | assign he =>
      obtain ⟨h1, h2⟩ := eag_eval hI he
      simp only [exec, h1, h2]
    | store ha hv =>
      obtain ⟨a1, a2⟩ := eag_eval hI ha
      obtain ⟨v1, v2⟩ := eag_eval hI hv
      simp only [exec, a1, a2, v1, v2]
    | rstore ha =>
      obtain ⟨a1, a2⟩ := eag_eval hI ha
      simp only [exec, a1, a2]
    | @seq s₁ s₁' t₁ t₁' hs ht =>
      have hws : NoWr T s₁ := fun c r hT hh => hw c r hT (Or.inl hh)
      have hwt : NoWr T t₁ := fun c r hT hh => hw c r hT (Or.inr hh)
      rw [exec_seq_eq, exec_seq_eq, ← ih st hs hws hI]
      rcases h1 : exec w p ω n s₁ st with _ | ⟨o, st1, c1⟩
      · rfl
      · cases o with
        | returned v => rfl
        | normal =>
          simp only
          rw [ih st1 ht hwt (tinv_after hI hws h1)]
    | @cond e e' s₁ s₁' t₁ t₁' he hs ht =>
      obtain ⟨e1, e2⟩ := eag_eval hI he
      have hws : NoWr T s₁ := fun c r hT hh => hw c r hT (Or.inl hh)
      have hwt : NoWr T t₁ := fun c r hT hh => hw c r hT (Or.inr hh)
      rw [exec_cond_eq, exec_cond_eq, ← e1, ← e2]
      rcases e.eval w st with _ | v
      · rfl
      · simp only
        by_cases hv : v = 0
        · simp only [hv, ite_true]; rw [ih st ht hwt hI]
        · simp only [hv, ite_false]; rw [ih st hs hws hI]
    | @loop e e' b b' he hb =>
      obtain ⟨e1, e2⟩ := eag_eval hI he
      have hwb : NoWr T b := fun c r hT hh => hw c r hT hh
      rw [exec_loop_eq, exec_loop_eq, ← e1, ← e2]
      rcases e.eval w st with _ | v
      · rfl
      · simp only
        split_ifs with hv
        · rfl
        · rw [← ih st hb hwb hI]
          rcases h1 : exec w p ω n b st with _ | ⟨o, st1, c1⟩
          · rfl
          · cases o with
            | returned u => rfl
            | normal =>
              simp only
              rw [ih st1 (SAg.loop he hb) hw (tinv_after hI hwb h1)]

/-- **Agreement transfers triples** from states satisfying `TInv`. -/
theorem triple_of_sag {T : ℕ → ℕ → Prop} {P : State → Prop} {s s' : Stmt}
    {Q : Outcome → State → Prop} {B : ℕ} (h : SAg T s s') (hw : NoWr T s)
    (hPI : ∀ st, P st → TInv w T st) (ht : Triple w p ω P s Q B) : Triple w p ω P s' Q B := by
  intro st hP
  obtain ⟨n, o, st', c, he, hQ, hc⟩ := ht st hP
  exact ⟨n, o, st', c, by rw [← sag_exec n st h hw (hPI st hP)]; exact he, hQ, hc⟩

end Agree

/-! ### The register-size light-filter stage -/

section RegStage

/-- The filter-append loop with its length in register `211`. -/
def filtV (pre : Stmt) (O : ℕ) : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 51 (.reg 211)) (.seq (.assign 57 (.const 0))
    (.loop (.bin .lt (.reg 50) (.reg 51)) (.seq pre (tailS O)))))

/-- The edge-array copy body with the edge-map base `Z + 3M` in register `214`. -/
def edBodyB (O : ℕ) : Stmt :=
  .seq (.store (aD 0 70 0) (.load (aT O 70 0)))
    (.seq (.store (aD 0 70 1) (.load (aT O 70 1)))
      (.seq (.store (.bin .add (.reg 214) (.reg 70)) (.load (aT O 70 2)))
        (.assign 70 (.bin .add (.reg 70) (.const 1)))))

def edB (O : ℕ) : Stmt :=
  .seq (.assign 70 (.const 0)) (.seq (.assign 71 (.reg 57))
    (.loop (.bin .lt (.reg 70) (.reg 71)) (edBodyB O)))

/-- The ends-and-weights copy body with `Z + M` in register `212` and `n'` in register `210`. -/
def zcBodyB (L Z RB : ℕ) : Stmt :=
  .seq (.store (aC Z 70) (.load (aT L 70 0)))
    (.seq (.store (.bin .add (.reg 212) (.reg 70)) (.load (aT L 70 1)))
      (.seq (.rstore (.bin .add (.reg 210) (.reg 70))
          (.load (.bin .add (.const RB) (.load (aT L 70 2)))))
        (.assign 70 (.bin .add (.reg 70) (.const 1)))))

def zcB (L Z RB : ℕ) : Stmt :=
  .seq (.assign 70 (.const 0)) (.seq (.assign 71 (.reg 211))
    (.loop (.bin .lt (.reg 70) (.reg 71)) (zcBodyB L Z RB)))

def lgBodyB : Stmt :=
  .seq (.assign 74 (.bin .lt (.reg 29) (.reg 210)))
    (.seq (.assign 28 (.bin .add (.reg 28) (.reg 74)))
      (.seq (.assign 29 (.bin .add (.reg 29) (.bin .mul (.reg 29) (.reg 74))))
        (.assign 72 (.bin .add (.reg 72) (.const 1)))))

def lgB : Stmt :=
  .seq (.assign 28 (.const 0)) (.seq (.assign 29 (.const 1)) (.seq (.assign 72 (.const 0))
    (.seq (.assign 73 (.reg 210)) (.loop (.bin .lt (.reg 72) (.reg 73)) lgBodyB))))

def kRegsB (Z B0 : ℕ) : Stmt :=
  .seq (.assign 0 (.reg 210)) (.seq (.assign 2 (.const B0)) (.seq (.assign 20 (.reg 210))
    (.seq (.assign 21 (.reg 211)) (.seq (.assign 22 (.const Z)) (.seq (.assign 23 (.reg 212))
      (.seq (.assign 26 (.reg 214)) (.seq (.assign 27 (.reg 213))
        (.seq (.assign 9 (.const 0)) .nop))))))))

def regB (Z B0 : ℕ) : Stmt :=
  .seq (.assign 1 (.reg 57)) (.seq (.assign 24 (.bin .add (.reg 57) (.reg 57)))
    (.seq (.assign 25 (.bin .add (.reg 214) (.reg 57))) (kRegsB Z B0)))

def layoutB (L K O Z RB B0 : ℕ) : Stmt :=
  .seq (filtV (ixPre L K) O) (.seq (edB O) (.seq (zcB L Z RB) (.seq lgB (regB Z B0))))

def keepPreB (L : ℕ) : Stmt :=
  .seq (.assign 54 (.load (aT L 50 0))) (.seq (.assign 55 (.load (aT L 50 1)))
    (.seq (.assign 56 (.load (aT L 50 2))) (.assign 53 (.load (.bin .add (.reg 213) (.reg 50))))))

/-- **The light-filter stage, sizes from registers `210`–`214`.** -/
def lightNodeB (L K O Z RB B0 Oout : ℕ) : Stmt :=
  .seq (layoutB L K O Z RB B0)
    (.cond (.reg 1) (.seq KKTV.kktVerifyFast (filtV (keepPreB L) Oout))
      (.seq (.assign 201 (.reg 211)) (copyList L Oout)))

/-- Load `n'`, `M`, `Z + M`, `Z + 2M`, `Z + 3M` into registers `210`–`214` from `200`, `201`. -/
def loadR (Z : ℕ) : Stmt :=
  .seq (.assign 210 (.reg 200)) (.seq (.assign 211 (.reg 201))
    (.seq (.assign 212 (.bin .add (.const Z) (.reg 201)))
      (.seq (.assign 213 (.bin .add (.reg 212) (.reg 201)))
        (.assign 214 (.bin .add (.reg 213) (.reg 201))))))

/-- **The light-filter stage with run-time sizes** (`n'` in register 200, `M` in register 201). -/
def lightNodeR (L K O Z RB B0 Oout : ℕ) : Stmt := .seq (loadR Z) (lightNodeB L K O Z RB B0 Oout)

/-- The register table. -/
def TT (n' M Z : ℕ) (c r : ℕ) : Prop :=
  (r = 210 ∧ c = n') ∨ (r = 211 ∧ c = M) ∨ (r = 212 ∧ c = Z + M) ∨ (r = 213 ∧ c = Z + 2 * M) ∨
    (r = 214 ∧ c = Z + 3 * M)

/-- **The constant stage and the register stage agree syntactically.** -/
theorem lightNode_sag (L K O Z M n' RB B0 Oout : ℕ) :
    SAg (TT n' M Z) (lightNode L K O Z M n' RB B0 Oout) (lightNodeB L K O Z RB B0 Oout) := by
  simp only [lightNode, lightNodeB, layoutProg, layoutB, extractProg, filtProg, filtV, edProg, edB,
    edBody, edBodyB, zcProg, zcB, zcBody, zcBodyB, lgProg, lgB, lgBody, lgBodyB, regProg, regB,
    kRegs, setW, kRegsB, keepList, keepPre, keepPreB, aC, aK]
  repeat' first
    | exact SAg.refl _
    | exact EAg.refl _
    | (apply EAg.creg; simp [TT])
    | apply SAg.seq
    | apply SAg.cond
    | apply SAg.loop
    | apply SAg.assign
    | apply SAg.store
    | apply SAg.rstore
    | apply EAg.load
    | apply EAg.bin

lemma kkt_not_writes {r : ℕ} (h : 200 ≤ r) : ¬ KKTV.kktVerifyFast.Writes r := by
  simp [Stmt.Writes, KKTV.kktVerifyFast, KKTV.lightPartFast, KKTV.loopA, KKTV.bodyA, KKTV.condA,
    KKTV.restA, KKTV.loopB, KKTV.bodyB, KKTV.at', KKTV.base,
    RootF.rootForest, CCLin.setup, CCLin.initLoopL, CCLin.initBody,
    CCLin.buildLoop, CCLin.buildBody, RootF.dfsLoopR, RootF.bodyR, RootF.preX, RootF.busyX,
    RootF.idleX, RootF.scanX, RootF.pushX, RootF.openX, CCLin.dfsBody, CCLin.busyS, CCLin.idleS,
    CCLin.scanS, CCLin.popS, CCLin.pushS, CCLin.openS,
    PathMin.pmAll, PathMin.tbuild, PathMin.pmLoop, PathMin.pmBody, PathMin.pmQ, PathMin.liftAcc,
    PathMin.accBody, PathMin.tbBody, PathMin.ubBase, PathMin.mnBase, PathMin.ubRec, PathMin.mnRec,
    OffLCA.build, OffLCA.buildBody, OffLCA.lcaB, OffLCA.lift, OffLCA.liftBody, OffLCA.meetB,
    OffLCA.meetBody, OffLCA.finB]
  omega

/-- The layout writes no register `≥ 200`. -/
lemma layout_not_writes {r : ℕ} (h : 200 ≤ r) (L K O Z M n' RB B0 : ℕ) :
    ¬ (layoutProg L K O Z M n' RB B0).Writes r := by
  simp [layoutProg, extractProg, filtProg, ixPre, tailS, edProg, edBody, zcProg, zcBody,
    lgProg, lgBody, regProg, kRegs, setW, Stmt.Writes]
  omega

lemma keep_not_writes {r : ℕ} (h : 200 ≤ r) (L K O M : ℕ) :
    ¬ (keepList L K 50 O M).Writes r := by
  simp [keepList, filtProg, keepPre, tailS, Stmt.Writes]
  omega

/-- `lightNode` writes none of the registers `210`–`214`. -/
theorem lightNode_noWr (L K O Z M n' RB B0 Oout : ℕ) :
    NoWr (TT n' M Z) (lightNode L K O Z M n' RB B0 Oout) := by
  intro c r hT
  have hr : 210 ≤ r := by rcases hT with h | h | h | h | h <;> omega
  simp only [lightNode, Stmt.Writes, not_or]
  refine ⟨layout_not_writes (by omega) _ _ _ _ _ _ _ _, ⟨kkt_not_writes (by omega),
    keep_not_writes (by omega) _ _ _ _⟩, by omega, ?_⟩
  simp [copyList, filtProgR, copyPre, tailS, Stmt.Writes]
  omega

end RegStage

/-! ### The fast verifier with real-memory and position frames -/

section FastFrame2

open ExactMinCut.Section06.ScaleChain (RSafe NoFlip pos_frame rbelow_frame)

variable {w₀ w₁ w n M mF B Z Lg : ℕ} {p : Program} {ω : ℕ → Bool}
  {G : Multigraph (Fin n) (Fin M)} {GF : Multigraph (Fin n) (Fin mF)} {ι : Fin mF → Fin M}

lemma seq_normal {w' : ℕ} {s t : Stmt} {st st' : State} {N c : ℕ}
    (h : exec w' p ω N (.seq s t) st = some (.normal, st', c)) :
    ∃ k st1 c1 c2, exec w' p ω k s st = some (.normal, st1, c1) ∧
      exec w' p ω k t st1 = some (.normal, st', c2) := by
  cases N with
  | zero => simp [exec] at h
  | succ N =>
    rw [exec_seq_eq] at h
    rcases h1 : exec w' p ω N s st with _ | ⟨o, st1, c1⟩
    · rw [h1] at h; simp at h
    · rw [h1] at h
      cases o with
      | returned v => simp at h
      | normal =>
        simp only at h
        rcases h2 : exec w' p ω N t st1 with _ | ⟨o2, st2, c2⟩
        · rw [h2] at h; simp at h
        · rw [h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨N, st1, c1, c2, h1, h2⟩

lemma kkt_noFlip : NoFlip KKTV.kktVerifyFast := by
  simp [NoFlip, KKTV.kktVerifyFast, KKTV.lightPartFast, KKTV.loopA, KKTV.bodyA, KKTV.condA,
    KKTV.restA, KKTV.loopB, KKTV.bodyB, KKTV.at', KKTV.base,
    RootF.rootForest, CCLin.setup, CCLin.initLoopL, CCLin.initBody,
    CCLin.buildLoop, CCLin.buildBody, RootF.dfsLoopR, RootF.bodyR, RootF.preX, RootF.busyX,
    RootF.idleX, RootF.scanX, RootF.pushX, RootF.openX, CCLin.dfsBody, CCLin.busyS, CCLin.idleS,
    CCLin.scanS, CCLin.popS, CCLin.pushS, CCLin.openS,
    PathMin.pmAll, PathMin.tbuild, PathMin.pmLoop, PathMin.pmBody, PathMin.pmQ, PathMin.liftAcc,
    PathMin.accBody, PathMin.tbBody, PathMin.ubBase, PathMin.mnBase, PathMin.ubRec, PathMin.mnRec,
    OffLCA.build, OffLCA.buildBody, OffLCA.lcaB, OffLCA.lift, OffLCA.liftBody, OffLCA.meetB,
    OffLCA.meetBody, OffLCA.finB]

/-- The verifier after the rooting and the first `r30 := 0`. -/
def kktTail : Stmt :=
  .seq KKTV.loopA (.seq (.assign 30 (.const 0)) (.seq KKTV.loopB KKTV.lightPartFast))

lemma kkt_eq : KKTV.kktVerifyFast = .seq (.assign 9 (.const 0))
    (.seq RootF.rootForest (.seq (.assign 30 (.const 0)) kktTail)) := rfl

lemma kktTail_safe : Below (fun r => r = 9 ∨ r = 28 ∨ r = 30) kktTail ∧
    RSafe (fun r => r = 9 ∨ r = 28 ∨ r = 30) kktTail := by
  simp [kktTail, RSafe, Below, SafeA, KKTV.lightPartFast, KKTV.loopA, KKTV.bodyA, KKTV.condA,
    KKTV.restA, KKTV.loopB, KKTV.bodyB, KKTV.at', KKTV.base,
    PathMin.pmAll, PathMin.tbuild, PathMin.pmLoop, PathMin.pmBody, PathMin.pmQ, PathMin.liftAcc,
    PathMin.accBody, PathMin.tbBody, PathMin.ubBase, PathMin.mnBase, PathMin.ubRec, PathMin.mnRec,
    OffLCA.build, OffLCA.buildBody, OffLCA.lcaB, OffLCA.lift, OffLCA.liftBody, OffLCA.meetB,
    OffLCA.meetBody, OffLCA.finB]

lemma rootForest_below2 : Below (fun r => r = 9 ∨ r = 28) RootF.rootForest := by
  have hb := kktVerifyFast_below
  simp only [kkt_eq, Below] at hb
  exact hb.2.1

/-- A run of the verifier at word size `w₁` leaves real memory at addresses `≥ 2^{w₁}` unchanged
(registers `9`, `28` starting below `2^{w₁}`). -/
lemma kkt_rframe {N c : ℕ} {st st' : State}
    (he : exec w₁ p ω N KKTV.kktVerifyFast st = some (.normal, st', c))
    (h9 : st.regs 9 < 2 ^ w₁) (h28 : st.regs 28 < 2 ^ w₁) :
    ∀ x, 2 ^ w₁ ≤ x → st'.rmem x = st.rmem x := by
  rw [kkt_eq] at he
  obtain ⟨k1, s1, c1, c2, e1, e2⟩ := seq_normal he
  obtain ⟨k2, s2, c3, c4, e3, e4⟩ := seq_normal e2
  obtain ⟨k3, s3, c5, c6, e5, e6⟩ := seq_normal e4
  have hb1 := below_frame (w := w₁) (fun r => r = 9 ∨ r = 28) k1 _ _ _ _ _ e1
    (by simp [Below, SafeA]) (by rintro r (rfl | rfl) <;> assumption)
  have hr1 : s1.rmem = st.rmem := rmem_frame k1 _ _ _ _ _ e1 (by simp [Stmt.RStores])
  have hb2 := below_frame (w := w₁) (fun r => r = 9 ∨ r = 28) k2 _ _ _ _ _ e3 rootForest_below2
    hb1.1
  have hr2 : s2.rmem = s1.rmem := rmem_frame k2 _ _ _ _ _ e3 KKTV.rootForest_no_rstore
  have h3 : s3.regs 30 = 0 ∧ s3.regs 9 = s2.regs 9 ∧ s3.regs 28 = s2.regs 28 ∧
      s3.rmem = s2.rmem := by
    cases k3 with
    | zero => simp [exec] at e5
    | succ k =>
      have h0 : (0 : ℕ) < 2 ^ w₁ := by positivity
      simp only [exec, Expr.eval, h0, ite_true, Option.some.injEq, Prod.mk.injEq] at e5
      obtain ⟨-, rfl, -⟩ := e5
      simp
  have hR3 : ∀ r, (r = 9 ∨ r = 28 ∨ r = 30) → s3.regs r < 2 ^ w₁ := by
    rintro r (rfl | rfl | rfl)
    · rw [h3.2.1]; exact hb2.1 9 (Or.inl rfl)
    · rw [h3.2.2.1]; exact hb2.1 28 (Or.inr rfl)
    · rw [h3.1]; positivity
  intro x hx
  rw [rbelow_frame (w := w₁) _ k3 _ _ _ _ _ e6 kktTail_safe.1 kktTail_safe.2 hR3 x hx, h3.2.2.2,
    hr2, hr1]

/-- **The fast verifier with frames**: `fast_frame` plus real memory at addresses `≥ 2^{w₁}` and
the stream position unchanged. -/
theorem fast_frame2 (wt : Fin M → ℝ) (h01 : w₀ ≤ w₁) (h1 : w₁ ≤ w) (hn : 0 < n) (hmF : 0 < mF)
    (hLg : n ≤ 2 ^ Lg) (hZL : 4 * n + 2 * (Lg * n) ≤ Z) (hLgw : Lg < 2 ^ w₁)
    (hF : GF.IsForest univ) (hι : ∀ j, G.ends (ι j) = GF.ends j) (hBm : 2 * mF + 4 * n ≤ B)
    (hW0 : B + 3 * n + 2 * mF + 2 < 2 ^ w₀) (hZ : 2 ^ w₀ ≤ Z)
    (hZw : Z + 3 * M + mF + 3 * n + 2 < 2 ^ w₁) (S : State) :
    Triple w p ω (fun st => st = S ∧ KKTV.KIn n M mF B Z G GF ι wt S ∧ S.regs 28 = Lg ∧
        S.regs 9 < 2 ^ w₁) KKTV.kktVerifyFast
      (fun o st => o = .normal ∧
        (∀ i : Fin M, st.mem (Z + 2 * M + i) = Light.ind (i ∈ lightFor G (univ.image ι) univ wt)) ∧
        (∀ x, 2 ^ w₁ ≤ x → st.mem x = S.mem x) ∧ (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S.rmem x) ∧
        st.pos = S.pos)
      (809 * n + 640 * mF + 127 * (Lg * n) + M * (240 * Lg + 250) + 200) := by
  rintro st ⟨rfl, hK, h28, h9⟩
  obtain ⟨N, o, st', c, he, ⟨ho, hfl⟩, hc⟩ :=
    KKTV.kktVerifyFast_triple (w := w₁) (p := p) (ω := ω) wt h01 hn hmF hLg hZL hLgw hF hι hBm
      hW0 hZ hZw st ⟨hK, h28⟩
  subst ho
  refine ⟨N, .normal, st', c, exec_widen h1 N _ _ _ he, ⟨rfl, hfl, ?_, ?_, ?_⟩, hc⟩
  · refine (below_frame (fun r => r = 9 ∨ r = 28) N _ _ _ _ _ he kktVerifyFast_below ?_).2
    rintro r (rfl | rfl)
    · exact h9
    · rw [h28]; exact hLgw
  · exact kkt_rframe he h9 (by rw [h28]; exact hLgw)
  · exact pos_frame (w := w₁) N _ _ _ _ _ he kkt_noFlip

end FastFrame2

/-! ### The verifier and the keep pass, with frames -/

section LightFullF

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {wt : Fin m → ℝ}
  {Lb : Fin n → ℕ} {n' : ℕ}

/-- `lightFull_triple` with frames: word memory at addresses `≥ 2^{w₁}` outside the output region,
real memory at addresses `≥ 2^{w₁}`, and the stream position are unchanged. -/
theorem lightFullF {w₀ w₁ L O M B0 Z Lg : ℕ} (S0 : State) (hn : 0 < n')
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (R : ℕ → ℝ)
    (hwt : ∀ j < M, ∀ h : (entry S0.mem L j).2.2 < m, R j = wt ⟨_, h⟩)
    (hinj : Function.Injective wt) (hLb : ∀ x, Lb x < n') {S : Finset (Fin m)} (hSY : S ⊆ Y)
    (hpos : 0 < (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card)
    (h01 : w₀ ≤ w₁) (h1 : w₁ ≤ w) (hLg : n' ≤ 2 ^ Lg) (hZL : 4 * n' + 2 * (Lg * n') ≤ Z)
    (hLgw : Lg < 2 ^ w₁)
    (hBm : 2 * (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card + 4 * n' ≤ B0)
    (hW0 : B0 + 3 * n' + 2 * (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card + 2 <
      2 ^ w₀)
    (hZ : 2 ^ w₀ ≤ Z)
    (hZw : Z + 3 * M + (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card + 3 * n' + 2 <
      2 ^ w₁)
    (hKIn : KKTV.KIn n' M (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card B0 Z
      (listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1))
      (forestG (listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1))
        (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)))
      (forestEmb (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)))
      (fun j => R j) S0)
    (h28 : S0.regs 28 = Lg) (h9 : S0.regs 9 < 2 ^ w₁)
    (hLhi : 2 ^ w₁ ≤ L) (hOhi : 2 ^ w₁ ≤ O)
    (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M)) :
    Triple w p ω (· = S0) (.seq KKTV.kktVerifyFast (keepList L (Z + 2 * M) 50 O M))
      (fun o st => o = .normal ∧
        RepL G B (KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y) Lb (listAt st.mem O (st.regs 57)) ∧
        (∀ x, 2 ^ w₁ ≤ x → (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos)
      (809 * n' + 640 * (forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S)).card +
        127 * (Lg * n') + M * (240 * Lg + 250) + 200 + (M * (40 + 64) + 20) + 1) := by
  classical
  set hR' := repOfL hR wt R hwt with hR'd
  set F := KKTRec.msfOf G wt B S with hFd
  set A := forestIx hR' F with hAd
  set G' := listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1)
    with hG'
  have hFY : F ⊆ Y := (filter_subset _ _).trans hSY
  have hAF : G'.IsForest A := forestIx_forest hR' hLb hn hinj hSY
  have hGF := forestG_forest G' A hAF
  have h1' := fast_frame2 (p := p) (ω := ω) (G := G') (GF := forestG G' A) (ι := forestEmb A)
    (fun j : Fin M => R j) h01 h1 hn hpos hLg hZL hLgw hGF
    (fun _ => rfl) hBm hW0 hZ (by simpa using hZw) S0
  rw [image_forestEmb] at h1'
  refine triple_seq (M := fun st => (∀ i : Fin M, st.mem (Z + 2 * M + i) =
      Light.ind (i ∈ lightFor G' A univ fun j : Fin M => R j)) ∧
      (∀ x, 2 ^ w₁ ≤ x → st.mem x = S0.mem x) ∧ (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S0.rmem x) ∧
      st.pos = S0.pos)
    (triple_conseq h1' (fun st hst => ⟨hst, hst ▸ hKIn, hst ▸ h28, hst ▸ h9⟩)
      (fun o st ⟨ho, hfl, hfr, hrr, hps⟩ => ⟨ho, hfl, hfr, hrr, hps⟩) le_rfl) ?_
  intro S1 ⟨hfl, hfr, hrr, hps⟩
  have hent : ∀ j < M, entry S1.mem L j = entry S0.mem L j := fun j hj => by
    simp only [entry, ad]
    rw [hfr _ (by omega), hfr _ (by omega), hfr _ (by omega)]
  have hlist : listAt S1.mem L M = listAt S0.mem L M := by
    unfold listAt; congr 1; funext i; exact hent i i.2
  have hR1 : RepL G B Y Lb (listAt S1.mem L M) := hlist ▸ hR
  have hwt1 : ∀ j < M, ∀ h : (entry S1.mem L j).2.2 < m, R j = wt ⟨_, h⟩ := fun j hj h => by
    rw [hwt j hj (by rw [← hent j hj]; exact h)]
    congr 2; rw [hent j hj]
  have hG1 : listG n' M hn (fun j => (entry S1.mem L j).1) (fun j => (entry S1.mem L j).2.1) =
      G' := listG_congr hn (fun j hj => by rw [hent j hj]) (fun j hj => by rw [hent j hj])
  have hA1 : forestIx (repOfL hR1 wt R hwt1) F = A := by
    ext j
    simp only [forestIx, mem_filter, mem_univ, true_and, hAd]
    have := hent j j.2
    constructor
    · intro h; convert h using 2; simp [this]
    · intro h; convert h using 2; simp [this]
  have hflag : ∀ j (hj : j < M), S1.mem (Z + 2 * M + j) = Light.ind ((⟨j, hj⟩ : Fin M) ∈
      lightFor (listG n' M hn (fun j => (entry S1.mem L j).1) (fun j => (entry S1.mem L j).2.1))
        (forestIx (repOfL hR1 wt R hwt1) F) univ (fun j : Fin M => R j)) := fun j hj => by
    rw [hG1, hA1]; exact hfl ⟨j, hj⟩
  have hK : Z + 2 * M + M < 2 ^ w := by
    have : Z + 3 * M < 2 ^ w₁ := by omega
    have : 2 ^ w₁ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h1
    omega
  have hKO : Z + 2 * M + M ≤ O ∨ O + 3 * M ≤ Z + 2 * M := Or.inl (by omega)
  have h2 := lightStage (p := p) (ω := ω) S1 hR1 R hwt1 hLb hn F hFY hflag hO hL dLO hK hKO
  obtain ⟨N, o, st', c, he, ⟨ho, hl, hF2, hR2, hP2⟩, hc⟩ := h2 S1 rfl
  refine ⟨N, o, st', c, he, ⟨ho, hl, fun x hx hxo => ?_, fun x hx => ?_, ?_⟩, hc⟩
  · rw [hF2 x hxo, hfr x hx]
  · rw [hR2, hrr x hx]
  · rw [hP2, hps]

end LightFullF

/-! ### The light-filter stage with frames -/

section LightNodeF

open Classical

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {wt : Fin m → ℝ}
  {Lb : Fin n → ℕ}

/-- Attach a run-level fact to a triple from a fixed start state. -/
theorem triple_addF {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ} (S0 : State)
    (h : Triple w p ω (· = S0) s Q B) (F : State → Prop)
    (hF : ∀ N o st' c, exec w p ω N s S0 = some (o, st', c) → F st') :
    Triple w p ω (· = S0) s (fun o st => Q o st ∧ F st) B := by
  rintro st rfl
  obtain ⟨N, o, st', c, he, hQ, hc⟩ := h st rfl
  exact ⟨N, o, st', c, he, ⟨hQ, hF N o st' c he⟩, hc⟩

/-- `triple_addF` for a postcondition of the form `o = normal ∧ R st`. -/
theorem triple_addF2 {s : Stmt} {R : State → Prop} {B : ℕ} (S0 : State)
    (h : Triple w p ω (· = S0) s (fun o st => o = .normal ∧ R st) B) (F : State → Prop)
    (hF : ∀ N o st' c, exec w p ω N s S0 = some (o, st', c) → F st') :
    Triple w p ω (· = S0) s (fun o st => o = .normal ∧ (R st ∧ F st)) B :=
  triple_conseq (triple_addF S0 h F hF) (fun _ h => h) (fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl

/-- **The light-filter stage with frames.** `lightNode_triple` plus: word memory at addresses
`≥ 2^{w₁}` outside `[Oout, Oout + 3M)` and real memory at addresses `≥ 2^{w₁}` are unchanged, the
stream position is unchanged, register 200 is kept and register 201 ends at `M`. -/
theorem lightNodeF_triple {L K O Z M n' RB B0 Oout w₀ w₁ : ℕ} (S0 : State) (hn : 0 < n')
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hinj : Function.Injective wt)
    (hLb : ∀ x, Lb x < n') {S : Finset (Fin m)} (hSY : S ⊆ Y)
    (hW : ∀ e : Fin m, S0.rmem (RB + e) = wt e)
    (hflagF : ∀ e : Fin m, S0.mem (K + e) = if e ∈ KKTRec.msfOf G wt B S then 1 else 0)
    (hZ : 2 * M ≤ Z) (hZO : Z + 4 * M ≤ O) (hOL : O + 3 * M ≤ L) (hOK : O + 3 * M ≤ K)
    (hKw : K + m < 2 ^ w) (hRB : n' + M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (hnw : 4 * n' + 4 < 2 ^ w) (hBw : Z + 5 * M + n' + B0 < 2 ^ w)
    (h01 : w₀ ≤ w₁) (h1 : w₁ ≤ w) (hZL : 4 * n' + 2 * (Nat.clog 2 n' * n') ≤ Z)
    (hLgw : Nat.clog 2 n' < 2 ^ w₁) (hBm : 2 * M + 4 * n' ≤ B0)
    (hW0 : B0 + 3 * n' + 2 * M + 2 < 2 ^ w₀) (hZ0 : 2 ^ w₀ ≤ Z)
    (hZw : Z + 4 * M + 3 * n' + 2 < 2 ^ w₁) (hLhi : 2 ^ w₁ ≤ L) (hOhi : 2 ^ w₁ ≤ Oout)
    (hOo : Oout + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) Oout (3 * M))
    (hO1 : O + 3 * M ≤ 2 ^ w₁) (h201 : S0.regs 201 = M) :
    Triple w p ω (· = S0) (lightNode L K O Z M n' RB B0 Oout)
      (fun o st => o = .normal ∧
        RepL G B (KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y) Lb
          (listAt st.mem Oout (st.regs 57)) ∧
        (∀ x, 2 ^ w₁ ≤ x → (x < Oout ∨ Oout + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        st.regs 200 = S0.regs 200 ∧ st.regs 201 = M)
      (lightCost n' M) := by
  set F := KKTRec.msfOf G wt B S with hFd
  set R : ℕ → ℝ := fun j => S0.rmem (RB + (entry S0.mem L j).2.2) with hRd
  have hwt0 : ∀ j < M, ∀ h : (entry S0.mem L j).2.2 < m, R j = wt ⟨_, h⟩ := fun j _ h => by
    simp only [hRd]; exact hW ⟨_, h⟩
  set A0 := forestIx (repOfL hR wt R hwt0) F with hA0
  have hcM : A0.card ≤ M := by simpa using A0.card_le_univ
  have hidlt : ∀ j < M, (entry S0.mem L j).2.2 < m := fun j hj =>
    hR.idlt _ (entry_mem_listAt hj)
  have hlab : ∀ j < M, (entry S0.mem L j).1 < n' ∧ (entry S0.mem L j).2.1 < n' := fun j hj => by
    obtain ⟨e1, e2⟩ := hR.ends _ (entry_mem_listAt hj) (hidlt j hj)
    exact ⟨e1 ▸ hLb _, e2 ▸ hLb _⟩
  have hflag : ∀ j < M, S0.mem (K + (entry S0.mem L j).2.2) = kbA A0 j := fun j hj => by
    have h := hflagF ⟨_, hidlt j hj⟩
    simp only at h
    rw [h]
    unfold kbA
    have hmem : (⟨j, hj⟩ : Fin M) ∈ A0 ↔ (⟨(entry S0.mem L j).2.2, hidlt j hj⟩ : Fin m) ∈ F := by
      simp [hA0, forestIx]
    by_cases hc : (⟨(entry S0.mem L j).2.2, hidlt j hj⟩ : Fin m) ∈ F
    · have hx : ∃ h : j < M, (⟨j, h⟩ : Fin M) ∈ A0 := ⟨hj, hmem.2 hc⟩
      simp only [hc, hx, ite_true]
    · have hx : ¬∃ h : j < M, (⟨j, h⟩ : Fin M) ∈ A0 := by
        rintro ⟨h', hh⟩; exact hc (hmem.1 hh)
      simp only [hc, hx, ite_false]
  have t1 := layout_triple (p := p) (ω := ω) (A := A0) S0 hn hlab hflag hZ hZO hOL
    (fun j _ => by omega) (fun j hj => by have := hidlt j hj; omega) hRB
    (fun j hj => by have := hidlt j hj; omega) hL hnw hBw
  have t1' := triple_addF2 S0 t1 (fun st => st.regs 200 = S0.regs 200 ∧ st.regs 201 = S0.regs 201)
    (fun N o st' c he => ⟨regs_frame 200 N _ _ _ _ _ he (layout_not_writes (le_refl _) _ _ _ _ _ _ _ _),
      regs_frame 201 N _ _ _ _ _ he (layout_not_writes (by norm_num) _ _ _ _ _ _ _ _)⟩)
  have hnM : n' + M ≤ 2 ^ w₁ := by omega
  set Bv := 809 * n' + 640 * M + 127 * (Nat.clog 2 n' * n') + M * (240 * Nat.clog 2 n' + 250) +
    200 + (M * (40 + 64) + 20) + 1 with hBv
  refine triple_cost_mono (triple_seq t1'
    (Boruvka.lift (B := 1 + Bv + 1) fun S1 hS1 => ?_)) ?_
  · obtain ⟨⟨hK1, h28, h9, hF1, hRm1, hP1⟩, h2001, h2011⟩ := hS1
    have hE : ∀ j, entry S1.mem L j = entry S0.mem L j := fun j => by
      simp only [entry, ad]
      rw [hF1 _ (by omega), hF1 _ (by omega), hF1 _ (by omega)]
    have hlist : listAt S1.mem L M = listAt S0.mem L M := by
      unfold listAt; congr 1; funext i; exact hE i
    have hR1 : RepL G B Y Lb (listAt S1.mem L M) := hlist ▸ hR
    have hwt1 : ∀ j < M, ∀ h : (entry S1.mem L j).2.2 < m, R j = wt ⟨_, h⟩ := fun j hj h => by
      have h' : (entry S0.mem L j).2.2 < m := hE j ▸ h
      rw [hwt0 j hj h']
      congr 2; rw [hE j]
    have hA : forestIx (repOfL hR1 wt R hwt1) F = A0 := by
      ext j; simp [hA0, forestIx, hE]
    have hG : listG n' M hn (fun j => (entry S1.mem L j).1) (fun j => (entry S1.mem L j).2.1) =
        listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) := by
      simp only [hE]
    have hK1' : KKTV.KIn n' M (forestIx (repOfL hR1 wt R hwt1) F).card B0 Z
        (listG n' M hn (fun j => (entry S1.mem L j).1) (fun j => (entry S1.mem L j).2.1))
        (forestG (listG n' M hn (fun j => (entry S1.mem L j).1)
          (fun j => (entry S1.mem L j).2.1)) (forestIx (repOfL hR1 wt R hwt1) F))
        (forestEmb (forestIx (repOfL hR1 wt R hwt1) F)) (fun j => R j) S1 := by
      rw [hG, hA]; exact hK1
    have hr1 : S1.regs 1 = A0.card := hK1.2.1
    -- the layout frames, read at addresses `≥ 2^{w₁}`
    have hmemL : ∀ x, 2 ^ w₁ ≤ x → S1.mem x = S0.mem x := fun x hx => hF1 x (by omega)
    have hrmL : ∀ x, 2 ^ w₁ ≤ x → S1.rmem x = S0.rmem x := fun x hx => hRm1 x (Or.inr (by omega))
    rcases Nat.eq_zero_or_pos A0.card with h0 | hpos
    · -- the empty forest: copy the list
      have he : (Expr.reg 1).eval w S1 = some 0 := by simp [Expr.eval, hr1, h0]
      have hFe : F = ∅ := msfOf_empty_of_ix hR wt R hwt0 hSY (Finset.card_eq_zero.1 h0)
      have hMw : M < 2 ^ w := by omega
      set S2 : State := { S1 with regs := Function.update S1.regs 201 M } with hS2
      have ta := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S1) (r := 201)
        (e := .const M) (v := M) (by simp [Expr.eval, hMw])
      have tc := copyList_triple (p := p) (ω := ω) (L := L) (O := Oout) (M := M) S2
        (by simp [hS2]) hOo hL dLO
      refine triple_cost_mono (CCLin.T_condF he (CCLin.T_seq ta (triple_conseq tc (fun _ h => h)
        (fun o st h => ?_) le_rfl))) ?_
      · obtain ⟨ho, h57, hl, hFc, hRc, hPc, h200c, h201c⟩ := h
        refine ⟨ho, ?_, fun x hx hxo => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
        · rw [h57, hl, hS2, hlist, hFe]
          exact hR.light_empty wt
        · rw [hFc x hxo]; simp only [hS2]; exact hmemL x hx
        · rw [hRc]; simp only [hS2]; exact hrmL x hx
        · rw [hPc]; simp only [hS2]; exact hP1
        · rw [h200c]; simp [hS2, h2001]
        · rw [h201c]; simp [hS2]
      · simp only [Expr.size, hBv]
        generalize M * (240 * Nat.clog 2 n' + 250) = X
        generalize Nat.clog 2 n' * n' = Y
        omega
    · -- the forest is nonempty: the fast verifier and the keep pass
      have he : (Expr.reg 1).eval w S1 = some A0.card := by simp [Expr.eval, hr1]
      have hc1 : (forestIx (repOfL hR1 wt R hwt1) F).card = A0.card := by rw [hA]
      have tl := lightFullF (p := p) (ω := ω) (L := L) (O := Oout) (M := M) (B0 := B0)
        (Z := Z) (Lg := Nat.clog 2 n') S1 hn hR1 R hwt1 hinj hLb hSY (by rw [hc1]; exact hpos)
        h01 h1 (Nat.le_pow_clog (by norm_num) n') hZL hLgw (by rw [hc1]; omega)
        (by rw [hc1]; omega) hZ0 (by rw [hc1]; omega) hK1' h28 (by rw [h9]; positivity) hLhi
        hOhi hOo hL dLO
      have tl' := triple_addF S1 tl (fun st => st.regs 200 = S1.regs 200 ∧
          st.regs 201 = S1.regs 201)
        (fun N o st' c he => by
          have hw : ∀ r, 200 ≤ r →
              ¬ (Stmt.seq KKTV.kktVerifyFast (keepList L (Z + 2 * M) 50 Oout M)).Writes r :=
            fun r hr hh => hh.elim (kkt_not_writes hr) (keep_not_writes hr _ _ _ _)
          exact ⟨regs_frame 200 N _ _ _ _ _ he (hw 200 le_rfl),
            regs_frame 201 N _ _ _ _ _ he (hw 201 (by norm_num))⟩)
      refine triple_cost_mono (CCLin.T_condT he (by omega) (triple_conseq tl' (fun _ h => h)
        (fun o st h => ?_) le_rfl)) ?_
      · obtain ⟨⟨ho, hl, hFm, hRr, hPp⟩, h200t, h201t⟩ := h
        refine ⟨ho, hl, fun x hx hxo => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
        · rw [hFm x hx hxo, hmemL x hx]
        · rw [hRr x hx, hrmL x hx]
        · rw [hPp, hP1]
        · rw [h200t, h2001]
        · rw [h201t, h2011, h201]
      simp only [Expr.size, hBv]
      rw [hc1]
      generalize M * (240 * Nat.clog 2 n' + 250) = X
      generalize Nat.clog 2 n' * n' = Y
      omega
  · unfold lightCost
    simp only [hBv]
    ring_nf
    exact le_refl _

end LightNodeF

/-! ### The register-size stage -/

section LightNodeR

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {wt : Fin m → ℝ}
  {Lb : Fin n → ℕ}

/-- The state after `loadR`. -/
def loadSt (S0 : State) (n' M Z : ℕ) : State :=
  { S0 with regs := Function.update (Function.update (Function.update (Function.update
    (Function.update S0.regs 210 n') 211 M) 212 (Z + M)) 213 (Z + M + M)) 214 (Z + M + M + M) }

theorem loadR_triple {n' M Z : ℕ} (S0 : State) (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hb : Z + 3 * M < 2 ^ w) :
    Triple w p ω (· = S0) (loadR Z) (fun o x => o = .normal ∧ x = loadSt S0 n' M Z) 20 := by
  set S1 : State := { S0 with regs := Function.update S0.regs 210 n' } with hS1
  set S2 : State := { S1 with regs := Function.update S1.regs 211 M } with hS2
  set S3 : State := { S2 with regs := Function.update S2.regs 212 (Z + M) } with hS3
  set S4 : State := { S3 with regs := Function.update S3.regs 213 (Z + M + M) } with hS4
  have e1 : (Expr.reg 200).eval w S0 = some n' := by simp [Expr.eval, h200]
  have e2 : (Expr.reg 201).eval w S1 = some M := by simp [Expr.eval, hS1, h201]
  have e3 : (Expr.bin .add (.const Z) (.reg 201)).eval w S2 = some (Z + M) := by
    have hZ : Z < 2 ^ w := by omega
    have hZM : Z + M < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hS2, hS1, h201, hZ, hZM]
  have e4 : (Expr.bin .add (.reg 212) (.reg 201)).eval w S3 = some (Z + M + M) := by
    have hZM : Z + M + M < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hS3, hS2, hS1, h201, hZM]
  have e5 : (Expr.bin .add (.reg 213) (.reg 201)).eval w S4 = some (Z + M + M + M) := by
    have hZM : Z + M + M + M < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hS4, hS3, hS2, hS1, h201, hZM]
  exact CCLin.T_seq (CCLin.T_assign e1) (CCLin.T_seq (CCLin.T_assign e2)
    (CCLin.T_seq (CCLin.T_assign e3) (CCLin.T_seq (CCLin.T_assign e4) (CCLin.T_assign e5))))

lemma loadSt_tinv {S0 : State} {n' M Z : ℕ} (hn : n' < 2 ^ w) (hb : Z + 3 * M < 2 ^ w) :
    TInv w (TT n' M Z) (loadSt S0 n' M Z) := by
  intro c r hT
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [loadSt] <;> omega

/-- **The light-filter stage with run-time sizes and frames.** From a state with `n'` in register
200 and `M` in register 201 (and the hypotheses of `lightNode_triple`), `lightNodeR` writes the
light child at `Oout`; word memory at addresses `≥ 2^{w₁}` outside `[Oout, Oout + 3M)` and real
memory at addresses `≥ 2^{w₁}` are unchanged, the stream position is unchanged, and registers 200,
201 still hold `n'`, `M`. -/
theorem lightNodeR_triple {L K O Z M n' RB B0 Oout w₀ w₁ : ℕ} (S0 : State) (hn : 0 < n')
    (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hinj : Function.Injective wt)
    (hLb : ∀ x, Lb x < n') {S : Finset (Fin m)} (hSY : S ⊆ Y)
    (hW : ∀ e : Fin m, S0.rmem (RB + e) = wt e)
    (hflagF : ∀ e : Fin m, S0.mem (K + e) = if e ∈ KKTRec.msfOf G wt B S then 1 else 0)
    (hZ : 2 * M ≤ Z) (hZO : Z + 4 * M ≤ O) (hOL : O + 3 * M ≤ L) (hOK : O + 3 * M ≤ K)
    (hKw : K + m < 2 ^ w) (hRB : n' + M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (hnw : 4 * n' + 4 < 2 ^ w) (hBw : Z + 5 * M + n' + B0 < 2 ^ w)
    (h01 : w₀ ≤ w₁) (h1 : w₁ ≤ w) (hZL : 4 * n' + 2 * (Nat.clog 2 n' * n') ≤ Z)
    (hLgw : Nat.clog 2 n' < 2 ^ w₁) (hBm : 2 * M + 4 * n' ≤ B0)
    (hW0 : B0 + 3 * n' + 2 * M + 2 < 2 ^ w₀) (hZ0 : 2 ^ w₀ ≤ Z)
    (hZw : Z + 4 * M + 3 * n' + 2 < 2 ^ w₁) (hLhi : 2 ^ w₁ ≤ L) (hOhi : 2 ^ w₁ ≤ Oout)
    (hOo : Oout + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) Oout (3 * M))
    (hO1 : O + 3 * M ≤ 2 ^ w₁) :
    Triple w p ω (· = S0) (lightNodeR L K O Z RB B0 Oout)
      (fun o st => o = .normal ∧
        RepL G B (KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y) Lb
          (listAt st.mem Oout (st.regs 57)) ∧
        (∀ x, 2 ^ w₁ ≤ x → (x < Oout ∨ Oout + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, 2 ^ w₁ ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        st.regs 200 = n' ∧ st.regs 201 = M)
      (lightCost n' M + 21) := by
  have hb : Z + 3 * M < 2 ^ w := by omega
  have hnw' : n' < 2 ^ w := by omega
  set S1 := loadSt S0 n' M Z with hS1
  have t0 := loadR_triple (p := p) (ω := ω) S0 h200 h201 hb
  have hm : S1.mem = S0.mem := rfl
  have hrm : S1.rmem = S0.rmem := rfl
  have hps : S1.pos = S0.pos := rfl
  have h2011 : S1.regs 201 = M := by simp [hS1, loadSt, h201]
  have h2001 : S1.regs 200 = n' := by simp [hS1, loadSt, h200]
  have tF := lightNodeF_triple (p := p) (ω := ω) (L := L) (K := K) (O := O) (Z := Z) (M := M)
    (n' := n') (RB := RB) (B0 := B0) (Oout := Oout) (w₀ := w₀) (w₁ := w₁) S1 hn
    (by rw [hm]; exact hR) hinj hLb hSY (by rw [hrm]; exact hW) (by rw [hm]; exact hflagF)
    hZ hZO hOL hOK hKw hRB hRBw hL hnw hBw h01 h1 hZL hLgw hBm hW0 hZ0 hZw hLhi hOhi hOo dLO hO1
    h2011
  have tB := triple_of_sag (lightNode_sag L K O Z M n' RB B0 Oout)
    (lightNode_noWr L K O Z M n' RB B0 Oout) (fun st hst => hst ▸ loadSt_tinv hnw' hb) tF
  refine triple_cost_mono (triple_seq t0 (triple_conseq tB (fun st h => h) (fun o st h => ?_)
    le_rfl)) (by omega)
  obtain ⟨ho, hl, hFm, hRr, hPp, h200t, h201t⟩ := h
  exact ⟨ho, hl, fun x hx hxo => (hFm x hx hxo).trans (by rw [hm]),
    fun x hx => (hRr x hx).trans (by rw [hrm]), hPp.trans hps, h200t.trans h2001, h201t⟩

end LightNodeR

end

end ExactMinCut.Model.Programs.KKTNode

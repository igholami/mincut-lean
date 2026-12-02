import Mathlib
import ExactMinCut.Model.Programs.RootForest
import ExactMinCut.Model.Programs.LightFilter
import ExactMinCut.Model.Programs.BoruvkaStep

/-!
# The KKT verification pipeline on the machine (rooting + light filter)

Paper reference: the verification step of Karger–Klein–Tarjan used by the linear-time maximum
spanning forest (`Graph/KKT.lean`, `lightFor`): given a forest `F ⊆ E(G)`, mark every edge of `G`
that is `F`-light.

**Program `kktVerify`.** One program chaining verified pieces:
1. `RootF.rootForest` roots the forest `F`, given as its own edge array at word addresses
   `0, …, 2m_F − 1` (`EdgesIn GF`), writing parent, depth, flag and parent-edge arrays.
2. `loopA` copies parent, depth (relative to the root) and flag arrays to a scratch area, and for
   every flagged vertex `v` stores the weight of its parent edge at real address `v` (looking the
   edge up in `G` through the table `ι`).
3. `loopB` copies the scratch area into `LightFilter`'s layout (`n + v`, `2n + v`, `3n + v`).
4. `Light.lightLoop` answers one query per edge of `G`.

**Two word sizes.** `rootForest`'s triple gives no frame for memory above its work area. We run
its proof at a smaller word size `w₀` (with `B + 3n + 2m_F + 2 < 2^{w₀}`) and lift the execution to
the machine's word size `w ≥ w₀` (`exec_widen`). At word size `w₀`, every store address is a
checked arithmetic result or register `9`, so stores stay below `2^{w₀}` (`below_frame`): all
data placed at addresses `≥ 2^{w₀}` (the edges of `G`, the table `ι`, the output and the scratch
area) survives the rooting. The real memory survives because `rootForest` has no real stores
(`Frames.rmem_frame`), and registers `≥ 18` survive by `regs_frame`.

**Main result.** `kktVerify_triple`: with `0 < n`, `0 < m_F`, `GF` a forest, `ι : Fin m_F → Fin m`
mapping each forest edge to an edge of `G` with the same ends, and the weights `wt` of `G`'s edges
at real addresses `n + i`, the program halts with
`mem (Z + 2m + i) = [edge i ∈ lightFor G (image ι univ) univ wt]` for every edge `i` of `G`, at
cost `≤ 809 n + 640 m_F + m (118 n + 72) + 130` (that is, `O(n + m_F + m n)`).
-/

namespace ExactMinCut.Model

open ExactMinCut.Graph

/-! ### Widening the word size -/

section Widen

variable {w₀ w : ℕ} (hle : w₀ ≤ w)
include hle

lemma pow_widen {x : ℕ} (h : x < 2 ^ w₀) : x < 2 ^ w :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hle)

mutual
theorem Expr.eval_widen (st : State) : ∀ (e : Expr) {v : ℕ}, e.eval w₀ st = some v →
    e.eval w st = some v
  | .const k, v, h => by
    simp only [Expr.eval] at h ⊢
    split_ifs at h with hk
    · have hk' := pow_widen hle hk
      simp only [hk', ↓reduceIte]; exact h
  | .reg r, v, h => h
  | .load a, v, h => by
    simp only [Expr.eval, Option.map_eq_some_iff] at h ⊢
    obtain ⟨x, hx, hv⟩ := h
    exact ⟨x, Expr.eval_widen st a hx, hv⟩
  | .bin op a b, v, h => by
    simp only [Expr.eval] at h ⊢
    cases ha : a.eval w₀ st with
    | none => simp [ha] at h
    | some x =>
      cases hb : b.eval w₀ st with
      | none => simp [ha, hb] at h
      | some y =>
        rw [Expr.eval_widen st a ha, Expr.eval_widen st b hb]
        simp only [ha, hb] at h ⊢
        split_ifs at h with hc
        · have hc' := pow_widen hle hc
          simp only [hc', ↓reduceIte]; exact h
  | .rlt a b, v, h => by
    simp only [Expr.eval] at h ⊢
    cases ha : a.eval w₀ st with
    | none => simp [ha] at h
    | some x =>
      cases hb : b.eval w₀ st with
      | none => simp [ha, hb] at h
      | some y =>
        rw [RExpr.eval_widen st a ha, RExpr.eval_widen st b hb]
        simp only [ha, hb] at h ⊢
        by_cases hc : 0 < w₀
        · have hc' : 0 < w := lt_of_lt_of_le hc hle
          simp only [hc, hc', ↓reduceIte] at h ⊢; exact h
        · simp [hc] at h
  | .rle a b, v, h => by
    simp only [Expr.eval] at h ⊢
    cases ha : a.eval w₀ st with
    | none => simp [ha] at h
    | some x =>
      cases hb : b.eval w₀ st with
      | none => simp [ha, hb] at h
      | some y =>
        rw [RExpr.eval_widen st a ha, RExpr.eval_widen st b hb]
        simp only [ha, hb] at h ⊢
        by_cases hc : 0 < w₀
        · have hc' : 0 < w := lt_of_lt_of_le hc hle
          simp only [hc, hc', ↓reduceIte] at h ⊢; exact h
        · simp [hc] at h

theorem RExpr.eval_widen (st : State) : ∀ (e : RExpr) {v : ℝ}, e.eval w₀ st = some v →
    e.eval w st = some v
  | .zero, v, h => h
  | .reg r, v, h => h
  | .load a, v, h => by
    simp only [RExpr.eval, Option.map_eq_some_iff] at h ⊢
    obtain ⟨x, hx, hv⟩ := h
    exact ⟨x, Expr.eval_widen st a hx, hv⟩
  | .add a b, v, h => by
    simp only [RExpr.eval] at h ⊢
    cases ha : a.eval w₀ st with
    | none => simp [ha] at h
    | some x =>
      cases hb : b.eval w₀ st with
      | none => simp [ha, hb] at h
      | some y =>
        rw [RExpr.eval_widen st a ha, RExpr.eval_widen st b hb]
        simpa [ha, hb] using h
  | .sub a b, v, h => by
    simp only [RExpr.eval] at h ⊢
    cases ha : a.eval w₀ st with
    | none => simp [ha] at h
    | some x =>
      cases hb : b.eval w₀ st with
      | none => simp [ha, hb] at h
      | some y =>
        rw [RExpr.eval_widen st a ha, RExpr.eval_widen st b hb]
        simpa [ha, hb] using h
end

theorem evalArgs_widen (st : State) : ∀ (args : List Expr) {vs : List ℕ},
    evalArgs w₀ st args = some vs → evalArgs w st args = some vs
  | [], vs, h => h
  | e :: es, vs, h => by
    simp only [evalArgs] at h ⊢
    cases he : e.eval w₀ st with
    | none => simp [he] at h
    | some v =>
      cases hes : evalArgs w₀ st es with
      | none => simp [he, hes] at h
      | some vs' =>
        rw [Expr.eval_widen hle st e he, evalArgs_widen st es hes]
        simpa [he, hes] using h

variable {p : Program} {ω : ℕ → Bool}

/-- **Widening the word size.** A successful run at word size `w₀` is the same run at any
`w ≥ w₀` (every checked value still fits). -/
theorem exec_widen : ∀ (N : ℕ) (s : Stmt) (st : State) (r : Outcome × State × ℕ),
    exec w₀ p ω N s st = some r → exec w p ω N s st = some r := by
  intro N
  induction N with
  | zero => intro s st r h; simp [exec] at h
  | succ N ih =>
    intro s st r h
    cases s with
    | nop => simpa [exec] using h
    | assign r' e =>
      simp only [exec] at h ⊢
      cases he : e.eval w₀ st with
      | none => simp [he] at h
      | some v => rw [Expr.eval_widen hle st e he]; simpa [he] using h
    | rassign r' e =>
      simp only [exec] at h ⊢
      cases he : e.eval w₀ st with
      | none => simp [he] at h
      | some v => rw [RExpr.eval_widen hle st e he]; simpa [he] using h
    | store a e =>
      simp only [exec] at h ⊢
      cases ha : a.eval w₀ st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.eval w₀ st with
        | none => simp [ha, he] at h
        | some v =>
          rw [Expr.eval_widen hle st a ha, Expr.eval_widen hle st e he]
          simpa [ha, he] using h
    | rstore a e =>
      simp only [exec] at h ⊢
      cases ha : a.eval w₀ st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.eval w₀ st with
        | none => simp [ha, he] at h
        | some v =>
          rw [Expr.eval_widen hle st a ha, RExpr.eval_widen hle st e he]
          simpa [ha, he] using h
    | flip r' =>
      simp only [exec] at h ⊢
      by_cases hw : 0 < w₀
      · have hw' : 0 < w := lt_of_lt_of_le hw hle
        simp only [hw, hw', ↓reduceIte] at h ⊢; exact h
      · simp [hw] at h
    | ret e =>
      simp only [exec] at h ⊢
      cases he : e.eval w₀ st with
      | none => simp [he] at h
      | some v => rw [Expr.eval_widen hle st e he]; simpa [he] using h
    | seq s t =>
      rw [exec_seq_eq] at h ⊢
      split at h
      next => simp at h
      next v st' c h1 => rw [ih _ _ _ h1]; exact h
      next st' c h1 =>
        rw [ih _ _ _ h1]
        dsimp only
        split at h
        next => simp at h
        next o st'' c' h2 => rw [ih _ _ _ h2]; exact h
    | cond e s t =>
      rw [exec_cond_eq] at h ⊢
      split at h
      next => simp at h
      next v he =>
        rw [Expr.eval_widen hle st e he]
        dsimp only
        split at h
        next => simp at h
        next o st' c h1 => rw [ih _ _ _ h1]; exact h
    | loop e body =>
      rw [exec_loop_eq] at h ⊢
      split at h
      next => simp at h
      next v he =>
        rw [Expr.eval_widen hle st e he]
        dsimp only
        split_ifs at h ⊢ with hv
        · exact h
        · split at h
          next => simp at h
          next u st' c h1 => rw [ih _ _ _ h1]; exact h
          next st' c h1 =>
            rw [ih _ _ _ h1]
            dsimp only
            split at h
            next => simp at h
            next o st'' c' h2 => rw [ih _ _ _ h2]; exact h
    | call r' f args =>
      rw [exec_call_eq] at h ⊢
      split at h
      next vs body ha hb =>
        rw [evalArgs_widen hle st args ha, hb]
        dsimp only
        split at h
        next => simp at h
        next o st' c h1 => rw [ih _ _ _ h1]; exact h
      next => simp at h

end Widen

/-! ### Stores stay below `2^w` -/

section Below

/-- An address whose value is checked to fit a word, or a register of `Rs`. -/
def SafeA (Rs : ℕ → Prop) : Expr → Prop
  | .const _ => True
  | .bin _ _ _ => True
  | .reg r => Rs r
  | _ => False

/-- Every store address is `SafeA`, every assignment to a register of `Rs` is `SafeA`, and there
are no calls. -/
def Below (Rs : ℕ → Prop) : Stmt → Prop
  | .nop => True
  | .assign r e => Rs r → SafeA Rs e
  | .rassign _ _ => True
  | .store a _ => SafeA Rs a
  | .rstore _ _ => True
  | .flip _ => True
  | .seq s t => Below Rs s ∧ Below Rs t
  | .cond _ s t => Below Rs s ∧ Below Rs t
  | .loop _ b => Below Rs b
  | .call _ _ _ => False
  | .ret _ => True

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma safeA_lt {Rs : ℕ → Prop} {st : State} {e : Expr} {x : ℕ} (hs : SafeA Rs e)
    (hR : ∀ r, Rs r → st.regs r < 2 ^ w) (h : e.eval w st = some x) : x < 2 ^ w := by
  cases e with
  | const k =>
    simp only [Expr.eval] at h; split_ifs at h with hk; cases h; exact hk
  | reg r => simp only [Expr.eval, Option.some.injEq] at h; subst h; exact hR r hs
  | bin op a b =>
    simp only [Expr.eval] at h
    split at h
    · split_ifs at h with hc; cases h; exact hc
    · simp at h
  | load a => exact absurd hs (by simp [SafeA])
  | rlt a b => exact absurd hs (by simp [SafeA])
  | rle a b => exact absurd hs (by simp [SafeA])

/-- **Frame above `2^w`.** If the registers of `Rs` start below `2^w` and `s` satisfies
`Below Rs`, they stay below `2^w` and no memory cell at an address `≥ 2^w` changes. -/
theorem below_frame (Rs : ℕ → Prop) : ∀ (N : ℕ) (s : Stmt) (st : State) (o : Outcome)
    (st' : State) (c : ℕ), exec w p ω N s st = some (o, st', c) → Below Rs s →
    (∀ r, Rs r → st.regs r < 2 ^ w) →
    (∀ r, Rs r → st'.regs r < 2 ^ w) ∧ ∀ x, 2 ^ w ≤ x → st'.mem x = st.mem x := by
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
          simp only [Function.update_self]
          exact safeA_lt (hs hr') hR hv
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
        have hx := safeA_lt hs hR ha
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
      · rename_i hw
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        refine ⟨fun r' hr' => ?_, fun _ _ => rfl⟩
        by_cases hrr : r' = r
        · subst hrr
          simp only [Function.update_self]
          have : 2 ≤ 2 ^ w := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
          split_ifs <;> omega
        · simp only [Function.update_of_ne hrr]; exact hR r' hr'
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
      have hsb : Below Rs b := hs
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
    | call r f args => exact absurd hs (by simp [Below])
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩

end Below

end ExactMinCut.Model

namespace ExactMinCut.Model.Programs.KKTV

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset

/-! ### The rooting step, with frames -/

section RootFrame

open RootF CCLin

lemma rootForest_below : Below (· = 9) RootF.rootForest := by
  simp [Below, SafeA, RootF.rootForest, CCLin.setup, CCLin.initLoopL, CCLin.initBody,
    CCLin.buildLoop, CCLin.buildBody, RootF.dfsLoopR, RootF.bodyR, RootF.preX, RootF.busyX,
    RootF.idleX, RootF.scanX, RootF.pushX, RootF.openX, CCLin.dfsBody, CCLin.busyS, CCLin.idleS,
    CCLin.scanS, CCLin.popS, CCLin.pushS, CCLin.openS]

lemma rootForest_no_rstore : ¬ RootF.rootForest.RStores := by
  simp [Stmt.RStores, RootF.rootForest, CCLin.setup, CCLin.initLoopL, CCLin.initBody,
    CCLin.buildLoop, CCLin.buildBody, RootF.dfsLoopR, RootF.bodyR, RootF.preX, RootF.busyX,
    RootF.idleX, RootF.scanX, RootF.pushX, RootF.openX, CCLin.dfsBody, CCLin.busyS, CCLin.idleS,
    CCLin.scanS, CCLin.popS, CCLin.pushS, CCLin.openS]

lemma rootForest_not_writes (r : ℕ) (hr : 18 ≤ r) : ¬ RootF.rootForest.Writes r := by
  simp only [Stmt.Writes, RootF.rootForest, CCLin.setup, CCLin.initLoopL, CCLin.initBody,
    CCLin.buildLoop, CCLin.buildBody, RootF.dfsLoopR, RootF.bodyR, RootF.preX, RootF.busyX,
    RootF.idleX, RootF.scanX, RootF.pushX, RootF.openX, CCLin.dfsBody, CCLin.busyS, CCLin.idleS,
    CCLin.scanS, CCLin.popS, CCLin.pushS, CCLin.openS]
  simp only [false_or, or_false]
  omega

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Rooting with frames.** Run at word size `w ≥ w₀`, `rootForest` reaches `RootPost`, leaves
every memory cell at an address `≥ 2^{w₀}`, the whole real memory and the registers `≥ 18`
unchanged. -/
theorem rootForest_frame (hle : w₀ ≤ w) {n mF B : ℕ} {GF : Multigraph (Fin n) (Fin mF)}
    (hn : 0 < n) (hF : GF.IsForest univ) (hBm : 2 * mF + 4 * n ≤ B)
    (hW : B + 3 * n + 2 * mF + 2 < 2 ^ w₀) (S : State) :
    Triple w p ω (fun st => st = S ∧ S.regs 0 = n ∧ S.regs 1 = mF ∧ S.regs 2 = B ∧
        EdgesIn GF S.mem ∧ S.regs 9 < 2 ^ w₀) RootF.rootForest
      (fun o st => o = .normal ∧ RootF.RootPost n mF GF st ∧
        (∀ x, 2 ^ w₀ ≤ x → st.mem x = S.mem x) ∧ st.rmem = S.rmem ∧
        ∀ r, 18 ≤ r → st.regs r = S.regs r)
      (600 * n + 640 * mF + 60) := by
  rintro st ⟨rfl, h0, h1, h2, hE, h9⟩
  obtain ⟨N, o, st', c, he, ⟨ho, hpost⟩, hc⟩ :=
    RootF.rootForest_triple (w := w₀) (p := p) (ω := ω) hn hF hBm hW st ⟨h0, h1, h2, hE⟩
  refine ⟨N, o, st', c, exec_widen hle N _ _ _ he, ⟨ho, hpost, ?_, ?_, ?_⟩, hc⟩
  · exact (below_frame (· = 9) N _ _ _ _ _ he rootForest_below (by rintro r rfl; exact h9)).2
  · exact rmem_frame N _ _ _ _ _ he rootForest_no_rstore
  · intro r hr; exact regs_frame r N _ _ _ _ _ he (rootForest_not_writes r hr)

end RootFrame

/-! ### Address expressions -/

/-- `reg b + k · reg 20`. -/
def base (b : ℕ) : ℕ → Expr
  | 0 => .reg b
  | k + 1 => .bin .add (base b k) (.reg 20)

/-- `reg b + k · reg 20 + reg 30`. -/
def at' (b k : ℕ) : Expr := .bin .add (base b k) (.reg 30)

section Eval

variable {w : ℕ}

lemma eval_base {st : State} {n b : ℕ} (h20 : st.regs 20 = n) :
    ∀ k, st.regs b + k * n < 2 ^ w → (base b k).eval w st = some (st.regs b + k * n)
  | 0, _ => by simp [base, Expr.eval]
  | k + 1, h => by
    have hk : st.regs b + k * n < 2 ^ w := lt_of_le_of_lt (by nlinarith) h
    have e : st.regs b + k * n + n = st.regs b + (k + 1) * n := by ring
    simp only [base, Expr.eval, eval_base h20 k hk, h20, BinOp.eval, e, h, ↓reduceIte]

lemma eval_at {st : State} {n b k : ℕ} (h20 : st.regs 20 = n)
    (h : st.regs b + k * n + st.regs 30 < 2 ^ w) :
    (at' b k).eval w st = some (st.regs b + k * n + st.regs 30) := by
  have hb : st.regs b + k * n < 2 ^ w := by omega
  simp only [at', Expr.eval, eval_base h20 k hb, BinOp.eval, h, ↓reduceIte]

lemma size_base (b : ℕ) : ∀ k, (base b k).size = 2 * k + 1
  | 0 => by simp [base, Expr.size]
  | k + 1 => by simp only [base, Expr.size, size_base b k]; ring

end Eval

/-! ### Loop A: arrays to the scratch area, parent-edge weights to real memory -/

/-- If `FLG[v] = 1`: `rmem[v] := rmem[n + IDX[PE[v]]]`. -/
def condA : Stmt :=
  .cond (.bin .eq (.load (at' 24 2)) (.const 1))
    (.rstore (.reg 30) (.load (.bin .add (.reg 20) (.load (.bin .add (.reg 26) (.load (at' 24 3)))))))
    .nop

/-- Copy `PAR[v]`, `DEP[v] − DEP[0]`, `FLG[v]` to `Y + v`, `Y + n + v`, `Y + 2n + v`. -/
def restA : Stmt :=
  .seq (.assign 31 (.load (at' 24 0)))
    (.seq (.assign 32 (.bin .sub (.load (at' 24 1)) (.load (base 24 1))))
      (.seq (.assign 33 (.load (at' 24 2)))
        (.seq (.store (at' 25 0) (.reg 31))
          (.seq (.store (at' 25 1) (.reg 32))
            (.seq (.store (at' 25 2) (.reg 33))
              (.assign 30 (.bin .add (.reg 30) (.const 1))))))))

def bodyA : Stmt := .seq condA restA

def loopA : Stmt := .loop (.bin .lt (.reg 30) (.reg 20)) bodyA

section LoopA

variable (n PB Y IB : ℕ) (R M0 : ℕ → ℕ) (RM : ℕ → ℝ)

/-- Invariant of loop A: `k` vertices copied, the real weights of the first `kr` written. -/
def JA (k kr : ℕ) (st : State) : Prop :=
  st.regs 30 = k ∧ (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → st.regs r = R r) ∧
    (∀ x, x < Y ∨ Y + 3 * n ≤ x → st.mem x = M0 x) ∧
    (∀ v < k, st.mem (Y + v) = M0 (PB + v) ∧
      st.mem (Y + n + v) = M0 (PB + n + v) - M0 (PB + n) ∧
      st.mem (Y + 2 * n + v) = M0 (PB + 2 * n + v)) ∧
    (∀ v < kr, M0 (PB + 2 * n + v) = 1 → st.rmem v = RM (n + M0 (IB + M0 (PB + 3 * n + v)))) ∧
    ∀ x, n ≤ x → st.rmem x = RM x

variable {n PB Y IB R M0 RM} {w : ℕ} {p : Program} {ω : ℕ → Bool}

section Hyps

variable (hR20 : R 20 = n) (hR24 : R 24 = PB) (hR25 : R 25 = Y) (hR26 : R 26 = IB)
  (hPY : PB + 4 * n ≤ Y) (hYw : Y + 3 * n + 2 < 2 ^ w)
  (hfl : ∀ v < n, M0 (PB + 2 * n + v) = 1 →
    IB + M0 (PB + 3 * n + v) < Y ∧ n + M0 (IB + M0 (PB + 3 * n + v)) < 2 ^ w)
  (hdep : ∀ v < n, M0 (PB + n + v) - M0 (PB + n) < 2 ^ w)
include hR20 hR24 hR25 hR26 hPY hYw hfl hdep

omit hdep in
theorem condA_triple {k : ℕ} (hk : k < n) :
    Triple w p ω (JA n PB Y IB R M0 RM k k) condA
      (fun o st => o = .normal ∧ JA n PB Y IB R M0 RM k (k + 1) st) 40 := by
  refine triple_conseq (TreeDP.triple_cond_wp
    (triple_rstore _ _ (fun o st => o = .normal ∧ JA n PB Y IB R M0 RM k (k + 1) st))
    (triple_nop (fun o st => o = .normal ∧ JA n PB Y IB R M0 RM k (k + 1) st))) ?_
    (fun _ _ h => h) ?_
  · rintro st ⟨h30, hR, hm, hd, hrm, hhi⟩
    have r20 : st.regs 20 = n := by rw [hR 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR20
    have r24 : st.regs 24 = PB := by rw [hR 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR24
    have r26 : st.regs 26 = IB := by rw [hR 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR26
    have hw1 : 1 < 2 ^ w := by omega
    have hfa : (at' 24 2).eval w st = some (PB + 2 * n + k) := by
      rw [eval_at r20 (by rw [r24, h30]; omega), r24, h30]
    have hmf : st.mem (PB + 2 * n + k) = M0 (PB + 2 * n + k) := hm _ (Or.inl (by omega))
    refine ⟨if M0 (PB + 2 * n + k) = 1 then 1 else 0, ?_, fun hne => ?_, fun h0 => ?_⟩
    · have : (if M0 (PB + 2 * n + k) = 1 then 1 else 0) < 2 ^ w := by split_ifs <;> omega
      simp only [Expr.eval, hfa, Option.map_some, hmf, hw1, ↓reduceIte, BinOp.eval, this]
    · have hf1 : M0 (PB + 2 * n + k) = 1 := by by_contra h; simp [h] at hne
      obtain ⟨hb1, hb2⟩ := hfl k hk hf1
      have hpa : (at' 24 3).eval w st = some (PB + 3 * n + k) := by
        rw [eval_at r20 (by rw [r24, h30]; omega), r24, h30]
      have hmp : st.mem (PB + 3 * n + k) = M0 (PB + 3 * n + k) := hm _ (Or.inl (by omega))
      have hmi : st.mem (IB + M0 (PB + 3 * n + k)) = M0 (IB + M0 (PB + 3 * n + k)) :=
        hm _ (Or.inl hb1)
      refine ⟨k, RM (n + M0 (IB + M0 (PB + 3 * n + k))), by simp [Expr.eval, h30], ?_, rfl, ?_⟩
      · have hb1' : IB + M0 (PB + 3 * n + k) < 2 ^ w := by omega
        simp only [RExpr.eval, Expr.eval, hpa, Option.map_some, hmp, r26, BinOp.eval, hb1',
          ↓reduceIte, hmi, r20, hb2]
        rw [hhi _ (by omega)]
      · refine ⟨h30, hR, hm, hd, fun v hv hv1 => ?_, fun x hx => ?_⟩
        · by_cases hvk : v = k
          · subst hvk; simp
          · simp only [Function.update_of_ne hvk]; exact hrm v (by omega) hv1
        · have : x ≠ k := by omega
          simp only [Function.update_of_ne this]; exact hhi x hx
    · have hf1 : M0 (PB + 2 * n + k) ≠ 1 := by intro h; simp [h] at h0
      refine ⟨rfl, h30, hR, hm, hd, fun v hv hv1 => ?_, hhi⟩
      by_cases hvk : v = k
      · subst hvk; exact absurd hv1 hf1
      · exact hrm v (by omega) hv1
  · simp [Expr.size, RExpr.size, at', size_base]

omit hfl in
theorem restA_triple {k : ℕ} (hk : k < n) :
    Triple w p ω (JA n PB Y IB R M0 RM k (k + 1)) restA
      (fun o st => o = .normal ∧ JA n PB Y IB R M0 RM (k + 1) (k + 1) st) 80 := by
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 31) (e := .load (at' 24 0))
    (TreeDP.triple_seq_assign (r := 32) (e := .bin .sub (.load (at' 24 1)) (.load (base 24 1)))
      (TreeDP.triple_seq_assign (r := 33) (e := .load (at' 24 2))
        (TreeDP.triple_seq_store (a := at' 25 0) (e := .reg 31)
          (TreeDP.triple_seq_store (a := at' 25 1) (e := .reg 32)
            (TreeDP.triple_seq_store (a := at' 25 2) (e := .reg 33)
              (triple_assign 30 (.bin .add (.reg 30) (.const 1))
                (fun o st => o = .normal ∧ JA n PB Y IB R M0 RM (k + 1) (k + 1) st)))))))
  refine triple_conseq hb ?_ (fun _ _ h => h) ?_
  · rintro st ⟨h30, hR, hm, hd, hrm, hhi⟩
    have r20 : st.regs 20 = n := by rw [hR 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR20
    have r24 : st.regs 24 = PB := by rw [hR 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR24
    have r25 : st.regs 25 = Y := by rw [hR 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR25
    have hw1 : 1 < 2 ^ w := by omega
    have mA : st.mem (PB + k) = M0 (PB + k) := hm _ (Or.inl (by omega))
    have mD : st.mem (PB + n + k) = M0 (PB + n + k) := hm _ (Or.inl (by omega))
    have mD0 : st.mem (PB + n) = M0 (PB + n) := hm _ (Or.inl (by omega))
    have mF : st.mem (PB + 2 * n + k) = M0 (PB + 2 * n + k) := hm _ (Or.inl (by omega))
    have b1 : PB + k < 2 ^ w := by omega
    have b2 : PB + n + k < 2 ^ w := by omega
    have b3 : PB + n < 2 ^ w := by omega
    have b4 : PB + 2 * n + k < 2 ^ w := by omega
    have b5 : PB + 2 * n < 2 ^ w := by omega
    have b6 : Y + k < 2 ^ w := by omega
    have b7 : Y + n + k < 2 ^ w := by omega
    have b8 : Y + n < 2 ^ w := by omega
    have b9 : Y + 2 * n + k < 2 ^ w := by omega
    have b10 : Y + 2 * n < 2 ^ w := by omega
    have b11 : k + 1 < 2 ^ w := by omega
    have bd := hdep k hk
    refine ⟨M0 (PB + k), ?_, M0 (PB + n + k) - M0 (PB + n), ?_, M0 (PB + 2 * n + k), ?_,
      Y + k, M0 (PB + k), ?_, ?_, Y + n + k, M0 (PB + n + k) - M0 (PB + n), ?_, ?_,
      Y + 2 * n + k, M0 (PB + 2 * n + k), ?_, ?_, k + 1, ?_, rfl, ?_⟩
    · simp [Expr.eval, eval_at (n := n), r20, r24, h30, b1, mA]
    · simp [Expr.eval, eval_at (n := n), eval_base (n := n), BinOp.eval,
        r20, r24, h30, b2, b3, mD, mD0, bd]
    · simp [Expr.eval, eval_at (n := n), r20, r24, h30, b4, mF]
    · simp [eval_at (n := n), r20, r25, h30, b6]
    · simp [Expr.eval]
    · simp [eval_at (n := n), r20, r25, h30, b7]
    · simp [Expr.eval]
    · simp [eval_at (n := n), r20, r25, h30, b9]
    · simp [Expr.eval]
    · simp [Expr.eval, BinOp.eval, h30, b11, hw1]
    · refine ⟨by simp, fun r h1 h2 h3 h4 => ?_, fun x hx => ?_, fun v hv => ?_, ?_, ?_⟩
      · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
          Function.update_of_ne h4, hR r h1 h2 h3 h4]
      · have e1 : x ≠ Y + k := by omega
        have e2 : x ≠ Y + n + k := by omega
        have e3 : x ≠ Y + 2 * n + k := by omega
        simp [Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3,
          hm x hx]
      · by_cases hvk : v = k
        · subst hvk
          have e1 : Y + v ≠ Y + n + v := by omega
          have e2 : Y + v ≠ Y + 2 * n + v := by omega
          have e3 : Y + n + v ≠ Y + 2 * n + v := by omega
          simp [Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3]
        · have hv' : v < k := by omega
          obtain ⟨d1, d2, d3⟩ := hd v hv'
          have e1 : Y + v ≠ Y + k := by omega
          have e2 : Y + v ≠ Y + n + k := by omega
          have e3 : Y + v ≠ Y + 2 * n + k := by omega
          have e4 : Y + n + v ≠ Y + k := by omega
          have e5 : Y + n + v ≠ Y + n + k := by omega
          have e6 : Y + n + v ≠ Y + 2 * n + k := by omega
          have e7 : Y + 2 * n + v ≠ Y + k := by omega
          have e8 : Y + 2 * n + v ≠ Y + n + k := by omega
          have e9 : Y + 2 * n + v ≠ Y + 2 * n + k := by omega
          simp [Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3,
            Function.update_of_ne e4, Function.update_of_ne e5, Function.update_of_ne e6,
            Function.update_of_ne e7, Function.update_of_ne e8, Function.update_of_ne e9, d1, d2, d3]
      · simpa using hrm
      · simpa using hhi
  · simp [Expr.size, at', size_base]

/-- **Loop A.** -/
theorem loopA_triple (hn1 : 1 < 2 ^ w) :
    Triple w p ω (JA n PB Y IB R M0 RM 0 0) loopA
      (fun o st => o = .normal ∧ JA n PB Y IB R M0 RM n n st) (n * 125 + 4) := by
  have h := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := fun j => JA n PB Y IB R M0 RM j j)
    (r := 30) (rb := 20) (N := n) (b := 121) (body := bodyA) hn1
    (fun j st hJ => ⟨hJ.1, by
      rw [hJ.2.1 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR20⟩)
    (fun j hj => triple_seq
      (condA_triple hR20 hR24 hR25 hR26 hPY hYw hfl hj)
      (restA_triple hR20 hR24 hR25 hR26 hPY hYw hdep hj))
  exact triple_cost_mono h (by omega)

end Hyps

end LoopA

/-! ### Loop B: the scratch area into `LightFilter`'s layout -/

def bodyB : Stmt :=
  .seq (.assign 31 (.load (at' 25 0)))
    (.seq (.assign 32 (.load (at' 25 1)))
      (.seq (.assign 33 (.load (at' 25 2)))
        (.seq (.store (at' 20 0) (.reg 31))
          (.seq (.store (at' 20 1) (.reg 32))
            (.seq (.store (at' 20 2) (.reg 33))
              (.assign 30 (.bin .add (.reg 30) (.const 1))))))))

def loopB : Stmt := .loop (.bin .lt (.reg 30) (.reg 20)) bodyB

section LoopB

variable (n Y : ℕ) (R M1 : ℕ → ℕ) (RM1 : ℕ → ℝ)

/-- Invariant of loop B: `k` vertices copied. -/
def JB (k : ℕ) (st : State) : Prop :=
  st.regs 30 = k ∧ (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → st.regs r = R r) ∧
    (∀ x, x < n ∨ 4 * n ≤ x → st.mem x = M1 x) ∧
    (∀ v < k, st.mem (n + v) = M1 (Y + v) ∧ st.mem (n + n + v) = M1 (Y + n + v) ∧
      st.mem (n + 2 * n + v) = M1 (Y + 2 * n + v)) ∧
    st.rmem = RM1

variable {n Y R M1 RM1} {w : ℕ} {p : Program} {ω : ℕ → Bool}

section Hyps

variable (hR20 : R 20 = n) (hR25 : R 25 = Y) (hNY : 4 * n ≤ Y) (hYw : Y + 3 * n + 2 < 2 ^ w)
include hR20 hR25 hNY hYw

theorem bodyB_triple {k : ℕ} (hk : k < n) :
    Triple w p ω (JB n Y R M1 RM1 k) bodyB
      (fun o st => o = .normal ∧ JB n Y R M1 RM1 (k + 1) st) 80 := by
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 31) (e := .load (at' 25 0))
    (TreeDP.triple_seq_assign (r := 32) (e := .load (at' 25 1))
      (TreeDP.triple_seq_assign (r := 33) (e := .load (at' 25 2))
        (TreeDP.triple_seq_store (a := at' 20 0) (e := .reg 31)
          (TreeDP.triple_seq_store (a := at' 20 1) (e := .reg 32)
            (TreeDP.triple_seq_store (a := at' 20 2) (e := .reg 33)
              (triple_assign 30 (.bin .add (.reg 30) (.const 1))
                (fun o st => o = .normal ∧ JB n Y R M1 RM1 (k + 1) st)))))))
  refine triple_conseq hb ?_ (fun _ _ h => h) ?_
  · rintro st ⟨h30, hR, hm, hd, hrm⟩
    have r20 : st.regs 20 = n := by rw [hR 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR20
    have r25 : st.regs 25 = Y := by rw [hR 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR25
    have hw1 : 1 < 2 ^ w := by omega
    have m1 : st.mem (Y + k) = M1 (Y + k) := hm _ (Or.inr (by omega))
    have m2 : st.mem (Y + n + k) = M1 (Y + n + k) := hm _ (Or.inr (by omega))
    have m3 : st.mem (Y + 2 * n + k) = M1 (Y + 2 * n + k) := hm _ (Or.inr (by omega))
    have b1 : Y + k < 2 ^ w := by omega
    have b2 : Y + n + k < 2 ^ w := by omega
    have b3 : Y + 2 * n + k < 2 ^ w := by omega
    have b4 : n + k < 2 ^ w := by omega
    have b5 : n + n + k < 2 ^ w := by omega
    have b6 : n + 2 * n + k < 2 ^ w := by omega
    have b11 : k + 1 < 2 ^ w := by omega
    refine ⟨M1 (Y + k), ?_, M1 (Y + n + k), ?_, M1 (Y + 2 * n + k), ?_,
      n + k, M1 (Y + k), ?_, ?_, n + n + k, M1 (Y + n + k), ?_, ?_,
      n + 2 * n + k, M1 (Y + 2 * n + k), ?_, ?_, k + 1, ?_, rfl, ?_⟩
    · simp [Expr.eval, eval_at (n := n), r20, r25, h30, b1, m1]
    · simp [Expr.eval, eval_at (n := n), r20, r25, h30, b2, m2]
    · simp [Expr.eval, eval_at (n := n), r20, r25, h30, b3, m3]
    · simp [eval_at (n := n), r20, h30, b4]
    · simp [Expr.eval]
    · simp [eval_at (n := n), r20, h30, b5]
    · simp [Expr.eval]
    · simp [eval_at (n := n), r20, h30, b6]
    · simp [Expr.eval]
    · simp [Expr.eval, BinOp.eval, h30, b11, hw1]
    · refine ⟨by simp, fun r h1 h2 h3 h4 => ?_, fun x hx => ?_, fun v hv => ?_, by simpa using hrm⟩
      · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
          Function.update_of_ne h4, hR r h1 h2 h3 h4]
      · have e1 : x ≠ n + k := by omega
        have e2 : x ≠ n + n + k := by omega
        have e3 : x ≠ n + 2 * n + k := by omega
        simp [Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3,
          hm x hx]
      · by_cases hvk : v = k
        · subst hvk
          have e1 : n + v ≠ n + n + v := by omega
          have e2 : n + v ≠ n + 2 * n + v := by omega
          have e3 : n + n + v ≠ n + 2 * n + v := by omega
          simp [Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3]
        · have hv' : v < k := by omega
          obtain ⟨d1, d2, d3⟩ := hd v hv'
          have e1 : n + v ≠ n + k := by omega
          have e2 : n + v ≠ n + n + k := by omega
          have e3 : n + v ≠ n + 2 * n + k := by omega
          have e4 : n + n + v ≠ n + k := by omega
          have e5 : n + n + v ≠ n + n + k := by omega
          have e6 : n + n + v ≠ n + 2 * n + k := by omega
          have e7 : n + 2 * n + v ≠ n + k := by omega
          have e8 : n + 2 * n + v ≠ n + n + k := by omega
          have e9 : n + 2 * n + v ≠ n + 2 * n + k := by omega
          simp [Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3,
            Function.update_of_ne e4, Function.update_of_ne e5, Function.update_of_ne e6,
            Function.update_of_ne e7, Function.update_of_ne e8, Function.update_of_ne e9, d1, d2, d3]
  · simp [Expr.size, at', size_base]

/-- **Loop B.** -/
theorem loopB_triple (hn1 : 1 < 2 ^ w) :
    Triple w p ω (JB n Y R M1 RM1 0) loopB
      (fun o st => o = .normal ∧ JB n Y R M1 RM1 n st) (n * 84 + 4) :=
  Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := JB n Y R M1 RM1)
    (r := 30) (rb := 20) (N := n) (b := 80) (body := bodyB) hn1
    (fun j st hJ => ⟨hJ.1, by
      rw [hJ.2.1 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR20⟩)
    (fun j hj => bodyB_triple hR20 hR25 hNY hYw hj)

end Hyps

end LoopB

/-! ### From the filter's answer bits to `lightFor` -/

section Bits

variable {n m mF : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}

/-- The answer bit of the light filter for edge `i`, with the forest given through `ι ∘ pe` and
weights `W` that agree with the parent-edge weights on flagged vertices, is `[i ∈ lightFor]`. -/
lemma light_bit {pe : Fin n → Fin mF} {ι : Fin mF → Fin m} {RL : Fin n → Bool} {W : Fin n → ℝ}
    (wt : Fin m → ℝ)
    (hpe : Light.ParentEdges T G (fun v => ι (pe v)) (fun v => RL v = true))
    (hF : Light.forestOf T (fun v => ι (pe v)) (fun v => RL v = true) = univ.image ι)
    (hW : ∀ v, RL v = true → W v = wt (ι (pe v))) (i : Fin m) :
    Light.ind (∃ g ∈ T.pathEdges (G.ends i).1 (G.ends i).2, Light.Bad RL W (wt i) g) =
      Light.ind (i ∈ lightFor G (univ.image ι) univ wt) := by
  unfold Light.ind
  congr 1
  apply propext
  rw [← hF, Light.light_iff hpe univ wt i]
  simp only [mem_univ, true_and]
  refine exists_congr fun g => and_congr_right fun _ => ?_
  unfold Light.Bad
  cases h : RL g
  · simp
  · simp [hW g h]

/-- The flagged parent edges of the rooted forest, mapped into `G` by `ι`, are the forest
`image ι univ` of `G`. -/
lemma forest_in_G {GF : Multigraph (Fin n) (Fin mF)} {ι : Fin mF → Fin m}
    (hι : ∀ j, G.ends (ι j) = GF.ends j) {pe : Fin n → Fin mF} {R : Fin n → Prop}
    (hpe : Light.ParentEdges T GF pe R) (hF : Light.forestOf T pe R = univ) :
    Light.ParentEdges T G (fun v => ι (pe v)) R ∧
      Light.forestOf T (fun v => ι (pe v)) R = univ.image ι := by
  refine ⟨fun v hv hR => by rw [hι]; exact hpe v hv hR, ?_⟩
  rw [← hF]
  unfold Light.forestOf
  rw [Finset.image_image]
  rfl

end Bits

/-! ### The whole program -/

/-- Set the light filter's registers and run it. -/
def lightPart : Stmt :=
  .seq (.assign 0 (.const 0))
    (.seq (.assign 1 (.reg 20))
      (.seq (.assign 4 (.reg 22))
        (.seq (.assign 5 (.reg 23))
          (.seq (.assign 6 (.reg 27))
            (.seq (.assign 7 (.reg 21)) Light.lightLoop)))))

/-- **The KKT verification pipeline.** -/
def kktVerify : Stmt :=
  .seq (.assign 9 (.const 0))
    (.seq RootF.rootForest
      (.seq (.assign 30 (.const 0))
        (.seq loopA
          (.seq (.assign 30 (.const 0))
            (.seq loopB lightPart)))))

/-- The input layout: registers `0, 1, 2 = n, m_F, B` (for the rooting) and the parameter
registers `20, …, 27 = n, m, Z, Z + m, 2m_F, Z + 3m + m_F, Z + 3m, Z + 2m`; the forest's edge array
at `0, …, 2m_F − 1`; the ends of `G`'s edges at `Z + i`, `Z + m + i`; the table `ι` at
`Z + 3m + j`; the weights of `G`'s edges at real addresses `n + i`. -/
def KIn (n m mF B Z : ℕ) (G : Multigraph (Fin n) (Fin m)) (GF : Multigraph (Fin n) (Fin mF))
    (ι : Fin mF → Fin m) (wt : Fin m → ℝ) (st : State) : Prop :=
  st.regs 0 = n ∧ st.regs 1 = mF ∧ st.regs 2 = B ∧
    st.regs 20 = n ∧ st.regs 21 = m ∧ st.regs 22 = Z ∧ st.regs 23 = Z + m ∧
    st.regs 24 = 2 * mF ∧ st.regs 25 = Z + 3 * m + mF ∧ st.regs 26 = Z + 3 * m ∧
    st.regs 27 = Z + 2 * m ∧ EdgesIn GF st.mem ∧
    (∀ i : Fin m, st.mem (Z + i) = (G.ends i).1 ∧ st.mem (Z + m + i) = (G.ends i).2) ∧
    (∀ j : Fin mF, st.mem (Z + 3 * m + j) = ι j) ∧
    ∀ i : Fin m, st.rmem (n + i) = wt i

section Main

variable {w₀ w n m mF B Z : ℕ} {p : Program} {ω : ℕ → Bool} {G : Multigraph (Fin n) (Fin m)}
  {GF : Multigraph (Fin n) (Fin mF)} {ι : Fin mF → Fin m}

/-- **The KKT verification pipeline (correctness and cost).** Let `GF` be a forest on `Fin n`
(`0 < n`, `0 < m_F` edges) whose edge `j` is the edge `ι j` of `G` (same ends), with the input
layout `KIn`, `2m_F + 4n ≤ B`, `B + 3n + 2m_F + 2 < 2^{w₀}`, `w₀ ≤ w`, `2^{w₀} ≤ Z` and
`Z + 3m + m_F + 3n + 2 < 2^w`. Then `kktVerify` halts normally and writes, for every edge `i` of
`G`, the bit `[i ∈ lightFor G (image ι univ) univ wt]` at word address `Z + 2m + i`, at cost
`≤ 809 n + 640 m_F + m (118 n + 72) + 130`. -/
theorem kktVerify_triple (wt : Fin m → ℝ) (hle : w₀ ≤ w) (hn : 0 < n) (hmF : 0 < mF)
    (hF : GF.IsForest univ) (hι : ∀ j, G.ends (ι j) = GF.ends j) (hBm : 2 * mF + 4 * n ≤ B)
    (hW0 : B + 3 * n + 2 * mF + 2 < 2 ^ w₀) (hZ : 2 ^ w₀ ≤ Z)
    (hZw : Z + 3 * m + mF + 3 * n + 2 < 2 ^ w) :
    Triple w p ω (KIn n m mF B Z G GF ι wt) kktVerify
      (fun o st => o = .normal ∧ ∀ i : Fin m,
        st.mem (Z + 2 * m + i) = Light.ind (i ∈ lightFor G (univ.image ι) univ wt))
      (809 * n + 640 * mF + m * (118 * n + 72) + 130) := by
  classical
  have h2w : 0 < 2 ^ w := by positivity
  have hn1 : 1 < 2 ^ w := by omega
  set Y := Z + 3 * m + mF with hY
  set Q : Outcome → State → Prop := fun o st => o = .normal ∧ ∀ i : Fin m,
    st.mem (Z + 2 * m + i) = Light.ind (i ∈ lightFor G (univ.image ι) univ wt) with hQ
  refine Boruvka.lift fun st0 hin => ?_
  obtain ⟨h0, h1, h2, h20, h21, h22, h23, h24, h25, h26, h27, hE, hq, hidx, hwt⟩ := hin
  set S0 : State := { st0 with regs := Function.update st0.regs 9 0 } with hS0
  have t1 : Triple w p ω (· = st0) (.assign 9 (.const 0)) (fun o x => o = .normal ∧ x = S0) 2 :=
    CCLin.T_assign (by simp [Expr.eval, h2w])
  have t2 := rootForest_frame (p := p) (ω := ω) hle hn hF hBm hW0 S0
  have t2' : Triple w p ω (· = S0) RootF.rootForest
      (fun o st => o = .normal ∧ RootF.RootPost n mF GF st ∧
        (∀ x, 2 ^ w₀ ≤ x → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        ∀ r, 18 ≤ r → st.regs r = S0.regs r) (600 * n + 640 * mF + 60) :=
    triple_conseq t2 (fun st hst => ⟨hst, by simp [hS0, h0], by simp [hS0, h1], by simp [hS0, h2],
      by simpa [hS0] using hE, by simp [hS0]⟩) (fun _ _ h => h) le_rfl
  -- everything after the rooting
  have hrest2 : Triple w p ω (fun st => RootF.RootPost n mF GF st ∧
        (∀ x, 2 ^ w₀ ≤ x → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        ∀ r, 18 ≤ r → st.regs r = S0.regs r)
      (.seq (.assign 30 (.const 0)) (.seq loopA (.seq (.assign 30 (.const 0)) (.seq loopB lightPart))))
      Q (209 * n + m * (118 * n + 72) + 60) := by
    refine Boruvka.lift fun S1 ⟨hRP, hhi, hrm, hrg⟩ => ?_
    obtain ⟨-, T, hroot, hpd, hedge, huniq⟩ := hRP
    have hrootF : T.root = ⟨0, hn⟩ := Fin.ext hroot
    have g : ∀ r, 18 ≤ r → r ≠ 9 → S1.regs r = st0.regs r := fun r hr h9 => by
      rw [hrg r hr]; simp [hS0, Function.update_of_ne h9]
    have mhi : ∀ x, 2 ^ w₀ ≤ x → S1.mem x = st0.mem x := fun x hx => by
      rw [hhi x hx]
    have rS1 : S1.rmem = st0.rmem := by rw [hrm]
    set S2 : State := { S1 with regs := Function.update S1.regs 30 0 } with hS2
    have t3 : Triple w p ω (· = S1) (.assign 30 (.const 0)) (fun o x => o = .normal ∧ x = S2) 2 :=
      CCLin.T_assign (by simp [Expr.eval, h2w])
    have hR20 : S1.regs 20 = n := by rw [g 20 (by norm_num) (by norm_num)]; exact h20
    have hR24 : S1.regs 24 = 2 * mF := by rw [g 24 (by norm_num) (by norm_num)]; exact h24
    have hR25 : S1.regs 25 = Y := by rw [g 25 (by norm_num) (by norm_num)]; exact h25
    have hR26 : S1.regs 26 = Z + 3 * m := by rw [g 26 (by norm_num) (by norm_num)]; exact h26
    have hPY : 2 * mF + 4 * n ≤ Y := by omega
    have hYw : Y + 3 * n + 2 < 2 ^ w := by omega
    have hfl : ∀ v < n, S1.mem (2 * mF + 2 * n + v) = 1 →
        Z + 3 * m + S1.mem (2 * mF + 3 * n + v) < Y ∧
          n + S1.mem (Z + 3 * m + S1.mem (2 * mF + 3 * n + v)) < 2 ^ w := by
      intro v hv hf
      have e1 : 2 * mF + 2 * n + v = 2 * mF + n + n + (⟨v, hv⟩ : Fin n) := by simp; ring
      have e2 : 2 * mF + 3 * n + v = 2 * mF + n + n + n + (⟨v, hv⟩ : Fin n) := by simp; ring
      rw [e1] at hf
      obtain ⟨-, hpm, -⟩ := hedge ⟨v, hv⟩ hf
      rw [e2]
      refine ⟨by omega, ?_⟩
      rw [mhi _ (by omega), (hidx ⟨_, hpm⟩)]
      have := (ι ⟨_, hpm⟩).2
      omega
    have hdep : ∀ v < n, S1.mem (2 * mF + n + v) - S1.mem (2 * mF + n) < 2 ^ w := by
      intro v hv
      have a1 := (hpd ⟨v, hv⟩).2.1
      have a0 := (hpd ⟨0, hn⟩).2.1
      simp only [add_zero] at a0
      rw [a1, a0, ← hrootF]
      have := LCA.rd_lt_card T ⟨v, hv⟩
      simp only [Fintype.card_fin] at this
      omega
    have tA := loopA_triple (w := w) (p := p) (ω := ω) (R := S1.regs) (M0 := S1.mem)
      (RM := S1.rmem) hR20 hR24 hR25 hR26 hPY hYw hfl hdep hn1
    have hJA0 : JA n (2 * mF) Y (Z + 3 * m) S1.regs S1.mem S1.rmem 0 0 S2 :=
      ⟨by simp [hS2], fun r h1 _ _ _ => by simp [hS2, Function.update_of_ne h1],
        fun x _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero _),
        fun v hv => absurd hv (Nat.not_lt_zero _), fun x _ => rfl⟩
    -- after loop A
    have hrest3 : Triple w p ω (JA n (2 * mF) Y (Z + 3 * m) S1.regs S1.mem S1.rmem n n)
        (.seq (.assign 30 (.const 0)) (.seq loopB lightPart)) Q
        (84 * n + m * (118 * n + 72) + 40) := by
      refine Boruvka.lift fun S3 hJ3 => ?_
      obtain ⟨-, hRA, hmA, hdA, hrmA, hhiA⟩ := hJ3
      set S4 : State := { S3 with regs := Function.update S3.regs 30 0 } with hS4
      have t5 : Triple w p ω (· = S3) (.assign 30 (.const 0)) (fun o x => o = .normal ∧ x = S4)
          2 := CCLin.T_assign (by simp [Expr.eval, h2w])
      have gA : ∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → 18 ≤ r → r ≠ 9 →
          S3.regs r = st0.regs r := fun r a b c d e f => by rw [hRA r a b c d]; exact g r e f
      have hR20B : S3.regs 20 = n := by
        rw [gA 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)]; exact h20
      have hR25B : S3.regs 25 = Y := by
        rw [gA 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)]; exact h25
      have tB := loopB_triple (w := w) (p := p) (ω := ω) (R := S3.regs) (M1 := S3.mem)
        (RM1 := S3.rmem) hR20B hR25B (by omega) hYw hn1
      have hJB0 : JB n Y S3.regs S3.mem S3.rmem 0 S4 :=
        ⟨by simp [hS4], fun r h1 _ _ _ => by simp [hS4, Function.update_of_ne h1],
          fun x _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero _), rfl⟩
      have hrest5 : Triple w p ω (JB n Y S3.regs S3.mem S3.rmem n) lightPart Q
          (m * (118 * n + 72) + 22) := by
        refine Boruvka.lift fun S5 hJ5 => ?_
        obtain ⟨-, hRB, hmB, hdB, hrmB⟩ := hJ5
        -- the forest in `G`
        obtain ⟨pe, hpe, hfo, hpeq⟩ := RootF.forestOf_univ hmF T
          (fun v : Fin n => S1.mem (2 * mF + n + n + v))
          (fun v : Fin n => S1.mem (2 * mF + n + n + n + v))
          hedge huniq
        let RL : Fin n → Bool := fun v => decide (S1.mem (2 * mF + n + n + v) = 1)
        have hRL : (fun v : Fin n => RL v = true) =
            (fun v : Fin n => S1.mem (2 * mF + n + n + v) = 1) := by
          funext v; simp [RL]
        obtain ⟨hpeG, hfoG⟩ := forest_in_G hι hpe hfo
        rw [← hRL] at hpeG hfoG
        let W : Fin n → ℝ := fun v => S5.rmem v
        let U : ℕ → Fin n := fun i => if h : i < m then (G.ends ⟨i, h⟩).1 else T.root
        let V : ℕ → Fin n := fun i => if h : i < m then (G.ends ⟨i, h⟩).2 else T.root
        let WQ : ℕ → ℝ := fun i => if h : i < m then wt ⟨i, h⟩ else 0
        -- memory of `S5` in terms of `S1`
        have mem5lo : ∀ x, 4 * n ≤ x → x < Y → S5.mem x = S1.mem x := fun x h1 h2 => by
          rw [hmB x (Or.inr h1), hmA x (Or.inl h2)]
        have mem5Z : ∀ x, Z ≤ x → x < Y → S5.mem x = st0.mem x := fun x h1 h2 => by
          rw [mem5lo x (by omega) h2, mhi x (by omega)]
        have rmem5 : ∀ x, n ≤ x → S5.rmem x = st0.rmem x := fun x hx => by
          rw [hrmB, hhiA x hx, rS1]
        have hW : ∀ v, RL v = true → W v = wt (ι (pe v)) := by
          intro v hv
          have hv1 : S1.mem (2 * mF + n + n + v) = 1 := by simpa [RL] using hv
          have hv1' : S1.mem (2 * mF + 2 * n + v) = 1 := by
            rw [show 2 * mF + 2 * n + v = 2 * mF + n + n + v by ring]; exact hv1
          show S5.rmem v = _
          rw [hrmB, hrmA v v.2 hv1', rS1]
          have hp := hpeq v hv1
          have e3 : 2 * mF + 3 * n + v = 2 * mF + n + n + n + v := by ring
          rw [e3, ← hp, mhi _ (by omega), hidx (pe v), hwt]
        have hl := Light.lightLoop_triple' (w := w) (p := p) (ω := ω) (T := T) (RL := RL) (W := W)
          (by omega) (AU := Z) (AV := Z + m) (AO := Z + 2 * m) (q := m) (by omega) (by omega)
          (by omega) (by omega) U V WQ
        have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 0) (e := .const 0)
          (TreeDP.triple_seq_assign (r := 1) (e := .reg 20)
            (TreeDP.triple_seq_assign (r := 4) (e := .reg 22)
              (TreeDP.triple_seq_assign (r := 5) (e := .reg 23)
                (TreeDP.triple_seq_assign (r := 6) (e := .reg 27)
                  (TreeDP.triple_seq_assign (r := 7) (e := .reg 21) hl)))))
        refine triple_conseq hb ?_ ?_ ?_
        · rintro st rfl
          have gB : ∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → 18 ≤ r → r ≠ 9 →
              st.regs r = st0.regs r := fun r a b c d e f => by rw [hRB r a b c d]; exact gA r a b c d e f
          have r20 := gB 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          have r21 := gB 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          have r22 := gB 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          have r23 := gB 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          have r27 := gB 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
          refine ⟨0, by simp [Expr.eval, h2w], n, by simp [Expr.eval, r20, h20],
            Z, by simp [Expr.eval, r22, h22], Z + m, by simp [Expr.eval, r23, h23],
            Z + 2 * m, by simp [Expr.eval, r27, h27], m, by simp [Expr.eval, r21, h21], ?_⟩
          refine ⟨⟨by simp, fun v => ?_, fun v => ?_⟩, ⟨fun v => ?_, fun v => rfl⟩, by simp,
            by simp, by simp, by simp, by simp, fun i hi => ?_, fun i hi => ?_⟩
          · show st.mem (n + v) = T.parent v
            rw [(hdB v v.2).1, (hdA v v.2).1]
            exact (hpd v).1
          · show st.mem (n + n + v) + T.depth T.root = T.depth v
            rw [(hdB v v.2).2.1, (hdA v v.2).2.1, (hpd v).2.1]
            have a0 := (hpd ⟨0, hn⟩).2.1
            simp only [add_zero] at a0
            rw [a0, ← hrootF]
            have := LCA.depth_root_le T v
            omega
          · show st.mem (n + n + n + v) = if RL v then 1 else 0
            rw [show n + n + n + (v : ℕ) = n + 2 * n + v by ring, (hdB v v.2).2.2,
              (hdA v v.2).2.2, show 2 * mF + 2 * n + (v : ℕ) = 2 * mF + n + n + v by ring]
            rcases (hpd v).2.2 with h | h <;> simp [RL, h]
          · have hi' : Z + i < Y := by omega
            have hi'' : Z + m + i < Y := by omega
            show st.mem (Z + i) = U i ∧ st.mem (Z + m + i) = V i
            rw [mem5Z _ (by omega) hi', mem5Z _ (by omega) hi'']
            simp [U, V, hi, (hq ⟨i, hi⟩).1, (hq ⟨i, hi⟩).2]
          · show st.rmem (n + i) = WQ i
            rw [rmem5 _ (by omega)]
            simp [WQ, hi, hwt ⟨i, hi⟩]
        · rintro o st ⟨ho, -, -, hout⟩
          refine ⟨ho, fun i => ?_⟩
          rw [hout i i.2]
          have hU : U i = (G.ends i).1 := by simp [U]
          have hV : V i = (G.ends i).2 := by simp [V]
          have hWQ : WQ i = wt i := by simp [WQ]
          rw [hU, hV, hWQ]
          exact light_bit wt hpeG hfoG hW i
        · simp [Expr.size]; ring_nf; omega
      refine triple_cost_mono (CCLin.T_seq t5 (triple_seq
        (triple_conseq tB (fun st hst => hst ▸ hJB0) (fun _ _ h => h) le_rfl) hrest5)) ?_
      ring_nf; omega
    refine triple_cost_mono (CCLin.T_seq t3 (triple_seq
      (triple_conseq tA (fun st hst => hst ▸ hJA0) (fun _ _ h => h) le_rfl) hrest3)) ?_
    ring_nf; omega
  refine triple_cost_mono (CCLin.T_seq t1 (triple_seq t2' hrest2)) ?_
  ring_nf; omega

end Main

end ExactMinCut.Model.Programs.KKTV

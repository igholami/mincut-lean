import Mathlib
import ExactMinCut.Section05.Algorithm1Full
import ExactMinCut.Model.Programs.OfflineLCA
import ExactMinCut.Model.Programs.TopoOrder
import ExactMinCut.Model.Programs.TreeDP
import ExactMinCut.Model.Programs.KKTVerify
import ExactMinCut.Model.Programs.Frames
import ExactMinCut.Section06.ScaleChain

/-!
# Algorithm 1's preparation in `O((n + m) log n)` (depths and one-respecting values)

Paper reference: §5.1 ("All values `A(e)` can be computed in linear time. Root `T`. … For each
original edge, add its capacity at both endpoints and subtract twice its capacity at their least
common ancestor. A postorder sum gives the capacity of each one-respecting cut") and Algorithm 1,
step 1.

`Alg1Full.prep` computes the depths by climbing from every vertex towards every vertex
(`O(n³)`) and the one-respecting values `A(v) = c(δ(sub v))` by testing every (vertex, edge) pair
with two climbs (`O(n²m)`). This file replaces both phases by the paper's construction:

1. `TopoOrder.topoProg`: a topological order of `T` (linear);
2. `TreeDP.fwdLoop`: the depths (linear);
3. `OffLCA.offLCA`: `lca(u_a, v_a)` for every edge (binary lifting, `O((n + m) log n)`);
4. one pass over the edges: `+c(a)` at both ends, `−2c(a)` at the least common ancestor (linear);
5. `TreeDP.revLoop`: subtree sums (linear), which are the values `A(v)` (`subtree_val`).

**The fast preparation `prepF`** is `prep` with phases 2–3 replaced by this block (`midF`); the
other phases (`setRegs`, `initLoop`, `muLoop`, `coinLoop`, `finRegs`) are `prep`'s.
`prepF_triple` has exactly `prep_triple`'s pre- and postcondition (`PIn`, `PostP`), so it is a
drop-in replacement, at cost `≤ prepFCost n m Lg = O((n + m) Lg)` for any `Lg` with `n ≤ 2^Lg`
(e.g. `Lg = ⌊log₂ n⌋ + 1`). `midF_run` is the block's own run statement.

`alg1FullF = prepF; Alg1.alg1`: `alg1FullF_correct` and `alg1FullF_theorem_5_1` are
`Alg1Full.alg1Full_correct` / `alg1Full_theorem_5_1` with `prepFCost` in place of `prepCost`.

**Layout.** The reused tree programs use absolute addresses (`0 … 3n` and the lifting table above).
They are run at a smaller word size `w₀` and widened (`KKTVerify.exec_widen`); at word size `w₀`
they cannot store at addresses `≥ 2^{w₀}` (`KKTVerify.below_frame`, and `lowB_frame` here for real
memory). All of `prep`'s data (parent array, edge ends, capacities, the tables `DB`, `UB`, `AB`,
and a save area `SV` for the topological order) must lie at or above `2^{w₀}` (`FLay`).

**Not linear.** The least common ancestors use binary lifting, `O((n + m) log n)`. The paper
cites a linear-time LCA preprocessing ([10, §5]); replacing `offLCA` by such a program would make
`prepF` linear, everything else in it is already linear.
-/

namespace ExactMinCut.Section05.PrepFast

open Finset ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Section09.CountSamplerProgram

noncomputable section

/-! ## Frames -/

section Frames

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- An address checked to fit a word. -/
def AddrOK : Expr → Bool
  | .const _ => true
  | .bin _ _ _ => true
  | _ => false

/-- Every (word or real) store address is checked to fit a word, and there are no calls. -/
def LowB : Stmt → Bool
  | .store a _ => AddrOK a
  | .rstore a _ => AddrOK a
  | .seq s t => LowB s && LowB t
  | .cond _ s t => LowB s && LowB t
  | .loop _ b => LowB b
  | .call _ _ _ => false
  | _ => true

lemma addrOK_lt {st : State} {a : Expr} {x : ℕ} (hs : AddrOK a = true)
    (h : a.eval w st = some x) : x < 2 ^ w := by
  cases a with
  | const k => simp only [Expr.eval] at h; split_ifs at h with hk; cases h; exact hk
  | bin op a b =>
    simp only [Expr.eval] at h
    split at h
    · split_ifs at h with hc; cases h; exact hc
    · simp at h
  | _ => simp [AddrOK] at hs

/-- **Frame above `2^w`** for word and real memory. -/
theorem lowB_frame : ∀ (N : ℕ) (s : Stmt) (st : State) (o : Outcome) (st' : State) (c : ℕ),
    exec w p ω N s st = some (o, st', c) → LowB s = true →
    (∀ x, 2 ^ w ≤ x → st'.mem x = st.mem x) ∧ ∀ x, 2 ^ w ≤ x → st'.rmem x = st.rmem x := by
  intro N
  induction N with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ N ih =>
    intro s st o st' c h hs
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | assign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | rassign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | store a e =>
      simp only [exec] at h
      split at h
      · rename_i x v ha hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        have hx := addrOK_lt hs ha
        refine ⟨fun y hy => ?_, fun _ _ => rfl⟩
        have : y ≠ x := by omega
        simp [Function.update_of_ne this]
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · rename_i x v ha hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        have hx := addrOK_lt hs ha
        refine ⟨fun _ _ => rfl, fun y hy => ?_⟩
        have : y ≠ x := by omega
        simp [Function.update_of_ne this]
      · simp at h
    | flip r =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      · simp at h
    | seq s t =>
      simp only [LowB, Bool.and_eq_true] at hs
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hs.1
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          obtain ⟨m1, r1⟩ := ih s st _ _ _ h1 hs.1
          obtain ⟨m2, r2⟩ := ih t st1 _ _ _ h2 hs.2
          exact ⟨fun x hx => (m2 x hx).trans (m1 x hx), fun x hx => (r2 x hx).trans (r1 x hx)⟩
    | cond e s t =>
      simp only [LowB, Bool.and_eq_true] at hs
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
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hs.2
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hs.1
    | loop e b =>
      have hsb : LowB b = true := hs
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ h1 hsb
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              obtain ⟨m1, r1⟩ := ih b st _ _ _ h1 hsb
              obtain ⟨m2, r2⟩ := ih (.loop e b) st1 _ _ _ h2 hs
              exact ⟨fun x hx => (m2 x hx).trans (m1 x hx), fun x hx => (r2 x hx).trans (r1 x hx)⟩
    | call r f a => simp [LowB] at hs
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma lowB_fwd : LowB TreeDP.fwdLoop = true := by decide
lemma lowB_rev : LowB TreeDP.revLoop = true := by decide
lemma lowB_lca : LowB OffLCA.offLCA = true := by decide

/-- No flips and no calls. -/
def NFl : Stmt → Bool
  | .flip _ => false
  | .call _ _ _ => false
  | .seq s t => NFl s && NFl t
  | .cond _ s t => NFl s && NFl t
  | .loop _ b => NFl b
  | _ => true

lemma noFlip_of_NFl : ∀ s : Stmt, NFl s = true → Section06.ScaleChain.NoFlip s
  | .nop, _ => trivial
  | .assign _ _, _ => trivial
  | .rassign _ _, _ => trivial
  | .store _ _, _ => trivial
  | .rstore _ _, _ => trivial
  | .ret _, _ => trivial
  | .flip _, h => by simp [NFl] at h
  | .call _ _ _, h => by simp [NFl] at h
  | .seq s t, h => by
    simp only [NFl, Bool.and_eq_true] at h
    exact ⟨noFlip_of_NFl s h.1, noFlip_of_NFl t h.2⟩
  | .cond _ s t, h => by
    simp only [NFl, Bool.and_eq_true] at h
    exact ⟨noFlip_of_NFl s h.1, noFlip_of_NFl t h.2⟩
  | .loop _ b, h => noFlip_of_NFl b h

/-- No real stores and no calls. -/
def NRS : Stmt → Bool
  | .rstore _ _ => false
  | .call _ _ _ => false
  | .seq s t => NRS s && NRS t
  | .cond _ s t => NRS s && NRS t
  | .loop _ b => NRS b
  | _ => true

lemma not_rstores_of_NRS : ∀ s : Stmt, NRS s = true → ¬ s.RStores
  | .nop, _ => id
  | .assign _ _, _ => id
  | .rassign _ _, _ => id
  | .store _ _, _ => id
  | .flip _, _ => id
  | .ret _, _ => id
  | .rstore _ _, h => by simp [NRS] at h
  | .call _ _ _, h => by simp [NRS] at h
  | .seq s t, h => by
    simp only [NRS, Bool.and_eq_true] at h
    simp only [Stmt.RStores, not_or]
    exact ⟨not_rstores_of_NRS s h.1, not_rstores_of_NRS t h.2⟩
  | .cond _ s t, h => by
    simp only [NRS, Bool.and_eq_true] at h
    simp only [Stmt.RStores, not_or]
    exact ⟨not_rstores_of_NRS s h.1, not_rstores_of_NRS t h.2⟩
  | .loop _ b, h => not_rstores_of_NRS b h

/-- Store addresses checked, or register `4`; assignments to register `4` checked. -/
def AddrOK4 : Expr → Bool
  | .const _ => true
  | .bin _ _ _ => true
  | .reg r => r == 4
  | _ => false

def B4 : Stmt → Bool
  | .assign r e => r != 4 || AddrOK e
  | .store a _ => AddrOK4 a
  | .seq s t => B4 s && B4 t
  | .cond _ s t => B4 s && B4 t
  | .loop _ b => B4 b
  | .call _ _ _ => false
  | _ => true

lemma safeA_of_AddrOK4 : ∀ e : Expr, AddrOK4 e = true → SafeA (· = 4) e
  | .const _, _ => trivial
  | .bin _ _ _, _ => trivial
  | .reg r, h => by simpa [AddrOK4, SafeA] using h
  | .load _, h => by simp [AddrOK4] at h
  | .rlt _ _, h => by simp [AddrOK4] at h
  | .rle _ _, h => by simp [AddrOK4] at h

lemma below_of_B4 : ∀ s : Stmt, B4 s = true → Below (· = 4) s
  | .nop, _ => trivial
  | .rassign _ _, _ => trivial
  | .rstore _ _, _ => trivial
  | .flip _, _ => trivial
  | .ret _, _ => trivial
  | .assign r e, h => fun hr => by
    subst hr
    simp only [B4, bne_self_eq_false, Bool.false_or] at h
    cases e <;> simp_all [AddrOK, SafeA]
  | .store a _, h => safeA_of_AddrOK4 a h
  | .call _ _ _, h => by simp [B4] at h
  | .seq s t, h => by
    simp only [B4, Bool.and_eq_true] at h
    exact ⟨below_of_B4 s h.1, below_of_B4 t h.2⟩
  | .cond _ s t, h => by
    simp only [B4, Bool.and_eq_true] at h
    exact ⟨below_of_B4 s h.1, below_of_B4 t h.2⟩
  | .loop _ b, h => below_of_B4 b h

lemma nfl_fwd : NFl TreeDP.fwdLoop = true := by decide
lemma nfl_rev : NFl TreeDP.revLoop = true := by decide
lemma nfl_lca : NFl OffLCA.offLCA = true := by decide
lemma nfl_topo : NFl TopoOrder.topoProg = true := by decide
lemma nrs_topo : NRS TopoOrder.topoProg = true := by decide
lemma b4_topo : B4 TopoOrder.topoProg = true := by decide

/-- **Running a low program at word size `w₀` inside a run at `w`**, with the frames above
`2^{w₀}` and the stream position. -/
theorem lift_low {w₀ w : ℕ} (hle : w₀ ≤ w) {P : State → Prop} {s : Stmt}
    {Q : Outcome → State → Prop} {B : ℕ} (h : Triple w₀ p ω P s Q B) (hQ : ∀ o x, Q o x → o = .normal)
    (hlow : LowB s = true) (hnf : NFl s = true) {st : State} (hP : P st) :
    ∃ st' c, Run w p s st ω st' c ∧ Q .normal st' ∧ c ≤ B ∧
      (∀ x, 2 ^ w₀ ≤ x → st'.mem x = st.mem x) ∧ (∀ x, 2 ^ w₀ ≤ x → st'.rmem x = st.rmem x) ∧
      st'.pos = st.pos := by
  obtain ⟨N, o, st', c, he, hq, hc⟩ := h st hP
  obtain rfl := hQ o st' hq
  obtain ⟨hm, hr⟩ := lowB_frame N s st _ st' c he hlow
  exact ⟨st', c, ⟨N, exec_widen hle N s st _ he⟩, hq, hc, hm, hr,
    Section06.ScaleChain.pos_frame N s st _ st' c he (noFlip_of_NFl s hnf)⟩

/-- The same for the topological order (store through register `4`, set to `0` first). -/
theorem lift_topo {w₀ w : ℕ} (hle : w₀ ≤ w) {P : State → Prop}
    {Q : Outcome → State → Prop} {B : ℕ} (h : Triple w₀ p ω P TopoOrder.topoProg Q B)
    (hQ : ∀ o x, Q o x → o = .normal) {st : State} (hP : P st) (h4 : st.regs 4 = 0) :
    ∃ st' c, Run w p TopoOrder.topoProg st ω st' c ∧ Q .normal st' ∧ c ≤ B ∧
      (∀ x, 2 ^ w₀ ≤ x → st'.mem x = st.mem x) ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos := by
  obtain ⟨N, o, st', c, he, hq, hc⟩ := h st hP
  obtain rfl := hQ o st' hq
  have hb := below_frame (w := w₀) (· = 4) N _ st _ st' c he (below_of_B4 _ b4_topo)
    (fun r hr => by subst hr; rw [h4]; positivity)
  exact ⟨st', c, ⟨N, exec_widen hle N _ st _ he⟩, hq, hc, hb.2,
    rmem_frame N _ st _ st' c he (not_rstores_of_NRS _ nrs_topo),
    Section06.ScaleChain.pos_frame N _ st _ st' c he (noFlip_of_NFl _ nfl_topo)⟩

end Frames

/-! ## Generic copy loops (counter in register `40`) -/

section Copy

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma Run.rstore {a : Expr} {e : RExpr} {st : State} {x : ℕ} {v : ℝ}
    (ha : a.eval w st = some x) (he : e.eval w st = some v) :
    Run w p (.rstore a e) st ω
      { st with rmem := Function.update st.rmem x v, touched := st.touch x } (a.size + e.size + 1) :=
  ⟨1, by simp [exec, ha, he]⟩

/-- The copy guard `r40 < K`. -/
def cpG (K : ℕ) : Expr := .bin .lt (.reg 40) (.const K)

/-- `r40 := r40 + 1`. -/
def inc40 : Stmt := .assign 40 (.bin .add (.reg 40) (.const 1))

/-- **Word copy**: `while r40 < K: mem[dst] := mem[src]; r40 += 1`. -/
def cpW (K : ℕ) (src dst : Expr) : Stmt := .loop (cpG K) (.seq (.store dst (.load src)) inc40)

/-- **Real copy**: `while r40 < K: rmem[dst] := rmem[src]; r40 += 1`. -/
def cpR (K : ℕ) (src dst : Expr) : Stmt := .loop (cpG K) (.seq (.rstore dst (.load src)) inc40)

/-- **Real zero**: `while r40 < K: rmem[dst] := 0; r40 += 1`. -/
def zR (K : ℕ) (dst : Expr) : Stmt := .loop (cpG K) (.seq (.rstore dst .zero) inc40)

lemma cpG_eval {st : State} {K j : ℕ} (hK : K < 2 ^ w) (h1 : 1 < 2 ^ w) (h : st.regs 40 = j) :
    (cpG K).eval w st = some (if j < K then 1 else 0) := by
  by_cases hj : j < K
  · simp [cpG, Expr.eval, BinOp.eval, h, hK, hj, h1]
  · simp [cpG, Expr.eval, BinOp.eval, h, hK, hj, (show (0:ℕ) < 2 ^ w by omega)]

lemma inc40_run {st : State} {j : ℕ} (h : st.regs 40 = j) (hj : j + 1 < 2 ^ w) (h1 : 1 < 2 ^ w) :
    Run w p inc40 st ω { st with regs := Function.update st.regs 40 (j + 1) } 4 := by
  have := Run.assign (w := w) (p := p) (r := 40) (ω := ω) (st := st)
    (e := .bin .add (.reg 40) (.const 1)) (v := j + 1)
    (by simp [Expr.eval, BinOp.eval, h, h1, hj])
  simpa [Expr.size, inc40] using this

theorem cpW_run (h1 : 1 < 2 ^ w) {K : ℕ} (hK : K < 2 ^ w) {src dst : Expr} {sa da : ℕ → ℕ}
    (hsrc : ∀ st : State, ∀ j < K, st.regs 40 = j → src.eval w st = some (sa j))
    (hdst : ∀ st : State, ∀ j < K, st.regs 40 = j → dst.eval w st = some (da j))
    (hinj : ∀ i j, i < K → j < K → da i = da j → i = j)
    (hsd : ∀ i j, i < K → j < K → da i ≠ sa j) :
    ∀ k j (st : State), j + k = K → st.regs 40 = j →
      ∃ st' c, Run w p (cpW K src dst) st ω st' c ∧
        (∀ i, j ≤ i → i < K → st'.mem (da i) = st.mem (sa i)) ∧
        (∀ x, (∀ i, j ≤ i → i < K → x ≠ da i) → st'.mem x = st.mem x) ∧
        (∀ r, r ≠ 40 → st'.regs r = st.regs r) ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos ∧
        c ≤ (src.size + dst.size + 12) * k + 4 := by
  intro k
  induction k with
  | zero =>
    intro j st hjk h40
    have hg := cpG_eval (w := w) hK h1 h40
    simp only [show ¬ j < K by omega, ↓reduceIte] at hg
    refine ⟨st, _, Run.loop_exit hg, fun i hi hiK => absurd hiK (by omega), fun _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, by simp [cpG, Expr.size]⟩
  | succ k ih =>
    intro j st hjk h40
    have hjK : j < K := by omega
    have hg := cpG_eval (w := w) hK h1 h40
    simp only [hjK, ↓reduceIte] at hg
    set u1 : State :=
      { st with mem := Function.update st.mem (da j) (st.mem (sa j)), touched := st.touch (da j) }
    have q1 : Run w p (.store dst (.load src)) st ω u1 (dst.size + (Expr.load src).size + 1) :=
      Run.store (hdst st j hjK h40) (by simp [Expr.eval, hsrc st j hjK h40])
    have q2 := inc40_run (p := p) (ω := ω) (st := u1) (j := j) h40 (by omega) h1
    set u2 : State := { u1 with regs := Function.update u1.regs 40 (j + 1) }
    obtain ⟨st', c', hr', hout, hfr, hrg, hrm, hps, hc'⟩ := ih (j + 1) u2 (by omega) (by simp [u2])
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', fun i hi hiK => ?_,
      fun x hx => ?_, fun r hr => ?_, by rw [hrm], by rw [hps], ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · rw [hfr _ (fun i' hi' hiK' h => absurd (hinj _ _ hjK hiK' h) (by omega))]
        simp [u2, u1]
      · rw [hout i hlt hiK]
        simp [u2, u1, Function.update_of_ne (hsd j i hjK hiK).symm]
    · rw [hfr x (fun i hi hiK => hx i (by omega) hiK)]
      simp [u2, u1, Function.update_of_ne (hx j le_rfl hjK)]
    · rw [hrg r hr]; simp [u2, u1, Function.update_of_ne hr]
    · simp only [cpG, Expr.size] at hc' ⊢; nlinarith

theorem cpR_run (h1 : 1 < 2 ^ w) {K : ℕ} (hK : K < 2 ^ w) {src dst : Expr} {sa da : ℕ → ℕ}
    (hsrc : ∀ st : State, ∀ j < K, st.regs 40 = j → src.eval w st = some (sa j))
    (hdst : ∀ st : State, ∀ j < K, st.regs 40 = j → dst.eval w st = some (da j))
    (hinj : ∀ i j, i < K → j < K → da i = da j → i = j)
    (hsd : ∀ i j, i < K → j < K → da i ≠ sa j) :
    ∀ k j (st : State), j + k = K → st.regs 40 = j →
      ∃ st' c, Run w p (cpR K src dst) st ω st' c ∧
        (∀ i, j ≤ i → i < K → st'.rmem (da i) = st.rmem (sa i)) ∧
        (∀ x, (∀ i, j ≤ i → i < K → x ≠ da i) → st'.rmem x = st.rmem x) ∧
        (∀ r, r ≠ 40 → st'.regs r = st.regs r) ∧ st'.mem = st.mem ∧ st'.pos = st.pos ∧
        c ≤ (src.size + dst.size + 12) * k + 4 := by
  intro k
  induction k with
  | zero =>
    intro j st hjk h40
    have hg := cpG_eval (w := w) hK h1 h40
    simp only [show ¬ j < K by omega, ↓reduceIte] at hg
    refine ⟨st, _, Run.loop_exit hg, fun i hi hiK => absurd hiK (by omega), fun _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, by simp [cpG, Expr.size]⟩
  | succ k ih =>
    intro j st hjk h40
    have hjK : j < K := by omega
    have hg := cpG_eval (w := w) hK h1 h40
    simp only [hjK, ↓reduceIte] at hg
    set u1 : State :=
      { st with rmem := Function.update st.rmem (da j) (st.rmem (sa j)), touched := st.touch (da j) }
    have q1 : Run w p (.rstore dst (.load src)) st ω u1 (dst.size + (RExpr.load src).size + 1) :=
      Run.rstore (hdst st j hjK h40) (by simp [RExpr.eval, hsrc st j hjK h40])
    have q2 := inc40_run (p := p) (ω := ω) (st := u1) (j := j) h40 (by omega) h1
    set u2 : State := { u1 with regs := Function.update u1.regs 40 (j + 1) }
    obtain ⟨st', c', hr', hout, hfr, hrg, hrm, hps, hc'⟩ := ih (j + 1) u2 (by omega) (by simp [u2])
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', fun i hi hiK => ?_,
      fun x hx => ?_, fun r hr => ?_, by rw [hrm], by rw [hps], ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · rw [hfr _ (fun i' hi' hiK' h => absurd (hinj _ _ hjK hiK' h) (by omega))]
        simp [u2, u1]
      · rw [hout i hlt hiK]
        simp [u2, u1, Function.update_of_ne (hsd j i hjK hiK).symm]
    · rw [hfr x (fun i hi hiK => hx i (by omega) hiK)]
      simp [u2, u1, Function.update_of_ne (hx j le_rfl hjK)]
    · rw [hrg r hr]; simp [u2, u1, Function.update_of_ne hr]
    · simp only [cpG, Expr.size, RExpr.size] at hc' ⊢; nlinarith

theorem zR_run (h1 : 1 < 2 ^ w) {K : ℕ} (hK : K < 2 ^ w) {dst : Expr} {da : ℕ → ℕ}
    (hdst : ∀ st : State, ∀ j < K, st.regs 40 = j → dst.eval w st = some (da j)) :
    ∀ k j (st : State), j + k = K → st.regs 40 = j →
      ∃ st' c, Run w p (zR K dst) st ω st' c ∧
        (∀ i, j ≤ i → i < K → st'.rmem (da i) = 0) ∧
        (∀ x, (∀ i, j ≤ i → i < K → x ≠ da i) → st'.rmem x = st.rmem x) ∧
        (∀ r, r ≠ 40 → st'.regs r = st.regs r) ∧ st'.mem = st.mem ∧ st'.pos = st.pos ∧
        c ≤ (dst.size + 12) * k + 4 := by
  intro k
  induction k with
  | zero =>
    intro j st hjk h40
    have hg := cpG_eval (w := w) hK h1 h40
    simp only [show ¬ j < K by omega, ↓reduceIte] at hg
    refine ⟨st, _, Run.loop_exit hg, fun i hi hiK => absurd hiK (by omega), fun _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, by simp [cpG, Expr.size]⟩
  | succ k ih =>
    intro j st hjk h40
    have hjK : j < K := by omega
    have hg := cpG_eval (w := w) hK h1 h40
    simp only [hjK, ↓reduceIte] at hg
    set u1 : State :=
      { st with rmem := Function.update st.rmem (da j) 0, touched := st.touch (da j) }
    have q1 : Run w p (.rstore dst .zero) st ω u1 (dst.size + RExpr.zero.size + 1) :=
      Run.rstore (hdst st j hjK h40) (by simp [RExpr.eval])
    have q2 := inc40_run (p := p) (ω := ω) (st := u1) (j := j) h40 (by omega) h1
    set u2 : State := { u1 with regs := Function.update u1.regs 40 (j + 1) }
    obtain ⟨st', c', hr', hout, hfr, hrg, hrm, hps, hc'⟩ := ih (j + 1) u2 (by omega) (by simp [u2])
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', fun i hi hiK => ?_,
      fun x hx => ?_, fun r hr => ?_, by rw [hrm], by rw [hps], ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · by_cases hx : ∃ i', j + 1 ≤ i' ∧ i' < K ∧ da j = da i'
        · obtain ⟨i', h1', h2', h3'⟩ := hx
          rw [h3']; exact hout i' h1' h2'
        · rw [hfr _ (fun i' a b c => hx ⟨i', a, b, c⟩)]; simp [u2, u1]
      · exact hout i hlt hiK
    · rw [hfr x (fun i hi hiK => hx i (by omega) hiK)]
      simp [u2, u1, Function.update_of_ne (hx j le_rfl hjK)]
    · rw [hrg r hr]; simp [u2, u1, Function.update_of_ne hr]
    · simp only [cpG, Expr.size, RExpr.size] at hc' ⊢; nlinarith

end Copy

/-! ## The vertex values and their subtree sums -/

section Math

open Classical

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (T : RootedTree (Fin n))

/-- The contribution of edge `a` to vertex `u`: `+c(a)` at each end, `−c(a)` twice at the least
common ancestor of the ends. -/
def term (a : Fin m) (u : Fin n) : ℝ :=
  (if (G.ends a).1 = u then G.cap a else 0) + (if (G.ends a).2 = u then G.cap a else 0)
    - (if T.lca (G.ends a).1 (G.ends a).2 = u then G.cap a else 0)
    - (if T.lca (G.ends a).1 (G.ends a).2 = u then G.cap a else 0)

/-- The vertex value after the edges `a < k`. -/
def valK (k : ℕ) (u : Fin n) : ℝ := ∑ a : Fin m, if (a : ℕ) < k then term G T a u else 0

lemma valK_zero (u : Fin n) : valK G T 0 u = 0 := by simp [valK]

lemma valK_succ {k : ℕ} (hk : k < m) (u : Fin n) :
    valK G T (k + 1) u = valK G T k u + term G T ⟨k, hk⟩ u := by
  unfold valK
  have h : ∀ a : Fin m, (if (a : ℕ) < k + 1 then term G T a u else 0) =
      (if (a : ℕ) < k then term G T a u else 0) + (if a = ⟨k, hk⟩ then term G T a u else 0) := by
    intro a
    by_cases h1 : (a : ℕ) < k
    · have : a ≠ ⟨k, hk⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, show (a : ℕ) < k + 1 by omega, this]
    · by_cases h2 : (a : ℕ) = k
      · have : a = ⟨k, hk⟩ := Fin.ext h2
        subst this
        simp
      · have : a ≠ ⟨k, hk⟩ := fun h => h2 (by rw [h])
        simp [h1, show ¬ (a : ℕ) < k + 1 by omega, this]
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_add_distrib]
  simp

/-- **The subtree sums of the vertex values are the one-respecting values.** -/
theorem subtree_val (x : Fin n) :
    ∑ u ∈ univ.filter (fun u => T.Anc u x), valK G T m u = G.cutCap (T.sub x) := by
  classical
  have hv : ∀ u, valK G T m u = ∑ a : Fin m, term G T a u := fun u => by
    unfold valK; exact Finset.sum_congr rfl (fun a _ => by simp [a.2])
  simp only [hv]
  rw [Finset.sum_comm, Alg1Full.cutCap_sub_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hs : ∀ y : Fin n, ∑ u ∈ univ.filter (fun u => T.Anc u x),
      (if y = u then G.cap a else 0) = if T.Anc y x then G.cap a else 0 := fun y => by
    rw [Finset.sum_ite_eq]; simp
  simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, T.lca_anc_iff,
    Alg1Full.cross]
  by_cases h1 : T.Anc (G.ends a).1 x <;> by_cases h2 : T.Anc (G.ends a).2 x <;> simp [h1, h2]

end Math

/-! ## The edge pass -/

section Acc

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `rmem[2n + u] := rmem[2n + u] ± c` for the vertex in register `r` (real register `0` = `c`). -/
def updR (n r : ℕ) (op : Bool) : Stmt :=
  .rstore (.bin .add (.const (n + n)) (.reg r))
    (if op then .add (.load (.bin .add (.const (n + n)) (.reg r))) (.reg 0)
      else .sub (.load (.bin .add (.const (n + n)) (.reg r))) (.reg 0))

/-- One edge `a` (register `40`): load `c(a)` and the two ends and the least common ancestor
(copied to `AU`, `AV`, answered at `AO`), then `+c` at both ends and `−c` twice at the ancestor. -/
def accBody (n RB AU AV AO : ℕ) : Stmt :=
  .seq (.rassign 0 (.load (.bin .add (.const RB) (.reg 40)))) <|
  .seq (.assign 41 (.load (.bin .add (.const AU) (.reg 40)))) <|
  .seq (.assign 42 (.load (.bin .add (.const AV) (.reg 40)))) <|
  .seq (.assign 43 (.load (.bin .add (.const AO) (.reg 40)))) <|
  .seq (updR n 41 true) <| .seq (updR n 42 true) <| .seq (updR n 43 false) <|
  .seq (updR n 43 false) inc40

/-- **The edge pass.** -/
def accLoop (n m RB AU AV AO : ℕ) : Stmt := .loop (cpG m) (accBody n RB AU AV AO)

/-- The state after adding `d` to real cell `x`. -/
def updSt (st : State) (x : ℕ) (d : ℝ) : State :=
  { st with rmem := Function.update st.rmem x (st.rmem x + d), touched := st.touch x }

lemma updSt_rmem (st : State) (x : ℕ) (d : ℝ) (y : ℕ) :
    (updSt st x d).rmem y = st.rmem y + if y = x then d else 0 := by
  by_cases h : y = x
  · subst h; simp [updSt]
  · simp [updSt, h]

lemma updR_run {n r : ℕ} {op : Bool} {st : State} {u : ℕ} {c : ℝ} (hu : st.regs r = u)
    (h0 : st.rregs 0 = c) (hw : n + n + u < 2 ^ w) :
    Run w p (updR n r op) st ω (updSt st (n + n + u) (if op then c else -c)) 10 := by
  have hc : n + n < 2 ^ w := by omega
  cases op
  · have := Run.rstore (w := w) (p := p) (ω := ω) (st := st)
      (a := .bin .add (.const (n + n)) (.reg r))
      (e := .sub (.load (.bin .add (.const (n + n)) (.reg r))) (.reg 0)) (x := n + n + u)
      (v := st.rmem (n + n + u) - c)
      (by simp [Expr.eval, BinOp.eval, hu, hc, hw])
      (by simp [RExpr.eval, Expr.eval, BinOp.eval, hu, hc, hw, h0])
    simpa [updR, updSt, Expr.size, RExpr.size, sub_eq_add_neg] using this
  · have := Run.rstore (w := w) (p := p) (ω := ω) (st := st)
      (a := .bin .add (.const (n + n)) (.reg r))
      (e := .add (.load (.bin .add (.const (n + n)) (.reg r))) (.reg 0)) (x := n + n + u)
      (v := st.rmem (n + n + u) + c)
      (by simp [Expr.eval, BinOp.eval, hu, hc, hw])
      (by simp [RExpr.eval, Expr.eval, BinOp.eval, hu, hc, hw, h0])
    simpa [updR, updSt, Expr.size, RExpr.size] using this

set_option maxHeartbeats 1600000 in
theorem acc_run (h1 : 1 < 2 ^ w) {n m RB AU AV AO : ℕ} (G : Multigraph (Fin n) (Fin m))
    (T : RootedTree (Fin n)) (h3n : n + n + n < 2 ^ w) (hRB : n + n + n ≤ RB)
    (hRBw : RB + m < 2 ^ w) (hAUw : AU + m < 2 ^ w) (hAVw : AV + m < 2 ^ w)
    (hAOw : AO + m < 2 ^ w) :
    ∀ k j (st : State), j + k = m → st.regs 40 = j →
      (∀ a : Fin m, st.mem (AU + a) = (G.ends a).1 ∧ st.mem (AV + a) = (G.ends a).2 ∧
        st.mem (AO + a) = T.lca (G.ends a).1 (G.ends a).2) →
      (∀ a : Fin m, st.rmem (RB + a) = G.cap a) →
      (∀ u : Fin n, st.rmem (n + n + u) = valK G T j u) →
      ∃ st' c, Run w p (accLoop n m RB AU AV AO) st ω st' c ∧
        (∀ u : Fin n, st'.rmem (n + n + u) = valK G T m u) ∧
        (∀ x, (x < n + n ∨ n + n + n ≤ x) → st'.rmem x = st.rmem x) ∧
        st'.mem = st.mem ∧ st'.pos = st.pos ∧ c ≤ 120 * k + 4 := by
  have hmw : m < 2 ^ w := by omega
  intro k
  induction k with
  | zero =>
    intro j st hjk h40 _ _ hv
    have hg := cpG_eval (w := w) hmw h1 h40
    simp only [show ¬ j < m by omega, ↓reduceIte] at hg
    refine ⟨st, _, Run.loop_exit hg, fun u => by rw [hv u, show j = m by omega],
      fun _ _ => rfl, rfl, rfl, by simp [cpG, Expr.size]⟩
  | succ k ih =>
    intro j st hjk h40 hmem hcap hv
    have hjm : j < m := by omega
    have hg := cpG_eval (w := w) hmw h1 h40
    simp only [hjm, ↓reduceIte] at hg
    set a : Fin m := ⟨j, hjm⟩ with ha
    set e1 := (G.ends a).1
    set e2 := (G.ends a).2
    set l := T.lca e1 e2
    obtain ⟨m1, m2, m3⟩ := hmem a
    have hRj : RB + j < 2 ^ w := by omega
    -- loads
    set u1 : State := { st with rregs := Function.update st.rregs 0 (G.cap a) }
    have q1 : Run w p (.rassign 0 (.load (.bin .add (.const RB) (.reg 40)))) st ω u1 5 := by
      have := Run.rassign (w := w) (p := p) (ω := ω) (st := st) (r := 0)
        (e := .load (.bin .add (.const RB) (.reg 40))) (v := G.cap a)
        (by simp [RExpr.eval, Expr.eval, BinOp.eval, h40, hRj, show RB < 2 ^ w by omega,
          ← hcap a, a])
      simpa [Expr.size, RExpr.size] using this
    set u2 : State := { u1 with regs := Function.update u1.regs 41 e1 }
    have q2 : Run w p (.assign 41 (.load (.bin .add (.const AU) (.reg 40)))) u1 ω u2 5 := by
      have := Run.assign (w := w) (p := p) (ω := ω) (st := u1) (r := 41)
        (e := .load (.bin .add (.const AU) (.reg 40))) (v := e1)
        (by simp [Expr.eval, BinOp.eval, u1, h40, show AU + j < 2 ^ w by omega,
          show AU < 2 ^ w by omega]; exact m1)
      simpa [Expr.size] using this
    set u3 : State := { u2 with regs := Function.update u2.regs 42 e2 }
    have q3 : Run w p (.assign 42 (.load (.bin .add (.const AV) (.reg 40)))) u2 ω u3 5 := by
      have := Run.assign (w := w) (p := p) (ω := ω) (st := u2) (r := 42)
        (e := .load (.bin .add (.const AV) (.reg 40))) (v := e2)
        (by simp [Expr.eval, BinOp.eval, u2, u1, h40, show AV + j < 2 ^ w by omega,
          show AV < 2 ^ w by omega]; exact m2)
      simpa [Expr.size] using this
    set u4 : State := { u3 with regs := Function.update u3.regs 43 l }
    have q4 : Run w p (.assign 43 (.load (.bin .add (.const AO) (.reg 40)))) u3 ω u4 5 := by
      have := Run.assign (w := w) (p := p) (ω := ω) (st := u3) (r := 43)
        (e := .load (.bin .add (.const AO) (.reg 40))) (v := l)
        (by simp [Expr.eval, BinOp.eval, u3, u2, u1, h40, show AO + j < 2 ^ w by omega,
          show AO < 2 ^ w by omega]; exact m3)
      simpa [Expr.size] using this
    have h0 : u4.rregs 0 = G.cap a := by simp [u4, u3, u2, u1]
    have r41 : u4.regs 41 = e1 := by simp [u4, u3, u2]
    have r42 : u4.regs 42 = e2 := by simp [u4, u3]
    have r43 : u4.regs 43 = l := by simp [u4]
    have he1 : n + n + (e1 : ℕ) < 2 ^ w := by have := e1.2; omega
    have he2 : n + n + (e2 : ℕ) < 2 ^ w := by have := e2.2; omega
    have hl : n + n + (l : ℕ) < 2 ^ w := by have := l.2; omega
    -- the four real updates
    have q5 := updR_run (p := p) (ω := ω) (n := n) (op := true) r41 h0 he1
    set u5 := updSt u4 (n + n + e1) (if true = true then G.cap a else -G.cap a)
    have q6 := updR_run (p := p) (ω := ω) (n := n) (op := true) (st := u5)
      (by simpa [u5, updSt] using r42) (by simpa [u5, updSt] using h0) he2
    set u6 := updSt u5 (n + n + e2) (if true = true then G.cap a else -G.cap a)
    have q7 := updR_run (p := p) (ω := ω) (n := n) (op := false) (st := u6)
      (by simpa [u6, u5, updSt] using r43) (by simpa [u6, u5, updSt] using h0) hl
    set u7 := updSt u6 (n + n + l) (if false = true then G.cap a else -G.cap a)
    have q8 := updR_run (p := p) (ω := ω) (n := n) (op := false) (st := u7)
      (by simpa [u7, u6, u5, updSt] using r43) (by simpa [u7, u6, u5, updSt] using h0) hl
    set u8 := updSt u7 (n + n + l) (if false = true then G.cap a else -G.cap a)
    have q9 := inc40_run (p := p) (ω := ω) (st := u8) (j := j)
      (by simp [u8, u7, u6, u5, updSt, u4, u3, u2, u1, h40]) (by omega) h1
    set u9 : State := { u8 with regs := Function.update u8.regs 40 (j + 1) }
    have rb := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq q9)))))))
    -- the real memory after the edge
    have key : ∀ y, u9.rmem y = st.rmem y + (if y = n + n + e1 then G.cap a else 0) +
        (if y = n + n + e2 then G.cap a else 0) + (if y = n + n + l then -G.cap a else 0) +
        (if y = n + n + l then -G.cap a else 0) := by
      intro y
      show u8.rmem y = _
      simp only [u8, u7, u6, u5, updSt_rmem, Bool.false_eq_true, ↓reduceIte]
      simp only [u4, u3, u2, u1]
    have hout : ∀ x, (x < n + n ∨ n + n + n ≤ x) → u9.rmem x = st.rmem x := fun x hx => by
      rw [key x]
      have := e1.2; have := e2.2; have := l.2
      simp [show x ≠ n + n + e1 by omega, show x ≠ n + n + e2 by omega,
        show x ≠ n + n + l by omega]
    have hval : ∀ u : Fin n, u9.rmem (n + n + u) = valK G T (j + 1) u := fun u => by
      rw [key, valK_succ G T hjm, ← hv u]
      have hiff : ∀ v : Fin n, (n + n + (u : ℕ) = n + n + v) ↔ v = u := fun v => by
        rw [Fin.ext_iff]; omega
      simp only [hiff, term]
      change _ = _ + ((if e1 = u then G.cap a else 0) + (if e2 = u then G.cap a else 0) -
        (if l = u then G.cap a else 0) - (if l = u then G.cap a else 0))
      split_ifs <;> ring
    obtain ⟨st', c', hr', hv', hfr', hm', hp', hc'⟩ := ih (j + 1) u9 (by omega) (by simp [u9])
      (fun b => by simpa [u9, u8, u7, u6, u5, updSt, u4, u3, u2, u1] using hmem b)
      (fun b => by
        rw [hout _ (Or.inr (by omega))]; exact hcap b)
      hval
    refine ⟨st', _, Run.loop_iter hg one_ne_zero rb hr', hv', fun x hx => ?_, ?_, ?_, ?_⟩
    · rw [hfr' x hx, hout x hx]
    · rw [hm']; simp [u9, u8, u7, u6, u5, updSt, u4, u3, u2, u1]
    · rw [hp']; simp [u9, u8, u7, u6, u5, updSt, u4, u3, u2, u1]
    · simp only [cpG, Expr.size] at hc' ⊢; omega

end Acc

/-! ## The fast block -/

section Mid

open Alg1Full (asgList applyRegs regList I1 Base Tabs PLay)
open Selection (Addr)

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `c + r40`. -/
def cr (c : ℕ) : Expr := .bin .add (.const c) (.reg 40)

/-- `c + 2·r40`. -/
def cr2 (c : ℕ) : Expr := .bin .add (.const c) (.bin .add (.reg 40) (.reg 40))

lemma cr_eval {st : State} {c j : ℕ} (h : st.regs 40 = j) (hc : c + j < 2 ^ w) :
    (cr c).eval w st = some (c + j) := by
  simp [cr, Expr.eval, BinOp.eval, h, hc, show c < 2 ^ w by omega]

lemma cr2_eval {st : State} {c j : ℕ} (h : st.regs 40 = j) (hc : c + (j + j) < 2 ^ w) :
    (cr2 c).eval w st = some (c + (j + j)) := by
  simp [cr2, Expr.eval, BinOp.eval, h, hc, show c < 2 ^ w by omega, show j + j < 2 ^ w by omega]

lemma asg_run (l : List (ℕ × ℕ)) (S : State) (hl : ∀ x ∈ l, x.2 < 2 ^ w) :
    ∃ c, Run w p (asgList l) S ω { S with regs := applyRegs l S.regs } c ∧
      c ≤ 3 * l.length + 1 := by
  obtain ⟨N, o, st', c, he, ⟨rfl, rfl⟩, hc⟩ :=
    Alg1Full.asgList_triple (w := w) (p := p) (ω := ω) l S hl S rfl
  exact ⟨c, ⟨N, he⟩, hc⟩

/-- `r40 := 0` then a word copy. -/
def cp0 (K : ℕ) (src dst : Expr) : Stmt := .seq (.assign 40 (.const 0)) (cpW K src dst)

/-- `r40 := 0` then a real copy. -/
def cp0R (K : ℕ) (src dst : Expr) : Stmt := .seq (.assign 40 (.const 0)) (cpR K src dst)

/-- `r40 := 0` then a real zeroing. -/
def z0R (K : ℕ) (dst : Expr) : Stmt := .seq (.assign 40 (.const 0)) (zR K dst)

lemma zero40_run (st : State) (h1 : 1 < 2 ^ w) :
    Run w p (.assign 40 (.const 0)) st ω { st with regs := Function.update st.regs 40 0 } 2 := by
  have := Run.assign (w := w) (p := p) (r := 40) (ω := ω) (st := st) (e := .const 0) (v := 0)
    (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega])
  simpa [Expr.size] using this

theorem cp0_run (h1 : 1 < 2 ^ w) {K : ℕ} (hK : K < 2 ^ w) {src dst : Expr} {sa da : ℕ → ℕ}
    (hsrc : ∀ st : State, ∀ j < K, st.regs 40 = j → src.eval w st = some (sa j))
    (hdst : ∀ st : State, ∀ j < K, st.regs 40 = j → dst.eval w st = some (da j))
    (hinj : ∀ i j, i < K → j < K → da i = da j → i = j)
    (hsd : ∀ i j, i < K → j < K → da i ≠ sa j) (st : State) :
    ∃ st' c, Run w p (cp0 K src dst) st ω st' c ∧
      (∀ i, i < K → st'.mem (da i) = st.mem (sa i)) ∧
      (∀ x, (∀ i, i < K → x ≠ da i) → st'.mem x = st.mem x) ∧
      (∀ r, r ≠ 40 → st'.regs r = st.regs r) ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos ∧
      c ≤ (src.size + dst.size + 12) * K + 7 := by
  obtain ⟨st', c, q, h1', h2', h3', h4', h5', hc⟩ := cpW_run (p := p) (ω := ω) h1 hK hsrc hdst
    hinj hsd K 0 { st with regs := Function.update st.regs 40 0 } (by omega) (by simp)
  refine ⟨st', _, (zero40_run st h1).seq q, fun i hi => h1' i (Nat.zero_le _) hi,
    fun x hx => h2' x (fun i _ hi => hx i hi), fun r hr => by rw [h3' r hr]; simp [hr], h4', h5',
    by omega⟩

theorem cp0R_run (h1 : 1 < 2 ^ w) {K : ℕ} (hK : K < 2 ^ w) {src dst : Expr} {sa da : ℕ → ℕ}
    (hsrc : ∀ st : State, ∀ j < K, st.regs 40 = j → src.eval w st = some (sa j))
    (hdst : ∀ st : State, ∀ j < K, st.regs 40 = j → dst.eval w st = some (da j))
    (hinj : ∀ i j, i < K → j < K → da i = da j → i = j)
    (hsd : ∀ i j, i < K → j < K → da i ≠ sa j) (st : State) :
    ∃ st' c, Run w p (cp0R K src dst) st ω st' c ∧
      (∀ i, i < K → st'.rmem (da i) = st.rmem (sa i)) ∧
      (∀ x, (∀ i, i < K → x ≠ da i) → st'.rmem x = st.rmem x) ∧
      (∀ r, r ≠ 40 → st'.regs r = st.regs r) ∧ st'.mem = st.mem ∧ st'.pos = st.pos ∧
      c ≤ (src.size + dst.size + 12) * K + 7 := by
  obtain ⟨st', c, q, h1', h2', h3', h4', h5', hc⟩ := cpR_run (p := p) (ω := ω) h1 hK hsrc hdst
    hinj hsd K 0 { st with regs := Function.update st.regs 40 0 } (by omega) (by simp)
  refine ⟨st', _, (zero40_run st h1).seq q, fun i hi => h1' i (Nat.zero_le _) hi,
    fun x hx => h2' x (fun i _ hi => hx i hi), fun r hr => by rw [h3' r hr]; simp [hr], h4', h5',
    by omega⟩

theorem z0R_run (h1 : 1 < 2 ^ w) {K : ℕ} (hK : K < 2 ^ w) {dst : Expr} {da : ℕ → ℕ}
    (hdst : ∀ st : State, ∀ j < K, st.regs 40 = j → dst.eval w st = some (da j)) (st : State) :
    ∃ st' c, Run w p (z0R K dst) st ω st' c ∧
      (∀ i, i < K → st'.rmem (da i) = 0) ∧
      (∀ x, (∀ i, i < K → x ≠ da i) → st'.rmem x = st.rmem x) ∧
      st'.mem = st.mem ∧ st'.pos = st.pos ∧ c ≤ (dst.size + 12) * K + 7 := by
  obtain ⟨st', c, q, h1', h2', -, h4', h5', hc⟩ := zR_run (p := p) (ω := ω) h1 hK hdst
    K 0 { st with regs := Function.update st.regs 40 0 } (by omega) (by simp)
  exact ⟨st', _, (zero40_run st h1).seq q, fun i hi => h1' i (Nat.zero_le _) hi,
    fun x hx => h2' x (fun i _ hi => hx i hi), h4', h5', by omega⟩

/-- The extra layout of the fast block: the low work area `[0, 3n + Lg·n + 3m)` fits word size
`w₀ ≤ w`, and all of `prep`'s data lies at or above `2^{w₀}`. -/
structure FLay (n m : ℕ) (L : Addr) (RB Lg w₀ w : ℕ) : Prop where
  hle : w₀ ≤ w
  topo : 4 * n + 2 < 2 ^ w₀
  low : n + n + n + Lg * n + m + m + m < 2 ^ w₀
  lg : n ≤ 2 ^ Lg
  pb : 2 ^ w₀ ≤ L.PB
  eb : 2 ^ w₀ ≤ L.EB
  db : 2 ^ w₀ ≤ L.DB
  ub : 2 ^ w₀ ≤ L.UB
  rb : 2 ^ w₀ ≤ RB
  ab : 2 ^ w₀ ≤ L.AB

/-- The query arrays: ends at `AU + a`, `AV + a`, answers at `AO + a`, lifting table at `3n`. -/
def aU (n Lg : ℕ) : ℕ := n + n + n + Lg * n
def aV (n m Lg : ℕ) : ℕ := aU n Lg + m
def aO (n m Lg : ℕ) : ℕ := aV n m Lg + m

/-- **The fast block** (replacing `prep`'s phases 2–3). -/
def midF (n m : ℕ) (L : Addr) (RB Lg : ℕ) : Stmt :=
  .seq (cp0 n (cr L.PB) (cr n)) <|
  .seq (asgList [(1, n), (0, 0), (4, 0)]) <| .seq TopoOrder.topoProg <|
  .seq (cp0 n (cr 0) (cr L.E0)) <|
  .seq (.assign 0 (.const 0)) <| .seq TreeDP.fwdLoop <|
  .seq (cp0 n (cr (n + n)) (cr L.DB)) <|
  .seq (cp0 n (cr L.PB) (cr n)) <|
  .seq (cp0 m (cr2 L.EB) (cr (aU n Lg))) <|
  .seq (cp0 m (cr2 (L.EB + 1)) (cr (aV n m Lg))) <|
  .seq (asgList [(1, n), (4, aU n Lg), (5, aV n m Lg), (6, aO n m Lg), (7, m), (8, n + n + n),
    (9, Lg)]) <| .seq OffLCA.offLCA <|
  .seq (z0R n (cr (n + n))) <|
  .seq (.seq (.assign 40 (.const 0)) (accLoop n m RB (aU n Lg) (aV n m Lg) (aO n m Lg))) <|
  .seq (cp0 n (cr L.E0) (cr 0)) <|
  .seq (asgList [(1, n), (0, n)]) <| .seq TreeDP.revLoop <|
  .seq (cp0R n (cr (n + n)) (cr L.AB)) <|
  Alg1Full.setRegs n m L RB

/-- The cost bound of the fast block. -/
def midCost (n m Lg : ℕ) : ℕ := 500 * n + 200 * m + (41 * (Lg * n) + m * (120 * Lg + 144)) + 300

set_option maxHeartbeats 8000000 in
/-- **The fast block, run.** From `prep`'s state after zeroing the tables (`I1 … 0`), `midF`
halts for every bit stream with `prep`'s input intact (`Base`), the depth table, zero endpoint
table and the one-respecting values `A(v) = c(δ(sub v))` (`Tabs`), and register `1 = 0`, within
`midCost n m Lg` operations. -/
theorem midF_run {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {L : Addr}
    {RB a₀ Lg w₀ : ℕ} (pl : PLay n m L RB w) (fl : FLay n m L RB Lg w₀ w) (st0 : State)
    (hI : I1 G T L RB a₀ 0 st0) :
    ∃ st' c, Run w p (midF n m L RB Lg) st0 ω st' c ∧ Base G T L RB a₀ st' ∧ Tabs G T L st' ∧
      st'.regs 1 = 0 ∧ c ≤ midCost n m Lg := by
  have hw := pl.sel.hw; have pb := pl.sel.pb; have eb := pl.sel.eb; have db := pl.sel.db
  have ub := pl.sel.ub; have s0 := pl.sel.s0; have an := pl.sel.an; have e0 := pl.sel.e0
  have abw := pl.sel.ab; have rbw := pl.rb; have hn := pl.hn; have sb := pl.sel.sb
  have dDP := pl.dDP; have dDE := pl.dDE; have dDU := pl.dDU; have dAR := pl.dAR
  have hle := fl.hle; have htp := fl.topo; have hlow := fl.low; have fpb := fl.pb
  have feb := fl.eb; have fdb := fl.db; have fub := fl.ub; have frb := fl.rb; have fab := fl.ab
  have hW : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hle
  have h1 : 1 < 2 ^ w := by omega
  have hnw : n < 2 ^ w := by omega
  have hlw : aO n m Lg < 2 ^ w := by simp only [aO, aV, aU]; omega
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  have hLgn : Lg ≤ Lg * n := Nat.le_mul_of_pos_right Lg hn
  have hE0n : L.E0 + n < 2 ^ w := by omega
  obtain ⟨-, h1st, hB0, hT0⟩ := hI
  obtain ⟨hregs0, hP0, hE0, hC0, hpos0⟩ := hB0
  -- 1. parents to `[n, 2n)`
  obtain ⟨s1, c1, q1, o1, f1, -, rm1, p1, cc1⟩ := cp0_run (p := p) (ω := ω) h1 (K := n)
    (by omega) (src := cr L.PB) (dst := cr n) (sa := fun j => L.PB + j) (da := fun j => n + j)
    (fun st j hj h => cr_eval h (by omega)) (fun st j hj h => cr_eval h (by omega))
    (fun i j hi hj h => by omega) (fun i j hi hj => by omega) st0
  have par1 : ∀ u : Fin n, s1.mem (n + u) = T.parent u := fun u => by
    rw [o1 u u.2]; exact hP0 u
  -- 2. registers and the topological order (word size `w₀`)
  obtain ⟨c2, q2, cc2⟩ := asg_run (p := p) (ω := ω) [(1, n), (0, 0), (4, 0)] s1 (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only <;> omega)
  set s2 : State := { s1 with regs := applyRegs [(1, n), (0, 0), (4, 0)] s1.regs }
  obtain ⟨s3, c3, q3, ⟨-, σ, hLay3, hTopo⟩, cc3, hm3, hrm3, hp3⟩ :=
    lift_topo (p := p) (ω := ω) hle (TopoOrder.topoProg_triple (T := T) (w := w₀) (p := p)
      (ω := ω) (by omega)) (fun o x h => h.1) (st := s2)
      ⟨by simp [s2, applyRegs], fun u => par1 u, by simp [s2, applyRegs]⟩
      (by simp [s2, applyRegs])
  -- 3. save the order at `E0`
  obtain ⟨s4, c4, q4, o4, f4, r4, rm4, p4, cc4⟩ := cp0_run (p := p) (ω := ω) h1 (K := n)
    (by omega) (src := cr 0) (dst := cr L.E0) (sa := fun j => 0 + j) (da := fun j => L.E0 + j)
    (fun st j hj h => cr_eval h (by omega)) (fun st j hj h => cr_eval h (by omega))
    (fun i j hi hj h => by omega) (fun i j hi hj => by omega) s3
  have ord4 : ∀ i (hi : i < n), s4.mem (L.E0 + i) = σ ⟨i, hi⟩ := fun i hi => by
    rw [o4 i hi, zero_add]; exact hLay3.2.1 i hi
  -- 4. the forward pass (depths)
  have q5 := Run.assign (w := w) (p := p) (r := 0) (ω := ω) (st := s4) (e := .const 0) (v := 0)
    (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega])
  set s5 : State := { s4 with regs := Function.update s4.regs 0 0 }
  have hLay5 : TreeDP.Layout T σ s5 := by
    refine ⟨?_, fun j hj => ?_, fun v => ?_⟩
    · show Function.update s4.regs 0 0 1 = n
      rw [Function.update_of_ne (by norm_num), r4 1 (by norm_num)]; exact hLay3.1
    · show s4.mem j = _
      rw [f4 j (fun i _ => by omega)]; exact hLay3.2.1 j hj
    · show s4.mem (n + v) = _
      rw [f4 _ (fun i _ => by have := v.2; omega)]; exact hLay3.2.2 v
  obtain ⟨s6, c6, q6, ⟨-, hG6⟩, cc6, hm6, hrm6, hp6⟩ :=
    lift_low (p := p) (ω := ω) hle (TreeDP.fwdLoop_triple (T := T) (σ := σ) (w := w₀) (p := p)
      (ω := ω) (by omega) s5.rmem hTopo) (fun o x h => h.1) lowB_fwd nfl_fwd (st := s5)
      ⟨hLay5, by simp [s5], fun a _ => rfl⟩
  -- 5. depths to `DB`
  obtain ⟨s7, c7, q7, o7, f7, -, rm7, p7, cc7⟩ := cp0_run (p := p) (ω := ω) h1 (K := n)
    (by omega) (src := cr (n + n)) (dst := cr L.DB) (sa := fun j => n + n + j)
    (da := fun j => L.DB + j)
    (fun st j hj h => cr_eval h (by omega)) (fun st j hj h => cr_eval h (by omega))
    (fun i j hi hj h => by omega) (fun i j hi hj => by omega) s6
  have dep7 : ∀ v : Fin n, s7.mem (L.DB + v) = T.depth v - T.depth T.root := fun v => by
    rw [o7 v v.2]; have := (hG6 v).1; omega
  -- the high word memory at `s7`
  have hi7 : ∀ x, 2 ^ w₀ ≤ x → (x < L.DB ∨ L.DB + n ≤ x) → (x < L.E0 ∨ L.E0 + n ≤ x) →
      s7.mem x = st0.mem x := fun x hx h1x h2x => by
    rw [f7 x (fun i hi => by omega), hm6 x hx]
    show s4.mem x = _
    rw [f4 x (fun i hi => by omega), hm3 x hx]
    show s1.mem x = _
    rw [f1 x (fun i hi => by omega)]
  have e7 : ∀ i (hi : i < n), s7.mem (L.E0 + i) = σ ⟨i, hi⟩ := fun i hi => by
    rw [f7 _ (fun j _ => by omega), hm6 _ (by omega)]; exact ord4 i hi
  have hr7 : ∀ x, 2 ^ w₀ ≤ x → s7.rmem x = st0.rmem x := fun x hx => by
    rw [rm7, hrm6 x hx]; show s4.rmem x = _; rw [rm4, hrm3, rm1]
  -- 6. parents back to `[n, 2n)`
  obtain ⟨s8, c8, q8, o8, f8, -, rm8, p8, cc8⟩ := cp0_run (p := p) (ω := ω) h1 (K := n)
    (by omega) (src := cr L.PB) (dst := cr n) (sa := fun j => L.PB + j) (da := fun j => n + j)
    (fun st j hj h => cr_eval h (by omega)) (fun st j hj h => cr_eval h (by omega))
    (fun i j hi hj h => by omega) (fun i j hi hj => by omega) s7
  have par8 : ∀ u : Fin n, s8.mem (n + u) = T.parent u := fun u => by
    rw [o8 u u.2, hi7 _ (by omega) (by omega) (by omega)]; exact hP0 u
  have dp8 : ∀ v : Fin n, s8.mem (n + n + v) + T.depth T.root = T.depth v := fun v => by
    rw [f8 _ (fun i hi => by omega), f7 _ (fun i hi => by omega)]; exact (hG6 v).1
  -- 7. the edge ends to `AU`, `AV`
  obtain ⟨s9, c9, q9, o9, f9, -, rm9, p9, cc9⟩ := cp0_run (p := p) (ω := ω) h1 (K := m)
    (by omega) (src := cr2 L.EB) (dst := cr (aU n Lg)) (sa := fun j => L.EB + (j + j))
    (da := fun j => aU n Lg + j)
    (fun st j hj h => cr2_eval h (by omega)) (fun st j hj h => cr_eval h (by simp [aU]; omega))
    (fun i j hi hj h => by omega) (fun i j hi hj => by simp [aU]; omega) s8
  obtain ⟨s10, c10, q10, o10, f10, -, rm10, p10, cc10⟩ := cp0_run (p := p) (ω := ω) h1 (K := m)
    (by omega) (src := cr2 (L.EB + 1)) (dst := cr (aV n m Lg)) (sa := fun j => L.EB + 1 + (j + j))
    (da := fun j => aV n m Lg + j)
    (fun st j hj h => cr2_eval h (by omega)) (fun st j hj h => cr_eval h (by simp [aV, aU]; omega))
    (fun i j hi hj h => by omega) (fun i j hi hj => by simp [aV, aU]; omega) s9
  set U : ℕ → Fin n := fun i => if h : i < m then (G.ends ⟨i, h⟩).1 else ⟨0, hn⟩ with hU
  set V : ℕ → Fin n := fun i => if h : i < m then (G.ends ⟨i, h⟩).2 else ⟨0, hn⟩ with hV
  have qu10 : ∀ i < m, s10.mem (aU n Lg + i) = U i := fun i hi => by
    rw [f10 _ (fun j _ => by simp [aV, aU]; omega), o9 i hi, f8 _ (fun j _ => by omega),
      hi7 _ (by omega) (by omega) (by omega)]
    have := (hE0 ⟨i, hi⟩).1
    simp only [hU, hi, ↓reduceDIte]
    rw [← this]; congr 1; simp; omega
  have qv10 : ∀ i < m, s10.mem (aV n m Lg + i) = V i := fun i hi => by
    rw [o10 i hi, f9 _ (fun j _ => by simp [aU]; omega), f8 _ (fun j _ => by omega),
      hi7 _ (by omega) (by omega) (by omega)]
    have := (hE0 ⟨i, hi⟩).2
    simp only [hV, hi, ↓reduceDIte]
    rw [← this]; congr 1; simp; omega
  have par10 : ∀ u : Fin n, s10.mem (n + u) = T.parent u := fun u => by
    rw [f10 _ (fun j _ => by simp [aV, aU]; omega), f9 _ (fun j _ => by simp [aU]; omega)]
    exact par8 u
  have dp10 : ∀ v : Fin n, s10.mem (n + n + v) + T.depth T.root = T.depth v := fun v => by
    rw [f10 _ (fun j _ => by simp [aV, aU]; omega), f9 _ (fun j _ => by simp [aU]; omega)]
    exact dp8 v
  -- 8. the least common ancestors (word size `w₀`)
  set lreg : List (ℕ × ℕ) := [(1, n), (4, aU n Lg), (5, aV n m Lg), (6, aO n m Lg), (7, m),
    (8, n + n + n), (9, Lg)] with hlreg
  obtain ⟨c11, q11, cc11⟩ := asg_run (p := p) (ω := ω) lreg s10 (by
    intro x hx; simp only [hlreg, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> simp only [aO, aV, aU] at hlw ⊢ <;> omega)
  set s11 : State := { s10 with regs := applyRegs lreg s10.regs }
  obtain ⟨s12, c12, q12, ⟨-, hTr12, hq12, ha12⟩, cc12, hm12, hrm12, hp12⟩ :=
    lift_low (p := p) (ω := ω) hle (OffLCA.offLCA_triple (T := T) (w := w₀) (p := p) (ω := ω)
      (UPB := n + n + n) (Lg := Lg) (AU := aU n Lg) (AV := aV n m Lg) (AO := aO n m Lg) (q := m)
      fl.lg (by omega) (by simp [aU]) (by simp [aV]) (by simp [aO])
      (by simp [aO, aV, aU]; omega) (by omega) hn U V) (fun o x h => h.1) lowB_lca nfl_lca
      (st := s11)
      ⟨⟨by simp [s11, hlreg, applyRegs], par10, dp10⟩, by simp [s11, hlreg, applyRegs],
        by simp [s11, hlreg, applyRegs], by simp [s11, hlreg, applyRegs],
        by simp [s11, hlreg, applyRegs], by simp [s11, hlreg, applyRegs],
        by simp [s11, hlreg, applyRegs], fun i hi => ⟨qu10 i hi, qv10 i hi⟩⟩
  -- 9. the vertex values
  obtain ⟨s13, c13, q13, o13, f13, m13, p13, cc13⟩ := z0R_run (p := p) (ω := ω) h1 (K := n)
    (by omega) (dst := cr (n + n)) (da := fun j => n + n + j)
    (fun st j hj h => cr_eval h (by omega)) s12
  have q14a := zero40_run (p := p) (ω := ω) s13 h1
  obtain ⟨s14, c14, q14, v14, f14, m14, p14, cc14⟩ := acc_run (p := p) (ω := ω) h1 G T
    (by omega) (by omega) (by omega) (by simp [aU]; omega) (by simp [aV, aU]; omega)
    (by simp [aO, aV, aU]; omega) (AU := aU n Lg) (AV := aV n m Lg) (AO := aO n m Lg) (RB := RB)
    m 0 { s13 with regs := Function.update s13.regs 40 0 } (by omega) (by simp)
    (fun a => by
      simp only [m13]
      refine ⟨?_, ?_, ?_⟩
      · rw [(hq12 a a.2).1]; simp [hU]
      · rw [(hq12 a a.2).2]; simp [hV]
      · rw [ha12 a a.2]; simp [hU, hV])
    (fun a => by
      show s13.rmem (RB + a) = _
      rw [f13 _ (fun i hi => by omega), hrm12 _ (by omega)]
      show s10.rmem (RB + a) = _
      rw [rm10, rm9, rm8, hr7 _ (by omega)]; exact hC0 a)
    (fun u => by
      show s13.rmem (n + n + u) = _
      rw [o13 u u.2, valK_zero])
  -- 10. the order back to `[0, n)`
  obtain ⟨s15, c15, q15, o15, f15, -, rm15, p15, cc15⟩ := cp0_run (p := p) (ω := ω) h1 (K := n)
    (by omega) (src := cr L.E0) (dst := cr 0) (sa := fun j => L.E0 + j) (da := fun j => 0 + j)
    (fun st j hj h => cr_eval h (by omega)) (fun st j hj h => cr_eval h (by omega))
    (fun i j hi hj h => by omega) (fun i j hi hj => by omega) s14
  have hi14 : ∀ x, 2 ^ w₀ ≤ x → s14.mem x = s7.mem x := fun x hx => by
    rw [m14]; show s13.mem x = _
    rw [m13, hm12 x hx]; show s10.mem x = _
    rw [f10 _ (fun j _ => by simp [aV, aU]; omega), f9 _ (fun j _ => by simp [aU]; omega),
      f8 _ (fun j _ => by omega)]
  -- 11. the reverse pass (subtree sums, word size `w₀`)
  obtain ⟨c16, q16, cc16⟩ := asg_run (p := p) (ω := ω) [(1, n), (0, n)] s15 (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp <;> omega)
  set s16 : State := { s15 with regs := applyRegs [(1, n), (0, n)] s15.regs }
  have hLay16 : TreeDP.Layout T σ s16 := by
    refine ⟨by simp [s16, applyRegs], fun j hj => ?_, fun v => ?_⟩
    · show s15.mem j = _
      have h15 := o15 j hj
      simp only [zero_add] at h15
      rw [h15, hi14 _ (by omega), e7 j hj]
    · show s15.mem (n + v) = _
      rw [f15 _ (fun i _ => by have := v.2; omega), m14]
      show s13.mem _ = _
      rw [m13]; exact hTr12.2.1 v
  obtain ⟨s17, c17, q17, ⟨-, hS17⟩, cc17, hm17, hrm17, hp17⟩ :=
    lift_low (p := p) (ω := ω) hle (TreeDP.revLoop_triple (T := T) (σ := σ) (w := w₀) (p := p)
      (ω := ω) (by omega) (valK G T m) hTopo) (fun o x h => h.1) lowB_rev nfl_rev (st := s16)
      ⟨hLay16, by simp [s16, applyRegs], fun x => by
        show s15.rmem _ = _
        rw [rm15]; exact v14 x⟩
  -- 12. the values to `AB`
  obtain ⟨s18, c18, q18, o18, f18, -, m18, p18, cc18⟩ := cp0R_run (p := p) (ω := ω) h1 (K := n)
    (by omega) (src := cr (n + n)) (dst := cr L.AB) (sa := fun j => n + n + j)
    (da := fun j => L.AB + j)
    (fun st j hj h => cr_eval h (by omega)) (fun st j hj h => cr_eval h (by omega))
    (fun i j hi hj h => by omega) (fun i j hi hj => by omega) s17
  -- 13. the parameter registers
  obtain ⟨c19, q19, cc19⟩ := asg_run (p := p) (ω := ω) (regList n m L RB) s18 (by
    intro x hx
    simp only [regList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only; omega)
  set s19 : State := { s18 with regs := applyRegs (regList n m L RB) s18.regs }
  -- the high memory at the end
  have hiE : ∀ x, 2 ^ w₀ ≤ x → s19.mem x = s7.mem x := fun x hx => by
    show s18.mem x = _
    rw [m18, hm17 x hx]; show s15.mem x = _
    rw [f15 _ (fun i _ => by omega), hi14 x hx]
  have hrE : ∀ x, 2 ^ w₀ ≤ x → (x < L.AB ∨ L.AB + n ≤ x) → s19.rmem x = st0.rmem x :=
    fun x hx hx' => by
      show s18.rmem x = _
      rw [f18 x (fun i _ => by omega), hrm17 x hx]; show s15.rmem x = _
      rw [rm15, f14 x (Or.inr (by omega))]; show s13.rmem x = _
      rw [f13 x (fun i _ => by omega), hrm12 x hx]; show s10.rmem x = _
      rw [rm10, rm9, rm8, hr7 x hx]
  have hp19 : s19.pos = st0.pos := by
    show s18.pos = _
    rw [p18, hp17]; show s15.pos = _
    rw [p15, p14]; show s13.pos = _
    rw [p13, hp12]; show s10.pos = _
    rw [p10, p9, p8, p7, hp6]; show s4.pos = _
    rw [p4, hp3]; show s1.pos = _
    rw [p1]
  refine ⟨s19, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq (q9.seq
    (q10.seq (q11.seq (q12.seq (q13.seq ((q14a.seq q14).seq (q15.seq (q16.seq (q17.seq
    (q18.seq q19))))))))))))))))), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun v => ?_, fun a => ⟨?_, ?_⟩, fun a => ?_, ?_⟩, fun v => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | (simp [s19, regList, applyRegs]; done)
    | skip
  · rw [hiE _ (by omega), hi7 _ (by omega) (by omega) (by omega)]; exact hP0 v
  · rw [hiE _ (by omega), hi7 _ (by omega) (by omega) (by omega)]; exact (hE0 a).1
  · rw [hiE _ (by omega), hi7 _ (by omega) (by omega) (by omega)]; exact (hE0 a).2
  · rw [hrE _ (by omega) (by omega)]; exact hC0 a
  · rw [hp19]; exact hpos0
  · rw [hiE _ (by omega)]; exact dep7 v
  · rw [hiE _ (by omega), hi7 _ (by omega) (by omega) (by omega)]
    exact (hT0 v (by have := v.2; omega)).2.1
  · show s18.rmem (L.AB + v) = _
    rw [o18 v v.2, hS17 v]
    exact subtree_val G T v
  · unfold midCost
    simp only [Expr.size, cr, cr2, List.length_cons, List.length_nil, regList, hlreg] at *
    omega

end Mid

/-! ## The fast preparation -/

section Prep

open Alg1Full Pipeline
open Selection (Addr)

/-- **The fast preparation**: `prep` with phases 2–3 replaced by `midF`. -/
def prepF (n m : ℕ) (L : Addr) (RB Lg : ℕ) : Stmt :=
  .seq (setRegs n m L RB) (.seq Alg1Full.initLoop (.seq (midF n m L RB Lg)
    (.seq (.assign 45 (.const 0)) (.seq muLoop (.seq (.assign 1 (.const 0))
    (.seq coinLoop (finRegs n m)))))))

/-- The cost bound of `prepF`: `O((n + m) Lg)`. -/
def prepFCost (n m Lg : ℕ) : ℕ := midCost n m Lg + muCost n + coinCost m + n * 34 + 100

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {L : Addr}
variable {RB a₀ Lg w₀ : ℕ} {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **The fast preparation is a drop-in replacement for `prep`**: the same pre- and
postcondition as `Alg1Full.prep_triple`, at cost `prepFCost n m Lg = O((n + m) Lg)`. -/
theorem prepF_triple (pl : PLay n m L RB w) (fl : FLay n m L RB Lg w₀ w)
    (hT : (univ : Finset T.TEdge).Nonempty) :
    Triple w p ω (PIn G T L RB a₀) (prepF n m L RB Lg)
      (fun o s => o = .normal ∧ PostP G T L RB a₀ (retained G T hT) s) (prepFCost n m Lg) := by
  have hw := pl.sel.hw; have e0 := pl.sel.e0; have hC := pl.hC
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hm : m < 2 ^ w := by have := pl.sel.eb; omega
  set μ := retained G T hT with hμ
  have hmid : Triple w p ω (I1 G T L RB a₀ 0) (midF n m L RB Lg)
      (fun o s => o = .normal ∧ (Base G T L RB a₀ s ∧ Tabs G T L s ∧ s.regs 1 = 0))
      (midCost n m Lg) := by
    intro st hst
    obtain ⟨st', c, ⟨N, he⟩, hB, hTb, h1, hc⟩ := midF_run (p := p) (ω := ω) pl fl st hst
    exact ⟨N, .normal, st', c, he, ⟨rfl, hB, hTb, h1⟩, hc⟩
  have h2 := asg (w := w) (p := p) (ω := ω)
    (P := fun s => Base G T L RB a₀ s ∧ Tabs G T L s ∧ s.regs 1 = 0)
    (Q := I4 G T L RB a₀ n) (r := 45) (c := 0) (by omega) fun s ⟨hB, hT4, h1⟩ =>
      ⟨le_rfl, by simp [h1], hB.upd (by omega) 0, hT4, by
        have : ¬ Ex45 T 0 := fun ⟨v, hv, _⟩ => by omega
        simp [Selection.ind, this], fun ⟨v, hv, _⟩ => absurd hv (by omega)⟩
  have b45 : Triple w p ω (I4 G T L RB a₀ 0) (.assign 1 (.const 0))
      (fun o s => o = .normal ∧ I5 G T L RB a₀ μ m s) 2 :=
    asg (by omega) fun s ⟨_, _, hB, hT4, _, hmin⟩ => by
      have hE : Ex45 T (n - 0) := by
        obtain ⟨e, _⟩ := hT
        exact ⟨e.1, by have := e.1.2; omega, e.2⟩
      have hmu : s.rregs 77 = μ := by
        obtain ⟨⟨v, _, hvr, hx⟩, hall⟩ := hmin hE
        rw [hμ, retained]
        apply le_antisymm
        · exact Finset.le_inf' _ _ fun e _ => by
            rw [A_eq_cutCap G T e]; exact hall e.1 (by have := e.1.2; omega) e.2
        · calc univ.inf' hT (treePathSystem G T).A ≤ (treePathSystem G T).A ⟨v, hvr⟩ :=
                Finset.inf'_le _ (mem_univ _)
            _ = s.rregs 77 := by rw [A_eq_cutCap G T, hx]
      exact ⟨le_rfl, by simp, hB.upd (by omega) 0, hT4, hmu, fun a ha => absurd ha (by omega)⟩
  have bfin : Triple w p ω (I5 G T L RB a₀ μ 0) (finRegs n m)
      (fun o s => o = .normal ∧ PostP G T L RB a₀ μ s) 14 := by
    apply X_of
    rintro s ⟨_, _, hB, hT5, h77, hcoin⟩
    refine X_fin (X_seq (X_assign (r := 4) (ev_const (c := 0) (by omega)))
      (X_seq (X_assign (r := 5) (ev_const (c := m) hm))
      (X_seq (X_assign (r := 6) (ev_const (c := 0) (by omega)))
      (X_seq (X_assign (r := 7) (ev_const (c := 200 * (m + n)) hC))
      (X_assign (r := 8) (ev_const (c := 0) (by omega))))))) ?_ (by simp [Expr.size])
    refine ⟨rfl, Base.frame hB (fun i hi hi' => ?_) (fun _ => rfl) (fun _ _ _ => rfl)
      (fun _ => rfl) rfl, hT5, h77, fun a => hcoin a (by have := a.2; omega), by simp, by simp,
      by simp, by simp, by simp⟩
    simp [show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega,
      show i ≠ 8 by omega]
  have hcoin := triple_seq (coinLoop_triple (w := w) (p := p) (ω := ω) (G := G) (T := T)
    (a₀ := a₀) pl μ) bfin
  have hmu := triple_seq (muLoop_triple (w := w) (p := p) (ω := ω) (G := G) (T := T) (a₀ := a₀) pl)
    (triple_seq b45 hcoin)
  have hd := triple_seq hmid (triple_seq h2 hmu)
  have hi := triple_seq (Alg1Full.initLoop_triple (w := w) (p := p) (ω := ω) (G := G) (T := T)
    (a₀ := a₀) pl) hd
  have hall := triple_seq (setRegs_triple (w := w) (p := p) (ω := ω) (G := G) (T := T)
    (a₀ := a₀) pl) hi
  exact triple_conseq hall (fun s hs => hs) (fun o s h => h)
    (by unfold prepFCost; omega)

end Prep

/-! ## Algorithm 1 with the fast preparation -/

section Final

open Alg1Full Pipeline Selection

/-- **Algorithm 1 from the graph and the tree, with the fast preparation.** -/
def alg1FullF (n m : ℕ) (L : Addr) (F0 CB RB Lg : ℕ) : Stmt :=
  .seq (prepF n m L RB Lg) (Alg1.alg1 n m L.PB L.OB F0 CB L.EB RB)

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)} {L : Addr}
variable {F0 CB RB a₀ w₀ w₁ w Lg : ℕ} {p : Program}

/-- **Algorithm 1 on the machine, from the graph and the tree.** From a state holding only the
tree's parent array, the edge ends and the capacities, `prepF; alg1` halts for every bit stream,
within `prepFCost n m Lg + alg1Cost n m + 1` operations, with Algorithm 1's output on the shared
stream (for the coin parameters `R` that `prep` wrote, which are exactly those of (2)) in real
register `78`. -/
theorem alg1FullF_correct (hT : (univ : Finset T.TEdge).Nonempty) (fl : FLay n m L RB Lg w₁ w)
    (lay : Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w) {S0 : State}
    (hS0 : PIn G T L RB a₀ S0) :
    ∃ R : ℕ → ℝ, (∀ a : Fin m, xOf R a = (treePathSystem G T).coinNum (retained G T hT) a ∧
        DOf R a = 2 * retained G T hT) ∧
      ∀ ω : ℕ → Bool, ∃ N st' c, exec w p ω N (alg1FullF n m L F0 CB RB Lg) S0 =
          some (.normal, st', c) ∧ c ≤ prepFCost n m Lg + Alg1.alg1Cost n m + 1 ∧
        st'.rregs 78 = outputVec G T hT (sharedVec (R := R) (a₀ := a₀) (Equiv.refl (Fin m)) ω) := by
  obtain ⟨N1, o1, S, c1, he1, ⟨rfl, hpost⟩, hc1⟩ :=
    prepF_triple (p := p) (ω := fun _ => false) (a₀ := a₀) pl fl hT S0 hS0
  have hpos : S.pos = S0.pos := by rw [hpost.1.2.2.2.2, hS0.2.2.2]
  have hwin := (exec_window (fun _ => false) N1 _ S0 _ S c1 he1).2
  have he : ∀ ω, exec w p ω N1 (prepF n m L RB Lg) S0 = some (.normal, S, c1) :=
    fun ω => hwin ω (fun i h1 h2 => by omega)
  have hcoin := hpost.2.2.2.1
  refine ⟨S.rmem, fun a => ⟨?_, ?_⟩, fun ω => ?_⟩
  · rw [xOf, PathSystem.coinNum, (hcoin a).1, two_mul]; rfl
  · rw [DOf, (hcoin a).2, two_mul]
  · obtain ⟨N2, st', c2, he2, hc2, h78⟩ := Alg1.alg1_correct (p := p) hT lay (Alg1Full.pre_of_post pl hT hpost)
      (Ar := fun v => G.cutCap (T.sub v)) (fun v => (hpost.2.1 v).2.2) hpost.1.2.2.2.1
      (T.depth T.root) (fun v => Nat.sub_add_cancel (LCA.depth_root_le T v))
      (fun v hv => (A_eq_cutCap G T ⟨v, hv⟩).symm) ω
    have h1 : Triple w p ω (· = S0) (prepF n m L RB Lg) (fun o x => o = .normal ∧ x = S) c1 :=
      fun st hst => ⟨N1, .normal, S, c1, by subst hst; exact he ω, ⟨rfl, rfl⟩, le_rfl⟩
    have h2 : Triple w p ω (· = S) (Alg1.alg1 n m L.PB L.OB F0 CB L.EB RB)
        (fun o x => o = .normal ∧ x.rregs 78 =
          outputVec G T hT (sharedVec (R := S.rmem) (a₀ := a₀) (Equiv.refl (Fin m)) ω)) c2 :=
      fun st hst => ⟨N2, .normal, st', c2, by subst hst; exact he2, ⟨rfl, h78⟩, le_rfl⟩
    obtain ⟨N, o, st'', c, hex, ⟨rfl, h⟩, hc⟩ := triple_seq h1 h2 S0 rfl
    exact ⟨N, st'', c, hex, by omega, h⟩

/-- **Theorem 5.1 for the full machine program.** If `λ > 0` and some minimum cut crosses at most
two tree edges, then with probability `> 1/10` the program `prepF; alg1`, started from just the
parent array, the edge ends and the capacities, halts with `λ` in real register `78`. -/
theorem alg1FullF_theorem_5_1 (hT : (univ : Finset T.TEdge).Nonempty) (fl : FLay n m L RB Lg w₁ w) (hpos : 0 < G.minCut)
    {C : Finset (Fin n)} (hC : G.IsMinCut C) (hB : (treeBoundary T C).card ≤ 2)
    (lay : Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w) {S0 : State}
    (hS0 : PIn G T L RB a₀ S0) :
    ENNReal.ofReal (1 / 10) < coins {ω | ∃ N st' c,
      exec w p ω N (alg1FullF n m L F0 CB RB Lg) S0 = some (.normal, st', c) ∧
        st'.rregs 78 = G.minCut} := by
  obtain ⟨R, hR, hrun⟩ := alg1FullF_correct (p := p) hT fl lay pl hS0
  refine lt_of_lt_of_le (theorem_5_1_shared (R := R) (a₀ := a₀) hT hpos hC hB
    (Equiv.refl (Fin m)) hR) (MeasureTheory.measure_mono fun ω hω => ?_)
  obtain ⟨N, st', c, he, -, h78⟩ := hrun ω
  exact ⟨N, st', c, he, h78.trans hω⟩

end Final

end

end ExactMinCut.Section05.PrepFast

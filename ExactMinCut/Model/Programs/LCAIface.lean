import Mathlib
import ExactMinCut.Model.Programs.OfflineLCA

/-!
# An interface for offline least-common-ancestor programs

Paper reference: §5.1 and Lemma 5.7 use least common ancestors "preprocessed in linear time
[10, §5]". The verified programs that need them (`Section05/PrepFast.lean`, the linear candidate
evaluation) should not depend on one implementation. `LCAImpl` packages a program (depending on
the vertex count), its scratch size and cost, and its specification in the layout of
`LCAProgram.Tree` / `OffLCA.offLCA_triple`:

* input: `LCA.Tree T` (register `1 = n`, parents at `n + v`, relative depths at `2n + v`), queries
  `(U i, V i)` at `AU + i`, `AV + i` for `i < q`, registers `4–8 = AU, AV, AO, q, SB`, scratch
  `[SB, SB + work n)` above `3n`;
* output: the tree layout and the queries intact, `mem (AO + i) = lca (U i) (V i)`, cost
  `≤ cost n q`.

`offLCAImpl`: binary lifting (`OffLCA.offLCA` after setting register `9 = ⌊log₂ n⌋ + 1`), with
`work n = (⌊log₂ n⌋ + 1) n` and `cost n q = 41 (⌊log₂ n⌋ + 1) n + q (120 (⌊log₂ n⌋ + 1) + 144) + 23`.
A linear-time implementation is a value of the same structure with `cost n q = O(n + q)`.
-/

namespace ExactMinCut.Model.Programs.LCAIface

open ExactMinCut.Model ExactMinCut.Graph

/-- The precondition of an offline LCA program. -/
def Pre {n : ℕ} (T : RootedTree (Fin n)) (SB AU AV AO q : ℕ) (U V : ℕ → Fin n)
    (st : State) : Prop :=
  LCA.Tree T st ∧ st.regs 4 = AU ∧ st.regs 5 = AV ∧ st.regs 6 = AO ∧ st.regs 7 = q ∧
    st.regs 8 = SB ∧ ∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i

/-- The postcondition of an offline LCA program. -/
def Post {n : ℕ} (T : RootedTree (Fin n)) (AU AV AO q : ℕ) (U V : ℕ → Fin n)
    (o : Outcome) (st : State) : Prop :=
  o = .normal ∧ LCA.Tree T st ∧ (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
    ∀ i < q, st.mem (AO + i) = T.lca (U i) (V i)

/-- **An offline LCA implementation.** -/
structure LCAImpl where
  /-- The program for `n` vertices. -/
  prog : ℕ → Stmt
  /-- Scratch cells needed above `SB`. -/
  work : ℕ → ℕ
  /-- The cost bound for `n` vertices and `q` queries. -/
  cost : ℕ → ℕ → ℕ
  /-- The specification. -/
  spec : ∀ {w : ℕ} {p : Program} {ω : ℕ → Bool} {n : ℕ} (T : RootedTree (Fin n))
    {SB AU AV AO q : ℕ} (U V : ℕ → Fin n), 0 < n → 3 * n ≤ SB → SB + work n ≤ AU →
    AU + q ≤ AV → AV + q ≤ AO → AO + q < 2 ^ w →
    Triple w p ω (Pre T SB AU AV AO q U V) (prog n) (Post T AU AV AO q U V) (cost n q)

/-- Binary lifting with `⌊log₂ n⌋ + 1` levels. -/
def offProg (n : ℕ) : Stmt := .seq (.assign 9 (.const (Nat.log 2 n + 1))) OffLCA.offLCA

/-- **The binary-lifting implementation** (`OffLCA.offLCA_triple_log`). -/
def offLCAImpl : LCAImpl where
  prog := offProg
  work n := (Nat.log 2 n + 1) * n
  cost n q := 41 * ((Nat.log 2 n + 1) * n) + q * (120 * (Nat.log 2 n + 1) + 144) + 23
  spec := by
    intro w p ω n T SB AU AV AO q U V hn hSB hAU hAV hAO hw
    have hLg : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) * n := Nat.le_mul_of_pos_right _ hn
    have hLgw : Nat.log 2 n + 1 < 2 ^ w := by omega
    have h1 : Triple w p ω (Pre T SB AU AV AO q U V) (.assign 9 (.const (Nat.log 2 n + 1)))
        (fun o st => o = .normal ∧ (LCA.Tree T st ∧ st.regs 4 = AU ∧ st.regs 5 = AV ∧
          st.regs 6 = AO ∧ st.regs 7 = q ∧ st.regs 8 = SB ∧ st.regs 9 = Nat.log 2 n + 1 ∧
          ∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i)) 2 := by
      refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
        (by simp [Expr.size])
      obtain ⟨hT, h4, h5, h6, h7, h8, hq⟩ := hst
      refine ⟨Nat.log 2 n + 1, by simp [Expr.eval, hLgw], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hq⟩
      · exact LCA.tree_upd hT (by norm_num) _
      · simpa using h4
      · simpa using h5
      · simpa using h6
      · simpa using h7
      · simpa using h8
      · simp
    have h2 := OffLCA.offLCA_triple_log (T := T) (w := w) (p := p) (ω := ω) (UPB := SB)
      (AU := AU) (AV := AV) (AO := AO) (q := q) hSB hAU hAV hAO hw hLgw hn U V
    exact triple_conseq (triple_seq h1 h2) (fun st h => h) (fun o st h => h) (by omega)

end ExactMinCut.Model.Programs.LCAIface

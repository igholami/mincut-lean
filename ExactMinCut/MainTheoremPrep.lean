import Mathlib
import ExactMinCut.MainTheoremRooting
import ExactMinCut.Model.Programs.KKTVerify
import ExactMinCut.Section06.ScaleChain

/-!
# The oracle's start state on the machine

Paper reference: §5.5 (Algorithm 1 runs on a rooted spanning tree), §10.4 (the trials).

`MainTheoremRooting.machine_oracle_finalR` assumed the oracle's start state `PIn G (ρ.tree T) …`
(parent array of a rooting of the trial tree, edge array, capacities, stream position). This file
writes the machine program that builds that state from the recursion's output and discharges the
hypothesis.

**(a) Compaction** (`compProg`, `compProg_triple`). From the flags `[f ∈ T]` at `REC + f` and the
edge array of `G` at `EB`, write the ends of the edges of `T`, in increasing order, at `0, 1, …`.
Cost `≤ 54 m + 11`. Combinatorics: `cnt T j = |{f ∈ T : f < j}|` (the compacted index), `sel T i`
(the `i`-th edge of `T`), `compG T G` (the compacted graph). `compG_forest`: if `T` is a spanning
tree, the compacted graph is a forest (indeed a spanning tree).

**(b) Rooting.** `Model.Programs.RootF.rootForest` (depth-first search, verified, cost
`≤ 600 n + 640 m + 60`), run inside the low address range `< 2^{w₀}`
(`KKTV.rootForest_frame`: everything at addresses `≥ 2^{w₀}`, the real memory and the registers
`≥ 18` survive).

**(c) Copy** (`DepthProgram.copyProg`) of the parent array to `PB`.

* `prepProg`, **`prep_run`**: from the flags of a spanning tree `T` and the edge array, the program
  halts on every stream within `prepCostP n m = 694 m + 622 n + 120` operations. Real memory,
  stream position and the edge array are unchanged. At `PB` it leaves the parent array of a rooted
  tree `T'` (root `0`) that crosses every vertex set at most as often as `T`.

**(d) Rooting property** (`bd_of_post`). From `rootForest`'s postcondition: every flagged vertex
is a non-root with a parent edge joining it to its parent, and every compacted edge is the parent
edge of exactly one flagged vertex. There are `n − 1` compacted edges, so every non-root vertex is
flagged. Hence `v ↦ sel T (parent edge of v)` injects the tree edges crossing `S` into
`T ∩ δ(S)`. The injectivity is lifted through the compaction by `sel_injective`.

**(e) Fallback and the main theorem.** `fixT` replaces a non-spanning flag set by the recursion's
tree on the all-`false` stream. On a connected graph that is a spanning tree by the hypothesis
`htrsp` on `tr` (the recursion returns spanning trees). `oStP` is the program's final state
(`runSt`; the program reads no bits). `prepTree` is the rooted tree it wrote (fallback: a star).
`prep_pin` is `PIn` for it.
* **`machine_oracle_final_prog`**: the complete procedure in which every trial runs the machine
  recursion (tree map `tr`), the start-state program and the machine's Algorithm 1. The work is
  their realized cost (truncated recursion cost + start-state cost `≤ prepCostP` + oracle cost
  `≤ prepCost + alg1Cost + 1`). Output always a cut capacity `≥ λ`; equal to `λ` with probability
  `> 2/3 + 2/75 − B·ε`. Disconnected graphs return `0 = λ`.
* `oStP_trial`: on the trials, the oracle's start state is literally the program's output on the
  recursion's output state.

**Remaining hypotheses.** The recursion's output state `ι T` (flags, edge array, capacities,
position: `PrepIn`) and that `tr` returns spanning trees on connected graphs (`htrsp`). The layout
inequalities (`2m + 4n ≤ B`, `B + 3n + 2m + 2 < 2^{w₀} ≤ REC, EB, PB`, top addresses `< 2^w`).
The closeness `hclose`.
-/

namespace ExactMinCut.MachineMain.Prep

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Model
  ExactMinCut.Model.Programs
open scoped ENNReal

noncomputable section

/-! ### (a) Compaction: the combinatorics -/

section Comb

variable {n m : ℕ} (T : Finset (Fin m))

/-- The number of edges of `T` below `j`: the compacted index of edge `j`. -/
def cnt (j : ℕ) : ℕ := (T.filter fun g : Fin m => (g : ℕ) < j).card

lemma cnt_zero : cnt T 0 = 0 := by simp [cnt]

lemma cnt_succ {j : ℕ} (hj : j < m) :
    cnt T (j + 1) = cnt T j + if (⟨j, hj⟩ : Fin m) ∈ T then 1 else 0 := by
  unfold cnt
  have hset : T.filter (fun g : Fin m => (g : ℕ) < j + 1) =
      T.filter (fun g : Fin m => (g : ℕ) < j) ∪ T.filter (fun g : Fin m => g = ⟨j, hj⟩) := by
    ext g; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hg, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
      · exact Or.inl ⟨hg, h⟩
      · exact Or.inr ⟨hg, Fin.ext h⟩
    · rintro (⟨hg, h⟩ | ⟨hg, rfl⟩)
      · exact ⟨hg, by omega⟩
      · exact ⟨hg, by simp⟩
  have hdisj : Disjoint (T.filter fun g : Fin m => (g : ℕ) < j)
      (T.filter fun g : Fin m => g = ⟨j, hj⟩) := by
    rw [disjoint_filter]; rintro g - h rfl; simp at h
  rw [hset, card_union_of_disjoint hdisj, filter_eq' T]
  split_ifs <;> simp

lemma cnt_le (j : ℕ) : cnt T j ≤ T.card := card_le_card (filter_subset _ _)

lemma cnt_m : cnt T m = T.card := by
  unfold cnt; congr 1; ext g; simp

lemma cnt_lt_of_mem {f : Fin m} (hf : f ∈ T) : cnt T f < T.card := by
  refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
  have := h hf
  simp at this

lemma cnt_strict {f g : Fin m} (hf : f ∈ T) (hfg : (f : ℕ) < g) : cnt T f < cnt T g := by
  refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  · have := h (mem_filter.2 ⟨hf, hfg⟩)
    simp at this

lemma cnt_injOn {f g : Fin m} (hf : f ∈ T) (hg : g ∈ T) (h : cnt T f = cnt T g) : f = g := by
  rcases lt_trichotomy (f : ℕ) g with hlt | heq | hgt
  · have := cnt_strict T hf hlt; omega
  · exact Fin.ext heq
  · have := cnt_strict T hg hgt; omega

lemma exists_sel (i : Fin T.card) : ∃ f ∈ T, cnt T f = i := by
  have himg : T.image (fun f : Fin m => cnt T f) = range T.card := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (cnt_lt_of_mem T hf)
    · rw [card_range, card_image_of_injOn fun f hf g hg h => cnt_injOn T hf hg h]
  have : (i : ℕ) ∈ T.image (fun f : Fin m => cnt T f) := by rw [himg]; exact mem_range.2 i.2
  obtain ⟨f, hf, he⟩ := mem_image.1 this
  exact ⟨f, hf, he⟩

/-- The `i`-th edge of `T` in increasing order. -/
def sel (i : Fin T.card) : Fin m := Classical.choose (exists_sel T i)

lemma sel_mem (i : Fin T.card) : sel T i ∈ T := (Classical.choose_spec (exists_sel T i)).1

lemma cnt_sel (i : Fin T.card) : cnt T (sel T i) = i := (Classical.choose_spec (exists_sel T i)).2

lemma sel_cnt {f : Fin m} (hf : f ∈ T) : sel T ⟨cnt T f, cnt_lt_of_mem T hf⟩ = f :=
  cnt_injOn T (sel_mem T _) hf (by rw [cnt_sel])

lemma sel_injective : Function.Injective (sel T) := by
  intro i j h
  have := congrArg (fun x : Fin m => cnt T (x : ℕ)) h
  simp only [cnt_sel] at this
  exact Fin.ext this

variable (G : Multigraph (Fin n) (Fin m))

/-- The compacted graph: the edges of `T`, in increasing order. -/
def compG : Multigraph (Fin n) (Fin T.card) where
  ends := fun j => G.ends (sel T j)
  cap := fun _ => 1
  cap_nonneg := fun _ => zero_le_one

lemma compG_joined_iff {u v : Fin n} : (compG T G).Joined univ u v ↔ G.Joined T u v := by
  have hrel : (fun a b => ∃ e ∈ (univ : Finset (Fin T.card)),
      (compG T G).ends e = (a, b) ∨ (compG T G).ends e = (b, a)) =
      (fun a b => ∃ e ∈ T, G.ends e = (a, b) ∨ G.ends e = (b, a)) := by
    funext a b
    apply propext
    constructor
    · rintro ⟨e, -, h⟩; exact ⟨sel T e, sel_mem T e, h⟩
    · rintro ⟨e, he, h⟩
      refine ⟨⟨cnt T e, cnt_lt_of_mem T he⟩, mem_univ _, ?_⟩
      show G.ends (sel T _) = _ ∨ G.ends (sel T _) = _
      rw [sel_cnt T he]; exact h
  unfold Multigraph.Joined
  rw [hrel]

/-- **The compacted graph of a spanning tree is a forest.** -/
lemma compG_forest (hT : G.IsSpanningTree T) : (compG T G).IsForest univ := by
  refine IsSpanningTree.isForest ⟨fun u v => (compG_joined_iff T G).2 (hT.1 u v), ?_, ?_⟩
  · intro e _; exact hT.2.1 _ (sel_mem T e)
  · rw [card_univ, Fintype.card_fin]; exact hT.2.2

end Comb

/-! ### (a) Compaction: the program -/

section Compact

/-- Registers: `40 = j`, `41 = c` (edges written), `42 = m`, `43 = REC`, `44 = EB`. -/
def eFlag : Expr := .bin .eq (.load (.bin .add (.reg 43) (.reg 40))) (.const 1)
def eE1 : Expr := .load (.bin .add (.reg 44) (.bin .add (.reg 40) (.reg 40)))
def eE2 : Expr := .load (.bin .add (.bin .add (.reg 44) (.bin .add (.reg 40) (.reg 40))) (.const 1))
def eA1 : Expr := .bin .add (.reg 41) (.reg 41)
def eA2 : Expr := .bin .add (.bin .add (.reg 41) (.reg 41)) (.const 1)

/-- Copy the ends of edge `j` to slot `c`, and advance `c`. -/
def cCopy : Stmt :=
  .seq (.store eA1 eE1) (.seq (.store eA2 eE2) (.assign 41 (.bin .add (.reg 41) (.const 1))))

/-- One edge: if flagged, copy it. -/
def cBody : Stmt := .seq (.cond eFlag cCopy .nop) (.assign 40 (.bin .add (.reg 40) (.const 1)))

/-- **Compaction**: the flagged edges' ends, in increasing order, at `0, 1, …`. -/
def compProg : Stmt :=
  .seq (.assign 40 (.const 0)) (.seq (.assign 41 (.const 0))
    (.loop (.bin .lt (.reg 40) (.reg 42)) cBody))

variable {n m : ℕ} (T : Finset (Fin m)) (G : Multigraph (Fin n) (Fin m))

/-- The compacted edge array. -/
def cmpv (a : ℕ) : ℕ :=
  if h : a / 2 < T.card then
    (if a % 2 = 0 then ((G.ends (sel T ⟨a / 2, h⟩)).1 : ℕ) else ((G.ends (sel T ⟨a / 2, h⟩)).2 : ℕ))
  else 0

lemma cmpv_even {c : ℕ} (hc : c < T.card) : cmpv T G (2 * c) = (G.ends (sel T ⟨c, hc⟩)).1 := by
  unfold cmpv
  have h1 : 2 * c / 2 = c := by omega
  have h2 : 2 * c % 2 = 0 := by omega
  simp only [h1, h2, hc, dite_true, ite_true]

lemma cmpv_odd {c : ℕ} (hc : c < T.card) : cmpv T G (2 * c + 1) = (G.ends (sel T ⟨c, hc⟩)).2 := by
  unfold cmpv
  have h1 : (2 * c + 1) / 2 = c := by omega
  have h2 : (2 * c + 1) % 2 = 1 := by omega
  simp only [h1, h2, hc, dite_true]
  rfl

/-- The compaction invariant after `j` edges. -/
def CI (REC EB : ℕ) (M0 : ℕ → ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 40 = j ∧ st.regs 42 = m ∧ st.regs 41 = cnt T j ∧ st.regs 43 = REC ∧ st.regs 44 = EB ∧
    ∀ a, st.mem a = if a < 2 * cnt T j then cmpv T G a else M0 a

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {REC EB : ℕ} {M0 : ℕ → ℕ}


lemma eval_eFlag {x : State} {REC j : ℕ} (h43 : x.regs 43 = REC) (h40 : x.regs 40 = j)
    (hw1 : 1 < 2 ^ w) (hRj : REC + j < 2 ^ w) :
    eFlag.eval w x = some (if x.mem (REC + j) = 1 then 1 else 0) := by
  by_cases h : x.mem (REC + j) = 1
  · simp [eFlag, Expr.eval, BinOp.eval, h43, h40, hRj, hw1, h]
  · simp [eFlag, Expr.eval, BinOp.eval, h43, h40, hRj, hw1, h]

lemma eval_eE1 {x : State} {EB j : ℕ} (h44 : x.regs 44 = EB) (h40 : x.regs 40 = j)
    (hjj : j + j < 2 ^ w) (hE : EB + (j + j) < 2 ^ w) :
    eE1.eval w x = some (x.mem (EB + (j + j))) := by
  simp [eE1, Expr.eval, BinOp.eval, h44, h40, hjj, hE]

lemma eval_eE2 {x : State} {EB j : ℕ} (h44 : x.regs 44 = EB) (h40 : x.regs 40 = j)
    (hjj : j + j < 2 ^ w) (hE : EB + (j + j) < 2 ^ w) (hE1 : EB + (j + j) + 1 < 2 ^ w) :
    eE2.eval w x = some (x.mem (EB + (j + j) + 1)) := by
  have h1 : (1 : ℕ) < 2 ^ w := by omega
  simp [eE2, Expr.eval, BinOp.eval, h44, h40, hjj, hE, hE1, h1]

lemma eval_eA1 {x : State} {c : ℕ} (h41 : x.regs 41 = c) (hcc : c + c < 2 ^ w) :
    eA1.eval w x = some (c + c) := by
  simp [eA1, Expr.eval, BinOp.eval, h41, hcc]

lemma eval_eA2 {x : State} {c : ℕ} (h41 : x.regs 41 = c) (hcc : c + c < 2 ^ w)
    (hcc1 : c + c + 1 < 2 ^ w) : eA2.eval w x = some (c + c + 1) := by
  have h1 : (1 : ℕ) < 2 ^ w := by omega
  simp [eA2, Expr.eval, BinOp.eval, h41, hcc, hcc1, h1]

theorem cBody_T (hw1 : 1 < 2 ^ w) (hREC : 2 * m ≤ REC) (hEB : 2 * m ≤ EB)
    (hRw : REC + m < 2 ^ w) (hEw : EB + 2 * m < 2 ^ w)
    (hfl : ∀ f : Fin m, M0 (REC + f) = if f ∈ T then 1 else 0)
    (hed : ∀ f : Fin m, M0 (EB + 2 * f) = (G.ends f).1 ∧ M0 (EB + 2 * f + 1) = (G.ends f).2)
    (j : ℕ) (hj : j < m) :
    Triple w p ω (CI T G REC EB M0 j) cBody
      (fun o st => o = .normal ∧ CI T G REC EB M0 (j + 1) st) 50 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h40, h42, h41, h43, h44, hmem⟩ := hst
  set c := cnt T j with hc
  have hcm : c ≤ T.card := cnt_le T j
  have hTm : T.card ≤ m := by
    have := card_le_univ T; rwa [Fintype.card_fin] at this
  have hjw : j + 1 < 2 ^ w := by omega
  set f : Fin m := ⟨j, hj⟩
  have hsucc := cnt_succ T hj
  have hrd : ∀ a, 2 * c ≤ a → st.mem a = M0 a := fun a ha => by
    rw [hmem]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  have hflag : st.mem (REC + j) = if f ∈ T then 1 else 0 := by
    rw [hrd _ (by omega)]; exact hfl f
  have eF : eFlag.eval w st = some (if f ∈ T then 1 else 0) := by
    have hRj : REC + j < 2 ^ w := by omega
    by_cases hfT : f ∈ T
    · simp [eFlag, Expr.eval, BinOp.eval, h43, h40, hRj, hw1, hflag, hfT]
    · simp [eFlag, Expr.eval, BinOp.eval, h43, h40, hRj, hw1, hflag, hfT]
  by_cases hfT : f ∈ T
  · -- copy
    have hc1 : c + 1 = cnt T (j + 1) := by
      rw [hsucc]; simp only [show (⟨j, hj⟩ : Fin m) ∈ T from hfT, ite_true, hc]
    have hcT : c < T.card := by have := cnt_lt_of_mem T hfT; simpa [f] using this
    have hsel : sel T ⟨c, hcT⟩ = f := sel_cnt T hfT
    have hjj : j + j < 2 ^ w := by omega
    have hEjj : EB + (j + j) < 2 ^ w := by omega
    have hEjj1 : EB + (j + j) + 1 < 2 ^ w := by omega
    have hcc : c + c < 2 ^ w := by omega
    have hcc1 : c + c + 1 < 2 ^ w := by omega
    have e1 : st.mem (EB + (j + j)) = ((G.ends f).1 : ℕ) := by
      rw [hrd _ (by omega), show EB + (j + j) = EB + 2 * (f : ℕ) by simp [f]; omega]
      exact (hed f).1
    have ea1 : eA1.eval w st = some (2 * c) := by
      rw [eval_eA1 h41 hcc, two_mul]
    have ee1 : eE1.eval w st = some ((G.ends f).1 : ℕ) := by
      rw [eval_eE1 h44 h40 hjj hEjj, e1]
    set st1 : State :=
      { st with mem := Function.update st.mem (2 * c) ((G.ends f).1 : ℕ),
                touched := st.touch (2 * c) } with hst1
    have e2 : st1.mem (EB + (j + j) + 1) = ((G.ends f).2 : ℕ) := by
      show Function.update st.mem (2 * c) _ _ = _
      rw [Function.update_of_ne (by omega), hrd _ (by omega),
        show EB + (j + j) + 1 = EB + 2 * (f : ℕ) + 1 by simp [f]; omega]
      exact (hed f).2
    have ea2 : eA2.eval w st1 = some (2 * c + 1) := by
      rw [eval_eA2 (x := st1) h41 hcc hcc1, two_mul]
    have ee2 : eE2.eval w st1 = some ((G.ends f).2 : ℕ) := by
      rw [eval_eE2 (x := st1) h44 h40 hjj hEjj hEjj1, e2]
    set st2 : State :=
      { st1 with mem := Function.update st1.mem (2 * c + 1) ((G.ends f).2 : ℕ),
                 touched := st1.touch (2 * c + 1) } with hst2
    have e41 : (Expr.bin .add (.reg 41) (.const 1)).eval w st2 = some (c + 1) := by
      have : c + 1 < 2 ^ w := by omega
      show (Expr.bin .add (.reg 41) (.const 1)).eval w
        { st2 with regs := st.regs } = some (c + 1)
      simp [Expr.eval, BinOp.eval, h41, this, hw1]
    set st3 : State := { st2 with regs := Function.update st2.regs 41 (c + 1) } with hst3
    have tcopy : Triple w p ω (· = st) (.cond eFlag cCopy .nop)
        (fun o x => o = .normal ∧ x = st3) (eFlag.size + (eA1.size + eE1.size + 1 +
          ((eA2.size + eE2.size + 1) + ((Expr.bin .add (.reg 41) (.const 1)).size + 1) + 1) + 1)
          + 1) :=
      CCLin.T_condT eF (by simp [hfT]) (CCLin.T_seq (CCLin.T_store ea1 ee1)
        (CCLin.T_seq (CCLin.T_store ea2 ee2) (CCLin.T_assign e41)))
    refine triple_cost_mono (CCLin.T_seq tcopy (CCLin.T_fin (CCLin.T_assign (r := 40) (v := j + 1)
      (by simp [Expr.eval, BinOp.eval, hst3, hst2, hst1, h40, hw1, hjw])) ?_)) ?_
    · refine ⟨rfl, by simp, by simp [hst3, hst2, hst1, h42], ?_, by simp [hst3, hst2, hst1, h43],
        by simp [hst3, hst2, hst1, h44], fun a => ?_⟩
      · simp [hst3, ← hc1]
      · simp only [hst3, hst2, hst1]
        rw [← hc1]
        by_cases ha2 : a = 2 * c + 1
        · subst ha2
          rw [Function.update_self]
          split_ifs with hh
          · rw [cmpv_odd T G hcT, hsel]
          · omega
        · rw [Function.update_of_ne ha2]
          by_cases ha1 : a = 2 * c
          · subst ha1
            rw [Function.update_self]
            split_ifs with hh
            · rw [cmpv_even T G hcT, hsel]
            · omega
          · rw [Function.update_of_ne ha1, hmem]
            split_ifs with h1 h2 h2
            · rfl
            · omega
            · omega
            · rfl
    · simp [eFlag, eA1, eE1, eA2, eE2, Expr.size]
  · -- skip
    have hc1 : c = cnt T (j + 1) := by
      rw [hsucc]; simp only [show (⟨j, hj⟩ : Fin m) ∉ T from hfT, ite_false, hc, add_zero]
    have tskip : Triple w p ω (· = st) (.cond eFlag cCopy .nop)
        (fun o x => o = .normal ∧ x = st) (eFlag.size + 1 + 1) :=
      CCLin.T_condF (by rw [eF]; simp [hfT]) CCLin.T_nop
    refine triple_cost_mono (CCLin.T_seq tskip (CCLin.T_fin (CCLin.T_assign (r := 40) (v := j + 1)
      (by simp [Expr.eval, BinOp.eval, h40, hw1, hjw])) ?_)) ?_
    · refine ⟨rfl, by simp, by simp [h42], by simp [h41, ← hc1], by simp [h43], by simp [h44],
        fun a => ?_⟩
      simp only
      rw [← hc1]; exact hmem a
    · simp [eFlag, Expr.size]

/-- **The compaction program.** From registers `42 = m`, `43 = REC`, `44 = EB`, flags
`M0 (REC + f) = [f ∈ T]` and the edge array of `G` at `EB`, `compProg` halts with
`41 = |T|` and the compacted edge array (the edges of `T` in increasing order) at `0, …, 2|T| − 1`,
every other address unchanged. Cost `≤ 54 m + 11`. -/
theorem compProg_triple (hw1 : 1 < 2 ^ w) (hREC : 2 * m ≤ REC) (hEB : 2 * m ≤ EB)
    (hRw : REC + m < 2 ^ w) (hEw : EB + 2 * m < 2 ^ w)
    (hfl : ∀ f : Fin m, M0 (REC + f) = if f ∈ T then 1 else 0)
    (hed : ∀ f : Fin m, M0 (EB + 2 * f) = (G.ends f).1 ∧ M0 (EB + 2 * f + 1) = (G.ends f).2) :
    Triple w p ω (fun st => st.regs 42 = m ∧ st.regs 43 = REC ∧ st.regs 44 = EB ∧ st.mem = M0)
      compProg
      (fun o st => o = .normal ∧ CI T G REC EB M0 m st) (m * 54 + 11) := by
  refine Boruvka.lift fun st ⟨h42, h43, h44, hM⟩ => ?_
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := CI T G REC EB M0) (r := 40) (rb := 42) (N := m) (b := 50) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => cBody_T T G hw1 hREC hEB hRw hEw hfl hed j hj)
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (r := 40) (v := 0) (by
      simp [Expr.eval, h0])) (CCLin.T_seq (CCLin.T_assign (r := 41) (v := 0) (by
      simp [Expr.eval, h0])) (triple_conseq hloop (fun x hx => ?_) (fun o x hx => hx) le_rfl))) ?_
  · subst hx
    refine ⟨by simp, by simp [h42], by simp [cnt_zero], by simp [h43], by simp [h44],
      fun a => ?_⟩
    simp [cnt_zero, hM]
  · simp [Expr.size]; omega

end Compact

/-! ### (d) The machine's rooted tree crosses cuts no more than `T` -/

section Bound

variable {n m : ℕ} (T : Finset (Fin m)) (G : Multigraph (Fin n) (Fin m))

/-- **The rooted tree written by `rootForest` on the compacted spanning tree is a rooting.**
Every flagged vertex is non-root with a parent edge joining it to its parent, and every compacted
edge is the parent edge of exactly one flagged vertex. Since there are `n − 1` edges, every
non-root vertex is flagged, and `v ↦ (parent edge of v)` maps the tree edges crossing `S`
injectively into `T ∩ δ(S)`. -/
theorem bd_of_post (T' : RootedTree (Fin n)) (fl : Fin n → Prop) (pe : Fin n → ℕ)
    (h1 : ∀ v, fl v → v ≠ T'.root ∧ ∃ h : pe v < T.card,
      (compG T G).ends ⟨pe v, h⟩ = (v, T'.parent v) ∨ (compG T G).ends ⟨pe v, h⟩ = (T'.parent v, v))
    (h2 : ∀ j : Fin T.card, ∃! v, fl v ∧ pe v = j) (hcard : T.card + 1 = n) (S : Finset (Fin n)) :
    (treeBoundary T' S).card ≤ (T ∩ G.boundary S).card := by
  -- every non-root vertex is flagged
  have hall : ∀ v, v ≠ T'.root → fl v := by
    set Fl := (univ : Finset (Fin n)).filter fl
    let φ : Fin T.card → Fin n := fun j => (h2 j).exists.choose
    have hφ : ∀ j, fl (φ j) ∧ pe (φ j) = j := fun j => (h2 j).exists.choose_spec
    have hinj : Function.Injective φ := fun i j h => by
      have := (hφ i).2; rw [h, (hφ j).2] at this; exact Fin.ext this.symm
    have hsub : univ.image φ ⊆ Fl := fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx; exact mem_filter.2 ⟨mem_univ _, (hφ j).1⟩
    have hFl : Fl ⊆ univ.erase T'.root := fun x hx =>
      mem_erase.2 ⟨(h1 x (mem_filter.1 hx).2).1, mem_univ _⟩
    have hc1 : T.card ≤ Fl.card := by
      have := card_le_card hsub
      rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this
    have hc2 : (univ.erase T'.root).card = T.card := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    have heq : Fl = univ.erase T'.root := eq_of_subset_of_card_le hFl (by omega)
    intro v hv
    have : v ∈ Fl := by rw [heq]; exact mem_erase.2 ⟨hv, mem_univ _⟩
    exact (mem_filter.1 this).2
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · -- one vertex: no tree edges
    have : treeBoundary T' S = ∅ := by
      refine eq_empty_of_forall_notMem fun v _ => ?_
      have hn1 : n = 1 := by omega
      subst hn1
      exact v.2 (Subsingleton.elim (α := Fin 1) _ _)
    rw [this, card_empty]; exact Nat.zero_le _
  let g : T'.TEdge → Fin m := fun v =>
    if h : pe v.1 < T.card then sel T ⟨pe v.1, h⟩ else sel T ⟨0, hpos⟩
  have hg : ∀ v : T'.TEdge, ∃ h : pe v.1 < T.card, g v = sel T ⟨pe v.1, h⟩ ∧
      ((compG T G).ends ⟨pe v.1, h⟩ = (v.1, T'.parent v.1) ∨
        (compG T G).ends ⟨pe v.1, h⟩ = (T'.parent v.1, v.1)) := by
    intro v
    obtain ⟨-, h, hends⟩ := h1 v.1 (hall v.1 v.2)
    exact ⟨h, by simp [g, h], hends⟩
  refine card_le_card_of_injOn g (fun v hv => ?_) (fun v _ v' _ hvv => ?_)
  · obtain ⟨h, hgv, hends⟩ := hg v
    rw [Finset.mem_coe, mem_treeBoundary] at hv
    rw [Finset.mem_coe]
    refine mem_inter.2 ⟨hgv ▸ sel_mem T _, ?_⟩
    simp only [Multigraph.boundary, mem_filter, mem_univ, true_and, Multigraph.Crosses]
    have : G.ends (g v) = (compG T G).ends ⟨pe v.1, h⟩ := by rw [hgv]; rfl
    rw [this]
    rcases hends with he | he <;> rw [he] <;> simp only [ne_eq, eq_iff_iff] <;> tauto
  · obtain ⟨h, hgv, -⟩ := hg v
    obtain ⟨h', hgv', -⟩ := hg v'
    have hsel := sel_injective T (hgv.symm.trans (hvv.trans hgv'))
    have hpe : pe v.1 = pe v'.1 := congrArg Fin.val hsel
    obtain ⟨u, -, hu⟩ := h2 ⟨pe v.1, h⟩
    have e1 := hu v.1 ⟨hall v.1 v.2, rfl⟩
    have e2 := hu v'.1 ⟨hall v'.1 v'.2, hpe.symm⟩
    exact Subtype.ext (e1.trans e2.symm)

end Bound

/-! ### (b)–(c) The start-state program: compaction, rooting, copy -/

section Prog

open ExactMinCut.Section09.CountSamplerProgram (Run Run.seq Run.assign)
open ExactMinCut.Section10.DepthProgram (copyProg copyBody copyProg_triple)
open ExactMinCut.Section06.ScaleChain (NoFlip pos_frame)

/-- **The oracle's start-state program.** Load the compaction registers, compact the flagged edges
(`compProg`), root the compacted forest (`RootF.rootForest`, input at `0, …`, work area `B`), copy
the parent array to `PB`. -/
def prepProg (n m REC EB B PB : ℕ) : Stmt :=
  .seq (.assign 42 (.const m)) (.seq (.assign 43 (.const REC)) (.seq (.assign 44 (.const EB))
  (.seq compProg
  (.seq (.assign 0 (.const n)) (.seq (.assign 1 (.reg 41)) (.seq (.assign 2 (.const B))
  (.seq (.assign 9 (.const 0))
  (.seq RootF.rootForest
  (.seq (.assign 96 (.const n)) (.seq (.assign 97 (.bin .add (.reg 41) (.reg 41)))
  (.seq (.assign 98 (.const PB)) copyProg)))))))))))

/-- The cost bound of the start-state program (linear). -/
def prepCostP (n m : ℕ) : ℕ := 694 * m + 622 * n + 120

lemma compProg_noFlip : NoFlip compProg := by
  simp [NoFlip, compProg, cBody, cCopy]

lemma compProg_noR : ¬ compProg.RStores := by
  simp [Stmt.RStores, compProg, cBody, cCopy]

lemma copyProg_noFlip : NoFlip copyProg := by
  simp [NoFlip, copyProg, copyBody]

lemma copyProg_noR : ¬ copyProg.RStores := by
  simp [Stmt.RStores, copyProg, copyBody]

lemma rootForest_noFlip : NoFlip RootF.rootForest := by
  simp [NoFlip, RootF.rootForest, CCLin.setup, CCLin.initLoopL, CCLin.initBody,
    CCLin.buildLoop, CCLin.buildBody, RootF.dfsLoopR, RootF.bodyR, RootF.preX, RootF.busyX,
    RootF.idleX, RootF.scanX, RootF.pushX, RootF.openX, CCLin.dfsBody, CCLin.busyS, CCLin.idleS,
    CCLin.scanS, CCLin.popS, CCLin.pushS, CCLin.openS]

variable {w₀ w : ℕ} {p : Program}

lemma eval_const {st : State} {c : ℕ} (h : c < 2 ^ w) : (Expr.const c).eval w st = some c := by
  simp [Expr.eval, h]

/-- **Run theorem of the start-state program.** For a spanning tree `T` of `G` whose flags
`[f ∈ T]` are at `REC + f` and with the edge array of `G` at `EB`, the program halts on every bit
stream, within `prepCostP n m` operations, with real memory and stream position unchanged, the
edge array at `EB` unchanged, and the parent array of a rooted tree `T'` (root `0`) at `PB`, where
`T'` crosses every vertex set at most as often as `T` does. -/
theorem prep_run (hle : w₀ ≤ w) {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (T : Finset (Fin m))
    (hT : G.IsSpanningTree T) {REC EB B PB : ℕ} (hn : 0 < n) (hBm : 2 * m + 4 * n ≤ B)
    (hW0 : B + 3 * n + 2 * m + 2 < 2 ^ w₀) (hREC : 2 ^ w₀ ≤ REC) (hEB : 2 ^ w₀ ≤ EB)
    (hPB : 2 ^ w₀ ≤ PB) (hRw : REC + m < 2 ^ w) (hEw : EB + 2 * m < 2 ^ w) (hPw : PB + n < 2 ^ w)
    (hPE : PB + n ≤ EB ∨ EB + 2 * m ≤ PB) {S0 : State}
    (hfl : ∀ f : Fin m, S0.mem (REC + f) = if f ∈ T then 1 else 0)
    (hed : ∀ f : Fin m, S0.mem (EB + 2 * f) = (G.ends f).1 ∧
      S0.mem (EB + 2 * f + 1) = (G.ends f).2) (ω : ℕ → Bool) :
    ∃ st' c, Run w p (prepProg n m REC EB B PB) S0 ω st' c ∧ c ≤ prepCostP n m ∧
      st'.rmem = S0.rmem ∧ st'.pos = S0.pos ∧
      (∀ f : Fin m, st'.mem (EB + 2 * f) = (G.ends f).1 ∧
        st'.mem (EB + 2 * f + 1) = (G.ends f).2) ∧
      ∃ T' : RootedTree (Fin n), (T'.root : ℕ) = 0 ∧
        (∀ v : Fin n, st'.mem (PB + v) = T'.parent v) ∧
        ∀ S : Finset (Fin n), (treeBoundary T' S).card ≤ (T ∩ G.boundary S).card := by
  have hw0 : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hle
  have hw1 : 1 < 2 ^ w := by omega
  have hTm : T.card ≤ m := by have := card_le_univ T; rwa [Fintype.card_fin] at this
  set k := T.card with hk
  have hkn : k + 1 = n := by have := hT.2.2; rw [Fintype.card_fin] at this; omega
  -- registers for the compaction
  have r1 := Run.assign (w := w) (p := p) (r := 42) (ω := ω) (st := S0) (e := .const m) (v := m)
    (eval_const (by omega))
  set s1 : State := { S0 with regs := Function.update S0.regs 42 m } with hs1
  have r2 := Run.assign (w := w) (p := p) (r := 43) (ω := ω) (st := s1) (e := .const REC) (v := REC)
    (eval_const (by omega))
  set s2 : State := { s1 with regs := Function.update s1.regs 43 REC } with hs2
  have r3 := Run.assign (w := w) (p := p) (r := 44) (ω := ω) (st := s2) (e := .const EB) (v := EB)
    (eval_const (by omega))
  set s3 : State := { s2 with regs := Function.update s2.regs 44 EB } with hs3
  -- compaction
  obtain ⟨k4, o4, s4, c4, he4, ⟨rfl, hCI⟩, hc4⟩ :=
    compProg_triple (p := p) (ω := ω) T G (REC := REC) (EB := EB) (M0 := S0.mem) hw1 (by omega)
      (by omega) hRw hEw hfl hed s3 ⟨by simp [hs3, hs2, hs1], by simp [hs3, hs2], by simp [hs3],
        rfl⟩
  obtain ⟨-, -, h41, -, -, hmem4⟩ := hCI
  rw [cnt_m] at h41 hmem4
  -- registers for the rooting
  have r5 := Run.assign (w := w) (p := p) (r := 0) (ω := ω) (st := s4) (e := .const n) (v := n)
    (eval_const (by omega))
  set s5 : State := { s4 with regs := Function.update s4.regs 0 n } with hs5
  have r6 := Run.assign (w := w) (p := p) (r := 1) (ω := ω) (st := s5) (e := .reg 41) (v := k)
    (by simp [Expr.eval, hs5, h41, hk])
  set s6 : State := { s5 with regs := Function.update s5.regs 1 k } with hs6
  have r7 := Run.assign (w := w) (p := p) (r := 2) (ω := ω) (st := s6) (e := .const B) (v := B)
    (eval_const (by omega))
  set s7 : State := { s6 with regs := Function.update s6.regs 2 B } with hs7
  have r8 := Run.assign (w := w) (p := p) (r := 9) (ω := ω) (st := s7) (e := .const 0) (v := 0)
    (eval_const (by omega))
  set s8 : State := { s7 with regs := Function.update s7.regs 9 0 } with hs8
  have hE8 : EdgesIn (compG T G) s8.mem := by
    intro j
    have hj := j.2
    show s4.mem (2 * j) = _ ∧ s4.mem (2 * j + 1) = _
    have hj' : (j : ℕ) < k := hj
    have a1 : s4.mem (2 * j) = cmpv T G (2 * j) := by
      rw [hmem4]; exact ite_eq_left_iff.2 fun h => absurd (by omega) h
    have a2 : s4.mem (2 * j + 1) = cmpv T G (2 * j + 1) := by
      rw [hmem4]; exact ite_eq_left_iff.2 fun h => absurd (by omega) h
    rw [a1, a2, cmpv_even T G hj, cmpv_odd T G hj]
    exact ⟨rfl, rfl⟩
  -- the rooting
  obtain ⟨k9, o9, s9, c9, he9, ⟨rfl, hpost, hhi, hrm9, hreg9⟩, hc9⟩ :=
    KKTV.rootForest_frame (p := p) (ω := ω) (n := n) (mF := T.card) (B := B) (GF := compG T G)
      hle hn (compG_forest T G hT)
      (by omega) (by omega) s8 s8
      ⟨rfl, by simp [hs8, hs7, hs6, hs5], by simp [hs8, hs7, hs6, hk], by simp [hs8, hs7], hE8,
        by simp [hs8]⟩
  have h41' : s9.regs 41 = k := by
    rw [hreg9 41 (by norm_num)]; simp [hs8, hs7, hs6, hs5, h41, hk]
  -- registers for the copy
  have r10 := Run.assign (w := w) (p := p) (r := 96) (ω := ω) (st := s9) (e := .const n) (v := n)
    (eval_const (by omega))
  set s10 : State := { s9 with regs := Function.update s9.regs 96 n } with hs10
  have r11 := Run.assign (w := w) (p := p) (r := 97) (ω := ω) (st := s10)
    (e := .bin .add (.reg 41) (.reg 41)) (v := 2 * k)
    (by
      have : k + k < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hs10, h41', this]; omega)
  set s11 : State := { s10 with regs := Function.update s10.regs 97 (2 * k) } with hs11
  have r12 := Run.assign (w := w) (p := p) (r := 98) (ω := ω) (st := s11) (e := .const PB) (v := PB)
    (eval_const (by omega))
  set s12 : State := { s11 with regs := Function.update s11.regs 98 PB } with hs12
  obtain ⟨k13, o13, s13, c13, he13, ⟨rfl, hcopy, hother⟩, hc13⟩ :=
    copyProg_triple (w := w) (p := p) (ω := ω) (N := n) (Q := 2 * k) (D := PB) (M0 := s12.mem) hw1
      (Or.inl (by omega)) hPw (by omega) s12
      ⟨by simp [hs12, hs11, hs10], by simp [hs12, hs11], by simp [hs12], rfl⟩
  -- the run
  refine ⟨s13, _, r1.seq (r2.seq (r3.seq (Run.seq ⟨k4, he4⟩ (r5.seq (r6.seq (r7.seq (r8.seq
    (Run.seq ⟨k9, he9⟩ (r10.seq (r11.seq (r12.seq ⟨k13, he13⟩))))))))))), ?_, ?_, ?_, ?_, ?_⟩
  · -- cost
    unfold prepCostP
    simp only [Expr.size]
    have : 600 * n + 640 * k + 60 ≤ 600 * n + 640 * m + 60 := by omega
    omega
  · -- real memory
    rw [rmem_frame k13 _ _ _ _ _ he13 copyProg_noR]
    show s9.rmem = _
    rw [hrm9]
    show s4.rmem = _
    rw [rmem_frame k4 _ _ _ _ _ he4 compProg_noR]
  · -- position
    rw [pos_frame k13 _ _ _ _ _ he13 copyProg_noFlip]
    show s9.pos = _
    rw [pos_frame k9 _ _ _ _ _ he9 rootForest_noFlip]
    show s4.pos = _
    rw [pos_frame k4 _ _ _ _ _ he4 compProg_noFlip]
  · -- the edge array survives
    intro f
    have hf := f.2
    have hmid : ∀ a, EB ≤ a → a < EB + 2 * m → s13.mem a = S0.mem a := by
      intro a ha1 ha2
      rw [hother a (by omega)]
      show s9.mem a = _
      rw [hhi a (by omega)]
      show s4.mem a = _
      rw [hmem4]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
    exact ⟨by rw [hmid _ (by omega) (by omega)]; exact (hed f).1,
      by rw [hmid _ (by omega) (by omega)]; exact (hed f).2⟩
  · -- the rooted tree
    obtain ⟨-, T', hroot, hpar, hflag, huniq⟩ := hpost
    refine ⟨T', hroot, fun v => ?_, fun S => ?_⟩
    · rw [hcopy v v.2]
      exact (hpar v).1
    · exact bd_of_post T G T' (fun v => s9.mem (2 * k + n + n + v) = 1)
        (fun v => s9.mem (2 * k + n + n + n + v)) hflag huniq hkn S

end Prog

/-! ### (e) The main theorem with the start state produced by the program -/

section Final

open ExactMinCut.Section09.CountSamplerProgram (Run)
open ExactMinCut.Section05.Alg1Full (alg1Full PIn PLay)
open ExactMinCut.Section10 ExactMinCut.OrderMain ExactMinCut.WorkMain
  ExactMinCut.Section10.RecursionProgram
open ExactMinCut.Section08 (TreeLaw)

/-- The final state of the halting run of `s` from `st` (the program reads no bits; the run on the
all-`false` stream), or `st` if it does not halt. -/
def runSt (w : ℕ) (p : Program) (s : Stmt) (st : State) : State :=
  if h : ∃ N, (exec w p (fun _ => false) N s st).isSome then
    ((exec w p (fun _ => false) (Nat.find h) s st).get (Nat.find_spec h)).2.1
  else st

lemma runSt_eq {w : ℕ} {p : Program} {s : Stmt} {st st' : State} {N : ℕ} {o : Outcome} {c : ℕ}
    (he : exec w p (fun _ => false) N s st = some (o, st', c)) : runSt w p s st = st' := by
  have hex : ∃ N, (exec w p (fun _ => false) N s st).isSome := ⟨N, by rw [he]; rfl⟩
  unfold runSt
  rw [dite_eq_left hex]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  have := exec_unique hr he
  simp only [hr, Option.get_some, this]

variable {n m : ℕ}

/-- A star rooted at `0`: the fallback rooted tree. -/
def starTree (hn : 0 < n) : RootedTree (Fin n) where
  root := ⟨0, hn⟩
  parent := fun _ => ⟨0, hn⟩
  depth := fun v => if v = ⟨0, hn⟩ then 0 else 1
  parent_root := rfl
  depth_parent := fun v hv => by simp [hv]

/-- The trial tree with the fallback: `T` if it is a spanning tree, else `tr` on the all-`false`
stream. -/
def fixT (G : Multigraph (Fin n) (Fin m)) (tr : (ℕ → Bool) → Finset (Fin m)) (T : Finset (Fin m)) :
    Finset (Fin m) :=
  if G.IsSpanningTree T then T else tr fun _ => false

/-- **The oracle's start state**: the final state of `prepProg` run on the recursion's output
state `ι T` (for the fallback tree). -/
def oStP (w : ℕ) (p : Program) (REC B EB PB : ℕ) (G : Multigraph (Fin n) (Fin m))
    (tr : (ℕ → Bool) → Finset (Fin m)) (ι : Finset (Fin m) → State) (T : Finset (Fin m)) :
    State :=
  runSt w p (prepProg n m REC EB B PB) (ι (fixT G tr T))

/-- The rooted tree the start-state program writes (fallback: the star). -/
def prepTree (hn : 0 < n) (w : ℕ) (p : Program) (REC B EB PB : ℕ) (G : Multigraph (Fin n) (Fin m))
    (tr : (ℕ → Bool) → Finset (Fin m)) (ι : Finset (Fin m) → State) (T : Finset (Fin m)) :
    RootedTree (Fin n) :=
  if h : ∃ T' : RootedTree (Fin n),
      (∀ v : Fin n, (oStP w p REC B EB PB G tr ι T).mem (PB + v) = T'.parent v) ∧
      ∀ S : Finset (Fin n), (treeBoundary T' S).card ≤ (fixT G tr T ∩ G.boundary S).card then
    Classical.choose h
  else starTree hn

variable {L : Section05.Selection.Addr} {F0 CB RB a₀ w₁ w w₀ REC B : ℕ} {p : Program}

/-- The input the recursion leaves for the start-state program: the flags of `T` at `REC`, the
edge array at `EB`, the capacities at `RB` (real memory), the stream position `a₀`. -/
def PrepIn (G : Multigraph (Fin n) (Fin m)) (REC EB RB a₀ : ℕ) (T : Finset (Fin m)) (S : State) :
    Prop :=
  (∀ f : Fin m, S.mem (REC + f) = if f ∈ T then 1 else 0) ∧
    (∀ f : Fin m, S.mem (EB + 2 * f) = (G.ends f).1 ∧ S.mem (EB + 2 * f + 1) = (G.ends f).2) ∧
    (∀ a : Fin m, S.rmem (RB + a) = G.cap a) ∧ S.pos = a₀

/-- **The start-state program discharges the oracle hypothesis.** For a spanning tree `T` and an
input `PrepIn`, the program's final state satisfies `PIn` for the rooted tree it wrote, which
crosses every cut at most as often as `T`, and costs at most `prepCostP n m` on every stream. -/
theorem prep_pin (hle : w₀ ≤ w) (hn : 0 < n) (G : Multigraph (Fin n) (Fin m))
    (hBm : 2 * m + 4 * n ≤ B) (hW0 : B + 3 * n + 2 * m + 2 < 2 ^ w₀) (hREC : 2 ^ w₀ ≤ REC)
    (hEB : 2 ^ w₀ ≤ L.EB) (hPB : 2 ^ w₀ ≤ L.PB) (hRw : REC + m < 2 ^ w)
    (hEw : L.EB + 2 * m < 2 ^ w) (hPw : L.PB + n < 2 ^ w)
    (hPE : L.PB + n ≤ L.EB ∨ L.EB + 2 * m ≤ L.PB) {T : Finset (Fin m)} (hT : G.IsSpanningTree T)
    {S0 : State} (hS0 : PrepIn G REC L.EB RB a₀ T S0) :
    (∀ ω, haltCost w p (prepProg n m REC L.EB B L.PB) S0 ω ≤ (prepCostP n m : ℝ≥0∞)) ∧
    ∃ T' : RootedTree (Fin n),
      (∀ v : Fin n, (runSt w p (prepProg n m REC L.EB B L.PB) S0).mem (L.PB + v) = T'.parent v) ∧
      (∀ S : Finset (Fin n), (treeBoundary T' S).card ≤ (T ∩ G.boundary S).card) ∧
      PIn G T' L RB a₀ (runSt w p (prepProg n m REC L.EB B L.PB) S0) := by
  obtain ⟨hfl, hed, hcap, hpos⟩ := hS0
  refine ⟨fun ω => ?_, ?_⟩
  · obtain ⟨st', c, ⟨N, he⟩, hc, -⟩ := prep_run (p := p) hle G T hT hn hBm hW0 hREC hEB hPB hRw
      hEw hPw hPE hfl hed ω
    rw [haltCost_eq he]; exact_mod_cast hc
  · obtain ⟨st', c, ⟨N, he⟩, -, hrm, hps, hed', T', -, hpar, hbd⟩ := prep_run (p := p) hle G T hT
      hn hBm hW0 hREC hEB hPB hRw hEw hPw hPE hfl hed (fun _ => false)
    rw [runSt_eq he]
    exact ⟨T', hpar, hbd, hpar, hed', fun a => by rw [hrm]; exact hcap a, by rw [hps, hpos]⟩

variable (σ : Fin m ≃ Fin m) {lst : Finset (Fin m) → List (Fin m)}
  (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)

/-- **Main theorem with the oracle's start state produced on the machine.** The recursion's tree
map `tr` (returning spanning trees on connected graphs) leaves its output state `ι T`
(`PrepIn`). The start-state program `prepProg` (compaction, `rootForest`, copy) turns it into the
oracle's start state `oStP`, and the machine's Algorithm 1 runs from there on the trial's oracle
bits. The per-trial work is the **realized** cost of the three programs: truncated recursion cost,
start-state program cost, oracle cost. Then on every multigraph with positive capacities and at
least two vertices, the output is always a cut capacity `≥ λ`. It equals `λ` with probability
`> 2/3 + 2/75 − B·ε`. -/
theorem machine_oracle_final_prog (s : ℕ) (v : ℕ → ℕ) (G : Multigraph (Fin n) (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n)) (r : Fin n)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₁ w) (pl : PLay n m L RB w)
    (hle : w₀ ≤ w) (hBm : 2 * m + 4 * n ≤ B) (hW0 : B + 3 * n + 2 * m + 2 < 2 ^ w₀)
    (hREC : 2 ^ w₀ ≤ REC) (hEB : 2 ^ w₀ ≤ L.EB) (hPB : 2 ^ w₀ ≤ L.PB) (hRw : REC + m < 2 ^ w)
    (hEw : L.EB + 2 * m < 2 ^ w) (hPw : L.PB + n < 2 ^ w)
    (hPE : L.PB + n ≤ L.EB ∨ L.EB + 2 * m ≤ L.PB)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr)
    (htrsp : G.Spans univ → ∀ ω, G.IsSpanningTree (tr ω))
    (ι : Finset (Fin m) → State) (hι : ∀ T, PrepIn G REC L.EB RB a₀ T (ι T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    (prog : Stmt) (st : State) (K : ℝ≥0∞) {good : Set (ℕ → Bool)} (hg : MeasurableSet good)
    {Wrec : ℝ≥0∞}
    (hWrec : ∫⁻ ω, good.indicator (haltCost w p prog st) ω ∂coins + K * coins goodᶜ ≤ Wrec)
    (hW0' : Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ 0)
    (hWt : Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ ⊤) :
    let oS := oStP w p REC B L.EB L.PB G tr ι
    let W₁ : ℝ≥0∞ := Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞)
    let wk : MΩ₂ → ℝ≥0∞ := fun x => min (haltCost w p prog st x.1) K +
      haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr (tr x.1))) x.2 +
      haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω) ∧
      (∀ ω, G.minCut ≤ machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω) ∧
      2 / 3 + 2 / 75 - trialsCount s * ε.toReal <
        (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
          {ω | machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω = G.minCut} := by
  intro oS W₁ wk
  have hn : 0 < n := by rw [Fintype.card_fin] at hV; omega
  by_cases hsp : G.Spans univ
  swap
  · -- disconnected: the procedure returns `0 = λ` and runs no trials
    have hz : ∀ ω, machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω = 0 := by
      intro ω; simp [machOFinal, hsp]
    have h0 := minCut_eq_zero_of_not_spans G hsp
    refine ⟨fun ω => ?_, fun ω => by rw [hz, h0], ?_⟩
    · rw [hz]; exact zero_cut_of_minCut_eq_zero G hV h0
    · have : {ω : Fin (trialsCount s) → MΩ₂ |
          machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω = G.minCut} =
          Set.univ := by
        ext ω; simp [hz, h0]
      rw [this, probReal_univ]
      have : (0 : ℝ) ≤ trialsCount s * ε.toReal := by positivity
      linarith
  -- connected: every trial tree is a spanning tree
  have hsp' := htrsp hsp
  have hfix : ∀ T, G.IsSpanningTree (fixT G tr T) := fun T => by
    unfold fixT; split_ifs with h
    · exact h
    · exact hsp' _
  have hfixT : ∀ T, G.IsSpanningTree T → fixT G tr T = T := fun T h => by simp [fixT, h]
  have hpin := fun T => prep_pin (p := p) (L := L) (RB := RB) (a₀ := a₀) hle hn G hBm hW0 hREC hEB
    hPB hRw hEw hPw hPE (hfix T) (hι (fixT G tr T))
  -- the rooting written by the program
  have hex : ∀ T, ∃ T' : RootedTree (Fin n),
      (∀ v : Fin n, (oS T).mem (L.PB + v) = T'.parent v) ∧
      ∀ S : Finset (Fin n), (treeBoundary T' S).card ≤ (fixT G tr T ∩ G.boundary S).card := by
    intro T
    obtain ⟨-, T', hpar, hbd, -⟩ := hpin T
    exact ⟨T', hpar, hbd⟩
  have htree : ∀ T, prepTree hn w p REC B L.EB L.PB G tr ι T = Classical.choose (hex T) := by
    intro T; unfold prepTree; rw [dite_eq_left (hex T)]
  let ρ : Rooting G :=
    { tree := prepTree hn w p REC B L.EB L.PB G tr ι
      ne := fun T => by
        obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hV
          (prepTree hn w p REC B L.EB L.PB G tr ι T).root
        exact ⟨⟨x, hx⟩, mem_univ _⟩
      bd := fun T hT S => by
        rw [htree]
        have h := (Classical.choose_spec (hex T)).2 S
        calc (treeBoundary (Classical.choose (hex T)) S).card
            ≤ (fixT G tr T ∩ G.boundary S).card := h
          _ = (T ∩ G.boundary S).card := by rw [hfixT T hT] }
  have hO : ∀ T, PIn G (ρ.tree T) L RB a₀ (oS T) := by
    intro T
    obtain ⟨-, T', hpar, -, hP⟩ := hpin T
    obtain ⟨-, hE, hR, hPs⟩ := hP
    refine ⟨fun v => ?_, hE, hR, hPs⟩
    show (oS T).mem (L.PB + v) = (prepTree hn w p REC B L.EB L.PB G tr ι T).parent v
    rw [htree]
    exact (Classical.choose_spec (hex T)).1 v
  -- the work
  set Cor : ℝ≥0∞ := ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞)
  have hc : Measurable (haltCost w p prog st) := measurable_haltCost prog st
  have h1 : Measurable fun x : MΩ₂ => min (haltCost w p prog st x.1) K :=
    (hc.comp measurable_fst).min measurable_const
  have hF2 : Measurable fun q : Finset (Fin m) × (ℕ → Bool) =>
      haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr q.1)) q.2 :=
    measurable_from_prod_countable_right fun T =>
      (measurable_haltCost (w := w) (p := p) (prepProg n m REC L.EB B L.PB) (ι (fixT G tr T)) :)
  have h2 : Measurable fun x : MΩ₂ =>
      haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr (tr x.1))) x.2 :=
    hF2.comp ((htr.comp measurable_fst).prodMk measurable_snd)
  have hF3 : Measurable fun q : Finset (Fin m) × (ℕ → Bool) =>
      haltCost w p (alg1Full n m L F0 CB RB) (oS q.1) q.2 :=
    measurable_from_prod_countable_right fun T =>
      (measurable_haltCost (w := w) (p := p) (alg1Full n m L F0 CB RB) (oS T) :)
  have h3 : Measurable fun x : MΩ₂ => haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2 :=
    hF3.comp ((htr.comp measurable_fst).prodMk measurable_snd)
  have hpre : ∀ x : MΩ₂, haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr (tr x.1))) x.2
      ≤ (prepCostP n m : ℝ≥0∞) := fun x => (hpin (tr x.1)).1 x.2
  have hor : ∀ x : MΩ₂, haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2 ≤ Cor :=
    fun x => haltCost_alg1Full_le (ρ.ne _) lay pl (hO _) x.2
  have hW : ∫⁻ x, wk x ∂mtrial2 ≤ W₁ := by
    have hfst : ∫⁻ x, min (haltCost w p prog st x.1) K ∂mtrial2 =
        ∫⁻ ω, min (haltCost w p prog st ω) K ∂coins := by
      have hm : MeasurePreserving Prod.fst mtrial2 coins := by
        unfold mtrial2; exact measurePreserving_fst
      exact hm.lintegral_comp (f := fun ω => min (haltCost w p prog st ω) K)
        (hc.min measurable_const)
    have htr' : ∫⁻ ω, min (haltCost w p prog st ω) K ∂coins ≤ Wrec := by
      have := lintegral_truncWork (E := Fin m) hc K hg
      unfold truncWork at this
      have hm : MeasurePreserving Prod.fst (mtrial (Fin m)) coins := by
        unfold mtrial; exact measurePreserving_fst
      rw [hm.lintegral_comp (f := fun ω => min (haltCost w p prog st ω) K)
        (hc.min measurable_const)] at this
      exact this.trans hWrec
    calc ∫⁻ x, wk x ∂mtrial2
        = ∫⁻ x, min (haltCost w p prog st x.1) K ∂mtrial2 +
            ∫⁻ x, haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr (tr x.1))) x.2
              ∂mtrial2 +
            ∫⁻ x, haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2 ∂mtrial2 := by
          rw [lintegral_add_left (f := fun x : MΩ₂ => min (haltCost w p prog st x.1) K +
              haltCost w p (prepProg n m REC L.EB B L.PB) (ι (fixT G tr (tr x.1))) x.2)
              (h1.add h2),
            lintegral_add_left (f := fun x : MΩ₂ => min (haltCost w p prog st x.1) K) h1]
      _ ≤ Wrec + ∫⁻ _, (prepCostP n m : ℝ≥0∞) ∂mtrial2 + ∫⁻ _, Cor ∂mtrial2 := by
          rw [hfst]
          exact add_le_add (add_le_add htr' (lintegral_mono hpre)) (lintegral_mono hor)
      _ = W₁ := by simp [W₁, Cor]
  exact machine_oracle_finalR (p := p) σ hlst s v G hpos hV r ρ lay pl htr hO hε hclose
    ((h1.add h2).add h3) hW0' hWt hW

/-- On the trials of a connected graph, the oracle's start state is exactly the start-state
program's output on the recursion's output state for the trial tree. -/
lemma oStP_trial {G : Multigraph (Fin n) (Fin m)} {tr : (ℕ → Bool) → Finset (Fin m)}
    (hsp' : ∀ ω, G.IsSpanningTree (tr ω)) (ι : Finset (Fin m) → State) (ω : ℕ → Bool) :
    oStP w p REC B L.EB L.PB G tr ι (tr ω) =
      runSt w p (prepProg n m REC L.EB B L.PB) (ι (tr ω)) := by
  simp [oStP, fixT, hsp' ω]

end Final

end

end ExactMinCut.MachineMain.Prep

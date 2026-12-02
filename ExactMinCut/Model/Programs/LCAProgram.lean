import Mathlib
import ExactMinCut.Graph.LCA
import ExactMinCut.Model.Programs.TreeDP

/-!
# Verified least-common-ancestor queries on the machine (naive climbing)

Paper reference: the least common ancestors used by §5.1/§5.4 (the charge `−2c(a)` at
`lca(u, v)`, and the homes `eHome` of `Section05/FamilyEvaluation.lean`) and the path-minimum
queries of §7. This file gives the first verified building block: the naive climbing algorithm.
A linear-time offline LCA algorithm is a later step.

**Input layout.** A rooted tree `T` on `Fin n`; register `1` holds `n`; word memory holds the
parent array at `n + v` and the relative depths at `2n + v`
(`mem (2n + v) + depth root = depth v`, exactly what `TreeDP.fwdLoop` writes: `tree_of_good`).
Queries `(U i, V i)`, `i < q`, are at word addresses `AU + i` and `AV + i`; answers go to
`AO + i`. Registers `4, 5, 6, 7` hold `AU, AV, AO, q`; register `0` counts queries.

**Algorithm (per query).** `a := U i`, `b := V i`; lift the deeper of the two to the depth of the
other (`climb 2 3`, `climb 3 2`); then lift both together until they meet (`meet`); store `a`.

**Results.**
* `climb_lca`: the meeting point of the climbing procedure is `T.lca u v` (pure mathematics, for
  any rooted tree).
* `lcaQ_triple`: one query, from `a = u`, `b = v`, ends with `a = b = lca u v`, at cost
  `≤ 19 (rd u + rd v) + 36`, where `rd x = depth x − depth root` is the path length to the root.
* `lcaLoop_triple`: all `q` queries, at cost `≤ ∑_{i<q} (19 (rd (U i) + rd (V i)) + 63) + 4`;
  `lcaLoop_triple'`: hence `≤ q (38 n + 63) + 4`.
* `triple_loop_var`: a loop rule with an iteration-dependent cost bound.
-/

namespace ExactMinCut.Model.Programs.LCA

open ExactMinCut.Model ExactMinCut.Graph Finset Classical

noncomputable section

/-! ### Mathematics of climbing -/

section Math

variable {V : Type*} (T : RootedTree V)

lemma depth_root_le (x : V) : T.depth T.root ≤ T.depth x := by
  have := T.depth_iterate_le (T.depth x) x
  rwa [T.iterate_depth] at this

lemma depth_root_lt {x : V} (hx : x ≠ T.root) : T.depth T.root < T.depth x := by
  have h1 := T.depth_parent x hx
  have h2 := depth_root_le T (T.parent x)
  omega

/-- Climbing `j` steps lowers the depth by exactly `j`, as long as the root is not passed. -/
lemma depth_iterate {x : V} {j : ℕ} (hj : j + T.depth T.root ≤ T.depth x) :
    T.depth (T.parent^[j] x) = T.depth x - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hne : T.parent^[j] x ≠ T.root := by
      intro h; rw [h] at ih'; omega
    have := T.depth_parent _ hne
    omega

/-- After `depth x − depth root` steps, the root is reached. -/
lemma iterate_rd (x : V) : T.parent^[T.depth x - T.depth T.root] x = T.root := by
  by_contra hne
  have h1 := depth_root_lt T hne
  rw [depth_iterate T (by have := depth_root_le T x; omega)] at h1
  omega

/-- An ancestor is reached after exactly the depth difference. -/
lemma eq_iterate_of_anc {x y : V} (h : T.Anc x y) :
    y = T.parent^[T.depth x - T.depth y] x := by
  obtain ⟨k, rfl⟩ := h
  by_cases hk : k + T.depth T.root ≤ T.depth x
  · rw [depth_iterate T hk]; congr 1; omega
  · have hr : T.parent^[k] x = T.root := by
      have : k = (k - (T.depth x - T.depth T.root)) + (T.depth x - T.depth T.root) := by omega
      rw [this, Function.iterate_add_apply, iterate_rd, T.iterate_root]
    rw [hr]; exact (iterate_rd T x).symm

/-- The path to the root has fewer vertices than the tree. -/
lemma rd_lt_card [Fintype V] (x : V) : T.depth x - T.depth T.root < Fintype.card V := by
  have hle := depth_root_le T x
  have hinj : Function.Injective
      fun j : Fin (T.depth x - T.depth T.root + 1) => T.parent^[(j : ℕ)] x := by
    intro i j hij
    have hi := depth_iterate T (j := i) (x := x) (by have := i.2; omega)
    have hj := depth_iterate T (j := j) (x := x) (by have := j.2; omega)
    simp only at hij
    rw [hij] at hi
    ext; have := i.2; have := j.2; omega
  have := Fintype.card_le_of_injective _ hinj
  simp at this; omega

variable [Fintype V] [DecidableEq V]

/-- **Correctness of climbing.** Lift `u` and `v` to the common depth `min(depth u, depth v)`,
giving `a₀, b₀`; if `t` is the first number of joint steps after which they agree, the meeting
point is the least common ancestor. -/
theorem climb_lca (u v : V) (t : ℕ)
    (hmin : ∀ j < t, T.parent^[j] (T.parent^[T.depth u - T.depth v] u) ≠
      T.parent^[j] (T.parent^[T.depth v - T.depth u] v))
    (heq : T.parent^[t] (T.parent^[T.depth u - T.depth v] u) =
      T.parent^[t] (T.parent^[T.depth v - T.depth u] v)) :
    T.parent^[t] (T.parent^[T.depth u - T.depth v] u) = T.lca u v := by
  set a0 := T.parent^[T.depth u - T.depth v] u with ha0
  set b0 := T.parent^[T.depth v - T.depth u] v with hb0
  have hru := depth_root_le T u
  have hrv := depth_root_le T v
  have hda : T.depth a0 = min (T.depth u) (T.depth v) := by
    rw [ha0, depth_iterate T (by omega)]; omega
  have hdb : T.depth b0 = min (T.depth u) (T.depth v) := by
    rw [hb0, depth_iterate T (by omega)]; omega
  have hua : T.Anc u a0 := ⟨_, rfl⟩
  have hvb : T.Anc v b0 := ⟨_, rfl⟩
  set c := T.parent^[t] a0 with hc
  have huc : T.Anc u c := T.anc_trans hua ⟨t, rfl⟩
  have hvc : T.Anc v c := T.anc_trans hvb ⟨t, heq.symm⟩
  obtain ⟨hul, hvl, hle⟩ := T.lca_spec u v
  set l := T.lca u v
  have hlc : T.Anc l c := hle c huc hvc
  have hdl : T.depth l ≤ min (T.depth u) (T.depth v) := by
    obtain ⟨k1, hk1⟩ := hul
    obtain ⟨k2, hk2⟩ := hvl
    have h1 := T.depth_iterate_le k1 u
    have h2 := T.depth_iterate_le k2 v
    rw [hk1] at h1; rw [hk2] at h2
    omega
  have below : ∀ {x y : V}, T.Anc x y → T.Anc x l → T.depth l ≤ T.depth y → T.Anc y l := by
    intro x y hxy hxl hd
    rcases T.anc_chain hxy hxl with h | h
    · exact h
    · by_cases hne : l = y
      · rw [hne]; exact T.anc_refl _
      · have := T.depth_lt_of_anc h hne; omega
  have hal : T.Anc a0 l := below hua hul (by omega)
  have hbl : T.Anc b0 l := below hvb hvl (by omega)
  have ea := eq_iterate_of_anc T hal
  have eb := eq_iterate_of_anc T hbl
  rw [hda] at ea; rw [hdb] at eb
  set j := min (T.depth u) (T.depth v) - T.depth l
  have htj : t ≤ j := by
    by_contra h
    exact hmin j (by omega) (ea.symm.trans eb)
  have hcl : T.Anc c l := ⟨j - t, by
    rw [hc, ← Function.iterate_add_apply, Nat.sub_add_cancel htj]; exact ea.symm⟩
  exact T.anc_antisymm hcl hlc

/-- The meeting index is at most the remaining path length. -/
lemma meet_le (u v : V) (t : ℕ)
    (hmin : ∀ j < t, T.parent^[j] (T.parent^[T.depth u - T.depth v] u) ≠
      T.parent^[j] (T.parent^[T.depth v - T.depth u] v)) :
    t ≤ min (T.depth u) (T.depth v) - T.depth T.root := by
  have hru := depth_root_le T u
  have hrv := depth_root_le T v
  have hda : T.depth (T.parent^[T.depth u - T.depth v] u) = min (T.depth u) (T.depth v) := by
    rw [depth_iterate T (by omega)]; omega
  have hdb : T.depth (T.parent^[T.depth v - T.depth u] v) = min (T.depth u) (T.depth v) := by
    rw [depth_iterate T (by omega)]; omega
  by_contra h
  apply hmin (min (T.depth u) (T.depth v) - T.depth T.root) (by omega)
  have e1 := iterate_rd T (T.parent^[T.depth u - T.depth v] u)
  have e2 := iterate_rd T (T.parent^[T.depth v - T.depth u] v)
  rw [hda] at e1; rw [hdb] at e2
  rw [e1, e2]

end Math

/-! ### Program logic: a loop rule with iteration-dependent cost -/

section LoopVar

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Loop rule with variable cost.** As `triple_loop`, but the body run with `k + 1` iterations
remaining costs at most `b k`. -/
theorem triple_loop_var {I : ℕ → State → Prop} {e : Expr} {body : Stmt} {b : ℕ → ℕ}
    (hgo : ∀ k st, I (k + 1) st → ∃ v, e.eval w st = some v ∧ v ≠ 0)
    (hstop : ∀ st, I 0 st → e.eval w st = some 0)
    (hbody : ∀ k, Triple w p ω (I (k + 1)) body (fun o st => o = .normal ∧ I k st) (b k))
    (k : ℕ) :
    Triple w p ω (I k) (.loop e body) (fun o st => o = .normal ∧ I 0 st)
      (∑ j ∈ range k, (b j + e.size + 1) + e.size + 1) := by
  induction k with
  | zero =>
    intro st hI
    exact ⟨1, .normal, st, e.size + 1, exec_loop_exit (hstop st hI), ⟨rfl, hI⟩, by simp⟩
  | succ k ih =>
    intro st hI
    obtain ⟨v, hv, hv0⟩ := hgo k st hI
    obtain ⟨n₁, o₁, st₁, c₁, he₁, ⟨rfl, hI₁⟩, hc₁⟩ := hbody k st hI
    obtain ⟨n₂, o₂, st₂, c₂, he₂, hQ, hc₂⟩ := ih st₁ hI₁
    refine ⟨max n₁ n₂ + 1, o₂, st₂, e.size + c₁ + c₂ + 1,
      exec_loop_iter hv hv0 (exec_mono (le_max_left _ _) he₁) (exec_mono (le_max_right _ _) he₂),
      hQ, ?_⟩
    rw [sum_range_succ]
    omega

end LoopVar

/-! ### The programs -/

/-- `while depth[x] > depth[y] do x := parent[x]` (with `x` in register `rx`, `y` in `ry`). -/
def climb (rx ry : ℕ) : Stmt :=
  .loop (.bin .lt (.load (.bin .add TreeDP.two_n (.reg ry)))
      (.load (.bin .add TreeDP.two_n (.reg rx))))
    (.assign rx (.load (.bin .add (.reg 1) (.reg rx))))

/-- `while a ≠ b do (a := parent[a]; b := parent[b])` (registers `2`, `3`). -/
def meet : Stmt :=
  .loop (.bin .sub (.const 1) (.bin .eq (.reg 2) (.reg 3)))
    (.seq (.assign 2 (.load (.bin .add (.reg 1) (.reg 2))))
      (.assign 3 (.load (.bin .add (.reg 1) (.reg 3)))))

/-- One query: from `a = u`, `b = v` in registers `2, 3`, leaves `lca(u, v)` in both. -/
def lcaQ : Stmt := .seq (climb 2 3) (.seq (climb 3 2) meet)

/-- One iteration of the query loop: load the query, answer it, store the answer, `i := i + 1`. -/
def qBody : Stmt :=
  .seq (.assign 2 (.load (.bin .add (.reg 4) (.reg 0))))
    (.seq (.assign 3 (.load (.bin .add (.reg 5) (.reg 0))))
      (.seq lcaQ
        (.seq (.store (.bin .add (.reg 6) (.reg 0)) (.reg 2))
          (.assign 0 (.bin .add (.reg 0) (.const 1))))))

/-- All queries `i = regs 0, …, q − 1` (`q` in register `7`). -/
def lcaLoop : Stmt := .loop (.bin .lt (.reg 0) (.reg 7)) qBody

variable {n : ℕ} (T : RootedTree (Fin n))

/-- The tree layout: `n` in register `1`, parents at `n + v`, relative depths at `2n + v`. -/
def Tree (st : State) : Prop :=
  st.regs 1 = n ∧ (∀ v : Fin n, st.mem (n + v) = T.parent v) ∧
    ∀ v : Fin n, st.mem (n + n + v) + T.depth T.root = T.depth v

/-- The output of the verified forward pass `TreeDP.fwdLoop` is a valid input. -/
lemma tree_of_good {σ : Fin n ≃ Fin n} {R0 : ℕ → ℝ} {st : State}
    (hl : TreeDP.Layout T σ st) (hg : ∀ v, TreeDP.Good T σ R0 st v) : Tree T st :=
  ⟨hl.1, hl.2.2, fun v => (hg v).1⟩

variable {T}

lemma tree_upd {st : State} (ht : Tree T st) {r : ℕ} (hr : r ≠ 1) (x : ℕ) :
    Tree T { st with regs := Function.update st.regs r x } := by
  obtain ⟨h1, h2, h3⟩ := ht
  exact ⟨by simp [Function.update_of_ne hr.symm, h1], h2, h3⟩

/-- Registers `2` and `3` set to `a`, `b`. -/
def setR (st : State) (a b : ℕ) : State :=
  { st with regs := Function.update (Function.update st.regs 2 a) 3 b }

lemma upd_upd (R : ℕ → ℕ) (a b a' b' : ℕ) :
    Function.update (Function.update (Function.update (Function.update R 2 a) 3 b) 2 a') 3 b' =
      Function.update (Function.update R 2 a') 3 b' := by
  funext r
  by_cases h3 : r = 3
  · subst h3; simp
  · by_cases h2 : r = 2
    · subst h2; simp
    · simp [Function.update_of_ne h3, Function.update_of_ne h2]

lemma iter_pred {α : Type*} (f : α → α) {m k : ℕ} (h : k + 1 ≤ m) (x : α) :
    f (f^[m - (k + 1)] x) = f^[m - k] x := by
  rw [show m - k = (m - (k + 1)) + 1 by omega, Function.iterate_succ_apply']

section Prog

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Climbing.** From `st0` with `x` in `rx` and `y` in `ry`, `climb rx ry` lifts `x` by
`depth x − depth y` steps (to depth `min(depth x, depth y)`), changing nothing else. -/
theorem climb_triple (hw : 3 * n + 2 < 2 ^ w) {rx ry : ℕ} (hrx : rx ≠ 1) (hxy : rx ≠ ry)
    {st0 : State} (ht : Tree T st0) {x y : Fin n} (hx : st0.regs rx = x)
    (hy : st0.regs ry = y) :
    Triple w p ω (fun st => st = st0) (climb rx ry)
      (fun o st => o = .normal ∧
        st = { st0 with regs := (Function.update st0.regs rx
          ((T.parent^[T.depth x - T.depth y] x : Fin n) : ℕ)) })
      ((T.depth x - T.depth y) * 19 + 14) := by
  set d := T.depth x - T.depth y with hd
  obtain ⟨h1, hpar, hdep⟩ := ht
  have hw1 : 1 < 2 ^ w := by omega
  have hry : y = st0.regs ry := hy.symm
  have hroot_y := depth_root_le T y
  have hroot_x := depth_root_le T x
  have hdk : ∀ k, k ≤ d → T.depth (T.parent^[d - k] x) = T.depth x - (d - k) :=
    fun k hk => depth_iterate T (by omega)
  have hnn : n + n < 2 ^ w := by omega
  have hb : ∀ v : Fin n, n + n + (v : ℕ) < 2 ^ w := fun v => by have := v.2; omega
  have hb1 : ∀ v : Fin n, n + (v : ℕ) < 2 ^ w := fun v => by have := v.2; omega
  have h1' : ∀ a : ℕ, Function.update st0.regs rx a 1 = n := fun a => by
    rw [Function.update_of_ne (Ne.symm hrx), h1]
  have hy' : ∀ a : ℕ, Function.update st0.regs rx a ry = y := fun a => by
    rw [Function.update_of_ne (Ne.symm hxy), hy]
  let I : ℕ → State → Prop := fun k st => k ≤ d ∧
    st = { st0 with regs := (Function.update st0.regs rx ((T.parent^[d - k] x : Fin n) : ℕ)) }
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I)
    (e := .bin .lt (.load (.bin .add TreeDP.two_n (.reg ry)))
      (.load (.bin .add TreeDP.two_n (.reg rx))))
    (body := .assign rx (.load (.bin .add (.reg 1) (.reg rx)))) (b := 5)
    (fun k st ⟨hk, hst⟩ => by
      subst hst
      refine ⟨1, ?_, one_ne_zero⟩
      have ha := hdk (k + 1) hk
      have hma := hdep (T.parent^[d - (k + 1)] x)
      have hmy := hdep y
      have hlt : st0.mem (n + n + y) < st0.mem (n + n + (T.parent^[d - (k + 1)] x : Fin n)) := by
        omega
      simp [Expr.eval, BinOp.eval, TreeDP.two_n, h1', hy', hnn, hb, hlt, hw1])
    (fun st ⟨hk, hst⟩ => by
      subst hst
      have ha := hdk 0 hk
      simp only [Nat.sub_zero] at ha ⊢
      have hma := hdep (T.parent^[d] x)
      have hmy := hdep y
      have hlt : ¬ st0.mem (n + n + y) < st0.mem (n + n + (T.parent^[d] x : Fin n)) := by
        omega
      simp [Expr.eval, BinOp.eval, TreeDP.two_n, h1', hy', hnn, hb, hlt])
    (fun k => by
      refine triple_conseq (triple_assign rx _ _) (fun st ⟨hk, hst⟩ => ?_) (fun _ _ h => h)
        (by simp [Expr.size])
      subst hst
      refine ⟨((T.parent (T.parent^[d - (k + 1)] x) : Fin n) : ℕ), ?_, rfl, by omega, ?_⟩
      · simp [Expr.eval, BinOp.eval, h1', hb1, hpar]
      · simp only [Function.update_idem, iter_pred T.parent hk x])
    d
  refine triple_conseq hloop (fun st hst => ⟨le_rfl, ?_⟩) (fun o st ⟨ho, _, hst⟩ => ⟨ho, ?_⟩)
    (by simp [Expr.size, TreeDP.two_n])
  · subst hst
    simp only [Nat.sub_self, Function.iterate_zero, id]
    rw [← hx, Function.update_eq_self]
  · simpa using hst

/-- **Meeting.** From `a₀`, `b₀` in registers `2, 3`, if `t` is the first number of joint steps
after which they agree, `meet` ends with the meeting point in both registers. -/
theorem meet_triple (hw : 3 * n + 2 < 2 ^ w) {st0 : State} (ht : Tree T st0) {a0 b0 : Fin n}
    (h2 : st0.regs 2 = a0) (h3 : st0.regs 3 = b0) {t : ℕ}
    (hmin : ∀ j < t, T.parent^[j] a0 ≠ T.parent^[j] b0)
    (heq : T.parent^[t] a0 = T.parent^[t] b0) :
    Triple w p ω (fun st => st = st0) meet
      (fun o st => o = .normal ∧
        st = setR st0 ((T.parent^[t] a0 : Fin n) : ℕ) ((T.parent^[t] a0 : Fin n) : ℕ))
      (t * 17 + 6) := by
  obtain ⟨h1, hpar, hdep⟩ := ht
  have hw1 : 1 < 2 ^ w := by omega
  have hb1 : ∀ v : Fin n, n + (v : ℕ) < 2 ^ w := fun v => by have := v.2; omega
  let I : ℕ → State → Prop := fun k st => k ≤ t ∧
    st = setR st0 ((T.parent^[t - k] a0 : Fin n) : ℕ) ((T.parent^[t - k] b0 : Fin n) : ℕ)
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I)
    (e := .bin .sub (.const 1) (.bin .eq (.reg 2) (.reg 3)))
    (body := .seq (.assign 2 (.load (.bin .add (.reg 1) (.reg 2))))
      (.assign 3 (.load (.bin .add (.reg 1) (.reg 3))))) (b := 11)
    (fun k st ⟨hk, hst⟩ => by
      subst hst
      refine ⟨1, ?_, one_ne_zero⟩
      have hne := hmin (t - (k + 1)) (by omega)
      have hne' : ((T.parent^[t - (k + 1)] a0 : Fin n) : ℕ) ≠
          ((T.parent^[t - (k + 1)] b0 : Fin n) : ℕ) := fun h => hne (Fin.ext h)
      simp [Expr.eval, BinOp.eval, setR, hw1, hne'])
    (fun st ⟨hk, hst⟩ => by
      subst hst
      simp [Expr.eval, BinOp.eval, setR, hw1, heq])
    (fun k => by
      refine triple_conseq (TreeDP.triple_seq_assign (r := 2)
          (e := .load (.bin .add (.reg 1) (.reg 2)))
          (triple_assign 3 (.load (.bin .add (.reg 1) (.reg 3))) _))
        (fun st ⟨hk, hst⟩ => ?_) (fun _ _ h => h) (by simp [Expr.size])
      subst hst
      refine ⟨((T.parent (T.parent^[t - (k + 1)] a0) : Fin n) : ℕ), ?_,
        ((T.parent (T.parent^[t - (k + 1)] b0) : Fin n) : ℕ), ?_, rfl, by omega, ?_⟩
      · simp [Expr.eval, BinOp.eval, setR, h1, hb1, hpar]
      · simp [Expr.eval, BinOp.eval, setR, h1, hb1, hpar]
      · simp only [setR, upd_upd, iter_pred T.parent hk a0, iter_pred T.parent hk b0])
    t
  refine triple_conseq hloop (fun st hst => ⟨le_rfl, ?_⟩) (fun o st ⟨ho, _, hst⟩ => ⟨ho, ?_⟩)
    (by simp [Expr.size])
  · subst hst
    simp only [Nat.sub_self, Function.iterate_zero, id, setR]
    rw [← h2, ← h3, Function.update_eq_self, Function.update_eq_self]
  · rw [hst]; simp [heq]

/-- The path length from `x` to the root. -/
abbrev rd (x : Fin n) : ℕ := T.depth x - T.depth T.root

/-- **One query.** From `u`, `v` in registers `2, 3`, `lcaQ` leaves `lca(u, v)` in both,
changing nothing else, at cost `≤ 19 (rd u + rd v) + 36`. -/
theorem lcaQ_triple (hw : 3 * n + 2 < 2 ^ w) {st0 : State} (ht : Tree T st0) {u v : Fin n}
    (h2 : st0.regs 2 = u) (h3 : st0.regs 3 = v) :
    Triple w p ω (fun st => st = st0) lcaQ
      (fun o st => o = .normal ∧ st = setR st0 (T.lca u v : ℕ) (T.lca u v : ℕ))
      (19 * (rd (T := T) u + rd (T := T) v) + 36) := by
  set a0 := T.parent^[T.depth u - T.depth v] u with ha0
  set b0 := T.parent^[T.depth v - T.depth u] v with hb0
  have hru := depth_root_le T u
  have hrv := depth_root_le T v
  have hda : T.depth a0 = min (T.depth u) (T.depth v) := by
    rw [ha0, depth_iterate T (by omega)]; omega
  have hex : ∃ j, T.parent^[j] a0 = T.parent^[j] b0 := by
    refine ⟨min (T.depth u) (T.depth v) - T.depth T.root, ?_⟩
    have e1 := iterate_rd T a0
    have e2 := iterate_rd T b0
    have hdb : T.depth b0 = min (T.depth u) (T.depth v) := by
      rw [hb0, depth_iterate T (by omega)]; omega
    rw [hda] at e1; rw [hdb] at e2
    rw [e1, e2]
  set t := Nat.find hex with htdef
  have hmin : ∀ j < t, T.parent^[j] a0 ≠ T.parent^[j] b0 := fun j hj => Nat.find_min hex hj
  have heq : T.parent^[t] a0 = T.parent^[t] b0 := Nat.find_spec hex
  have hlca : T.parent^[t] a0 = T.lca u v := climb_lca T u v t hmin heq
  have htle := meet_le T u v t hmin
  -- the three phases
  set st1 : State := { st0 with regs := Function.update st0.regs 2 (a0 : ℕ) } with hst1
  set st2 : State := setR st0 (a0 : ℕ) (b0 : ℕ) with hst2
  have hc1 := climb_triple (w := w) (p := p) (ω := ω) hw (rx := 2) (ry := 3) (by norm_num)
    (by norm_num) ht h2 h3
  have ht1 : Tree T st1 := tree_upd ht (by norm_num) _
  have h31 : st1.regs 3 = v := by simp [hst1, h3]
  have h21 : st1.regs 2 = a0 := by simp [hst1]
  have hc2 := climb_triple (w := w) (p := p) (ω := ω) hw (rx := 3) (ry := 2) (by norm_num)
    (by norm_num) ht1 h31 h21
  have hdv : T.depth v - T.depth a0 = T.depth v - T.depth u := by rw [hda]; omega
  rw [hdv] at hc2
  have ht2 : Tree T st2 := tree_upd (tree_upd ht (by norm_num) _) (by norm_num) _
  have hm := meet_triple (w := w) (p := p) (ω := ω) hw ht2 (a0 := a0) (b0 := b0)
    (by simp [hst2, setR]) (by simp [hst2, setR]) hmin heq
  have h12 := triple_seq hc2 (triple_conseq hm (fun st h => by subst h; rfl) (fun _ _ h => h) le_rfl)
  have hall := triple_seq hc1 (triple_conseq h12 (fun st h => by subst h; rfl) (fun _ _ h => h) le_rfl)
  refine triple_conseq hall (fun _ h => h) (fun o st ⟨ho, hst⟩ => ⟨ho, ?_⟩) ?_
  · rw [hst, hlca, hst2]
    simp [setR, upd_upd]
  · simp only [rd]
    have : T.depth u - T.depth v + t ≤ T.depth u - T.depth T.root := by omega
    have : T.depth v - T.depth u + t ≤ T.depth v - T.depth T.root := by omega
    nlinarith

/-- `lcaQ` in weakest-precondition form. -/
theorem lcaQ_wp (hw : 3 * n + 2 < 2 ^ w) (u v : Fin n) (Q : State → Prop) :
    Triple w p ω (fun st => Tree T st ∧ st.regs 2 = u ∧ st.regs 3 = v ∧
        Q (setR st (T.lca u v : ℕ) (T.lca u v : ℕ))) lcaQ
      (fun o st => o = .normal ∧ Q st) (19 * (rd (T := T) u + rd (T := T) v) + 36) := by
  rintro st ⟨ht, h2, h3, hQ⟩
  obtain ⟨m, o, st', c, he, ⟨ho, hst⟩, hc⟩ := lcaQ_triple (p := p) (ω := ω) hw ht h2 h3 st rfl
  exact ⟨m, o, st', c, he, ⟨ho, hst ▸ hQ⟩, hc⟩

variable (T) in
/-- The query-loop invariant with `k` queries remaining. -/
def QInv (AU AV AO q : ℕ) (U V : ℕ → Fin n) (k : ℕ) (st : State) : Prop :=
  Tree T st ∧ st.regs 0 + k = q ∧ st.regs 4 = AU ∧ st.regs 5 = AV ∧ st.regs 6 = AO ∧
    st.regs 7 = q ∧ (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
    ∀ i < st.regs 0, st.mem (AO + i) = T.lca (U i) (V i)

/-- **One query iteration** (query `i = q − (k+1)`). -/
theorem qBody_triple (hw : 3 * n + 2 < 2 ^ w) {AU AV AO q : ℕ} (hAU : 3 * n ≤ AU)
    (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO) (hAOw : AO + q < 2 ^ w) (U V : ℕ → Fin n) (k : ℕ) :
    Triple w p ω (QInv T AU AV AO q U V (k + 1)) qBody
      (fun o st => o = .normal ∧ QInv T AU AV AO q U V k st)
      (19 * (rd (T := T) (U (q - (k + 1))) + rd (T := T) (V (q - (k + 1)))) + 59) := by
  set i := q - (k + 1) with hi
  let Qf : Outcome → State → Prop := fun o st => o = .normal ∧ QInv T AU AV AO q U V k st
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 2)
    (e := .load (.bin .add (.reg 4) (.reg 0)))
    (TreeDP.triple_seq_assign (r := 3) (e := .load (.bin .add (.reg 5) (.reg 0)))
      (triple_seq (lcaQ_wp (T := T) hw (U i) (V i) _)
        (TreeDP.triple_seq_store (a := .bin .add (.reg 6) (.reg 0)) (e := .reg 2)
          (triple_assign 0 (.bin .add (.reg 0) (.const 1)) Qf))))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size]; omega)
  rintro st ⟨⟨hr1, hpar, hdep⟩, hcnt, h4, h5, h6, h7, hq, hout⟩
  have hr0 : st.regs 0 = i := by omega
  have hiq : i < q := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have hqU := (hq i hiq).1
  have hqV := (hq i hiq).2
  refine ⟨(U i : ℕ), by simp [Expr.eval, BinOp.eval, h4, hr0, hqU, show AU + i < 2 ^ w by omega],
    (V i : ℕ), by simp [Expr.eval, BinOp.eval, h5, hr0, hqV, show AV + i < 2 ^ w by omega], ?_⟩
  refine ⟨⟨by simp [hr1], hpar, hdep⟩, by simp, by simp, ?_⟩
  set l : ℕ := (T.lca (U i) (V i) : ℕ)
  refine ⟨AO + i, l, by simp [Expr.eval, BinOp.eval, setR, h6, hr0,
    show AO + i < 2 ^ w by omega], by simp [Expr.eval, setR], ?_⟩
  refine ⟨i + 1, by simp [Expr.eval, BinOp.eval, setR, hr0, show i + 1 < 2 ^ w by omega, hw1],
    rfl, ?_⟩
  have hne : ∀ a, a < AO → a ≠ AO + i := fun a ha => by omega
  refine ⟨⟨by simp [setR, hr1], fun v => ?_, fun v => ?_⟩, by simp; omega, by simp [setR, h4],
    by simp [setR, h5], by simp [setR, h6], by simp [setR, h7], fun j hj => ?_, fun j hj => ?_⟩
  · have := v.2
    simp [setR, Function.update_of_ne (hne (n + v) (by omega)), hpar]
  · have := v.2
    simp [setR, Function.update_of_ne (hne (n + n + v) (by omega)), hdep]
  · simp [setR, Function.update_of_ne (hne (AU + j) (by omega)),
      Function.update_of_ne (hne (AV + j) (by omega)), hq j hj]
  · simp only [Function.update_self] at hj
    by_cases hji : j = i
    · subst hji; simp [setR, l]
    · have hjo : AO + j ≠ AO + i := by omega
      simp [setR, Function.update_of_ne hjo, hout j (by omega)]

/-- **All queries.** From the tree layout, the queries `(U i, V i)` at `AU + i`, `AV + i`
(`i < q`), registers `0, 4, 5, 6, 7 = 0, AU, AV, AO, q`, `lcaLoop` halts with
`mem (AO + i) = lca (U i) (V i)` for every `i < q`, the tree and the queries unchanged, at cost
`≤ ∑_{i<q} (19 (rd (U i) + rd (V i)) + 63) + 4`. -/
theorem lcaLoop_triple (hw : 3 * n + 2 < 2 ^ w) {AU AV AO q : ℕ} (hAU : 3 * n ≤ AU)
    (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO) (hAOw : AO + q < 2 ^ w) (U V : ℕ → Fin n) :
    Triple w p ω
      (fun st => Tree T st ∧ st.regs 0 = 0 ∧ st.regs 4 = AU ∧ st.regs 5 = AV ∧
        st.regs 6 = AO ∧ st.regs 7 = q ∧ ∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i)
      lcaLoop
      (fun o st => o = .normal ∧ Tree T st ∧
        (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
        ∀ i < q, st.mem (AO + i) = T.lca (U i) (V i))
      (∑ i ∈ range q, (19 * (rd (T := T) (U i) + rd (T := T) (V i)) + 63) + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have h := triple_loop_var (w := w) (p := p) (ω := ω) (I := QInv T AU AV AO q U V)
    (e := .bin .lt (.reg 0) (.reg 7))
    (b := fun k => 19 * (rd (T := T) (U (q - (k + 1))) + rd (T := T) (V (q - (k + 1)))) + 59)
    (fun k st hI => ⟨1, by
      obtain ⟨_, hc, _, _, _, h7, _⟩ := hI
      have hlt : st.regs 0 < q := by omega
      simp [Expr.eval, BinOp.eval, h7, hlt, hw1], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨_, hc, _, _, _, h7, _⟩ := hI
      have : st.regs 0 = q := by omega
      simp [Expr.eval, BinOp.eval, h7, this])
    (qBody_triple hw hAU hAV hAO hAOw U V) q
  refine triple_conseq h
    (fun st ⟨ht, h0, h4, h5, h6, h7, hq⟩ => ⟨ht, by omega, h4, h5, h6, h7, hq, fun i hi => by
      omega⟩)
    (fun o st ⟨ho, ht, hc, _, _, _, _, hq, hout⟩ => ⟨ho, ht, hq, fun i hi => hout i (by omega)⟩)
    ?_
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun i => 19 * (rd (T := T) (U i) + rd (T := T) (V i)) + 63 :=
    ⟨_, rfl⟩
  have hs : ∀ j ∈ range q, 19 * (rd (T := T) (U (q - (j + 1))) + rd (T := T) (V (q - (j + 1))))
      + 59 + (Expr.bin BinOp.lt (Expr.reg 0) (Expr.reg 7)).size + 1 ≤ f (q - 1 - j) := by
    intro j hj
    have : q - 1 - j = q - (j + 1) := by simp at hj; omega
    simp only [hf, Expr.size, this]; omega
  have := sum_le_sum hs
  rw [sum_range_reflect f q, hf] at this
  simp only [Expr.size] at this ⊢
  omega

/-- **All queries, uniform bound:** cost `≤ q (38 n + 63) + 4`. -/
theorem lcaLoop_triple' (hw : 3 * n + 2 < 2 ^ w) {AU AV AO q : ℕ} (hAU : 3 * n ≤ AU)
    (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO) (hAOw : AO + q < 2 ^ w) (U V : ℕ → Fin n) :
    Triple w p ω
      (fun st => Tree T st ∧ st.regs 0 = 0 ∧ st.regs 4 = AU ∧ st.regs 5 = AV ∧
        st.regs 6 = AO ∧ st.regs 7 = q ∧ ∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i)
      lcaLoop
      (fun o st => o = .normal ∧ Tree T st ∧
        (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
        ∀ i < q, st.mem (AO + i) = T.lca (U i) (V i))
      (q * (38 * n + 63) + 4) := by
  refine triple_cost_mono (lcaLoop_triple hw hAU hAV hAO hAOw U V) ?_
  have hbound : ∀ x : Fin n, rd (T := T) x ≤ n := fun x => by
    have := rd_lt_card T x; simp only [Fintype.card_fin] at this
    show T.depth x - T.depth T.root ≤ n; omega
  have : ∑ i ∈ range q, (19 * (rd (T := T) (U i) + rd (T := T) (V i)) + 63) ≤
      ∑ _i ∈ range q, (38 * n + 63) := by
    apply sum_le_sum; intro i _
    have := hbound (U i); have := hbound (V i); omega
  simp at this; omega

end Prog

end

end ExactMinCut.Model.Programs.LCA

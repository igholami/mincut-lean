import Mathlib
import ExactMinCut.Graph.PathExtrema
import ExactMinCut.Model.Programs.LCAProgram

/-!
# Verified `F`-light filter on the machine (Karger–Klein–Tarjan)

Paper reference: the `F`-light test of the Karger–Klein–Tarjan minimum spanning tree algorithm
used in §7/§8 (an edge is discarded when it is the lightest edge on the cycle it closes with the
sampled forest `F`; with the maximum-spanning conventions of `Graph/KKT.lean`, `e` is kept —
`F`-light — iff its endpoints are not joined by the edges of `F` heavier than `e`).

**Representation of the forest.** A rooted tree `T` on `Fin n` (parent array; the single
root `T.root` is its own parent) together with a flag `RL v` for every vertex: the
forest `F` consists of the parent edges `pe v` (an edge of `G` with ends `v`, `parent v`, in either
order) of the non-root vertices with `RL v = true` (`forestOf`). Several trees of a forest are
represented by linking their roots to a common root through edges flagged `false`, which are not
in `F`.

**Mathematics.**
* `joined_forest_iff`: `F` joins `x, y` iff every edge of the tree path of `x, y` is flagged.
* `light_iff`: `e ∈ lightFor G F X w` iff `e ∈ X` and some tree-path edge `g` of the ends of `e` is
  unflagged or has `w (pe g) ≤ w e`.
* `path_bad_iff`: a property holds for some tree-path edge iff it holds for some vertex climbed
  from either endpoint before the least common ancestor.

**Program** (input layout of `LCAProgram.lean` plus flags and weights). Word memory holds the
parent array at `n + v`, relative depths at `2n + v`, flags at `3n + v` (`1` for `RL v = true`);
real memory holds `W v = w (pe v)` at address `v`. Queries `(U i, V i)` are at `AU + i`, `AV + i`
with the query weight at real address `n + i`; the answer bit goes to `AO + i`. Per query, the
endpoints climb to their least common ancestor as in `LCAProgram`, and a found bit (register `8`)
records whether a vertex left behind is unflagged or has weight `≤` the query weight (one opaque
real comparison `rle` per step).

**Results.**
* `lightQ_triple`: one query ends with the found bit equal to
  `[∃ g ∈ pathEdges u v, RL g = false ∨ W g ≤ we]`, cost `≤ 59 (rd u + rd v) + 36`.
* `lightLoop_triple`: all `q` queries, cost `≤ ∑_{i<q} (59 (rd (U i) + rd (V i)) + 72) + 4`;
  `lightLoop_triple'`: `≤ q (118 n + 72) + 4`.
* `lightLoop_lightFor`: for queries that are edges `Q i ∈ X` of `G`, the answer bit is exactly
  `[Q i ∈ lightFor G F X w]`, at cost `≤ q (118 n + 72) + 4`.

Cost is `O(∑ path lengths) ≤ O(q·n)`; the linear-time offline (Komlós/King) algorithm is not
implemented.
-/

namespace ExactMinCut.Model.Programs.Light

open ExactMinCut.Model ExactMinCut.Graph Finset Classical

noncomputable section

/-! ### Mathematics -/

section Math

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V)

lemma anc_depth_le {x a : V} (h : T.Anc x a) : T.depth a ≤ T.depth x := by
  obtain ⟨k, rfl⟩ := h; exact T.depth_iterate_le k x

/-- A vertex climbed fewer than `depth x − depth a` steps is not the root. -/
lemma iter_ne_root {x a : V} {j : ℕ} (hj : j < T.depth x - T.depth a) :
    T.parent^[j] x ≠ T.root := by
  have hra := LCA.depth_root_le T a
  have hd := LCA.depth_iterate T (x := x) (j := j) (by omega)
  intro h; rw [h] at hd; omega

/-- **Vertical segments as climbed vertices.** -/
lemma mem_vert_iff_iter {x a : V} (hxa : T.Anc x a) (g : T.TEdge) :
    g ∈ T.vert x a ↔ ∃ j < T.depth x - T.depth a, (g : V) = T.parent^[j] x := by
  rw [RootedTree.mem_vert]
  have hra := LCA.depth_root_le T a
  have hdxa := anc_depth_le T hxa
  have ea := LCA.eq_iterate_of_anc T hxa
  constructor
  · rintro ⟨⟨j, hj⟩, hna⟩
    refine ⟨j, ?_, hj.symm⟩
    by_contra h
    push Not at h
    apply hna
    refine ⟨j - (T.depth x - T.depth a), ?_⟩
    have h2 : T.parent^[j - (T.depth x - T.depth a)] (T.parent^[T.depth x - T.depth a] x) = g := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h, hj]
    rwa [← ea] at h2
  · rintro ⟨j, hj, hg⟩
    refine ⟨⟨j, hg.symm⟩, fun hag => ?_⟩
    have hd := LCA.depth_iterate T (x := x) (j := j) (by omega)
    obtain ⟨k, hk⟩ := hag
    have := T.depth_iterate_le k a
    rw [hk, hg, hd] at this
    omega

/-- **Path properties via climbing.** -/
theorem path_bad_iff (B : V → Prop) (u v : V) :
    (∃ g ∈ T.pathEdges u v, B g) ↔
      (∃ j < T.depth u - T.depth (T.lca u v), B (T.parent^[j] u)) ∨
        (∃ j < T.depth v - T.depth (T.lca u v), B (T.parent^[j] v)) := by
  obtain ⟨hul, hvl, -⟩ := T.lca_spec u v
  constructor
  · rintro ⟨g, hg, hB⟩
    rw [RootedTree.pathEdges_eq_union, mem_union] at hg
    rcases hg with hg | hg
    · obtain ⟨j, hj, hgj⟩ := (mem_vert_iff_iter T hul g).1 hg
      exact Or.inl ⟨j, hj, hgj ▸ hB⟩
    · obtain ⟨j, hj, hgj⟩ := (mem_vert_iff_iter T hvl g).1 hg
      exact Or.inr ⟨j, hj, hgj ▸ hB⟩
  · rintro (⟨j, hj, hB⟩ | ⟨j, hj, hB⟩)
    · refine ⟨⟨_, iter_ne_root T hj⟩, ?_, hB⟩
      rw [RootedTree.pathEdges_eq_union, mem_union]
      exact Or.inl ((mem_vert_iff_iter T hul _).2 ⟨j, hj, rfl⟩)
    · refine ⟨⟨_, iter_ne_root T hj⟩, ?_, hB⟩
      rw [RootedTree.pathEdges_eq_union, mem_union]
      exact Or.inr ((mem_vert_iff_iter T hvl _).2 ⟨j, hj, rfl⟩)

/-! #### The forest of flagged parent edges -/

variable {E : Type*} [Fintype E] [DecidableEq E] {G : Multigraph V E}

/-- The forest: parent edges `pe v` of the non-root vertices with `R v`. -/
def forestOf (pe : V → E) (R : V → Prop) : Finset E :=
  (univ.filter fun v => v ≠ T.root ∧ R v).image pe

/-- `pe v` is an edge of `G` joining `v` and its parent (whenever `R v`). -/
def ParentEdges (G : Multigraph V E) (pe : V → E) (R : V → Prop) : Prop :=
  ∀ v, v ≠ T.root → R v → G.ends (pe v) = (v, T.parent v) ∨ G.ends (pe v) = (T.parent v, v)

variable {T}

/-- Climbing along flagged parent edges stays joined. -/
lemma joined_climb {pe : V → E} {R : V → Prop} (hpe : ParentEdges T G pe R) (x : V) :
    ∀ k, (∀ j < k, T.parent^[j] x ≠ T.root → R (T.parent^[j] x)) →
      G.Joined (forestOf T pe R) x (T.parent^[k] x) := by
  intro k
  induction k with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro h
    have hk := ih fun j hj => h j (by omega)
    rw [Function.iterate_succ_apply']
    by_cases hr : T.parent^[k] x = T.root
    · rw [hr, T.parent_root]; rwa [hr] at hk
    · refine hk.tail ⟨pe (T.parent^[k] x), ?_, hpe _ hr (h k (by omega) hr)⟩
      exact mem_image.2 ⟨_, mem_filter.2 ⟨mem_univ _, hr, h k (by omega) hr⟩, rfl⟩

/-- A path of flagged edges never crosses an unflagged tree edge. -/
lemma joined_sep {pe : V → E} {R : V → Prop} (hpe : ParentEdges T G pe R) {g : T.TEdge}
    (hg : ¬R g) {a b : V} (h : G.Joined (forestOf T pe R) a b) :
    (T.Anc a g ↔ T.Anc b g) := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hst ih =>
    refine ih.trans ?_
    rename_i b' c _
    obtain ⟨f, hf, hends⟩ := hst
    obtain ⟨h', hh', rfl⟩ := mem_image.1 hf
    obtain ⟨-, hroot, hR⟩ := mem_filter.1 hh'
    have hne : (g : V) ≠ h' := fun e => hg (e ▸ hR)
    have key : T.Anc h' g ↔ T.Anc (T.parent h') g := by
      rw [T.anc_iff_of_ne_root (x := h') (g : V)]
      simp [hne]
    rcases hpe h' hroot hR with hp | hp <;> rcases hends with he | he <;>
      rw [hp] at he <;> simp only [Prod.mk.injEq] at he <;> obtain ⟨h1, h2⟩ := he <;>
      subst h1 <;> subst h2
    · exact key
    · exact key.symm
    · exact key.symm
    · exact key

/-- **Connectivity by a forest of flagged parent edges.** `F` joins `x` and `y` iff every edge on
the tree path of `x, y` is flagged. -/
theorem joined_forest_iff {pe : V → E} {R : V → Prop} (hpe : ParentEdges T G pe R) (x y : V) :
    G.Joined (forestOf T pe R) x y ↔ ∀ g ∈ T.pathEdges x y, R g := by
  constructor
  · intro h g hg
    by_contra hR
    exact (RootedTree.mem_pathEdges T).1 hg (joined_sep hpe hR h)
  · intro h
    obtain ⟨hxl, hyl, -⟩ := T.lca_spec x y
    have side : ∀ z, T.Anc z (T.lca x y) → T.vert z (T.lca x y) ⊆ T.pathEdges x y →
        G.Joined (forestOf T pe R) z (T.lca x y) := by
      intro z hz hsub
      rw [LCA.eq_iterate_of_anc T hz]
      refine joined_climb hpe z _ fun j hj hne => ?_
      have hm := (mem_vert_iff_iter T hz ⟨_, hne⟩).2 ⟨j, hj, rfl⟩
      exact h _ (hsub hm)
    have hx := side x hxl (by rw [RootedTree.pathEdges_eq_union]; exact subset_union_left)
    have hy := side y hyl (by rw [RootedTree.pathEdges_eq_union]; exact subset_union_right)
    have hsymm : ∀ a b, G.Joined (forestOf T pe R) a b → G.Joined (forestOf T pe R) b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        obtain ⟨e, he, h⟩ := hst
        exact Relation.ReflTransGen.head ⟨e, he, h.symm⟩ ih
    exact hx.trans (hsymm _ _ hy)

/-- **The light-edge test against the tree path.** With `F` the flagged parent edges,
`e ∈ lightFor G F X w` iff `e ∈ X` and some tree-path edge `g` of the ends of `e` is unflagged or
has `w (pe g) ≤ w e`. -/
theorem light_iff {pe : V → E} {RL : V → Bool} (hpe : ParentEdges T G pe (fun v => RL v = true))
    (X : Finset E) (w : E → ℝ) (e : E) :
    e ∈ lightFor G (forestOf T pe fun v => RL v = true) X w ↔ e ∈ X ∧
      ∃ g ∈ T.pathEdges (G.ends e).1 (G.ends e).2, RL g = false ∨ w (pe g) ≤ w e := by
  unfold lightFor
  rw [mem_filter]
  refine and_congr_right fun _ => ?_
  have hF : (forestOf T pe fun v => RL v = true).filter (fun f => w e < w f) =
      forestOf T pe (fun v => RL v = true ∧ w e < w (pe v)) := by
    ext f
    simp only [forestOf, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨v, ⟨hv, hR⟩, rfl⟩, hw⟩; exact ⟨v, ⟨hv, hR, hw⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hR, hw⟩, rfl⟩; exact ⟨⟨v, ⟨hv, hR⟩, rfl⟩, hw⟩
  have hpe' : ParentEdges T G pe (fun v => RL v = true ∧ w e < w (pe v)) :=
    fun v hv hR => hpe v hv hR.1
  rw [hF, joined_forest_iff hpe']
  push Not
  refine exists_congr fun g => and_congr_right fun _ => ?_
  cases RL g <;> simp

end Math

/-! ### Programs -/

/-- `3n` (register `1` holds `n`). -/
def three_n : Expr := .bin .add TreeDP.two_n (.reg 1)

/-- `[the vertex in register r is unflagged] + [its weight ≤ real register 0]`. -/
def badE (r : ℕ) : Expr :=
  .bin .add (.bin .eq (.load (.bin .add three_n (.reg r))) (.const 0))
    (.rle (.load (.reg r)) (.reg 0))

/-- Found bit update: `found := [found + bad(r) > 0]`. -/
def updE (r : ℕ) : Expr := .bin .lt (.const 0) (.bin .add (.reg 8) (badE r))

/-- `while depth[x] > depth[y] do (found := found ∨ bad x; x := parent[x])`. -/
def climbF (rx ry : ℕ) : Stmt :=
  .loop (.bin .lt (.load (.bin .add TreeDP.two_n (.reg ry)))
      (.load (.bin .add TreeDP.two_n (.reg rx))))
    (.seq (.assign 8 (updE rx)) (.assign rx (.load (.bin .add (.reg 1) (.reg rx)))))

/-- `while a ≠ b do (found := found ∨ bad a ∨ bad b; a := parent[a]; b := parent[b])`. -/
def meetF : Stmt :=
  .loop (.bin .sub (.const 1) (.bin .eq (.reg 2) (.reg 3)))
    (.seq (.assign 8 (updE 2)) (.seq (.assign 8 (updE 3))
      (.seq (.assign 2 (.load (.bin .add (.reg 1) (.reg 2))))
        (.assign 3 (.load (.bin .add (.reg 1) (.reg 3)))))))

/-- One query: from `u, v` in registers `2, 3` (found bit `0` in register `8`, query weight in
real register `0`). -/
def lightQ : Stmt := .seq (climbF 2 3) (.seq (climbF 3 2) meetF)

/-- One iteration of the query loop. -/
def qBody : Stmt :=
  .seq (.assign 2 (.load (.bin .add (.reg 4) (.reg 0))))
    (.seq (.assign 3 (.load (.bin .add (.reg 5) (.reg 0))))
      (.seq (.rassign 0 (.load (.bin .add (.reg 1) (.reg 0))))
        (.seq (.assign 8 (.const 0))
          (.seq lightQ
            (.seq (.store (.bin .add (.reg 6) (.reg 0)) (.reg 8))
              (.assign 0 (.bin .add (.reg 0) (.const 1))))))))

/-- All queries `i = regs 0, …, q − 1` (`q` in register `7`). -/
def lightLoop : Stmt := .loop (.bin .lt (.reg 0) (.reg 7)) qBody

variable {n : ℕ} {T : RootedTree (Fin n)}

/-- The indicator `[P] ∈ {0, 1}` (with the classical decision procedure, so that all found bits
are syntactically comparable). -/
def ind (P : Prop) : ℕ := if P then 1 else 0

/-- Flags at word address `3n + v`, weights at real address `v`. -/
def Flags (RL : Fin n → Bool) (W : Fin n → ℝ) (st : State) : Prop :=
  (∀ v : Fin n, st.mem (n + n + n + v) = if RL v then 1 else 0) ∧ ∀ v : Fin n, st.rmem v = W v

/-- The test at a climbed vertex: unflagged, or weight at most the query weight. -/
def Bad (RL : Fin n → Bool) (W : Fin n → ℝ) (we : ℝ) (x : Fin n) : Prop := RL x = false ∨ W x ≤ we

lemma flags_regs {RL : Fin n → Bool} {W : Fin n → ℝ} {st : State} (h : Flags RL W st)
    (R : ℕ → ℕ) (RR : ℕ → ℝ) : Flags RL W { st with regs := R, rregs := RR } := h

lemma exists_lt_succ' (B : ℕ → Prop) (m : ℕ) :
    (∃ j < m + 1, B j) ↔ (∃ j < m, B j) ∨ B m := by
  constructor
  · rintro ⟨j, hj, hb⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact Or.inl ⟨j, h, hb⟩
    · exact Or.inr hb
  · rintro (⟨j, hj, hb⟩ | hb)
    · exact ⟨j, by omega, hb⟩
    · exact ⟨m, by omega, hb⟩

lemma exists_lt_add_iter {α : Type*} (f : α → α) (B : α → Prop) (x : α) (a t : ℕ) :
    (∃ j < a + t, B (f^[j] x)) ↔ (∃ j < a, B (f^[j] x)) ∨ ∃ j < t, B (f^[j] (f^[a] x)) := by
  constructor
  · rintro ⟨j, hj, hb⟩
    by_cases h : j < a
    · exact Or.inl ⟨j, h, hb⟩
    · refine Or.inr ⟨j - a, by omega, ?_⟩
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · rintro (⟨j, hj, hb⟩ | ⟨j, hj, hb⟩)
    · exact ⟨j, by omega, hb⟩
    · refine ⟨j + a, by omega, ?_⟩
      rwa [Function.iterate_add_apply]

section Prog

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Evaluation of the found-bit update. -/
lemma updE_eval (hw : 4 * n + 2 < 2 ^ w) {RL : Fin n → Bool} {W : Fin n → ℝ} {we : ℝ}
    {st : State} (h1 : st.regs 1 = n) (hf : Flags RL W st) (hwe : st.rregs 0 = we) {r : ℕ}
    {x : Fin n} (hx : st.regs r = x) (P : Prop) (h8 : st.regs 8 = ind P) :
    (updE r).eval w st = some (ind (P ∨ Bad RL W we x)) := by
  unfold ind at h8 ⊢
  have hx' := x.2
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hw
    · exact h
  have hm : st.mem (n + n + n + x) = if RL x then 1 else 0 := hf.1 x
  have hr : st.rmem x = W x := hf.2 x
  have b1 : n + n < 2 ^ w := by omega
  have b2 : n + n + n < 2 ^ w := by omega
  have b3 : n + n + n + (x : ℕ) < 2 ^ w := by omega
  have c0 : 0 < 2 ^ w := by omega
  have c1 : 1 < 2 ^ w := by omega
  have c2 : 2 < 2 ^ w := by omega
  have c3 : 3 < 2 ^ w := by omega
  cases hRL : RL x <;> by_cases hP : P <;> by_cases hW : W x ≤ we <;>
    simp [updE, badE, three_n, TreeDP.two_n, Expr.eval, RExpr.eval, BinOp.eval, h1, hx, h8, hm,
      hr, hwe, hRL, hP, hW, Bad, b1, b2, b3, c0, c1, c2, c3, hw0]

lemma upd4 {r s : ℕ} (h : r ≠ s) (R : ℕ → ℕ) (a b b' a' : ℕ) :
    Function.update (Function.update (Function.update (Function.update R r a) s b) s b') r a' =
      Function.update (Function.update R r a') s b' := by
  funext t
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma flag_step (P : Prop) (B : ℕ → Prop) (m : ℕ) :
    ind ((P ∨ ∃ j < m, B j) ∨ B m) = ind (P ∨ ∃ j < m + 1, B j) := by
  congr 1; simp only [exists_lt_succ', or_assoc]

/-- **Climbing with the found bit.** From `st0` with `x` in `rx`, `y` in `ry` and found bit
`[P]`, `climbF rx ry` lifts `x` by `d = depth x − depth y` steps and sets the found bit to
`[P ∨ ∃ j < d, bad (parent^j x)]`, changing nothing else. -/
theorem climbF_triple (hw : 4 * n + 2 < 2 ^ w) {RL : Fin n → Bool} {W : Fin n → ℝ} {we : ℝ}
    {rx ry : ℕ} (hrx : rx ≠ 1) (hxy : rx ≠ ry) (hx8 : rx ≠ 8) (hy8 : ry ≠ 8)
    {st0 : State} (ht : LCA.Tree T st0) (hf : Flags RL W st0) (hwe : st0.rregs 0 = we)
    {x y : Fin n} (hx : st0.regs rx = x) (hy : st0.regs ry = y) (P : Prop)
    (h8 : st0.regs 8 = ind P) :
    Triple w p ω (fun st => st = st0) (climbF rx ry)
      (fun o st => o = .normal ∧
        st = { st0 with regs := (Function.update (Function.update st0.regs rx
          ((T.parent^[T.depth x - T.depth y] x : Fin n) : ℕ)) 8
          (ind (P ∨ ∃ j < T.depth x - T.depth y, Bad RL W we (T.parent^[j] x)))) })
      ((T.depth x - T.depth y) * 40 + 14) := by
  set d := T.depth x - T.depth y with hd
  have ht' := ht
  obtain ⟨h1, hpar, hdep⟩ := ht
  have hw1 : 1 < 2 ^ w := by omega
  have hroot_y := LCA.depth_root_le T y
  have hroot_x := LCA.depth_root_le T x
  have hdk : ∀ k, k ≤ d → T.depth (T.parent^[d - k] x) = T.depth x - (d - k) :=
    fun k hk => LCA.depth_iterate T (by omega)
  have hnn : n + n < 2 ^ w := by omega
  have hb : ∀ v : Fin n, n + n + (v : ℕ) < 2 ^ w := fun v => by have := v.2; omega
  have hb1 : ∀ v : Fin n, n + (v : ℕ) < 2 ^ w := fun v => by have := v.2; omega
  have h18 : (1 : ℕ) ≠ 8 := by norm_num
  let fl : ℕ → ℕ := fun m => ind (P ∨ ∃ j < m, Bad RL W we (T.parent^[j] x))
  let S : ℕ → State := fun k => { st0 with regs := (Function.update (Function.update st0.regs rx
      ((T.parent^[d - k] x : Fin n) : ℕ)) 8 (fl (d - k))) }
  have hS1 : ∀ k, (S k).regs 1 = n := fun k => by
    simp [S, Function.update_of_ne (Ne.symm hrx), h1]
  have hSy : ∀ k, (S k).regs ry = y := fun k => by
    simp [S, Function.update_of_ne (Ne.symm hxy), Function.update_of_ne hy8, hy]
  have hSx : ∀ k, (S k).regs rx = (T.parent^[d - k] x : Fin n) := fun k => by
    simp [S, Function.update_of_ne hx8]
  have hS8 : ∀ k, (S k).regs 8 = fl (d - k) := fun k => by simp [S]
  have hStree : ∀ k, LCA.Tree T (S k) := fun k =>
    ⟨hS1 k, fun v => by simp [S, hpar], fun v => by simp [S, hdep]⟩
  have hSf : ∀ k, Flags RL W (S k) := fun k => hf
  have hSmem : ∀ k, (S k).mem = st0.mem := fun k => rfl
  have hSd : S d = st0 := by
    have hfl : fl 0 = st0.regs 8 := by simp [fl, h8]
    simp only [S, Nat.sub_self, Function.iterate_zero, id, hfl]
    rw [← hx, Function.update_eq_self, Function.update_eq_self]
  let I : ℕ → State → Prop := fun k st => k ≤ d ∧ st = S k
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I)
    (e := .bin .lt (.load (.bin .add TreeDP.two_n (.reg ry)))
      (.load (.bin .add TreeDP.two_n (.reg rx))))
    (body := .seq (.assign 8 (updE rx)) (.assign rx (.load (.bin .add (.reg 1) (.reg rx)))))
    (b := 26)
    (fun k st ⟨hk, hst⟩ => by
      subst hst
      refine ⟨1, ?_, one_ne_zero⟩
      have ha := hdk (k + 1) hk
      have hma := hdep (T.parent^[d - (k + 1)] x)
      have hmy := hdep y
      have hlt : st0.mem (n + n + y) < st0.mem (n + n + (T.parent^[d - (k + 1)] x : Fin n)) := by
        omega
      simp [Expr.eval, BinOp.eval, TreeDP.two_n, hS1, hSy, hSx, hnn, hb, hSmem, hlt, hw1])
    (fun st ⟨hk, hst⟩ => by
      subst hst
      have ha := hdk 0 hk
      simp only [Nat.sub_zero] at ha
      have hma := hdep (T.parent^[d] x)
      have hmy := hdep y
      have hlt : ¬ st0.mem (n + n + y) < st0.mem (n + n + (T.parent^[d] x : Fin n)) := by
        omega
      have hSx0 := hSx 0
      simp only [Nat.sub_zero] at hSx0
      simp [Expr.eval, BinOp.eval, TreeDP.two_n, hS1, hSy, hSx0, hnn, hb, hSmem, hlt])
    (fun k => by
      refine triple_conseq (TreeDP.triple_seq_assign (r := 8) (e := updE rx)
          (triple_assign rx (.load (.bin .add (.reg 1) (.reg rx))) _))
        (fun st ⟨hk, hst⟩ => ?_) (fun _ _ h => h)
        (by simp [Expr.size, updE, badE, three_n, TreeDP.two_n, RExpr.size])
      subst hst
      have hval := updE_eval hw (hS1 (k + 1)) (hSf (k + 1)) (by simpa [S] using hwe)
        (hSx (k + 1)) (P ∨ ∃ j < d - (k + 1), Bad RL W we (T.parent^[j] x))
        (hS8 (k + 1))
      refine ⟨_, hval, ((T.parent (T.parent^[d - (k + 1)] x) : Fin n) : ℕ), ?_, rfl, by omega, ?_⟩
      · simp [Expr.eval, BinOp.eval, Function.update_of_ne hx8, hS1, hSx, hb1, hSmem, hpar]
      · have hdk1 : d - k = d - (k + 1) + 1 := by omega
        simp only [S]
        rw [upd4 hx8, hdk1, flag_step, Function.iterate_succ_apply'])
    d
  refine triple_conseq hloop (fun st hst => ⟨le_rfl, by rw [hst, hSd]⟩)
    (fun o st ⟨ho, _, hst⟩ => ⟨ho, ?_⟩) (by simp [Expr.size, TreeDP.two_n])
  rw [hst]; simp [S, fl]

lemma upd_meet (R : ℕ → ℕ) (A B F v1 v2 A' B' : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update R 2 A) 3 B) 8 F) 8 v1) 8 v2) 2 A') 3 B' =
      Function.update (Function.update (Function.update R 2 A') 3 B') 8 v2 := by
  funext t
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma flag_step2 (P : Prop) (Ba Bb : ℕ → Prop) (m : ℕ) :
    ind (((P ∨ ∃ j < m, Ba j ∨ Bb j) ∨ Ba m) ∨ Bb m) = ind (P ∨ ∃ j < m + 1, Ba j ∨ Bb j) := by
  congr 1; simp only [exists_lt_succ', or_assoc]

/-- **Meeting with the found bit.** From `a₀, b₀` in registers `2, 3` and found bit `[P]`, if `t`
is the first number of joint steps after which they agree, `meetF` ends with the meeting point
in both registers and the found bit `[P ∨ ∃ j < t, bad (parent^j a₀) ∨ bad (parent^j b₀)]`. -/
theorem meetF_triple (hw : 4 * n + 2 < 2 ^ w) {RL : Fin n → Bool} {W : Fin n → ℝ} {we : ℝ}
    {st0 : State} (ht : LCA.Tree T st0) (hf : Flags RL W st0) (hwe : st0.rregs 0 = we)
    {a0 b0 : Fin n} (h2 : st0.regs 2 = a0) (h3 : st0.regs 3 = b0) (P : Prop)
    (h8 : st0.regs 8 = ind P) {t : ℕ}
    (hmin : ∀ j < t, T.parent^[j] a0 ≠ T.parent^[j] b0)
    (heq : T.parent^[t] a0 = T.parent^[t] b0) :
    Triple w p ω (fun st => st = st0) meetF
      (fun o st => o = .normal ∧
        st = { st0 with regs := (Function.update (Function.update (Function.update st0.regs 2
          ((T.parent^[t] a0 : Fin n) : ℕ)) 3 ((T.parent^[t] a0 : Fin n) : ℕ)) 8
          (ind (P ∨ ∃ j < t, Bad RL W we (T.parent^[j] a0) ∨ Bad RL W we (T.parent^[j] b0)))) })
      (t * 59 + 6) := by
  obtain ⟨h1, hpar, hdep⟩ := ht
  have hw1 : 1 < 2 ^ w := by omega
  have hb1 : ∀ v : Fin n, n + (v : ℕ) < 2 ^ w := fun v => by have := v.2; omega
  let fl : ℕ → ℕ := fun m => ind (P ∨ ∃ j < m, Bad RL W we (T.parent^[j] a0) ∨
    Bad RL W we (T.parent^[j] b0))
  let S : ℕ → State := fun k => { st0 with regs := (Function.update (Function.update
      (Function.update st0.regs 2 ((T.parent^[t - k] a0 : Fin n) : ℕ)) 3
      ((T.parent^[t - k] b0 : Fin n) : ℕ)) 8 (fl (t - k))) }
  have hS1 : ∀ k, (S k).regs 1 = n := fun k => by simp [S, h1]
  have hS2 : ∀ k, (S k).regs 2 = (T.parent^[t - k] a0 : Fin n) := fun k => by simp [S]
  have hS3 : ∀ k, (S k).regs 3 = (T.parent^[t - k] b0 : Fin n) := fun k => by simp [S]
  have hS8 : ∀ k, (S k).regs 8 = fl (t - k) := fun k => by simp [S]
  have hSmem : ∀ k, (S k).mem = st0.mem := fun k => rfl
  have hSt : S t = st0 := by
    have hfl : fl 0 = st0.regs 8 := by simp [fl, h8]
    simp only [S, Nat.sub_self, Function.iterate_zero, id, hfl]
    rw [← h2, ← h3, Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]
  let I : ℕ → State → Prop := fun k st => k ≤ t ∧ st = S k
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := I)
    (e := .bin .sub (.const 1) (.bin .eq (.reg 2) (.reg 3)))
    (body := .seq (.assign 8 (updE 2)) (.seq (.assign 8 (updE 3))
      (.seq (.assign 2 (.load (.bin .add (.reg 1) (.reg 2))))
        (.assign 3 (.load (.bin .add (.reg 1) (.reg 3)))))))
    (b := 53)
    (fun k st ⟨hk, hst⟩ => by
      subst hst
      refine ⟨1, ?_, one_ne_zero⟩
      have hne := hmin (t - (k + 1)) (by omega)
      have hne' : ((T.parent^[t - (k + 1)] a0 : Fin n) : ℕ) ≠
          ((T.parent^[t - (k + 1)] b0 : Fin n) : ℕ) := fun h => hne (Fin.ext h)
      simp [Expr.eval, BinOp.eval, hS2, hS3, hw1, hne'])
    (fun st ⟨hk, hst⟩ => by
      subst hst
      have h2' := hS2 0
      have h3' := hS3 0
      simp only [Nat.sub_zero] at h2' h3'
      simp [Expr.eval, BinOp.eval, h2', h3', hw1, heq])
    (fun k => by
      refine triple_conseq (TreeDP.triple_seq_assign (r := 8) (e := updE 2)
          (TreeDP.triple_seq_assign (r := 8) (e := updE 3)
            (TreeDP.triple_seq_assign (r := 2) (e := .load (.bin .add (.reg 1) (.reg 2)))
              (triple_assign 3 (.load (.bin .add (.reg 1) (.reg 3))) _))))
        (fun st ⟨hk, hst⟩ => ?_) (fun _ _ h => h)
        (by simp [Expr.size, updE, badE, three_n, TreeDP.two_n, RExpr.size])
      subst hst
      have htr : LCA.Tree T (S (k + 1)) :=
        ⟨hS1 _, fun v => by simp [S, hpar], fun v => by simp [S, hdep]⟩
      have hval1 := updE_eval hw (hS1 (k + 1)) (show Flags RL W (S (k + 1)) from hf)
        (by simpa [S] using hwe) (hS2 (k + 1))
        (P ∨ ∃ j < t - (k + 1), Bad RL W we (T.parent^[j] a0) ∨ Bad RL W we (T.parent^[j] b0))
        (hS8 (k + 1))
      refine ⟨_, hval1, ?_⟩
      have hval2 := updE_eval (w := w) (r := 3) (x := T.parent^[t - (k + 1)] b0) hw
        (st := { S (k + 1) with regs := (Function.update (S (k + 1)).regs 8 _) }) (by simp [hS1])
        (show Flags RL W (S (k + 1)) from hf) (by simpa [S] using hwe) (by simp [hS3])
        ((P ∨ ∃ j < t - (k + 1), Bad RL W we (T.parent^[j] a0) ∨ Bad RL W we (T.parent^[j] b0)) ∨
          Bad RL W we (T.parent^[t - (k + 1)] a0)) (by simp only [Function.update_self]; rfl)
      refine ⟨_, hval2, ((T.parent (T.parent^[t - (k + 1)] a0) : Fin n) : ℕ), ?_,
        ((T.parent (T.parent^[t - (k + 1)] b0) : Fin n) : ℕ), ?_, rfl, by omega, ?_⟩
      · simp [Expr.eval, BinOp.eval, hS1, hS2, hb1, hSmem, hpar]
      · simp [Expr.eval, BinOp.eval, hS1, hS3, hb1, hSmem, hpar]
      · have htk1 : t - k = t - (k + 1) + 1 := by omega
        simp only [S]
        rw [upd_meet, htk1, flag_step2, Function.iterate_succ_apply',
          Function.iterate_succ_apply'])
    t
  refine triple_conseq hloop (fun st hst => ⟨le_rfl, by rw [hst, hSt]⟩)
    (fun o st ⟨ho, _, hst⟩ => ⟨ho, ?_⟩) (by simp [Expr.size])
  rw [hst]; simp [S, fl, heq]

lemma upd_final (R : ℕ → ℕ) (a0 F1 b0 F2 l F3 : ℕ) :
    Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update R 2 a0) 8 F1) 3 b0) 8 F2) 2 l) 3 l) 8 F3 =
      Function.update (Function.update (Function.update R 2 l) 3 l) 8 F3 := by
  funext t
  simp only [Function.update_apply]
  split_ifs <;> rfl

/-- **One query.** From `u`, `v` in registers `2, 3`, found bit `0` and the query weight `we` in
real register `0`, `lightQ` ends with `lca u v` in registers `2, 3` and the found bit
`[∃ g ∈ pathEdges u v, RL g = false ∨ W g ≤ we]`, at cost `≤ 59 (rd u + rd v) + 36`. -/
theorem lightQ_triple (hw : 4 * n + 2 < 2 ^ w) {RL : Fin n → Bool} {W : Fin n → ℝ} {we : ℝ}
    {st0 : State} (ht : LCA.Tree T st0) (hf : Flags RL W st0) (hwe : st0.rregs 0 = we)
    {u v : Fin n} (h2 : st0.regs 2 = u) (h3 : st0.regs 3 = v) (h8 : st0.regs 8 = 0) :
    Triple w p ω (fun st => st = st0) lightQ
      (fun o st => o = .normal ∧ st = { st0 with regs := (Function.update (Function.update
        (Function.update st0.regs 2 (T.lca u v : ℕ)) 3 (T.lca u v : ℕ)) 8
        (ind (∃ g ∈ T.pathEdges u v, Bad RL W we g))) })
      (59 * (LCA.rd (T := T) u + LCA.rd (T := T) v) + 36) := by
  set a0 := T.parent^[T.depth u - T.depth v] u with ha0
  set b0 := T.parent^[T.depth v - T.depth u] v with hb0
  have hru := LCA.depth_root_le T u
  have hrv := LCA.depth_root_le T v
  have hda : T.depth a0 = min (T.depth u) (T.depth v) := by
    rw [ha0, LCA.depth_iterate T (by omega)]; omega
  have hdb : T.depth b0 = min (T.depth u) (T.depth v) := by
    rw [hb0, LCA.depth_iterate T (by omega)]; omega
  have hex : ∃ j, T.parent^[j] a0 = T.parent^[j] b0 := by
    refine ⟨min (T.depth u) (T.depth v) - T.depth T.root, ?_⟩
    have e1 := LCA.iterate_rd T a0
    have e2 := LCA.iterate_rd T b0
    rw [hda] at e1; rw [hdb] at e2
    rw [e1, e2]
  set t := Nat.find hex with htdef
  have hmin : ∀ j < t, T.parent^[j] a0 ≠ T.parent^[j] b0 := fun j hj => Nat.find_min hex hj
  have heq : T.parent^[t] a0 = T.parent^[t] b0 := Nat.find_spec hex
  have hlca : T.parent^[t] a0 = T.lca u v := LCA.climb_lca T u v t hmin heq
  have htle := LCA.meet_le T u v t hmin
  have hdl : T.depth (T.lca u v) = min (T.depth u) (T.depth v) - t := by
    rw [← hlca, LCA.depth_iterate T (by omega), hda]
  -- phase 1
  have h8' : st0.regs 8 = ind False := by simp [ind, h8]
  have hc1 := climbF_triple (w := w) (p := p) (ω := ω) hw (rx := 2) (ry := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ht hf hwe h2 h3 False h8'
  set P1 : Prop := False ∨ ∃ j < T.depth u - T.depth v, Bad RL W we (T.parent^[j] u) with hP1
  set st1 : State := { st0 with regs := (Function.update (Function.update st0.regs 2 (a0 : ℕ)) 8
    (ind P1)) } with hst1
  have ht1 : LCA.Tree T st1 := ⟨by simp [hst1, ht.1], ht.2.1, ht.2.2⟩
  have hc2 := climbF_triple (w := w) (p := p) (ω := ω) hw (rx := 3) (ry := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ht1 (show Flags RL W st1 from hf)
    (show st1.rregs 0 = we from hwe) (x := v) (y := a0) (by simp [hst1, h3]) (by simp [hst1])
    P1 (by simp [hst1])
  have hdv : T.depth v - T.depth a0 = T.depth v - T.depth u := by rw [hda]; omega
  rw [hdv] at hc2
  set P2 : Prop := P1 ∨ ∃ j < T.depth v - T.depth u, Bad RL W we (T.parent^[j] v) with hP2
  set st2 : State := { st1 with regs := (Function.update (Function.update st1.regs 3 (b0 : ℕ)) 8
    (ind P2)) } with hst2
  have ht2 : LCA.Tree T st2 := ⟨by simp [hst2, hst1, ht.1], ht.2.1, ht.2.2⟩
  have hm := meetF_triple (w := w) (p := p) (ω := ω) hw ht2 (show Flags RL W st2 from hf)
    (show st2.rregs 0 = we from hwe) (a0 := a0) (b0 := b0) (by simp [hst2, hst1])
    (by simp [hst2]) P2 (by simp [hst2]) hmin heq
  have h12 := triple_seq hc2 (triple_conseq hm (fun st h => by subst h; rfl) (fun _ _ h => h) le_rfl)
  have hall := triple_seq hc1 (triple_conseq h12 (fun st h => by subst h; rfl) (fun _ _ h => h) le_rfl)
  refine triple_conseq hall (fun _ h => h) (fun o st ⟨ho, hst⟩ => ⟨ho, ?_⟩) ?_
  · have key : (P2 ∨ ∃ j < t, Bad RL W we (T.parent^[j] a0) ∨ Bad RL W we (T.parent^[j] b0)) ↔
        ∃ g ∈ T.pathEdges u v, Bad RL W we g := by
      have hDu : T.depth u - T.depth (T.lca u v) = (T.depth u - T.depth v) + t := by omega
      have hDv : T.depth v - T.depth (T.lca u v) = (T.depth v - T.depth u) + t := by omega
      rw [path_bad_iff T (Bad RL W we) u v, hDu, hDv, exists_lt_add_iter, exists_lt_add_iter,
        hP2, hP1]
      simp only [false_or]
      constructor
      · rintro ((h | h) | ⟨j, hj, h | h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr ⟨j, hj, h⟩)
        · exact Or.inr (Or.inr ⟨j, hj, h⟩)
      · rintro ((h | ⟨j, hj, h⟩) | (h | ⟨j, hj, h⟩))
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨j, hj, Or.inl h⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨j, hj, Or.inr h⟩
    rw [hst, hst2, hst1]
    simp only [upd_final, hlca]
    congr 2
    exact congrArg ind (propext key)
  · simp only [LCA.rd]
    have : T.depth u - T.depth v + t ≤ T.depth u - T.depth T.root := by omega
    have : T.depth v - T.depth u + t ≤ T.depth v - T.depth T.root := by omega
    nlinarith

/-- `lightQ` in weakest-precondition form. -/
theorem lightQ_wp (hw : 4 * n + 2 < 2 ^ w) {RL : Fin n → Bool} {W : Fin n → ℝ} (we : ℝ)
    (u v : Fin n) (Q : State → Prop) :
    Triple w p ω (fun st => LCA.Tree T st ∧ Flags RL W st ∧ st.rregs 0 = we ∧ st.regs 2 = u ∧
        st.regs 3 = v ∧ st.regs 8 = 0 ∧
        Q { st with regs := (Function.update (Function.update (Function.update st.regs 2
          (T.lca u v : ℕ)) 3 (T.lca u v : ℕ)) 8 (ind (∃ g ∈ T.pathEdges u v, Bad RL W we g))) })
      lightQ (fun o st => o = .normal ∧ Q st) (59 * (LCA.rd (T := T) u + LCA.rd (T := T) v) + 36) := by
  rintro st ⟨ht, hf, hwe, h2, h3, h8, hQ⟩
  obtain ⟨m, o, st', c, he, ⟨ho, hst⟩, hc⟩ :=
    lightQ_triple (p := p) (ω := ω) hw ht hf hwe h2 h3 h8 st rfl
  exact ⟨m, o, st', c, he, ⟨ho, hst ▸ hQ⟩, hc⟩

theorem triple_seq_rassign {r : ℕ} {e : RExpr} {t : Stmt} {M : State → Prop}
    {Q : Outcome → State → Prop} {B : ℕ} (h : Triple w p ω M t Q B) :
    Triple w p ω (fun st => ∃ v, e.eval w st = some v ∧
      M { st with rregs := Function.update st.rregs r v }) (.seq (.rassign r e) t) Q
      (e.size + 1 + B + 1) :=
  triple_seq (triple_conseq (triple_rassign r e (fun o st => o = .normal ∧ M st))
    (fun _ ⟨v, h1, h2⟩ => ⟨v, h1, rfl, h2⟩) (fun _ _ h => h) le_rfl) h

variable (T) in
/-- The query-loop invariant with `k` queries remaining. -/
def QInv (RL : Fin n → Bool) (W : Fin n → ℝ) (AU AV AO q : ℕ) (U V : ℕ → Fin n) (WQ : ℕ → ℝ)
    (k : ℕ) (st : State) : Prop :=
  LCA.Tree T st ∧ Flags RL W st ∧ st.regs 0 + k = q ∧ st.regs 4 = AU ∧ st.regs 5 = AV ∧
    st.regs 6 = AO ∧ st.regs 7 = q ∧ (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
    (∀ i < q, st.rmem (n + i) = WQ i) ∧
    ∀ i < st.regs 0, st.mem (AO + i) = ind (∃ g ∈ T.pathEdges (U i) (V i), Bad RL W (WQ i) g)

/-- **One query iteration** (query `i = q − (k+1)`). -/
theorem qBody_triple (hw : 4 * n + 2 < 2 ^ w) {RL : Fin n → Bool} {W : Fin n → ℝ}
    {AU AV AO q : ℕ} (hAU : 4 * n ≤ AU) (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO)
    (hAOw : AO + q < 2 ^ w) (U V : ℕ → Fin n) (WQ : ℕ → ℝ) (k : ℕ) :
    Triple w p ω (QInv T RL W AU AV AO q U V WQ (k + 1)) qBody
      (fun o st => o = .normal ∧ QInv T RL W AU AV AO q U V WQ k st)
      (59 * (LCA.rd (T := T) (U (q - (k + 1))) + LCA.rd (T := T) (V (q - (k + 1)))) + 68) := by
  set i := q - (k + 1) with hi
  let Qf : Outcome → State → Prop := fun o st => o = .normal ∧ QInv T RL W AU AV AO q U V WQ k st
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 2)
    (e := .load (.bin .add (.reg 4) (.reg 0)))
    (TreeDP.triple_seq_assign (r := 3) (e := .load (.bin .add (.reg 5) (.reg 0)))
      (triple_seq_rassign (r := 0) (e := .load (.bin .add (.reg 1) (.reg 0)))
        (TreeDP.triple_seq_assign (r := 8) (e := .const 0)
          (triple_seq (lightQ_wp (T := T) (RL := RL) (W := W) hw (WQ i) (U i) (V i) _)
            (TreeDP.triple_seq_store (a := .bin .add (.reg 6) (.reg 0)) (e := .reg 8)
              (triple_assign 0 (.bin .add (.reg 0) (.const 1)) Qf))))))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size, RExpr.size]; omega)
  rintro st ⟨⟨hr1, hpar, hdep⟩, hfl, hcnt, h4, h5, h6, h7, hq, hqw, hout⟩
  have hr0 : st.regs 0 = i := by omega
  have hiq : i < q := by omega
  have hw1 : 1 < 2 ^ w := by omega
  have hqU := (hq i hiq).1
  have hqV := (hq i hiq).2
  refine ⟨(U i : ℕ), by simp [Expr.eval, BinOp.eval, h4, hr0, hqU, show AU + i < 2 ^ w by omega],
    (V i : ℕ), by simp [Expr.eval, BinOp.eval, h5, hr0, hqV, show AV + i < 2 ^ w by omega],
    WQ i, by simp [RExpr.eval, Expr.eval, BinOp.eval, hr1, hr0, hqw i hiq,
      show n + i < 2 ^ w by omega], 0, by simp [Expr.eval], ?_⟩
  refine ⟨⟨by simp [hr1], hpar, hdep⟩, hfl, by simp, by simp, by simp, by simp, ?_⟩
  set F : ℕ := ind (∃ g ∈ T.pathEdges (U i) (V i), Bad RL W (WQ i) g) with hF
  refine ⟨AO + i, F, by simp [Expr.eval, BinOp.eval, h6, hr0, show AO + i < 2 ^ w by omega],
    by simp [Expr.eval], ?_⟩
  refine ⟨i + 1, by simp [Expr.eval, BinOp.eval, hr0, show i + 1 < 2 ^ w by omega, hw1],
    rfl, ?_⟩
  have hne : ∀ a, a < AO → a ≠ AO + i := fun a ha => by omega
  refine ⟨⟨by simp [hr1], fun v => ?_, fun v => ?_⟩, ⟨fun v => ?_, hfl.2⟩, by simp; omega,
    by simp [h4], by simp [h5], by simp [h6], by simp [h7], fun j hj => ?_, hqw, fun j hj => ?_⟩
  · have := v.2
    simp [Function.update_of_ne (hne (n + v) (by omega)), hpar]
  · have := v.2
    simp [Function.update_of_ne (hne (n + n + v) (by omega)), hdep]
  · have := v.2
    simp [Function.update_of_ne (hne (n + n + n + v) (by omega)), hfl.1]
  · simp [Function.update_of_ne (hne (AU + j) (by omega)),
      Function.update_of_ne (hne (AV + j) (by omega)), hq j hj]
  · simp only [Function.update_self] at hj
    by_cases hji : j = i
    · subst hji; simp [hF]
    · have hjo : AO + j ≠ AO + i := by omega
      simp [Function.update_of_ne hjo, hout j (by omega)]

/-- **All queries.** From the tree layout, the flags and weights (`Flags`), the queries
`(U i, V i)` at `AU + i`, `AV + i` with weights `WQ i` at real address `n + i` (`i < q`), and
registers `0, 4, 5, 6, 7 = 0, AU, AV, AO, q`, `lightLoop` halts with the answer bit
`[∃ g ∈ pathEdges (U i) (V i), RL g = false ∨ W g ≤ WQ i]` at `AO + i` for every `i < q`, at cost
`≤ ∑_{i<q} (59 (rd (U i) + rd (V i)) + 72) + 4`. -/
theorem lightLoop_triple (hw : 4 * n + 2 < 2 ^ w) {RL : Fin n → Bool} {W : Fin n → ℝ}
    {AU AV AO q : ℕ} (hAU : 4 * n ≤ AU) (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO)
    (hAOw : AO + q < 2 ^ w) (U V : ℕ → Fin n) (WQ : ℕ → ℝ) :
    Triple w p ω
      (fun st => LCA.Tree T st ∧ Flags RL W st ∧ st.regs 0 = 0 ∧ st.regs 4 = AU ∧
        st.regs 5 = AV ∧ st.regs 6 = AO ∧ st.regs 7 = q ∧
        (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
        ∀ i < q, st.rmem (n + i) = WQ i)
      lightLoop
      (fun o st => o = .normal ∧ LCA.Tree T st ∧ Flags RL W st ∧
        ∀ i < q, st.mem (AO + i) = ind (∃ g ∈ T.pathEdges (U i) (V i), Bad RL W (WQ i) g))
      (∑ i ∈ range q, (59 * (LCA.rd (T := T) (U i) + LCA.rd (T := T) (V i)) + 72) + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have h := LCA.triple_loop_var (w := w) (p := p) (ω := ω)
    (I := QInv T RL W AU AV AO q U V WQ) (e := .bin .lt (.reg 0) (.reg 7))
    (b := fun k => 59 * (LCA.rd (T := T) (U (q - (k + 1))) + LCA.rd (T := T) (V (q - (k + 1))))
      + 68)
    (fun k st hI => ⟨1, by
      obtain ⟨_, _, hc, _, _, _, h7, _⟩ := hI
      have hlt : st.regs 0 < q := by omega
      simp [Expr.eval, BinOp.eval, h7, hlt, hw1], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨_, _, hc, _, _, _, h7, _⟩ := hI
      have : st.regs 0 = q := by omega
      simp [Expr.eval, BinOp.eval, h7, this])
    (qBody_triple hw hAU hAV hAO hAOw U V WQ) q
  refine triple_conseq h
    (fun st ⟨ht, hf, h0, h4, h5, h6, h7, hq, hqw⟩ => ⟨ht, hf, by omega, h4, h5, h6, h7, hq, hqw,
      fun i hi => by omega⟩)
    (fun o st ⟨ho, ht, hf, hc, _, _, _, _, _, _, hout⟩ =>
      ⟨ho, ht, hf, fun i hi => hout i (by omega)⟩) ?_
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ,
      f = fun i => 59 * (LCA.rd (T := T) (U i) + LCA.rd (T := T) (V i)) + 72 := ⟨_, rfl⟩
  have hs : ∀ j ∈ range q, 59 * (LCA.rd (T := T) (U (q - (j + 1))) +
      LCA.rd (T := T) (V (q - (j + 1)))) + 68 + (Expr.bin BinOp.lt (Expr.reg 0) (Expr.reg 7)).size
      + 1 ≤ f (q - 1 - j) := by
    intro j hj
    have : q - 1 - j = q - (j + 1) := by simp at hj; omega
    simp only [hf, Expr.size, this]; omega
  have := sum_le_sum hs
  rw [sum_range_reflect f q, hf] at this
  simp only [Expr.size] at this ⊢
  omega

/-- **All queries, uniform bound:** cost `≤ q (118 n + 72) + 4`. -/
theorem lightLoop_triple' (hw : 4 * n + 2 < 2 ^ w) {RL : Fin n → Bool} {W : Fin n → ℝ}
    {AU AV AO q : ℕ} (hAU : 4 * n ≤ AU) (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO)
    (hAOw : AO + q < 2 ^ w) (U V : ℕ → Fin n) (WQ : ℕ → ℝ) :
    Triple w p ω
      (fun st => LCA.Tree T st ∧ Flags RL W st ∧ st.regs 0 = 0 ∧ st.regs 4 = AU ∧
        st.regs 5 = AV ∧ st.regs 6 = AO ∧ st.regs 7 = q ∧
        (∀ i < q, st.mem (AU + i) = U i ∧ st.mem (AV + i) = V i) ∧
        ∀ i < q, st.rmem (n + i) = WQ i)
      lightLoop
      (fun o st => o = .normal ∧ LCA.Tree T st ∧ Flags RL W st ∧
        ∀ i < q, st.mem (AO + i) = ind (∃ g ∈ T.pathEdges (U i) (V i), Bad RL W (WQ i) g))
      (q * (118 * n + 72) + 4) := by
  refine triple_cost_mono (lightLoop_triple hw hAU hAV hAO hAOw U V WQ) ?_
  have hbound : ∀ x : Fin n, LCA.rd (T := T) x ≤ n := fun x => by
    have := LCA.rd_lt_card T x; simp only [Fintype.card_fin] at this
    show T.depth x - T.depth T.root ≤ n; omega
  have : ∑ i ∈ range q, (59 * (LCA.rd (T := T) (U i) + LCA.rd (T := T) (V i)) + 72) ≤
      ∑ _i ∈ range q, (118 * n + 72) := by
    apply sum_le_sum; intro i _
    have := hbound (U i); have := hbound (V i); omega
  simp at this; omega

/-- **The `F`-light filter.** Let `F` be the forest of flagged parent edges of `T` in a
multigraph `G` on `Fin n` (`ParentEdges`), with `w (pe v)` at real address `v`, and let the
queries be edges `Q i ∈ X` of `G` (ends at `AU + i`, `AV + i`, weight `w (Q i)` at real address
`n + i`). Then `lightLoop` writes `[Q i ∈ lightFor G F X w]` at `AO + i` for every `i < q`, at
cost `≤ q (118 n + 72) + 4`. -/
theorem lightLoop_lightFor (hw : 4 * n + 2 < 2 ^ w) {E : Type*} [Fintype E] [DecidableEq E]
    {G : Multigraph (Fin n) E} {pe : Fin n → E} {RL : Fin n → Bool}
    (hpe : ParentEdges T G pe (fun v => RL v = true)) (X : Finset E) (wt : E → ℝ)
    {AU AV AO q : ℕ} (hAU : 4 * n ≤ AU) (hAV : AU + q ≤ AV) (hAO : AV + q ≤ AO)
    (hAOw : AO + q < 2 ^ w) (Q : ℕ → E) (hQX : ∀ i < q, Q i ∈ X) :
    Triple w p ω
      (fun st => LCA.Tree T st ∧ Flags RL (fun v => wt (pe v)) st ∧ st.regs 0 = 0 ∧
        st.regs 4 = AU ∧ st.regs 5 = AV ∧ st.regs 6 = AO ∧ st.regs 7 = q ∧
        (∀ i < q, st.mem (AU + i) = (G.ends (Q i)).1 ∧ st.mem (AV + i) = (G.ends (Q i)).2) ∧
        ∀ i < q, st.rmem (n + i) = wt (Q i))
      lightLoop
      (fun o st => o = .normal ∧
        ∀ i < q, st.mem (AO + i) = ind (Q i ∈ lightFor G (forestOf T pe fun v => RL v = true) X wt))
      (q * (118 * n + 72) + 4) := by
  refine triple_conseq (lightLoop_triple' (W := fun v => wt (pe v)) hw hAU hAV hAO hAOw
    (fun i => (G.ends (Q i)).1) (fun i => (G.ends (Q i)).2) (fun i => wt (Q i))) (fun _ h => h)
    (fun o st ⟨ho, _, _, hout⟩ => ⟨ho, fun i hi => ?_⟩) le_rfl
  rw [hout i hi]
  congr 1
  apply propext
  rw [light_iff hpe X wt (Q i)]
  simp only [Bad, hQX i hi, true_and]

end Prog

end

end ExactMinCut.Model.Programs.Light

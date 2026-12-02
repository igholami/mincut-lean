import Mathlib
import ExactMinCut.Model.Logic
import ExactMinCut.Graph.PathExtrema

/-!
# Verified tree passes on the machine (depths, root-path minima, subtree sums)

Paper reference: the linear-time tree passes used by §5.4 (Lemma 5.7's hierarchy and the
bottom-up evaluation of the candidate shores, `Section05/FamilyEvaluation.lean`) and §7 (path
minima, `Graph/PathExtrema.lean`).

**Input.** A rooted tree `T` on `Fin n` and an ordering `σ : Fin n ≃ Fin n` (position ↦ vertex)
in which every parent comes before its children (`Topo`). Word memory holds the order at
addresses `0, …, n−1` (`mem j = σ j`) and the parent array at `n, …, 2n−1`
(`mem (n + v) = parent v`); register `1` holds `n`. Real memory holds the weight of the tree edge
`v — parent v` at real address `v`, and the vertex values for the subtree sums at `2n + v`.

**Programs.**
* `fwdLoop` (one pass in order): writes the depth below the root at word address `2n + v` and, for
  `v ≠ root`, the minimum weight on the root path of `v` at real address `n + v` (the minimum is
  formed with the real comparison `rle`, the only real operation needed).
* `revLoop` (one pass in reverse order): adds each vertex's accumulator into its parent's, in place
  at real addresses `2n + v`.

**Results.**
* `fwdLoop_triple`: from the input layout, `fwdLoop` halts with
  `depth(v) = T.depth v − T.depth root` and `minUp(v) = min_{g ∈ vert v root} w(g)` (as in
  `Graph/PathExtrema.lean`, so `vertMin_step` is the recursion executed) for every vertex, at cost
  `≤ 61 n + 4`.
* `revLoop_triple`: `revLoop` halts with `acc(x) = ∑_{u : Anc u x} val(u)` (the subtree sum of
  `x`) for every vertex, at cost `≤ 40 n + 2`.
The proofs are by the loop rule `triple_loop` with explicit invariants; the subtree-sum invariant
is the set `S k x` of descendants whose path up to `x` has already been pushed (`S_top`, `S_zero`,
`S_step_ne`, `S_step_par`).

The word size must satisfy `3n + 2 < 2^w` (addresses up to `3n` and the constant `1`).
-/

namespace ExactMinCut.Model.Programs.TreeDP

open ExactMinCut.Model ExactMinCut.Graph Finset Classical

noncomputable section

variable {n : ℕ} (T : RootedTree (Fin n)) (σ : Fin n ≃ Fin n)

/-- Parents come before their children in the order `σ` (position ↦ vertex). -/
def Topo : Prop := ∀ v, v ≠ T.root → σ.symm (T.parent v) < σ.symm v

/-! ### Mathematics of the reverse pass -/

/-- `S k x`: the descendants `u` of `x` whose path up to (excluding) `x` consists of vertices at
positions `≥ k` (already pushed when the reverse pass has processed positions `k, …, n−1`). -/
def S (k : ℕ) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun u => T.Anc u x ∧ ∀ y, T.Anc u y → T.Anc y x → y ≠ x → k ≤ (σ.symm y : ℕ)

variable {T σ}

lemma mem_S {k : ℕ} {x u : Fin n} :
    u ∈ S T σ k x ↔ T.Anc u x ∧ ∀ y, T.Anc u y → T.Anc y x → y ≠ x → k ≤ (σ.symm y : ℕ) := by
  unfold S; rw [mem_filter]; simp

lemma key {k : ℕ} (hk : k < n) (y : Fin n) :
    k ≤ (σ.symm y : ℕ) ↔ k + 1 ≤ (σ.symm y : ℕ) ∨ y = σ ⟨k, hk⟩ := by
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | h
    · left; omega
    · right
      have : σ.symm y = ⟨k, hk⟩ := Fin.ext h.symm
      rw [← this, Equiv.apply_symm_apply]
  · rintro (h | rfl)
    · omega
    · simp

/-- Before any push, `S n x = {x}`. -/
theorem S_top (x : Fin n) : S T σ n x = {x} := by
  ext u
  rw [mem_S, mem_singleton]
  constructor
  · rintro ⟨ha, hy⟩
    by_contra hne
    have := hy u (T.anc_refl u) ha hne
    have := (σ.symm u).2
    omega
  · rintro rfl
    exact ⟨T.anc_refl _, fun y h1 h2 h3 => absurd (T.anc_antisymm h1 h2).symm h3⟩

/-- After all pushes, `S 0 x` is the whole subtree of `x`. -/
theorem S_zero (x : Fin n) : S T σ 0 x = univ.filter fun u => T.Anc u x := by
  ext u; rw [mem_S]; simp

/-- A vertex at position `k` strictly below `x` on a path all of whose vertices below `x` are at
positions `≥ k` is a child of `x`. -/
lemma par_eq_of_below (htopo : Topo T σ) {k : ℕ} {u v x : Fin n} (hvk : (σ.symm v : ℕ) = k)
    (h1 : T.Anc u v) (h2 : T.Anc v x) (h3 : v ≠ x)
    (hS : ∀ y, T.Anc u y → T.Anc y x → y ≠ x → k ≤ (σ.symm y : ℕ)) :
    v ≠ T.root ∧ x = T.parent v := by
  have hvr : v ≠ T.root := by
    rintro rfl
    exact h3 (T.eq_root_of_anc_root h2).symm
  refine ⟨hvr, ?_⟩
  have hpx : T.Anc (T.parent v) x := by
    rcases (T.anc_iff_of_ne_root (x := v) x).1 h2 with h | h
    · exact absurd h.symm h3
    · exact h
  by_contra hne
  have := hS (T.parent v) (T.anc_trans h1 (T.anc_parent v)) hpx (Ne.symm hne)
  have := htopo v hvr
  rw [Fin.lt_def] at this
  omega

/-- Pushing the vertex at position `k` changes no set except its parent's. -/
theorem S_step_ne (htopo : Topo T σ) {k : ℕ} (hk : k < n) {x : Fin n}
    (hx : σ ⟨k, hk⟩ = T.root ∨ x ≠ T.parent (σ ⟨k, hk⟩)) :
    S T σ k x = S T σ (k + 1) x := by
  ext u
  rw [mem_S, mem_S]
  constructor
  · rintro ⟨ha, hy⟩
    refine ⟨ha, fun y h1 h2 h3 => ?_⟩
    rcases (key hk y).1 (hy y h1 h2 h3) with h | rfl
    · exact h
    · exfalso
      obtain ⟨hvr, hxp⟩ := par_eq_of_below htopo (by simp) h1 h2 h3 hy
      rcases hx with h | h
      · exact hvr h
      · exact h hxp
  · rintro ⟨ha, hy⟩
    exact ⟨ha, fun y h1 h2 h3 => le_trans (Nat.le_succ k) (hy y h1 h2 h3)⟩

/-- Pushing the vertex `v` at position `k` adds its set to its parent's, disjointly. -/
theorem S_step_par {k : ℕ} (hk : k < n) (hv : σ ⟨k, hk⟩ ≠ T.root) :
    S T σ k (T.parent (σ ⟨k, hk⟩)) =
        S T σ (k + 1) (T.parent (σ ⟨k, hk⟩)) ∪ S T σ (k + 1) (σ ⟨k, hk⟩) ∧
      Disjoint (S T σ (k + 1) (T.parent (σ ⟨k, hk⟩))) (S T σ (k + 1) (σ ⟨k, hk⟩)) := by
  set v := σ ⟨k, hk⟩ with hvdef
  have hvk : (σ.symm v : ℕ) = k := by simp [hvdef]
  have hpv : ¬ T.Anc (T.parent v) v := T.not_anc_parent_self hv
  have hvne : v ≠ T.parent v := fun h => hpv (h ▸ T.anc_refl v)
  refine ⟨?_, ?_⟩
  · ext u
    rw [mem_union, mem_S, mem_S, mem_S]
    constructor
    · rintro ⟨ha, hy⟩
      by_cases hall : ∀ y, T.Anc u y → T.Anc y (T.parent v) → y ≠ T.parent v →
          k + 1 ≤ (σ.symm y : ℕ)
      · exact Or.inl ⟨ha, hall⟩
      · push Not at hall
        obtain ⟨y, h1, h2, h3, h4⟩ := hall
        have hyv : y = v := by
          rcases (key hk y).1 (hy y h1 h2 h3) with h | h
          · omega
          · exact h
        subst hyv
        refine Or.inr ⟨h1, fun y' g1 g2 g3 => ?_⟩
        have g4 : y' ≠ T.parent v := by
          rintro rfl; exact hpv g2
        rcases (key hk y').1 (hy y' g1 (T.anc_trans g2 (T.anc_parent v)) g4) with h | h
        · exact h
        · exact absurd h g3
    · rintro (⟨ha, hy⟩ | ⟨ha, hy⟩)
      · exact ⟨ha, fun y h1 h2 h3 => le_trans (Nat.le_succ k) (hy y h1 h2 h3)⟩
      · refine ⟨T.anc_trans ha (T.anc_parent v), fun y h1 h2 h3 => ?_⟩
        rcases T.anc_chain ha h1 with h | h
        · rcases (T.anc_iff_of_ne_root (x := v) y).1 h with h' | h'
          · rw [h', hvk]
          · exact absurd (T.anc_antisymm h' h2).symm h3
        · by_cases hyv : y = v
          · rw [hyv, hvk]
          · exact le_trans (Nat.le_succ k) (hy y h1 h hyv)
  · rw [disjoint_left]
    intro u hu1 hu2
    rw [mem_S] at hu1 hu2
    have := hu1.2 v hu2.1 (T.anc_parent v) hvne
    omega

/-! ### Mathematics of the forward pass -/

/-- The weight of a tree edge (stored at the real address of its lower vertex), in `WithTop ℝ`. -/
def wt (R : ℕ → ℝ) : T.TEdge → WithTop ℝ := fun g => ((R (g : Fin n) : ℝ) : WithTop ℝ)

/-- The minimum weight on the root path of `v`. -/
def minUp (R : ℕ → ℝ) (v : Fin n) : WithTop ℝ := (T.vert v T.root).inf (wt (T := T) R)

lemma minUp_of_parent_root (R : ℕ → ℝ) {v : Fin n} (hv : v ≠ T.root)
    (hp : T.parent v = T.root) : minUp (T := T) R v = ((R v : ℝ) : WithTop ℝ) := by
  unfold minUp
  rw [RootedTree.vertMin_step (wt R) (T.anc_root v) hv, hp, RootedTree.vertMin_self]
  simp [wt]

lemma minUp_step (R : ℕ → ℝ) {v : Fin n} (hv : v ≠ T.root) :
    minUp (T := T) R v = ((R v : ℝ) : WithTop ℝ) ⊓ minUp (T := T) R (T.parent v) := by
  unfold minUp
  rw [RootedTree.vertMin_step (wt R) (T.anc_root v) hv]
  simp [wt]

/-! ### Weakest-precondition helpers for the program logic -/

section WP

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem triple_seq_assign {r : ℕ} {e : Expr} {t : Stmt} {M : State → Prop}
    {Q : Outcome → State → Prop} {B : ℕ} (h : Triple w p ω M t Q B) :
    Triple w p ω (fun st => ∃ v, e.eval w st = some v ∧
      M { st with regs := Function.update st.regs r v }) (.seq (.assign r e) t) Q
      (e.size + 1 + B + 1) :=
  triple_seq (triple_conseq (triple_assign r e (fun o st => o = .normal ∧ M st))
    (fun _ ⟨v, h1, h2⟩ => ⟨v, h1, rfl, h2⟩) (fun _ _ h => h) le_rfl) h

theorem triple_seq_store {a e : Expr} {t : Stmt} {M : State → Prop}
    {Q : Outcome → State → Prop} {B : ℕ} (h : Triple w p ω M t Q B) :
    Triple w p ω (fun st => ∃ x v, a.eval w st = some x ∧ e.eval w st = some v ∧
      M { st with mem := Function.update st.mem x v, touched := st.touch x })
      (.seq (.store a e) t) Q (a.size + e.size + 1 + B + 1) :=
  triple_seq (triple_conseq (triple_store a e (fun o st => o = .normal ∧ M st))
    (fun _ ⟨x, v, h1, h2, h3⟩ => ⟨x, v, h1, h2, rfl, h3⟩) (fun _ _ h => h) le_rfl) h

theorem triple_cond_wp {e : Expr} {s t : Stmt} {Ps Pt : State → Prop}
    {Q : Outcome → State → Prop} {B₁ B₂ : ℕ} (hs : Triple w p ω Ps s Q B₁)
    (ht : Triple w p ω Pt t Q B₂) :
    Triple w p ω (fun st => ∃ v, e.eval w st = some v ∧ (v ≠ 0 → Ps st) ∧ (v = 0 → Pt st))
      (.cond e s t) Q (e.size + max B₁ B₂ + 1) := by
  apply triple_cond
  · refine triple_conseq hs (fun st ⟨⟨v, hv, h1, _⟩, v', hv', hv0⟩ => ?_) (fun _ _ h => h) le_rfl
    rw [hv] at hv'; cases hv'; exact h1 hv0
  · refine triple_conseq ht (fun st ⟨⟨v, hv, _, h2⟩, hv'⟩ => ?_) (fun _ _ h => h) le_rfl
    rw [hv] at hv'; cases hv'; exact h2 rfl
  · exact fun st ⟨v, hv, _⟩ => ⟨v, hv⟩

end WP

/-! ### The forward pass: depths and root-path minima -/

/-- `2n` (register `1` holds `n`). -/
def two_n : Expr := .bin .add (.reg 1) (.reg 1)

/-- The minimum step: `minUp(v) := w(v)` if the parent `u` is the root, else `min(w(v), minUp(u))`
(real address `v` holds `w(v)`, real address `n + v` holds `minUp(v)`). -/
def fwdMin : Stmt :=
  .cond (.bin .eq (.reg 3) (.load (.bin .add (.reg 1) (.reg 3))))
    (.rstore (.bin .add (.reg 1) (.reg 2)) (.load (.reg 2)))
    (.cond (.rle (.load (.reg 2)) (.load (.bin .add (.reg 1) (.reg 3))))
      (.rstore (.bin .add (.reg 1) (.reg 2)) (.load (.reg 2)))
      (.rstore (.bin .add (.reg 1) (.reg 2)) (.load (.bin .add (.reg 1) (.reg 3)))))

/-- Root (`v = parent v`): depth `0`. Otherwise `depth(v) := depth(u) + 1` and the minimum step. -/
def fwdBranch : Stmt :=
  .cond (.bin .eq (.reg 2) (.reg 3))
    (.store (.bin .add two_n (.reg 2)) (.const 0))
    (.seq (.store (.bin .add two_n (.reg 2))
        (.bin .add (.load (.bin .add two_n (.reg 3))) (.const 1))) fwdMin)

/-- One iteration: `v := ord[j]`, `u := parent[v]`, the branch, `j := j + 1`. -/
def fwdBody : Stmt :=
  .seq (.assign 2 (.load (.reg 0)))
    (.seq (.assign 3 (.load (.bin .add (.reg 1) (.reg 2))))
      (.seq fwdBranch (.assign 0 (.bin .add (.reg 0) (.const 1)))))

/-- The forward pass over positions `j = regs 0, …, n − 1`. -/
def fwdLoop : Stmt := .loop (.bin .lt (.reg 0) (.reg 1)) fwdBody

variable (T σ)

/-- The input layout: `n` in register `1`, the order at `0..n−1`, the parents at `n..2n−1`. -/
def Layout (st : State) : Prop :=
  st.regs 1 = n ∧ (∀ j (hj : j < n), st.mem j = σ ⟨j, hj⟩) ∧
    ∀ v : Fin n, st.mem (n + v) = T.parent v

/-- The outputs of the forward pass are correct at `v`. -/
def Good (R0 : ℕ → ℝ) (st : State) (v : Fin n) : Prop :=
  st.mem (n + n + v) + T.depth T.root = T.depth v ∧ st.mem (n + n + v) ≤ σ.symm v ∧
    (v ≠ T.root → minUp (T := T) R0 v = ((st.rmem (n + v) : ℝ) : WithTop ℝ))

/-- Forward invariant with `k` iterations remaining. -/
def FInv (R0 : ℕ → ℝ) (k : ℕ) (st : State) : Prop :=
  Layout T σ st ∧ st.regs 0 + k = n ∧ (∀ a < n, st.rmem a = R0 a) ∧
    ∀ i (hi : i < n), i < st.regs 0 → Good T σ R0 st (σ ⟨i, hi⟩)

variable {T σ}

lemma parent_eq_self_iff {v : Fin n} : T.parent v = v ↔ v = T.root := by
  constructor
  · intro h
    by_contra hv
    apply T.not_anc_parent_self hv
    rw [h]; exact T.anc_refl v
  · rintro rfl; exact T.parent_root

/-- The invariant step, for any final state with the right effect. -/
theorem finv_step {R0 : ℕ → ℝ} {k j : ℕ} {st st' : State} {v : Fin n}
    (hI : FInv T σ R0 (k + 1) st) (hjst : st.regs 0 = j) (hj : j < n) (hv : σ ⟨j, hj⟩ = v)
    (h1 : st'.regs 1 = n) (h0 : st'.regs 0 = j + 1)
    (hm : ∀ a, a ≠ n + n + v → st'.mem a = st.mem a)
    (hd : st'.mem (n + n + v) + T.depth T.root = T.depth v ∧ st'.mem (n + n + v) ≤ j)
    (hr : ∀ a, a ≠ n + v → st'.rmem a = st.rmem a)
    (hmin : v ≠ T.root → minUp (T := T) R0 v = ((st'.rmem (n + v) : ℝ) : WithTop ℝ)) :
    FInv T σ R0 k st' := by
  obtain ⟨⟨_, hord, hpar⟩, hcnt, hR, hgood⟩ := hI
  have hvn : (v : ℕ) < n := v.2
  refine ⟨⟨h1, fun i hi => ?_, fun u => ?_⟩, by omega, fun a ha => ?_, fun i hi hij => ?_⟩
  · rw [hm i (by omega), hord i hi]
  · rw [hm (n + u) (by have := u.2; omega), hpar u]
  · rw [hr a (by omega), hR a ha]
  · rw [h0] at hij
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | hij
    · have hne : σ ⟨i, hi⟩ ≠ v := by
        intro h
        rw [← hv] at h
        have := σ.injective h
        simp [Fin.ext_iff] at this
        omega
      have hne' : (σ ⟨i, hi⟩ : ℕ) ≠ (v : ℕ) := fun h => hne (Fin.ext h)
      obtain ⟨g1, g2, g3⟩ := hgood i hi (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [hm _ (by omega)]; exact g1
      · rw [hm _ (by omega)]; exact g2
      · intro hr'; rw [hr _ (by omega)]; exact g3 hr'
    · have hiv : σ ⟨i, hi⟩ = v := by rw [← hv]; congr 1; exact Fin.ext hij
      rw [hiv]
      refine ⟨hd.1, ?_, hmin⟩
      have : (σ.symm v : ℕ) = j := by rw [← hv]; simp
      rw [this]; exact hd.2

section Fwd

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma pos_w (hw : 3 * n + 2 < 2 ^ w) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h; simp at hw
  · exact h

/-- **One forward iteration** (cost `≤ 57`). -/
theorem fwdBody_triple (hw : 3 * n + 2 < 2 ^ w) (R0 : ℕ → ℝ) (htopo : Topo T σ) (k : ℕ) :
    Triple w p ω (FInv T σ R0 (k + 1)) fwdBody
      (fun o st => o = .normal ∧ FInv T σ R0 k st) 57 := by
  have hw0 := pos_w hw
  let Qf : Outcome → State → Prop := fun o st => o = .normal ∧ FInv T σ R0 k st
  let Qb : Outcome → State → Prop := fun o st => o = .normal ∧
    ∃ v, (Expr.bin .add (.reg 0) (.const 1)).eval w st = some v ∧
      Qf .normal { st with regs := Function.update st.regs 0 v }
  have hmin : Triple w p ω _ fwdMin Qb _ :=
    triple_cond_wp (triple_rstore _ _ Qb) (triple_cond_wp (triple_rstore _ _ Qb)
      (triple_rstore _ _ Qb))
  have hbr : Triple w p ω _ fwdBranch Qb _ :=
    triple_cond_wp (triple_store _ _ Qb) (triple_seq_store hmin)
  have hb := triple_seq_assign (r := 2) (e := .load (.reg 0))
    (triple_seq_assign (r := 3) (e := .load (.bin .add (.reg 1) (.reg 2)))
      (triple_seq hbr (triple_assign (w := w) (p := p) (ω := ω) 0
        (.bin .add (.reg 0) (.const 1)) Qf)))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by
    simp [Expr.size, RExpr.size, two_n])
  intro st hI
  have hI0 := hI
  obtain ⟨⟨hr1, hord, hpar⟩, hcnt, hR, hgood⟩ := hI
  obtain ⟨j, hjst⟩ : ∃ j, st.regs 0 = j := ⟨_, rfl⟩
  have hj : j < n := by omega
  obtain ⟨v, hv⟩ : ∃ v, σ ⟨j, hj⟩ = v := ⟨_, rfl⟩
  have hvn : (v : ℕ) < n := v.2
  have hun : (T.parent v : ℕ) < n := (T.parent v).2
  have hw1 : 1 < 2 ^ w := by omega
  have hnn : n + n < 2 ^ w := by omega
  have hnv : n + (v : ℕ) < 2 ^ w := by omega
  have hnnv : n + n + (v : ℕ) < 2 ^ w := by omega
  have hnnu : n + n + (T.parent v : ℕ) < 2 ^ w := by omega
  have hnu : n + (T.parent v : ℕ) < 2 ^ w := by omega
  have hj1 : j + 1 < 2 ^ w := by omega
  have hmj : st.mem j = v := by rw [hord j hj, hv]
  refine ⟨(v : ℕ), by simp [Expr.eval, hjst, hmj], ?_⟩
  refine ⟨(T.parent v : ℕ), by simp [Expr.eval, BinOp.eval, hr1, hnv, hpar v], ?_⟩
  refine ⟨if (v : ℕ) = (T.parent v : ℕ) then 1 else 0, by
    simp [Expr.eval, BinOp.eval]; split_ifs <;> first | rfl | (exfalso; omega), ?_, ?_⟩
  · intro hne
    have hvp : (v : ℕ) = T.parent v := by
      by_contra h; simp [h] at hne
    have hroot : v = T.root := parent_eq_self_iff.1 (Fin.ext hvp).symm
    refine ⟨n + n + v, 0, by simp [Expr.eval, BinOp.eval, two_n, hr1, hnn, hnnv],
      by simp [Expr.eval], rfl, j + 1, by simp [Expr.eval, BinOp.eval, hjst, hj1, hw1], rfl, ?_⟩
    refine finv_step hI0 hjst hj hv (by simp [hr1]) (by simp) (fun a ha => ?_) ?_
      (fun a _ => rfl) (fun h => absurd hroot h)
    · simp [ha]
    · simp [hroot]
  · intro h0
    have hvp : (v : ℕ) ≠ T.parent v := by
      intro h; simp [h] at h0
    have hvr : v ≠ T.root := fun h => hvp (by rw [h, T.parent_root])
    have hpos : (σ.symm (T.parent v) : ℕ) < j := by
      have := htopo v hvr
      rw [Fin.lt_def] at this
      have hvj : (σ.symm v : ℕ) = j := by rw [← hv]; simp
      omega
    have hgu : Good T σ R0 st (T.parent v) := by
      have := hgood _ (σ.symm (T.parent v)).2 (by omega)
      simpa using this
    obtain ⟨gu1, gu2, gu3⟩ := hgu
    have hd1 : st.mem (n + n + T.parent v) + 1 < 2 ^ w := by
      have : st.mem (n + n + T.parent v) ≤ (σ.symm (T.parent v) : ℕ) := gu2
      omega
    have hne2 : n + (T.parent v : ℕ) ≠ n + n + v := by omega
    refine ⟨n + n + v, st.mem (n + n + T.parent v) + 1,
      by simp [Expr.eval, BinOp.eval, two_n, hr1, hnn, hnnv],
      by simp [Expr.eval, BinOp.eval, two_n, hr1, hnn, hnnu, hd1, hw1], ?_⟩
    have hdep : st.mem (n + n + T.parent v) + 1 + T.depth T.root = T.depth v := by
      have := T.depth_parent v hvr; omega
    have hdle : st.mem (n + n + T.parent v) + 1 ≤ j := by
      have : st.mem (n + n + T.parent v) ≤ (σ.symm (T.parent v) : ℕ) := gu2
      omega
    refine ⟨if (T.parent v : ℕ) = T.parent (T.parent v) then 1 else 0, ?_, ?_, ?_⟩
    · simp [Expr.eval, BinOp.eval, hr1, hnu, hne2, hpar]
      split_ifs <;> first | rfl | (exfalso; omega)
    · intro hne
      have hup : (T.parent v : ℕ) = T.parent (T.parent v) := by
        by_contra h; simp [h] at hne
      have hur : T.parent v = T.root := parent_eq_self_iff.1 (Fin.ext hup).symm
      refine ⟨n + v, st.rmem v, by simp [Expr.eval, BinOp.eval, hr1, hnv],
        by simp [RExpr.eval, Expr.eval], rfl, j + 1,
        by simp [Expr.eval, BinOp.eval, hjst, hj1, hw1], rfl, ?_⟩
      refine finv_step hI0 hjst hj hv (by simp [hr1]) (by simp) (fun a ha => ?_) ?_
        (fun a ha => ?_) (fun _ => ?_)
      · simp [ha]
      · simp only [Function.update_self]; exact ⟨hdep, hdle⟩
      · simp [ha]
      · simp only [Function.update_self]
        rw [minUp_of_parent_root R0 hvr hur, hR v hvn]
    · intro hz
      have hup : (T.parent v : ℕ) ≠ T.parent (T.parent v) := by
        intro h; simp [h] at hz
      have hur : T.parent v ≠ T.root := fun h => hup (by rw [h, T.parent_root])
      have hmu := gu3 hur
      have hstep := minUp_step (T := T) R0 hvr
      refine ⟨if st.rmem v ≤ st.rmem (n + T.parent v) then 1 else 0, ?_, ?_, ?_⟩
      · simp [Expr.eval, RExpr.eval, BinOp.eval, hr1, hnu, hw0]
      · intro hle
        have hle' : st.rmem v ≤ st.rmem (n + T.parent v) := by
          by_contra h; simp [h] at hle
        refine ⟨n + v, st.rmem v, by simp [Expr.eval, BinOp.eval, hr1, hnv],
          by simp [RExpr.eval, Expr.eval], rfl, j + 1,
          by simp [Expr.eval, BinOp.eval, hjst, hj1, hw1], rfl, ?_⟩
        refine finv_step hI0 hjst hj hv (by simp [hr1]) (by simp) (fun a ha => ?_) ?_
          (fun a ha => ?_) (fun _ => ?_)
        · simp [ha]
        · simp only [Function.update_self]; exact ⟨hdep, hdle⟩
        · simp [ha]
        · simp only [Function.update_self]
          rw [hstep, hmu, hR v hvn]
          exact inf_eq_left.2 (WithTop.coe_le_coe.2 (by rw [← hR v hvn]; exact hle'))
      · intro hle
        have hle' : ¬ st.rmem v ≤ st.rmem (n + T.parent v) := by
          intro h; simp [h] at hle
        refine ⟨n + v, st.rmem (n + T.parent v), by simp [Expr.eval, BinOp.eval, hr1, hnv],
          by simp [RExpr.eval, Expr.eval, BinOp.eval, hr1, hnu], rfl, j + 1,
          by simp [Expr.eval, BinOp.eval, hjst, hj1, hw1], rfl, ?_⟩
        refine finv_step hI0 hjst hj hv (by simp [hr1]) (by simp) (fun a ha => ?_) ?_
          (fun a ha => ?_) (fun _ => ?_)
        · simp [ha]
        · simp only [Function.update_self]; exact ⟨hdep, hdle⟩
        · simp [ha]
        · simp only [Function.update_self]
          rw [hstep, hmu]
          refine inf_eq_right.2 (WithTop.coe_le_coe.2 ?_)
          rw [hR v hvn] at hle'; exact le_of_lt (not_le.1 hle')

/-- **The forward pass.** From the input layout with `j = 0` in register `0` and the edge weights
`R0` at real addresses `0, …, n−1`, `fwdLoop` halts, and for every vertex `v` the word at
`2n + v` is `T.depth v − T.depth root` and, if `v ≠ root`, the real at `n + v` is the minimum
weight on the root path of `v`. Cost `≤ 61 n + 4`. -/
theorem fwdLoop_triple (hw : 3 * n + 2 < 2 ^ w) (R0 : ℕ → ℝ) (htopo : Topo T σ) :
    Triple w p ω (fun st => Layout T σ st ∧ st.regs 0 = 0 ∧ ∀ a < n, st.rmem a = R0 a) fwdLoop
      (fun o st => o = .normal ∧ ∀ v : Fin n, Good T σ R0 st v) (61 * n + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := FInv T σ R0)
    (e := .bin .lt (.reg 0) (.reg 1)) (b := 57)
    (fun k st hI => ⟨1, by
      obtain ⟨⟨hr1, _⟩, hc, _⟩ := hI
      have hlt : st.regs 0 < n := by omega
      simp [Expr.eval, BinOp.eval, hr1, hlt, hw1], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨⟨hr1, _⟩, hc, _⟩ := hI
      have : st.regs 0 = n := by omega
      simp [Expr.eval, BinOp.eval, hr1, this])
    (fwdBody_triple hw R0 htopo) n
  refine triple_conseq h (fun st ⟨hl, h0, hR⟩ => ⟨hl, by omega, hR, fun i _ hi => by omega⟩)
    (fun o st ⟨ho, hI⟩ => ⟨ho, fun v => ?_⟩) (by simp [Expr.size]; ring_nf; omega)
  obtain ⟨_, hc, _, hgood⟩ := hI
  have := hgood _ (σ.symm v).2 (by have := (σ.symm v).2; omega)
  simpa using this

end Fwd

/-! ### The reverse pass: subtree sums -/

/-- One iteration: `j := j − 1`, `v := ord[j]`, `u := parent[v]`; unless `v` is the root,
`acc[u] := acc[u] + acc[v]` (real addresses `2n + ·`). -/
def revBody : Stmt :=
  .seq (.assign 0 (.bin .sub (.reg 0) (.const 1)))
    (.seq (.assign 2 (.load (.reg 0)))
      (.seq (.assign 3 (.load (.bin .add (.reg 1) (.reg 2))))
        (.cond (.bin .eq (.reg 2) (.reg 3)) .nop
          (.rstore (.bin .add two_n (.reg 3))
            (.add (.load (.bin .add two_n (.reg 3))) (.load (.bin .add two_n (.reg 2))))))))

/-- The reverse pass over positions `n − 1, …, 0` (register `0` counts down). -/
def revLoop : Stmt := .loop (.reg 0) revBody

variable (T σ) in
/-- Reverse invariant with `k` iterations remaining: positions `k, …, n−1` have been pushed. -/
def RInv (V0 : Fin n → ℝ) (k : ℕ) (st : State) : Prop :=
  Layout T σ st ∧ st.regs 0 = k ∧ k ≤ n ∧
    ∀ x : Fin n, st.rmem (n + n + x) = ∑ u ∈ S T σ k x, V0 u

section Rev

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **One reverse iteration** (cost `≤ 38`). -/
theorem revBody_triple (hw : 3 * n + 2 < 2 ^ w) (V0 : Fin n → ℝ) (htopo : Topo T σ) (k : ℕ) :
    Triple w p ω (RInv T σ V0 (k + 1)) revBody
      (fun o st => o = .normal ∧ RInv T σ V0 k st) 38 := by
  have hw0 := pos_w hw
  let Qf : Outcome → State → Prop := fun o st => o = .normal ∧ RInv T σ V0 k st
  have hb := triple_seq_assign (r := 0) (e := .bin .sub (.reg 0) (.const 1))
    (triple_seq_assign (r := 2) (e := .load (.reg 0))
      (triple_seq_assign (r := 3) (e := .load (.bin .add (.reg 1) (.reg 2)))
        (triple_cond_wp (w := w) (p := p) (ω := ω) (e := .bin .eq (.reg 2) (.reg 3))
          (triple_nop Qf) (triple_rstore (.bin .add two_n (.reg 3))
            (.add (.load (.bin .add two_n (.reg 3))) (.load (.bin .add two_n (.reg 2)))) Qf))))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size, RExpr.size, two_n])
  intro st hI
  obtain ⟨⟨hr1, hord, hpar⟩, hr0, hkn, hacc⟩ := hI
  have hk : k < n := by omega
  obtain ⟨v, hv⟩ : ∃ v, σ ⟨k, hk⟩ = v := ⟨_, rfl⟩
  have hvn : (v : ℕ) < n := v.2
  have hun : (T.parent v : ℕ) < n := (T.parent v).2
  have hw1 : 1 < 2 ^ w := by omega
  have hnn : n + n < 2 ^ w := by omega
  have hnv : n + (v : ℕ) < 2 ^ w := by omega
  have hnnv : n + n + (v : ℕ) < 2 ^ w := by omega
  have hnnu : n + n + (T.parent v : ℕ) < 2 ^ w := by omega
  have hmk : st.mem k = v := by rw [hord k hk, hv]
  refine ⟨k, by simp [Expr.eval, BinOp.eval, hr0, hw1]; omega, ?_⟩
  refine ⟨(v : ℕ), by simp [Expr.eval, hmk], ?_⟩
  refine ⟨(T.parent v : ℕ), by simp [Expr.eval, BinOp.eval, hr1, hnv, hpar v], ?_⟩
  refine ⟨if (v : ℕ) = (T.parent v : ℕ) then 1 else 0, by
    simp [Expr.eval, BinOp.eval]; split_ifs <;> first | rfl | (exfalso; omega), ?_, ?_⟩
  · intro hne
    have hvp : (v : ℕ) = T.parent v := by
      by_contra h; simp [h] at hne
    have hroot : v = T.root := parent_eq_self_iff.1 (Fin.ext hvp).symm
    refine ⟨rfl, ⟨by simp [hr1], fun i hi => hord i hi, fun u => hpar u⟩, by simp, by omega,
      fun x => ?_⟩
    rw [S_step_ne htopo hk (Or.inl (hv ▸ hroot))]
    exact hacc x
  · intro h0
    have hvp : (v : ℕ) ≠ T.parent v := by
      intro h; simp [h] at h0
    have hvr : v ≠ T.root := fun h => hvp (by rw [h, T.parent_root])
    refine ⟨n + n + T.parent v, st.rmem (n + n + T.parent v) + st.rmem (n + n + v),
      by simp [Expr.eval, BinOp.eval, two_n, hr1, hnn, hnnu],
      by simp [Expr.eval, RExpr.eval, BinOp.eval, two_n, hr1, hnn, hnnu, hnnv], rfl,
      ⟨by simp [hr1], fun i hi => hord i hi, fun u => hpar u⟩, by simp, by omega, fun x => ?_⟩
    obtain ⟨hpar_eq, hdisj⟩ := S_step_par (T := T) (σ := σ) hk (hv ▸ hvr)
    rw [hv] at hpar_eq hdisj
    by_cases hx : x = T.parent v
    · subst hx
      simp only [Function.update_self]
      rw [hpar_eq, sum_union hdisj, hacc, hacc]
    · have hx' : n + n + (x : ℕ) ≠ n + n + (T.parent v : ℕ) := by
        intro h; exact hx (Fin.ext (by omega))
      simp only [Function.update_of_ne hx']
      rw [S_step_ne htopo hk (Or.inr (by rw [hv]; exact hx))]
      exact hacc x

/-- **The reverse pass.** From the input layout with `n` in register `0` and the vertex values
`V0 x` at real addresses `2n + x`, `revLoop` halts with the subtree sum
`∑_{u : Anc u x} V0 u` at real address `2n + x`, for every vertex `x`. Cost `≤ 40 n + 2`. -/
theorem revLoop_triple (hw : 3 * n + 2 < 2 ^ w) (V0 : Fin n → ℝ) (htopo : Topo T σ) :
    Triple w p ω (fun st => Layout T σ st ∧ st.regs 0 = n ∧
        ∀ x : Fin n, st.rmem (n + n + x) = V0 x) revLoop
      (fun o st => o = .normal ∧
        ∀ x : Fin n, st.rmem (n + n + x) = ∑ u ∈ univ.filter (fun u => T.Anc u x), V0 u)
      (40 * n + 2) := by
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := RInv T σ V0)
    (e := .reg 0) (b := 38)
    (fun k st hI => ⟨k + 1, by simp [Expr.eval, hI.2.1], by omega⟩)
    (fun st hI => by simp [Expr.eval, hI.2.1])
    (revBody_triple hw V0 htopo) n
  refine triple_conseq h (fun st ⟨hl, h0, hV⟩ => ⟨hl, h0, le_rfl, fun x => ?_⟩)
    (fun o st ⟨ho, hI⟩ => ⟨ho, fun x => ?_⟩) (by simp [Expr.size]; ring_nf; omega)
  · rw [S_top, sum_singleton, hV]
  · rw [hI.2.2.2 x, S_zero]

end Rev

end

end ExactMinCut.Model.Programs.TreeDP

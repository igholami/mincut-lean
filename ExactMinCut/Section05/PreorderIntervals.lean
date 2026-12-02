import Mathlib
import ExactMinCut.Section05.BucketSort

/-!
# Preorder intervals of a rooted tree, on the machine

Paper reference: §5.4, proof of Lemma 5.7: "Number the tree vertices in preorder. For a vertex `x`,
let `T_x` denote its rooted subtree. … each shore is the union of at most two preorder intervals."

## Mathematics

For a rooted tree `T` on `Fin n` with a topological order `σ` (parents first, `TreeDP.Topo`), the
**forward allocation** processes the vertices in the order `σ`: the root gets number `0`; a
non-root vertex `v` with parent `x` gets the next free number `nxt x` of its parent's block, after
which `nxt x` advances by the subtree size `sz v`, and `v`'s own block starts at `nxt v = pre v + 1`.

`Inv` is the invariant after the first `j` positions (blocks inside `[0, n)`, the `nxt` bookkeeping,
children's blocks inside their parent's block after the parent's own number, nested blocks for
ancestors, disjoint blocks for incomparable vertices). `inv_zero`, `inv_step_root`, `inv_step`,
and at the end **`mem_sub_iff_pre`**: `u` lies in the subtree of `v` iff
`pre v ≤ pre u < pre v + sz v`. Supporting lemmas: `child_on_path`, `topo_anc_lt`, `sum_children_le`
(the subtrees of distinct children are disjoint and miss their parent).

## The machine programs

* `oneL`, `szLoop`: subtree sizes, word version of `TreeDP.revLoop` (`oneL_run`, `szLoop_run`,
  via `TreeDP.S`).
* `fwdLoopP`: the forward allocation (`fwdLoopP_run`: from the layout, the sizes and the invariant
  after `j` positions, the loop reaches the invariant after `n` positions, so `mem_sub_iff_pre`
  applies to the numbers it writes at `PR`; cost `≤ 70 (n − j) + 4`).
* Not yet formalized: the assembled program `preProg` (sizes, then the forward allocation) and its
  single end-to-end run theorem.
-/

namespace ExactMinCut.Section05.Preorder

open Finset ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Section09.CountSamplerProgram
open Classical

noncomputable section

/-! ## Tree lemmas -/

section Tree

variable {n : ℕ} (T : RootedTree (Fin n))

/-- The subtree size. -/
def sz (v : Fin n) : ℕ := (univ.filter fun u => T.Anc u v).card

variable {T}

lemma sz_pos (v : Fin n) : 1 ≤ sz T v :=
  card_pos.2 ⟨v, by simp [T.anc_refl]⟩

lemma sz_le (v : Fin n) : sz T v ≤ n := by
  unfold sz; exact (card_filter_le _ _).trans (by simp)

lemma sz_root : sz T T.root = n := by
  unfold sz
  rw [filter_true_of_mem (fun u _ => T.anc_root u)]; simp

lemma parent_self_root {v : Fin n} (h : T.parent v = v) : v = T.root :=
  T.eq_root_of_iterate (k := 1) one_pos h

lemma anc_parent_of_ne {u a : Fin n} (h : T.Anc u a) (hne : u ≠ a) : T.Anc (T.parent u) a := by
  rcases (T.anc_iff_of_ne_root a).1 h with h | h
  · exact absurd h.symm hne
  · exact h

/-- Below `x`, every strict descendant lies in the subtree of a child of `x`. -/
lemma child_on_path {y x : Fin n} (h : T.Anc y x) (hne : y ≠ x) :
    ∃ c, c ≠ T.root ∧ T.parent c = x ∧ T.Anc y c := by
  obtain ⟨k, hk⟩ := h
  induction k with
  | zero => exact absurd hk hne
  | succ k ih =>
    by_cases hc : T.parent^[k] y = x
    · exact ih hc
    · refine ⟨T.parent^[k] y, fun hr => ?_, ?_, ⟨k, rfl⟩⟩
      · rw [Function.iterate_succ_apply', hr, T.parent_root] at hk
        exact hc (hr.trans hk)
      · rw [← Function.iterate_succ_apply' T.parent k y]; exact hk

variable {σ : Fin n ≃ Fin n}

/-- In a topological order, strict ancestors come first. -/
lemma topo_anc_lt (ht : TreeDP.Topo T σ) {y x : Fin n} (h : T.Anc y x) (hne : y ≠ x) :
    (σ.symm x : ℕ) < σ.symm y := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing y with
  | zero => exact absurd hk hne
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hyr : y ≠ T.root := fun hr => by
      rw [hr, T.parent_root, RootedTree.iterate_root] at hk; exact hne (hr.trans hk)
    have h1 : (σ.symm (T.parent y) : ℕ) < σ.symm y := ht y hyr
    by_cases hpx : T.parent y = x
    · rw [← hpx]; exact h1
    · exact (ih hpx hk).trans h1

/-- **The subtrees of distinct children are disjoint and miss their parent.** -/
lemma sum_children_le (x : Fin n) (C : Finset (Fin n))
    (hC : ∀ c ∈ C, c ≠ T.root ∧ T.parent c = x) : 1 + ∑ c ∈ C, sz T c ≤ sz T x := by
  classical
  have hdisj : (C : Set (Fin n)).PairwiseDisjoint (fun c => univ.filter fun u => T.Anc u c) := by
    intro c hc c' hc' hne
    rw [Function.onFun, disjoint_left]
    intro u hu hu'
    simp only [mem_filter, mem_univ, true_and] at hu hu'
    obtain ⟨hcr, hcx⟩ := hC c hc
    obtain ⟨hcr', hcx'⟩ := hC c' hc'
    rcases T.anc_chain hu hu' with h | h
    · have h1 := anc_parent_of_ne h hne
      rw [hcx] at h1
      have h2 : T.Anc c' x := by rw [← hcx']; exact T.anc_parent c'
      have := T.anc_antisymm h2 h1
      exact hcr' (parent_self_root (by rw [hcx', this]))
    · have h1 := anc_parent_of_ne h (Ne.symm hne)
      rw [hcx'] at h1
      have h2 : T.Anc c x := by rw [← hcx]; exact T.anc_parent c
      have := T.anc_antisymm h2 h1
      exact hcr (parent_self_root (by rw [hcx, this]))
  have hsub : insert x (C.biUnion fun c => univ.filter fun u => T.Anc u c) ⊆
      univ.filter fun u => T.Anc u x := by
    intro u hu
    simp only [mem_insert, mem_biUnion, mem_filter, mem_univ, true_and] at hu ⊢
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact T.anc_refl u
    · exact T.anc_trans hu (by rw [← (hC c hc).2]; exact T.anc_parent c)
  have hx : x ∉ C.biUnion fun c => univ.filter fun u => T.Anc u c := by
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, not_exists, not_and]
    intro c hc h
    obtain ⟨hcr, hcx⟩ := hC c hc
    have h2 : T.Anc c x := by rw [← hcx]; exact T.anc_parent c
    have := T.anc_antisymm h h2
    exact hcr (parent_self_root (by rw [hcx, this]))
  have := card_le_card hsub
  rw [card_insert_of_notMem hx, card_biUnion hdisj] at this
  unfold sz; omega

end Tree

/-! ## The forward allocation -/

section Alloc

variable {n : ℕ} (T : RootedTree (Fin n)) (σ : Fin n ≃ Fin n)

/-- `v` is among the first `j` positions. -/
def Done (j : ℕ) (v : Fin n) : Prop := (σ.symm v : ℕ) < j

/-- The children of `x` among the first `j` positions. -/
def kids (j : ℕ) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun c => (σ.symm c : ℕ) < j ∧ c ≠ T.root ∧ T.parent c = x

/-- **The invariant after the first `j` positions.** -/
def Inv (j : ℕ) (pre nxt : Fin n → ℕ) : Prop :=
  (∀ v, Done σ j v → pre v + sz T v ≤ n) ∧
  (∀ x, Done σ j x → nxt x = pre x + 1 + ∑ c ∈ kids T σ j x, sz T c) ∧
  (∀ c, Done σ j c → c ≠ T.root →
    pre (T.parent c) + 1 ≤ pre c ∧ pre c + sz T c ≤ nxt (T.parent c)) ∧
  (∀ x y, Done σ j x → Done σ j y → T.Anc y x → pre x ≤ pre y ∧ pre y + sz T y ≤ pre x + sz T x) ∧
  (∀ x y, Done σ j x → Done σ j y → ¬ T.Anc y x → ¬ T.Anc x y →
    pre x + sz T x ≤ pre y ∨ pre y + sz T y ≤ pre x)

variable {T σ}

lemma inv_zero (pre nxt : Fin n → ℕ) : Inv T σ 0 pre nxt := by
  refine ⟨fun v h => absurd h (by simp [Done]), fun v h => absurd h (by simp [Done]),
    fun v h => absurd h (by simp [Done]), fun v _ h => absurd h (by simp [Done]),
    fun v _ h => absurd h (by simp [Done])⟩

lemma done_succ {j : ℕ} (hj : j < n) (v : Fin n) :
    Done σ (j + 1) v ↔ Done σ j v ∨ v = σ ⟨j, hj⟩ := by
  unfold Done
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inl h
    · right
      have : σ.symm v = ⟨j, hj⟩ := Fin.ext h
      rw [← this]; simp
  · rintro (h | rfl)
    · omega
    · simp

/-- A done vertex forces the root to be done. -/
lemma root_done (ht : TreeDP.Topo T σ) {j : ℕ} {c : Fin n} (hc : Done σ j c) :
    Done σ j T.root := by
  by_cases h : c = T.root
  · rwa [← h]
  · unfold Done at *; exact (topo_anc_lt ht (T.anc_root c) h).trans hc

/-- Parents of done vertices are done. -/
lemma parent_done (ht : TreeDP.Topo T σ) {j : ℕ} {c : Fin n} (hc : Done σ j c)
    (hcr : c ≠ T.root) : Done σ j (T.parent c) := by
  unfold Done at *; have := ht c hcr; rw [Fin.lt_def] at this; omega

/-- **The root step** (only possible as the first step). -/
lemma inv_step_root (ht : TreeDP.Topo T σ) {j : ℕ} (hj : j < n) {pre nxt : Fin n → ℕ}
    (_hI : Inv T σ j pre nxt) (hv : σ ⟨j, hj⟩ = T.root) :
    Inv T σ (j + 1) (Function.update pre T.root 0) (Function.update nxt T.root 1) := by
  have hnone : ∀ c, ¬ Done σ j c := fun c hc => by
    have := root_done ht hc
    unfold Done at this; rw [← hv] at this; simp at this
  have hD : ∀ c, Done σ (j + 1) c ↔ c = T.root := fun c => by
    rw [done_succ hj, hv]; simp [hnone c]
  have hk : kids T σ (j + 1) T.root = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    simp only [kids, mem_filter, mem_univ, true_and] at hc
    exact hc.2.1 ((hD c).1 hc.1)
  refine ⟨fun v h => ?_, fun x h => ?_, fun c h hcr => absurd ((hD c).1 h) hcr,
    fun x y hx hy _ => ?_, fun x y hx hy h1 _ => ?_⟩
  · rw [(hD v).1 h]; simp [sz_root]
  · rw [(hD x).1 h, hk]; simp
  · rw [(hD x).1 hx, (hD y).1 hy]; simp
  · rw [(hD x).1 hx, (hD y).1 hy] at h1; exact absurd (T.anc_refl _) h1

set_option maxHeartbeats 1600000 in
/-- **The non-root step.** -/
lemma inv_step (ht : TreeDP.Topo T σ) {j : ℕ} (hj : j < n) {pre nxt : Fin n → ℕ}
    (hI : Inv T σ j pre nxt) (hvr : σ ⟨j, hj⟩ ≠ T.root) :
    Inv T σ (j + 1)
      (Function.update pre (σ ⟨j, hj⟩) (nxt (T.parent (σ ⟨j, hj⟩))))
      (Function.update (Function.update nxt (T.parent (σ ⟨j, hj⟩))
        (nxt (T.parent (σ ⟨j, hj⟩)) + sz T (σ ⟨j, hj⟩))) (σ ⟨j, hj⟩)
        (nxt (T.parent (σ ⟨j, hj⟩)) + 1)) := by
  classical
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI
  set v := σ ⟨j, hj⟩ with hvdef
  set x := T.parent v with hxdef
  have hvj : (σ.symm v : ℕ) = j := by simp [hvdef]
  have hvnd : ¬ Done σ j v := by unfold Done; omega
  have hxd : Done σ j x := by
    unfold Done; have : (σ.symm x : ℕ) < σ.symm v := ht v hvr; omega
  have hxv : x ≠ v := fun h => hvr (parent_self_root h)
  have hD : ∀ c, Done σ (j + 1) c ↔ Done σ j c ∨ c = v := done_succ hj
  -- the kids of `x` gain `v`; the kids of `v` are empty; other kid sets are unchanged
  have hkx : kids T σ (j + 1) x = insert v (kids T σ j x) := by
    ext c; simp only [kids, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases (hD c).1 h1 with h | rfl
      · exact Or.inr ⟨h, h2, h3⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨by omega, hvr, rfl⟩
      · exact ⟨by omega, h2, h3⟩
  have hkv : kids T σ (j + 1) v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    simp only [kids, mem_filter, mem_univ, true_and] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have hcv : c ≠ v := fun h => hvr (parent_self_root (by rw [h] at h3; exact h3))
    have := topo_anc_lt ht (by rw [← h3]; exact T.anc_parent c) hcv
    omega
  have hko : ∀ y, y ≠ x → y ≠ v → kids T σ (j + 1) y = kids T σ j y := fun y hy hyv => by
    ext c; simp only [kids, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases (hD c).1 h1 with h | rfl
      · exact ⟨h, h2, h3⟩
      · exact absurd h3.symm hy
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  have hvnk : v ∉ kids T σ j x := by simp [kids, hvj]
  -- the bound for the new block
  have hB : nxt x + sz T v ≤ pre x + sz T x := by
    have h := sum_children_le (T := T) x (insert v (kids T σ j x)) (fun c hc => by
      rcases mem_insert.1 hc with rfl | hc
      · exact ⟨hvr, rfl⟩
      · simp only [kids, mem_filter] at hc; exact ⟨hc.2.2.1, hc.2.2.2⟩)
    rw [sum_insert hvnk] at h
    rw [i2 x hxd]; omega
  have hnx : pre x + 1 ≤ nxt x := by rw [i2 x hxd]; omega
  -- descendants of `v` other than `v` are not done
  have hdesc : ∀ y, T.Anc y v → Done σ (j + 1) y → y = v := fun y hy hd => by
    by_contra hne
    have := topo_anc_lt ht hy hne
    unfold Done at hd; omega
  set pre' := Function.update pre v (nxt x)
  set nxt' := Function.update (Function.update nxt x (nxt x + sz T v)) v (nxt x + 1)
  have hp' : ∀ y, y ≠ v → pre' y = pre y := fun y hy => Function.update_of_ne hy _ _
  have hpv : pre' v = nxt x := by simp [pre']
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun c hc hcr => ?_, fun a b ha hb hab => ?_,
    fun a b ha hb h1 h2 => ?_⟩
  · -- (i)
    by_cases hyv : y = v
    · subst hyv; rw [hpv]; have := i1 x hxd; omega
    · rw [hp' y hyv]; exact i1 y (((hD y).1 hy).resolve_right hyv)
  · -- (ii)
    by_cases hyv : y = v
    · subst hyv; simp [nxt', pre', hkv]
    · by_cases hyx : y = x
      · subst hyx
        simp only [nxt', Function.update_of_ne hxv, Function.update_self, hkx, sum_insert hvnk]
        rw [hp' _ hxv, i2 _ hxd]; ring
      · simp only [nxt', Function.update_of_ne hyv, Function.update_of_ne hyx]
        rw [hp' y hyv, hko y hyx hyv]
        exact i2 y (((hD y).1 hy).resolve_right hyv)
  · -- (iii)
    by_cases hcv : c = v
    · rw [hcv, ← hxdef, hpv, hp' _ hxv]
      simp only [nxt', Function.update_of_ne hxv, Function.update_self]
      exact ⟨hnx, le_refl _⟩
    · have hcd := ((hD c).1 hc).resolve_right hcv
      obtain ⟨h1, h2⟩ := i3 c hcd hcr
      have hpcv : T.parent c ≠ v := fun h => by
        have := parent_done ht hcd hcr; rw [h] at this; exact hvnd this
      rw [hp' c hcv, hp' _ hpcv]
      refine ⟨h1, ?_⟩
      simp only [nxt', Function.update_of_ne hpcv]
      by_cases hpx : T.parent c = x
      · rw [hpx] at h2 ⊢; simp; omega
      · rw [Function.update_of_ne hpx]; exact h2
  · -- (iv)
    by_cases hbv : b = v
    · subst hbv
      by_cases hav : a = v
      · subst hav; simp
      · -- `a` a strict ancestor of `v`, hence an ancestor of `x`
        have had := ((hD a).1 ha).resolve_right hav
        have hxa : T.Anc x a := anc_parent_of_ne hab (Ne.symm hav)
        obtain ⟨h1, h2⟩ := i4 a x had hxd hxa
        rw [hp' a hav, hpv]; constructor <;> omega
    · have hbd := ((hD b).1 hb).resolve_right hbv
      by_cases hav : a = v
      · subst hav; exact absurd (hdesc b hab hb) hbv
      · rw [hp' a hav, hp' b hbv]
        exact i4 a b (((hD a).1 ha).resolve_right hav) hbd hab
  · -- (v)
    have key : ∀ y, Done σ j y → ¬ T.Anc y v → ¬ T.Anc v y →
        pre' v + sz T v ≤ pre' y ∨ pre' y + sz T y ≤ pre' v := fun y hyd h1 h2 => by
      have hyv : y ≠ v := fun h => h1 (h ▸ T.anc_refl _)
      rw [hp' y hyv, hpv]
      by_cases hyx : T.Anc y x
      · have hyx' : y ≠ x := fun h => h2 (by rw [h]; exact T.anc_parent v)
        obtain ⟨c, hcr, hcx, hyc⟩ := child_on_path hyx hyx'
        have hcd : Done σ j c := by
          by_cases hcy : y = c
          · rw [← hcy]; exact hyd
          · unfold Done at *; exact (topo_anc_lt ht hyc hcy).trans hyd
        have hcv : c ≠ v := fun h => h1 (h ▸ hyc)
        obtain ⟨-, h4⟩ := i4 c y hcd hyd hyc
        obtain ⟨-, h3⟩ := i3 c hcd hcr
        rw [hcx] at h3
        right; omega
      · have hxy : ¬ T.Anc x y := fun h => h2 (T.anc_trans (T.anc_parent v) h)
        rcases i5 x y hxd hyd hyx hxy with h | h
        · left; omega
        · right; omega
    by_cases hav : a = v
    · subst hav; exact key b (((hD b).1 hb).resolve_right (fun h => h1 (h ▸ T.anc_refl _))) h1 h2
    · by_cases hbv : b = v
      · subst hbv
        rcases key a (((hD a).1 ha).resolve_right hav) h2 h1 with h | h
        · right; exact h
        · left; exact h
      · rw [hp' a hav, hp' b hbv]
        exact i5 a b (((hD a).1 ha).resolve_right hav) (((hD b).1 hb).resolve_right hbv) h1 h2

/-- **Subtree membership is preorder-interval membership.** -/
theorem mem_sub_iff_pre {pre nxt : Fin n → ℕ} (hI : Inv T σ n pre nxt)
    (u v : Fin n) : T.Anc u v ↔ pre v ≤ pre u ∧ pre u < pre v + sz T v := by
  obtain ⟨-, -, i3, i4, i5⟩ := hI
  have hall : ∀ y, Done σ n y := fun y => (σ.symm y).2
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := i4 v u (hall v) (hall u) h
    have := sz_pos (T := T) u
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    by_contra hn
    by_cases hvu : T.Anc v u
    · have hne : v ≠ u := fun h => hn (h ▸ T.anc_refl _)
      have hpv := anc_parent_of_ne hvu hne
      obtain ⟨h3, -⟩ := i4 u (T.parent v) (hall u) (hall _) hpv
      have hvr : v ≠ T.root := fun h => hne (by
        rw [h] at hvu ⊢; exact (T.eq_root_of_anc_root hvu).symm)
      obtain ⟨h4, -⟩ := i3 v (hall v) hvr
      omega
    · rcases i5 u v (hall u) (hall v) hvu hn with h | h
      · have := sz_pos (T := T) u; omega
      · omega

end Alloc

/-! ## The machine programs -/

section Prog

open BucketSort (a50 inc50 g50 z50 g50_eval inc50_run z50_run a_eval wSt)

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `mem[SZ + v] := 1` for `v < n` (counter `r50`). -/
def oneL (n SZ : ℕ) : Stmt := .loop (g50 n) (.seq (.store (a50 SZ) (.const 1)) inc50)

theorem oneL_run (h1 : 1 < 2 ^ w) {n SZ : ℕ} (hw : SZ + n < 2 ^ w) :
    ∀ k j (st : State), j + k = n → st.regs 50 = j →
      ∃ st' c, Run w p (oneL n SZ) st ω st' c ∧
        (∀ b, j ≤ b → b < n → st'.mem (SZ + b) = 1) ∧
        (∀ x, (x < SZ + j ∨ SZ + n ≤ x) → st'.mem x = st.mem x) ∧
        (∀ r, r ≠ 50 → st'.regs r = st.regs r) ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 14 * k + 4 := by
  intro k
  induction k with
  | zero =>
    intro j st hjk h50
    have hg := g50_eval (w := w) (K := n) (by omega) h1 h50
    simp only [show ¬ j < n by omega, ↓reduceIte] at hg
    exact ⟨st, _, Run.loop_exit hg, fun b hb hbK => absurd hbK (by omega), fun _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, by simp [g50, Expr.size]⟩
  | succ k ih =>
    intro j st hjk h50
    have hjK : j < n := by omega
    have hg := g50_eval (w := w) (K := n) (by omega) h1 h50
    simp only [hjK, ↓reduceIte] at hg
    have q1 : Run w p (.store (a50 SZ) (.const 1)) st ω (wSt st (SZ + j) 1) 5 := by
      have := Run.store (w := w) (p := p) (ω := ω) (st := st) (a := a50 SZ) (e := .const 1)
        (x := SZ + j) (v := 1) (a_eval h50 (by omega)) (by simp [Expr.eval, h1])
      simpa [a50, Expr.size, wSt] using this
    have q2 := inc50_run (p := p) (ω := ω) (st := wSt st (SZ + j) 1) (j := j) h50 (by omega) h1
    obtain ⟨st', c', hr', hout, hfr, hrg, hrm, hps, hc'⟩ := ih (j + 1)
      { wSt st (SZ + j) 1 with regs := Function.update (wSt st (SZ + j) 1).regs 50 (j + 1) }
      (by omega) (by simp)
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq q2) hr', fun b hb hbK => ?_,
      fun x hx => ?_, fun r hr => ?_, by rw [hrm]; rfl, by rw [hps]; rfl, ?_⟩
    · rcases Nat.eq_or_lt_of_le hb with rfl | hlt
      · rw [hfr _ (Or.inl (by omega))]; simp [wSt]
      · exact hout b hlt hbK
    · rw [hfr x (by omega)]
      simp [wSt, Function.update_of_ne (show x ≠ SZ + j by omega)]
    · rw [hrg r hr]; simp [wSt, Function.update_of_ne hr]
    · simp only [g50, Expr.size] at hc' ⊢; omega

/-- One reverse step: `j := j − 1; v := ord[j]; x := parent v`; unless `v = x`,
`sz[x] := sz[x] + sz[v]`. -/
def szBody (SZ : ℕ) : Stmt :=
  .seq (.assign 0 (.bin .sub (.reg 0) (.const 1))) <|
  .seq (.assign 2 (.load (.reg 0))) <|
  .seq (.assign 3 (.load (.bin .add (.reg 1) (.reg 2)))) <|
  .cond (.bin .eq (.reg 2) (.reg 3)) .nop
    (.store (.bin .add (.const SZ) (.reg 3))
      (.bin .add (.load (.bin .add (.const SZ) (.reg 3))) (.load (.bin .add (.const SZ) (.reg 2)))))

/-- The reverse pass for the subtree sizes. -/
def szLoop (SZ : ℕ) : Stmt := .loop (.reg 0) (szBody SZ)

/-- The memory read as a function on vertices. -/
def rd {n : ℕ} (M : ℕ → ℕ) (B : ℕ) : Fin n → ℕ := fun v => M (B + v)

set_option maxHeartbeats 1600000 in
theorem szLoop_run {n : ℕ} {T : RootedTree (Fin n)} {σ : Fin n ≃ Fin n} (ht : TreeDP.Topo T σ)
    (h1 : 1 < 2 ^ w) {SZ : ℕ} (hSZ : n + n ≤ SZ) (hw : SZ + n < 2 ^ w) :
    ∀ k (st : State), k ≤ n → st.regs 0 = k → TreeDP.Layout T σ st →
      (∀ x : Fin n, st.mem (SZ + x) = (TreeDP.S T σ k x).card) →
      ∃ st' c, Run w p (szLoop SZ) st ω st' c ∧ (∀ x : Fin n, st'.mem (SZ + x) = sz T x) ∧
        (∀ a, (a < SZ ∨ SZ + n ≤ a) → st'.mem a = st.mem a) ∧ st'.regs 1 = st.regs 1 ∧
        st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 40 * k + 2 := by
  intro k
  induction k with
  | zero =>
    intro st _ h0 _ hS
    have hg : (Expr.reg 0).eval w st = some 0 := by simp [Expr.eval, h0]
    refine ⟨st, _, Run.loop_exit hg, fun x => ?_, fun _ _ => rfl, rfl, rfl, rfl,
      by simp [Expr.size]⟩
    rw [hS x, TreeDP.S_zero]; rfl
  | succ k ih =>
    intro st hk h0 hL hS
    obtain ⟨hr1, hord, hpar⟩ := hL
    have hkn : k < n := by omega
    set v := σ ⟨k, hkn⟩ with hv
    set x := T.parent v with hx
    have hg : (Expr.reg 0).eval w st = some (k + 1) := by simp [Expr.eval, h0]
    set u1 : State := { st with regs := Function.update st.regs 0 k }
    have q1 : Run w p (.assign 0 (.bin .sub (.reg 0) (.const 1))) st ω u1 4 := by
      have := Run.assign (w := w) (p := p) (r := 0) (ω := ω) (st := st)
        (e := .bin .sub (.reg 0) (.const 1)) (v := k)
        (by simp [Expr.eval, BinOp.eval, h0, h1, show k < 2 ^ w by omega])
      simpa [Expr.size] using this
    set u2 : State := { u1 with regs := Function.update u1.regs 2 v }
    have q2 : Run w p (.assign 2 (.load (.reg 0))) u1 ω u2 3 := by
      have := Run.assign (w := w) (p := p) (r := 2) (ω := ω) (st := u1)
        (e := .load (.reg 0)) (v := v) (by simp [Expr.eval, u1, hord k hkn, hv])
      simpa [Expr.size] using this
    have hvn := v.2
    set u3 : State := { u2 with regs := Function.update u2.regs 3 x }
    have q3 : Run w p (.assign 3 (.load (.bin .add (.reg 1) (.reg 2)))) u2 ω u3 5 := by
      have := Run.assign (w := w) (p := p) (r := 3) (ω := ω) (st := u2)
        (e := .load (.bin .add (.reg 1) (.reg 2))) (v := x)
        (by simp [Expr.eval, BinOp.eval, u2, u1, hr1, hpar v, show n + (v : ℕ) < 2 ^ w by omega,
          hx])
      simpa [Expr.size] using this
    have hxn := x.2
    have hu3m : u3.mem = st.mem := rfl
    -- the conditional
    obtain ⟨u4, c4, q4, hv4, hf4, hg4, hrm4, hp4, hc4⟩ : ∃ u4 c4, Run w p (.cond (.bin .eq (.reg 2)
        (.reg 3)) .nop (.store (.bin .add (.const SZ) (.reg 3)) (.bin .add (.load (.bin .add
        (.const SZ) (.reg 3))) (.load (.bin .add (.const SZ) (.reg 2)))))) u3 ω u4 c4 ∧
        (∀ y : Fin n, u4.mem (SZ + y) = (TreeDP.S T σ k y).card) ∧
        (∀ a, (a < SZ ∨ SZ + n ≤ a) → u4.mem a = st.mem a) ∧ u4.regs = u3.regs ∧
        u4.rmem = st.rmem ∧ u4.pos = st.pos ∧ c4 ≤ 18 := by
      by_cases hvr : v = T.root
      · have hvx : (v : ℕ) = x := by rw [hx, hvr, T.parent_root]
        have hge : (Expr.bin .eq (.reg 2) (.reg 3)).eval w u3 = some 1 := by
          simp [Expr.eval, BinOp.eval, u3, u2, hvx, h1]
        refine ⟨u3, _, Run.cond hge (show Run w p .nop u3 ω u3 1 from ⟨1, by simp [exec]⟩),
          fun y => ?_, fun _ _ => rfl, rfl, rfl,
          rfl, by simp [Expr.size]⟩
        rw [hu3m, hS y, TreeDP.S_step_ne ht hkn (Or.inl hvr)]
      · have hvx : (v : ℕ) ≠ x := fun h => hvr (parent_self_root (Fin.ext h.symm))
        have hge : (Expr.bin .eq (.reg 2) (.reg 3)).eval w u3 = some 0 := by
          simp [Expr.eval, BinOp.eval, u3, u2, hvx, show (0 : ℕ) < 2 ^ w by omega]
        obtain ⟨hpe, hdj⟩ := TreeDP.S_step_par (T := T) (σ := σ) hkn hvr
        have hsum : (TreeDP.S T σ k x).card = st.mem (SZ + x) + st.mem (SZ + v) := by
          rw [hpe, card_union_of_disjoint hdj, hS, hS]
        have hle : (TreeDP.S T σ k x).card ≤ n := (card_le_univ _).trans (by simp)
        have hst := Run.store (w := w) (p := p) (ω := ω) (st := u3)
          (a := .bin .add (.const SZ) (.reg 3))
          (e := .bin .add (.load (.bin .add (.const SZ) (.reg 3)))
            (.load (.bin .add (.const SZ) (.reg 2))))
          (x := SZ + x) (v := (TreeDP.S T σ k x).card)
          (by simp [Expr.eval, BinOp.eval, u3, show SZ < 2 ^ w by omega,
            show SZ + (x : ℕ) < 2 ^ w by omega])
          (by simp [Expr.eval, BinOp.eval, u3, u2, u1, show SZ < 2 ^ w by omega,
            show SZ + (x : ℕ) < 2 ^ w by omega, show SZ + (v : ℕ) < 2 ^ w by omega, hsum,
            show st.mem (SZ + x) + st.mem (SZ + v) < 2 ^ w by omega])
        refine ⟨wSt u3 (SZ + x) (TreeDP.S T σ k x).card, _,
          Run.cond hge (by simp only [↓reduceIte]; exact hst), fun y => ?_,
          fun a ha => ?_, rfl, rfl, rfl, by simp [Expr.size]⟩
        · by_cases hyx : y = x
          · rw [hyx]; simp [wSt]
          · have : SZ + (y : ℕ) ≠ SZ + x := fun h => hyx (Fin.ext (by omega))
            simp only [wSt, Function.update_of_ne this, hu3m]
            rw [hS y, TreeDP.S_step_ne ht hkn (Or.inr hyx)]
        · simp only [wSt, Function.update_of_ne (show a ≠ SZ + x by omega), hu3m]
    have hL4 : TreeDP.Layout T σ u4 := by
      refine ⟨by rw [hg4]; simp [u3, u2, u1, hr1], fun i hi => ?_, fun y => ?_⟩
      · rw [hf4 i (Or.inl (by omega))]; exact hord i hi
      · rw [hf4 _ (Or.inl (by have := y.2; omega))]; exact hpar y
    obtain ⟨st', c', hr', hout, hfr, hr1', hrm', hps', hc'⟩ := ih u4 (by omega)
      (by rw [hg4]; simp [u3, u2, u1]) hL4 hv4
    refine ⟨st', _, Run.loop_iter hg (by omega) (q1.seq (q2.seq (q3.seq q4))) hr', hout,
      fun a ha => by rw [hfr a ha, hf4 a ha], by rw [hr1', hg4]; simp [u3, u2, u1],
      by rw [hrm', hrm4], by rw [hps', hp4], ?_⟩
    simp only [Expr.size] at hc' ⊢; omega

lemma rd_upd_same {n : ℕ} (M : ℕ → ℕ) (B : ℕ) (v : Fin n) (a : ℕ) :
    rd (Function.update M (B + v) a) B = Function.update (rd M B) v a := by
  funext u
  by_cases h : u = v
  · subst h; simp [rd]
  · have : B + (u : ℕ) ≠ B + v := fun e => h (Fin.ext (by omega))
    simp [rd, Function.update_of_ne this, Function.update_of_ne h]

lemma rd_upd_other {n : ℕ} (M : ℕ → ℕ) (B y : ℕ) (a : ℕ) (hy : y < B ∨ B + n ≤ y) :
    rd (n := n) (Function.update M y a) B = rd M B := by
  funext u
  have : B + (u : ℕ) ≠ y := by have := u.2; omega
  simp [rd, Function.update_of_ne this]

/-- The forward allocation step at position `r0` (`v`, its parent `x`). -/
def fwdBodyP (PR NX SZ : ℕ) : Stmt :=
  .seq (.assign 2 (.load (.reg 0))) <|
  .seq (.assign 3 (.load (.bin .add (.reg 1) (.reg 2)))) <|
  .seq (.cond (.bin .eq (.reg 2) (.reg 3))
    (.seq (.store (.bin .add (.const PR) (.reg 2)) (.const 0))
      (.store (.bin .add (.const NX) (.reg 2)) (.const 1)))
    (.seq (.store (.bin .add (.const PR) (.reg 2)) (.load (.bin .add (.const NX) (.reg 3))))
      (.seq (.store (.bin .add (.const NX) (.reg 3))
          (.bin .add (.load (.bin .add (.const NX) (.reg 3)))
            (.load (.bin .add (.const SZ) (.reg 2)))))
        (.store (.bin .add (.const NX) (.reg 2))
          (.bin .add (.load (.bin .add (.const PR) (.reg 2))) (.const 1))))))
  (.assign 0 (.bin .add (.reg 0) (.const 1)))

/-- **The forward allocation.** -/
def fwdLoopP (PR NX SZ : ℕ) : Stmt := .loop (.bin .lt (.reg 0) (.reg 1)) (fwdBodyP PR NX SZ)

/-- Pairwise disjoint regions above the tree layout. -/
structure PLay (n PR NX SZ w : ℕ) : Prop where
  pr : n + n ≤ PR
  nx : n + n ≤ NX
  sz : n + n ≤ SZ
  d1 : PR + n ≤ NX ∨ NX + n ≤ PR
  d2 : PR + n ≤ SZ ∨ SZ + n ≤ PR
  d3 : NX + n ≤ SZ ∨ SZ + n ≤ NX
  wpr : PR + n < 2 ^ w
  wnx : NX + n < 2 ^ w
  wsz : SZ + n < 2 ^ w

set_option maxHeartbeats 3200000 in
theorem fwdLoopP_run {n : ℕ} {T : RootedTree (Fin n)} {σ : Fin n ≃ Fin n}
    (ht : TreeDP.Topo T σ) (h1 : 1 < 2 ^ w) {PR NX SZ : ℕ} (pl : PLay n PR NX SZ w) :
    ∀ k j (st : State), j + k = n → st.regs 0 = j → TreeDP.Layout T σ st →
      (∀ v : Fin n, st.mem (SZ + v) = sz T v) → Inv T σ j (rd st.mem PR) (rd st.mem NX) →
      ∃ st' c, Run w p (fwdLoopP PR NX SZ) st ω st' c ∧
        Inv T σ n (rd st'.mem PR) (rd st'.mem NX) ∧
        (∀ a, (a < PR ∨ PR + n ≤ a) → (a < NX ∨ NX + n ≤ a) → st'.mem a = st.mem a) ∧
        st'.regs 1 = st.regs 1 ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 70 * k + 4 := by
  obtain ⟨hpr, hnx, hsz, d1, d2, d3, wpr, wnx, wsz⟩ := pl
  intro k
  induction k with
  | zero =>
    intro j st hjk h0 hL _ hI
    have hg : (Expr.bin .lt (.reg 0) (.reg 1)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, h0, hL.1, show ¬ j < n by omega,
        show (0 : ℕ) < 2 ^ w by omega]
    obtain rfl : j = n := by omega
    exact ⟨st, _, Run.loop_exit hg, hI, fun _ _ _ => rfl, rfl, rfl, rfl, by simp [Expr.size]⟩
  | succ k ih =>
    intro j st hjk h0 hL hS hI
    obtain ⟨hr1, hord, hpar⟩ := hL
    have hjn : j < n := by omega
    set v := σ ⟨j, hjn⟩ with hv
    set x := T.parent v with hx
    have hvn := v.2
    have hxn := x.2
    have hg : (Expr.bin .lt (.reg 0) (.reg 1)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h0, hr1, hjn, h1]
    set u1 : State := { st with regs := Function.update st.regs 2 v }
    have q1 : Run w p (.assign 2 (.load (.reg 0))) st ω u1 3 := by
      have := Run.assign (w := w) (p := p) (r := 2) (ω := ω) (st := st)
        (e := .load (.reg 0)) (v := v) (by simp [Expr.eval, h0, hord j hjn, hv])
      simpa [Expr.size] using this
    set u2 : State := { u1 with regs := Function.update u1.regs 3 x }
    have q2 : Run w p (.assign 3 (.load (.bin .add (.reg 1) (.reg 2)))) u1 ω u2 5 := by
      have := Run.assign (w := w) (p := p) (r := 3) (ω := ω) (st := u1)
        (e := .load (.bin .add (.reg 1) (.reg 2))) (v := x)
        (by simp [Expr.eval, BinOp.eval, u1, hr1, hpar v, show n + (v : ℕ) < 2 ^ w by omega,
          hx])
      simpa [Expr.size] using this
    have hm2 : u2.mem = st.mem := rfl
    have r22 : u2.regs 2 = v := by simp [u2, u1]
    have r23 : u2.regs 3 = x := by simp [u2]
    have hcPR : PR < 2 ^ w := by omega
    have hcNX : NX < 2 ^ w := by omega
    have hcSZ : SZ < 2 ^ w := by omega
    -- the conditional: a state with the new tables
    obtain ⟨u3, c3, q3, hI3, hf3, hS3, hr3, hrm3, hp3, hc3⟩ : ∃ u3 c3,
        Run w p (.cond (.bin .eq (.reg 2) (.reg 3))
          (.seq (.store (.bin .add (.const PR) (.reg 2)) (.const 0))
            (.store (.bin .add (.const NX) (.reg 2)) (.const 1)))
          (.seq (.store (.bin .add (.const PR) (.reg 2)) (.load (.bin .add (.const NX) (.reg 3))))
            (.seq (.store (.bin .add (.const NX) (.reg 3))
                (.bin .add (.load (.bin .add (.const NX) (.reg 3)))
                  (.load (.bin .add (.const SZ) (.reg 2)))))
              (.store (.bin .add (.const NX) (.reg 2))
                (.bin .add (.load (.bin .add (.const PR) (.reg 2))) (.const 1)))))) u2 ω u3 c3 ∧
        Inv T σ (j + 1) (rd u3.mem PR) (rd u3.mem NX) ∧
        (∀ a, (a < PR ∨ PR + n ≤ a) → (a < NX ∨ NX + n ≤ a) → u3.mem a = st.mem a) ∧
        (∀ y : Fin n, u3.mem (SZ + y) = sz T y) ∧ u3.regs = u2.regs ∧ u3.rmem = st.rmem ∧
        u3.pos = st.pos ∧ c3 ≤ 50 := by
      by_cases hvr : v = T.root
      · have hvx : (v : ℕ) = x := by rw [hx, hvr, T.parent_root]
        have hge : (Expr.bin .eq (.reg 2) (.reg 3)).eval w u2 = some 1 := by
          simp [Expr.eval, BinOp.eval, r22, r23, hvx, h1]
        have s1 := Run.store (w := w) (p := p) (ω := ω) (st := u2)
          (a := .bin .add (.const PR) (.reg 2)) (e := .const 0) (x := PR + v) (v := 0)
          (by simp [Expr.eval, BinOp.eval, r22, hcPR, show PR + (v : ℕ) < 2 ^ w by omega])
          (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
        set u21 := wSt u2 (PR + v) 0
        have s2 := Run.store (w := w) (p := p) (ω := ω) (st := u21)
          (a := .bin .add (.const NX) (.reg 2)) (e := .const 1) (x := NX + v) (v := 1)
          (by simp [Expr.eval, BinOp.eval, u21, wSt, r22, hcNX,
            show NX + (v : ℕ) < 2 ^ w by omega])
          (by simp [Expr.eval, h1])
        refine ⟨wSt u21 (NX + v) 1, _, Run.cond hge (s1.seq s2), ?_, fun a ha ha' => ?_,
          fun y => ?_, rfl, rfl, rfl, by simp [Expr.size]⟩
        · have e1 : rd (wSt u21 (NX + v) 1).mem PR = Function.update (rd st.mem PR) T.root 0 := by
            simp only [wSt, u21, hm2]
            rw [rd_upd_other _ _ _ _ (by omega), rd_upd_same, hvr]
          have e2 : rd (wSt u21 (NX + v) 1).mem NX = Function.update (rd st.mem NX) T.root 1 := by
            simp only [wSt, u21, hm2]
            rw [rd_upd_same, rd_upd_other _ _ _ _ (by omega), hvr]
          rw [e1, e2]
          exact inv_step_root ht hjn hI (by rw [← hv]; exact hvr)
        · simp only [wSt, u21, hm2]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        · simp only [wSt, u21, hm2]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hS y
      · have hvx : (v : ℕ) ≠ x := fun h => hvr (parent_self_root (Fin.ext h.symm))
        have hge : (Expr.bin .eq (.reg 2) (.reg 3)).eval w u2 = some 0 := by
          simp [Expr.eval, BinOp.eval, r22, r23, hvx, show (0 : ℕ) < 2 ^ w by omega]
        have hI' := inv_step ht hjn hI (by rw [← hv]; exact hvr)
        rw [← hv] at hI'
        set nx := rd st.mem NX x with hnxd
        have hbd := hI'.1 v (by unfold Done; simp [hv])
        simp only [Function.update_self] at hbd
        have hsv := sz_pos (T := T) v
        have s1 := Run.store (w := w) (p := p) (ω := ω) (st := u2)
          (a := .bin .add (.const PR) (.reg 2)) (e := .load (.bin .add (.const NX) (.reg 3)))
          (x := PR + v) (v := nx)
          (by simp [Expr.eval, BinOp.eval, r22, hcPR, show PR + (v : ℕ) < 2 ^ w by omega])
          (by simp [Expr.eval, BinOp.eval, r23, hcNX, show NX + (x : ℕ) < 2 ^ w by omega, hm2]; rfl)
        set u21 := wSt u2 (PR + v) nx
        have s2 := Run.store (w := w) (p := p) (ω := ω) (st := u21)
          (a := .bin .add (.const NX) (.reg 3))
          (e := .bin .add (.load (.bin .add (.const NX) (.reg 3)))
            (.load (.bin .add (.const SZ) (.reg 2))))
          (x := NX + x) (v := nx + sz T v)
          (by simp [Expr.eval, BinOp.eval, u21, wSt, r23, hcNX,
            show NX + (x : ℕ) < 2 ^ w by omega])
          (by
            have e1 : u21.mem (NX + x) = nx := by
              simp only [u21, wSt, hm2]; rw [Function.update_of_ne (by omega)]; rfl
            have e2 : u21.mem (SZ + v) = sz T v := by
              simp only [u21, wSt, hm2]; rw [Function.update_of_ne (by omega)]; exact hS v
            simp [Expr.eval, BinOp.eval, u21, wSt, r22, r23, hcNX, hcSZ,
              show NX + (x : ℕ) < 2 ^ w by omega, show SZ + (v : ℕ) < 2 ^ w by omega]
            simp only [u21, wSt] at e1 e2
            rw [e1, e2]; simp [show nx + sz T v < 2 ^ w by omega])
        set u22 := wSt u21 (NX + x) (nx + sz T v)
        have s3 := Run.store (w := w) (p := p) (ω := ω) (st := u22)
          (a := .bin .add (.const NX) (.reg 2))
          (e := .bin .add (.load (.bin .add (.const PR) (.reg 2))) (.const 1))
          (x := NX + v) (v := nx + 1)
          (by simp [Expr.eval, BinOp.eval, u22, u21, wSt, r22, hcNX,
            show NX + (v : ℕ) < 2 ^ w by omega])
          (by
            have e1 : u22.mem (PR + v) = nx := by
              simp only [u22, u21, wSt]; rw [Function.update_of_ne (by omega)]; simp
            simp only [u22, u21, wSt] at e1
            simp [Expr.eval, BinOp.eval, u22, u21, wSt, r22, hcPR, h1,
              show PR + (v : ℕ) < 2 ^ w by omega]
            rw [e1]; simp [show nx + 1 < 2 ^ w by omega])
        refine ⟨wSt u22 (NX + v) (nx + 1), _, Run.cond hge (by
            simp only [↓reduceIte]; exact s1.seq (s2.seq s3)), ?_, fun a ha ha' => ?_,
          fun y => ?_, rfl, rfl, rfl, by simp [Expr.size]⟩
        · have e1 : rd (wSt u22 (NX + v) (nx + 1)).mem PR = Function.update (rd st.mem PR) v nx := by
            simp only [wSt, u22, u21, hm2]
            rw [rd_upd_other _ _ _ _ (by omega), rd_upd_other _ _ _ _ (by omega), rd_upd_same]
          have e2 : rd (wSt u22 (NX + v) (nx + 1)).mem NX =
              Function.update (Function.update (rd st.mem NX) x (nx + sz T v)) v (nx + 1) := by
            simp only [wSt, u22, u21, hm2]
            rw [rd_upd_same, rd_upd_same, rd_upd_other _ _ _ _ (by omega)]
          rw [e1, e2]; exact hI'
        · simp only [wSt, u22, u21, hm2]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
        · simp only [wSt, u22, u21, hm2]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact hS y
    set u4 : State := { u3 with regs := Function.update u3.regs 0 (j + 1) }
    have q4 : Run w p (.assign 0 (.bin .add (.reg 0) (.const 1))) u3 ω u4 4 := by
      have := Run.assign (w := w) (p := p) (r := 0) (ω := ω) (st := u3)
        (e := .bin .add (.reg 0) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, hr3, u2, u1, h0, h1, show j + 1 < 2 ^ w by omega])
      simpa [Expr.size] using this
    have hL4 : TreeDP.Layout T σ u4 := by
      refine ⟨by simp [u4, hr3, u2, u1, hr1], fun i hi => ?_, fun y => ?_⟩
      · show u3.mem i = _; rw [hf3 i (by omega) (by omega)]; exact hord i hi
      · show u3.mem _ = _; rw [hf3 _ (by have := y.2; omega) (by have := y.2; omega)]; exact hpar y
    obtain ⟨st', c', hr', hI', hfr, hr1', hrm', hps', hc'⟩ := ih (j + 1) u4 (by omega)
      (by simp [u4]) hL4 hS3 hI3
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq (q2.seq (q3.seq q4))) hr', hI',
      fun a ha ha' => by rw [hfr a ha ha']; exact hf3 a ha ha', by rw [hr1']; simp [u4, hr3, u2, u1],
      by rw [hrm']; exact hrm3, by rw [hps']; exact hp3, ?_⟩
    simp only [Expr.size] at hc' ⊢; omega

end Prog

end

end ExactMinCut.Section05.Preorder

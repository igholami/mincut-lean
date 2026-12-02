import Mathlib
import ExactMinCut.Foundations.IteratedLog

/-!
# Union–find with union by rank and path compression: correctness and `O((q + n) log* n)` cost

Pure model of the disjoint-set forest of Hopcroft–Ullman / Tarjan (union by rank, find with full
path compression), with the rank-group amortised analysis.

**Which bound is proved and why.** The verified union–find of the repository
(`Section08/UnionFind.lean`) is union by size without compression, `O(log n)` per find. This file
proves the Hopcroft–Ullman amortised bound: a sequence of `q` finds (a union counts two finds and
one link) on `n` elements costs at most `(q + 2n)(G + 1)` parent-pointer steps, where
`G = grp ⌊log₂ n⌋ ≤ s(n)` (`G_le_depth`) and `s(n)` is the depth (26) of the paper, itself
`≤ log* n + 1`. The inverse-Ackermann bound is not proved. The paper itself never uses a
compressed union–find: §8.3 (Lemma 8.4) recovers the `K` nested partitions by `K` passes of the
expected-linear MST algorithm, and Theorem 5.1's oracle uses linear LCA / path maxima
(Harel–Tarjan, Dixon–Rauch–Tarjan, Buchsbaum et al.). The repository's machine replaces these by a
union–find run (`Section09/ProcessProgramUF.lean`); for that replacement a `log*` factor on the
finds is absorbed by the uniform bound (32) (`2^{O(log* n)}`), and, for fixed depth, by the
fixed-depth bound of Theorem 1.1 only after enlarging constants (`log* n ≤ L_{h+1}(n)` eventually);
neither `α(n)` nor `log* n` gives the strictly linear `O(m + n)` oracle.

**Model.** Parent `P : ℕ → ℕ`, rank `R : ℕ → ℕ` on elements `< n`; a ghost family
`D : ℕ → Finset ℕ` (the elements under `x` when `x` stopped being a root) carries the counting
argument. `Inv n P R D`:
* parents stay below `n`, ranks strictly increase towards the root, ranks are `< n`;
* `2^{R x} ≤ |D x|`, `D x` lies in the class of `x`'s root, and the `D` of two distinct elements of
  equal rank are disjoint.

Roots are computed with fuel `n` (`rt`); `Valid.ind` is an induction principle along parent
pointers (ranks increase), and `rt_unique` characterises `rt`.

## Main results

* `inv_find`, `rt_comp`: path compression (`comp`) keeps the invariant and every root.
* `inv_link`, `rt_link1`, `same_link`: linking two distinct roots by rank keeps the invariant; the new root of `z`
  is `b` if its old root was `a`, else unchanged.
* `card_rank_mul_le`, `card_rank_gt_mul_le`: at most `n / 2^r` elements of rank `r`, and at most
  `n / 2^a` of rank `> a`.
* `find_amort`: `|path x| + Φ(after) ≤ Φ(before) + G + 1` (rank-group potential `Phi`).
* `link_amort`: `Φ(after) + Λ(before) ≤ Φ(before) + Λ(after)` (`Lam` = credit of non-roots).
* `Lam_le`: `Λ ≤ 2n(G + 1)`.
* `runOps_spec_of` / `runOps_spec`: for a sequence of operations from the singleton partition, the
  final forest represents the equivalence closure of the united pairs (`same root ↔ EqvGen`), and
  the total number of parent steps of all finds is `≤ (#finds + 2n)(G + 1)`.
* `totalCost_eq_sum`: the total cost as a sum over the operations.
* `G_le_depth`: `G n ≤ depth n` (`= s(n)`, at most `log* n + 1`).
-/

namespace ExactMinCut.Model.Programs.UFPC

open Finset

/-! ### Roots and paths with fuel -/

/-- The root reached from `x` with at most `f` parent steps. -/
def root (P : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if P x = x then x else root P f (P x)

/-- The non-root elements on the path from `x`, with at most `f` steps. -/
def up (P : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => if P x = x then [] else x :: up P f (P x)

/-- The root of `x` (fuel `n`). -/
def rt (n : ℕ) (P : ℕ → ℕ) (x : ℕ) : ℕ := root P n x

/-- The path of `x`: its non-root ancestors-or-self, bottom up. -/
def path (n : ℕ) (P : ℕ → ℕ) (x : ℕ) : List ℕ := up P n x

/-- The class of root `r`. -/
def cls (n : ℕ) (P : ℕ → ℕ) (r : ℕ) : Finset ℕ := (range n).filter fun y => rt n P y = r

/-- Shape of a ranked forest. -/
structure Valid (n : ℕ) (P R : ℕ → ℕ) : Prop where
  lt : ∀ x < n, P x < n
  rank : ∀ x < n, P x ≠ x → R x < R (P x)
  rbound : ∀ x < n, R x < n

/-- The union-by-rank invariant with the ghost family `D`. -/
structure Inv (n : ℕ) (P R : ℕ → ℕ) (D : ℕ → Finset ℕ) : Prop extends Valid n P R where
  dsize : ∀ x < n, 2 ^ R x ≤ (D x).card
  dsub : ∀ x < n, D x ⊆ cls n P (rt n P x)
  ddisj : ∀ x < n, ∀ y < n, x ≠ y → R x = R y → Disjoint (D x) (D y)

section Valid

variable {n : ℕ} {P R : ℕ → ℕ}

/-- Induction along parent pointers. -/
theorem Valid.ind (V : Valid n P R) {Q : ℕ → Prop} (hroot : ∀ x < n, P x = x → Q x)
    (hstep : ∀ x < n, P x ≠ x → Q (P x) → Q x) : ∀ x < n, Q x := by
  suffices h : ∀ k, ∀ x < n, n - R x ≤ k → Q x from fun x hx => h _ x hx le_rfl
  intro k
  induction k with
  | zero => intro x hx hk; have := V.rbound x hx; omega
  | succ k ih =>
    intro x hx hk
    by_cases hr : P x = x
    · exact hroot x hx hr
    · have h1 := V.rank x hx hr
      have h2 := V.rbound x hx
      exact hstep x hx hr (ih (P x) (V.lt x hx) (by omega))

lemma root_add (V : Valid n P R) : ∀ f x, x < n → n ≤ f + R x → ∀ e, root P (f + e) x = root P f x
  := by
  intro f
  induction f with
  | zero => intro x hx h; have := V.rbound x hx; omega
  | succ f ih =>
    intro x hx h e
    rw [show f + 1 + e = (f + e) + 1 by omega]
    simp only [root]
    split_ifs with hr
    · rfl
    · have := V.rank x hx hr
      exact ih (P x) (V.lt x hx) (by omega) e

lemma up_add (V : Valid n P R) : ∀ f x, x < n → n ≤ f + R x → ∀ e, up P (f + e) x = up P f x := by
  intro f
  induction f with
  | zero => intro x hx h; have := V.rbound x hx; omega
  | succ f ih =>
    intro x hx h e
    rw [show f + 1 + e = (f + e) + 1 by omega]
    simp only [up]
    split_ifs with hr
    · rfl
    · have := V.rank x hx hr
      rw [ih (P x) (V.lt x hx) (by omega) e]

lemma rt_of_root {x : ℕ} (hx : x < n) (h : P x = x) : rt n P x = x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [rt, root, h]

lemma path_of_root {x : ℕ} (hx : x < n) (h : P x = x) : path n P x = [] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [path, up, h]

lemma rt_par (V : Valid n P R) {x : ℕ} (hx : x < n) (h : P x ≠ x) : rt n P x = rt n P (P x) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := V.rank x hx h
  have e := root_add V k (P x) (V.lt x hx) (by omega) 1
  simp only [rt]
  conv_lhs => rw [hk]
  conv_rhs => rw [hk]
  simp only [root, h, ↓reduceIte]
  exact e.symm

lemma path_par (V : Valid n P R) {x : ℕ} (hx : x < n) (h : P x ≠ x) :
    path n P x = x :: path n P (P x) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := V.rank x hx h
  have e := up_add V k (P x) (V.lt x hx) (by omega) 1
  have h2 : up P (k + 1) x = x :: up P k (P x) := by simp [up, h]
  simp only [path]
  rw [hk, h2, e]

/-- Basic facts on roots. -/
lemma rt_spec (V : Valid n P R) : ∀ x < n, rt n P x < n ∧ P (rt n P x) = rt n P x ∧
    R x ≤ R (rt n P x) ∧ (P x ≠ x → R x < R (rt n P x)) := by
  refine V.ind (fun x hx h => ?_) (fun x hx h ih => ?_)
  · rw [rt_of_root hx h]; exact ⟨hx, h, le_rfl, fun h' => absurd h h'⟩
  · rw [rt_par V hx h]
    have := V.rank x hx h
    exact ⟨ih.1, ih.2.1, by omega, fun _ => by omega⟩

lemma rt_lt (V : Valid n P R) {x : ℕ} (hx : x < n) : rt n P x < n := (rt_spec V x hx).1
lemma rt_isroot (V : Valid n P R) {x : ℕ} (hx : x < n) : P (rt n P x) = rt n P x :=
  (rt_spec V x hx).2.1
lemma rt_rt (V : Valid n P R) {x : ℕ} (hx : x < n) : rt n P (rt n P x) = rt n P x :=
  rt_of_root (rt_lt V hx) (rt_isroot V hx)

/-- **Uniqueness of the root function.** -/
theorem rt_unique (V : Valid n P R) {ρ : ℕ → ℕ} (h1 : ∀ x < n, P x = x → ρ x = x)
    (h2 : ∀ x < n, P x ≠ x → ρ x = ρ (P x)) : ∀ x < n, ρ x = rt n P x :=
  V.ind (fun x hx h => by rw [h1 x hx h, rt_of_root hx h])
    (fun x hx h ih => by rw [h2 x hx h, ih, ← rt_par V hx h])

/-- Facts on paths. -/
lemma mem_path (V : Valid n P R) : ∀ x < n, ∀ y ∈ path n P x,
    y < n ∧ P y ≠ y ∧ rt n P y = rt n P x ∧ R x ≤ R y := by
  refine V.ind (fun x hx h => ?_) (fun x hx h ih => ?_)
  · rw [path_of_root hx h]; simp
  · rw [path_par V hx h]
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨hx, h, rfl, le_rfl⟩
    · obtain ⟨a, b, c, d⟩ := ih y hy
      have := V.rank x hx h
      exact ⟨a, b, c.trans (rt_par V hx h).symm, by omega⟩

lemma path_nodup (V : Valid n P R) : ∀ x < n, (path n P x).Nodup := by
  refine V.ind (fun x hx h => ?_) (fun x hx h ih => ?_)
  · rw [path_of_root hx h]; simp
  · rw [path_par V hx h]
    refine List.nodup_cons.2 ⟨fun hm => ?_, ih⟩
    have := (mem_path V (P x) (V.lt x hx) x hm).2.2.2
    have := V.rank x hx h
    omega

end Valid

/-! ### Path compression -/

section Comp

variable {n : ℕ} {P R : ℕ → ℕ}

/-- Path compression from `x`: every element of the path points to the root. -/
def comp (n : ℕ) (P : ℕ → ℕ) (x : ℕ) : ℕ → ℕ :=
  fun y => if y ∈ path n P x then rt n P x else P y

lemma comp_root_iff (V : Valid n P R) {x y : ℕ} (hx : x < n) (hy : y < n) :
    comp n P x y = y ↔ P y = y := by
  unfold comp
  split_ifs with hm
  · obtain ⟨-, hne, hrt, -⟩ := mem_path V x hx y hm
    have := (rt_spec V y hy).2.2.2 hne
    rw [hrt] at this
    constructor
    · intro h; rw [h] at this; omega
    · intro h; exact absurd h hne
  · rfl

lemma valid_comp (V : Valid n P R) {x : ℕ} (hx : x < n) : Valid n (comp n P x) R := by
  refine ⟨fun y hy => ?_, fun y hy hne => ?_, V.rbound⟩
  · unfold comp; split_ifs
    · exact rt_lt V hx
    · exact V.lt y hy
  · unfold comp at hne ⊢
    split_ifs with hm
    · obtain ⟨-, hne', hrt, -⟩ := mem_path V x hx y hm
      have := (rt_spec V y hy).2.2.2 hne'
      rwa [hrt] at this
    · simp only [hm, ↓reduceIte] at hne; exact V.rank y hy hne

theorem rt_comp (V : Valid n P R) {x : ℕ} (hx : x < n) :
    ∀ y < n, rt n (comp n P x) y = rt n P y := by
  have V' := valid_comp V hx
  intro y hy
  refine (rt_unique V' (ρ := rt n P) (fun z hz h => ?_) (fun z hz h => ?_) y hy).symm
  · exact rt_of_root hz ((comp_root_iff V hx hz).1 h)
  · have hP : P z ≠ z := fun h' => h ((comp_root_iff V hx hz).2 h')
    unfold comp
    split_ifs with hm
    · obtain ⟨-, -, hrt, -⟩ := mem_path V x hx z hm
      rw [hrt, rt_rt V hx]
    · exact rt_par V hz hP

lemma cls_comp (V : Valid n P R) {x : ℕ} (hx : x < n) (r : ℕ) :
    cls n (comp n P x) r = cls n P r := by
  ext y; simp only [cls, mem_filter, mem_range]
  constructor
  · rintro ⟨hy, h⟩; exact ⟨hy, (rt_comp V hx y hy).symm.trans h⟩
  · rintro ⟨hy, h⟩; exact ⟨hy, (rt_comp V hx y hy).trans h⟩

theorem inv_find {D : ℕ → Finset ℕ} (I : Inv n P R D) {x : ℕ} (hx : x < n) :
    Inv n (comp n P x) R D := by
  have V := I.toValid
  refine ⟨valid_comp V hx, I.dsize, fun y hy => ?_, I.ddisj⟩
  rw [cls_comp V hx, rt_comp V hx y hy]
  exact I.dsub y hy

end Comp

/-! ### Linking two roots by rank -/

section Link

variable {n : ℕ} {P R : ℕ → ℕ}

/-- Attach root `a` under root `b` (`R a ≤ R b`); on equal ranks `b`'s rank grows by one. -/
def link1 (P R : ℕ → ℕ) (a b : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  (Function.update P a b, if R a = R b then Function.update R b (R b + 1) else R)

/-- Union by rank of two distinct roots. -/
def link (P R : ℕ → ℕ) (a b : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  if R a ≤ R b then link1 P R a b else link1 P R b a

lemma cls_sub_range (r : ℕ) : cls n P r ⊆ range n := filter_subset _ _

lemma cls_disj {r s : ℕ} (h : r ≠ s) : Disjoint (cls n P r) (cls n P s) := by
  rw [Finset.disjoint_left]
  intro y hr hs
  simp only [cls, mem_filter] at hr hs
  exact h (hr.2.symm.trans hs.2)

/-- The hypotheses of a link of `a` under `b`. -/
structure LinkOK (n : ℕ) (P R : ℕ → ℕ) (a b : ℕ) : Prop where
  ha : a < n
  hb : b < n
  ra : P a = a
  rb : P b = b
  ne : a ≠ b
  le : R a ≤ R b

variable {a b : ℕ}

/-- The new root function. -/
def rho (n : ℕ) (P : ℕ → ℕ) (a b : ℕ) (z : ℕ) : ℕ := if rt n P z = a then b else rt n P z

lemma rank_b_succ_lt {D : ℕ → Finset ℕ} (I : Inv n P R D) (L : LinkOK n P R a b)
    (he : R a = R b) : R b + 1 < n ∧ (D a ∪ D b).card = (D a).card + (D b).card := by
  have V := I.toValid
  have hsa := I.dsub a L.ha
  have hsb := I.dsub b L.hb
  rw [rt_of_root L.ha L.ra] at hsa
  rw [rt_of_root L.hb L.rb] at hsb
  have hdisj : Disjoint (D a) (D b) :=
    Disjoint.mono hsa hsb (cls_disj L.ne)
  have hcard := card_union_of_disjoint hdisj
  have hsub : D a ∪ D b ⊆ range n := union_subset (hsa.trans (cls_sub_range a))
    (hsb.trans (cls_sub_range b))
  have h1 := card_le_card hsub
  rw [card_range] at h1
  have h2 := I.dsize a L.ha
  have h3 := I.dsize b L.hb
  have h4 : 2 ^ (R b + 1) ≤ n := by rw [pow_succ]; rw [he] at h2; omega
  have h5 := Nat.lt_two_pow_self (n := R b + 1)
  exact ⟨by omega, hcard⟩

lemma valid_link1 {D : ℕ → Finset ℕ} (I : Inv n P R D) (L : LinkOK n P R a b) :
    Valid n (link1 P R a b).1 (link1 P R a b).2 := by
  have V := I.toValid
  have hb1 : R a = R b → R b + 1 < n := fun he => (rank_b_succ_lt I L he).1
  refine ⟨fun y hy => ?_, fun y hy hne => ?_, fun y hy => ?_⟩
  · simp only [link1, Function.update_apply]; split_ifs
    · exact L.hb
    · exact V.lt y hy
  · simp only [link1] at hne ⊢
    by_cases hya : y = a
    · subst hya
      simp only [Function.update_self]
      have hab := L.ne
      split_ifs with he
      · rw [Function.update_of_ne hab, Function.update_self]; omega
      · have := L.le; omega
    · rw [Function.update_of_ne hya] at hne ⊢
      have hyb : y ≠ b := fun h => hne (h ▸ L.rb)
      have := V.rank y hy hne
      split_ifs with he
      · rw [Function.update_of_ne hyb]
        by_cases hpb : P y = b
        · rw [hpb, Function.update_self]; rw [hpb] at this; omega
        · rw [Function.update_of_ne hpb]; exact this
      · exact this
  · simp only [link1]
    split_ifs with he
    · by_cases hyb : y = b
      · subst hyb; rw [Function.update_self]; exact hb1 he
      · rw [Function.update_of_ne hyb]; exact V.rbound y hy
    · exact V.rbound y hy

lemma link1_root_iff (L : LinkOK n P R a b) {y : ℕ} :
    (link1 P R a b).1 y = y ↔ P y = y ∧ y ≠ a := by
  simp only [link1, Function.update_apply]
  split_ifs with h
  · subst h; exact ⟨fun h' => absurd h'.symm L.ne, fun h' => absurd rfl h'.2⟩
  · exact ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩

theorem rt_link1 {D : ℕ → Finset ℕ} (I : Inv n P R D) (L : LinkOK n P R a b) :
    ∀ z < n, rt n (link1 P R a b).1 z = rho n P a b z := by
  have V := I.toValid
  have V' := valid_link1 I L
  intro z hz
  refine (rt_unique V' (ρ := rho n P a b) (fun y hy h => ?_) (fun y hy h => ?_) z hz).symm
  · obtain ⟨h1, h2⟩ := (link1_root_iff L).1 h
    simp [rho, rt_of_root hy h1, h2]
  · by_cases hya : y = a
    · subst hya
      simp only [link1, Function.update_self]
      simp [rho, rt_of_root L.ha L.ra, rt_of_root L.hb L.rb, L.ne.symm]
    · have hP : P y ≠ y := fun h' => h ((link1_root_iff L).2 ⟨h', hya⟩)
      simp only [link1, Function.update_of_ne hya]
      simp only [rho, ← rt_par V hy hP]

lemma rho_eq_iff (L : LinkOK n P R a b) {z w : ℕ} :
    rho n P a b z = rho n P a b w ↔
      (rt n P z = rt n P w ∨ (rt n P z = a ∧ rt n P w = b) ∨ (rt n P z = b ∧ rt n P w = a)) := by
  have := L.ne
  unfold rho
  split_ifs <;> omega

theorem inv_link1 {D : ℕ → Finset ℕ} (I : Inv n P R D) (L : LinkOK n P R a b) :
    Inv n (link1 P R a b).1 (link1 P R a b).2
      (if R a = R b then Function.update D b (D a ∪ D b) else D) := by
  have V := I.toValid
  have V' := valid_link1 I L
  have hrt := rt_link1 I L
  -- old classes sit inside new classes
  have hcls : ∀ y < n, cls n P (rt n P y) ⊆ cls n (link1 P R a b).1 (rt n (link1 P R a b).1 y) := by
    intro y hy z hz
    simp only [cls, mem_filter, mem_range] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rw [hrt z hz.1, hrt y hy]
    simp only [rho, hz.2]
  have hrta := rt_of_root L.ha L.ra
  have hrtb := rt_of_root L.hb L.rb
  refine ⟨V', fun y hy => ?_, fun y hy => ?_, fun x hx y hy hxy hR => ?_⟩
  · simp only [link1]
    split_ifs with he
    · by_cases hyb : y = b
      · subst hyb
        rw [Function.update_self, Function.update_self, (rank_b_succ_lt I L he).2, pow_succ]
        have := I.dsize a L.ha; have := I.dsize y L.hb; rw [he] at *; omega
      · rw [Function.update_of_ne hyb, Function.update_of_ne hyb]; exact I.dsize y hy
    · exact I.dsize y hy
  · split_ifs with he
    · by_cases hyb : y = b
      · subst hyb
        rw [Function.update_self]
        refine union_subset ?_ ?_
        · have h1 := I.dsub a L.ha
          rw [hrta] at h1
          refine h1.trans fun z hz => ?_
          simp only [cls, mem_filter, mem_range] at hz ⊢
          refine ⟨hz.1, ?_⟩
          rw [hrt z hz.1, hrt y L.hb]; simp [rho, hz.2, hrtb, L.ne.symm]
        · exact (I.dsub y hy).trans (hcls y hy)
      · rw [Function.update_of_ne hyb]; exact (I.dsub y hy).trans (hcls y hy)
    · exact (I.dsub y hy).trans (hcls y hy)
  · -- disjointness
    have hRn : ∀ z, z ≠ b → (link1 P R a b).2 z = R z := by
      intro z hz; simp only [link1]; split_ifs
      · exact Function.update_of_ne hz _ _
      · rfl
    -- the generic case
    have gen : x ≠ b → y ≠ b → Disjoint
        ((if R a = R b then Function.update D b (D a ∪ D b) else D) x)
        ((if R a = R b then Function.update D b (D a ∪ D b) else D) y) := by
      intro hxb hyb
      rw [hRn x hxb, hRn y hyb] at hR
      split_ifs
      · rw [Function.update_of_ne hxb, Function.update_of_ne hyb]; exact I.ddisj x hx y hy hxy hR
      · exact I.ddisj x hx y hy hxy hR
    -- the merged element against another one of the same new rank
    have key : R a = R b → ∀ y < n, y ≠ b → R y = R b + 1 → Disjoint (D y) (D a ∪ D b) := by
      intro he y hy hyb hRy
      have hge := (rt_spec V y hy).2.2.1
      have hra : rt n P y ≠ a := fun h => by rw [h] at hge; omega
      have hrb : rt n P y ≠ b := fun h => by rw [h] at hge; omega
      have h1 := I.dsub y hy
      have ha' := I.dsub a L.ha
      have hb' := I.dsub b L.hb
      rw [hrta] at ha'
      rw [hrtb] at hb'
      exact disjoint_union_right.2 ⟨Disjoint.mono h1 ha' (cls_disj hra),
        Disjoint.mono h1 hb' (cls_disj hrb)⟩
    by_cases hxb : x = b
    · have hyb : y ≠ b := fun h => hxy (hxb.trans h.symm)
      by_cases he : R a = R b
      · have hR' : R y = R b + 1 := by
          have h := hR
          simp only [link1, he, ↓reduceIte] at h
          rw [hxb, Function.update_self, Function.update_of_ne hyb] at h
          omega
        simp only [he, ↓reduceIte]
        rw [hxb, Function.update_self, Function.update_of_ne hyb]
        exact (key he y hy hyb hR').symm
      · have h : R x = R y := by simpa [link1, he] using hR
        simp only [he, ↓reduceIte]
        exact I.ddisj x hx y hy hxy h
    · by_cases hyb : y = b
      · by_cases he : R a = R b
        · have hR' : R x = R b + 1 := by
            have h := hR
            simp only [link1, he, ↓reduceIte] at h
            rw [hyb, Function.update_self, Function.update_of_ne hxb] at h
            omega
          simp only [he, ↓reduceIte]
          rw [hyb, Function.update_self, Function.update_of_ne hxb]
          exact key he x hx hxb hR'
        · have h : R x = R y := by simpa [link1, he] using hR
          simp only [he, ↓reduceIte]
          exact I.ddisj x hx y hy hxy h
      · exact gen hxb hyb

end Link

/-! ### Link by rank (either orientation) -/

section LinkBoth

variable {n : ℕ} {P R : ℕ → ℕ} {a b : ℕ}

theorem inv_link {D : ℕ → Finset ℕ} (I : Inv n P R D) (ha : a < n) (hb : b < n) (ra : P a = a)
    (rb : P b = b) (hab : a ≠ b) : ∃ D', Inv n (link P R a b).1 (link P R a b).2 D' := by
  unfold link
  split_ifs with h
  · exact ⟨_, inv_link1 I ⟨ha, hb, ra, rb, hab, h⟩⟩
  · exact ⟨_, inv_link1 I ⟨hb, ha, rb, ra, hab.symm, by omega⟩⟩

theorem same_link {D : ℕ → Finset ℕ} (I : Inv n P R D) (ha : a < n) (hb : b < n)
    (ra : P a = a) (rb : P b = b) (hab : a ≠ b) {z w : ℕ} (hz : z < n) (hw : w < n) :
    rt n (link P R a b).1 z = rt n (link P R a b).1 w ↔
      (rt n P z = rt n P w ∨ (rt n P z = a ∧ rt n P w = b) ∨ (rt n P z = b ∧ rt n P w = a)) := by
  unfold link
  split_ifs with h
  · have L : LinkOK n P R a b := ⟨ha, hb, ra, rb, hab, h⟩
    rw [rt_link1 I L z hz, rt_link1 I L w hw]
    exact rho_eq_iff L
  · have L : LinkOK n P R b a := ⟨hb, ha, rb, ra, hab.symm, by omega⟩
    rw [rt_link1 I L z hz, rt_link1 I L w hw, rho_eq_iff L]
    tauto

end LinkBoth

/-! ### Counting ranks -/

section Count

variable {n : ℕ} {P R : ℕ → ℕ} {D : ℕ → Finset ℕ}

lemma D_sub_range (I : Inv n P R D) {x : ℕ} (hx : x < n) : D x ⊆ range n :=
  (I.dsub x hx).trans (cls_sub_range _)

/-- At most `n / 2^r` elements have rank `r`. -/
theorem card_rank_mul_le (I : Inv n P R D) (r : ℕ) :
    ((range n).filter fun y => R y = r).card * 2 ^ r ≤ n := by
  set S := (range n).filter fun y => R y = r
  have hdisj : (S : Set ℕ).PairwiseDisjoint D := by
    intro x hx y hy hxy
    have hx := Finset.mem_coe.1 hx
    have hy := Finset.mem_coe.1 hy
    simp only [S, mem_filter, mem_range] at hx hy
    exact I.ddisj x hx.1 y hy.1 hxy (hx.2.trans hy.2.symm)
  have h1 := card_biUnion hdisj
  have h2 : S.biUnion D ⊆ range n := by
    intro z hz
    obtain ⟨x, hx, hz⟩ := mem_biUnion.1 hz
    simp only [S, mem_filter, mem_range] at hx
    exact D_sub_range I hx.1 hz
  have h3 := card_le_card h2
  rw [card_range] at h3
  have h4 : S.card * 2 ^ r ≤ ∑ u ∈ S, (D u).card := by
    rw [card_eq_sum_ones, sum_mul]
    refine sum_le_sum fun x hx => ?_
    simp only [S, mem_filter, mem_range] at hx
    have := I.dsize x hx.1
    rw [hx.2] at this
    simpa using this
  omega

/-- At most `n / 2^a` elements have rank `> a`. -/
theorem card_rank_gt_mul_le (I : Inv n P R D) (a : ℕ) :
    ((range n).filter fun y => a < R y).card * 2 ^ a ≤ n := by
  let C : ℕ → ℕ := fun M => ((range n).filter fun y => a < R y ∧ R y ≤ a + M).card
  have key : ∀ M, C M * 2 ^ (a + M) + n ≤ n * 2 ^ M := by
    intro M
    induction M with
    | zero =>
      have : C 0 = 0 := by
        simp only [C, card_eq_zero, filter_eq_empty_iff]; intro y _; omega
      simp [this]
    | succ M ih =>
      have hsplit : C (M + 1) = C M + ((range n).filter fun y => R y = a + M + 1).card := by
        simp only [C]
        rw [← card_union_of_disjoint]
        · congr 1; ext y; simp only [mem_filter, mem_union, mem_range]
          constructor <;> intro h <;> omega
        · rw [disjoint_filter]; intro y _ h1 h2; omega
      have hc := card_rank_mul_le I (a + M + 1)
      rw [pow_succ] at hc
      rw [hsplit, pow_succ, show a + (M + 1) = a + M + 1 by omega, pow_succ]
      nlinarith [ih, hc]
  have h := key n
  have heq : ((range n).filter fun y => a < R y) = (range n).filter fun y => a < R y ∧ R y ≤ a + n
    := by
    ext y; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hy, h⟩; exact ⟨hy, h, by have := I.rbound y hy; omega⟩
    · rintro ⟨hy, h, -⟩; exact ⟨hy, h⟩
  rw [heq]
  have hp : 0 < 2 ^ n := by positivity
  rw [pow_add] at h
  have : C n * 2 ^ a * 2 ^ n ≤ n * 2 ^ n := by nlinarith
  exact Nat.le_of_mul_le_mul_right this hp

lemma rank_le_log (I : Inv n P R D) {x : ℕ} (hx : x < n) : R x ≤ Nat.log 2 n := by
  have h1 := I.dsize x hx
  have h2 := card_le_card (D_sub_range I hx)
  rw [card_range] at h2
  exact Nat.le_log_of_pow_le (by norm_num) (h1.trans h2)

end Count

/-! ### Rank groups -/

/-- The tower `1, 2, 4, 16, 65536, …`. -/
def tw : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 ^ tw j

lemma lt_tw : ∀ j, j < tw j
  | 0 => by simp [tw]
  | j + 1 => by
    have := lt_tw j
    have := Nat.lt_two_pow_self (n := tw j)
    simp only [tw]; omega

lemma exists_le_tw (r : ℕ) : ∃ j, r ≤ tw j := ⟨r, (lt_tw r).le⟩

open Classical in
/-- The rank group: the least `j` with `r ≤ tw j`. -/
noncomputable def grp (r : ℕ) : ℕ := Nat.find (exists_le_tw r)

lemma le_tw_grp (r : ℕ) : r ≤ tw (grp r) := by
  classical
  exact Nat.find_spec (exists_le_tw r)

lemma grp_le_of_le_tw {r k : ℕ} (h : r ≤ tw k) : grp r ≤ k := by
  classical
  exact Nat.find_min' (exists_le_tw r) h

lemma grp_mono {r s : ℕ} (h : r ≤ s) : grp r ≤ grp s :=
  grp_le_of_le_tw (h.trans (le_tw_grp s))

lemma tw_pred_lt {r : ℕ} (h : 0 < grp r) : tw (grp r - 1) < r := by
  have := Nat.find_min (exists_le_tw r) (m := grp r - 1) (show grp r - 1 < grp r by omega)
  omega

/-! ### Potentials -/

/-- The rank-group potential of an element: while its parent is in its own rank group, the number
of parent ranks it can still pass through in that group. -/
noncomputable def phi (P R : ℕ → ℕ) (y : ℕ) : ℕ :=
  if P y ≠ y ∧ grp (R y) = grp (R (P y)) then tw (grp (R y)) + 1 - R (P y) else 0

/-- Total potential. -/
noncomputable def Phi (n : ℕ) (P R : ℕ → ℕ) : ℕ := ∑ y ∈ range n, phi P R y

/-- Credit of a non-root: the largest potential it can ever hold. -/
noncomputable def lam (P R : ℕ → ℕ) (y : ℕ) : ℕ := if P y ≠ y then tw (grp (R y)) + 1 else 0

/-- Total credit of the non-roots. -/
noncomputable def Lam (n : ℕ) (P R : ℕ → ℕ) : ℕ := ∑ y ∈ range n, lam P R y

/-- The number of rank groups used by `n` elements. -/
noncomputable def G (n : ℕ) : ℕ := grp (Nat.log 2 n)

lemma phi_le_lam (P R : ℕ → ℕ) (y : ℕ) : phi P R y ≤ lam P R y := by
  unfold phi lam; split_ifs <;> omega

/-- A non-root whose parent's rank does not decrease keeps or loses potential. -/
lemma phi_mono {P R P' R' : ℕ → ℕ} {y : ℕ} (hP : P' y = P y) (hR : R' y = R y)
    (hpr : P y ≠ y → R y < R (P y) ∧ R (P y) ≤ R' (P y)) : phi P' R' y ≤ phi P R y := by
  unfold phi
  rw [hP, hR]
  by_cases h : P y = y
  · simp [h]
  · obtain ⟨h1, h2⟩ := hpr h
    have g1 := grp_mono h1.le
    have g2 := grp_mono h2
    have t := le_tw_grp (R' (P y))
    split_ifs with c1 c2 <;> omega

section Amort

variable {n : ℕ} {P R : ℕ → ℕ} {D : ℕ → Finset ℕ}

/-- Charged elements of a find: the parent is not a root and is in the same rank group. -/
noncomputable def ch (P R : ℕ → ℕ) (y : ℕ) : Bool := decide (P (P y) ≠ P y ∧ grp (R y) = grp (R (P y)))

/-- Along a path, all but `grp(rank of root) + 1` steps are charged. -/
lemma path_count (V : Valid n P R) : ∀ x < n, (path n P x).length ≤
    ((path n P x).filter (ch P R)).length + (grp (R (rt n P x)) - grp (R x)) + 1 := by
  refine V.ind (fun x hx h => by rw [path_of_root hx h]; simp) (fun x hx h ih => ?_)
  rw [path_par V hx h, ← rt_par V hx h] at *
  have hpx := V.lt x hx
  have h1 := V.rank x hx h
  have h2 := (rt_spec V (P x) hpx).2.2.1
  rw [← rt_par V hx h] at h2
  have g1 := grp_mono h1.le
  have g2 := grp_mono h2
  simp only [List.length_cons, List.filter_cons]
  by_cases hc : ch P R x = true
  · simp only [hc, ↓reduceIte, List.length_cons]; omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    simp only [ch, decide_eq_true_eq, not_and_or, not_not] at hc
    rcases hc with hc | hc
    · rw [path_of_root (V.lt x hx) hc] at ih ⊢; simp
    · have := lt_of_le_of_ne g1 hc; omega

/-- **Amortised cost of a find.** -/
theorem find_amort (I : Inv n P R D) {x : ℕ} (hx : x < n) :
    (path n P x).length + Phi n (comp n P x) R ≤ Phi n P R + G n + 1 := by
  have V := I.toValid
  have hcount := path_count V x hx
  have hG : grp (R (rt n P x)) ≤ G n := grp_mono (rank_le_log I (rt_lt V hx))
  -- pointwise
  have hpt : ∀ y ∈ range n, phi (comp n P x) R y +
      (if y ∈ path n P x ∧ ch P R y = true then 1 else 0) ≤ phi P R y := by
    intro y hy
    rw [mem_range] at hy
    by_cases hm : y ∈ path n P x
    · obtain ⟨-, hne, hrt, -⟩ := mem_path V x hx y hm
      have hcy : comp n P x y = rt n P x := by simp [comp, hm]
      have hry := (rt_spec V y hy).2.2.2 hne
      rw [hrt] at hry
      have hpy := V.lt y hy
      have hr1 := V.rank y hy hne
      have hr2 := (rt_spec V (P y) hpy).2.2.1
      rw [← rt_par V hy hne, hrt] at hr2
      have gA := grp_mono hr1.le
      have gB := grp_mono hr2
      have tA := le_tw_grp (R (rt n P x))
      have tB := le_tw_grp (R (P y))
      have hroot : P (rt n P x) = rt n P x := rt_isroot V hx
      have hne' : rt n P x ≠ y := fun h => by rw [h] at hry; omega
      unfold phi
      rw [hcy]
      simp only [hm, true_and, ch, ne_eq, decide_eq_true_eq]
      by_cases hpp : P (P y) = P y
      · -- the parent is the root
        have : P y = rt n P x := by
          rw [← hrt, rt_par V hy hne, rt_of_root hpy hpp]
        rw [this]
        simp [hroot]
      · have hlt : R (P y) < R (rt n P x) := by
          have := (rt_spec V (P y) hpy).2.2.2 hpp
          rwa [← rt_par V hy hne, hrt] at this
        split_ifs <;> simp_all <;> omega
    · have hcy : comp n P x y = P y := by simp [comp, hm]
      simp only [phi, hcy, hm, false_and, ↓reduceIte, add_zero]
      exact le_rfl
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib] at hsum
  -- the charged count
  have hcnt : ∑ y ∈ range n, (if y ∈ path n P x ∧ ch P R y = true then 1 else 0) =
      ((path n P x).filter (ch P R)).length := by
    rw [← card_filter]
    have hnd := (path_nodup V x hx).filter (ch P R)
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext y
    simp only [mem_filter, mem_range, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro h; exact ⟨(mem_path V x hx y h.1).1, h⟩
  rw [hcnt] at hsum
  unfold Phi
  omega

lemma Lam_comp (V : Valid n P R) {x : ℕ} (hx : x < n) : Lam n (comp n P x) R = Lam n P R := by
  unfold Lam
  refine sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  simp only [lam, ne_eq, comp_root_iff V hx hy]

/-- **Amortised cost of a link**: the potential grows by at most the credit of the new
non-root. -/
theorem link1_amort {a b : ℕ} (I : Inv n P R D) (L : LinkOK n P R a b) :
    Phi n (link1 P R a b).1 (link1 P R a b).2 + Lam n P R ≤
      Phi n P R + Lam n (link1 P R a b).1 (link1 P R a b).2 := by
  have V := I.toValid
  unfold Phi Lam
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  rw [mem_range] at hy
  have hRn : ∀ z, z ≠ b → (link1 P R a b).2 z = R z := by
    intro z hz; simp only [link1]; split_ifs
    · exact Function.update_of_ne hz _ _
    · rfl
  have hRb : R b ≤ (link1 P R a b).2 b := by
    simp only [link1]; split_ifs
    · simp
    · exact le_rfl
  by_cases hya : y = a
  · subst hya
    have h1 := phi_le_lam (link1 P R y b).1 (link1 P R y b).2 y
    have h2 : phi P R y = 0 := by simp [phi, L.ra]
    have h3 : lam P R y = 0 := by simp [lam, L.ra]
    omega
  · have hP : (link1 P R a b).1 y = P y := Function.update_of_ne hya _ _
    have hlam : lam (link1 P R a b).1 (link1 P R a b).2 y = lam P R y := by
      unfold lam
      rw [hP]
      by_cases hr : P y = y
      · simp [hr]
      · have hyb : y ≠ b := fun h => hr (h ▸ L.rb)
        simp [hr, hRn y hyb]
    have hphi : phi (link1 P R a b).1 (link1 P R a b).2 y ≤ phi P R y := by
      by_cases hr : P y = y
      · have : phi (link1 P R a b).1 (link1 P R a b).2 y = 0 := by simp [phi, hP, hr]
        omega
      · have hyb : y ≠ b := fun h => hr (h ▸ L.rb)
        refine phi_mono hP (hRn y hyb) fun _ => ⟨V.rank y hy hr, ?_⟩
        by_cases hpb : P y = b
        · rw [hpb]; exact hRb
        · rw [hRn _ hpb]
    omega

theorem link_amort {a b : ℕ} (I : Inv n P R D) (ha : a < n) (hb : b < n) (ra : P a = a)
    (rb : P b = b) (hab : a ≠ b) :
    Phi n (link P R a b).1 (link P R a b).2 + Lam n P R ≤
      Phi n P R + Lam n (link P R a b).1 (link P R a b).2 := by
  unfold link
  split_ifs with h
  · exact link1_amort I ⟨ha, hb, ra, rb, hab, h⟩
  · exact link1_amort I ⟨hb, ha, rb, ra, hab.symm, by omega⟩

/-- **The total credit is linear**: `Λ ≤ 2n(G + 1)`. -/
theorem Lam_le (I : Inv n P R D) : Lam n P R ≤ 2 * n * (G n + 1) := by
  have h1 : Lam n P R ≤ ∑ y ∈ range n, (tw (grp (R y)) + 1) :=
    sum_le_sum fun y _ => by unfold lam; split_ifs <;> omega
  have hmaps : ∀ y ∈ range n, grp (R y) ∈ range (G n + 1) := by
    intro y hy
    rw [mem_range] at hy ⊢
    have := grp_mono (rank_le_log I hy)
    unfold G; omega
  rw [← sum_fiberwise_of_maps_to hmaps] at h1
  have h2 : ∀ j ∈ range (G n + 1),
      ∑ y ∈ (range n).filter (fun y => grp (R y) = j), (tw (grp (R y)) + 1) ≤ 2 * n := by
    intro j _
    rw [sum_congr rfl (g := fun _ => tw j + 1) (fun y hy => by
      simp only [mem_filter] at hy; rw [hy.2]), sum_const, smul_eq_mul]
    have hc : ((range n).filter fun y => grp (R y) = j).card ≤ n := by
      have := card_filter_le (range n) (fun y => grp (R y) = j)
      simpa using this
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp only [tw]; omega
    · have hsub : ((range n).filter fun y => grp (R y) = j) ⊆
          (range n).filter fun y => tw (j - 1) < R y := by
        intro y hy
        simp only [mem_filter] at hy ⊢
        refine ⟨hy.1, ?_⟩
        have := tw_pred_lt (r := R y) (by omega)
        rwa [hy.2] at this
      have h3 := card_le_card hsub
      have h4 := card_rank_gt_mul_le I (tw (j - 1))
      have htw : tw j = 2 ^ tw (j - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        simp [tw]
      rw [htw]
      have := Nat.mul_le_mul_right (2 ^ tw (j - 1)) h3
      nlinarith
  have h3 := sum_le_sum h2
  rw [sum_const, card_range, smul_eq_mul] at h3
  nlinarith

end Amort

/-! ### Sequences of operations -/

/-- A union–find operation on elements: `find x`, or `union x y` (two finds, then a link of the
two roots by rank when they differ). -/
inductive Op
  | find (x : ℕ)
  | union (x y : ℕ)

/-- One operation on the forest `(P, R)`. -/
def step (n : ℕ) (S : (ℕ → ℕ) × (ℕ → ℕ)) : Op → (ℕ → ℕ) × (ℕ → ℕ)
  | .find x => (comp n S.1 x, S.2)
  | .union x y =>
    if rt n S.1 x = rt n S.1 y then (comp n (comp n S.1 x) y, S.2)
    else link (comp n (comp n S.1 x) y) S.2 (rt n S.1 x) (rt n S.1 y)

/-- Its cost in parent-pointer steps (path lengths of its finds). -/
def opCost (n : ℕ) (S : (ℕ → ℕ) × (ℕ → ℕ)) : Op → ℕ
  | .find x => (path n S.1 x).length
  | .union x y => (path n S.1 x).length + (path n (comp n S.1 x) y).length

/-- Number of finds of an operation list (a union counts two). -/
def nF : List Op → ℕ
  | [] => 0
  | .find _ :: l => 1 + nF l
  | .union _ _ :: l => 2 + nF l

/-- Arguments in range. -/
def OpOK (n : ℕ) : Op → Prop
  | .find x => x < n
  | .union x y => x < n ∧ y < n

/-- Run a list of operations. -/
def runOps (n : ℕ) (S : (ℕ → ℕ) × (ℕ → ℕ)) (ops : List Op) : (ℕ → ℕ) × (ℕ → ℕ) :=
  ops.foldl (step n) S

/-- Total cost of a list of operations. -/
def totalCost (n : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) → List Op → ℕ
  | _, [] => 0
  | S, op :: ops => opCost n S op + totalCost n (step n S op) ops

/-- The pairs united by an operation list. -/
def united (ops : List Op) (u v : ℕ) : Prop := Op.union u v ∈ ops

section Steps

variable {n : ℕ}

lemma comp_isroot {P R : ℕ → ℕ} (V : Valid n P R) {x r : ℕ} (hx : x < n) (hr : r < n)
    (h : P r = r) : comp n P x r = r := (comp_root_iff V hx hr).2 h

theorem step_spec {P R : ℕ → ℕ} {D : ℕ → Finset ℕ} (I : Inv n P R D) {op : Op}
    (hop : OpOK n op) :
    (∃ D', Inv n (step n (P, R) op).1 (step n (P, R) op).2 D') ∧
    opCost n (P, R) op + Phi n (step n (P, R) op).1 (step n (P, R) op).2 + Lam n P R ≤
      Phi n P R + nF [op] * (G n + 1) + Lam n (step n (P, R) op).1 (step n (P, R) op).2 ∧
    (∀ z < n, ∀ w < n, rt n (step n (P, R) op).1 z = rt n (step n (P, R) op).1 w ↔
      (rt n P z = rt n P w ∨ (∃ x y, op = .union x y ∧
        ((rt n P z = rt n P x ∧ rt n P w = rt n P y) ∨
          (rt n P z = rt n P y ∧ rt n P w = rt n P x))))) := by
  have V := I.toValid
  cases op with
  | find x =>
    have hx : x < n := hop
    refine ⟨⟨D, inv_find I hx⟩, ?_, fun z hz w hw => ?_⟩
    · simp only [step, opCost, nF]
      have := find_amort I hx
      rw [Lam_comp V hx]
      omega
    · simp only [step, rt_comp V hx z hz, rt_comp V hx w hw]
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, _, h, -⟩)
        · exact h
        · cases h
  | union x y =>
    obtain ⟨hx, hy⟩ : x < n ∧ y < n := hop
    have I1 := inv_find I hx
    have V1 := I1.toValid
    have I2 := inv_find I1 hy
    have V2 := I2.toValid
    have hrt2 : ∀ z < n, rt n (comp n (comp n P x) y) z = rt n P z := fun z hz => by
      rw [rt_comp V1 hy z hz, rt_comp V hx z hz]
    have a1 := find_amort I hx
    have a2 := find_amort I1 hy
    have l1 := Lam_comp V hx
    have l2 := Lam_comp V1 hy
    set a := rt n P x with hadef
    set b := rt n P y with hbdef
    have ha : a < n := rt_lt V hx
    have hb : b < n := rt_lt V hy
    have ra : comp n (comp n P x) y a = a :=
      comp_isroot V1 hy ha (comp_isroot V hx ha (rt_isroot V hx))
    have rb : comp n (comp n P x) y b = b :=
      comp_isroot V1 hy hb (comp_isroot V hx hb (rt_isroot V hy))
    by_cases hab : a = b
    · simp only [step, opCost, nF]
      simp only [← hadef, ← hbdef, hab, ↓reduceIte]
      refine ⟨⟨D, I2⟩, by simp only [Nat.add_zero]; omega, fun z hz w hw => ?_⟩
      rw [hrt2 z hz, hrt2 w hw]
      constructor
      · exact Or.inl
      · rintro (h | ⟨x', y', h, h' | h'⟩)
        · exact h
        · cases h; rw [h'.1, h'.2]; exact hab
        · cases h; rw [h'.1, h'.2]; exact hab.symm
    · simp only [step, opCost, nF]
      simp only [← hadef, ← hbdef, hab, ↓reduceIte]
      have al := link_amort I2 ha hb ra rb hab
      refine ⟨inv_link I2 ha hb ra rb hab, by simp only [Nat.add_zero]; omega, fun z hz w hw => ?_⟩
      rw [same_link I2 ha hb ra rb hab hz hw, hrt2 z hz, hrt2 w hw]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr ⟨x, y, rfl, Or.inl h⟩
        · exact Or.inr ⟨x, y, rfl, Or.inr h⟩
      · rintro (h | ⟨x', y', h, h' | h'⟩)
        · exact Or.inl h
        · cases h; exact Or.inr (Or.inl h')
        · cases h; exact Or.inr (Or.inr h')

/-- **Invariant and amortised total cost along a sequence.** -/
theorem run_spec : ∀ (ops : List Op) (P R : ℕ → ℕ) (D : ℕ → Finset ℕ), Inv n P R D →
    (∀ op ∈ ops, OpOK n op) →
    (∃ D', Inv n (runOps n (P, R) ops).1 (runOps n (P, R) ops).2 D') ∧
    totalCost n (P, R) ops + Phi n (runOps n (P, R) ops).1 (runOps n (P, R) ops).2 +
        Lam n P R ≤
      Phi n P R + nF ops * (G n + 1) + Lam n (runOps n (P, R) ops).1 (runOps n (P, R) ops).2
  | [], P, R, D, I, _ => ⟨⟨D, I⟩, by simp [runOps, totalCost, nF]⟩
  | op :: ops, P, R, D, I, hops => by
    obtain ⟨⟨D1, I1⟩, hc, -⟩ := step_spec I (hops op (List.mem_cons_self ..))
    have ih := run_spec ops (step n (P, R) op).1 (step n (P, R) op).2 D1 I1
      (fun o ho => hops o (List.mem_cons_of_mem _ ho))
    have hnF : nF (op :: ops) = nF [op] + nF ops := by
      cases op <;> simp [nF]
    simp only [runOps, List.foldl_cons, totalCost] at ih ⊢
    refine ⟨ih.1, ?_⟩
    rw [hnF]
    have := ih.2
    nlinarith

lemma runOps_snoc (S : (ℕ → ℕ) × (ℕ → ℕ)) (ops : List Op) (op : Op) :
    runOps n S (ops ++ [op]) = step n (runOps n S ops) op := by
  simp [runOps, List.foldl_append]

end Steps

/-! ### Equivalence closure with one more pair -/

section Eqv

open Relation

variable {r : ℕ → ℕ → Prop} {x y : ℕ}

theorem eqvGen_add_iff {z w : ℕ} :
    EqvGen (fun u v => r u v ∨ (u = x ∧ v = y)) z w ↔
      (EqvGen r z w ∨ (EqvGen r z x ∧ EqvGen r y w) ∨ (EqvGen r z y ∧ EqvGen r x w)) := by
  have T := @EqvGen.trans ℕ r
  have S := @EqvGen.symm ℕ r
  constructor
  · intro h
    induction h with
    | rel u v h =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact Or.inl (EqvGen.rel _ _ h)
      · exact Or.inr (Or.inl ⟨EqvGen.refl _, EqvGen.refl _⟩)
    | refl u => exact Or.inl (EqvGen.refl _)
    | symm u v _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (S _ _ h)
      · exact Or.inr (Or.inr ⟨S _ _ h2, S _ _ h1⟩)
      · exact Or.inr (Or.inl ⟨S _ _ h2, S _ _ h1⟩)
    | trans u v t _ _ ih1 ih2 =>
      rcases ih1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inl (T _ _ _ h k)
      · exact Or.inr (Or.inl ⟨T _ _ _ h k1, k2⟩)
      · exact Or.inr (Or.inr ⟨T _ _ _ h k1, k2⟩)
      · exact Or.inr (Or.inl ⟨h1, T _ _ _ h2 k⟩)
      · exact Or.inr (Or.inl ⟨h1, k2⟩)
      · exact Or.inl (T _ _ _ h1 k2)
      · exact Or.inr (Or.inr ⟨h1, T _ _ _ h2 k⟩)
      · exact Or.inl (T _ _ _ h1 k2)
      · exact Or.inr (Or.inr ⟨h1, k2⟩)
  · have M : ∀ a b, EqvGen r a b → EqvGen (fun u v => r u v ∨ (u = x ∧ v = y)) a b :=
      fun a b h => EqvGen.mono (fun _ _ h => Or.inl h) _ _ h
    have hxy : EqvGen (fun u v => r u v ∨ (u = x ∧ v = y)) x y := EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact M _ _ h
    · exact EqvGen.trans _ _ _ (M _ _ h1) (EqvGen.trans _ _ _ hxy (M _ _ h2))
    · exact EqvGen.trans _ _ _ (M _ _ h1) (EqvGen.trans _ _ _ (EqvGen.symm _ _ hxy) (M _ _ h2))

end Eqv

/-! ### From the singleton partition -/

section Main

variable {n : ℕ}

/-- The singleton forest. -/
def init : (ℕ → ℕ) × (ℕ → ℕ) := (id, fun _ => 0)

/-- A forest that is the singleton forest on the elements `< n`. -/
def Single (n : ℕ) (S : (ℕ → ℕ) × (ℕ → ℕ)) : Prop := ∀ z < n, S.1 z = z ∧ S.2 z = 0

lemma single_init : Single n init := fun _ _ => ⟨rfl, rfl⟩

variable {S0 : (ℕ → ℕ) × (ℕ → ℕ)}

lemma inv_single (hS : Single n S0) : Inv n S0.1 S0.2 (fun x => {x}) := by
  have V : Valid n S0.1 S0.2 := ⟨fun x hx => by rw [(hS x hx).1]; exact hx,
    fun x hx h => absurd (hS x hx).1 h, fun x hx => by rw [(hS x hx).2]; omega⟩
  refine ⟨V, fun x hx => by simp [(hS x hx).2], fun x hx => ?_, fun x _ y _ hxy _ => ?_⟩
  · intro z hz
    rw [mem_singleton] at hz
    subst hz
    simp only [cls, mem_filter, mem_range]
    exact ⟨hx, trivial⟩
  · simpa using hxy

lemma Phi_single (hS : Single n S0) : Phi n S0.1 S0.2 = 0 := by
  unfold Phi
  refine sum_eq_zero fun y hy => ?_
  simp [phi, (hS y (mem_range.1 hy)).1]

lemma Lam_single (hS : Single n S0) : Lam n S0.1 S0.2 = 0 := by
  unfold Lam
  refine sum_eq_zero fun y hy => ?_
  simp [lam, (hS y (mem_range.1 hy)).1]

/-- **Union–find with union by rank and path compression**, from any forest that is the
singleton forest on `[0, n)`. After any sequence of operations with arguments `< n`:
* the forest satisfies the invariant (so every find and link behaves as specified);
* two elements have the same root iff they are related by the equivalence closure of the united
  pairs;
* the total number of parent-pointer steps of all finds is `≤ (#finds + 2n)(G n + 1)`. -/
theorem runOps_spec_of (hS : Single n S0) (ops : List Op) (hops : ∀ op ∈ ops, OpOK n op) :
    (∃ D, Inv n (runOps n S0 ops).1 (runOps n S0 ops).2 D) ∧
    (∀ z < n, ∀ w < n, rt n (runOps n S0 ops).1 z = rt n (runOps n S0 ops).1 w ↔
      Relation.EqvGen (united ops) z w) ∧
    totalCost n S0 ops ≤ (nF ops + 2 * n) * (G n + 1) := by
  refine ⟨(run_spec ops _ _ _ (inv_single hS) hops).1, ?_, ?_⟩
  · induction ops using List.reverseRecOn with
    | nil =>
      intro z hz w hw
      have hz' : rt n S0.1 z = z := rt_of_root hz (hS z hz).1
      have hw' : rt n S0.1 w = w := rt_of_root hw (hS w hw).1
      simp only [runOps, List.foldl_nil, hz', hw']
      constructor
      · rintro rfl; exact Relation.EqvGen.refl _
      · intro h
        have : ∀ a b, Relation.EqvGen (united []) a b → a = b := by
          intro a b h
          induction h with
          | rel _ _ h => simp [united] at h
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact this _ _ h
    | append_singleton ops op ih =>
      have hops' : ∀ o ∈ ops, OpOK n o := fun o ho => hops o (List.mem_append_left _ ho)
      have hop : OpOK n op := hops op (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨D, I⟩ := (run_spec ops _ _ _ (inv_single hS) hops').1
      have ih := ih hops'
      have hs := (step_spec I hop).2.2
      intro z hz w hw
      rw [runOps_snoc]
      have hs' := hs z hz w hw
      simp only [Prod.mk.eta] at hs'
      rw [hs']
      cases op with
      | find x =>
        have hu : united (ops ++ [Op.find x]) = united ops := by
          funext u v; simp [united]
        rw [hu, ← ih z hz w hw]
        constructor
        · rintro (h | ⟨_, _, h, -⟩)
          · exact h
          · cases h
        · exact Or.inl
      | union x y =>
        obtain ⟨hx, hy⟩ : x < n ∧ y < n := hop
        have hu : united (ops ++ [Op.union x y]) =
            fun u v => united ops u v ∨ (u = x ∧ v = y) := by
          funext u v; simp [united]
        rw [hu, eqvGen_add_iff, ← ih z hz w hw, ← ih z hz x hx, ← ih z hz y hy, ← ih y hy w hw,
          ← ih x hx w hw]
        constructor
        · rintro (h | ⟨x', y', h, h' | h'⟩)
          · exact Or.inl h
          · cases h; exact Or.inr (Or.inl ⟨h'.1, h'.2.symm⟩)
          · cases h; exact Or.inr (Or.inr ⟨h'.1, h'.2.symm⟩)
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr ⟨x, y, rfl, Or.inl ⟨h.1, h.2.symm⟩⟩
          · exact Or.inr ⟨x, y, rfl, Or.inr ⟨h.1, h.2.symm⟩⟩
  · obtain ⟨⟨D, I⟩, h⟩ := run_spec ops _ _ _ (inv_single hS) hops
    have hL := Lam_le I
    rw [Phi_single hS, Lam_single hS] at h
    nlinarith

/-- `runOps_spec_of` from the singleton forest `init`. -/
theorem runOps_spec (ops : List Op) (hops : ∀ op ∈ ops, OpOK n op) :
    (∃ D, Inv n (runOps n init ops).1 (runOps n init ops).2 D) ∧
    (∀ z < n, ∀ w < n, rt n (runOps n init ops).1 z = rt n (runOps n init ops).1 w ↔
      Relation.EqvGen (united ops) z w) ∧
    totalCost n init ops ≤ (nF ops + 2 * n) * (G n + 1) :=
  runOps_spec_of single_init ops hops

/-- `totalCost` as a sum over the operations, each from the forest reached before it. -/
theorem totalCost_eq_sum : ∀ (S : (ℕ → ℕ) × (ℕ → ℕ)) (ops : List Op),
    totalCost n S ops = ∑ i ∈ range ops.length,
      opCost n (runOps n S (ops.take i)) (ops.getD i (.find 0))
  | _, [] => by simp [totalCost]
  | S, op :: ops => by
    rw [totalCost, totalCost_eq_sum (step n S op) ops, List.length_cons, sum_range_succ']
    simp [runOps, add_comm]

end Main

/-! ### The number of rank groups against the depth `s(n)` -/

lemma le_tw_of_iterLog : ∀ j k x : ℕ, iterLog j x ≤ tw k → x ≤ tw (k + j)
  | 0, k, x, h => by simpa using h
  | j + 1, k, x, h => by
    rw [iterLog_succ] at h
    have h1 : Nat.clog 2 (iterLog j x) ≤ tw k := le_trans (le_max_right _ _) h
    have h2 : iterLog j x ≤ tw (k + 1) := by
      simp only [tw]; exact (Nat.clog_le_iff_le_pow (by norm_num)).1 h1
    have := le_tw_of_iterLog j (k + 1) x h2
    rwa [show k + 1 + j = k + (j + 1) by omega] at this

/-- **`G(n) ≤ s(n)`**: the number of rank groups is at most the depth (26), hence
`≤ log* n + 1` (`depth_le_logStar_add_one`). -/
theorem G_le_depth (n : ℕ) : G n ≤ depth n := by
  have h := le_tw_of_iterLog (depth n) 1 n (by rw [iterLog_depth]; simp [tw])
  rw [show 1 + depth n = depth n + 1 by omega] at h
  simp only [tw] at h
  refine grp_le_of_le_tw ?_
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · simp [h0]
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega : n ≠ 0)
      (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
    omega

end ExactMinCut.Model.Programs.UFPC

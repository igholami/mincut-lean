import Mathlib
import ExactMinCut.Section08.StepProgram
import ExactMinCut.Section08.RunProgram

/-!
# Union–find (union by size) for the nested-partition process

Paper reference: §8.3 (the `K` nested partitions) and the running-time analysis, which needs
near-constant-time partition operations. This file replaces the quick-find labels of
`StepProgram.lean` (an `O(n)` merge) by **union by size without path compression**, where a find
climbs `O(log n)` parent pointers.

**Pure model.** A partition is a parent function `P`, sizes `S` stored at roots, and a ghost depth
`d`. `rt P d x = P^[d x] x` is the root. `Inv n P S d`: roots are fixed points of depth `0`,
other vertices are one deeper than their parent, `S r` is the size of `r`'s class, and every
vertex of depth `d` lies in a class of at least `2^d` vertices.
* `d_le_log`: every depth is at most `⌊log₂ n⌋`.
* `inv_union`, `rt_union`: attaching the smaller root under the larger preserves `Inv`; the new
  root of `x` is `a` if its old root was `b`, else unchanged.
* `union_rep`: on one memory block, uniting the roots of `u` and `v` represents the classes with
  the edge `u — v` added.

**Machine programs** (`Model/Machine.lean`):
* `findP_triple`: climbing from `x` puts its root in the register, at cost `14·d(x) + 9`.
* `unionP_triple`: union by size of two roots, cost `≤ 33`.
* `prep_triple`: both roots in one partition, cost `14(d(u)+d(v)) + 39`.

**Event steps.** `EncU` encodes a process state with one parent block and one size block per
partition (`UFRep`), plus the edge array and flags of `StepProgram`.
* `treeProgUF_triple`: an initial-tree insertion refines `step G K S (.tree e)`, cost
  `K (28 ⌊log₂ n⌋ + 82) + 27`.
* `occProgUF_triple`: an ordinary occurrence refines `step G K S (.occ e)`, cost
  `K (28 ⌊log₂ n⌋ + 54) + 74`.

**Event lists.** `initProgUF_triple`/`encU_init` (identity parents, sizes `1`, cleared flags
encode the empty state, cost `12m + 12Km + 28Kn + 57`) and `runAllUF_triple`: initialisation and
a whole event list of `q` events reach the encoding of `runEvents G K PState.empty evs`, at cost
`12m + 12Km + 28Kn + q (K (28 ⌊log₂ n⌋ + 82) + 100) + 71`, i.e. `O(qK log n + K(n+m))`.

The paper's near-linear bound would need path compression (inverse-Ackermann amortisation) or the
paper's own structure; this file proves the `O(log n)` worst-case find of union by size.
-/

namespace ExactMinCut.Section08.UnionFind

open Finset

/-! ### The pure model: parent pointers, sizes, and a ghost depth -/

/-- The root reached from `x` after `d x` parent steps. -/
def rt (P d : ℕ → ℕ) (x : ℕ) : ℕ := P^[d x] x

/-- The class of root `r`: the vertices below `n` whose root is `r`. -/
def cls (n : ℕ) (P d : ℕ → ℕ) (r : ℕ) : Finset ℕ := (range n).filter (fun y => rt P d y = r)

/-- The shape of a parent forest with ghost depth `d`: roots are fixed points of depth `0`, and
every other vertex is one deeper than its parent. -/
structure Shape (n : ℕ) (P d : ℕ → ℕ) : Prop where
  lt : ∀ x < n, P x < n
  root0 : ∀ x < n, P x = x → d x = 0
  step : ∀ x < n, P x ≠ x → d x = d (P x) + 1

/-- The union-by-size invariant: sizes are stored at roots, and every vertex at depth `d` lies in
a class of at least `2^d` vertices. -/
structure Inv (n : ℕ) (P S d : ℕ → ℕ) : Prop extends Shape n P d where
  size : ∀ r < n, P r = r → S r = (cls n P d r).card
  bound : ∀ x < n, 2 ^ d x ≤ (cls n P d (rt P d x)).card

variable {n : ℕ} {P S d : ℕ → ℕ}

lemma rt_of_root {x : ℕ} (hs : Shape n P d) (hx : x < n) (h : P x = x) : rt P d x = x := by
  simp [rt, hs.root0 x hx h]

lemma rt_par {x : ℕ} (hs : Shape n P d) (hx : x < n) (h : P x ≠ x) : rt P d x = rt P d (P x) := by
  unfold rt; rw [hs.step x hx h, Function.iterate_succ_apply]

lemma rt_spec (hs : Shape n P d) : ∀ x < n, rt P d x < n ∧ P (rt P d x) = rt P d x := by
  suffices h : ∀ k, ∀ x < n, d x = k → rt P d x < n ∧ P (rt P d x) = rt P d x from
    fun x hx => h _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx hk
    by_cases h : P x = x
    · rw [rt_of_root hs hx h]; exact ⟨hx, h⟩
    · rw [rt_par hs hx h]
      exact ih (d (P x)) (by rw [← hk, hs.step x hx h]; omega) (P x) (hs.lt x hx) rfl

lemma rt_lt (hs : Shape n P d) {x : ℕ} (hx : x < n) : rt P d x < n := (rt_spec hs x hx).1

lemma rt_root (hs : Shape n P d) {x : ℕ} (hx : x < n) : P (rt P d x) = rt P d x :=
  (rt_spec hs x hx).2

lemma rt_rt (hs : Shape n P d) {x : ℕ} (hx : x < n) : rt P d (rt P d x) = rt P d x :=
  rt_of_root hs (rt_lt hs hx) (rt_root hs hx)

lemma d_zero_iff (hs : Shape n P d) {x : ℕ} (hx : x < n) : d x = 0 ↔ P x = x := by
  constructor
  · intro h0; by_contra h; have := hs.step x hx h; omega
  · exact hs.root0 x hx

lemma cls_card_le (P d : ℕ → ℕ) (r : ℕ) : (cls n P d r).card ≤ n := by
  calc (cls n P d r).card ≤ (range n).card := card_filter_le _ _
    _ = n := card_range n

/-- **Logarithmic depth.** -/
lemma d_le_log (hI : Inv n P S d) {x : ℕ} (hx : x < n) : d x ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by norm_num) ((hI.bound x hx).trans (cls_card_le P d _))

/-! ### Congruence: only the values below `n` matter -/

lemma iterate_congr {P P' : ℕ → ℕ} (hs : Shape n P d) (hP : ∀ x < n, P x = P' x) :
    ∀ k, ∀ x < n, P^[k] x = P'^[k] x ∧ P^[k] x < n := by
  intro k
  induction k with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hP x hx]
    exact ih (P x) (hs.lt x hx)

lemma rt_congr {P P' : ℕ → ℕ} (hs : Shape n P d) (hP : ∀ x < n, P x = P' x) {x : ℕ}
    (hx : x < n) : rt P d x = rt P' d x :=
  (iterate_congr hs hP (d x) x hx).1

lemma cls_congr {P P' : ℕ → ℕ} (hs : Shape n P d) (hP : ∀ x < n, P x = P' x) (r : ℕ) :
    cls n P d r = cls n P' d r := by
  unfold cls
  refine filter_congr fun y hy => ?_
  rw [rt_congr hs hP (mem_range.1 hy)]

lemma shape_congr {P P' : ℕ → ℕ} (hs : Shape n P d) (hP : ∀ x < n, P x = P' x) :
    Shape n P' d where
  lt x hx := hP x hx ▸ hs.lt x hx
  root0 x hx h := hs.root0 x hx (by rw [hP x hx]; exact h)
  step x hx h := by rw [← hP x hx] at h ⊢; exact hs.step x hx h

lemma inv_congr {P P' S S' : ℕ → ℕ} (hI : Inv n P S d) (hP : ∀ x < n, P x = P' x)
    (hS : ∀ x < n, S x = S' x) : Inv n P' S' d where
  toShape := shape_congr hI.toShape hP
  size r hr h := by
    rw [← hS r hr, ← cls_congr hI.toShape hP]
    exact hI.size r hr (by rw [hP r hr]; exact h)
  bound x hx := by
    rw [← cls_congr hI.toShape hP, ← rt_congr hI.toShape hP hx]
    exact hI.bound x hx

/-! ### Union by size -/

section Union

variable {a b : ℕ}

/-- The new ghost depth after attaching root `b` under root `a`. -/
def dU (P d : ℕ → ℕ) (b : ℕ) (x : ℕ) : ℕ := if rt P d x = b then d x + 1 else d x

lemma shape_union (hs : Shape n P d) (ha : a < n) (hb : b < n) (hra : P a = a)
    (hrb : P b = b) (hab : a ≠ b) : Shape n (Function.update P b a) (dU P d b) where
  lt x hx := by
    by_cases h : x = b
    · subst h; simp [ha]
    · rw [Function.update_of_ne h]; exact hs.lt x hx
  root0 x hx h := by
    by_cases hxb : x = b
    · subst hxb; simp at h; exact absurd h hab
    · rw [Function.update_of_ne hxb] at h
      have hr : rt P d x = x := rt_of_root hs hx h
      simp [dU, hr, hxb, hs.root0 x hx h]
  step x hx h := by
    by_cases hxb : x = b
    · subst hxb
      have hdb : d x = 0 := hs.root0 x hx hrb
      have hrb' : rt P d x = x := rt_of_root hs hx hrb
      have hra' : rt P d a = a := rt_of_root hs ha hra
      simp only [Function.update_self, dU, hrb', hra', hdb, hs.root0 a ha hra]
      simp [hab]
    · rw [Function.update_of_ne hxb] at h ⊢
      simp only [dU]
      rw [rt_par hs hx h, hs.step x hx h]
      split_ifs <;> omega

/-- The new root of every vertex: `b`'s class now hangs under `a`. -/
lemma rt_union (hs : Shape n P d) (ha : a < n) (hb : b < n) (hra : P a = a)
    (hrb : P b = b) (hab : a ≠ b) :
    ∀ x < n, rt (Function.update P b a) (dU P d b) x =
      if rt P d x = b then a else rt P d x := by
  have hs' := shape_union hs ha hb hra hrb hab
  suffices h : ∀ k, ∀ x < n, d x = k → rt (Function.update P b a) (dU P d b) x =
      if rt P d x = b then a else rt P d x from fun x hx => h _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx hk
    by_cases h : P x = x
    · have hr : rt P d x = x := rt_of_root hs hx h
      by_cases hxb : x = b
      · subst hxb
        have hP' : Function.update P x a x ≠ x := by simp [hab]
        rw [rt_par hs' hx hP', Function.update_self, rt_of_root hs' ha (by simp [hab, hra]), hr]
        simp
      · have hP' : Function.update P b a x = x := by rw [Function.update_of_ne hxb]; exact h
        rw [rt_of_root hs' hx hP', hr]; simp [hxb]
    · have hxb : x ≠ b := fun hc => h (hc ▸ hrb)
      have hP' : Function.update P b a x ≠ x := by rw [Function.update_of_ne hxb]; exact h
      rw [rt_par hs' hx hP', Function.update_of_ne hxb, rt_par hs hx h]
      exact ih (d (P x)) (by rw [← hk, hs.step x hx h]; omega) (P x) (hs.lt x hx) rfl

lemma cls_disj (P d : ℕ → ℕ) (hab : a ≠ b) : Disjoint (cls n P d a) (cls n P d b) := by
  rw [Finset.disjoint_left]
  intro y hya hyb
  simp only [cls, mem_filter] at hya hyb
  exact hab (hya.2.symm.trans hyb.2)

lemma size_sum_le (hI : Inv n P S d) (ha : a < n) (hb : b < n) (hra : P a = a)
    (hrb : P b = b) (hab : a ≠ b) : S a + S b ≤ n := by
  rw [hI.size a ha hra, hI.size b hb hrb, ← card_union_of_disjoint (cls_disj P d hab)]
  calc (cls n P d a ∪ cls n P d b).card ≤ (range n).card :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    _ = n := card_range n

/-- **Union by size preserves the invariant.** -/
theorem inv_union (hI : Inv n P S d) (ha : a < n) (hb : b < n) (hra : P a = a)
    (hrb : P b = b) (hab : a ≠ b) (hsz : S b ≤ S a) :
    Inv n (Function.update P b a) (Function.update S a (S a + S b)) (dU P d b) := by
  have hs := hI.toShape
  have hs' := shape_union hs ha hb hra hrb hab
  have hR := rt_union hs ha hb hra hrb hab
  -- new classes
  have hclsA : cls n (Function.update P b a) (dU P d b) a = cls n P d a ∪ cls n P d b := by
    ext y
    simp only [cls, mem_filter, mem_union]
    constructor
    · rintro ⟨hy, h⟩
      rw [hR y (mem_range.1 hy)] at h
      split_ifs at h with h1
      · exact Or.inr ⟨hy, h1⟩
      · exact Or.inl ⟨hy, h⟩
    · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
      · refine ⟨hy, ?_⟩; rw [hR y (mem_range.1 hy), h]; simp [hab]
      · refine ⟨hy, ?_⟩; rw [hR y (mem_range.1 hy), h]; simp
  have hclsR : ∀ r, r ≠ a → r ≠ b →
      cls n (Function.update P b a) (dU P d b) r = cls n P d r := by
    intro r hra' hrb'
    ext y
    simp only [cls, mem_filter]
    refine and_congr_right fun hy => ?_
    rw [hR y (mem_range.1 hy)]
    split_ifs with h1
    · exact ⟨fun h => absurd h.symm hra', fun h => absurd (h.symm.trans h1) hrb'⟩
    · rfl
  refine ⟨hs', ?_, ?_⟩
  · intro r hr hroot
    have hrb' : r ≠ b := by rintro rfl; simp [hab] at hroot
    have hroot' : P r = r := by rwa [Function.update_of_ne hrb'] at hroot
    by_cases hra' : r = a
    · subst hra'
      rw [hclsA, card_union_of_disjoint (cls_disj P d hab), Function.update_self,
        ← hI.size r hr hroot', ← hI.size b hb hrb]
    · rw [Function.update_of_ne hra', hclsR r hra' hrb']
      exact hI.size r hr hroot'
  · intro x hx
    rw [hR x hx]
    by_cases h1 : rt P d x = b
    · rw [ite_eq_left h1, hclsA, card_union_of_disjoint (cls_disj P d hab)]
      simp only [dU, ite_eq_left h1, pow_succ]
      have h2 := hI.bound x hx
      rw [h1, ← hI.size b hb hrb] at h2
      rw [← hI.size a ha hra, ← hI.size b hb hrb]
      omega
    · rw [ite_eq_right h1]
      simp only [dU, ite_eq_right h1]
      by_cases h2 : rt P d x = a
      · rw [h2, hclsA, card_union_of_disjoint (cls_disj P d hab)]
        have h3 := hI.bound x hx
        rw [h2] at h3
        omega
      · rw [hclsR _ h2 h1]
        exact hI.bound x hx

/-- After the union, two vertices share a root exactly when they did, or one was in `a`'s class
and the other in `b`'s. -/
lemma rt_union_iff (hs : Shape n P d) (ha : a < n) (hb : b < n) (hra : P a = a)
    (hrb : P b = b) (hab : a ≠ b) {x y : ℕ} (hx : x < n) (hy : y < n) :
    rt (Function.update P b a) (dU P d b) x = rt (Function.update P b a) (dU P d b) y ↔
      (if rt P d x = b then a else rt P d x) = (if rt P d y = b then a else rt P d y) := by
  rw [rt_union hs ha hb hra hrb hab x hx, rt_union hs ha hb hra hrb hab y hy]

end Union

/-! ### Machine programs: find -/

section Find

open ExactMinCut.Model

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The parent function of a block of memory with base `B`. -/
def pf (M : ℕ → ℕ) (B : ℕ) : ℕ → ℕ := fun y => M (B + y)

/-- `[parent(x) ≠ x]` for `x` in register `r`, the block base in register `2`. -/
def findGuard (r : ℕ) : Expr :=
  .bin .sub (.const 1) (.bin .eq (.load (.bin .add (.reg 2) (.reg r))) (.reg r))

/-- **Find** (no path compression): climb from register `r` to the root. -/
def findP (r : ℕ) : Stmt := .loop (findGuard r) (.assign r (.load (.bin .add (.reg 2) (.reg r))))

lemma findGuard_eval (st0 : State) {r Bp y : ℕ} (hr : r ≠ 2) (hw : 1 < 2 ^ w)
    (h2 : st0.regs 2 = Bp) (hy : Bp + y < 2 ^ w) :
    (findGuard r).eval w { st0 with regs := Function.update st0.regs r y } =
      some (if pf st0.mem Bp y = y then 0 else 1) := by
  have h2' : Function.update st0.regs r y 2 = Bp := by
    rw [Function.update_of_ne (Ne.symm hr)]; exact h2
  by_cases hc : st0.mem (Bp + y) = y
  · simp [findGuard, Expr.eval, BinOp.eval, h2', hy, hw, hc, pf]
  · simp [findGuard, Expr.eval, BinOp.eval, h2', hy, hw, hc, pf]

/-- **Find is correct and logarithmic.** From any state with register `r` holding `x`, `findP r`
puts the root of `x` in register `r` and changes nothing else, at cost `14·depth(x) + 9`. -/
theorem findP_triple (st0 : State) {n r Bp x : ℕ} {d : ℕ → ℕ} (hr : r ≠ 2) (hw : 1 < 2 ^ w)
    (h2 : st0.regs 2 = Bp) (hx : x < n) (hfit : Bp + n ≤ 2 ^ w)
    (hs : Shape n (pf st0.mem Bp) d) :
    Triple w p ω (· = { st0 with regs := Function.update st0.regs r x }) (findP r)
      (fun o st => o = .normal ∧
        st = { st0 with regs := Function.update st0.regs r (rt (pf st0.mem Bp) d x) })
      (d x * 14 + 9) := by
  set Pf := pf st0.mem Bp
  let I : ℕ → State → Prop := fun k st => ∃ y, y < n ∧ d y = k ∧ rt Pf d y = rt Pf d x ∧
    st = { st0 with regs := Function.update st0.regs r y }
  have hgo : ∀ k st, I (k + 1) st → ∃ v, (findGuard r).eval w st = some v ∧ v ≠ 0 := by
    rintro k st ⟨y, hy, hd, -, rfl⟩
    have hP : Pf y ≠ y := fun h => by have := hs.root0 y hy h; omega
    exact ⟨1, by rw [findGuard_eval st0 hr hw h2 (by omega)]; simp [Pf] at hP; simp [hP],
      one_ne_zero⟩
  have hstop : ∀ st, I 0 st → (findGuard r).eval w st = some 0 := by
    rintro st ⟨y, hy, hd, -, rfl⟩
    have hP : Pf y = y := (d_zero_iff hs hy).1 hd
    rw [findGuard_eval st0 hr hw h2 (by omega)]; simp [Pf] at hP; simp [hP]
  have hbody : ∀ k, Triple w p ω (I (k + 1)) (.assign r (.load (.bin .add (.reg 2) (.reg r))))
      (fun o st => o = .normal ∧ I k st) 5 := by
    intro k
    refine triple_conseq (triple_assign _ _ _) ?_ (fun _ _ h => h) (by simp [Expr.size])
    rintro st ⟨y, hy, hd, hrt, rfl⟩
    have hP : Pf y ≠ y := fun h => by have := hs.root0 y hy h; omega
    have h2' : Function.update st0.regs r y 2 = Bp := by
      rw [Function.update_of_ne (Ne.symm hr)]; exact h2
    have hyw : Bp + y < 2 ^ w := by omega
    refine ⟨Pf y, by simp [Expr.eval, BinOp.eval, h2', hyw, Pf, pf], rfl, Pf y, hs.lt y hy,
      ?_, ?_, ?_⟩
    · have := hs.step y hy hP; omega
    · rw [← hrt, rt_par hs hy hP]
    · simp [Function.update_idem]
  have h := triple_loop (I := I) hgo hstop hbody (d x)
  refine triple_conseq h (fun st hst => ⟨x, hx, rfl, rfl, hst⟩) (fun o st ⟨ho, y, hy, hd, hrt, hst⟩ =>
    ⟨ho, ?_⟩) ?_
  · have hP : Pf y = y := (d_zero_iff hs hy).1 hd
    rw [hst, ← hrt, rt_of_root hs hy hP]
  · simp [findGuard, Expr.size]

end Find

/-! ### Exact-state helpers -/

section Exact

open ExactMinCut.Model

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem E_assign {st : State} {r : ℕ} {e : Expr} {v : ℕ} (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.assign r e)
      (fun o st' => o = .normal ∧ st' = { st with regs := Function.update st.regs r v })
      (e.size + 1) :=
  triple_conseq (triple_assign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem E_store {st : State} {a e : Expr} {x v : ℕ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.store a e)
      (fun o st' => o = .normal ∧
        st' = { st with mem := Function.update st.mem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_store a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem E_condT {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B v : ℕ}
    (he : e.eval w st = some v) (hv : v ≠ 0) (hs : Triple w p ω (· = st) s Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have ht : Triple w p ω (fun x => x = st ∧ e.eval w x = some 0) t Q 0 := by
    rintro x ⟨rfl, h0⟩; rw [he] at h0; exact absurd (Option.some_injective _ h0) hv
  have := triple_cond (Q := Q) (triple_conseq hs (fun x hx => hx.1) (fun _ _ h => h) le_rfl) ht
    (fun x hx => ⟨v, hx ▸ he⟩)
  simpa using this

theorem E_condF {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (he : e.eval w st = some 0) (ht : Triple w p ω (· = st) t Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have hs : Triple w p ω (fun x => x = st ∧ ∃ v, e.eval w x = some v ∧ v ≠ 0) s Q 0 := by
    rintro x ⟨rfl, v, hv, hv0⟩; rw [he] at hv; exact absurd (Option.some_injective _ hv).symm hv0
  have := triple_cond (Q := Q) hs (triple_conseq ht (fun x hx => hx.1) (fun _ _ h => h) le_rfl)
    (fun x hx => ⟨0, hx ▸ he⟩)
  simpa using this

end Exact

/-! ### Machine programs: union by size -/

section Union

open ExactMinCut.Model

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The size of the root in register `r` (size block base in register `3`). -/
def szL (r : ℕ) : Expr := .load (.bin .add (.reg 3) (.reg r))

/-- Attach the root in register `b` under the root in register `a` and add the sizes. -/
def attach (b a : ℕ) : Stmt :=
  .seq (.store (.bin .add (.reg 2) (.reg b)) (.reg a))
    (.store (.bin .add (.reg 3) (.reg a)) (.bin .add (szL a) (szL b)))

/-- **Union by size** of the roots in registers `5` and `6`. -/
def unionP : Stmt :=
  .cond (.bin .eq (.reg 5) (.reg 6)) .nop
    (.cond (.bin .lt (szL 5) (szL 6)) (attach 5 6) (attach 6 5))

/-- Memory after attaching root `b` under root `a`. -/
def attachMem (M : ℕ → ℕ) (Bp Bz b a : ℕ) : ℕ → ℕ :=
  Function.update (Function.update M (Bp + b) a) (Bz + a) (M (Bz + a) + M (Bz + b))

/-- Memory after the union of roots `ra`, `rb`. -/
def unionMem (M : ℕ → ℕ) (Bp Bz ra rb : ℕ) : ℕ → ℕ :=
  if ra = rb then M else if M (Bz + ra) < M (Bz + rb) then attachMem M Bp Bz ra rb
  else attachMem M Bp Bz rb ra

theorem attach_triple (st0 : State) {Bp Bz b a rb ra : ℕ}
    (h2 : st0.regs 2 = Bp) (h3 : st0.regs 3 = Bz) (hrb : st0.regs b = rb) (hra : st0.regs a = ra)
    (hbn : Bp + rb < Bz) (han : Bp + ra < Bz) (hw1 : Bz + rb < 2 ^ w) (hw2 : Bz + ra < 2 ^ w)
    (hsw : st0.mem (Bz + ra) + st0.mem (Bz + rb) < 2 ^ w) :
    Triple w p ω (· = st0) (attach b a)
      (fun o st => o = .normal ∧ st.regs = st0.regs ∧ st.mem = attachMem st0.mem Bp Bz rb ra)
      19 := by
  have hpb : Bp + rb < 2 ^ w := by omega
  let st1 : State :=
    { st0 with mem := Function.update st0.mem (Bp + rb) ra, touched := st0.touch (Bp + rb) }
  have t1 : Triple w p ω (· = st0) (.store (.bin .add (.reg 2) (.reg b)) (.reg a))
      (fun o st => o = .normal ∧ st = st1) 5 :=
    E_store (by simp [Expr.eval, BinOp.eval, h2, hrb, hpb]) (by simp [Expr.eval, hra])
  have hm1 : st1.mem (Bz + ra) = st0.mem (Bz + ra) := by
    simp only [st1]; rw [Function.update_of_ne (by omega)]
  have hm2 : st1.mem (Bz + rb) = st0.mem (Bz + rb) := by
    simp only [st1]; rw [Function.update_of_ne (by omega)]
  have t2 : Triple w p ω (· = st1)
      (.store (.bin .add (.reg 3) (.reg a)) (.bin .add (szL a) (szL b)))
      (fun o st => o = .normal ∧ st.regs = st0.regs ∧ st.mem = attachMem st0.mem Bp Bz rb ra)
      13 := by
    refine triple_conseq (E_store (x := Bz + ra) (v := st0.mem (Bz + ra) + st0.mem (Bz + rb))
      (by simp [st1, Expr.eval, BinOp.eval, h3, hra, hw2])
      (by
        have e1 : (szL a).eval w st1 = some (st0.mem (Bz + ra)) := by
          rw [← hm1]; simp [szL, Expr.eval, BinOp.eval, st1, h3, hra, hw2]
        have e2 : (szL b).eval w st1 = some (st0.mem (Bz + rb)) := by
          rw [← hm2]; simp [szL, Expr.eval, BinOp.eval, st1, h3, hrb, hw1]
        simp [Expr.eval, e1, e2, BinOp.eval, hsw])) (fun _ h => h) ?_ (by simp [szL, Expr.size])
    rintro o st ⟨ho, rfl⟩
    exact ⟨ho, rfl, rfl⟩
  exact triple_conseq (triple_seq t1 t2) (fun _ h => h) (fun _ _ h => h) le_rfl

/-- **Union by size** on the machine. -/
theorem unionP_triple (st0 : State) {Bp Bz ra rb n : ℕ} (h2 : st0.regs 2 = Bp)
    (h3 : st0.regs 3 = Bz) (h5 : st0.regs 5 = ra) (h6 : st0.regs 6 = rb) (hra : ra < n)
    (hrb : rb < n) (hBpz : Bp + n ≤ Bz) (hfit : Bz + n < 2 ^ w)
    (hsw : ra ≠ rb → st0.mem (Bz + ra) + st0.mem (Bz + rb) ≤ n) :
    Triple w p ω (· = st0) unionP
      (fun o st => o = .normal ∧ st.regs = st0.regs ∧ st.mem = unionMem st0.mem Bp Bz ra rb)
      33 := by
  have hw1 : 1 < 2 ^ w := by omega
  by_cases heq : ra = rb
  · have he : (Expr.bin .eq (.reg 5) (.reg 6)).eval w st0 = some 1 := by
      simp [Expr.eval, BinOp.eval, h5, h6, heq, hw1]
    refine triple_conseq (E_condT he one_ne_zero
      (triple_conseq (triple_nop (fun o st => o = .normal ∧ st = st0)) (fun _ h => ⟨rfl, h⟩)
        (fun _ _ h => h) le_rfl)) (fun _ h => h) ?_ (by simp [Expr.size])
    rintro o st ⟨ho, rfl⟩
    exact ⟨ho, rfl, by simp [unionMem, heq]⟩
  · have hsw := hsw heq
    have he : (Expr.bin .eq (.reg 5) (.reg 6)).eval w st0 = some 0 := by
      simp [Expr.eval, BinOp.eval, h5, h6, heq, hw1.trans' (by norm_num : 0 < 1)]
    have e5 : (szL 5).eval w st0 = some (st0.mem (Bz + ra)) := by
      simp [szL, Expr.eval, BinOp.eval, h3, h5, show Bz + ra < 2 ^ w by omega]
    have e6 : (szL 6).eval w st0 = some (st0.mem (Bz + rb)) := by
      simp [szL, Expr.eval, BinOp.eval, h3, h6, show Bz + rb < 2 ^ w by omega]
    by_cases hlt : st0.mem (Bz + ra) < st0.mem (Bz + rb)
    · have hl : (Expr.bin .lt (szL 5) (szL 6)).eval w st0 = some 1 := by
        simp [Expr.eval, e5, e6, BinOp.eval, hlt, hw1]
      have t := attach_triple (w := w) (p := p) (ω := ω) st0 (b := 5) (a := 6)
        h2 h3 h5 h6 (by omega) (by omega) (by omega) (by omega) (by omega)
      refine triple_conseq (E_condF he (E_condT hl one_ne_zero t)) (fun _ h => h) ?_
        (by simp [Expr.size, szL])
      rintro o st ⟨ho, hr, hm⟩
      exact ⟨ho, hr, by simp [unionMem, heq, hlt, hm]⟩
    · have hl : (Expr.bin .lt (szL 5) (szL 6)).eval w st0 = some 0 := by
        simp [Expr.eval, e5, e6, BinOp.eval, hlt, hw1.trans' (by norm_num : 0 < 1)]
      have t := attach_triple (w := w) (p := p) (ω := ω) st0 (b := 6) (a := 5)
        h2 h3 h6 h5 (by omega) (by omega) (by omega) (by omega) (by omega)
      refine triple_conseq (E_condF he (E_condF hl t)) (fun _ h => h) ?_
        (by simp [Expr.size, szL])
      rintro o st ⟨ho, hr, hm⟩
      refine ⟨ho, hr, ?_⟩
      rw [hm]; simp only [unionMem, heq, hlt, ite_false]

/-! ### The union, at the level of one block of memory -/

lemma pf_attach_P {M : ℕ → ℕ} {Bp Bz n b a y : ℕ} (hBpz : Bp + n ≤ Bz) (hy : y < n) :
    pf (attachMem M Bp Bz b a) Bp y = Function.update (pf M Bp) b a y := by
  unfold pf attachMem
  rw [Function.update_of_ne (by omega : Bp + y ≠ Bz + a)]
  by_cases h : y = b
  · subst h; simp
  · rw [Function.update_of_ne (by omega : Bp + y ≠ Bp + b), Function.update_of_ne h]

lemma pf_attach_S {M : ℕ → ℕ} {Bp Bz n b a y : ℕ} (hBpz : Bp + n ≤ Bz) (hb : b < n) :
    pf (attachMem M Bp Bz b a) Bz y =
      Function.update (pf M Bz) a (pf M Bz a + pf M Bz b) y := by
  unfold pf attachMem
  by_cases h : y = a
  · subst h; simp
  · rw [Function.update_of_ne (by omega : Bz + y ≠ Bz + a), Function.update_of_ne h,
      Function.update_of_ne (by omega : Bz + y ≠ Bp + b)]

lemma attachMem_frame {M : ℕ → ℕ} {Bp Bz b a z : ℕ} (h1 : z ≠ Bp + b) (h2 : z ≠ Bz + a) :
    attachMem M Bp Bz b a z = M z := by
  unfold attachMem; rw [Function.update_of_ne h2, Function.update_of_ne h1]

/-- The union only writes inside the two blocks. -/
lemma unionMem_frame {M : ℕ → ℕ} {Bp Bz ra rb z : ℕ} (h1 : z ≠ Bp + ra) (h2 : z ≠ Bp + rb)
    (h3 : z ≠ Bz + ra) (h4 : z ≠ Bz + rb) : unionMem M Bp Bz ra rb z = M z := by
  unfold unionMem
  split_ifs
  · rfl
  · exact attachMem_frame h1 h4
  · exact attachMem_frame h2 h3

/-- **One union, on one block.** If the block represents the classes of `(P, d)` with the
union-by-size invariant, then after uniting the roots of `u` and `v` it represents the classes
with the edge `u — v` added, again with the invariant (for a new ghost depth). -/
theorem union_rep {M : ℕ → ℕ} {Bp Bz n u v : ℕ} {d : ℕ → ℕ}
    (hI : Inv n (pf M Bp) (pf M Bz) d) (hu : u < n) (hv : v < n) (hBpz : Bp + n ≤ Bz) :
    ∃ d', Inv n (pf (unionMem M Bp Bz (rt (pf M Bp) d u) (rt (pf M Bp) d v)) Bp)
        (pf (unionMem M Bp Bz (rt (pf M Bp) d u) (rt (pf M Bp) d v)) Bz) d' ∧
      ∀ x < n, ∀ y < n,
        (rt (pf (unionMem M Bp Bz (rt (pf M Bp) d u) (rt (pf M Bp) d v)) Bp) d' x =
            rt (pf (unionMem M Bp Bz (rt (pf M Bp) d u) (rt (pf M Bp) d v)) Bp) d' y ↔
          rt (pf M Bp) d x = rt (pf M Bp) d y ∨
            (rt (pf M Bp) d x = rt (pf M Bp) d u ∧ rt (pf M Bp) d v = rt (pf M Bp) d y) ∨
            (rt (pf M Bp) d x = rt (pf M Bp) d v ∧ rt (pf M Bp) d u = rt (pf M Bp) d y)) := by
  have hs := hI.toShape
  have hran : rt (pf M Bp) d u < n := rt_lt hs hu
  have hrbn : rt (pf M Bp) d v < n := rt_lt hs hv
  have hrra : pf M Bp (rt (pf M Bp) d u) = rt (pf M Bp) d u := rt_root hs hu
  have hrrb : pf M Bp (rt (pf M Bp) d v) = rt (pf M Bp) d v := rt_root hs hv
  generalize hra : rt (pf M Bp) d u = ra at *
  generalize hrb : rt (pf M Bp) d v = rb at *
  by_cases heq : ra = rb
  · have hM : unionMem M Bp Bz ra rb = M := by simp [unionMem, heq]
    rw [hM]
    refine ⟨d, hI, fun x _ y _ =>
      ⟨fun h => Or.inl h, fun h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩⟩
  · by_cases hlt : M (Bz + ra) < M (Bz + rb)
    · have hM : unionMem M Bp Bz ra rb = attachMem M Bp Bz ra rb := by
        simp [unionMem, heq, hlt]
      rw [hM]
      have hsz : pf M Bz ra ≤ pf M Bz rb := by simp only [pf]; omega
      have hI' := inv_union hI hrbn hran hrrb hrra (Ne.symm heq) hsz
      have hPc : ∀ y < n, Function.update (pf M Bp) ra rb y = pf (attachMem M Bp Bz ra rb) Bp y :=
        fun y hy => (pf_attach_P hBpz hy).symm
      have hSc : ∀ y < n, Function.update (pf M Bz) rb (pf M Bz rb + pf M Bz ra) y =
          pf (attachMem M Bp Bz ra rb) Bz y := fun y _ => (pf_attach_S hBpz hran).symm
      refine ⟨dU (pf M Bp) d ra, inv_congr hI' hPc hSc, fun x hx y hy => ?_⟩
      rw [← rt_congr hI'.toShape hPc hx, ← rt_congr hI'.toShape hPc hy,
        rt_union hs hrbn hran hrrb hrra (Ne.symm heq) x hx,
        rt_union hs hrbn hran hrrb hrra (Ne.symm heq) y hy]
      split_ifs <;> omega
    · have hM : unionMem M Bp Bz ra rb = attachMem M Bp Bz rb ra := by
        simp [unionMem, heq, hlt]
      rw [hM]
      have hsz : pf M Bz rb ≤ pf M Bz ra := by simp only [pf]; omega
      have hI' := inv_union hI hran hrbn hrra hrrb heq hsz
      have hPc : ∀ y < n, Function.update (pf M Bp) rb ra y = pf (attachMem M Bp Bz rb ra) Bp y :=
        fun y hy => (pf_attach_P hBpz hy).symm
      have hSc : ∀ y < n, Function.update (pf M Bz) ra (pf M Bz ra + pf M Bz rb) y =
          pf (attachMem M Bp Bz rb ra) Bz y := fun y _ => (pf_attach_S hBpz hrbn).symm
      refine ⟨dU (pf M Bp) d rb, inv_congr hI' hPc hSc, fun x hx y hy => ?_⟩
      rw [← rt_congr hI'.toShape hPc hx, ← rt_congr hI'.toShape hPc hy,
        rt_union hs hran hrbn hrra hrrb heq x hx, rt_union hs hran hrbn hrra hrrb heq y hy]
      split_ifs <;> omega

/-- The sizes of two distinct roots add up to at most `n`. -/
lemma union_size_le {M : ℕ → ℕ} {Bp Bz n u v : ℕ} {d : ℕ → ℕ}
    (hI : Inv n (pf M Bp) (pf M Bz) d) (hu : u < n) (hv : v < n) :
    rt (pf M Bp) d u ≠ rt (pf M Bp) d v →
      M (Bz + rt (pf M Bp) d u) + M (Bz + rt (pf M Bp) d v) ≤ n := fun h => by
  have := size_sum_le (a := rt (pf M Bp) d u) (b := rt (pf M Bp) d v) hI (rt_lt hI.toShape hu)
    (rt_lt hI.toShape hv) (rt_root hI.toShape hu) (rt_root hI.toShape hv) h
  simpa [pf] using this

end Union

/-! ### Locating both roots in one partition -/

section Prep

open ExactMinCut.Model

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `P + i·n`, the base of partition `i`'s parent block (`i` in register `17`). -/
def pbase : Expr := .bin .add (.reg 10) (.bin .mul (.reg 17) (.reg 0))

/-- `Z + i·n`, the base of partition `i`'s size block. -/
def zbase : Expr := .bin .add (.reg 9) (.bin .mul (.reg 17) (.reg 0))

/-- Set the block bases and find the roots of `u` (register `15`) and `v` (register `16`),
leaving them in registers `5` and `6`. -/
def prep : Stmt :=
  .seq (.assign 2 pbase) (.seq (.assign 3 zbase) (.seq (.assign 5 (.reg 15))
    (.seq (findP 5) (.seq (.assign 6 (.reg 16)) (findP 6)))))

theorem prep_triple (st0 : State) {n P Z j u v : ℕ} {d : ℕ → ℕ} (hw : 1 < 2 ^ w)
    (h0 : st0.regs 0 = n) (h9 : st0.regs 9 = Z) (h10 : st0.regs 10 = P) (h17 : st0.regs 17 = j)
    (h15 : st0.regs 15 = u) (h16 : st0.regs 16 = v) (hu : u < n) (hv : v < n)
    (hPZ : P + j * n + n ≤ Z) (hZw : Z + j * n + n < 2 ^ w)
    (hI : Inv n (pf st0.mem (P + j * n)) (pf st0.mem (Z + j * n)) d) :
    Triple w p ω (· = st0) prep
      (fun o st => o = .normal ∧ st.mem = st0.mem ∧ st.regs 2 = P + j * n ∧
        st.regs 3 = Z + j * n ∧ st.regs 5 = rt (pf st0.mem (P + j * n)) d u ∧
        st.regs 6 = rt (pf st0.mem (P + j * n)) d v ∧
        ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → st.regs r = st0.regs r)
      (d u * 14 + d v * 14 + 39) := by
  have hjn : j * n < 2 ^ w := by omega
  have hBp : P + j * n < 2 ^ w := by omega
  have hBz : Z + j * n < 2 ^ w := by omega
  let s1 : State := { st0 with regs := Function.update st0.regs 2 (P + j * n) }
  let s2 : State := { s1 with regs := Function.update s1.regs 3 (Z + j * n) }
  let ru := rt (pf st0.mem (P + j * n)) d u
  let rv := rt (pf st0.mem (P + j * n)) d v
  let s4 : State := { s2 with regs := Function.update s2.regs 5 ru }
  let s6 : State := { s4 with regs := Function.update s4.regs 6 rv }
  have t1 : Triple w p ω (· = st0) (.assign 2 pbase) (fun o st => o = .normal ∧ st = s1) 6 :=
    E_assign (by simp [pbase, Expr.eval, BinOp.eval, h10, h17, h0, hjn, hBp])
  have t2 : Triple w p ω (· = s1) (.assign 3 zbase) (fun o st => o = .normal ∧ st = s2) 6 :=
    E_assign (by simp [zbase, Expr.eval, BinOp.eval, s1, h9, h17, h0, hjn, hBz])
  have t3 : Triple w p ω (· = s2) (.assign 5 (.reg 15))
      (fun o st => o = .normal ∧ st = { s2 with regs := Function.update s2.regs 5 u }) 2 :=
    E_assign (by simp [Expr.eval, s2, s1, h15])
  have t4 : Triple w p ω (· = { s2 with regs := Function.update s2.regs 5 u }) (findP 5)
      (fun o st => o = .normal ∧ st = s4) (d u * 14 + 9) :=
    findP_triple s2 (by norm_num) hw (by simp [s2, s1]) hu (by omega) hI.toShape
  have t5 : Triple w p ω (· = s4) (.assign 6 (.reg 16))
      (fun o st => o = .normal ∧ st = { s4 with regs := Function.update s4.regs 6 v }) 2 :=
    E_assign (by simp [Expr.eval, s4, s2, s1, h16])
  have t6 : Triple w p ω (· = { s4 with regs := Function.update s4.regs 6 v }) (findP 6)
      (fun o st => o = .normal ∧ st = s6) (d v * 14 + 9) :=
    findP_triple s4 (by norm_num) hw (by simp [s4, s2, s1]) hv (by omega) hI.toShape
  refine triple_conseq (triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4
    (triple_seq t5 t6))))) (fun _ h => h) ?_ (by omega)
  rintro o st ⟨ho, rfl⟩
  refine ⟨ho, rfl, by simp [s6, s4, s2, s1], by simp [s6, s4, s2, s1],
    by simp [s6, s4, s2, s1, ru], by simp [s6, rv], fun r h2 h3 h5 h6 => ?_⟩
  simp [s6, s4, s2, s1, h2, h3, h5, h6]

end Prep

/-! ### Encoding the process state with union–find blocks -/

section Rep

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08
  ExactMinCut.Section08.StepProgram

variable {n m : ℕ}

/-- Partition `i < K` is a union–find forest: parent block at `P + i·n`, size block at `Z + i·n`,
with the union-by-size invariant for some ghost depth, whose classes are those of `J i`. -/
def UFRep (K P Z : ℕ) (J : ℕ → Fin n → Fin n → Prop) (M : ℕ → ℕ) : Prop :=
  ∀ i < K, ∃ d, Inv n (pf M (P + i * n)) (pf M (Z + i * n)) d ∧
    ∀ x y : Fin n, rt (pf M (P + i * n)) d x = rt (pf M (P + i * n)) d y ↔ J i x y

/-- The memory encodes the process state `st` (union–find partitions). -/
def EncU (G : Multigraph (Fin n) (Fin m)) (K P Z A T : ℕ) (st : PState (Fin m))
    (M : ℕ → ℕ) : Prop :=
  EdgesIn G M ∧ UFRep K P Z (joinedAt G st) M ∧ AccRep K A st.acc M ∧ TreeRep T st.tree M

/-- The layout: edge array, tree flags, forest flags, parent blocks, size blocks. -/
def LayoutU (w n m K P Z A T : ℕ) : Prop :=
  2 * m ≤ T ∧ T + m ≤ A ∧ A + K * m ≤ P ∧ P + K * n ≤ Z ∧ Z + K * n + n < 2 ^ w ∧ K < 2 ^ w

/-- The parameter registers. -/
def RegsU (n m K P Z A T e : ℕ) (regs : ℕ → ℕ) : Prop :=
  regs 0 = n ∧ regs 1 = m ∧ regs 9 = Z ∧ regs 10 = P ∧ regs 11 = K ∧ regs 12 = A ∧
    regs 13 = T ∧ regs 14 = e

/-- Non-scratch registers. -/
def KeepU (r : ℕ) : Prop :=
  r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18

lemma blk_end {j K n : ℕ} (hj : j < K) : j * n + n ≤ K * n := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at this; omega

/-- **One union in partition `j`.** Uniting the roots of `u` and `v` in block `j` turns a
representation of `J` into one of `J'`, where `J'` adds the edge `u — v` to partition `j`, and
leaves every address below `P` unchanged. -/
theorem union_step_rep {K P Z j : ℕ} {J J' : ℕ → Fin n → Fin n → Prop} {M : ℕ → ℕ}
    (hPZ : P + K * n ≤ Z) (hj : j < K) (hrep : UFRep K P Z J M) (u v : Fin n) {d : ℕ → ℕ}
    (hd : Inv n (pf M (P + j * n)) (pf M (Z + j * n)) d)
    (hdJ : ∀ x y : Fin n, rt (pf M (P + j * n)) d x = rt (pf M (P + j * n)) d y ↔ J j x y)
    (hJ' : ∀ i, i ≠ j → J' i = J i)
    (hJj : ∀ x y, J' j x y ↔ J j x y ∨ (J j x u ∧ J j v y) ∨ (J j x v ∧ J j u y)) :
    UFRep K P Z J'
        (unionMem M (P + j * n) (Z + j * n) (rt (pf M (P + j * n)) d u)
          (rt (pf M (P + j * n)) d v)) ∧
      ∀ z < P, unionMem M (P + j * n) (Z + j * n) (rt (pf M (P + j * n)) d u)
          (rt (pf M (P + j * n)) d v) z = M z := by
  have hjK := blk_end (n := n) hj
  have hs := hd.toShape
  have hran : rt (pf M (P + j * n)) d u < n := rt_lt hs u.2
  have hrbn : rt (pf M (P + j * n)) d v < n := rt_lt hs v.2
  set ra := rt (pf M (P + j * n)) d u
  set rb := rt (pf M (P + j * n)) d v
  refine ⟨fun i hi => ?_, fun z hz => unionMem_frame (by omega) (by omega) (by omega) (by omega)⟩
  have hiK := blk_end (n := n) hi
  by_cases hij : i = j
  · subst hij
    obtain ⟨d', hI', hiff⟩ := union_rep hd u.2 v.2 (by omega)
    refine ⟨d', hI', fun x y => ?_⟩
    rw [hiff x x.2 y y.2, hJj, ← hdJ, ← hdJ, ← hdJ, ← hdJ, ← hdJ]
  · obtain ⟨di, hIi, hiffi⟩ := hrep i hi
    have hne : ∀ y < n, ∀ a < n, P + i * n + y ≠ P + j * n + a ∧ P + i * n + y ≠ Z + j * n + a ∧
        Z + i * n + y ≠ P + j * n + a ∧ Z + i * n + y ≠ Z + j * n + a := by
      intro y hy a ha
      have hb : i * n + y ≠ j * n + a := fun h => hij ((blk_eq_iff hy ha).1 h).1
      refine ⟨fun h => hb (by omega), by omega, by omega, fun h => hb (by omega)⟩
    have hPc : ∀ y < n, pf M (P + i * n) y =
        pf (unionMem M (P + j * n) (Z + j * n) ra rb) (P + i * n) y := by
      intro y hy
      obtain ⟨h1, h2, -, -⟩ := hne y hy ra hran
      obtain ⟨h3, h4, -, -⟩ := hne y hy rb hrbn
      exact (unionMem_frame h1 h3 h2 h4).symm
    have hSc : ∀ y < n, pf M (Z + i * n) y =
        pf (unionMem M (P + j * n) (Z + j * n) ra rb) (Z + i * n) y := by
      intro y hy
      obtain ⟨-, -, h1, h2⟩ := hne y hy ra hran
      obtain ⟨-, -, h3, h4⟩ := hne y hy rb hrbn
      exact (unionMem_frame h1 h3 h2 h4).symm
    refine ⟨di, inv_congr hIi hPc hSc, fun x y => ?_⟩
    rw [← rt_congr hIi.toShape hPc x.2, ← rt_congr hIi.toShape hPc y.2, hiffi, hJ' i hij]

/-- Joining with an extra edge, in the form of `union_step_rep`. -/
lemma joinedAt_insert (G : Multigraph (Fin n) (Fin m)) (F F' : Finset (Fin m)) (e : Fin m)
    (hF : F' = insert e F) (x y : Fin n) :
    G.Joined F' x y ↔ G.Joined F x y ∨ (G.Joined F x (G.ends e).1 ∧ G.Joined F (G.ends e).2 y) ∨
      (G.Joined F x (G.ends e).2 ∧ G.Joined F (G.ends e).1 y) := by
  subst hF; exact joined_insert_iff

end Rep

/-! ### Initial-tree insertion -/

section Tree

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08
  ExactMinCut.Section08.StepProgram

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-- `i := i + 1`. -/
def incr : Stmt := .assign 17 (.bin .add (.reg 17) (.const 1))

/-- One partition of a tree insertion: find both roots, unite them, advance. -/
def treeBodyUF : Stmt := .seq prep (.seq unionP incr)

/-- `while i < K: treeBodyUF`. -/
def treeLoopUF : Stmt := .loop (.bin .lt (.reg 17) (.reg 11)) treeBodyUF

/-- **Initial-tree insertion** of the edge in register `14` (union–find version). -/
def treeProgUF : Stmt :=
  .seq (.store (.bin .add (.reg 13) (.reg 14)) (.const 1))
    (.seq (.assign 15 loadU) (.seq (.assign 16 loadV) (.seq (.assign 17 (.const 0)) treeLoopUF)))

/-- The state after a tree insertion. -/
def treeSt (S : PState (Fin m)) (e : Fin m) : PState (Fin m) :=
  { S with tree := insert e S.tree }

lemma step_tree_eq (G : Multigraph (Fin n) (Fin m)) (K : ℕ) (S : PState (Fin m)) (e : Fin m) :
    step G K S (.tree e) = treeSt S e := rfl

variable (G : Multigraph (Fin n) (Fin m)) (K P Z A T : ℕ) (R : ℕ → ℕ) (S : PState (Fin m))
  (e : Fin m)

/-- Invariant of the tree loop with `k` partitions remaining. -/
def TInvU (k : ℕ) (st : State) : Prop :=
  k ≤ K ∧ st.regs 17 = K - k ∧
    (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 17 → st.regs r = R r) ∧
    EdgesIn G st.mem ∧ AccRep K A S.acc st.mem ∧ TreeRep T (insert e S.tree) st.mem ∧
    UFRep K P Z (fun i => if i < K - k then joinedAt G (treeSt S e) i else joinedAt G S i) st.mem

variable {G K P Z A T R S e}

/-- Low memory (below the parent blocks) carries the edge array and the flags unchanged. -/
lemma low_reps {M M' : ℕ → ℕ} {acc : ℕ → Finset (Fin m)} {tr : Finset (Fin m)}
    (hL : LayoutU w n m K P Z A T) (hlow : ∀ z < P, M' z = M z) (hE : EdgesIn G M)
    (hA : AccRep K A acc M) (hT : TreeRep T tr M) :
    EdgesIn G M' ∧ AccRep K A acc M' ∧ TreeRep T tr M' := by
  obtain ⟨hTm, hTA, hAP, -, -, -⟩ := hL
  refine ⟨fun f => ?_, fun i hi f => ?_, fun f => ?_⟩
  · have hf := f.2
    rw [hlow _ (by omega), hlow _ (by omega)]; exact hE f
  · have hf := f.2
    have := blk_lt (m := m) hi hf
    rw [hlow _ (by omega)]; exact hA i hi f
  · have hf := f.2
    rw [hlow _ (by omega)]; exact hT f

theorem treeBodyUF_triple (hw : 1 < 2 ^ w) (hL : LayoutU w n m K P Z A T) (hR0 : R 0 = n)
    (hR9 : R 9 = Z) (hR10 : R 10 = P) (hR15 : R 15 = (G.ends e).1)
    (hR16 : R 16 = (G.ends e).2) (k : ℕ) :
    Triple w p ω (TInvU G K P Z A T R S e (k + 1)) treeBodyUF
      (fun o st => o = .normal ∧ TInvU G K P Z A T R S e k st)
      (28 * Nat.log 2 n + 78) := by
  intro st0 hI
  obtain ⟨hk, h17, hR, hE, hA, hT, hUF⟩ := hI
  have hL' := hL
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL
  set j := K - (k + 1) with hjdef
  have hjK : j < K := by omega
  have hjn := blk_end (n := n) hjK
  obtain ⟨d, hd, hdJ⟩ := hUF j hjK
  have hdJ' : ∀ x y : Fin n, rt (pf st0.mem (P + j * n)) d x = rt (pf st0.mem (P + j * n)) d y ↔
      joinedAt G S j x y := by
    intro x y; rw [hdJ]; simp
  have u2 := (G.ends e).1.2
  have v2 := (G.ends e).2.2
  have t1 := prep_triple (w := w) (p := p) (ω := ω) st0 (d := d) hw
    (by rw [hR 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hR0])
    (by rw [hR 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hR9])
    (by rw [hR 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hR10])
    h17
    (by rw [hR 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hR15])
    (by rw [hR 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hR16])
    u2 v2 (by omega) (by omega) hd
  set ra := rt (pf st0.mem (P + j * n)) d (G.ends e).1
  set rb := rt (pf st0.mem (P + j * n)) d (G.ends e).2
  have hran : ra < n := rt_lt hd.toShape u2
  have hrbn : rb < n := rt_lt hd.toShape v2
  obtain ⟨hUF', hlow⟩ := union_step_rep (J := fun i => if i < K - (k + 1) then
      joinedAt G (treeSt S e) i else joinedAt G S i)
    (J' := fun i => if i < K - k then joinedAt G (treeSt S e) i else joinedAt G S i)
    hPZ hjK hUF (G.ends e).1 (G.ends e).2 hd hdJ
    (fun i hij => by
      by_cases h1 : i < K - (k + 1)
      · have h2 : i < K - k := by omega
        simp [h1, h2]
      · have h2 : ¬ i < K - k := by omega
        simp [h1, h2])
    (fun x y => by
      have h1 : j < K - k := by omega
      have h2 : ¬ j < K - (k + 1) := by omega
      simp only [h1, h2, ite_true, ite_false]
      exact joinedAt_insert G _ _ e (by simp [treeSt, Finset.insert_union]) x y)
  have t23 : Triple w p ω (fun st => st.mem = st0.mem ∧ st.regs 2 = P + j * n ∧
        st.regs 3 = Z + j * n ∧ st.regs 5 = ra ∧ st.regs 6 = rb ∧
        ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → st.regs r = st0.regs r)
      (.seq unionP incr) (fun o st => o = .normal ∧ TInvU G K P Z A T R S e k st) 38 := by
    rintro st1 ⟨hm, h2, h3, h5, h6, hfr⟩
    have tu := unionP_triple (w := w) (p := p) (ω := ω) st1 h2 h3 h5 h6 hran hrbn (by omega)
      (by omega) (by rw [hm]; exact union_size_le hd u2 v2)
    have ti : Triple w p ω (fun st => st.regs = st1.regs ∧
        st.mem = unionMem st1.mem (P + j * n) (Z + j * n) ra rb) incr
        (fun o st => o = .normal ∧ TInvU G K P Z A T R S e k st) 4 := by
      refine triple_conseq (triple_assign _ _ _) ?_ (fun _ _ h => h) (by simp [Expr.size])
      rintro st ⟨hr, hm'⟩
      have h17' : st.regs 17 = j := by
        rw [hr, hfr 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h17]
      have hj1 : j + 1 < 2 ^ w := by omega
      refine ⟨j + 1, by simp [Expr.eval, BinOp.eval, h17', hj1, hw], ?_⟩
      rw [hm] at hm'
      obtain ⟨hE', hA', hT'⟩ := low_reps hL' (M := st0.mem) (M' := st.mem)
        (fun z hz => by rw [hm']; exact hlow z hz) hE hA hT
      refine ⟨rfl, by omega, by simp; omega, fun r h2 h3 h5 h6 h17r => ?_, hE', hA', hT', ?_⟩
      · simp [Function.update_of_ne h17r, hr, hfr r h2 h3 h5 h6, hR r h2 h3 h5 h6 h17r]
      · simpa [hm'] using hUF'
    exact triple_seq (triple_conseq tu (fun _ h => h) (fun _ _ h => h) le_rfl) ti st1 rfl
  refine (triple_cost_mono (triple_seq t1 t23) ?_) st0 rfl
  have h1 := d_le_log hd u2
  have h2 := d_le_log hd v2
  omega

theorem treeLoopUF_triple (hw : 1 < 2 ^ w) (hL : LayoutU w n m K P Z A T) (hR0 : R 0 = n)
    (hR9 : R 9 = Z) (hR10 : R 10 = P) (hR11 : R 11 = K) (hR15 : R 15 = (G.ends e).1)
    (hR16 : R 16 = (G.ends e).2) (k : ℕ) :
    Triple w p ω (TInvU G K P Z A T R S e k) treeLoopUF
      (fun o st => o = .normal ∧ TInvU G K P Z A T R S e 0 st)
      (k * (28 * Nat.log 2 n + 82) + 4) := by
  have h := triple_loop (I := TInvU G K P Z A T R S e) (e := .bin .lt (.reg 17) (.reg 11))
    (b := 28 * Nat.log 2 n + 78) (w := w) (p := p) (ω := ω) (body := treeBodyUF)
    (fun k st hI => by
      obtain ⟨hk, h17, hR, -⟩ := hI
      have h11 : st.regs 11 = K := by
        rw [hR 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hR11]
      refine ⟨1, ?_, one_ne_zero⟩
      have : K - (k + 1) < K := by omega
      simp [Expr.eval, BinOp.eval, h17, h11, this, hw])
    (fun st hI => by
      obtain ⟨hk, h17, hR, -⟩ := hI
      have h11 : st.regs 11 = K := by
        rw [hR 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hR11]
      simp [Expr.eval, BinOp.eval, h17, h11, hw.trans' (by norm_num : 0 < 1)])
    (treeBodyUF_triple hw hL hR0 hR9 hR10 hR15 hR16) k
  refine triple_conseq h (fun _ h => h) (fun _ _ h => h) (le_of_eq ?_)
  simp only [Expr.size]

/-- **Initial-tree insertion, union–find version.** From a state encoding `S`, `treeProgUF`
reaches a state encoding `step G K S (.tree e)`, preserving the non-scratch registers, at cost
`K · (28 ⌊log₂ n⌋ + 82) + 27`. -/
theorem treeProgUF_triple (st0 : State) (hw : 2 < 2 ^ w) (hL : LayoutU w n m K P Z A T)
    (hreg : RegsU n m K P Z A T e st0.regs) (henc : EncU G K P Z A T S st0.mem) :
    Triple w p ω (· = st0) treeProgUF
      (fun o st => o = .normal ∧ (∀ r, KeepU r → st.regs r = st0.regs r) ∧
        EncU G K P Z A T (step G K S (.tree e)) st.mem)
      (K * (28 * Nat.log 2 n + 82) + 27) := by
  obtain ⟨h0, h1, h9, h10, h11, h12, h13, h14⟩ := hreg
  obtain ⟨hE, hUF, hA, hT⟩ := henc
  have hL' := hL
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL
  have hw1 : 1 < 2 ^ w := by omega
  have he := e.2
  set u := (G.ends e).1
  set v := (G.ends e).2
  let M1 := Function.update st0.mem (T + e) 1
  have hM1 : ∀ x, x ≠ T + e → M1 x = st0.mem x := fun x hx => Function.update_of_ne hx _ _
  let st1 : State := { st0 with mem := M1, touched := st0.touch (T + e) }
  let st2 : State := { st1 with regs := Function.update st1.regs 15 u }
  let st3 : State := { st2 with regs := Function.update st2.regs 16 v }
  let st4 : State := { st3 with regs := Function.update st3.regs 17 0 }
  have hu1 : M1 (2 * e) = u := by rw [hM1 _ (by omega)]; exact (hE e).1
  have hv1 : M1 (2 * e + 1) = v := by rw [hM1 _ (by omega)]; exact (hE e).2
  have t1 : Triple w p ω (· = st0) (.store (.bin .add (.reg 13) (.reg 14)) (.const 1))
      (fun o st => o = .normal ∧ st = st1) 5 := by
    have : T + (e : ℕ) < 2 ^ w := by omega
    exact E_store (by simp [Expr.eval, BinOp.eval, h13, h14, this]) (by simp [Expr.eval, hw1])
  have t2 : Triple w p ω (· = st1) (.assign 15 loadU) (fun o st => o = .normal ∧ st = st2) 5 := by
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    exact E_assign (by simp [loadU, st1, Expr.eval, BinOp.eval, h14, hw, this, hu1])
  have t3 : Triple w p ω (· = st2) (.assign 16 loadV) (fun o st => o = .normal ∧ st = st3) 7 := by
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    have h' : 2 * (e : ℕ) + 1 < 2 ^ w := by omega
    exact E_assign (by simp [loadV, st2, st1, Expr.eval, BinOp.eval, h14, hw, hw1, this, h', hv1])
  have t4 : Triple w p ω (· = st3) (.assign 17 (.const 0))
      (fun o st => o = .normal ∧ TInvU G K P Z A T st4.regs S e K st) 2 := by
    refine triple_conseq (E_assign (v := 0) (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega]))
      (fun _ h => h) ?_ le_rfl
    rintro o st ⟨ho, rfl⟩
    refine ⟨ho, le_rfl, by simp, fun r _ _ _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro f
      have hf := f.2
      simp only [st3, st2, st1]
      rw [hM1 _ (by omega), hM1 _ (by omega)]
      exact hE f
    · intro i hi f
      have hf := f.2
      have := blk_lt (m := m) hi hf
      simp only [st3, st2, st1]
      rw [hM1 _ (by omega)]
      exact hA i hi f
    · intro f
      simp only [st3, st2, st1, M1, Function.update_apply, Finset.mem_insert]
      by_cases hfe : f = e
      · subst hfe; simp
      · have : T + (f : ℕ) ≠ T + e := by
          intro h; exact hfe (Fin.ext (by omega))
        rw [ite_eq_right (this), hT f]
        simp [hfe]
    · intro i hi
      obtain ⟨d, hI, hiff⟩ := hUF i hi
      have hiK := blk_end (n := n) hi
      have e1 : pf st4.mem (P + i * n) = pf st0.mem (P + i * n) :=
        funext fun y => by simp only [pf, st4, st3, st2, st1]; exact hM1 _ (by omega)
      have e2 : pf st4.mem (Z + i * n) = pf st0.mem (Z + i * n) :=
        funext fun y => by simp only [pf, st4, st3, st2, st1]; exact hM1 _ (by omega)
      refine ⟨d, by rw [e1, e2]; exact hI, fun x y => ?_⟩
      rw [e1, hiff]; simp
  have hR0 : st4.regs 0 = n := by simp [st4, st3, st2, st1, h0]
  have hR9 : st4.regs 9 = Z := by simp [st4, st3, st2, st1, h9]
  have hR10 : st4.regs 10 = P := by simp [st4, st3, st2, st1, h10]
  have hR11 : st4.regs 11 = K := by simp [st4, st3, st2, st1, h11]
  have hR15 : st4.regs 15 = u := by simp [st4, st3, st2]
  have hR16 : st4.regs 16 = v := by simp [st4, st3]
  have t5 := treeLoopUF_triple (p := p) (ω := ω) (S := S) hw1 hL' hR0 hR9 hR10 hR11 hR15 hR16 K
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4 t5)))
  refine triple_conseq hall (fun _ h => h) (fun o st h => ?_) (by omega)
  obtain ⟨ho, -, -, hr, hE', hA', hT', hUF'⟩ := h
  refine ⟨ho, fun r ⟨h2, h3, h5, h6, h15, h16, h17, _⟩ => ?_, hE', ?_, hA', hT'⟩
  · rw [hr r h2 h3 h5 h6 h17]
    simp [st4, st3, st2, st1, h15, h16, h17]
  · intro i hi
    obtain ⟨d, hI, hiff⟩ := hUF' i hi
    refine ⟨d, hI, fun x y => ?_⟩
    rw [hiff, step_tree_eq]
    simp [hi]

end Tree

/-! ### Ordinary occurrence -/

section Occ

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08
  ExactMinCut.Section08.StepProgram

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-- One partition of the scan: find both roots; if they agree advance, else stop. -/
def occBodyUF : Stmt :=
  .seq prep (.cond (.bin .eq (.reg 5) (.reg 6)) incr (.assign 18 (.const 0)))

/-- `go · [i < K]`. -/
def occGuard : Expr := .bin .mul (.reg 18) (.bin .lt (.reg 17) (.reg 11))

/-- The scan for the first partition separating the ends. -/
def occLoopUF : Stmt := .loop occGuard occBodyUF

/-- Accept at the scan's index (flag and union), or discard. -/
def occFinal : Stmt :=
  .cond (.bin .lt (.reg 17) (.reg 11)) (.seq (.store accAddr (.const 1)) unionP) .nop

/-- **Ordinary occurrence** of the edge in register `14` (union–find version). -/
def occProgUF : Stmt :=
  .seq (.assign 15 loadU) (.seq (.assign 16 loadV) (.seq (.assign 17 (.const 0))
    (.seq (.assign 18 (.const 1)) (.seq occLoopUF occFinal))))

/-- The number of scan iterations when the least separating index is `istar`. -/
def nIt (K istar : ℕ) : ℕ := if istar < K then istar + 1 else K

lemma nIt_le {K istar : ℕ} : nIt K istar ≤ K := by
  unfold nIt; split_ifs <;> omega

lemma nIt_zero {K istar : ℕ} (hK : istar ≤ K) (h : nIt K istar = 0) : istar = K ∧ K = 0 := by
  unfold nIt at h
  by_cases hc : istar < K
  · rw [ite_eq_left hc] at h; omega
  · rw [ite_eq_right hc] at h; omega

variable (G : Multigraph (Fin n) (Fin m)) (K P Z : ℕ) (R M : ℕ → ℕ) (S : PState (Fin m))
  (e : Fin m) (istar : ℕ)

/-- The state when the scan stops: either at `istar < K` with both roots and the block bases in
registers, or past the last partition. -/
def OFin (st : State) : Prop :=
  (istar < K ∧ st.regs 17 = istar ∧ st.regs 18 = 0 ∧ st.regs 2 = P + istar * n ∧
    st.regs 3 = Z + istar * n ∧
    ∃ d, Inv n (pf M (P + istar * n)) (pf M (Z + istar * n)) d ∧
      (∀ x y : Fin n, rt (pf M (P + istar * n)) d x = rt (pf M (P + istar * n)) d y ↔
        joinedAt G S istar x y) ∧
      st.regs 5 = rt (pf M (P + istar * n)) d (G.ends e).1 ∧
      st.regs 6 = rt (pf M (P + istar * n)) d (G.ends e).2) ∨
  (istar = K ∧ st.regs 17 = K ∧ st.regs 18 = 1)

/-- Invariant of the scan with `k` iterations remaining. -/
def OInv (k : ℕ) (st : State) : Prop :=
  st.mem = M ∧ (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧
    k ≤ nIt K istar ∧ (0 < k → st.regs 18 = 1 ∧ st.regs 17 + k = nIt K istar) ∧
    (k = 0 → OFin G K P Z M S e istar st)

variable {G K P Z R M S e istar}

theorem occBodyUF_triple {A T : ℕ} (hw : 1 < 2 ^ w) (hL : LayoutU w n m K P Z A T)
    (hR0 : R 0 = n) (hR9 : R 9 = Z) (hR10 : R 10 = P) (hR15 : R 15 = (G.ends e).1)
    (hR16 : R 16 = (G.ends e).2) (hUF : UFRep K P Z (joinedAt G S) M) (hK : istar ≤ K)
    (hbef : ∀ j < istar, joinedAt G S j (G.ends e).1 (G.ends e).2)
    (hst : istar < K → ¬ joinedAt G S istar (G.ends e).1 (G.ends e).2) (k : ℕ) :
    Triple w p ω (OInv G K P Z R M S e istar (k + 1)) occBodyUF
      (fun o st => o = .normal ∧ OInv G K P Z R M S e istar k st)
      (28 * Nat.log 2 n + 48) := by
  intro st0 hI
  obtain ⟨hm, hR, hkN, hpos, -⟩ := hI
  obtain ⟨h18, h17N⟩ := hpos (Nat.succ_pos k)
  obtain ⟨-, -, -, hPZ, hZw, hKw⟩ := hL
  set i := st0.regs 17 with hi
  have hiK : i < K ∧ i ≤ istar := by
    unfold nIt at h17N hkN; split_ifs at h17N hkN <;> omega
  have hjn := blk_end (n := n) hiK.1
  obtain ⟨d, hd, hdJ⟩ := hUF i hiK.1
  rw [← hm] at hd hdJ
  have u2 := (G.ends e).1.2
  have v2 := (G.ends e).2.2
  have Rfr : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 17 → r ≠ 18 → st0.regs r = R r := hR
  have t1 := prep_triple (w := w) (p := p) (ω := ω) st0 (d := d) hw
    (by rw [Rfr 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hR0])
    (by rw [Rfr 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hR9])
    (by rw [Rfr 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hR10])
    hi.symm
    (by rw [Rfr 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hR15])
    (by rw [Rfr 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hR16])
    u2 v2 (by omega) (by omega) hd
  set ra := rt (pf st0.mem (P + i * n)) d (G.ends e).1
  set rb := rt (pf st0.mem (P + i * n)) d (G.ends e).2
  have hjoin : ra = rb ↔ joinedAt G S i (G.ends e).1 (G.ends e).2 := hdJ _ _
  have t2 : Triple w p ω (fun st => st.mem = st0.mem ∧ st.regs 2 = P + i * n ∧
        st.regs 3 = Z + i * n ∧ st.regs 5 = ra ∧ st.regs 6 = rb ∧
        ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → st.regs r = st0.regs r)
      (.cond (.bin .eq (.reg 5) (.reg 6)) incr (.assign 18 (.const 0)))
      (fun o st => o = .normal ∧ OInv G K P Z R M S e istar k st) 8 := by
    rintro st1 ⟨hm1, h2, h3, h5, h6, hfr⟩
    have hfr' : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 17 → r ≠ 18 → st1.regs r = R r :=
      fun r a b c d' f g => by rw [hfr r a b c d', Rfr r a b c d' f g]
    by_cases hlt : i < istar
    · have hab : ra = rb := hjoin.2 (hbef i hlt)
      have he : (Expr.bin .eq (.reg 5) (.reg 6)).eval w st1 = some 1 := by
        simp [Expr.eval, BinOp.eval, h5, h6, hab, hw]
      have h17' : st1.regs 17 = i := by
        rw [hfr 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      have hj1 : i + 1 < 2 ^ w := by omega
      have ti : Triple w p ω (· = st1) incr
          (fun o st => o = .normal ∧ st = { st1 with regs := Function.update st1.regs 17 (i + 1) })
          4 := E_assign (by simp [Expr.eval, BinOp.eval, h17', hj1, hw])
      refine (triple_conseq (B' := 8) (E_condT he one_ne_zero ti) (fun _ h => h) ?_
        (by simp [Expr.size])) st1 rfl
      rintro o st ⟨ho, rfl⟩
      refine ⟨ho, by simp [hm1, hm], fun r a b c d' f g => by
          simp [Function.update_of_ne f, hfr' r a b c d' f g],
        by omega, fun _ => ⟨by simp [hfr 18 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), h18], by simp; omega⟩, fun hk0 => Or.inr ⟨?_, ?_, ?_⟩⟩
      · unfold nIt at h17N; split_ifs at h17N <;> omega
      · simp; unfold nIt at h17N; split_ifs at h17N <;> omega
      · simp [hfr 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h18]
    · have hieq : i = istar := by omega
      have hisK : istar < K := by omega
      have hab : ra ≠ rb := fun h => hst hisK (hieq ▸ hjoin.1 h)
      have he : (Expr.bin .eq (.reg 5) (.reg 6)).eval w st1 = some 0 := by
        simp [Expr.eval, BinOp.eval, h5, h6, hab, hw.trans' (by norm_num : 0 < 1)]
      have ti : Triple w p ω (· = st1) (.assign 18 (.const 0))
          (fun o st => o = .normal ∧ st = { st1 with regs := Function.update st1.regs 18 0 })
          2 := E_assign (by simp [Expr.eval, hw.trans' (by norm_num : 0 < 1)])
      have hk0 : k = 0 := by unfold nIt at h17N; rw [ite_eq_left hisK] at h17N; omega
      subst hk0
      refine (triple_conseq (B' := 8) (E_condF he ti) (fun _ h => h) ?_
        (by simp [Expr.size])) st1 rfl
      rintro o st ⟨ho, rfl⟩
      refine ⟨ho, by simp [hm1, hm], fun r a b c d' f g => by simp [g, hfr' r a b c d' f g],
        by omega, fun h => absurd h (lt_irrefl 0), fun _ => Or.inl ⟨hisK, ?_, by simp, ?_, ?_,
          d, by rw [← hm, ← hieq]; exact hd, fun x y => by rw [← hm, ← hieq]; exact hdJ x y,
          ?_, ?_⟩⟩
      · simp [hfr 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hieq
      · simp [h2, hieq]
      · simp [h3, hieq]
      · simp [h5, ra, hm, hieq]
      · simp [h6, rb, hm, hieq]
  refine (triple_cost_mono (triple_seq t1 t2) ?_) st0 rfl
  have h1 := d_le_log hd u2
  have h2 := d_le_log hd v2
  omega

theorem occLoopUF_triple {A T : ℕ} (hw : 1 < 2 ^ w) (hL : LayoutU w n m K P Z A T)
    (hR0 : R 0 = n) (hR9 : R 9 = Z) (hR10 : R 10 = P) (hR11 : R 11 = K)
    (hR15 : R 15 = (G.ends e).1) (hR16 : R 16 = (G.ends e).2)
    (hUF : UFRep K P Z (joinedAt G S) M) (hK : istar ≤ K)
    (hbef : ∀ j < istar, joinedAt G S j (G.ends e).1 (G.ends e).2)
    (hst : istar < K → ¬ joinedAt G S istar (G.ends e).1 (G.ends e).2) (k : ℕ) :
    Triple w p ω (OInv G K P Z R M S e istar k) occLoopUF
      (fun o st => o = .normal ∧ OInv G K P Z R M S e istar 0 st)
      (k * (28 * Nat.log 2 n + 54) + 6) := by
  have hKw := hL.2.2.2.2.2
  have h0w : (0 : ℕ) < 2 ^ w := by omega
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h := triple_loop (I := OInv G K P Z R M S e istar) (e := occGuard)
    (b := 28 * Nat.log 2 n + 48) (w := w) (p := p) (ω := ω) (body := occBodyUF)
    (fun k st hI => by
      obtain ⟨-, hR, hkN, hpos, -⟩ := hI
      obtain ⟨h18, h17⟩ := hpos (Nat.succ_pos k)
      have h11 : st.regs 11 = K := by
        rw [hR 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), hR11]
      have hiK : st.regs 17 < K := by
        have := nIt_le (K := K) (istar := istar); omega
      refine ⟨1, ?_, one_ne_zero⟩
      simp [occGuard, Expr.eval, BinOp.eval, h18, h11, hiK, hw])
    (fun st hI => by
      obtain ⟨-, hR, -, -, hfin⟩ := hI
      have h11 : st.regs 11 = K := by
        rw [hR 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), hR11]
      rcases hfin rfl with ⟨-, -, h18, -⟩ | ⟨-, h17, h18⟩
      · by_cases hc : st.regs 17 < K
        · simp [occGuard, Expr.eval, BinOp.eval, h18, h11, hc, hw0]
        · simp [occGuard, Expr.eval, BinOp.eval, h18, h11, hc, h0w]
      · simp [occGuard, Expr.eval, BinOp.eval, h18, h11, h17, h0w])
    (occBodyUF_triple hw hL hR0 hR9 hR10 hR15 hR16 hUF hK hbef hst) k
  refine triple_conseq h (fun _ h => h) (fun _ _ h => h) (le_of_eq ?_)
  simp only [occGuard, Expr.size]

/-- The accepted state. -/
def occSt (S : PState (Fin m)) (i : ℕ) (e : Fin m) : PState (Fin m) :=
  { S with acc := Function.update S.acc i (insert e (S.acc i)) }

theorem occFinal_triple {A T : ℕ} (hw : 1 < 2 ^ w) (hL : LayoutU w n m K P Z A T)
    (hR1 : R 1 = m) (hR11 : R 11 = K) (hR12 : R 12 = A) (hR14 : R 14 = e)
    (henc : EncU G K P Z A T S M) :
    Triple w p ω (OInv G K P Z R M S e istar 0) occFinal
      (fun o st => o = .normal ∧
        (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧
        EncU G K P Z A T (if istar < K then occSt S istar e else S) st.mem) 47 := by
  intro sA hI
  obtain ⟨hm, hfr, -, -, hfin⟩ := hI
  obtain ⟨hE, hUF, hA, hT⟩ := henc
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL
  have h11 : sA.regs 11 = K := by
    rw [hfr 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hR11]
  have he := e.2
  rcases hfin rfl with ⟨hlt, h17, h18, h2, h3, d, hd, hdJ, h5, h6⟩ | ⟨hKeq, h17, h18⟩
  · -- accept at `istar`
    rw [ite_eq_left hlt]
    have hg : (Expr.bin .lt (.reg 17) (.reg 11)).eval w sA = some 1 := by
      simp [Expr.eval, BinOp.eval, h17, h11, hlt, hw]
    have hacc : A + istar * m + e < P := by
      have := blk_lt (m := m) hlt he; omega
    let M1 := Function.update M (A + istar * m + e) 1
    have hM1 : ∀ x, x ≠ A + istar * m + e → M1 x = M x :=
      fun x hx => Function.update_of_ne hx _ _
    have ePf : ∀ B, P ≤ B → pf M1 B = pf M B :=
      fun B hB => funext fun y => by simp only [pf]; exact hM1 _ (by omega)
    let sB : State := { sA with mem := M1, touched := sA.touch (A + istar * m + e) }
    have tS : Triple w p ω (· = sA) (.store accAddr (.const 1))
        (fun o st => o = .normal ∧ st = sB) 9 := by
      have hm1 : istar * m < 2 ^ w := by omega
      have hm2 : A + istar * m < 2 ^ w := by omega
      have hm3 : A + istar * m + (e : ℕ) < 2 ^ w := by omega
      have r12 := hfr 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      have r1 := hfr 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      have r14 := hfr 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      refine triple_conseq (E_store (x := A + istar * m + e) (v := 1)
        (by simp [accAddr, Expr.eval, BinOp.eval, r12, r1, r14, h17, hR12, hR1, hR14, hm1, hm2,
          hm3])
        (by simp [Expr.eval, hw])) (fun _ h => h) ?_ (by simp [accAddr, Expr.size])
      rintro o st ⟨ho, rfl⟩
      exact ⟨ho, by simp [sB, M1, hm]⟩
    have hiK := blk_end (n := n) hlt
    have u2 := (G.ends e).1.2
    have v2 := (G.ends e).2.2
    set ra := rt (pf M (P + istar * n)) d (G.ends e).1
    set rb := rt (pf M (P + istar * n)) d (G.ends e).2
    have hran : ra < n := rt_lt hd.toShape u2
    have hrbn : rb < n := rt_lt hd.toShape v2
    have tU := unionP_triple (w := w) (p := p) (ω := ω) sB (n := n) (ra := ra) (rb := rb)
      (Bp := P + istar * n) (Bz := Z + istar * n)
      (by simp [sB, h2]) (by simp [sB, h3]) (by simp [sB, h5]) (by simp [sB, h6]) hran hrbn
      (by omega) (by omega)
      (fun hne => by
        have := union_size_le hd u2 v2 hne
        simp only [sB]
        rw [hM1 _ (by omega), hM1 _ (by omega)]
        exact this)
    -- the representation after the union
    have hUF1 : UFRep K P Z (joinedAt G S) M1 := by
      intro i hi
      have := blk_end (n := n) hi
      rw [ePf _ (by omega), ePf _ (by omega)]
      exact hUF i hi
    have hd1 : Inv n (pf M1 (P + istar * n)) (pf M1 (Z + istar * n)) d := by
      rw [ePf _ (by omega), ePf _ (by omega)]; exact hd
    have hdJ1 : ∀ x y : Fin n, rt (pf M1 (P + istar * n)) d x =
        rt (pf M1 (P + istar * n)) d y ↔ joinedAt G S istar x y := by
      rw [ePf _ (by omega)]; exact hdJ
    obtain ⟨hUF2, hlow⟩ := union_step_rep (J := joinedAt G S) (J' := joinedAt G (occSt S istar e))
      hPZ hlt hUF1 (G.ends e).1 (G.ends e).2 hd1 hdJ1
      (fun i hij => by
        funext x y
        simp [joinedAt, occSt, Function.update_of_ne hij])
      (fun x y => by
        simp only [joinedAt, occSt, Function.update_self]
        exact joinedAt_insert G _ _ e (by simp [Finset.union_insert]) x y)
    rw [ePf _ (by omega)] at hUF2 hlow
    have tA : Triple w p ω (· = sA) (.seq (.store accAddr (.const 1)) unionP)
        (fun o st => o = .normal ∧
          (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧
          EncU G K P Z A T (occSt S istar e) st.mem) 43 := by
      refine triple_conseq (triple_seq tS tU) (fun _ h => h) ?_ le_rfl
      rintro o st ⟨ho, hr, hmU⟩
      have hlowM : ∀ z < P, st.mem z = M1 z := fun z hz => by
        rw [hmU]; simp only [sB]; exact hlow z hz
      refine ⟨ho, fun r a b c d' f g => by rw [hr]; exact hfr r a b c d' f g, ?_, ?_, ?_, ?_⟩
      · intro f
        have hf := f.2
        rw [hlowM _ (by omega), hlowM _ (by omega), hM1 _ (by omega), hM1 _ (by omega)]
        exact hE f
      · rw [hmU]; exact hUF2
      · intro i hi f
        have hf := f.2
        have := blk_lt (m := m) hi hf
        rw [hlowM _ (by omega)]
        simp only [M1, Function.update_apply, occSt]
        by_cases hif : i = istar ∧ f = e
        · obtain ⟨rfl, rfl⟩ := hif
          simp
        · have hne : A + i * m + (f : ℕ) ≠ A + istar * m + e := by
            intro h
            have h' : i * m + (f : ℕ) = istar * m + e := by omega
            rw [blk_eq_iff hf he] at h'
            exact hif ⟨h'.1, Fin.ext h'.2⟩
          rw [ite_eq_right (hne), hA i hi f]
          by_cases hi' : i = istar
          · subst hi'
            have hfe : f ≠ e := fun h => hif ⟨rfl, h⟩
            simp [hfe]
          · simp [hi']
      · intro f
        have hf := f.2
        rw [hlowM _ (by omega), hM1 _ (by omega)]
        exact hT f
    exact (triple_conseq (E_condT hg one_ne_zero tA) (fun _ h => h) (fun _ _ h => h)
      (by simp [Expr.size])) sA rfl
  · -- discard
    have hnlt : ¬ istar < K := by omega
    rw [ite_eq_right hnlt]
    have hg : (Expr.bin .lt (.reg 17) (.reg 11)).eval w sA = some 0 := by
      simp [Expr.eval, BinOp.eval, h17, h11, hw.trans' (by norm_num : 0 < 1)]
    have tN : Triple w p ω (· = sA) .nop
        (fun o st => o = .normal ∧
          (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → r ≠ 6 → r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧
          EncU G K P Z A T S st.mem) 1 := by
      refine triple_conseq (triple_nop _) (fun st hs => ?_) (fun _ _ h => h) le_rfl
      subst hs
      exact ⟨rfl, hfr, by rw [hm]; exact ⟨hE, hUF, hA, hT⟩⟩
    exact (triple_conseq (E_condF hg tN) (fun _ h => h) (fun _ _ h => h)
      (by simp [Expr.size])) sA rfl

/-- **Ordinary occurrence, union–find version.** From a state encoding `S`, `occProgUF`
reaches a state encoding `step G K S (.occ e)`, preserving the non-scratch registers, at cost
`K · (28 ⌊log₂ n⌋ + 54) + 74`. -/
theorem occProgUF_triple {A T : ℕ} (st0 : State) (hw : 2 < 2 ^ w)
    (hL : LayoutU w n m K P Z A T) (hreg : RegsU n m K P Z A T e st0.regs)
    (henc : EncU G K P Z A T S st0.mem) :
    Triple w p ω (· = st0) occProgUF
      (fun o st => o = .normal ∧ (∀ r, KeepU r → st.regs r = st0.regs r) ∧
        EncU G K P Z A T (step G K S (.occ e)) st.mem)
      (K * (28 * Nat.log 2 n + 54) + 74) := by
  obtain ⟨h0, h1, h9, h10, h11, h12, h13, h14⟩ := hreg
  have henc' := henc
  obtain ⟨hE, hUF, hA, hT⟩ := henc
  have hL' := hL
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL
  have hw1 : 1 < 2 ^ w := by omega
  have he := e.2
  obtain ⟨istar, hK, hbef, hst, hstep⟩ := step_occ_spec G K S e
  set u := (G.ends e).1
  set v := (G.ends e).2
  let st1 : State := { st0 with regs := Function.update st0.regs 15 u }
  let st2 : State := { st1 with regs := Function.update st1.regs 16 v }
  let st3 : State := { st2 with regs := Function.update st2.regs 17 0 }
  let st4 : State := { st3 with regs := Function.update st3.regs 18 1 }
  have hu0 : st0.mem (2 * (e : ℕ)) = u := (hE e).1
  have hv0 : st0.mem (2 * (e : ℕ) + 1) = v := (hE e).2
  have t1 : Triple w p ω (· = st0) (.assign 15 loadU) (fun o st => o = .normal ∧ st = st1) 5 := by
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    exact E_assign (by simp [loadU, Expr.eval, BinOp.eval, h14, hw, this, hu0])
  have t2 : Triple w p ω (· = st1) (.assign 16 loadV) (fun o st => o = .normal ∧ st = st2) 7 := by
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    have h' : 2 * (e : ℕ) + 1 < 2 ^ w := by omega
    exact E_assign (by simp [loadV, st1, Expr.eval, BinOp.eval, h14, hw, hw1, this, h', hv0])
  have t3 : Triple w p ω (· = st2) (.assign 17 (.const 0)) (fun o st => o = .normal ∧ st = st3)
      2 := E_assign (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega])
  have t4 : Triple w p ω (· = st3) (.assign 18 (.const 1))
      (fun o st => o = .normal ∧ OInv G K P Z st4.regs st0.mem S e istar (nIt K istar) st) 2 := by
    refine triple_conseq (E_assign (v := 1) (by simp [Expr.eval, hw1])) (fun _ h => h) ?_ le_rfl
    rintro o st ⟨ho, rfl⟩
    refine ⟨ho, rfl, fun r _ _ _ _ _ _ => rfl, le_rfl, fun _ => ⟨by simp, by simp [st3]⟩,
      fun h0' => Or.inr ⟨(nIt_zero hK h0').1, ?_, by simp⟩⟩
    simp [st3]; exact (nIt_zero hK h0').2.symm
  have hR0 : st4.regs 0 = n := by simp [st4, st3, st2, st1, h0]
  have hR1 : st4.regs 1 = m := by simp [st4, st3, st2, st1, h1]
  have hR9 : st4.regs 9 = Z := by simp [st4, st3, st2, st1, h9]
  have hR10 : st4.regs 10 = P := by simp [st4, st3, st2, st1, h10]
  have hR11 : st4.regs 11 = K := by simp [st4, st3, st2, st1, h11]
  have hR12 : st4.regs 12 = A := by simp [st4, st3, st2, st1, h12]
  have hR14 : st4.regs 14 = e := by simp [st4, st3, st2, st1, h14]
  have hR15 : st4.regs 15 = u := by simp [st4, st3, st2, st1]
  have hR16 : st4.regs 16 = v := by simp [st4, st3, st2]
  have t5 := occLoopUF_triple (p := p) (ω := ω) (G := G) (S := S) (M := st0.mem) (e := e)
    (R := st4.regs) hw1 hL' hR0 hR9 hR10 hR11 hR15 hR16 hUF hK hbef hst (nIt K istar)
  have t6 := occFinal_triple (p := p) (ω := ω) (istar := istar) hw1 hL' hR1 hR11 hR12 hR14 henc'
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4 (triple_seq t5 t6))))
  refine triple_conseq hall (fun _ h => h) (fun o st h => ?_) ?_
  · obtain ⟨ho, hr, hEnc⟩ := h
    refine ⟨ho, fun r ⟨h2, h3, h5, h6, h15, h16, h17, h18⟩ => ?_, ?_⟩
    · rw [hr r h2 h3 h5 h6 h17 h18]
      simp [st4, st3, st2, st1, h15, h16, h17, h18]
    · rw [hstep]
      by_cases hlt : istar < K
      · rw [ite_eq_left hlt] at hEnc ⊢; exact hEnc
      · rw [ite_eq_right hlt] at hEnc ⊢; exact hEnc
  · have := Nat.mul_le_mul_right (28 * Nat.log 2 n + 54) (nIt_le (K := K) (istar := istar))
    omega

end Occ

/-! ### Initialisation -/

section Init

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08
  ExactMinCut.Section08.StepProgram ExactMinCut.Section08.RunProgram

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-- Every vertex is its own root with size `1`: the empty partition. -/
lemma inv_id (n : ℕ) : Inv n id (fun _ => 1) (fun _ => 0) where
  lt x hx := hx
  root0 _ _ _ := rfl
  step x _ h := absurd rfl h
  size r hr _ := by
    have : cls n id (fun _ => 0) r = {r} := by
      ext y
      rw [cls, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      simp only [rt, Function.iterate_zero, id_eq]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro rfl; exact ⟨hr, rfl⟩
    rw [this, card_singleton]
  bound x hx := by
    have : cls n id (fun _ => 0) (rt id (fun _ => 0) x) = {x} := by
      ext y
      rw [cls, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      simp only [rt, Function.iterate_zero, id_eq]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro rfl; exact ⟨hx, rfl⟩
    rw [this, card_singleton]; simp

/-- `initProg` (labels = identity parents, cleared flags), then sizes `1` in `[Z, Z + Kn)`. -/
def initProgUF : Stmt :=
  .seq initProg (.seq (.seq (.assign 17 (.reg 9))
    (.assign 18 (.bin .add (.reg 9) (.bin .mul (.reg 11) (.reg 0))))) (fill (.const 1)))

/-- Memory after `initProgUF`. -/
def initMemUF (M : ℕ → ℕ) (n m K P Z A T : ℕ) : ℕ → ℕ :=
  fillMem (initMem3 M n m K P A T) Z (Z + K * n) (fun _ => 1)

/-- The memory after `initProgUF` encodes the empty state. -/
lemma encU_init (G : Multigraph (Fin n) (Fin m)) {K P Z A T : ℕ} {M : ℕ → ℕ}
    (hL : LayoutU w n m K P Z A T) (hE : EdgesIn G M) :
    EncU G K P Z A T PState.empty (initMemUF M n m K P Z A T) := by
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL
  have hlow : ∀ x, x < Z → initMemUF M n m K P Z A T x = initMem3 M n m K P A T x := by
    intro x hx; simp only [initMemUF, fillMem]; split_ifs <;> first | rfl | omega
  have hL3 : Layout w n m K P A T := ⟨hTm, hTA, hAP, by
    have : (K + 1) * n = K * n + n := by ring
    omega⟩
  obtain ⟨hE3, hLab3, hA3, hT3⟩ := enc_initMem3 G hL3 hE
  refine ⟨fun j => ?_, fun i hi => ?_, fun i hi f => ?_, fun f => ?_⟩
  · have hj := j.2
    rw [hlow _ (by omega), hlow _ (by omega)]; exact hE3 j
  · have hiK := blk_end (n := n) hi
    have hP : ∀ y < n, id y = pf (initMemUF M n m K P Z A T) (P + i * n) y := by
      intro y hy
      simp only [pf, id]
      rw [hlow _ (by omega)]
      have hiy := blk_lt (m := n) hi hy
      have : P ≤ P + i * n + y ∧ P + i * n + y < P + K * n := ⟨by omega, by omega⟩
      simp only [initMem3, fillMem, this, and_self, ite_true]
      rw [show P + i * n + y - P = i * n + y by omega, Nat.mul_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hy]
    have hS : ∀ y < n, (fun _ => 1) y = pf (initMemUF M n m K P Z A T) (Z + i * n) y := by
      intro y hy
      have hiy := blk_lt (m := n) hi hy
      simp only [pf, initMemUF, fillMem]
      rw [ite_eq_left ⟨by omega, by omega⟩]
    refine ⟨fun _ => 0, inv_congr (inv_id n) hP hS, fun x y => ?_⟩
    rw [← rt_congr (inv_id n).toShape hP x.2, ← rt_congr (inv_id n).toShape hP y.2,
      joinedAt_empty]
    simp [rt, Fin.val_inj]
  · have hf := f.2
    have := blk_lt (m := m) hi hf
    rw [hlow _ (by omega)]; exact hA3 i hi f
  · have hf := f.2
    rw [hlow _ (by omega)]; exact hT3 f

/-- **Initialisation.** -/
theorem initProgUF_triple (st0 : State) {K P Z A T : ℕ} (hw : 1 < 2 ^ w)
    (hL : LayoutU w n m K P Z A T)
    (hreg : st0.regs 0 = n ∧ st0.regs 1 = m ∧ st0.regs 9 = Z ∧ st0.regs 10 = P ∧
      st0.regs 11 = K ∧ st0.regs 12 = A ∧ st0.regs 13 = T) :
    Triple w p ω (· = st0) initProgUF
      (fun o st => o = .normal ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = st0.regs r) ∧
        st.mem = initMemUF st0.mem n m K P Z A T)
      (m * 12 + K * m * 12 + K * n * 28 + 57) := by
  obtain ⟨h0, h1, h9, h10, h11, h12, h13⟩ := hreg
  have hL' := hL
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL'
  have hL3 : Layout w n m K P A T := ⟨hTm, hTA, hAP, by
    have : (K + 1) * n = K * n + n := by ring
    omega⟩
  have t1 := initProg_triple (p := p) (ω := ω) st0 hw hL3 ⟨h0, h1, h10, h11, h12, h13⟩
  set R := st0.regs
  set M3 := initMem3 st0.mem n m K P A T
  have hZK : Z + K * n < 2 ^ w := by omega
  have hKn : K * n < 2 ^ w := by omega
  have t2 : Triple w p ω (fun st => (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧ st.mem = M3)
      (.seq (.assign 17 (.reg 9)) (.assign 18 (.bin .add (.reg 9) (.bin .mul (.reg 11) (.reg 0)))))
      (fun o st => o = .normal ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧
        st.regs 18 = Z + K * n ∧ st.regs 17 = Z ∧ st.mem = M3) 9 := by
    refine triple_cost_mono (triple_seq (B₁ := 2) (B₂ := 6)
      (M := fun st => (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r) ∧ st.mem = M3 ∧
        st.regs 17 = Z) ?_ ?_) (by omega)
    · refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
        (by simp [Expr.size])
      obtain ⟨hR, hM⟩ := hst
      refine ⟨Z, by simp [Expr.eval, hR 9 (by omega) (by omega), h9], rfl,
        fun r a b => by simp [Function.update_of_ne a, hR r a b], hM, by simp⟩
    · refine triple_conseq (triple_assign _ _ _) (fun st hst => ?_) (fun _ _ h => h)
        (by simp [Expr.size])
      obtain ⟨hR, hM, h17⟩ := hst
      refine ⟨Z + K * n, by simp [Expr.eval, BinOp.eval, hR 9 (by omega) (by omega),
        hR 11 (by omega) (by omega), hR 0 (by omega) (by omega), h9, h11, h0, hZK, hKn], rfl,
        fun r a b => by simp [Function.update_of_ne b, hR r a b], by simp, by simp [h17], hM⟩
  have t3 := fill_triple (w := w) (p := p) (ω := ω) (val := .const 1) (a := Z) (b := Z + K * n)
    (f := fun _ => 1) (R := R) (M := M3) hw hZK (by omega)
    (fun st j _ _ _ _ => by simp [Expr.eval, hw])
  refine triple_conseq (triple_seq (triple_conseq t1 (fun _ h => h)
    (fun o st ⟨ho, hR, hM⟩ => ⟨ho, hR, hM⟩) le_rfl) (triple_seq t2 t3)) (fun _ h => h)
    (fun o st h => ⟨h.1, h.2.1, h.2.2.2.2⟩) ?_
  simp only [Expr.size, Nat.add_sub_cancel_left]
  ring_nf; omega

end Init

/-! ### Running an event list -/

section RunUF

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08
  ExactMinCut.Section08.StepProgram ExactMinCut.Section08.RunProgram

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-- The registers carrying region bases in the union–find event programs. -/
def RsU : ℕ → Prop := fun r => r = 2 ∨ r = 3 ∨ r = 9 ∨ r = 10 ∨ r = 12 ∨ r = 13

lemma above_treeProgUF : Above RsU treeProgUF := by
  simp [Above, RsU, treeProgUF, treeLoopUF, treeBodyUF, prep, pbase, zbase, findP, unionP,
    attach, incr, lead, loadU, loadV]

lemma above_occProgUF : Above RsU occProgUF := by
  simp [Above, RsU, occProgUF, occLoopUF, occBodyUF, occFinal, prep, pbase, zbase, findP, unionP,
    attach, incr, lead, loadU, loadV, accAddr]

/-- A uniform bound on the cost of one event (`treeProgUF` or `occProgUF`). -/
def evCostU (n K : ℕ) : ℕ := K * (28 * Nat.log 2 n + 82) + 74

theorem dispatchUF_triple (G : Multigraph (Fin n) (Fin m)) {K P Z A T Ev j : ℕ}
    (S' : PState (Fin m)) (ev : Event (Fin m)) (st1 : State) (hw : 2 < 2 ^ w)
    (hL : LayoutU w n m K P Z A T) (hreg : RegsU n m K P Z A T ((edgeOf ev : Fin m) : ℕ) st1.regs)
    (hEnc : EncU G K P Z A T S' st1.mem) (hkind : st1.mem (Ev + 2 * j) = kindOf ev)
    (h19 : st1.regs 19 = j) (h21 : st1.regs 21 = Ev) (haddr : Ev + 2 * j < 2 ^ w)
    (h2 : T ≤ st1.regs 2) (h3 : T ≤ st1.regs 3) :
    Triple w p ω (· = st1) (.cond (.load evAddr) occProgUF treeProgUF)
      (fun o st => o = .normal ∧ (∀ r, KeepU r → st.regs r = st1.regs r) ∧
        EncU G K P Z A T (step G K S' ev) st.mem ∧ T ≤ st.regs 2 ∧ T ≤ st.regs 3 ∧
        ∀ x, x < T → st.mem x = st1.mem x)
      (evCostU n K + 7) := by
  have hL' := hL
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL'
  have hRs : ∀ r, RsU r → T ≤ st1.regs r := by
    obtain ⟨-, -, h9, h10, -, h12, h13, -⟩ := hreg
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h2
    · exact h3
    · rw [h9]; omega
    · rw [h10]; omega
    · rw [h12]; omega
    · rw [h13]
  have h2j : 2 * j < 2 ^ w := by omega
  have hg : (Expr.load evAddr).eval w st1 = some (kindOf ev) := by
    simp [evAddr, Expr.eval, BinOp.eval, h21, h19, hw, h2j, haddr, hkind]
  cases ev with
  | tree e =>
    have h := triple_above (Rs := RsU) (L := T) st1
      (treeProgUF_triple (G := G) (S := S') (e := e) (p := p) (ω := ω) st1 hw hL hreg hEnc)
      above_treeProgUF hRs
    refine triple_cost_mono (triple_conseq (triple_cond_zero (s := occProgUF) h
      (fun st hst => by subst hst; simpa [kindOf] using hg)) (fun _ h => h)
      (fun o st ⟨⟨ho, hK, hE⟩, hR, hm⟩ => ⟨ho, hK, hE, hR 2 (Or.inl rfl),
        hR 3 (Or.inr (Or.inl rfl)), hm⟩) le_rfl) ?_
    simp only [evCostU, evAddr, Expr.size]; omega
  | occ e =>
    have h := triple_above (Rs := RsU) (L := T) st1
      (occProgUF_triple (p := p) (ω := ω) (G := G) (S := S') (e := e) st1 hw hL hreg hEnc)
      above_occProgUF hRs
    refine triple_cost_mono (triple_conseq (triple_cond_one (t := treeProgUF) h
      (fun st hst => by subst hst; simpa [kindOf] using hg)) (fun _ h => h)
      (fun o st ⟨⟨ho, hK, hE⟩, hR, hm⟩ => ⟨ho, hK, hE, hR 2 (Or.inl rfl),
        hR 3 (Or.inr (Or.inl rfl)), hm⟩) le_rfl) ?_
    have := Nat.mul_le_mul_left K (show 28 * Nat.log 2 n + 54 ≤ 28 * Nat.log 2 n + 82 by omega)
    simp only [evCostU, evAddr, Expr.size]; omega

/-- One event: load its edge into register `14`, dispatch on its kind, `i := i + 1`. -/
def runBodyUF : Stmt :=
  .seq (.assign 14 (.load (.bin .add evAddr (.const 1))))
    (.seq (.cond (.load evAddr) occProgUF treeProgUF)
      (.assign 19 (.bin .add (.reg 19) (.const 1))))

/-- `while i < q: runBodyUF`. -/
def runLoopUF : Stmt := .loop (.bin .lt (.reg 19) (.reg 20)) runBodyUF

/-- **The event-list program** (union–find): `r2 := T`, `r3 := T`, `i := 0`, then the loop. -/
def runProgUF : Stmt :=
  .seq (.assign 2 (.reg 13)) (.seq (.assign 3 (.reg 13)) (.seq (.assign 19 (.const 0)) runLoopUF))

/-- The parameter registers of the event-list program. -/
def RunRegsU (n m K P Z A T q Ev : ℕ) (regs : ℕ → ℕ) : Prop :=
  regs 0 = n ∧ regs 1 = m ∧ regs 9 = Z ∧ regs 10 = P ∧ regs 11 = K ∧ regs 12 = A ∧
    regs 13 = T ∧ regs 20 = q ∧ regs 21 = Ev

/-- The layout, with the event list between the edge array and the flag regions. -/
def RunLayoutU (w n m K P Z A T q Ev : ℕ) : Prop :=
  LayoutU w n m K P Z A T ∧ 2 * m ≤ Ev ∧ Ev + 2 * q ≤ T

variable (G : Multigraph (Fin n) (Fin m)) (K P Z A T Ev : ℕ) (S : PState (Fin m))
  (evs : List (Event (Fin m)))

/-- Invariant of the event loop with `k` events remaining. -/
def RInvU (k : ℕ) (st : State) : Prop :=
  k ≤ evs.length ∧ RunRegsU n m K P Z A T evs.length Ev st.regs ∧
    st.regs 19 = evs.length - k ∧ T ≤ st.regs 2 ∧ T ≤ st.regs 3 ∧ EvIn Ev evs st.mem ∧
    EncU G K P Z A T (runEvents G K S (evs.take (evs.length - k))) st.mem

variable {G K P Z A T Ev S evs}

theorem runBodyUF_triple (hw : 2 < 2 ^ w) (hL : RunLayoutU w n m K P Z A T evs.length Ev)
    (k : ℕ) :
    Triple w p ω (RInvU G K P Z A T Ev S evs (k + 1)) runBodyUF
      (fun o st => o = .normal ∧ RInvU G K P Z A T Ev S evs k st) (evCostU n K + 22) := by
  intro st hI
  obtain ⟨hk, hreg, h19, h2, h3, hEv, hEnc⟩ := hI
  obtain ⟨h0, h1, h9, h10, h11, h12, h13, h20, h21⟩ := hreg
  obtain ⟨hL', hmEv, hEvT⟩ := hL
  have hL'' := hL'
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hL'
  set q := evs.length with hq
  set j := q - (k + 1) with hjdef
  have hj : j < q := by omega
  obtain ⟨hkind, hedge⟩ := hEv j hj
  let st1 : State := { st with regs := Function.update st.regs 14 ((edgeOf evs[j] : Fin m) : ℕ) }
  have hEvw : Ev + 2 * j + 1 < 2 ^ w := by omega
  have t1 : Triple w p ω (· = st) (.assign 14 (.load (.bin .add evAddr (.const 1))))
      (fun o s => o = .normal ∧ s = st1) 9 := by
    have h2j : 2 * j < 2 ^ w := by omega
    have hEj : Ev + 2 * j < 2 ^ w := by omega
    have hw1 : 1 < 2 ^ w := by omega
    exact E_assign (by simp [evAddr, Expr.eval, BinOp.eval, h21, h19, hw, hw1, h2j, hEj,
      hEvw, hedge])
  have hreg1 : RegsU n m K P Z A T ((edgeOf evs[j] : Fin m) : ℕ) st1.regs := by
    simp [RegsU, st1, h0, h1, h9, h10, h11, h12, h13]
  have t2 := dispatchUF_triple (p := p) (ω := ω) G (Ev := Ev) (j := j)
    (runEvents G K S (evs.take j)) evs[j] st1 hw hL'' hreg1 hEnc hkind
    (by simp [st1, h19]) (by simp [st1, h21]) (by omega) (by simpa [st1] using h2)
    (by simpa [st1] using h3)
  have t3 : Triple w p ω (fun st' => (∀ r, KeepU r → st'.regs r = st1.regs r) ∧
        EncU G K P Z A T (step G K (runEvents G K S (evs.take j)) evs[j]) st'.mem ∧
        T ≤ st'.regs 2 ∧ T ≤ st'.regs 3 ∧ ∀ x, x < T → st'.mem x = st1.mem x)
      (.assign 19 (.bin .add (.reg 19) (.const 1)))
      (fun o s => o = .normal ∧ RInvU G K P Z A T Ev S evs k s) 4 := by
    refine triple_conseq (triple_assign _ _ _) (fun s hs => ?_) (fun _ _ h => h)
      (by simp [Expr.size])
    obtain ⟨hK, hE, hR2, hR3, hm⟩ := hs
    have k19 : s.regs 19 = j := by rw [hK 19 (by simp [KeepU])]; simp [st1, h19]
    have hj1 : j + 1 < 2 ^ w := by omega
    have hw1 : 1 < 2 ^ w := by omega
    refine ⟨j + 1, by simp [Expr.eval, BinOp.eval, k19, hw1, hj1], rfl, by omega, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · have kr : ∀ r, KeepU r → r ≠ 14 → r ≠ 19 →
          (Function.update s.regs 19 (j + 1)) r = st.regs r := by
        intro r hr h14 h19'
        rw [Function.update_of_ne h19', hK r hr]
        simp [st1, Function.update_of_ne h14]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (kr 0 (by simp [KeepU]) (by omega) (by omega)).trans h0
      · exact (kr 1 (by simp [KeepU]) (by omega) (by omega)).trans h1
      · exact (kr 9 (by simp [KeepU]) (by omega) (by omega)).trans h9
      · exact (kr 10 (by simp [KeepU]) (by omega) (by omega)).trans h10
      · exact (kr 11 (by simp [KeepU]) (by omega) (by omega)).trans h11
      · exact (kr 12 (by simp [KeepU]) (by omega) (by omega)).trans h12
      · exact (kr 13 (by simp [KeepU]) (by omega) (by omega)).trans h13
      · exact (kr 20 (by simp [KeepU]) (by omega) (by omega)).trans h20
      · exact (kr 21 (by simp [KeepU]) (by omega) (by omega)).trans h21
    · simp; omega
    · simpa using hR2
    · simpa using hR3
    · intro i hi
      have hi1 : Ev + 2 * i + 1 < T := by omega
      rw [hm _ (by omega), hm _ hi1]
      exact hEv i hi
    · rw [show q - k = j + 1 by omega, runEvents_take_succ G K S evs j hj]
      exact hE
  exact triple_cost_mono (triple_seq t1 (triple_seq t2 t3)) (by omega) st rfl

theorem runLoopUF_triple (hw : 2 < 2 ^ w) (hL : RunLayoutU w n m K P Z A T evs.length Ev)
    (k : ℕ) :
    Triple w p ω (RInvU G K P Z A T Ev S evs k) runLoopUF
      (fun o st => o = .normal ∧ RInvU G K P Z A T Ev S evs 0 st)
      (k * (evCostU n K + 26) + 4) := by
  have hw1 : 1 < 2 ^ w := by omega
  have h := triple_loop (I := RInvU G K P Z A T Ev S evs) (e := .bin .lt (.reg 19) (.reg 20))
    (b := evCostU n K + 22) (fun k st hst => ?_) (fun st hst => ?_)
    (runBodyUF_triple (p := p) (ω := ω) hw hL) k
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨hk, ⟨-, -, -, -, -, -, -, h20, -⟩, h19, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    have hlt : st.regs 19 < st.regs 20 := by rw [h19, h20]; omega
    rw [eval_lt hw1]; simp [hlt]
  · obtain ⟨-, ⟨-, -, -, -, -, -, -, h20, -⟩, h19, -⟩ := hst
    rw [eval_lt hw1, h19, h20]; simp

/-- **A whole event list refines the process** (union–find). -/
theorem runProgUF_triple (st0 : State) (hw : 2 < 2 ^ w)
    (hL : RunLayoutU w n m K P Z A T evs.length Ev)
    (hreg : RunRegsU n m K P Z A T evs.length Ev st0.regs) (hEv : EvIn Ev evs st0.mem)
    (hEnc : EncU G K P Z A T S st0.mem) :
    Triple w p ω (· = st0) runProgUF
      (fun o st => o = .normal ∧ EncU G K P Z A T (runEvents G K S evs) st.mem)
      (evs.length * (evCostU n K + 26) + 13) := by
  obtain ⟨h0, h1, h9, h10, h11, h12, h13, h20, h21⟩ := hreg
  let st1 : State := { st0 with regs := Function.update st0.regs 2 T }
  let st2 : State := { st1 with regs := Function.update st1.regs 3 T }
  have t1 : Triple w p ω (· = st0) (.assign 2 (.reg 13)) (fun o s => o = .normal ∧ s = st1) 2 :=
    E_assign (by simp [Expr.eval, h13])
  have t2 : Triple w p ω (· = st1) (.assign 3 (.reg 13)) (fun o s => o = .normal ∧ s = st2) 2 :=
    E_assign (by simp [Expr.eval, st1, h13])
  have t3 : Triple w p ω (· = st2) (.assign 19 (.const 0))
      (fun o s => o = .normal ∧ RInvU G K P Z A T Ev S evs evs.length s) 2 := by
    refine triple_conseq (E_assign (v := 0) (by simp [Expr.eval, show (0:ℕ) < 2 ^ w by omega]))
      (fun _ h => h) ?_ le_rfl
    rintro o s ⟨ho, rfl⟩
    refine ⟨ho, le_rfl, ?_, by simp, by simp [st2, st1], by simp [st2], ?_, ?_⟩
    · simp [RunRegsU, st2, st1, h0, h1, h9, h10, h11, h12, h13, h20, h21]
    · simpa [st2, st1] using hEv
    · simpa [st2, st1, runEvents] using hEnc
  have t4 := runLoopUF_triple (p := p) (ω := ω) (G := G) (S := S) hw hL evs.length
  refine triple_conseq (triple_seq t1 (triple_seq t2 (triple_seq t3 t4))) (fun _ h => h)
    (fun o st h => ?_) (by omega)
  obtain ⟨ho, -, -, -, -, -, -, hE⟩ := h
  exact ⟨ho, by simpa using hE⟩

/-- **Initialise, then run the events** (union–find). From the parameter registers, the edge
array and the event list in memory, `initProgUF; runProgUF` halts normally in a state encoding
`runEvents G K PState.empty evs`, at cost
`12m + 12Km + 28Kn + q · (K (28 ⌊log₂ n⌋ + 82) + 100) + 71`. -/
theorem runAllUF_triple (G : Multigraph (Fin n) (Fin m)) {K P Z A T Ev : ℕ}
    (evs : List (Event (Fin m))) (st0 : State) (hw : 2 < 2 ^ w)
    (hL : RunLayoutU w n m K P Z A T evs.length Ev)
    (hreg : RunRegsU n m K P Z A T evs.length Ev st0.regs) (hE : EdgesIn G st0.mem)
    (hEv : EvIn Ev evs st0.mem) :
    Triple w p ω (· = st0) (.seq initProgUF runProgUF)
      (fun o st => o = .normal ∧
        EncU G K P Z A T (runEvents G K (PState.empty : PState (Fin m)) evs) st.mem)
      (m * 12 + K * m * 12 + K * n * 28 + evs.length * (evCostU n K + 26) + 71) := by
  have hw1 : 1 < 2 ^ w := by omega
  have hL' := hL
  obtain ⟨hLay, hmEv, hEvT⟩ := hL'
  have hLay' := hLay
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLay'
  obtain ⟨h0, h1, h9, h10, h11, h12, h13, h20, h21⟩ := hreg
  have t1 := initProgUF_triple (p := p) (ω := ω) st0 hw1 hLay ⟨h0, h1, h9, h10, h11, h12, h13⟩
  have hbelow : ∀ x, x < T → initMemUF st0.mem n m K P Z A T x = st0.mem x := by
    intro x hx
    simp only [initMemUF, fillMem]
    rw [ite_eq_right (by omega)]
    exact initMem3_below _ hTA hAP hx
  have t2 : Triple w p ω (fun st => (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = st0.regs r) ∧
        st.mem = initMemUF st0.mem n m K P Z A T) runProgUF
      (fun o st => o = .normal ∧
        EncU G K P Z A T (runEvents G K (PState.empty : PState (Fin m)) evs) st.mem)
      (evs.length * (evCostU n K + 26) + 13) := by
    rintro st ⟨hR, hM⟩
    refine runProgUF_triple (G := G) (S := PState.empty) st hw hL ?_ ?_ ?_ st rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [hR _ (by omega) (by omega)] <;> assumption
    · intro i hi
      have hi1 : Ev + 2 * i + 1 < T := by omega
      rw [hM, hbelow _ (by omega), hbelow _ hi1]
      exact hEv i hi
    · rw [hM]; exact encU_init G hLay hE
  refine triple_cost_mono (triple_seq (triple_conseq t1 (fun _ h => h)
    (fun o st ⟨ho, hR, hM⟩ => ⟨ho, hR, hM⟩) le_rfl) t2) (by omega)

end RunUF

end ExactMinCut.Section08.UnionFind

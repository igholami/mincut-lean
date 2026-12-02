import Mathlib
import ExactMinCut.Section05.HierarchyProgram

/-!
# The candidate evaluation of Theorem 5.1 as one verified machine program

Paper reference: §5.4 (Lemma 5.7: the hierarchy of the laminar candidate shores, homes of vertices
and edges, postorder sums) and Algorithm 1, step 4 (return the best candidate).

`Section05/EvalProgram.lean` evaluates the candidate family from two inputs it *assumes* in
memory: the hierarchy's layout (parent array + topological order) and the home values.
`Section05/HierarchyProgram.lean` builds the layout from membership bitmaps of the shores, again
assumed in memory, and in `famTree`'s (non-computable) numbering. This file computes both inputs on
the machine and chains everything into **one verified program** (`pipeline`).

**Input** (`Inp`, layout `Lay`). A rooted tree `T` on `Fin n` (parent array at `PB`); the candidate
family listed injectively as `q : Fin k → T.TEdge × T.TEdge` (the two tree edges of pair `j`, as
vertex numbers, at `QB + 2j`, `QB + 2j + 1`); the ends of the `m` edges of `G` (at `EB + 2a`,
`EB + 2a + 1`) and their capacities (real memory at `RB + a`). Parameters are in registers
`20–29`.

**The program.**
* Phase 1 (`phase1`): for each listed pair, a scan over all pairs detects whether the reversed
  pair was listed earlier (`dupLoop`; a two-respecting shore determines its pair of tree edges,
  `sub2_inj`, so these are exactly the repeated shores). For a kept pair `(e, f)` the bitmap of
  `sub2 e f` (= the shore oriented away from the root, `awayFrom_root_sub2`) is written row by row:
  membership `v ⊑ e` is decided by `n` climbing steps towards `e` (`climb`, `gstep_iter_eq_iff`),
  and the row's size is counted.
* Phase 2 (`phase2`): the row of the universal set; `N := (#kept) + 1`.
* Phase 3 (`phase3`): node values in real memory at `2N + s`, zeroed, then for each edge `a = uv`:
  `+c(a)` at the homes of `u` and of `v`, `−2c(a)` at the home of `{u, v}`; each home is found by a
  scan for the row of least size containing both ends (`scan`, `HomeR`).
* Then `hierProg` (parent array of the hierarchy), `topoProg` (a topological order) and `evalProg`.
  The real memory is carried through the word-only programs by a syntactic frame rule
  (`noRW`, `rmem_frame`, `triple_rframe`).

**Mathematics.**
* `nu`/`eNum`: the machine's node numbering is a bijection onto `fam (candShores …)`; `mTree` is
  `famTree` relabelled to it (`relabel`, `relabel_anc`); `parent_of_spec`: `hierProg`'s output is
  `mTree`'s parent array.
* `homeVal_eq`: the accumulated edge changes equal `homeVal` (via the uniqueness of least homes in
  a laminar family, `isHome_pick`, `homeR_unique`).
* `subtree_mTree`, `inf_mTree`: the evaluation's minimum over non-root nodes is
  `min_{(e,f) ∈ family} c(δ(sub2 e f))` (via `subtree_homeVal`, `family_min_eq`).

**Main result.** `pipeline_triple`: with the contraction `π` of the sample (as in
`family_min_eq`) and the family nonempty, from `Inp` the program halts with
`rmem (3N) = min_{(e,f) ∈ family} c(δ(sub2 e f))` (`N = hN (candShores …)`), at cost
`≤ pipeCost n m k = O(k·n² + k² + m·k)`.

**Not covered / honest scope.**
* The cost is polynomial, **not linear**: the climbs cost `O(n)` per membership test, the
  duplicate scan `O(k)` per pair, each home scan `O(N)`; the paper's linear-time construction
  (interval/LCA techniques) is not implemented.
* The candidate family is an *input* (an injective listing `q`); computing it from the sample
  (the classes `Σ`, the path listings and nearest selections of `Theorem_5_1b.lean`) is not done
  on the machine, nor is the rooted tree or the sampling.
* The layout inequalities `Lay` (disjoint regions, `4(k+1) ≤ F0`, a word-size bound) are
  hypotheses.
-/

namespace ExactMinCut.Section05.Pipeline

open Finset Classical ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Section05

noncomputable section

/-! ### (A) Pure mathematics -/

lemma iteT {α : Sort*} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

lemma iteF {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) {a b : α} : (if c then a else b) = b := by
  simp [h]

lemma diteT {α : Sort*} {c : Prop} [Decidable c] (h : c) {a : c → α} {b : ¬c → α} :
    dite c a b = a h := by simp [h]

lemma diteF {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) {a : c → α} {b : ¬c → α} :
    dite c a b = b h := by simp [h]

section Climb

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V)

/-- One climbing step towards `e`: stay at `e` or at the root, otherwise go to the parent. -/
def gstep (e z : V) : V := if z = e ∨ T.parent z = z then z else T.parent z

lemma parent_eq_self_iff {z : V} : T.parent z = z ↔ z = T.root :=
  ⟨fun h => T.eq_root_of_iterate (k := 1) one_pos (by simpa using h), fun h => h ▸ T.parent_root⟩

lemma exists_hit (x e : V) : ∃ i, T.parent^[i] x = e ∨ T.parent^[i] x = T.root :=
  ⟨T.depth x, Or.inr (T.iterate_depth x)⟩

/-- The first step at which the root path of `x` meets `e` or the root. -/
def hitN (x e : V) : ℕ := Nat.find (exists_hit T x e)

lemma hitN_spec (x e : V) :
    T.parent^[hitN T x e] x = e ∨ T.parent^[hitN T x e] x = T.root :=
  Nat.find_spec (exists_hit T x e)

lemma hitN_min (x e : V) {i : ℕ} (hi : i < hitN T x e) :
    ¬(T.parent^[i] x = e ∨ T.parent^[i] x = T.root) :=
  Nat.find_min (exists_hit T x e) hi

lemma hitN_le (x e : V) {i : ℕ} (hi : T.parent^[i] x = e ∨ T.parent^[i] x = T.root) :
    hitN T x e ≤ i :=
  Nat.find_min' (exists_hit T x e) hi

lemma iterate_gstep_le (x e : V) :
    ∀ i ≤ hitN T x e, (gstep T e)^[i] x = T.parent^[i] x := by
  intro i
  induction i with
  | zero => intro; rfl
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
    have hmin := hitN_min T x e (show i < hitN T x e by omega)
    unfold gstep
    rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]
    rintro (h | h)
    · exact hmin (Or.inl h)
    · exact hmin (Or.inr ((parent_eq_self_iff T).1 h))

lemma gstep_fix (x e : V) :
    gstep T e (T.parent^[hitN T x e] x) = T.parent^[hitN T x e] x := by
  unfold gstep
  rw [ite_eq_left_iff.2 (fun h => absurd ?_ h)]
  rcases hitN_spec T x e with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [h]; exact T.parent_root)

lemma iterate_gstep_ge (x e : V) (i : ℕ) (hi : hitN T x e ≤ i) :
    (gstep T e)^[i] x = T.parent^[hitN T x e] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm, Function.iterate_add_apply, iterate_gstep_le T x e _ le_rfl]
  exact Function.iterate_fixed (gstep_fix T x e) d

lemma hitN_lt_card (x e : V) : hitN T x e < Fintype.card V := by
  have hinj : Set.InjOn (fun i => T.parent^[i] x) ↑(range (hitN T x e + 1)) := by
    have key : ∀ i j, i < j → j ≤ hitN T x e → T.parent^[i] x ≠ T.parent^[j] x := by
      intro i j hij hj heq
      have h1 : T.parent^[j - i] (T.parent^[i] x) = T.parent^[i] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]; exact heq.symm
      have hr := T.eq_root_of_iterate (by omega) h1
      exact hitN_min T x e (show i < hitN T x e by omega) (Or.inr hr)
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j h (by omega) hij
    · exact key j i h (by omega) hij.symm
  have := card_le_card_of_injOn (fun i => T.parent^[i] x) (s := range (hitN T x e + 1))
    (t := univ) (fun _ _ => by simp) hinj
  simp only [card_range, card_univ] at this
  omega

/-- **The climbing test.** `n = |V|` climbing steps towards `e` end at `e` iff `e` is an ancestor
(or `x` itself). -/
theorem gstep_iter_eq_iff (x e : V) : (gstep T e)^[Fintype.card V] x = e ↔ T.Anc x e := by
  rw [iterate_gstep_ge T x e _ (hitN_lt_card T x e).le]
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨j, hj⟩
    have hK : hitN T x e ≤ j := hitN_le T x e (Or.inl hj)
    rcases hitN_spec T x e with h | h
    · exact h
    · have hj' : T.parent^[j] x = T.root := by
        rw [show j = (j - hitN T x e) + hitN T x e by omega, Function.iterate_add_apply, h]
        exact T.iterate_root _
      rw [h, ← hj', hj]

end Climb

section Bdry

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V)

lemma mem_sub2_iff' {e f x : V} : x ∈ T.sub2 e f ↔ ¬(T.Anc x e ↔ T.Anc x f) := by
  simp [RootedTree.sub2]

/-- Membership in `sub2 e f` changes between a non-root vertex and its parent exactly at `e`, `f`. -/
lemma bdry_sub2 {e f g : V} (hef : e ≠ f) (hg : g ≠ T.root) :
    ¬(g ∈ T.sub2 e f ↔ T.parent g ∈ T.sub2 e f) ↔ (g = e ∨ g = f) := by
  rw [mem_sub2_iff', mem_sub2_iff', T.anc_iff_of_ne_root (x := g) e,
    T.anc_iff_of_ne_root (x := g) f]
  have hA : e = g → ¬T.Anc (T.parent g) e := by rintro rfl; exact T.not_anc_parent_self hg
  have hB : f = g → ¬T.Anc (T.parent g) f := by rintro rfl; exact T.not_anc_parent_self hg
  by_cases he : e = g <;> by_cases hf : f = g
  · exact absurd (he.trans hf.symm) hef
  · have := hA he; subst he
    constructor
    · intro; exact Or.inl rfl
    · intro _; tauto
  · have := hB hf; subst hf
    constructor
    · intro; exact Or.inr rfl
    · intro _; tauto
  · have h1 : ¬ g = e := fun h => he h.symm
    have h2 : ¬ g = f := fun h => hf h.symm
    simp only [he, hf, false_or, h1, h2, or_self, iff_false]
    tauto

lemma sub2_comm (e f : V) : T.sub2 e f = T.sub2 f e := by
  ext x; simp only [mem_sub2_iff']; tauto

/-- **A two-respecting shore determines its pair of tree edges.** -/
lemma sub2_inj {e f e' f' : V} (he : e ≠ T.root) (hf : f ≠ T.root) (hef : e ≠ f) (hef' : e' ≠ f') (h : T.sub2 e f = T.sub2 e' f') :
    (e = e' ∧ f = f') ∨ (e = f' ∧ f = e') := by
  have key : ∀ g, g ≠ T.root → ((g = e ∨ g = f) ↔ (g = e' ∨ g = f')) := by
    intro g hg; rw [← bdry_sub2 T hef hg, ← bdry_sub2 T hef' hg, h]
  have h1 := (key e he).1 (Or.inl rfl)
  have h2 := (key f hf).1 (Or.inr rfl)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hef
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h1.trans h2.symm) hef

lemma root_not_mem_sub2 {e f : V} (he : e ≠ T.root) (hf : f ≠ T.root) :
    T.root ∉ T.sub2 e f := by
  rw [mem_sub2_iff']
  intro h; apply h
  constructor
  · intro h'; exact absurd (T.eq_root_of_anc_root h') he
  · intro h'; exact absurd (T.eq_root_of_anc_root h') hf

lemma awayFrom_root_sub2 {e f : V} (he : e ≠ T.root) (hf : f ≠ T.root) :
    awayFrom T.root (T.sub2 e f) = T.sub2 e f := by
  unfold awayFrom; simp [root_not_mem_sub2 T he hf]

end Bdry

section Relabel

variable {β γ : Type*}

/-- A rooted tree transported along a bijection of its vertex sets. -/
def relabel (T : RootedTree β) (e : γ ≃ β) : RootedTree γ where
  root := e.symm T.root
  parent x := e.symm (T.parent (e x))
  depth x := T.depth (e x)
  parent_root := by simp [T.parent_root]
  depth_parent := by
    intro v hv
    simp only [Equiv.apply_symm_apply]
    exact T.depth_parent (e v) (fun h => hv (by rw [← h]; simp))

lemma relabel_iterate (T : RootedTree β) (e : γ ≃ β) (k : ℕ) (x : γ) :
    (relabel T e).parent^[k] x = e.symm (T.parent^[k] (e x)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    simp [relabel]

lemma relabel_anc (T : RootedTree β) (e : γ ≃ β) (x y : γ) :
    (relabel T e).Anc x y ↔ T.Anc (e x) (e y) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [relabel_iterate] at hk
    rw [← hk]; simp
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [relabel_iterate, hk]; simp

end Relabel

/-! ### The listed candidate pairs, the kept representatives and the node numbering -/

section Kept

variable {n m k : ℕ} {T : RootedTree (Fin n)} (q : Fin k → T.TEdge × T.TEdge)

/-- Pair `j` is a duplicate when the reversed pair was listed earlier. -/
def Dup (j : Fin k) : Prop := ∃ j' : Fin k, j' < j ∧ q j' = (q j).swap

/-- The kept indices among the first `t` listed pairs, in increasing order. -/
def kept : ℕ → List (Fin k)
  | 0 => []
  | t + 1 => kept t ++ (if h : t < k then (if Dup q ⟨t, h⟩ then [] else [⟨t, h⟩]) else [])

lemma mem_kept {t : ℕ} {x : Fin k} : x ∈ kept q t ↔ (x : ℕ) < t ∧ ¬Dup q x := by
  induction t with
  | zero => simp [kept]
  | succ t ih =>
    simp only [kept, List.mem_append, ih]
    by_cases ht : t < k
    · rw [diteT ht]
      by_cases hd : Dup q ⟨t, ht⟩
      · rw [iteT hd]
        simp only [List.not_mem_nil, or_false]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rcases Nat.lt_or_ge (x : ℕ) t with h | h
          · exact h
          · exfalso; have : x = ⟨t, ht⟩ := Fin.ext (by simp; omega)
            exact h2 (this ▸ hd)
      · rw [iteF hd]
        simp only [List.mem_singleton]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨by simp, hd⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge (x : ℕ) t with h | h
          · exact Or.inl ⟨h, h2⟩
          · exact Or.inr (Fin.ext (by simp; omega))
    · rw [diteF ht]
      simp only [List.not_mem_nil, or_false]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by have := x.2; omega, h2⟩

lemma kept_sorted (t : ℕ) : (kept q t).Pairwise (· < ·) := by
  induction t with
  | zero => simp [kept]
  | succ t ih =>
    simp only [kept]
    refine List.pairwise_append.2 ⟨ih, ?_, ?_⟩
    · split_ifs <;> simp
    · intro a ha b hb
      have := ((mem_kept q).1 ha).1
      split_ifs at hb <;> simp_all; (rw [Fin.lt_def]; simp; omega)

lemma kept_nodup (t : ℕ) : (kept q t).Nodup :=
  (kept_sorted q t).imp (fun h => ne_of_lt h)

lemma kept_succ_length (t : ℕ) (ht : t < k) :
    (kept q (t + 1)).length = (kept q t).length + (if Dup q ⟨t, ht⟩ then 0 else 1) := by
  simp only [kept, diteT ht, List.length_append]
  split_ifs <;> simp

lemma kept_succ_get (t : ℕ) (s : ℕ) (hs : s < (kept q t).length) :
    (kept q (t + 1))[s]'(by rw [kept]; simp; omega) = (kept q t)[s] := by
  simp only [kept]
  rw [List.getElem_append_left]

lemma kept_succ_last (t : ℕ) (ht : t < k) (hd : ¬Dup q ⟨t, ht⟩) :
    (kept q (t + 1))[(kept q t).length]'(by rw [kept_succ_length q t ht, iteF hd]; omega) =
      ⟨t, ht⟩ := by
  simp only [kept, diteT ht, iteF hd]
  simp

lemma kept_length_le (t : ℕ) : (kept q t).length ≤ k := by
  have := List.Nodup.length_le_card (kept_nodup q t)
  simpa using this

/-- The shore of a listed pair. -/
def shoreOf (x : T.TEdge × T.TEdge) : Finset (Fin n) := T.sub2 x.1 x.2

end Kept

section Nodes

variable {n m k : ℕ} (G : Multigraph (Fin n) (Fin m)) (T : RootedTree (Fin n))
  (samp : Finset (Fin m)) (q : Fin k → T.TEdge × T.TEdge)

/-- The candidate shores oriented away from the root. -/
abbrev LS : Finset (Finset (Fin n)) := candShores G T samp T.root

lemma candShores_root :
    LS G T samp = (family G T samp).image (fun x => T.sub2 x.1 x.2) := by
  unfold LS candShores
  ext A
  simp only [mem_image]
  constructor
  · rintro ⟨S, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (awayFrom_root_sub2 T x.1.2 x.2.2).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, awayFrom_root_sub2 T x.1.2 x.2.2⟩

variable {T} in
/-- The number of kept pairs. -/
abbrev nK : ℕ := (kept q k).length

variable {T} in
/-- The shore numbered `s`: the kept pairs' shores, then the universal set (last). -/
def nu (s : Fin (nK q + 1)) : Finset (Fin n) :=
  if h : (s : ℕ) < nK q then shoreOf ((q ((kept q k)[(s : ℕ)]))) else univ

variable {G T samp q}
variable (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
include hqi hqs

lemma q_mem (j : Fin k) : q j ∈ family G T samp := (hqs _).2 ⟨j, rfl⟩

lemma q_ne (j : Fin k) : ((q j).1 : Fin n) ≠ (q j).2 :=
  fun h => family_ne G (q_mem hqi hqs j) (Subtype.ext h)

lemma kept_shore_inj {s s' : ℕ} (hs : s < nK q) (hs' : s' < nK q)
    (h : shoreOf (q (kept q k)[s]) = shoreOf (q (kept q k)[s'])) : s = s' := by
  set j := (kept q k)[s]
  set j' := (kept q k)[s']
  have hj : ¬Dup q j := ((mem_kept q).1 (List.getElem_mem _)).2
  have hj' : ¬Dup q j' := ((mem_kept q).1 (List.getElem_mem _)).2
  have hjj : j = j' → s = s' := fun e => (List.Nodup.getElem_inj_iff (kept_nodup q k)).1 e
  rcases sub2_inj T (q j).1.2 (q j).2.2 (q_ne hqi hqs j) (q_ne hqi hqs j') h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply hjj; apply hqi
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · have hsw : q j = (q j').swap := Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact absurd ⟨j, hlt, hsw⟩ hj'
    · exact hjj heq
    · refine absurd ⟨j', hgt, ?_⟩ hj
      rw [hsw]; simp

lemma kept_cover {x : T.TEdge × T.TEdge} (hx : x ∈ family G T samp) :
    ∃ s, ∃ hs : s < nK q, shoreOf (q (kept q k)[s]) = T.sub2 x.1 x.2 := by
  obtain ⟨j, rfl⟩ := (hqs x).1 hx
  have hmem : ∀ j0 : Fin k, ¬Dup q j0 → ∃ s, ∃ hs : s < nK q, (kept q k)[s] = j0 := by
    intro j0 hd
    obtain ⟨s, hs, he⟩ := List.mem_iff_getElem.1 ((mem_kept q).2 ⟨j0.2, hd⟩)
    exact ⟨s, hs, he⟩
  by_cases hd : Dup q j
  · obtain ⟨j', hlt, hsw⟩ := hd
    have hd' : ¬Dup q j' := by
      rintro ⟨i, hi, hi'⟩
      rw [hsw] at hi'
      simp only [Prod.swap_swap] at hi'
      have := hqi hi'
      rw [this] at hi
      exact absurd (hi.trans hlt) (lt_irrefl _)
    obtain ⟨s, hs, he⟩ := hmem j' hd'
    refine ⟨s, hs, ?_⟩
    rw [he, shoreOf, hsw]
    exact sub2_comm T _ _
  · obtain ⟨s, hs, he⟩ := hmem j hd
    exact ⟨s, hs, by rw [he]; rfl⟩

lemma nu_mem (s : Fin (nK q + 1)) : nu q s ∈ fam (LS G T samp) := by
  unfold nu
  split_ifs with h
  · apply mem_insert_of_mem
    rw [candShores_root]
    exact mem_image.2 ⟨_, q_mem hqi hqs _, rfl⟩
  · exact univ_mem_fam

lemma nu_ne_univ {s : ℕ} (hs : s < nK q) : shoreOf (q (kept q k)[s]) ≠ univ := by
  intro h
  have := root_not_mem_sub2 T (q (kept q k)[s]).1.2 (q (kept q k)[s]).2.2
  rw [shoreOf] at h
  rw [h] at this
  exact this (mem_univ _)

lemma nu_inj : Function.Injective (nu q) := by
  intro s s' h
  unfold nu at h
  split_ifs at h with h1 h2 h2
  · exact Fin.ext (kept_shore_inj hqi hqs h1 h2 h)
  · exact absurd h (nu_ne_univ hqi hqs h1)
  · exact absurd h.symm (nu_ne_univ hqi hqs h2)
  · exact Fin.ext (by have := s.2; have := s'.2; omega)

lemma nu_surj {A : Finset (Fin n)} (hA : A ∈ fam (LS G T samp)) : ∃ s, nu q s = A := by
  rcases mem_insert.1 hA with rfl | hA
  · refine ⟨⟨nK q, by omega⟩, ?_⟩
    unfold nu; simp
  · rw [candShores_root] at hA
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hA
    obtain ⟨s, hs, he⟩ := kept_cover hqi hqs hx
    exact ⟨⟨s, by omega⟩, by unfold nu; simp only [hs, ↓reduceDIte]; exact he⟩

/-- The shore numbering as a map into the hierarchy's members. -/
def nuSub (s : Fin (nK q + 1)) : {A // A ∈ fam (LS G T samp)} := ⟨nu q s, nu_mem hqi hqs s⟩

lemma nuSub_bij : Function.Bijective (nuSub hqi hqs) :=
  ⟨fun s s' h => nu_inj hqi hqs (congrArg Subtype.val h),
   fun ⟨A, hA⟩ => by obtain ⟨s, hs⟩ := nu_surj hqi hqs hA; exact ⟨s, Subtype.ext hs⟩⟩

/-- **The machine's numbering of the hierarchy nodes** against `famTree`'s numbering. -/
def eNum : Fin (nK q + 1) ≃ Fin (hN (LS G T samp)) :=
  (Equiv.ofBijective _ (nuSub_bij hqi hqs)).trans (hEnc (LS G T samp)).symm

lemma nodeSet_eNum (s : Fin (nK q + 1)) : nodeSet (LS G T samp) (eNum hqi hqs s) = nu q s := by
  simp [eNum, nodeSet, nuSub]

lemma hN_eq : hN (LS G T samp) = nK q + 1 := by
  have := Fintype.card_congr (eNum hqi hqs)
  simpa using this.symm

end Nodes

section Hier

variable {n m k : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
  {samp : Finset (Fin m)} {q : Fin k → T.TEdge × T.TEdge}
variable (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
variable (hL : Laminar (LS G T samp))

/-- **The hierarchy tree in the machine's numbering** (`famTree` relabelled by `eNum`). -/
def mTree : RootedTree (Fin (nK q + 1)) :=
  relabel (famTree (LS G T samp) hL (candShores_nonempty_mem G)) (eNum hqi hqs)

variable (q) in
/-- The shores as bitmaps over element numbers, as read by the hierarchy program. -/
def bitS (j : ℕ) : Finset ℕ :=
  if h : j < nK q + 1 then (nu q ⟨j, h⟩).map Fin.valEmbedding else ∅

include hqi hqs

lemma bitS_eq (j : ℕ) (hj : j < nK q + 1) :
    bitS q j = Hierarchy.encS (LS G T samp) (eNum hqi hqs ⟨j, hj⟩) := by
  rw [Hierarchy.encS_fin, nodeSet_eNum]; simp [bitS, hj]

include hL in
lemma fam_bitS (hn : 0 < n) : Hierarchy.Fam (nK q + 1) n (bitS q) := by
  have hF := Hierarchy.fam_encS hL (candShores_nonempty_mem G) hn
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun a ha b hb => ?_, fun a ha b hb hab => ?_⟩
  · rw [bitS_eq hqi hqs j hj]; exact hF.sub _ (eNum hqi hqs ⟨j, hj⟩).2
  · rw [bitS_eq hqi hqs j hj]; exact hF.ne _ (eNum hqi hqs ⟨j, hj⟩).2
  · rw [bitS_eq hqi hqs a ha, bitS_eq hqi hqs b hb]
    exact hF.lam _ (eNum hqi hqs ⟨a, ha⟩).2 _ (eNum hqi hqs ⟨b, hb⟩).2
  · rw [bitS_eq hqi hqs a ha, bitS_eq hqi hqs b hb] at hab
    have h1 := hF.inj _ (eNum hqi hqs ⟨a, ha⟩).2 _ (eNum hqi hqs ⟨b, hb⟩).2 hab
    have h2 := (eNum hqi hqs).injective (Fin.ext h1)
    exact congrArg Fin.val h2

include hL in
/-- **The hierarchy program's output is `mTree`'s parent.** -/
lemma parent_of_spec {i q0 : ℕ} (hi : i < nK q + 1)
    (h : Hierarchy.Spec (nK q + 1) (bitS q) i q0) :
    q0 = ((mTree hqi hqs hL).parent ⟨i, hi⟩ : ℕ) := by
  obtain ⟨hq0, h⟩ := h
  set e := eNum hqi hqs
  have hS : ∀ j (hj : j < nK q + 1), bitS q j = Hierarchy.encS (LS G T samp) (e ⟨j, hj⟩) :=
    fun j hj => bitS_eq hqi hqs j hj
  have hspec : Hierarchy.Spec (hN (LS G T samp)) (Hierarchy.encS (LS G T samp)) (e ⟨i, hi⟩) (e ⟨q0, hq0⟩) := by
    refine ⟨(e ⟨q0, hq0⟩).2, ?_⟩
    rw [hS i hi, hS q0 hq0] at h
    rcases h with ⟨rfl, hno⟩ | ⟨hss, hmin⟩
    · refine Or.inl ⟨rfl, fun j hj hs => ?_⟩
      set j' := e.symm ⟨j, hj⟩
      have := hno j' j'.2
      rw [hS j' j'.2] at this
      apply this
      have : e ⟨(j' : ℕ), j'.2⟩ = ⟨j, hj⟩ := by simp [j']
      rw [this]; exact hs
    · refine Or.inr ⟨hss, fun j hj hs => ?_⟩
      set j' := e.symm ⟨j, hj⟩
      have hj'e : e ⟨(j' : ℕ), j'.2⟩ = ⟨j, hj⟩ := by simp [j']
      have := hmin j' j'.2
      rw [hS j' j'.2, hj'e] at this
      exact this hs
  have hp := Hierarchy.spec_parent hL (candShores_nonempty_mem G) (e ⟨i, hi⟩) hspec
  have hp' : e ⟨q0, hq0⟩ =
      (famTree (LS G T samp) hL (candShores_nonempty_mem G)).parent (e ⟨i, hi⟩) := Fin.ext hp
  show q0 = (e.symm ((famTree (LS G T samp) hL (candShores_nonempty_mem G)).parent
    (e ⟨i, hi⟩)) : ℕ)
  rw [← hp']; simp

/-! #### Homes -/

/-- `s` is the machine's home of the pair `x, y`: a node containing both, of least size. -/
def IsHome (x y : Fin n) (s : Fin (nK q + 1)) : Prop :=
  x ∈ nu q s ∧ y ∈ nu q s ∧ ∀ s', x ∈ nu q s' → y ∈ nu q s' → (nu q s).card ≤ (nu q s').card

include hL in
lemma isHome_pick {x y : Fin n} {s : Fin (nK q + 1)} (h : IsHome (q := q) x y s) :
    nu q s = pick ((fam (LS G T samp)).filter fun B => x ∈ B ∧ y ∈ B) := by
  set F := (fam (LS G T samp)).filter fun B => x ∈ B ∧ y ∈ B
  have hne : F.Nonempty := ⟨univ, mem_filter.2 ⟨univ_mem_fam, mem_univ _, mem_univ _⟩⟩
  obtain ⟨hP, hPmin⟩ := pick_spec hne
  obtain ⟨hPf, hxP, hyP⟩ := mem_filter.1 hP
  obtain ⟨s', hs'⟩ := nu_surj hqi hqs hPf
  have h1 : (nu q s).card ≤ (pick F).card := by rw [← hs']; exact h.2.2 s' (hs' ▸ hxP) (hs' ▸ hyP)
  have h2 : (pick F).card ≤ (nu q s).card :=
    hPmin _ (mem_filter.2 ⟨nu_mem hqi hqs s, h.1, h.2.1⟩)
  rcases laminar_fam hL _ (nu_mem hqi hqs s) _ hPf with h3 | h3 | h3
  · exact eq_of_subset_of_card_le h3 h2
  · exact (eq_of_subset_of_card_le h3 h1).symm
  · exact absurd hxP (disjoint_left.1 h3 h.1)

include hL in
lemma vHome_of {x : Fin n} {s : Fin (nK q + 1)} (h : IsHome (q := q) x x s) :
    vHome (LS G T samp) x = nu q s := by
  rw [isHome_pick hqi hqs hL h, vHome, containing]
  congr 1; ext B; simp

include hL in
lemma eHome_of {a : Fin m} {s : Fin (nK q + 1)}
    (h : IsHome (q := q) (G.ends a).1 (G.ends a).2 s) :
    eHome (LS G T samp) G a = nu q s := by
  rw [isHome_pick hqi hqs hL h, eHome, pairCont]

omit hqi hqs in
variable (G) in
/-- The change made by edge `a` to the value of node `s` (two additions, two subtractions). -/
def delta (h1 h2 h3 : Fin m → Fin (nK q + 1)) (a : Fin m) (s : Fin (nK q + 1)) : ℝ :=
  (if h1 a = s then G.cap a else 0) + (if h2 a = s then G.cap a else 0) -
    (if h3 a = s then G.cap a else 0) - (if h3 a = s then G.cap a else 0)

include hL in
/-- **The accumulated edge changes are the home values.** -/
theorem homeVal_eq (hv : Fin n → Fin (nK q + 1)) (he : Fin m → Fin (nK q + 1))
    (hvH : ∀ x, IsHome (q := q) x x (hv x)) (heH : ∀ a, IsHome (q := q) (G.ends a).1 (G.ends a).2 (he a))
    (s : Fin (nK q + 1)) :
    homeVal (LS G T samp) G (eNum hqi hqs s) =
      ∑ a, delta G (fun a => hv (G.ends a).1) (fun a => hv (G.ends a).2) he a s := by
  have hvE : ∀ v, vHome (LS G T samp) v = nodeSet (LS G T samp) (eNum hqi hqs s) ↔ hv v = s := by
    intro v; rw [vHome_of hqi hqs hL (hvH v), nodeSet_eNum]
    exact (nu_inj hqi hqs).eq_iff
  have heE : ∀ a, eHome (LS G T samp) G a = nodeSet (LS G T samp) (eNum hqi hqs s) ↔ he a = s := by
    intro a; rw [eHome_of hqi hqs hL (heH a), nodeSet_eNum]
    exact (nu_inj hqi hqs).eq_iff
  unfold homeVal
  simp only [hvE, heE]
  rw [sum_filter, sum_filter]
  have inner : ∀ a : Fin m, ∑ v, (if hv v = s then G.cap a * ((if (G.ends a).1 = v then (1 : ℝ)
      else 0) + (if (G.ends a).2 = v then 1 else 0)) else 0) =
      (if hv (G.ends a).1 = s then G.cap a else 0) + (if hv (G.ends a).2 = s then G.cap a else 0) := by
    intro a
    have : ∀ v, (if hv v = s then G.cap a * ((if (G.ends a).1 = v then (1 : ℝ) else 0) +
        (if (G.ends a).2 = v then 1 else 0)) else 0) =
        (if (G.ends a).1 = v then (if hv v = s then G.cap a else 0) else 0) +
        (if (G.ends a).2 = v then (if hv v = s then G.cap a else 0) else 0) := by
      intro v; split_ifs <;> ring
    rw [sum_congr rfl (fun v _ => this v), sum_add_distrib, sum_ite_eq, sum_ite_eq]
    simp
  have h1 : ∑ v, (if hv v = s then wdeg G v else 0) =
      ∑ a, ((if hv (G.ends a).1 = s then G.cap a else 0) +
        (if hv (G.ends a).2 = s then G.cap a else 0)) := by
    unfold wdeg
    rw [← sum_congr rfl (fun a _ => inner a), sum_comm]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [h1, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold delta
  ring

/-! #### The final value -/

lemma subtree_mTree (x : Fin (nK q + 1)) :
    ∑ u ∈ univ.filter (fun u => (mTree hqi hqs hL).Anc u x),
        homeVal (LS G T samp) G (eNum hqi hqs u) = G.cutCap (nu q x) := by
  set e := eNum hqi hqs
  set F := famTree (LS G T samp) hL (candShores_nonempty_mem G)
  have : ∑ u ∈ univ.filter (fun u => (mTree hqi hqs hL).Anc u x),
      homeVal (LS G T samp) G (e u) =
      ∑ u ∈ univ.filter (fun u => F.Anc u (e x)), homeVal (LS G T samp) G u := by
    rw [sum_filter, sum_filter]
    simp only [mTree, relabel_anc]
    exact e.sum_comp (fun u => if F.Anc u (e x) then homeVal (LS G T samp) G u else 0)
  rw [this, subtree_homeVal hL (candShores_nonempty_mem G) G (e x), nodeSet_eNum]

theorem inf_mTree {W : Type*} [Fintype W] [DecidableEq W] (π : Fin n → W)
    (hsurj : Function.Surjective π) (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w)
    (h : (family G T samp).Nonempty) :
    (univ.filter fun x => x ≠ (mTree hqi hqs hL).root).inf
        (fun x => ((G.cutCap (nu q x) : ℝ) : WithTop ℝ)) =
      (((family G T samp).inf' h fun x => G.cutCap (T.sub2 x.1 x.2) : ℝ) : WithTop ℝ) := by
  set e := eNum hqi hqs
  set F := famTree (LS G T samp) hL (candShores_nonempty_mem G)
  have hLne : (LS G T samp).Nonempty := by
    unfold LS candShores; exact (h.image _).image _
  have hmap : (univ.filter fun x => x ≠ (mTree hqi hqs hL).root).map e.toEmbedding =
      univ.filter fun y => y ≠ F.root := by
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩ h'
      apply hx
      show x = e.symm F.root
      rw [← h']; simp
    · intro hy
      refine ⟨e.symm y, fun h' => hy ?_, by simp⟩
      have : e (e.symm y) = e (e.symm F.root) := by rw [h']; rfl
      simpa using this
  have h1 : (univ.filter fun x => x ≠ (mTree hqi hqs hL).root).inf
        (fun x => ((G.cutCap (nu q x) : ℝ) : WithTop ℝ)) =
      (univ.filter fun y => y ≠ F.root).inf
        (fun y => ((G.cutCap (nodeSet (LS G T samp) y) : ℝ) : WithTop ℝ)) := by
    rw [← hmap, inf_map]
    congr 1; ext x; simp [e, nodeSet_eNum]
  have hfam := family_min_eq G π hsurj hπ T.root h
  rw [h1]
  have key : (univ.filter fun y => y ≠ F.root).inf
      (fun y => ((G.cutCap (nodeSet (LS G T samp) y) : ℝ) : WithTop ℝ)) =
      (((LS G T samp).inf' hLne G.cutCap : ℝ) : WithTop ℝ) := by
    rw [coe_inf']
    exact (inf_image _ (nodeSet (LS G T samp)) (WithTop.some ∘ G.cutCap)).symm.trans
      (congrArg (fun s => s.inf (WithTop.some ∘ G.cutCap))
        (image_nonroot hL (candShores_nonempty_mem G) (univ_not_mem_candShores G T.root)))
  rw [key]
  congr 1
  exact (evalCut_min G hfam.1 hLne).symm.trans hfam.2.2.2

end Hier

/-! ### (B) Exact-state program logic helpers -/

section Exact

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem X_of {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : ∀ st, P st → Triple w p ω (· = st) s Q B) : Triple w p ω P s Q B :=
  fun st hP => h st hP st rfl

theorem X_assign {st : State} {r : ℕ} {e : Expr} {v : ℕ} (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.assign r e)
      (fun o st' => o = .normal ∧ st' = { st with regs := Function.update st.regs r v })
      (e.size + 1) :=
  triple_conseq (triple_assign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_store {st : State} {a e : Expr} {x v : ℕ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.store a e)
      (fun o st' => o = .normal ∧
        st' = { st with mem := Function.update st.mem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_store a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_rstore {st : State} {a : Expr} {e : RExpr} {x : ℕ} {v : ℝ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.rstore a e)
      (fun o st' => o = .normal ∧
        st' = { st with rmem := Function.update st.rmem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_rstore a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem X_seq {st st₁ : State} {s t : Stmt} {Q : Outcome → State → Prop} {B₁ B₂ : ℕ}
    (h₁ : Triple w p ω (· = st) s (fun o x => o = .normal ∧ x = st₁) B₁)
    (h₂ : Triple w p ω (· = st₁) t Q B₂) : Triple w p ω (· = st) (.seq s t) Q (B₁ + B₂ + 1) :=
  triple_seq h₁ h₂

theorem X_condT {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B v : ℕ}
    (he : e.eval w st = some v) (hv : v ≠ 0) (hs : Triple w p ω (· = st) s Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have ht : Triple w p ω (fun x => x = st ∧ e.eval w x = some 0) t Q 0 := by
    rintro x ⟨rfl, h0⟩; rw [he] at h0; exact absurd (Option.some_injective _ h0) hv
  have := triple_cond (Q := Q) (triple_conseq hs (fun x hx => hx.1) (fun _ _ h => h) le_rfl) ht
    (fun x hx => ⟨v, hx ▸ he⟩)
  simpa using this

theorem X_condF {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (he : e.eval w st = some 0) (ht : Triple w p ω (· = st) t Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have hs : Triple w p ω (fun x => x = st ∧ ∃ v, e.eval w x = some v ∧ v ≠ 0) s Q 0 := by
    rintro x ⟨rfl, v, hv, hv0⟩; rw [he] at hv; exact absurd (Option.some_injective _ hv).symm hv0
  have := triple_cond (Q := Q) hs (triple_conseq ht (fun x hx => hx.1) (fun _ _ h => h) le_rfl)
    (fun x hx => ⟨0, hx ▸ he⟩)
  simpa using this

theorem X_nop {st : State} :
    Triple w p ω (· = st) .nop (fun o x => o = .normal ∧ x = st) 1 :=
  triple_conseq (triple_nop _) (fun _ hx => ⟨rfl, hx⟩) (fun _ _ h => h) le_rfl

theorem X_fin {st st' : State} {s : Stmt} {Q : Outcome → State → Prop} {B B' : ℕ}
    (h : Triple w p ω (· = st) s (fun o x => o = .normal ∧ x = st') B) (hQ : Q .normal st')
    (hB : B ≤ B') : Triple w p ω (· = st) s Q B' :=
  triple_conseq h (fun _ h => h) (fun _ _ ⟨ho, hx⟩ => ho ▸ hx ▸ hQ) hB

lemma or01 (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 1 else 0) ||| (if Q then 1 else 0) : ℕ) = if P ∨ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, ↓reduceIte, or_self, or_true,
    or_false] <;> rfl

lemma xor01 (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 1 else 0) ^^^ (if Q then 1 else 0) : ℕ) = if ¬(P ↔ Q) then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, ↓reduceIte, iff_self,
    not_true_eq_false, iff_false, not_false_eq_true, false_iff] <;> rfl

/-! #### Compositional evaluation lemmas -/

lemma ev_reg {st : State} (r : ℕ) : (Expr.reg r).eval w st = some (st.regs r) := rfl

lemma ev_const {st : State} {c : ℕ} (h : c < 2 ^ w) : (Expr.const c).eval w st = some c := by
  simp [Expr.eval, h]

lemma ev_load {st : State} {a : Expr} {x : ℕ} (ha : a.eval w st = some x) :
    (Expr.load a).eval w st = some (st.mem x) := by
  simp [Expr.eval, ha]

lemma ev_bin {st : State} {op : BinOp} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : op.eval x y < 2 ^ w) :
    (Expr.bin op a b).eval w st = some (op.eval x y) := by
  simp [Expr.eval, ha, hb, h]

lemma ev_add {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : x + y < 2 ^ w) :
    (Expr.bin .add a b).eval w st = some (x + y) := ev_bin ha hb h

lemma ev_sub {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : x < 2 ^ w) :
    (Expr.bin .sub a b).eval w st = some (x - y) := ev_bin ha hb (by simp [BinOp.eval]; omega)

lemma ev_mul {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : x * y < 2 ^ w) :
    (Expr.bin .mul a b).eval w st = some (x * y) := ev_bin ha hb h

lemma ev_eq {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (hw : 1 < 2 ^ w) :
    (Expr.bin .eq a b).eval w st = some (if x = y then 1 else 0) :=
  ev_bin ha hb (by simp only [BinOp.eval]; split_ifs <;> omega)

lemma ev_lt {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (hw : 1 < 2 ^ w) :
    (Expr.bin .lt a b).eval w st = some (if x < y then 1 else 0) :=
  ev_bin ha hb (by simp only [BinOp.eval]; split_ifs <;> omega)

lemma ev_or {st : State} {a b : Expr} {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : a.eval w st = some (if P then 1 else 0)) (hb : b.eval w st = some (if Q then 1 else 0))
    (hw : 1 < 2 ^ w) : (Expr.bin .or a b).eval w st = some (if P ∨ Q then 1 else 0) := by
  have := ev_bin (op := .or) ha hb (by simp only [BinOp.eval, or01]; split_ifs <;> omega)
  simpa only [BinOp.eval, or01] using this

lemma ev_xor {st : State} {a b : Expr} {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : a.eval w st = some (if P then 1 else 0)) (hb : b.eval w st = some (if Q then 1 else 0))
    (hw : 1 < 2 ^ w) : (Expr.bin .xor a b).eval w st = some (if ¬(P ↔ Q) then 1 else 0) := by
  have := ev_bin (op := .xor) ha hb (by simp only [BinOp.eval, xor01]; split_ifs <;> omega)
  simpa only [BinOp.eval, xor01] using this

lemma mul01 (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 1 else 0) * (if Q then 1 else 0) : ℕ) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma ev_and {st : State} {a b : Expr} {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : a.eval w st = some (if P then 1 else 0)) (hb : b.eval w st = some (if Q then 1 else 0))
    (hw : 1 < 2 ^ w) : (Expr.bin .mul a b).eval w st = some (if P ∧ Q then 1 else 0) := by
  rw [ev_mul ha hb (by rw [mul01]; split_ifs <;> omega), mul01]

lemma rev_load {st : State} {a : Expr} {x : ℕ} (ha : a.eval w st = some x) :
    (RExpr.load a).eval w st = some (st.rmem x) := by
  simp [RExpr.eval, ha]

lemma rev_add {st : State} {a b : RExpr} {x y : ℝ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) : (RExpr.add a b).eval w st = some (x + y) := by
  simp [RExpr.eval, ha, hb]

lemma rev_sub {st : State} {a b : RExpr} {x y : ℝ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) : (RExpr.sub a b).eval w st = some (x - y) := by
  simp [RExpr.eval, ha, hb]

lemma upd_upd_comm (f : ℕ → ℕ) {a b : ℕ} (hab : a ≠ b) (x y z : ℕ) :
    Function.update (Function.update (Function.update f a x) b y) a z =
      Function.update (Function.update f a z) b y := by
  ext i; simp only [Function.update_apply]; split_ifs <;> simp_all

end Exact

/-! ### (C) The climbing loop -/

section ClimbProg

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Address of the parent of the vertex in register `y` (register `23` holds the base). -/
def eParAt (y : ℕ) : Expr := .load (.bin .add (.reg 23) (.reg y))

/-- One climbing step towards the vertex in register `E` (current vertex in `16`, counter `17`). -/
def climbBody (E : ℕ) : Stmt :=
  .seq (.cond (.bin .or (.bin .eq (.reg 16) (.reg E)) (.bin .eq (eParAt 16) (.reg 16))) .nop
      (.assign 16 (eParAt 16)))
    (.assign 17 (.bin .sub (.reg 17) (.const 1)))

/-- `n` climbing steps (the counter in register `17`). -/
def climb (E : ℕ) : Stmt := .loop (.reg 17) (climbBody E)

/-- The state of the climb with `r` steps remaining. -/
def climbSt (n : ℕ) (T : RootedTree (Fin n)) (st : State) (x e : Fin n) (r : ℕ) : State :=
  { st with regs := Function.update (Function.update st.regs 16
      ((gstep T e)^[n - r] x : Fin n)) 17 r }

theorem climb_triple {n : ℕ} (T : RootedTree (Fin n)) {PB E : ℕ} (hE16 : E ≠ 16)
    (hE17 : E ≠ 17) (x e : Fin n) (st : State) (hw : PB + n + 2 < 2 ^ w)
    (h23 : st.regs 23 = PB) (hEe : st.regs E = e) (h16 : st.regs 16 = x) (h17 : st.regs 17 = n)
    (hpar : ∀ v : Fin n, st.mem (PB + v) = T.parent v) :
    Triple w p ω (· = st) (climb E) (fun o st' => o = .normal ∧ st' = climbSt n T st x e 0)
      (n * 26 + 2) := by
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have h0 : st = climbSt n T st x e n := by
    unfold climbSt
    rw [Nat.sub_self, Function.iterate_zero_apply]
    cases st; simp only at h16 h17 ⊢
    congr 1
    ext i; simp only [Function.update_apply]; split_ifs <;> simp_all
  have hbody : ∀ r, Triple w p ω (fun s => s = climbSt n T st x e (r + 1) ∧ r + 1 ≤ n)
      (climbBody E) (fun o s => o = .normal ∧ (s = climbSt n T st x e r ∧ r ≤ n)) 23 := by
    intro r
    apply X_of
    rintro s ⟨rfl, hr⟩
    set y := (gstep T e)^[n - (r + 1)] x with hy
    have hstep : (gstep T e)^[n - r] x = gstep T e y := by
      rw [show n - r = (n - (r + 1)) + 1 by omega, Function.iterate_succ_apply']
    set s0 := climbSt n T st x e (r + 1) with hs0
    have r16 : s0.regs 16 = y := by simp [hs0, climbSt, hy]
    have r17 : s0.regs 17 = r + 1 := by simp [hs0, climbSt]
    have rE : s0.regs E = e := by simp [hs0, climbSt, hE16, hE17, hEe]
    have r23 : s0.regs 23 = PB := by simp [hs0, climbSt, h23]
    have hyl : (y : ℕ) < n := y.2
    have hpy : s0.mem (PB + y) = T.parent y := hpar y
    have b1 : PB + (y : ℕ) < 2 ^ w := by omega
    have hgy : gstep T e y = if (y = e ∨ T.parent y = y) then y else T.parent y := rfl
    have hevp : Expr.eval w s0 (eParAt 16) = some (T.parent y : ℕ) := by
      unfold eParAt; rw [ev_load (ev_add (ev_reg 23) (ev_reg 16) (by rw [r23, r16]; exact b1)),
        r23, r16, hpy]
    have hev : Expr.eval w s0
        (.bin .or (.bin .eq (.reg 16) (.reg E)) (.bin .eq (eParAt 16) (.reg 16))) =
        some (if (y = e ∨ T.parent y = y) then 1 else 0) := by
      have := ev_or (ev_eq (ev_reg (w := w) (st := s0) 16) (ev_reg E) hw1)
        (ev_eq hevp (ev_reg 16) hw1) hw1
      rw [this, r16, rE]
      simp only [Fin.val_inj]
    have hfin : ∀ v : ℕ, v = ((gstep T e y : Fin n) : ℕ) →
        ({ s0 with regs := Function.update (Function.update s0.regs 16 v) 17 r } : State) =
          climbSt n T st x e r := by
      intro v hv
      subst hv
      rw [hs0]
      unfold climbSt
      rw [hstep]
      congr 1
      funext i; simp only [Function.update_apply]; split_ifs <;> rfl
    have hsub : ∀ v : ℕ, Expr.eval w { s0 with regs := Function.update s0.regs 16 v }
        (.bin .sub (.reg 17) (.const 1)) = some r := by
      intro v
      rw [ev_sub (ev_reg 17) (ev_const hw1) (by simp [r17]; omega)]
      simp [r17]
    by_cases hc : y = e ∨ T.parent y = y
    · have hg : gstep T e y = y := by rw [hgy, iteT hc]
      have hid : ({ s0 with regs := Function.update s0.regs 16 (y : ℕ) } : State) = s0 := by
        rw [← r16, Function.update_eq_self]
      refine X_fin (X_seq (X_condT (hev.trans (by rw [iteT hc])) one_ne_zero X_nop)
        (X_assign (r := 17) (v := r) ?_)) ⟨rfl, ?_, by omega⟩ (by simp [Expr.size, eParAt])
      · have := hsub y; rw [hid] at this; exact this
      · rw [← hfin y (by rw [hg])]
        conv_lhs => rw [← hid]
    · have hg : gstep T e y = T.parent y := by rw [hgy, iteF hc]
      refine X_fin (X_seq (X_condF (hev.trans (by rw [iteF hc])) (X_assign hevp))
        (X_assign (r := 17) (v := r) (hsub _))) ⟨rfl, hfin _ (by rw [hg]), by omega⟩
        (by simp [Expr.size, eParAt])
  have hloop := triple_loop (w := w) (p := p) (ω := ω)
    (I := fun r s => s = climbSt n T st x e r ∧ r ≤ n) (e := .reg 17) (b := 23)
    (fun r s hs => ⟨r + 1, by rw [hs.1]; simp [Expr.eval, climbSt], by omega⟩)
    (fun s hs => by rw [hs.1]; simp [Expr.eval, climbSt])
    hbody n
  refine triple_conseq hloop (fun s hs => ⟨hs.trans h0, le_rfl⟩) (fun o s h => ⟨h.1, h.2.1⟩)
    (by simp only [Expr.size]; omega)

end ClimbProg

/-! ### (D) A real-memory frame rule -/

section Frame

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `s` writes no real memory and calls no procedure (syntactic). -/
def noRW : Stmt → Bool
  | .rstore _ _ => false
  | .call _ _ _ => false
  | .seq s t => noRW s && noRW t
  | .cond _ s t => noRW s && noRW t
  | .loop _ b => noRW b
  | _ => true

theorem rmem_frame : ∀ (fuel : ℕ) (s : Stmt) (st : State) (o : Outcome) (st' : State) (c : ℕ),
    exec w p ω fuel s st = some (o, st', c) → noRW s = true → st'.rmem = st.rmem := by
  intro fuel
  induction fuel with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ fuel ih =>
    intro s st o st' c h hs
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | assign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | rassign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | rstore a e => simp [noRW] at hs
    | flip r =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | seq s t =>
      simp only [noRW, Bool.and_eq_true] at hs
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
          rw [ih t st1 _ _ _ h2 hs.2, ih s st _ _ _ h1 hs.1]
    | cond e s t =>
      simp only [noRW, Bool.and_eq_true] at hs
      rw [exec_cond_eq] at h
      split at h
      · simp at h
      · rename_i v hv
        split at h
        · simp at h
        · rename_i o1 st1 c1 h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          split_ifs at h1
          · exact ih t st _ _ _ h1 hs.2
          · exact ih s st _ _ _ h1 hs.1
    | loop e b =>
      simp only [noRW] at hs
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v hv
        split_ifs at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ h1 hs
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              rw [ih _ st1 _ _ _ h2 (by simpa [noRW] using hs), ih b st _ _ _ h1 hs]
    | call r f args => simp [noRW] at hs
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl

/-- **Real-memory frame rule.** -/
theorem triple_rframe {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω P s Q B) (hs : noRW s = true) (R : ℕ → ℝ) :
    Triple w p ω (fun st => P st ∧ st.rmem = R) s (fun o st => Q o st ∧ st.rmem = R) B := by
  rintro st ⟨hP, hR⟩
  obtain ⟨fuel, o, st', c, he, hQ, hc⟩ := h st hP
  exact ⟨fuel, o, st', c, he, ⟨hQ, (rmem_frame fuel s st o st' c he hs).trans hR⟩, hc⟩

lemma noRW_hierProg : noRW Hierarchy.hierProg = true := by decide

lemma noRW_topoProg : noRW TopoOrder.topoProg = true := by decide

end Frame

/-! ### (E) Memory layout and state predicates -/

section Layout

variable {n m k : ℕ} (G : Multigraph (Fin n) (Fin m)) {T : RootedTree (Fin n)}
  (q : Fin k → T.TEdge × T.TEdge) (PB QB F0 CB EB RB : ℕ)

/-- Row `s` of the bitmap: the kept pairs' shores, then the universal set. -/
def rowSet (s : ℕ) : Finset (Fin n) :=
  if h : s < nK q then shoreOf (q ((kept q k)[s])) else univ

lemma nu_eq_rowSet (s : Fin (nK q + 1)) : nu q s = rowSet q s := rfl

/-- The layout of the input and of the work areas. -/
structure Lay (w : ℕ) : Prop where
  pb : PB + n ≤ F0
  qb : QB + 2 * k ≤ F0
  eb : EB + 2 * m ≤ F0
  f4 : 4 * (k + 1) ≤ F0
  cb : F0 + (k + 1) * n ≤ CB
  rb : 3 * (k + 1) + 1 ≤ RB
  hw : CB + RB + k + n + m + 4 < 2 ^ w
  hn : 0 < n

/-- The input: parameters in registers `20–29`; the tree's parent array; the listed candidate
pairs; the edge ends; the capacities (real memory). -/
def Inp (st : State) : Prop :=
  st.regs 20 = n ∧ st.regs 21 = m ∧ st.regs 22 = k ∧ st.regs 23 = PB ∧ st.regs 24 = QB ∧
    st.regs 26 = F0 ∧ st.regs 27 = CB ∧ st.regs 28 = EB ∧ st.regs 29 = RB ∧
    (∀ v : Fin n, st.mem (PB + v) = T.parent v) ∧
    (∀ j : Fin k, st.mem (QB + 2 * j) = (q j).1.1 ∧ st.mem (QB + 2 * j + 1) = (q j).2.1) ∧
    (∀ a : Fin m, st.mem (EB + 2 * a) = (G.ends a).1 ∧ st.mem (EB + 2 * a + 1) = (G.ends a).2) ∧
    (∀ a : Fin m, st.rmem (RB + a) = G.cap a)

/-- The first `c` bitmap rows are written. -/
def Rows (c : ℕ) (st : State) : Prop :=
  ∀ s < c, ∀ v : Fin n, st.mem (F0 + s * n + v) = if v ∈ rowSet q s then 1 else 0

/-- The first `c` cardinalities are written. -/
def Cards (c : ℕ) (st : State) : Prop := ∀ s < c, st.mem (CB + s) = (rowSet q s).card

variable {G q PB QB F0 CB EB RB}

lemma Inp_regs {st : State} (h : Inp G q PB QB F0 CB EB RB st) {r : ℕ} (hr : r < 20 ∨ 30 ≤ r)
    (v : ℕ) : Inp G q PB QB F0 CB EB RB { st with regs := Function.update st.regs r v } := by
  obtain ⟨h20, h21, h22, h23, h24, h26, h27, h28, h29, hP, hQ, hE, hR⟩ := h
  have ne : ∀ i, 20 ≤ i → i < 30 → Function.update st.regs r v i = st.regs i :=
    fun i h1 h2 => Function.update_of_ne (by omega) _ _
  exact ⟨(ne 20 (by omega) (by omega)).trans h20, (ne 21 (by omega) (by omega)).trans h21,
    (ne 22 (by omega) (by omega)).trans h22, (ne 23 (by omega) (by omega)).trans h23,
    (ne 24 (by omega) (by omega)).trans h24, (ne 26 (by omega) (by omega)).trans h26,
    (ne 27 (by omega) (by omega)).trans h27, (ne 28 (by omega) (by omega)).trans h28,
    (ne 29 (by omega) (by omega)).trans h29, hP, hQ, hE, hR⟩

lemma Inp_store {w : ℕ} {st : State} (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (h : Inp G q PB QB F0 CB EB RB st) {x : ℕ} (hx : F0 ≤ x) (v t : ℕ) :
    Inp G q PB QB F0 CB EB RB { st with mem := Function.update st.mem x v, touched := t } := by
  obtain ⟨h20, h21, h22, h23, h24, h26, h27, h28, h29, hP, hQ, hE, hR⟩ := h
  have hl1 := hl.pb; have hl2 := hl.qb; have hl3 := hl.eb
  refine ⟨h20, h21, h22, h23, h24, h26, h27, h28, h29, fun u => ?_, fun j => ?_, fun a => ?_, hR⟩
  · simp only; rw [Function.update_of_ne (by have := u.2; omega)]; exact hP u
  · simp only; rw [Function.update_of_ne (by have := j.2; omega),
      Function.update_of_ne (by have := j.2; omega)]; exact hQ j
  · simp only; rw [Function.update_of_ne (by have := a.2; omega),
      Function.update_of_ne (by have := a.2; omega)]; exact hE a

lemma Inp_rstore {st : State} (h : Inp G q PB QB F0 CB EB RB st) {x : ℕ} (hx : x < RB) (v : ℝ)
    (t : ℕ) :
    Inp G q PB QB F0 CB EB RB { st with rmem := Function.update st.rmem x v, touched := t } := by
  obtain ⟨h20, h21, h22, h23, h24, h26, h27, h28, h29, hP, hQ, hE, hR⟩ := h
  refine ⟨h20, h21, h22, h23, h24, h26, h27, h28, h29, hP, hQ, hE, fun a => ?_⟩
  simp only; rw [Function.update_of_ne (by omega)]; exact hR a

lemma row_addr_lt {s c v : ℕ} (hs : s < c) (hv : v < n) : s * n + v < c * n := by
  have : (s + 1) * n ≤ c * n := Nat.mul_le_mul_right n hs
  rw [add_mul, one_mul] at this; omega

lemma row_addr_le {s v : ℕ} (hs : s ≤ k) (hv : v < n) : s * n + v < (k + 1) * n :=
  row_addr_lt (by omega) hv

lemma Rows_store {st : State} {c : ℕ} (h : Rows q F0 c st) {x : ℕ} (hx : F0 + c * n ≤ x)
    (v t : ℕ) :
    Rows q F0 c { st with mem := Function.update st.mem x v, touched := t } := by
  intro s hs u
  simp only
  rw [Function.update_of_ne (by have := row_addr_lt hs u.2; omega)]
  exact h s hs u

lemma Cards_store {st : State} {c : ℕ} (h : Cards q CB c st) {x : ℕ} (hx : x < CB ∨ CB + c ≤ x)
    (v t : ℕ) :
    Cards q CB c { st with mem := Function.update st.mem x v, touched := t } := by
  intro s hs
  simp only
  rw [Function.update_of_ne (by omega)]
  exact h s hs

lemma rowSet_kept {j : ℕ} (hj : j < k) (hd : ¬Dup q ⟨j, hj⟩) :
    ∃ h : (kept q j).length < nK q, (kept q k)[(kept q j).length] = ⟨j, hj⟩ := by
  have hpre : ∀ t, j + 1 ≤ t → t ≤ k → ∃ h : (kept q j).length < (kept q t).length,
      (kept q t)[(kept q j).length] = ⟨j, hj⟩ := by
    intro t h1 h2
    induction t, h1 using Nat.le_induction with
    | base =>
      refine ⟨by rw [kept_succ_length q j hj, iteF hd]; omega, kept_succ_last q j hj hd⟩
    | succ t ht ih =>
      obtain ⟨hl, he⟩ := ih (by omega)
      refine ⟨by rw [kept_succ_length q t (by omega)]; split_ifs <;> omega, ?_⟩
      rw [kept_succ_get q t _ hl]; exact he
  exact hpre k (by omega) le_rfl

lemma rowSet_eq_shore {j : ℕ} (hj : j < k) (hd : ¬Dup q ⟨j, hj⟩) :
    rowSet q (kept q j).length = shoreOf (q ⟨j, hj⟩) := by
  obtain ⟨hl, he⟩ := rowSet_kept hj hd
  unfold rowSet; rw [diteT hl, he]

lemma kept_length_mono {j t : ℕ} (h : j ≤ t) : (kept q j).length ≤ (kept q t).length := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    refine ih.trans ?_
    simp only [kept, List.length_append]; omega

lemma rowSet_last : rowSet q (nK q) = univ := by unfold rowSet; simp

end Layout

/-! ### (F) Phase 1: duplicate scan, bitmap rows and cardinalities -/

section Phase1

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m k : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
  {q : Fin k → T.TEdge × T.TEdge} {PB QB F0 CB EB RB : ℕ}

/-- Address `QB + 2j` of the first tree edge of pair `j` (register `24` holds `QB`). -/
def aPairE (j : Expr) : Expr := .bin .add (.reg 24) (.bin .add j j)

/-- Address `QB + 2j + 1` of the second tree edge of pair `j`. -/
def aPairF (j : Expr) : Expr := .bin .add (aPairE j) (.const 1)

/-- `[j' < j] · [e_{j'} = f_j] · [f_{j'} = e_j]` (`j'` in register `12`, `j` in `10`,
`e_j, f_j` in `13, 14`). -/
def dupTest : Expr :=
  .bin .mul (.bin .lt (.reg 12) (.reg 10))
    (.bin .mul (.bin .eq (.load (aPairE (.reg 12))) (.reg 14))
      (.bin .eq (.load (aPairF (.reg 12))) (.reg 13)))

def dupBody : Stmt :=
  .seq (.assign 11 (.bin .or (.reg 11) dupTest)) (.assign 12 (.bin .add (.reg 12) (.const 1)))

/-- The duplicate scan over all listed pairs. -/
def dupLoop : Stmt := .loop (.bin .lt (.reg 12) (.reg 22)) dupBody

/-- The reversed pair was listed among the first `i` pairs, before `j`. -/
def DupFlag (q : Fin k → T.TEdge × T.TEdge) (j : Fin k) (i : ℕ) : Prop :=
  ∃ j' : Fin k, (j' : ℕ) < i ∧ j' < j ∧ q j' = (q j).swap

lemma dupFlag_succ (j : Fin k) (i : ℕ) (hi : i < k) :
    DupFlag q j (i + 1) ↔ DupFlag q j i ∨ (i < (j : ℕ) ∧
      ((((q ⟨i, hi⟩).1 : Fin n) : ℕ) = (((q j).2 : Fin n) : ℕ) ∧
        (((q ⟨i, hi⟩).2 : Fin n) : ℕ) = (((q j).1 : Fin n) : ℕ))) := by
  have hsw : ∀ j' : Fin k, q j' = (q j).swap ↔
      ((((q j').1 : Fin n) : ℕ) = (((q j).2 : Fin n) : ℕ) ∧
        (((q j').2 : Fin n) : ℕ) = (((q j).1 : Fin n) : ℕ)) := by
    intro j'
    constructor
    · intro h; rw [h]; simp
    · rintro ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext (Fin.ext h1)) (Subtype.ext (Fin.ext h2))
  constructor
  · rintro ⟨j', h1, h2, h3⟩
    rcases Nat.lt_or_ge (j' : ℕ) i with h | h
    · exact Or.inl ⟨j', h, h2, h3⟩
    · have : j' = ⟨i, hi⟩ := Fin.ext (by simp; omega)
      subst this
      exact Or.inr ⟨h2, (hsw _).1 h3⟩
  · rintro (⟨j', h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact ⟨j', by omega, h2, h3⟩
    · exact ⟨⟨i, hi⟩, by simp, h1, (hsw _).2 h2⟩

lemma dupFlag_all (j : Fin k) : DupFlag q j k ↔ Dup q j :=
  ⟨fun ⟨j', _, h2, h3⟩ => ⟨j', h2, h3⟩, fun ⟨j', h2, h3⟩ => ⟨j', j'.2, h2, h3⟩⟩

/-- The state of the duplicate scan after `i` pairs. -/
def dupSt (st0 : State) (i f : ℕ) : State :=
  { st0 with regs := Function.update (Function.update st0.regs 11 f) 12 i }

lemma pair_mem {st : State} (hI : Inp G q PB QB F0 CB EB RB st) (i : Fin k) :
    st.mem (QB + (i + i)) = (q i).1.1 ∧ st.mem (QB + (i + i) + 1) = (q i).2.1 := by
  rw [← two_mul]; exact hI.2.2.2.2.2.2.2.2.2.2.1 i

theorem dupLoop_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) (st0 : State)
    (hI : Inp G q PB QB F0 CB EB RB st0) (j : Fin k) (h10 : st0.regs 10 = j)
    (h13 : st0.regs 13 = (q j).1.1) (h14 : st0.regs 14 = (q j).2.1) (h11 : st0.regs 11 = 0)
    (h12 : st0.regs 12 = 0) :
    Triple w p ω (· = st0) dupLoop
      (fun o s => o = .normal ∧ s = dupSt st0 k (if Dup q j then 1 else 0)) (k * 40 + 4) := by
  have hw := hl.hw; have hqb := hl.qb; have hcb := hl.cb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have h22 : st0.regs 22 = k := hI.2.2.1
  have h24 : st0.regs 24 = QB := hI.2.2.2.2.1
  have hbody : ∀ r, Triple w p ω
      (fun s => s = dupSt st0 (k - (r + 1)) (if DupFlag q j (k - (r + 1)) then 1 else 0) ∧
        r + 1 ≤ k) dupBody
      (fun o s => o = .normal ∧
        (s = dupSt st0 (k - r) (if DupFlag q j (k - r) then 1 else 0) ∧ r ≤ k)) 34 := by
    intro r
    apply X_of
    rintro s ⟨rfl, hr⟩
    set i := k - (r + 1) with hi
    have hik : i < k := by omega
    set s0 := dupSt st0 i (if DupFlag q j i then 1 else 0) with hs0
    have r10 : s0.regs 10 = j := by simp [hs0, dupSt, h10]
    have r11 : s0.regs 11 = if DupFlag q j i then 1 else 0 := by simp [hs0, dupSt]
    have r12 : s0.regs 12 = i := by simp [hs0, dupSt]
    have r13 : s0.regs 13 = (q j).1.1 := by simp [hs0, dupSt, h13]
    have r14 : s0.regs 14 = (q j).2.1 := by simp [hs0, dupSt, h14]
    have r24 : s0.regs 24 = QB := by simp [hs0, dupSt, h24]
    obtain ⟨m1, m2⟩ := pair_mem hI ⟨i, hik⟩
    have eE : (aPairE (.reg 12)).eval w s0 = some (QB + (i + i)) := by
      unfold aPairE
      rw [ev_add (ev_reg 24) (ev_add (ev_reg 12) (ev_reg 12) (by rw [r12]; omega))
        (by rw [r24, r12]; omega), r24, r12]
    have eF : (aPairF (.reg 12)).eval w s0 = some (QB + (i + i) + 1) := by
      unfold aPairF; rw [ev_add eE (ev_const hw1) (by omega)]
    have eT : dupTest.eval w s0 = some (if (i < (j : ℕ) ∧
        ((((q ⟨i, hik⟩).1 : Fin n) : ℕ) = (((q j).2 : Fin n) : ℕ) ∧
          (((q ⟨i, hik⟩).2 : Fin n) : ℕ) = (((q j).1 : Fin n) : ℕ))) then 1 else 0) := by
      unfold dupTest
      have a1 := ev_lt (ev_reg (w := w) (st := s0) 12) (ev_reg 10) hw1
      rw [r12, r10] at a1
      have a2 := ev_eq (ev_load eE) (ev_reg 14) hw1
      rw [r14] at a2
      have a3 := ev_eq (ev_load eF) (ev_reg 13) hw1
      rw [r13] at a3
      have hm1 : s0.mem (QB + (i + i)) = (q ⟨i, hik⟩).1.1 := m1
      have hm2 : s0.mem (QB + (i + i) + 1) = (q ⟨i, hik⟩).2.1 := m2
      rw [hm1] at a2; rw [hm2] at a3
      exact ev_and a1 (ev_and a2 a3 hw1) hw1
    have eO := ev_or (ev_reg (w := w) (st := s0) 11 |>.trans (by rw [r11])) eT hw1
    rw [← if_congr (dupFlag_succ j i hik) rfl rfl] at eO
    have hsucc : i + 1 = k - r := by omega
    rw [hsucc] at eO
    refine X_fin (X_seq (X_assign eO) (X_assign (r := 12) (v := k - r) ?_)) ⟨rfl, ?_, by omega⟩
      (by simp [Expr.size, dupTest, aPairE, aPairF])
    · rw [ev_add (ev_reg 12) (ev_const hw1) (by simp; omega)]
      simp; omega
    · simp only [hs0, dupSt]
      congr 1
      funext x; simp only [Function.update_apply]; split_ifs <;> rfl
  have hloop := triple_loop (w := w) (p := p) (ω := ω)
    (I := fun r s => s = dupSt st0 (k - r) (if DupFlag q j (k - r) then 1 else 0) ∧ r ≤ k)
    (e := .bin .lt (.reg 12) (.reg 22)) (b := 34)
    (fun r s hs => ⟨1, by
        rw [hs.1, ev_lt (ev_reg 12) (ev_reg 22) hw1]
        simp [dupSt, h22]; omega, one_ne_zero⟩)
    (fun s hs => by
        rw [hs.1, ev_lt (ev_reg 12) (ev_reg 22) hw1]
        simp [dupSt, h22])
    hbody k
  have h0 : st0 = dupSt st0 (k - k) (if DupFlag q j (k - k) then 1 else 0) := by
    have : ¬DupFlag q j 0 := fun ⟨_, h, _⟩ => by omega
    rw [Nat.sub_self, iteF this]
    cases st0; simp only [dupSt] at h11 h12 ⊢
    congr 1
    funext x; simp only [Function.update_apply]; split_ifs <;> simp_all
  refine triple_conseq hloop (fun s hs => ⟨hs.trans h0, le_rfl⟩) (fun o s h => ⟨h.1, ?_⟩)
    (by simp only [Expr.size]; omega)
  rw [h.2.1, Nat.sub_zero, if_congr (dupFlag_all j) rfl rfl]

/-- Address `F0 + s·n + v` of bit `[v ∈ row s]` (registers `26 = F0`, `20 = n`). -/
def aBit (s v : Expr) : Expr := .bin .add (.bin .add (.reg 26) (.bin .mul s (.reg 20))) v

/-- Address `CB + s` of `|row s|` (register `27 = CB`). -/
def aCard (s : Expr) : Expr := .bin .add (.reg 27) s

/-- One vertex `v` (register `15`) of the row of the current pair (`e, f` in `13, 14`): two
climbs decide `v ⊑ e`, `v ⊑ f`; the bit `[v ∈ sub2 e f]` is stored in row `c` (register `30`) and
added to the count (register `19`). -/
def rowBody : Stmt :=
  .seq (.assign 16 (.reg 15)) (.seq (.assign 17 (.reg 20)) (.seq (climb 13)
  (.seq (.assign 18 (.bin .eq (.reg 16) (.reg 13)))
  (.seq (.assign 16 (.reg 15)) (.seq (.assign 17 (.reg 20)) (.seq (climb 14)
  (.seq (.assign 18 (.bin .xor (.reg 18) (.bin .eq (.reg 16) (.reg 14))))
  (.seq (.store (aBit (.reg 30) (.reg 15)) (.reg 18))
  (.seq (.assign 19 (.bin .add (.reg 19) (.reg 18)))
  (.assign 15 (.bin .add (.reg 15) (.const 1))))))))))))

def rowLoop : Stmt := .loop (.bin .lt (.reg 15) (.reg 20)) rowBody

lemma card_filter_fin_succ (S : Finset (Fin n)) (v : Fin n) :
    (S.filter fun u : Fin n => (u : ℕ) < v + 1).card =
      (S.filter fun u : Fin n => (u : ℕ) < v).card + if v ∈ S then 1 else 0 := by
  by_cases hv : v ∈ S
  · have : S.filter (fun u : Fin n => (u : ℕ) < v + 1) =
        insert v (S.filter fun u : Fin n => (u : ℕ) < v) := by
      ext u; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨hu, hlt⟩
        rcases Nat.lt_or_ge (u : ℕ) v with h | h
        · exact Or.inr ⟨hu, h⟩
        · exact Or.inl (Fin.ext (by omega))
      · rintro (rfl | ⟨hu, hlt⟩)
        · exact ⟨hv, by omega⟩
        · exact ⟨hu, by omega⟩
    rw [this, card_insert_of_notMem (by simp), iteT hv]
  · have : S.filter (fun u : Fin n => (u : ℕ) < v + 1) = S.filter fun u : Fin n => (u : ℕ) < v := by
      ext u; simp only [mem_filter]; constructor
      · rintro ⟨hu, hlt⟩
        refine ⟨hu, ?_⟩
        rcases Nat.lt_or_ge (u : ℕ) v with h | h
        · exact h
        · exact absurd (show u = v from Fin.ext (by omega)) (fun h' => hv (h' ▸ hu))
      · rintro ⟨hu, hlt⟩; exact ⟨hu, by omega⟩
    rw [this, iteF hv]; rfl

/-- The row loop's invariant with `r` vertices remaining: entry state `st0`, row `c`, pair `x`. -/
def RowI (n : ℕ) (T : RootedTree (Fin n)) (F0 : ℕ) (st0 : State) (c : ℕ)
    (x : T.TEdge × T.TEdge) (r : ℕ) (s : State) : Prop :=
  r ≤ n ∧ s.regs 15 = n - r ∧
    s.regs 19 = ((T.sub2 x.1 x.2).filter fun u : Fin n => (u : ℕ) < n - r).card ∧
    (∀ i, (i < 15 ∨ 19 < i) → s.regs i = st0.regs i) ∧ s.rmem = st0.rmem ∧
    (∀ a, (a < F0 + c * n ∨ F0 + c * n + n ≤ a) → s.mem a = st0.mem a) ∧
    (∀ v : Fin n, (v : ℕ) < n - r → s.mem (F0 + c * n + v) = if v ∈ T.sub2 x.1 x.2 then 1 else 0)

theorem rowBody_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) (st0 : State)
    (hI : Inp G q PB QB F0 CB EB RB st0) (c : ℕ) (hc : c ≤ k) (h30 : st0.regs 30 = c)
    (x : T.TEdge × T.TEdge) (h13 : st0.regs 13 = x.1.1) (h14 : st0.regs 14 = x.2.1) (r : ℕ) :
    Triple w p ω (RowI n T F0 st0 c x (r + 1)) rowBody
      (fun o s => o = .normal ∧ RowI n T F0 st0 c x r s) (n * 52 + 60) := by
  have hw := hl.hw; have hcb := hl.cb; have hpb := hl.pb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  apply X_of
  rintro s ⟨hr, h15, h19, hfr, hrm, hmf, hrow⟩
  have hvn : n - (r + 1) < n := by omega
  set v : Fin n := ⟨n - (r + 1), hvn⟩ with hv
  obtain ⟨h20, -, -, h23, -, h26, -, -, -, hP, -⟩ := hI
  have s20 : s.regs 20 = n := (hfr 20 (by omega)).trans h20
  have s23 : s.regs 23 = PB := (hfr 23 (by omega)).trans h23
  have s26 : s.regs 26 = F0 := (hfr 26 (by omega)).trans h26
  have s30 : s.regs 30 = c := (hfr 30 (by omega)).trans h30
  have s13 : s.regs 13 = x.1.1 := (hfr 13 (by omega)).trans h13
  have s14 : s.regs 14 = x.2.1 := (hfr 14 (by omega)).trans h14
  have sP : ∀ u : Fin n, s.mem (PB + u) = T.parent u := fun u =>
    (hmf _ (Or.inl (by have := u.2; omega))).trans (hP u)
  have hrowlt : c * n + (v : ℕ) < (k + 1) * n := row_addr_le hc v.2
  have bA : F0 + c * n + v < 2 ^ w := by omega
  have bn : n + 2 < 2 ^ w := by omega
  -- the climbs
  set s2 : State := { { s with regs := Function.update s.regs 16 v } with
    regs := Function.update (Function.update s.regs 16 v) 17 n } with hs2
  have c1 := climb_triple (w := w) (p := p) (ω := ω) T (E := 13) (by omega) (by omega) v x.1.1 s2
    (by omega) (by simp [hs2, s23]) (by simp [hs2, s13]) (by simp [hs2, hv]) (by simp [hs2]) sP
  set y1 := (gstep T x.1.1)^[n] v with hy1
  set s3 := climbSt n T s2 v x.1.1 0 with hs3
  set b1 : ℕ := if (y1 : ℕ) = x.1.1 then 1 else 0 with hb1
  set s4 : State := { s3 with regs := Function.update s3.regs 18 b1 } with hs4
  set s6 : State := { { s4 with regs := Function.update s4.regs 16 v } with
    regs := Function.update (Function.update s4.regs 16 v) 17 n } with hs6
  have c2 := climb_triple (w := w) (p := p) (ω := ω) T (E := 14) (by omega) (by omega) v x.2.1 s6
    (by omega) (by simp [hs6, hs4, hs3, climbSt, hs2, s23])
    (by simp [hs6, hs4, hs3, climbSt, hs2, s14]) (by simp [hs6, hv]) (by simp [hs6]) sP
  set y2 := (gstep T x.2.1)^[n] v with hy2
  set s7 := climbSt n T s6 v x.2.1 0 with hs7
  have hA1 : b1 = if T.Anc v x.1.1 then 1 else 0 := by
    have := gstep_iter_eq_iff T v x.1.1
    rw [Fintype.card_fin] at this
    simp only [hb1, hy1, Fin.val_inj, this]
  set bit : ℕ := if ¬(T.Anc v x.1.1 ↔ T.Anc v x.2.1) then 1 else 0 with hbit
  have hbitm : bit = if v ∈ T.sub2 x.1 x.2 then 1 else 0 := by
    simp only [hbit, mem_sub2_iff']
  set s8 : State := { s7 with regs := Function.update s7.regs 18 bit } with hs8
  have e8 : (Expr.bin .xor (.reg 18) (.bin .eq (.reg 16) (.reg 14))).eval w s7 = some bit := by
    have a1 : (Expr.reg 18).eval w s7 = some (if T.Anc v x.1.1 then 1 else 0) := by
      rw [ev_reg, ← hA1]; simp [hs7, climbSt, hs6, hs4]
    have a2 : (Expr.bin .eq (.reg 16) (.reg 14)).eval w s7 =
        some (if T.Anc v x.2.1 then 1 else 0) := by
      rw [ev_eq (ev_reg 16) (ev_reg 14) hw1]
      have r16 : s7.regs 16 = y2 := by simp [hs7, climbSt, hy2]
      have r14 : s7.regs 14 = x.2.1 := by simp [hs7, climbSt, hs6, hs4, hs3, hs2, s14]
      have := gstep_iter_eq_iff T v x.2.1
      rw [Fintype.card_fin] at this
      simp only [r16, r14, Fin.val_inj, hy2, this]
    exact ev_xor a1 a2 hw1
  have r8_15 : s8.regs 15 = v := by
    simp [hs8, hs7, climbSt, hs6, hs4, hs3, hs2, h15, hv]
  have r8_19 : s8.regs 19 = s.regs 19 := by
    simp [hs8, hs7, climbSt, hs6, hs4, hs3, hs2]
  have eA : (aBit (.reg 30) (.reg 15)).eval w s8 = some (F0 + c * n + v) := by
    have r26 : s8.regs 26 = F0 := by simp [hs8, hs7, climbSt, hs6, hs4, hs3, hs2, s26]
    have r30 : s8.regs 30 = c := by simp [hs8, hs7, climbSt, hs6, hs4, hs3, hs2, s30]
    have r20 : s8.regs 20 = n := by simp [hs8, hs7, climbSt, hs6, hs4, hs3, hs2, s20]
    unfold aBit
    rw [ev_add (ev_add (ev_reg 26) (ev_mul (ev_reg 30) (ev_reg 20) (by rw [r30, r20]; omega))
      (by rw [r26, r30, r20]; omega)) (ev_reg 15) (by rw [r26, r30, r20, r8_15]; omega),
      r26, r30, r20, r8_15]
  have r8_18 : s8.regs 18 = bit := by simp [hs8]
  have e18 : (Expr.reg 18).eval w s8 = some bit := by rw [ev_reg, r8_18]
  have hbit1 : bit ≤ 1 := by rw [hbit]; split_ifs <;> omega
  have hc19 : s.regs 19 ≤ n := by
    rw [h19]; exact (card_le_univ _).trans (by simp)
  have r3_16 : s3.regs 16 = y1 := by simp [hs3, climbSt, hy1]
  have r3_13 : s3.regs 13 = x.1.1 := by simp [hs3, climbSt, hs2, s13]
  refine X_fin (X_seq (X_assign (r := 16) (v := v) (by simp [ev_reg, h15, hv]))
    (X_seq (X_assign (r := 17) (v := n) (by simp [ev_reg, s20]))
    (X_seq c1
    (X_seq (X_assign (r := 18) (v := b1) ?_)
    (X_seq (X_assign (r := 16) (v := v) ?_)
    (X_seq (X_assign (r := 17) (v := n) ?_)
    (X_seq c2
    (X_seq (X_assign e8)
    (X_seq (X_store eA e18)
    (X_seq (X_assign (r := 19) (v := s.regs 19 + bit) ?_)
    (X_assign (r := 15) (v := (v : ℕ) + 1) ?_))))))))))) ?_ ?_
  · rw [ev_eq (ev_reg 16) (ev_reg 13) hw1, r3_16, r3_13]
  · simp [ev_reg, hs3, climbSt, hs2, h15, hv]
  · simp [ev_reg, hs3, climbSt, hs2, s20]
  · have r7 : s7.regs 19 = s.regs 19 := by simp [hs7, climbSt, hs6, hs4, hs3, hs2]
    dsimp only
    rw [ev_add (ev_reg 19) (ev_reg 18) (by simp [r7]; omega)]
    simp [r7]
  · have r7 : s7.regs 15 = v := by simp [hs7, climbSt, hs6, hs4, hs3, hs2, h15, hv]
    dsimp only
    rw [ev_add (ev_reg 15) (ev_const hw1) (by simp [r7]; omega)]
    simp [r7]
  · -- the invariant after the body
    have fr7 : ∀ i, (i < 15 ∨ 19 < i) → s7.regs i = s.regs i := by
      intro i hi
      have : i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 18 ∧ i ≠ 19 := by omega
      simp [hs7, climbSt, hs6, hs4, hs3, hs2, this]
    have rm7 : s7.rmem = s.rmem := by simp [hs7, climbSt, hs6, hs4, hs3, hs2]
    have mm7 : s7.mem = s.mem := by simp [hs7, climbSt, hs6, hs4, hs3, hs2]
    have hvr : (v : ℕ) + 1 = n - r := by simp only [hv]; omega
    refine ⟨rfl, by omega, by simp [hvr], ?_, fun i hi => ?_, by simp [rm7, hrm],
      fun a ha => ?_, fun u hu => ?_⟩
    · simp only [Function.update_apply]
      simp only [show (19 : ℕ) ≠ 15 by omega, ite_true, ite_false]
      rw [h19, hbitm, ← hvr, card_filter_fin_succ, show n - (r + 1) = (v : ℕ) by simp [hv]]
    · have : i ≠ 15 ∧ i ≠ 18 ∧ i ≠ 19 := by omega
      simp [this, fr7 i hi, hfr i hi]
    · simp only [Function.update_apply]
      rw [iteF (by omega), mm7, hmf a ha]
    · simp only [Function.update_apply]
      by_cases huv : (u : ℕ) = v
      · have : u = v := Fin.ext huv
        subst this
        rw [iteT (by rfl), hbitm]
      · rw [iteF (by omega), mm7]
        exact hrow u (by simp [hv] at huv hu ⊢; omega)
  · simp [Expr.size, aBit]; omega

theorem rowLoop_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) (st0 : State)
    (hI : Inp G q PB QB F0 CB EB RB st0) (c : ℕ) (hc : c ≤ k) (h30 : st0.regs 30 = c)
    (x : T.TEdge × T.TEdge) (h13 : st0.regs 13 = x.1.1) (h14 : st0.regs 14 = x.2.1)
    (h15 : st0.regs 15 = 0) (h19 : st0.regs 19 = 0) :
    Triple w p ω (· = st0) rowLoop (fun o s => o = .normal ∧ RowI n T F0 st0 c x 0 s)
      (n * (n * 52 + 64) + 4) := by
  have hw := hl.hw
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have h20 : st0.regs 20 = n := hI.1
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := RowI n T F0 st0 c x)
    (e := .bin .lt (.reg 15) (.reg 20)) (b := n * 52 + 60)
    (fun r s hs => ⟨1, by
        rw [ev_lt (ev_reg 15) (ev_reg 20) hw1, hs.2.1, (hs.2.2.2.1 20 (by omega)).trans h20]
        simp; omega, one_ne_zero⟩)
    (fun s hs => by
        rw [ev_lt (ev_reg 15) (ev_reg 20) hw1, hs.2.1, (hs.2.2.2.1 20 (by omega)).trans h20]
        simp)
    (rowBody_triple hl st0 hI c hc h30 x h13 h14) n
  refine triple_conseq hloop (fun s hs => ?_) (fun o s h => h)
    (by simp only [Expr.size]; exact Nat.le_of_eq (by ring))
  subst hs
  refine ⟨le_rfl, by simp [h15], by simp [h19], fun _ _ => rfl, rfl, fun _ _ => rfl,
    fun v hv => by simp at hv⟩

/-- Writing row `c` and its cardinality for a kept pair, then `c := c + 1`. -/
def keepBr : Stmt :=
  .seq (.assign 15 (.const 0)) (.seq (.assign 19 (.const 0)) (.seq rowLoop
    (.seq (.store (aCard (.reg 30)) (.reg 19)) (.assign 30 (.bin .add (.reg 30) (.const 1))))))

/-- One listed pair: read it, scan for its reverse, and write its row unless it is a
duplicate. -/
def pairBody : Stmt :=
  .seq (.assign 13 (.load (aPairE (.reg 10)))) (.seq (.assign 14 (.load (aPairF (.reg 10))))
    (.seq (.assign 11 (.const 0)) (.seq (.assign 12 (.const 0)) (.seq dupLoop
      (.seq (.cond (.reg 11) .nop keepBr) (.assign 10 (.bin .add (.reg 10) (.const 1))))))))

def pairLoop : Stmt := .loop (.bin .lt (.reg 10) (.reg 22)) pairBody

/-- Phase 1: all listed pairs. -/
def phase1 : Stmt := .seq (.assign 10 (.const 0)) (.seq (.assign 30 (.const 0)) pairLoop)

/-- Phase-1 invariant with `r` pairs remaining. -/
def P1I (r : ℕ) (s : State) : Prop :=
  Inp G q PB QB F0 CB EB RB s ∧ s.regs 10 + r = k ∧ s.regs 30 = (kept q (s.regs 10)).length ∧
    Rows q F0 (s.regs 30) s ∧ Cards q CB (s.regs 30) s

/-- The state after the conditional of pair `j`. -/
def P1Mid (j : Fin k) (s : State) : Prop :=
  Inp G q PB QB F0 CB EB RB s ∧ s.regs 10 = j ∧ s.regs 30 = (kept q (j + 1)).length ∧
    Rows q F0 (s.regs 30) s ∧ Cards q CB (s.regs 30) s

theorem pairBody_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) (r : ℕ) :
    Triple w p ω (P1I (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB) (r + 1)) pairBody
      (fun o s => o = .normal ∧ P1I (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) r s)
      (k * 40 + n * (n * 52 + 64) + 80) := by
  have hw := hl.hw; have hcb := hl.cb; have hqb := hl.qb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  apply X_of
  rintro s ⟨hI, h10, h30, hR, hC⟩
  have hjk : s.regs 10 < k := by omega
  set j : Fin k := ⟨s.regs 10, hjk⟩ with hj
  have h24 : s.regs 24 = QB := hI.2.2.2.2.1
  obtain ⟨m1, m2⟩ := pair_mem hI j
  have eE : (aPairE (.reg 10)).eval w s = some (QB + (j + j)) := by
    unfold aPairE
    rw [ev_add (ev_reg 24) (ev_add (ev_reg 10) (ev_reg 10) (by omega)) (by rw [h24]; omega), h24]
  have eF : (aPairF (.reg 10)).eval w s = some (QB + (j + j) + 1) := by
    unfold aPairF; rw [ev_add eE (ev_const hw1) (by omega)]
  set s1 : State := { s with regs := Function.update s.regs 13 (q j).1.1 } with hs1
  set s2 : State := { s1 with regs := Function.update s1.regs 14 (q j).2.1 } with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 11 0 } with hs3
  set s4 : State := { s3 with regs := Function.update s3.regs 12 0 } with hs4
  have hI4 : Inp G q PB QB F0 CB EB RB s4 :=
    Inp_regs (Inp_regs (Inp_regs (Inp_regs hI (by omega) _) (by omega) _) (by omega) _)
      (by omega) _
  have d := dupLoop_triple (p := p) (ω := ω) hl s4 hI4 j (by simp [hs4, hs3, hs2, hs1, hj])
    (by simp [hs4, hs3, hs2, hs1]) (by simp [hs4, hs3, hs2, hs1]) (by simp [hs4, hs3])
    (by simp [hs4])
  set s5 := dupSt s4 k (if Dup q j then 1 else 0) with hs5
  have hI5 : Inp G q PB QB F0 CB EB RB s5 :=
    Inp_regs (Inp_regs hI4 (by omega) _) (by omega) _
  have r5_10 : s5.regs 10 = j := by simp [hs5, dupSt, hs4, hs3, hs2, hs1, hj]
  have r5_30 : s5.regs 30 = (kept q j).length := by
    simp [hs5, dupSt, hs4, hs3, hs2, hs1, h30, hj]
  have hR5 : Rows q F0 (kept q j).length s5 := by rw [← h30]; exact hR
  have hC5 : Cards q CB (kept q j).length s5 := by rw [← h30]; exact hC
  have hmid : Triple w p ω (· = s5) (.cond (.reg 11) .nop keepBr)
      (fun o s' => o = .normal ∧ P1Mid (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) j s') (n * (n * 52 + 64) + 30) := by
    by_cases hd : Dup q j
    · refine triple_cost_mono (X_condT (v := 1) (by simp [ev_reg, hs5, dupSt, hd]) one_ne_zero
        (X_fin X_nop ⟨rfl, hI5, r5_10, ?_, ?_, ?_⟩ le_rfl)) (by simp [Expr.size])
      · rw [r5_30, kept_succ_length q j (by omega), iteT (by simpa [hj] using hd)]; simp
      · rw [r5_30]; exact hR5
      · rw [r5_30]; exact hC5
    · -- write the row and the cardinality
      have hlen : (kept q j).length ≤ k := by
        have := kept_length_le q j
        have := kept_length_mono (q := q) (show (j : ℕ) ≤ k by omega)
        have := kept_length_le q k; omega
      have hlenj : (kept q j).length ≤ j := by
        have := List.Nodup.length_le_card (kept_nodup q j)
        have hsub : ∀ x ∈ kept q j, (x : ℕ) < j := fun x hx => ((mem_kept q).1 hx).1
        have : (kept q j).length ≤ (List.range j).length := by
          have hsub' : (kept q j).map (fun x : Fin k => (x : ℕ)) ⊆ List.range j := by
            intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
            exact List.mem_range.2 (hsub x hx)
          have hnd : ((kept q j).map (fun x : Fin k => (x : ℕ))).Nodup :=
            (kept_nodup q j).map Fin.val_injective
          simpa using hnd.length_le_of_subset hsub'
        simpa using this
      set c := (kept q j).length with hc
      set s5b : State := { { s5 with regs := Function.update s5.regs 15 0 } with
        regs := Function.update (Function.update s5.regs 15 0) 19 0 } with hs5b
      have hI5b : Inp G q PB QB F0 CB EB RB s5b :=
        Inp_regs (Inp_regs hI5 (by omega) _) (by omega) _
      have rl := rowLoop_triple (p := p) (ω := ω) hl s5b hI5b c hlen
        (by simp [hs5b, r5_30]) (q j) (by simp [hs5b, hs5, dupSt, hs4, hs3, hs2, hs1])
        (by simp [hs5b, hs5, dupSt, hs4, hs3, hs2, hs1]) (by simp [hs5b]) (by simp [hs5b])
      have hrest : Triple w p ω (RowI n T F0 s5b c (q j) 0)
          (.seq (.store (aCard (.reg 30)) (.reg 19)) (.assign 30 (.bin .add (.reg 30) (.const 1))))
          (fun o s' => o = .normal ∧ P1Mid (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
            (EB := EB) (RB := RB) j s') 12 := by
        apply X_of
        rintro t ⟨-, t15, t19, tfr, trm, tmf, trow⟩
        simp only [Nat.sub_zero] at t19 trow
        have t27 : t.regs 27 = CB := (tfr 27 (by omega)).trans hI5b.2.2.2.2.2.2.1
        have t30 : t.regs 30 = c := (tfr 30 (by omega)).trans (by simp [hs5b, r5_30])
        have t10 : t.regs 10 = j := (tfr 10 (by omega)).trans (by simp [hs5b, r5_10])
        have hcard : (T.sub2 (q j).1 (q j).2).card ≤ n := (card_le_univ _).trans (by simp)
        have hfil : (T.sub2 (q j).1 (q j).2).filter (fun u : Fin n => (u : ℕ) < n) =
            T.sub2 (q j).1 (q j).2 := filter_true_of_mem fun u _ => u.2
        rw [hfil] at t19
        have eC : (aCard (.reg 30)).eval w t = some (CB + c) := by
          unfold aCard; rw [ev_add (ev_reg 27) (ev_reg 30) (by rw [t27, t30]; omega), t27, t30]
        -- the frame back to `s5`
        have tInp : Inp G q PB QB F0 CB EB RB t := by
          obtain ⟨g20, g21, g22, g23, g24, g26, g27, g28, g29, gP, gQ, gE, gR⟩ := hI5b
          have hpb := hl.pb; have heb := hl.eb
          refine ⟨(tfr 20 (by omega)).trans g20, (tfr 21 (by omega)).trans g21,
            (tfr 22 (by omega)).trans g22, (tfr 23 (by omega)).trans g23,
            (tfr 24 (by omega)).trans g24, (tfr 26 (by omega)).trans g26,
            (tfr 27 (by omega)).trans g27, (tfr 28 (by omega)).trans g28,
            (tfr 29 (by omega)).trans g29, fun u => ?_, fun i => ?_, fun a => ?_,
            fun a => by rw [trm]; exact gR a⟩
          · rw [tmf _ (Or.inl (by have := u.2; omega))]; exact gP u
          · rw [tmf _ (Or.inl (by have := i.2; omega)), tmf _ (Or.inl (by have := i.2; omega))]
            exact gQ i
          · rw [tmf _ (Or.inl (by have := a.2; omega)), tmf _ (Or.inl (by have := a.2; omega))]
            exact gE a
        have hrowc : rowSet q c = T.sub2 (q j).1 (q j).2 := by
          rw [hc]; exact rowSet_eq_shore (by omega) (by simpa [hj] using hd)
        refine X_fin (X_seq (X_store eC (ev_reg 19)) (X_assign (r := 30) (v := c + 1) ?_))
          ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ (by simp [Expr.size, aCard])
        · rw [ev_add (ev_reg 30) (ev_const hw1) (by simp [t30]; omega)]; simp [t30]
        · exact Inp_regs (Inp_store hl tInp (by omega) _ _) (by omega) _
        · simp [t10]
        · simp only [Function.update_self]
          rw [kept_succ_length q j (by omega), iteF (by simpa [hj] using hd)]
        · simp only [Function.update_self]
          intro s' hs' u
          simp only
          rw [Function.update_of_ne (by have := row_addr_le (show s' ≤ k by omega) u.2; omega)]
          rcases Nat.lt_or_ge s' c with hlt | hge
          · rw [tmf _ (Or.inl (by have := row_addr_lt hlt u.2; omega))]
            have := hR5 s' hlt u; simpa [hs5b] using this
          · have : s' = c := by omega
            subst this
            rw [trow u u.2, hrowc]
        · simp only [Function.update_self]
          intro s' hs'
          simp only
          rcases Nat.lt_or_ge s' c with hlt | hge
          · rw [Function.update_of_ne (by omega),
              tmf _ (Or.inr (by have := row_addr_le (show c ≤ k by omega) (show n - 1 < n by
                have := hl.hn; omega); omega))]
            have := hC5 s' hlt; simpa [hs5b] using this
          · have : s' = c := by omega
            subst this
            rw [Function.update_self, t19, hrowc]
      refine triple_cost_mono (X_condF (by simp [ev_reg, hs5, dupSt, hd])
        (X_seq (X_assign (r := 15) (v := 0) (ev_const (by omega)))
          (X_seq (X_assign (r := 19) (v := 0) (ev_const (by omega)))
            (triple_seq rl hrest)))) (by simp [Expr.size]; omega)
  have htail : Triple w p ω (P1Mid (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) j) (.assign 10 (.bin .add (.reg 10) (.const 1)))
      (fun o s => o = .normal ∧ P1I (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) r s) 4 := by
    apply X_of
    rintro t ⟨tI, t10, t30, tR, tC⟩
    refine X_fin (X_assign (r := 10) (v := (j : ℕ) + 1) ?_) ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ le_rfl
    · rw [ev_add (ev_reg 10) (ev_const hw1) (by rw [t10]; omega), t10]
    · exact Inp_regs tI (by omega) _
    · simp only [Function.update_self]; have : (j : ℕ) = s.regs 10 := rfl; omega
    · simp only [Function.update_self, Function.update_of_ne (show (30 : ℕ) ≠ 10 by omega)]
      exact t30
    · exact tR
    · exact tC
  have e13 : (Expr.load (aPairE (.reg 10))).eval w s = some (((q j).1.1 : Fin n) : ℕ) :=
    (ev_load eE).trans (by rw [m1])
  have e14 : (Expr.load (aPairF (.reg 10))).eval w s1 = some (((q j).2.1 : Fin n) : ℕ) := by
    have : (aPairF (.reg 10)).eval w s1 = some (QB + (j + j) + 1) := by
      rw [← eF]; simp [hs1, aPairF, aPairE, Expr.eval]
    exact (ev_load this).trans (by simp [hs1, m2])
  refine triple_cost_mono (X_seq (X_assign e13) (X_seq (X_assign e14)
    (X_seq (X_assign (r := 11) (v := 0) (ev_const (by omega)))
    (X_seq (X_assign (r := 12) (v := 0) (ev_const (by omega)))
    (X_seq d (triple_seq hmid htail)))))) ?_
  · simp [Expr.size, aPairE, aPairF]; ring_nf; omega

theorem phase1_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) :
    Triple w p ω (Inp G q PB QB F0 CB EB RB) phase1
      (fun o s => o = .normal ∧ Inp G q PB QB F0 CB EB RB s ∧ s.regs 30 = nK q ∧
        Rows q F0 (nK q) s ∧ Cards q CB (nK q) s)
      (k * (k * 40 + n * (n * 52 + 64) + 84) + 12) := by
  have hw := hl.hw
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hloop := triple_loop (w := w) (p := p) (ω := ω)
    (I := P1I (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB))
    (e := .bin .lt (.reg 10) (.reg 22)) (b := k * 40 + n * (n * 52 + 64) + 80)
    (fun r s hs => ⟨1, by
        rw [ev_lt (ev_reg 10) (ev_reg 22) hw1, hs.1.2.2.1]; simp; have := hs.2.1; omega,
      one_ne_zero⟩)
    (fun s hs => by
        rw [ev_lt (ev_reg 10) (ev_reg 22) hw1, hs.1.2.2.1]; simp; have := hs.2.1; omega)
    (pairBody_triple hl) k
  apply X_of
  intro s hI
  refine triple_cost_mono (X_seq (X_assign (r := 10) (v := 0) (ev_const (by omega)))
    (X_seq (X_assign (r := 30) (v := 0) (ev_const (by omega)))
      (triple_conseq hloop (fun t ht => ?_) (fun o t ht => ?_) le_rfl))) ?_
  · subst ht
    refine ⟨Inp_regs (Inp_regs hI (by omega) _) (by omega) _, by simp, by simp [kept],
      fun s' hs' => by simp at hs', fun s' hs' => by simp at hs'⟩
  · obtain ⟨ho, tI, t10, t30, tR, tC⟩ := ht
    have hk : t.regs 10 = k := by omega
    rw [hk] at t30
    have t30' : t.regs 30 = nK q := t30
    exact ⟨ho, tI, t30', by rw [← t30']; exact tR, by rw [← t30']; exact tC⟩
  · simp only [Expr.size]; ring_nf; omega

/-! #### Phase 2: the universal row -/

def univBody : Stmt :=
  .seq (.store (aBit (.reg 30) (.reg 15)) (.const 1)) (.assign 15 (.bin .add (.reg 15) (.const 1)))

def univLoop : Stmt := .loop (.bin .lt (.reg 15) (.reg 20)) univBody

/-- Phase 2: the row of the universal set, its cardinality `n`, and `N := c + 1` (register `31`). -/
def phase2 : Stmt :=
  .seq (.assign 15 (.const 0)) (.seq univLoop (.seq (.store (aCard (.reg 30)) (.reg 20))
    (.assign 31 (.bin .add (.reg 30) (.const 1)))))

/-- The state predicate after phase 2: all `N = c + 1` rows and cardinalities are written. -/
def Post2 (s : State) : Prop :=
  Inp G q PB QB F0 CB EB RB s ∧ s.regs 31 = nK q + 1 ∧ Rows q F0 (nK q + 1) s ∧
    Cards q CB (nK q + 1) s

theorem phase2_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) :
    Triple w p ω (fun s => Inp G q PB QB F0 CB EB RB s ∧ s.regs 30 = nK q ∧
        Rows q F0 (nK q) s ∧ Cards q CB (nK q) s) phase2
      (fun o s => o = .normal ∧ Post2 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0)
        (CB := CB) (EB := EB) (RB := RB) s)
      (n * 20 + 24) := by
  have hw := hl.hw; have hcb := hl.cb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hK := kept_length_le q k
  set c := nK q with hc
  have hck : c ≤ k := hK
  let UI : ℕ → State → Prop := fun r s => Inp G q PB QB F0 CB EB RB s ∧ s.regs 15 = n - r ∧
    r ≤ n ∧ s.regs 30 = c ∧ Rows q F0 c s ∧ Cards q CB c s ∧
    ∀ v : Fin n, (v : ℕ) < n - r → s.mem (F0 + c * n + v) = 1
  have hbody : ∀ r, Triple w p ω (UI (r + 1)) univBody (fun o s => o = .normal ∧ UI r s) 15 := by
    intro r
    apply X_of
    rintro s ⟨sI, s15, hr, s30, sR, sC, sU⟩
    have s20 : s.regs 20 = n := sI.1
    have s26 : s.regs 26 = F0 := sI.2.2.2.2.2.1
    have hv : n - (r + 1) < n := by omega
    have hrow := row_addr_le (show c ≤ k by omega) hv
    have eA : (aBit (.reg 30) (.reg 15)).eval w s = some (F0 + c * n + (n - (r + 1))) := by
      unfold aBit
      rw [ev_add (ev_add (ev_reg 26) (ev_mul (ev_reg 30) (ev_reg 20) (by rw [s30, s20]; omega))
        (by rw [s26, s30, s20]; omega)) (ev_reg 15) (by rw [s26, s30, s20, s15]; omega),
        s26, s30, s20, s15]
    refine X_fin (X_seq (X_store eA (ev_const hw1)) (X_assign (r := 15) (v := n - r) ?_))
      ⟨rfl, ?_, by simp, by omega, by simpa using s30, ?_, ?_, fun v hv' => ?_⟩
      (by simp [Expr.size, aBit])
    · rw [ev_add (ev_reg 15) (ev_const hw1) (by simp [s15]; omega)]; simp [s15]; omega
    · exact Inp_regs (Inp_store hl sI (by omega) _ _) (by omega) _
    · intro s' hs' u; exact Rows_store sR (by omega) 1 0 s' hs' u
    · intro s' hs'; exact Cards_store sC (Or.inl (by omega)) 1 0 s' hs'
    · simp only [Function.update_apply]
      by_cases h : (v : ℕ) = n - (r + 1)
      · rw [iteT (by omega)]
      · rw [iteF (by omega)]; exact sU v (by omega)
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := UI)
    (e := .bin .lt (.reg 15) (.reg 20)) (b := 15)
    (fun r s hs => ⟨1, by
        rw [ev_lt (ev_reg 15) (ev_reg 20) hw1, hs.2.1, hs.1.1]; simp; have := hs.2.2.1; omega,
      one_ne_zero⟩)
    (fun s hs => by rw [ev_lt (ev_reg 15) (ev_reg 20) hw1, hs.2.1, hs.1.1]; simp)
    hbody n
  have htail : Triple w p ω (UI 0) (.seq (.store (aCard (.reg 30)) (.reg 20))
      (.assign 31 (.bin .add (.reg 30) (.const 1))))
      (fun o s => o = .normal ∧ Post2 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0)
        (CB := CB) (EB := EB) (RB := RB) s) 12 := by
    apply X_of
    rintro s ⟨sI, -, -, s30, sR, sC, sU⟩
    have s20 : s.regs 20 = n := sI.1
    have s27 : s.regs 27 = CB := sI.2.2.2.2.2.2.1
    have eC : (aCard (.reg 30)).eval w s = some (CB + c) := by
      unfold aCard; rw [ev_add (ev_reg 27) (ev_reg 30) (by rw [s27, s30]; omega), s27, s30]
    refine X_fin (X_seq (X_store eC (ev_reg 20)) (X_assign (r := 31) (v := c + 1) ?_))
      ⟨rfl, ?_, by simp [hc], ?_, ?_⟩ (by simp [Expr.size, aCard])
    · rw [ev_add (ev_reg 30) (ev_const hw1) (by simp [s30]; omega)]; simp [s30]
    · exact Inp_regs (Inp_store hl sI (by omega) _ _) (by omega) _
    · intro s' hs' u
      simp only
      rw [Function.update_of_ne (by have := row_addr_le (show s' ≤ k by omega) u.2; omega)]
      rcases Nat.lt_or_ge s' c with hlt | hge
      · exact sR s' hlt u
      · have : s' = c := by omega
        subst this
        rw [sU u (by simp), hc, rowSet_last]; simp
    · intro s' hs'
      simp only
      rcases Nat.lt_or_ge s' c with hlt | hge
      · rw [Function.update_of_ne (by omega)]; exact sC s' hlt
      · have : s' = c := by omega
        subst this
        rw [Function.update_self, s20, hc, rowSet_last]; simp
  apply X_of
  rintro s ⟨sI, s30, sR, sC⟩
  refine triple_cost_mono (X_seq (X_assign (r := 15) (v := 0) (ev_const (by omega)))
    (triple_seq (triple_conseq hloop (fun t ht => ?_) (fun o t ht => ht) le_rfl) htail)) ?_
  · subst ht
    exact ⟨Inp_regs sI (by omega) _, by simp, le_rfl, by simpa using s30, sR, sC,
      fun v hv => by simp at hv⟩
  · simp only [Expr.size]; omega

end Phase1

/-! ### (G) Phase 3: the home values -/

section Phase3

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m k : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
  {q : Fin k → T.TEdge × T.TEdge} {PB QB F0 CB EB RB : ℕ} {samp : Finset (Fin m)}

/-- Real address `2N + s` of the value of node `s` (register `31 = N`). -/
def aHome (s : Expr) : Expr := .bin .add (.bin .add (.reg 31) (.reg 31)) s

/-- Real address `RB + a` of the capacity of edge `a` (register `29 = RB`). -/
def aCap (a : Expr) : Expr := .bin .add (.reg 29) a

/-- Word addresses `EB + 2a`, `EB + 2a + 1` of the ends of edge `a` (register `28 = EB`). -/
def aEdgeU (a : Expr) : Expr := .bin .add (.reg 28) (.bin .add a a)

def aEdgeV (a : Expr) : Expr := .bin .add (aEdgeU a) (.const 1)

def initBody : Stmt :=
  .seq (.rstore (aHome (.reg 10)) .zero) (.assign 10 (.bin .add (.reg 10) (.const 1)))

def initLoop : Stmt := .loop (.bin .lt (.reg 10) (.reg 31)) initBody

/-- `[x ∈ row s] · [y ∈ row s] · [|row s| < bc]` (`s` in `12`, `x, y` in `16, 17`, `bc` in `19`). -/
def scanTest : Expr :=
  .bin .mul (.bin .mul (.load (aBit (.reg 12) (.reg 16))) (.load (aBit (.reg 12) (.reg 17))))
    (.bin .lt (.load (aCard (.reg 12))) (.reg 19))

def scanBody : Stmt :=
  .seq (.assign 11 scanTest)
  (.seq (.assign 18 (.bin .add (.bin .mul (.reg 18) (.bin .sub (.const 1) (.reg 11)))
      (.bin .mul (.reg 12) (.reg 11))))
  (.seq (.assign 19 (.bin .add (.bin .mul (.reg 19) (.bin .sub (.const 1) (.reg 11)))
      (.bin .mul (.load (aCard (.reg 12))) (.reg 11))))
  (.assign 12 (.bin .add (.reg 12) (.const 1)))))

def scanLoop : Stmt := .loop (.bin .lt (.reg 12) (.reg 31)) scanBody

/-- **The home scan**: the node of least size containing `x` and `y` (into register `18`). -/
def scan : Stmt :=
  .seq (.assign 18 (.const 0)) (.seq (.assign 19 (.bin .add (.reg 20) (.const 1)))
    (.seq (.assign 12 (.const 0)) scanLoop))

lemma ml1 {a c : ℕ} (hc : c ≤ 1) : a * c ≤ a := by interval_cases c <;> simp

lemma ml2 {a c : ℕ} (hc : c ≤ 1) : a * (1 - c) ≤ a := by interval_cases c <;> simp

lemma ml3 {a b c : ℕ} (hc : c ≤ 1) : a * (1 - c) + b * c ≤ max a b := by
  interval_cases c <;> simp

/-- `b` is a home of `x, y` among the rows `0, …, N − 1`. -/
def HomeR (q : Fin k → T.TEdge × T.TEdge) (x y : Fin n) (b : ℕ) : Prop :=
  b < nK q + 1 ∧ x ∈ rowSet q b ∧ y ∈ rowSet q b ∧
    ∀ s < nK q + 1, x ∈ rowSet q s → y ∈ rowSet q s → (rowSet q b).card ≤ (rowSet q s).card

/-- The scan's running state after the rows `< t` (best `b`, its size `bc`). -/
def ScanB (q : Fin k → T.TEdge × T.TEdge) (x y : Fin n) (t b bc : ℕ) : Prop :=
  (b = 0 ∧ bc = n + 1 ∧ ∀ s < t, ¬(x ∈ rowSet q s ∧ y ∈ rowSet q s)) ∨
  (x ∈ rowSet q b ∧ y ∈ rowSet q b ∧ b < t ∧ bc = (rowSet q b).card ∧
    ∀ s < t, x ∈ rowSet q s → y ∈ rowSet q s → (rowSet q b).card ≤ (rowSet q s).card)

lemma scanB_step {x y : Fin n} {t b bc : ℕ} (h : ScanB q x y t b bc) :
    let c := (if x ∈ rowSet q t ∧ y ∈ rowSet q t ∧ (rowSet q t).card < bc then 1 else 0)
    ScanB q x y (t + 1) (b * (1 - c) + t * c) (bc * (1 - c) + (rowSet q t).card * c) := by
  intro c
  have hct : (rowSet q t).card ≤ n := (card_le_univ _).trans (by simp)
  by_cases hc : x ∈ rowSet q t ∧ y ∈ rowSet q t ∧ (rowSet q t).card < bc
  · have hc1 : c = 1 := by simp [c, hc]
    rw [hc1]
    simp only [Nat.sub_self, mul_zero, mul_one, zero_add]
    refine Or.inr ⟨hc.1, hc.2.1, by omega, rfl, fun s hs hxs hys => ?_⟩
    rcases Nat.lt_or_ge s t with hst | hst
    · rcases h with ⟨-, -, hno⟩ | ⟨-, -, -, hbc, hmin⟩
      · exact absurd ⟨hxs, hys⟩ (hno s hst)
      · have := hmin s hst hxs hys; omega
    · have : s = t := by omega
      subst this; exact le_rfl
  · have hc0 : c = 0 := by simp [c, hc]
    rw [hc0]
    simp only [Nat.sub_zero, mul_one, mul_zero, add_zero]
    rcases h with ⟨hb, hbc, hno⟩ | ⟨h1, h2, h3, h4, hmin⟩
    · refine Or.inl ⟨hb, hbc, fun s hs hxy => ?_⟩
      rcases Nat.lt_or_ge s t with hst | hst
      · exact hno s hst hxy
      · have : s = t := by omega
        subst this
        exact hc ⟨hxy.1, hxy.2, by omega⟩
    · refine Or.inr ⟨h1, h2, by omega, h4, fun s hs hxs hys => ?_⟩
      rcases Nat.lt_or_ge s t with hst | hst
      · exact hmin s hst hxs hys
      · have : s = t := by omega
        subst this
        by_contra hlt
        exact hc ⟨hxs, hys, by omega⟩

lemma scanB_final {x y : Fin n} {b bc : ℕ} (h : ScanB q x y (nK q + 1) b bc) :
    HomeR q x y b ∧ bc = (rowSet q b).card := by
  rcases h with ⟨-, -, hno⟩ | ⟨h1, h2, h3, h4, hmin⟩
  · exact absurd (by rw [rowSet_last]; simp) (hno (nK q) (by omega))
  · exact ⟨⟨h3, h1, h2, hmin⟩, h4⟩

/-- Facts needed by the scan, preserved through phase 3. -/
def Ctx3 (s : State) : Prop :=
  Inp G q PB QB F0 CB EB RB s ∧ s.regs 31 = nK q + 1 ∧ Rows q F0 (nK q + 1) s ∧
    Cards q CB (nK q + 1) s

theorem scan_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) (st : State)
    (hC : Ctx3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
      st) (x y : Fin n) (h16 : st.regs 16 = x) (h17 : st.regs 17 = y) :
    Triple w p ω (· = st) scan
      (fun o s => o = .normal ∧ s.mem = st.mem ∧ s.rmem = st.rmem ∧
        (∀ i, i ≠ 11 → i ≠ 12 → i ≠ 18 → i ≠ 19 → s.regs i = st.regs i) ∧
        HomeR q x y (s.regs 18))
      ((k + 1) * 74 + 20) := by
  have hw := hl.hw; have hcb := hl.cb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hK := kept_length_le q k
  obtain ⟨sI, s31, sR, sC⟩ := hC
  have s20 : st.regs 20 = n := sI.1
  have s26 : st.regs 26 = F0 := sI.2.2.2.2.2.1
  have s27 : st.regs 27 = CB := sI.2.2.2.2.2.2.1
  have hK' : nK q ≤ k := hK
  set N := nK q + 1 with hN
  have hNk : N ≤ k + 1 := by omega
  let SI : ℕ → State → Prop := fun r s => r ≤ N ∧ s.regs 12 = N - r ∧ s.mem = st.mem ∧
    s.rmem = st.rmem ∧ (∀ i, i ≠ 11 → i ≠ 12 → i ≠ 18 → i ≠ 19 → s.regs i = st.regs i) ∧
    ScanB q x y (N - r) (s.regs 18) (s.regs 19)
  have hbody : ∀ r, Triple w p ω (SI (r + 1)) scanBody (fun o s => o = .normal ∧ SI r s) 64 := by
    intro r
    apply X_of
    rintro s ⟨hr, s12, smem, srm, sfr, sB⟩
    set t := N - (r + 1) with ht
    have htN : t < N := by omega
    have r16 : s.regs 16 = x := (sfr 16 (by omega) (by omega) (by omega) (by omega)).trans h16
    have r17 : s.regs 17 = y := (sfr 17 (by omega) (by omega) (by omega) (by omega)).trans h17
    have r20 : s.regs 20 = n := (sfr 20 (by omega) (by omega) (by omega) (by omega)).trans s20
    have r26 : s.regs 26 = F0 := (sfr 26 (by omega) (by omega) (by omega) (by omega)).trans s26
    have r27 : s.regs 27 = CB := (sfr 27 (by omega) (by omega) (by omega) (by omega)).trans s27
    have hbx := row_addr_le (show t ≤ k by omega) x.2
    have hby := row_addr_le (show t ≤ k by omega) y.2
    have eBit : ∀ (z : Fin n) (rz : ℕ), s.regs rz = z →
        (Expr.load (aBit (.reg 12) (.reg rz))).eval w s =
          some (if z ∈ rowSet q t then 1 else 0) := by
      intro z rz hz
      have hbz := row_addr_le (show t ≤ k by omega) z.2
      unfold aBit
      rw [ev_load (ev_add (ev_add (ev_reg 26) (ev_mul (ev_reg 12) (ev_reg 20)
        (by rw [s12, r20]; nlinarith)) (by rw [r26, s12, r20]; omega)) (ev_reg rz)
        (by rw [r26, s12, r20, hz]; omega)), r26, s12, r20, hz, smem]
      exact congrArg some (sR t htN z)
    have hct : (rowSet q t).card ≤ n := (card_le_univ _).trans (by simp)
    have eCard : (Expr.load (aCard (.reg 12))).eval w s = some (rowSet q t).card := by
      unfold aCard
      rw [ev_load (ev_add (ev_reg 27) (ev_reg 12) (by rw [r27, s12]; omega)), r27, s12, smem]
      exact congrArg some (sC t htN)
    have hbc : s.regs 19 ≤ n + 1 := by
      rcases sB with ⟨-, h, -⟩ | ⟨-, -, -, h, -⟩
      · omega
      · rw [h]; have := card_le_univ (rowSet q (s.regs 18)); simp at this; omega
    have hbN : s.regs 18 < N := by
      rcases sB with ⟨h, -, -⟩ | ⟨-, -, h, -, -⟩ <;> omega
    set c := (if x ∈ rowSet q t ∧ y ∈ rowSet q t ∧ (rowSet q t).card < s.regs 19 then 1 else 0)
      with hc
    have eT : scanTest.eval w s = some c := by
      unfold scanTest
      have := ev_and (ev_and (eBit x 16 r16) (eBit y 17 r17) hw1)
        (ev_lt eCard (ev_reg 19) hw1) hw1
      rw [this, hc]; simp only [and_assoc]
    have hc1 : c ≤ 1 := by rw [hc]; split_ifs <;> omega
    set s1 : State := { s with regs := Function.update s.regs 11 c } with hs1
    have q11 : s1.regs 11 = c := by simp [hs1]
    have q12 : s1.regs 12 = t := by simp [hs1, s12]
    have q18 : s1.regs 18 = s.regs 18 := by simp [hs1]
    have q19 : s1.regs 19 = s.regs 19 := by simp [hs1]
    set nb := s.regs 18 * (1 - c) + t * c with hnb
    set s2 : State := { s1 with regs := Function.update s1.regs 18 nb } with hs2
    have hnbN : nb < N := by
      have := ml3 (a := s.regs 18) (b := t) hc1; rw [← hnb] at this
      have := max_lt hbN htN; omega
    set nbc := s.regs 19 * (1 - c) + (rowSet q t).card * c with hnbc
    have hnbc : nbc ≤ n + 1 := by
      have := ml3 (a := s.regs 19) (b := (rowSet q t).card) hc1; rw [← hnbc] at this
      have := max_le hbc (show (rowSet q t).card ≤ n + 1 by omega); omega
    have e18 : (Expr.bin .add (.bin .mul (.reg 18) (.bin .sub (.const 1) (.reg 11)))
        (.bin .mul (.reg 12) (.reg 11))).eval w s1 = some nb := by
      have hsub := ev_sub (ev_const (st := s1) hw1) (ev_reg 11) hw1
      rw [q11] at hsub
      have b1 := ml2 (a := s.regs 18) hc1
      have b2 := ml1 (a := t) hc1
      rw [ev_add (ev_mul (ev_reg 18) hsub (by rw [q18]; omega))
        (ev_mul (ev_reg 12) (ev_reg 11) (by rw [q12, q11]; omega))
        (by rw [q18, q12, q11]; omega), q18, q12, q11]
    have eCard2 : (Expr.load (aCard (.reg 12))).eval w s2 = some (rowSet q t).card := by
      have : s2.regs 12 = t := by simp [hs2, q12]
      have h27 : s2.regs 27 = CB := by simp [hs2, hs1, r27]
      unfold aCard
      rw [ev_load (ev_add (ev_reg 27) (ev_reg 12) (by rw [h27, this]; omega)), h27, this]
      have : s2.mem = s.mem := rfl
      rw [this, smem]; exact congrArg some (sC t htN)
    have e19 : (Expr.bin .add (.bin .mul (.reg 19) (.bin .sub (.const 1) (.reg 11)))
        (.bin .mul (.load (aCard (.reg 12))) (.reg 11))).eval w s2 = some nbc := by
      have p11 : s2.regs 11 = c := by simp [hs2, q11]
      have p19 : s2.regs 19 = s.regs 19 := by simp [hs2, q19]
      have hsub := ev_sub (ev_const (st := s2) hw1) (ev_reg 11) hw1
      rw [p11] at hsub
      have b1 := ml2 (a := s.regs 19) hc1
      have b2 := ml1 (a := (rowSet q t).card) hc1
      rw [ev_add (ev_mul (ev_reg 19) hsub (by rw [p19]; omega))
        (ev_mul eCard2 (ev_reg 11) (by rw [p11]; omega))
        (by rw [p19, p11]; omega), p19, p11]
    refine X_fin (X_seq (X_assign eT) (X_seq (X_assign e18) (X_seq (X_assign e19)
      (X_assign (r := 12) (v := t + 1) ?_)))) ⟨rfl, by omega, ?_, smem, srm, fun i h1 h2 h3 h4 =>
        ?_, ?_⟩ (by simp [Expr.size, scanTest, aBit, aCard])
    · rw [ev_add (ev_reg 12) (ev_const hw1) (by simp [s12]; omega)]
      simp [s12]
    · simp only [Function.update_self]; omega
    · simp only [Function.update_apply, h1, h2, h3, h4, ite_false]; exact sfr i h1 h2 h3 h4
    · simp only [Function.update_apply, show (18 : ℕ) ≠ 12 by omega, show (18 : ℕ) ≠ 19 by omega,
        show (19 : ℕ) ≠ 12 by omega, ite_true, ite_false]
      rw [show N - r = t + 1 by omega]
      exact scanB_step sB
  have hloop := triple_loop (w := w) (p := p) (ω := ω) (I := SI)
    (e := .bin .lt (.reg 12) (.reg 31)) (b := 64)
    (fun r s hs => ⟨1, by
        rw [ev_lt (ev_reg 12) (ev_reg 31) hw1, hs.2.1,
          (hs.2.2.2.2.1 31 (by omega) (by omega) (by omega) (by omega)).trans s31,
          iteT (by omega)], one_ne_zero⟩)
    (fun s hs => by
        rw [ev_lt (ev_reg 12) (ev_reg 31) hw1, hs.2.1,
          (hs.2.2.2.2.1 31 (by omega) (by omega) (by omega) (by omega)).trans s31]
        simp)
    hbody N
  refine triple_cost_mono (X_seq (X_assign (r := 18) (v := 0) (ev_const (by omega)))
    (X_seq (X_assign (r := 19) (v := n + 1) ?_)
    (X_seq (X_assign (r := 12) (v := 0) (ev_const (by omega)))
      (triple_conseq hloop (fun s hs => ?_) (fun o s hs => ?_) le_rfl)))) ?_
  · rw [ev_add (ev_reg 20) (ev_const hw1) (by simp [s20]; omega)]; simp [s20]
  · subst hs
    refine ⟨le_rfl, by simp, rfl, rfl, fun i h1 h2 h3 h4 => ?_, Or.inl ⟨by simp, by simp, ?_⟩⟩
    · simp [h2, h3, h4]
    · intro s' hs'; simp at hs'
  · obtain ⟨ho, -, -, smem, srm, sfr, sB⟩ := hs
    exact ⟨ho, smem, srm, sfr, (scanB_final (by simpa using sB)).1⟩
  · simp only [Expr.size]; nlinarith

lemma exists_homeR (x y : Fin n) : ∃ b, HomeR q x y b := by
  set S := (range (nK q + 1)).filter fun s => x ∈ rowSet q s ∧ y ∈ rowSet q s
  have hne : S.Nonempty := ⟨nK q, by simp [S, rowSet_last]⟩
  obtain ⟨b, hb, hmin⟩ := S.exists_min_image (fun s => (rowSet q s).card) hne
  obtain ⟨hb1, hb2, hb3⟩ := by simpa [S] using hb
  exact ⟨b, Nat.lt_succ_of_le hb1, hb2, hb3, fun s hs hxs hys => hmin s (by simp [S, hs, hxs, hys])⟩

/-- The home (as computed by the scan) of the pair `x, y`. -/
def hidx (q : Fin k → T.TEdge × T.TEdge) (x y : Fin n) : Fin (nK q + 1) :=
  ⟨Classical.choose (exists_homeR (q := q) x y), (Classical.choose_spec (exists_homeR x y)).1⟩

lemma hidx_spec (x y : Fin n) : HomeR q x y (hidx q x y) := Classical.choose_spec (exists_homeR x y)

lemma isHome_of_homeR {x y : Fin n} {b : ℕ} (h : HomeR q x y b) :
    IsHome (q := q) x y ⟨b, h.1⟩ :=
  ⟨h.2.1, h.2.2.1, fun s' h1 h2 => h.2.2.2 s' s'.2 h1 h2⟩

lemma homeR_unique
    (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
    (hL : Laminar (LS G T samp)) {x y : Fin n} {b : ℕ} (h : HomeR q x y b) :
    b = hidx q x y := by
  have h1 := isHome_pick hqi hqs hL (isHome_of_homeR h)
  have h2 := isHome_pick hqi hqs hL (isHome_of_homeR (hidx_spec (q := q) x y))
  have := nu_inj hqi hqs (h1.trans h2.symm)
  exact congrArg Fin.val this

/-- The three homes of edge `a`. -/
def h1f (G : Multigraph (Fin n) (Fin m)) (q : Fin k → T.TEdge × T.TEdge) (a : Fin m) :
    Fin (nK q + 1) := hidx q (G.ends a).1 (G.ends a).1
def h2f (G : Multigraph (Fin n) (Fin m)) (q : Fin k → T.TEdge × T.TEdge) (a : Fin m) :
    Fin (nK q + 1) := hidx q (G.ends a).2 (G.ends a).2
def h3f (G : Multigraph (Fin n) (Fin m)) (q : Fin k → T.TEdge × T.TEdge) (a : Fin m) :
    Fin (nK q + 1) := hidx q (G.ends a).1 (G.ends a).2

/-- The value of node `s` after the edges `< t`. -/
def accV (G : Multigraph (Fin n) (Fin m)) (q : Fin k → T.TEdge × T.TEdge) (t : ℕ)
    (s : Fin (nK q + 1)) : ℝ :=
  ∑ a ∈ univ.filter (fun a : Fin m => (a : ℕ) < t), delta G (h1f G q) (h2f G q) (h3f G q) a s

lemma accV_succ (t : ℕ) (ht : t < m) (s : Fin (nK q + 1)) :
    accV G q (t + 1) s = accV G q t s + delta G (h1f G q) (h2f G q) (h3f G q) ⟨t, ht⟩ s := by
  unfold accV
  have : univ.filter (fun a : Fin m => (a : ℕ) < t + 1) =
      insert ⟨t, ht⟩ (univ.filter fun a : Fin m => (a : ℕ) < t) := by
    ext a; simp only [mem_filter, mem_univ, true_and, mem_insert]; constructor
    · intro h; rcases Nat.lt_or_ge (a : ℕ) t with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext (by simp; omega))
    · rintro (rfl | h) <;> simp_all; omega
  rw [this, sum_insert (by simp), add_comm]

/-- The value of node `s` at the stage `A` of edge `a`. -/
def Stg (a : Fin m) (A : Fin (nK q + 1) → ℝ) (s : State) : Prop :=
  Ctx3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) s ∧
    s.regs 10 = a ∧ s.regs 13 = (G.ends a).1 ∧ s.regs 14 = (G.ends a).2 ∧
    ∀ s' : Fin (nK q + 1), s.rmem (nK q + 1 + (nK q + 1) + s') = A s'

def addHome : Stmt :=
  .rstore (aHome (.reg 18)) (.add (.load (aHome (.reg 18))) (.load (aCap (.reg 10))))

def subHome : Stmt :=
  .rstore (aHome (.reg 18)) (.sub (.load (aHome (.reg 18))) (.load (aCap (.reg 10))))

lemma rstore_home_eval (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) {s : State}
    {a : Fin m} {A : Fin (nK q + 1) → ℝ}
    (hS : Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
      a A s) {b : ℕ} (hb : b < nK q + 1) (h18 : s.regs 18 = b) :
    (aHome (.reg 18)).eval w s = some (nK q + 1 + (nK q + 1) + b) ∧
      (RExpr.load (aHome (.reg 18))).eval w s = some (A ⟨b, hb⟩) ∧
      (RExpr.load (aCap (.reg 10))).eval w s = some (G.cap a) := by
  have hw := hl.hw; have hrb := hl.rb
  have hK : nK q ≤ k := kept_length_le q k
  obtain ⟨⟨sI, s31, -, -⟩, s10, -, -, sA⟩ := hS
  have s29 : s.regs 29 = RB := sI.2.2.2.2.2.2.2.2.1
  have eH : (aHome (.reg 18)).eval w s = some (nK q + 1 + (nK q + 1) + b) := by
    unfold aHome
    rw [ev_add (ev_add (ev_reg 31) (ev_reg 31) (by rw [s31]; omega)) (ev_reg 18)
      (by rw [s31, h18]; omega), s31, h18]
  refine ⟨eH, by rw [rev_load eH, sA ⟨b, hb⟩], ?_⟩
  unfold aCap
  rw [rev_load (ev_add (ev_reg 29) (ev_reg 10) (by rw [s29, s10]; have := a.2; omega)), s29, s10]
  exact congrArg some (sI.2.2.2.2.2.2.2.2.2.2.2.2 a)

lemma Ctx3_rstore {s : State}
    (h : Ctx3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) s)
    (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) {x : ℕ} (hx : x < 3 * (nK q + 1))
    (v : ℝ) (t : ℕ) :
    Ctx3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
      { s with rmem := Function.update s.rmem x v, touched := t } := by
  have hrb := hl.rb; have hK : nK q ≤ k := kept_length_le q k
  exact ⟨Inp_rstore h.1 (by omega) v t, h.2.1, h.2.2.1, h.2.2.2⟩

/-- One scan and an addition (`sub = false`) or two subtractions (`sub = true`) at the home. -/
theorem scanUpd_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
    (hL : Laminar (LS G T samp)) (a : Fin m) (A : Fin (nK q + 1) → ℝ) (x y : Fin n) (sub : Bool) :
    Triple w p ω (fun s => Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a A s ∧ s.regs 16 = x ∧ s.regs 17 = y)
      (.seq scan (if sub then .seq subHome subHome else addHome))
      (fun o s => o = .normal ∧ Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a (fun s' => if sub then
          A s' - (if hidx q x y = s' then G.cap a else 0) - (if hidx q x y = s' then G.cap a else 0)
          else A s' + (if hidx q x y = s' then G.cap a else 0)) s)
      ((k + 1) * 74 + 60) := by
  have hw := hl.hw; have hrb := hl.rb
  have hK : nK q ≤ k := kept_length_le q k
  apply X_of
  rintro s ⟨hS, h16, h17⟩
  have sc := scan_triple (p := p) (ω := ω) hl s hS.1 x y h16 h17
  have hpost : Triple w p ω (fun t => t.mem = s.mem ∧ t.rmem = s.rmem ∧
        (∀ i, i ≠ 11 → i ≠ 12 → i ≠ 18 → i ≠ 19 → t.regs i = s.regs i) ∧ HomeR q x y (t.regs 18))
      (if sub then .seq subHome subHome else addHome)
      (fun o t => o = .normal ∧ Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a (fun s' => if sub then
          A s' - (if hidx q x y = s' then G.cap a else 0) - (if hidx q x y = s' then G.cap a else 0)
          else A s' + (if hidx q x y = s' then G.cap a else 0)) t) 36 := by
    apply X_of
    rintro t ⟨tm, trm, tfr, tH⟩
    have hb := tH.1
    have hbe : t.regs 18 = hidx q x y := homeR_unique hqi hqs hL tH
    have tS : Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
        a A t := by
      obtain ⟨⟨sI, s31, sR, sC⟩, s10, s13, s14, sA⟩ := hS
      refine ⟨⟨?_, (tfr 31 (by omega) (by omega) (by omega) (by omega)).trans s31,
        fun i hi u => by rw [tm]; exact sR i hi u, fun i hi => by rw [tm]; exact sC i hi⟩,
        (tfr 10 (by omega) (by omega) (by omega) (by omega)).trans s10,
        (tfr 13 (by omega) (by omega) (by omega) (by omega)).trans s13,
        (tfr 14 (by omega) (by omega) (by omega) (by omega)).trans s14,
        fun s' => by rw [trm]; exact sA s'⟩
      obtain ⟨g20, g21, g22, g23, g24, g26, g27, g28, g29, gP, gQ, gE, gR⟩ := sI
      exact ⟨(tfr 20 (by omega) (by omega) (by omega) (by omega)).trans g20,
        (tfr 21 (by omega) (by omega) (by omega) (by omega)).trans g21,
        (tfr 22 (by omega) (by omega) (by omega) (by omega)).trans g22,
        (tfr 23 (by omega) (by omega) (by omega) (by omega)).trans g23,
        (tfr 24 (by omega) (by omega) (by omega) (by omega)).trans g24,
        (tfr 26 (by omega) (by omega) (by omega) (by omega)).trans g26,
        (tfr 27 (by omega) (by omega) (by omega) (by omega)).trans g27,
        (tfr 28 (by omega) (by omega) (by omega) (by omega)).trans g28,
        (tfr 29 (by omega) (by omega) (by omega) (by omega)).trans g29,
        fun u => by rw [tm]; exact gP u, fun j => by rw [tm]; exact gQ j,
        fun e => by rw [tm]; exact gE e, fun e => by rw [trm]; exact gR e⟩
    obtain ⟨eH, eL, eC⟩ := rstore_home_eval hl tS hb rfl
    set hb' : Fin (nK q + 1) := ⟨t.regs 18, hb⟩ with hhb
    have hbe' : hidx q x y = hb' := Fin.ext (by simp [hhb, hbe])
    -- one update at the home slot
    have upd : ∀ (B : Fin (nK q + 1) → ℝ) (u : State) (c : ℝ),
        Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
          a B u → u.regs 18 = t.regs 18 →
        Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) a
          (fun s' => B s' + if hidx q x y = s' then c else 0)
          { u with rmem := (Function.update u.rmem (nK q + 1 + (nK q + 1) + t.regs 18)
              (B hb' + c)), touched := u.touch (nK q + 1 + (nK q + 1) + t.regs 18) } := by
      intro B u c hu hu18
      refine ⟨Ctx3_rstore hu.1 hl (by omega) _ _, hu.2.1, hu.2.2.1, hu.2.2.2.1, fun s' => ?_⟩
      simp only [Function.update_apply]
      by_cases hs : (s' : ℕ) = t.regs 18
      · have : s' = hb' := Fin.ext (by simp [hhb, hs])
        subst this
        rw [iteT (by rfl), hbe', iteT rfl]
      · rw [iteF (by omega), hu.2.2.2.2 s', hbe', iteF (fun h => hs (by rw [← h])), add_zero]
    cases sub
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine X_fin (X_rstore eH (rev_add eL eC)) ⟨rfl, ?_⟩
        (by simp only [Expr.size, RExpr.size, aHome, aCap]; omega)
      have := upd A t (G.cap a) tS rfl
      convert this using 2
    · simp only [↓reduceIte]
      set z := nK q + 1 + (nK q + 1) + t.regs 18 with hz
      set u1 : State :=
        { t with rmem := Function.update t.rmem z (A hb' - G.cap a), touched := t.touch z } with hu1
      have S1 := upd A t (-G.cap a) tS rfl
      have S1' : Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
          (RB := RB) a (fun s' => A s' - if hidx q x y = s' then G.cap a else 0) u1 := by
        convert S1 using 2
        split_ifs <;> ring
      obtain ⟨eH1, eL1, eC1⟩ := rstore_home_eval hl S1' hb (by simp [hu1])
      have S2 := upd _ u1 (-G.cap a) S1' (by simp [hu1])
      refine X_fin (X_seq (X_rstore eH (rev_sub eL eC)) (X_rstore eH1 (rev_sub eL1 eC1)))
        ⟨rfl, ?_⟩ (by simp only [Expr.size, RExpr.size, aHome, aCap]; omega)
      convert S2 using 2
      split_ifs <;> ring
  refine triple_cost_mono (triple_seq sc hpost) (by omega)

theorem TA {P : State → Prop} {r : ℕ} {e : Expr} {Q : State → Prop}
    (h : ∀ s, P s → ∃ v, e.eval w s = some v ∧ Q { s with regs := Function.update s.regs r v }) :
    Triple w p ω P (.assign r e) (fun o s => o = .normal ∧ Q s) (e.size + 1) :=
  triple_conseq (triple_assign r e _) (fun s hs => by
    obtain ⟨v, hv, hQ⟩ := h s hs; exact ⟨v, hv, rfl, hQ⟩) (fun _ _ h => h) le_rfl

lemma Stg_regs {a : Fin m} {A : Fin (nK q + 1) → ℝ} {s : State}
    (h : Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
      a A s) {r : ℕ} (hr : r = 16 ∨ r = 17) (v : ℕ) :
    Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) a A
      { s with regs := Function.update s.regs r v } := by
  obtain ⟨⟨sI, s31, sR, sC⟩, s10, s13, s14, sA⟩ := h
  refine ⟨⟨Inp_regs sI (by omega) v, ?_, sR, sC⟩, ?_, ?_, ?_, sA⟩ <;>
    simp only [Function.update_apply] <;> rw [iteF (by omega)] <;> assumption

/-- Load the ends of edge `a` into `r1, r2` and run a scan with an update. -/
def scanAt (r1 r2 : ℕ) (sub : Bool) : Stmt :=
  .seq (.assign 16 (.reg r1)) (.seq (.assign 17 (.reg r2))
    (.seq scan (if sub then .seq subHome subHome else addHome)))

theorem scanAt_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
    (hL : Laminar (LS G T samp)) (a : Fin m) (A : Fin (nK q + 1) → ℝ) {r1 r2 : ℕ}
    (x y : Fin n) (h1 : r1 = 13 ∧ x = (G.ends a).1 ∨ r1 = 14 ∧ x = (G.ends a).2)
    (h2 : r2 = 13 ∧ y = (G.ends a).1 ∨ r2 = 14 ∧ y = (G.ends a).2) (sub : Bool) :
    Triple w p ω (Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB) a A) (scanAt r1 r2 sub)
      (fun o s => o = .normal ∧ Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a (fun s' => if sub then
          A s' - (if hidx q x y = s' then G.cap a else 0) - (if hidx q x y = s' then G.cap a else 0)
          else A s' + (if hidx q x y = s' then G.cap a else 0)) s)
      ((k + 1) * 74 + 70) := by
  have hS := scanUpd_triple (p := p) (ω := ω) hl hqi hqs hL a A x y sub
  have hrv : ∀ s, Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
      (RB := RB) a A s → ∀ (r : ℕ) (z : Fin n),
      (r = 13 ∧ z = (G.ends a).1 ∨ r = 14 ∧ z = (G.ends a).2) → s.regs r = z := by
    intro s hs r z hz
    unfold Stg at hs
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs.2.2.1
    · exact hs.2.2.2.1
  have t1 := TA (w := w) (p := p) (ω := ω) (r := 16) (e := .reg r1)
    (P := Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
      a A)
    (Q := fun s => Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
      (RB := RB) a A s ∧ s.regs 16 = x)
    (fun s hs => ⟨x, by rw [ev_reg, hrv s hs r1 x h1], Stg_regs hs (Or.inl rfl) x, by simp⟩)
  have t2 := TA (w := w) (p := p) (ω := ω) (r := 17) (e := .reg r2)
    (P := fun s => Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
      (RB := RB) a A s ∧ s.regs 16 = x)
    (Q := fun s => Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
      (RB := RB) a A s ∧ s.regs 16 = x ∧ s.regs 17 = y)
    (fun s hs => ⟨y, by rw [ev_reg, hrv s hs.1 r2 y h2], Stg_regs hs.1 (Or.inr rfl) y,
      by simp [hs.2], by simp⟩)
  refine triple_cost_mono (triple_seq t1 (triple_seq t2 hS)) ?_
  simp only [Expr.size]; omega

theorem scanAdd_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
    (hL : Laminar (LS G T samp)) (a : Fin m) (A : Fin (nK q + 1) → ℝ) {r1 r2 : ℕ}
    (x y : Fin n) (h1 : r1 = 13 ∧ x = (G.ends a).1 ∨ r1 = 14 ∧ x = (G.ends a).2)
    (h2 : r2 = 13 ∧ y = (G.ends a).1 ∨ r2 = 14 ∧ y = (G.ends a).2) :
    Triple w p ω (Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB) a A) (scanAt r1 r2 false)
      (fun o s => o = .normal ∧ Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a (fun s' => A s' + (if hidx q x y = s' then G.cap a else 0)) s)
      ((k + 1) * 74 + 70) := by
  simpa using scanAt_triple (p := p) (ω := ω) hl hqi hqs hL a A x y h1 h2 false

theorem scanSub_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
    (hL : Laminar (LS G T samp)) (a : Fin m) (A : Fin (nK q + 1) → ℝ) {r1 r2 : ℕ}
    (x y : Fin n) (h1 : r1 = 13 ∧ x = (G.ends a).1 ∨ r1 = 14 ∧ x = (G.ends a).2)
    (h2 : r2 = 13 ∧ y = (G.ends a).1 ∨ r2 = 14 ∧ y = (G.ends a).2) :
    Triple w p ω (Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB) a A) (scanAt r1 r2 true)
      (fun o s => o = .normal ∧ Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) a (fun s' => A s' - (if hidx q x y = s' then G.cap a else 0) -
          (if hidx q x y = s' then G.cap a else 0)) s)
      ((k + 1) * 74 + 70) := by
  simpa using scanAt_triple (p := p) (ω := ω) hl hqi hqs hL a A x y h1 h2 true

/-- One edge: its two vertex homes get `+c(a)`, its edge home `−2c(a)`. -/
def edgeBody : Stmt :=
  .seq (.assign 13 (.load (aEdgeU (.reg 10)))) (.seq (.assign 14 (.load (aEdgeV (.reg 10))))
    (.seq (scanAt 13 13 false) (.seq (scanAt 14 14 false) (.seq (scanAt 13 14 true)
      (.assign 10 (.bin .add (.reg 10) (.const 1)))))))

def edgeLoop : Stmt := .loop (.bin .lt (.reg 10) (.reg 21)) edgeBody

/-- Phase 3: zero the node values, then accumulate over the edges. -/
def phase3 : Stmt :=
  .seq (.assign 10 (.const 0)) (.seq initLoop (.seq (.assign 10 (.const 0)) edgeLoop))

/-- The edge loop's invariant with `r` edges remaining. -/
def EI (r : ℕ) (s : State) : Prop :=
  Ctx3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) s ∧
    s.regs 10 + r = m ∧
    ∀ s' : Fin (nK q + 1), s.rmem (nK q + 1 + (nK q + 1) + s') = accV G q (s.regs 10) s'

theorem edgeBody_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
    (hL : Laminar (LS G T samp)) (r : ℕ) :
    Triple w p ω (EI (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB) (r + 1)) edgeBody
      (fun o s => o = .normal ∧ EI (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
        (EB := EB) (RB := RB) r s) ((k + 1) * 222 + 240) := by
  have hw := hl.hw; have heb := hl.eb; have hcb := hl.cb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  apply X_of
  rintro s ⟨hC, h10, hA⟩
  have ham : s.regs 10 < m := by omega
  set a : Fin m := ⟨s.regs 10, ham⟩ with ha
  obtain ⟨sI, s31, sR, sC⟩ := hC
  have s28 : s.regs 28 = EB := sI.2.2.2.2.2.2.2.1
  obtain ⟨mU, mV⟩ := sI.2.2.2.2.2.2.2.2.2.2.2.1 a
  have eU : (aEdgeU (.reg 10)).eval w s = some (EB + (a + a)) := by
    unfold aEdgeU
    rw [ev_add (ev_reg 28) (ev_add (ev_reg 10) (ev_reg 10) (by omega)) (by rw [s28]; omega), s28]
  set s1 : State := { s with regs := Function.update s.regs 13 (G.ends a).1 } with hs1
  have eV : (Expr.load (aEdgeV (.reg 10))).eval w s1 = some (((G.ends a).2 : Fin n) : ℕ) := by
    have e1 : (aEdgeU (.reg 10)).eval w s1 = some (EB + (a + a)) := by
      rw [← eU]; simp [hs1, aEdgeU, Expr.eval]
    unfold aEdgeV
    rw [ev_load (ev_add e1 (ev_const hw1) (by omega))]
    simp only [hs1]; rw [show EB + (a + a) + 1 = EB + 2 * a + 1 by ring, mV]
  set s2 : State := { s1 with regs := Function.update s1.regs 14 (G.ends a).2 } with hs2
  have hS2 : Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB)
      a (accV G q a) s2 := by
    refine ⟨⟨Inp_regs (Inp_regs sI (by omega) _) (by omega) _, by simp [hs2, hs1, s31], sR, sC⟩,
      by simp [hs2, hs1, ha], by simp [hs2, hs1], by simp [hs2], fun s' => ?_⟩
    rw [show s2.rmem = s.rmem from rfl, hA s']
  set u := (G.ends a).1 with hu
  set v := (G.ends a).2 with hv
  set A1 : Fin (nK q + 1) → ℝ := fun s' => accV G q a s' + (if hidx q u u = s' then G.cap a else 0)
    with hA1
  set A2 : Fin (nK q + 1) → ℝ := fun s' => A1 s' + (if hidx q v v = s' then G.cap a else 0)
    with hA2
  set A3 : Fin (nK q + 1) → ℝ := fun s' => A2 s' - (if hidx q u v = s' then G.cap a else 0) -
    (if hidx q u v = s' then G.cap a else 0) with hA3
  have b1 := scanAdd_triple (p := p) (ω := ω) hl hqi hqs hL a (accV G q a) (r1 := 13) (r2 := 13)
    u u (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  have b2 := scanAdd_triple (p := p) (ω := ω) hl hqi hqs hL a A1 (r1 := 14) (r2 := 14)
    v v (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  have b3 := scanSub_triple (p := p) (ω := ω) hl hqi hqs hL a A2 (r1 := 13) (r2 := 14)
    u v (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  have hlast := TA (w := w) (p := p) (ω := ω) (r := 10) (e := .bin .add (.reg 10) (.const 1))
    (P := Stg (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) a
      A3)
    (Q := EI (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) r)
    (fun t ht => ⟨a + 1, ?_, ?_⟩)
  · refine triple_cost_mono (X_seq (X_assign ((ev_load eU).trans (by
        rw [show EB + (a + a) = EB + 2 * a by ring, mU])))
      (X_seq (X_assign eV) (triple_seq (triple_conseq b1 (fun t ht => ht ▸ hS2) (fun _ _ h => h)
        le_rfl) (triple_seq b2 (triple_seq b3 hlast))))) ?_
    simp only [Expr.size, aEdgeU, aEdgeV]; omega
  · obtain ⟨-, t10, -, -, -⟩ := ht
    rw [ev_add (ev_reg 10) (ev_const hw1) (by rw [t10]; simp [ha]; omega), t10]
  · obtain ⟨⟨tI, t31, tR, tC⟩, t10, -, -, tA⟩ := ht
    refine ⟨⟨Inp_regs tI (by omega) _, by simp [t31], tR, tC⟩, by simp [ha]; omega, fun s' => ?_⟩
    rw [show ({ t with regs := Function.update t.regs 10 (↑a + 1) } : State).rmem = t.rmem from rfl,
      tA s']
    simp only [Function.update_self]
    have hsucc := accV_succ (G := G) (q := q) (a : ℕ) a.2 s'
    simp only [Fin.eta] at hsucc
    rw [hsucc]
    simp only [hA3, hA2, hA1, delta, h1f, h2f, h3f, hu, hv]
    by_cases c1 : hidx q (G.ends a).1 (G.ends a).1 = s' <;>
      by_cases c2 : hidx q (G.ends a).2 (G.ends a).2 = s' <;>
        by_cases c3 : hidx q (G.ends a).1 (G.ends a).2 = s' <;> simp [c1, c2, c3] <;> ring

/-- After phase 3: the node values are the accumulated edge changes. -/
def Post3 (s : State) : Prop :=
  Ctx3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) s ∧
    ∀ s' : Fin (nK q + 1), s.rmem (nK q + 1 + (nK q + 1) + s') = accV G q m s'

theorem phase3_triple (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w)
    (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
    (hL : Laminar (LS G T samp)) :
    Triple w p ω (Ctx3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
        (RB := RB)) phase3
      (fun o s => o = .normal ∧ Post3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0)
        (CB := CB) (EB := EB) (RB := RB) s)
      ((k + 1) * 16 + m * ((k + 1) * 222 + 245) + 20) := by
  have hw := hl.hw; have hrb := hl.rb
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hK : nK q ≤ k := kept_length_le q k
  set N := nK q + 1 with hN
  -- the initialisation loop
  let II : ℕ → State → Prop := fun r s =>
    Ctx3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB) s ∧
      s.regs 10 = N - r ∧ r ≤ N ∧ ∀ s' : Fin N, (s' : ℕ) < N - r → s.rmem (N + N + s') = 0
  have hib : ∀ r, Triple w p ω (II (r + 1)) initBody (fun o s => o = .normal ∧ II r s) 12 := by
    intro r
    apply X_of
    rintro s ⟨hC, s10, hr, sZ⟩
    have s31 : s.regs 31 = N := hC.2.1
    have eH : (aHome (.reg 10)).eval w s = some (N + N + (N - (r + 1))) := by
      unfold aHome
      rw [ev_add (ev_add (ev_reg 31) (ev_reg 31) (by rw [s31]; omega)) (ev_reg 10)
        (by rw [s31, s10]; omega), s31, s10]
    refine X_fin (X_seq (X_rstore eH (by simp [RExpr.eval] : RExpr.zero.eval w s = some 0))
      (X_assign (r := 10) (v := N - r) ?_)) ⟨rfl, ?_, by simp, by omega, fun s' hs' => ?_⟩
      (by simp [Expr.size, RExpr.size, aHome])
    · rw [ev_add (ev_reg 10) (ev_const hw1) (by simp [s10]; omega)]
      simp only [s10]; congr 1; omega
    · exact ⟨Inp_regs (Inp_rstore hC.1 (by omega) _ _) (by omega) _, by simp [s31, hN], hC.2.2.1,
        hC.2.2.2⟩
    · simp only [Function.update_apply]
      by_cases h : (s' : ℕ) = N - (r + 1)
      · rw [iteT (by omega)]
      · rw [iteF (by omega)]; exact sZ s' (by omega)
  have hinit := triple_loop (w := w) (p := p) (ω := ω) (I := II)
    (e := .bin .lt (.reg 10) (.reg 31)) (b := 12)
    (fun r s hs => ⟨1, by
        rw [ev_lt (ev_reg 10) (ev_reg 31) hw1, hs.2.1, hs.1.2.1, iteT (by have := hs.2.2.1; omega)],
      one_ne_zero⟩)
    (fun s hs => by rw [ev_lt (ev_reg 10) (ev_reg 31) hw1, hs.2.1, hs.1.2.1, iteF (by omega)])
    hib N
  have hedge := triple_loop (w := w) (p := p) (ω := ω)
    (I := EI (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB) (RB := RB))
    (e := .bin .lt (.reg 10) (.reg 21)) (b := (k + 1) * 222 + 240)
    (fun r s hs => ⟨1, by
        rw [ev_lt (ev_reg 10) (ev_reg 21) hw1, hs.1.1.2.1, iteT (by have := hs.2.1; omega)],
      one_ne_zero⟩)
    (fun s hs => by rw [ev_lt (ev_reg 10) (ev_reg 21) hw1, hs.1.1.2.1]; simp; have := hs.2.1; omega)
    (edgeBody_triple hl hqi hqs hL) m
  apply X_of
  intro s hC
  refine triple_cost_mono (X_seq (X_assign (r := 10) (v := 0) (ev_const (by omega)))
    (triple_seq (triple_conseq hinit (fun t ht => ?_) (fun o t ht => ht) le_rfl)
      (triple_seq (TA (Q := EI (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB)
          (EB := EB) (RB := RB) m) (fun t ht => ⟨0, ev_const (by omega), ?_⟩))
        (triple_conseq hedge (fun _ h => h) (fun o t ht => ⟨ht.1, ht.2.1, ?_⟩) le_rfl)))) ?_
  · subst ht
    exact ⟨⟨Inp_regs hC.1 (by omega) _, by simp [hC.2.1], hC.2.2.1, hC.2.2.2⟩, by simp, le_rfl,
      fun s' hs' => by simp at hs'⟩
  · obtain ⟨tC, -, -, tZ⟩ := ht
    refine ⟨⟨Inp_regs tC.1 (by omega) _, by simp [tC.2.1], tC.2.2.1, tC.2.2.2⟩, by simp,
      fun s' => ?_⟩
    rw [show ({ t with regs := Function.update t.regs 10 0 } : State).rmem = t.rmem from rfl,
      tZ s' (by simp)]
    simp [accV]
  · obtain ⟨-, t10, tA⟩ := ht.2
    intro s'; rw [tA s', show t.regs 10 = m by omega]
  · simp only [Expr.size]; ring_nf; omega

end Phase3

/-! ### (H) The whole pipeline -/

section Final

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m k : ℕ} {G : Multigraph (Fin n) (Fin m)} {T : RootedTree (Fin n)}
  {q : Fin k → T.TEdge × T.TEdge} {PB QB F0 CB EB RB : ℕ} {samp : Finset (Fin m)}

/-- Registers for the hierarchy program: `k := N`, `n`, `B := F0 − 2N`. -/
def setupH : Stmt :=
  .seq (.assign 1 (.reg 31)) (.seq (.assign 2 (.reg 20))
    (.assign 3 (.bin .sub (.reg 26) (.bin .add (.reg 31) (.reg 31)))))

/-- **The candidate-evaluation pipeline.** Phase 1 (deduplicate the listed pairs; bitmaps and
sizes of their shores), phase 2 (the universal row), phase 3 (home values, real memory), then the
hierarchy's parent array (`hierProg`), a topological order (`topoProg`) and the evaluation
(`evalProg`). -/
def pipeline : Stmt :=
  .seq phase1 (.seq phase2 (.seq phase3 (.seq setupH (.seq Hierarchy.hierProg
    (.seq (.assign 0 (.const 0)) (.seq TopoOrder.topoProg (.seq (.assign 0 (.reg 1)) evalProg)))))))

lemma mem_bitS_iff {j v : ℕ} (hj : j < nK q + 1) (hv : v < n) :
    v ∈ bitS q j ↔ (⟨v, hv⟩ : Fin n) ∈ rowSet q j := by
  rw [bitS, diteT hj, mem_map, nu_eq_rowSet]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro h; exact ⟨_, h, rfl⟩

/-- The accumulated changes after all edges are the home values. -/
lemma accV_all (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
    (hL : Laminar (LS G T samp)) (s : Fin (nK q + 1)) :
    accV G q m s = homeVal (LS G T samp) G (eNum hqi hqs s) := by
  rw [homeVal_eq hqi hqs hL (fun x => hidx q x x) (fun a => hidx q (G.ends a).1 (G.ends a).2)
    (fun x => isHome_of_homeR (hidx_spec x x)) (fun a => isHome_of_homeR (hidx_spec _ _)) s]
  unfold accV
  congr 1
  ext a; simp

/-- The cost bound of the pipeline. -/
def pipeCost (n m k : ℕ) : ℕ :=
  k * (k * 40 + n * (n * 52 + 64) + 84) + n * 20 + m * ((k + 1) * 222 + 245) +
    38 * (k + 1) * n + 64 * (k + 1) * (k + 1) + 400 * (k + 1) + 200

/-- **The candidate evaluation of Theorem 5.1 as one verified machine program.**

Input (`Inp`): a rooted spanning tree `T` (parent array), the candidate family listed injectively
as `q : Fin k → T.TEdge × T.TEdge` (its pairs as vertex numbers), the multigraph's edge ends and
capacities, in the layout `Lay`. With the contraction `π` of the sample (as in `family_min_eq`),
the program halts with `rmem (3N) = min_{(e,f) ∈ family} c(δ(sub2 e f))`, `N` the number of
hierarchy nodes (distinct candidate shores plus the universal set). Cost `≤ pipeCost n m k`:
`O(k·n² + k² + m·k)` — polynomial, not linear. -/
theorem pipeline_triple {W : Type*} [Fintype W] [DecidableEq W] (π : Fin n → W)
    (hsurj : Function.Surjective π) (hπ : ∀ u w, π u = π w ↔ G.Joined samp u w)
    (h : (family G T samp).Nonempty)
    (hqi : Function.Injective q) (hqs : ∀ x, x ∈ family G T samp ↔ ∃ j, q j = x)
    (hl : Lay PB QB F0 CB EB RB (n := n) (m := m) (k := k) w) :
    Triple w p ω (Inp G q PB QB F0 CB EB RB) pipeline
      (fun o s => o = .normal ∧
        s.rmem (hN (LS G T samp) + hN (LS G T samp) + hN (LS G T samp)) =
          (family G T samp).inf' h fun x => G.cutCap (T.sub2 x.1 x.2))
      (pipeCost n m k) := by
  have hw := hl.hw; have hcb := hl.cb; have hf4 := hl.f4; have hn := hl.hn
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  have hL : Laminar (LS G T samp) := family_laminar π hsurj hπ T.root
  have hK : nK q ≤ k := kept_length_le q k
  have hNn : (nK q + 1) * n ≤ (k + 1) * n := Nat.mul_le_mul_right n (by omega)
  have hNN : (nK q + 1) * (nK q + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hNe : hN (LS G T samp) = nK q + 1 := hN_eq hqi hqs
  set T' := mTree hqi hqs hL with hT'
  -- the evaluation, from the hierarchy layout and the home values
  have hE : ∀ (R : ℕ → ℝ), (∀ x : Fin (nK q + 1),
      R (nK q + 1 + (nK q + 1) + x) = homeVal (LS G T samp) G (eNum hqi hqs x)) →
      ∀ σ : Fin (nK q + 1) ≃ Fin (nK q + 1), TreeDP.Topo T' σ →
      Triple w p ω (fun t => TreeDP.Layout T' σ t ∧ t.rmem = R)
        (.seq (.assign 0 (.reg 1)) evalProg)
        (fun o t => o = .normal ∧
          t.rmem (hN (LS G T samp) + hN (LS G T samp) + hN (LS G T samp)) =
            (family G T samp).inf' h fun x => G.cutCap (T.sub2 x.1 x.2))
        (90 * (nK q + 1) + 13) := by
    intro R hR σ hσ
    have hev := evalProg_triple (w := w) (p := p) (ω := ω) (by omega) T' σ hσ
      (fun x => homeVal (LS G T samp) G (eNum hqi hqs x))
    have ha : Triple w p ω (fun t => TreeDP.Layout T' σ t ∧ t.rmem = R) (.assign 0 (.reg 1))
        (fun o t => o = .normal ∧ (TreeDP.Layout T' σ t ∧ t.regs 0 = nK q + 1 ∧
          ∀ x : Fin (nK q + 1), t.rmem (nK q + 1 + (nK q + 1) + x) =
            homeVal (LS G T samp) G (eNum hqi hqs x))) 2 := by
      refine TA (fun t ht => ⟨nK q + 1, by rw [ev_reg, ht.1.1], ?_, by simp, fun x => ?_⟩)
      · obtain ⟨⟨l1, l2, l3⟩, -⟩ := ht
        refine ⟨?_, fun j hj => l2 j hj, fun v => l3 v⟩
        show Function.update t.regs 0 (nK q + 1) 1 = nK q + 1
        rw [Function.update_of_ne (by omega)]; exact l1
      · show t.rmem _ = _
        rw [ht.2]; exact hR x
    refine triple_cost_mono (triple_seq ha (triple_conseq hev (fun _ h => h)
      (fun o t ht => ⟨ht.1, ?_⟩) le_rfl)) (by omega)
    have hacc := ht.2
    simp only [hT', subtree_mTree hqi hqs hL] at hacc
    rw [inf_mTree hqi hqs hL π hsurj hπ h] at hacc
    unfold accOf at hacc
    rw [hNe]
    split_ifs at hacc with h4
    · exact absurd hacc.symm WithTop.coe_ne_top
    · exact WithTop.coe_injective hacc
  -- after phase 3
  have htail : ∀ s, Post3 (G := G) (q := q) (PB := PB) (QB := QB) (F0 := F0) (CB := CB) (EB := EB)
      (RB := RB) s →
      Triple w p ω (· = s) (.seq setupH (.seq Hierarchy.hierProg (.seq (.assign 0 (.const 0))
        (.seq TopoOrder.topoProg (.seq (.assign 0 (.reg 1)) evalProg)))))
        (fun o s => o = .normal ∧
          s.rmem (hN (LS G T samp) + hN (LS G T samp) + hN (LS G T samp)) =
            (family G T samp).inf' h fun x => G.cutCap (T.sub2 x.1 x.2))
        (38 * (nK q + 1) * n + 64 * (nK q + 1) * (nK q + 1) + 98 * (nK q + 1) +
          151 * (nK q + 1) + 90 * (nK q + 1) + 80) := by
    intro s ⟨⟨sI, s31, sR, sC⟩, sA⟩
    have s20 : s.regs 20 = n := sI.1
    have s26 : s.regs 26 = F0 := sI.2.2.2.2.2.1
    set B := F0 - (nK q + 1 + (nK q + 1)) with hB
    set s3 : State := { { { s with regs := Function.update s.regs 1 (nK q + 1) } with
      regs := Function.update (Function.update s.regs 1 (nK q + 1)) 2 n } with
      regs := Function.update (Function.update (Function.update s.regs 1 (nK q + 1)) 2 n) 3 B }
      with hs3
    have e3 : (Expr.bin .sub (.reg 26) (.bin .add (.reg 31) (.reg 31))).eval w
        ({ s with regs := Function.update (Function.update s.regs 1 (nK q + 1)) 2 n } : State) =
          some B := by
      have r26 : (Function.update (Function.update s.regs 1 (nK q + 1)) 2 n) 26 = F0 := by
        simp [s26]
      have r31 : (Function.update (Function.update s.regs 1 (nK q + 1)) 2 n) 31 = nK q + 1 := by
        simp [s31]
      rw [ev_sub (ev_reg 26) (ev_add (ev_reg 31) (ev_reg 31) (by simp only; rw [r31]; omega))
        (by simp only; rw [r26]; omega)]
      simp only; rw [r26, r31]
    have hsetup : Triple w p ω (· = s) setupH (fun o x => o = .normal ∧ x = s3) 13 := by
      refine X_fin (X_seq (X_assign (r := 1) (v := nK q + 1) (by rw [ev_reg, s31]))
        (X_seq (X_assign (r := 2) (v := n) (by simp [ev_reg, s20])) (X_assign e3))) ⟨rfl, rfl⟩
        (by simp [Expr.size])
    have hFr : Hierarchy.Fr (nK q + 1) n B (bitS q) s3 := by
      refine ⟨by simp [hs3], by simp [hs3], by simp [hs3], fun j hj v hv => ?_⟩
      have hBN : B + (nK q + 1) + (nK q + 1) = F0 := by omega
      rw [hBN, show (s3.mem = s.mem) from rfl, sR j hj ⟨v, hv⟩]
      simp only [mem_bitS_iff hj hv]
    have hH := triple_rframe (Hierarchy.hierProg_triple (w := w) (p := p) (ω := ω)
      (fam_bitS hqi hqs hL hn) (B := B) (by omega) (by omega)) noRW_hierProg s.rmem
    have hT := triple_rframe (TopoOrder.topoProg_triple (w := w) (p := p) (ω := ω) (T := T')
      (by omega)) noRW_topoProg s.rmem
    have hR : ∀ x : Fin (nK q + 1), s.rmem (nK q + 1 + (nK q + 1) + x) =
        homeVal (LS G T samp) G (eNum hqi hqs x) := fun x => (sA x).trans (accV_all hqi hqs hL x)
    have hEx : Triple w p ω (fun t => ∃ σ, TreeDP.Layout T' σ t ∧ TreeDP.Topo T' σ ∧
          t.rmem = s.rmem) (.seq (.assign 0 (.reg 1)) evalProg)
        (fun o t => o = .normal ∧
          t.rmem (hN (LS G T samp) + hN (LS G T samp) + hN (LS G T samp)) =
            (family G T samp).inf' h fun x => G.cutCap (T.sub2 x.1 x.2))
        (90 * (nK q + 1) + 13) :=
      triple_exists_pre fun σ => fun t ⟨hl', ht', hr'⟩ => hE s.rmem hR σ ht' t ⟨hl', hr'⟩
    have hz : Triple w p ω (fun t => (Hierarchy.Fr (nK q + 1) n B (bitS q) t ∧
          ∀ i < nK q + 1, Hierarchy.Spec (nK q + 1) (bitS q) i (t.mem (nK q + 1 + i))) ∧
          t.rmem = s.rmem) (.assign 0 (.const 0))
        (fun o t => o = .normal ∧ ((t.regs 1 = nK q + 1 ∧
          (∀ u : Fin (nK q + 1), t.mem (nK q + 1 + u) = T'.parent u) ∧ t.regs 0 = 0) ∧
          t.rmem = s.rmem)) 2 := by
      refine TA (fun t ht => ⟨0, ev_const (by omega), ⟨?_, fun u => ?_, by simp⟩, ht.2⟩)
      · show Function.update t.regs 0 0 1 = nK q + 1
        rw [Function.update_of_ne (by omega)]; exact ht.1.1.1
      · exact parent_of_spec hqi hqs hL u.2 (ht.1.2 u u.2)
    have hHc : Triple w p ω (· = s3) Hierarchy.hierProg
        (fun o t => o = .normal ∧ ((Hierarchy.Fr (nK q + 1) n B (bitS q) t ∧
          ∀ i < nK q + 1, Hierarchy.Spec (nK q + 1) (bitS q) i (t.mem (nK q + 1 + i))) ∧
          t.rmem = s.rmem))
        (38 * (nK q + 1) * n + 64 * (nK q + 1) * (nK q + 1) + 98 * (nK q + 1) + 15) :=
      triple_conseq hH (fun t ht => by subst ht; exact ⟨hFr, rfl⟩)
        (fun o t ht => ⟨ht.1.1, ⟨ht.1.2.1, ht.1.2.2⟩, ht.2⟩) le_rfl
    have hTc : Triple w p ω (fun t => (t.regs 1 = nK q + 1 ∧
          (∀ u : Fin (nK q + 1), t.mem (nK q + 1 + u) = T'.parent u) ∧ t.regs 0 = 0) ∧
          t.rmem = s.rmem) TopoOrder.topoProg
        (fun o t => o = .normal ∧ ∃ σ, TreeDP.Layout T' σ t ∧ TreeDP.Topo T' σ ∧
          t.rmem = s.rmem) (151 * (nK q + 1) + 28) :=
      triple_conseq hT (fun t ht => ht) (fun o t ht => by
        obtain ⟨⟨ho, σ, hl', ht'⟩, hr⟩ := ht; exact ⟨ho, σ, hl', ht', hr⟩) le_rfl
    refine triple_cost_mono (X_seq hsetup (triple_seq hHc (triple_seq hz (triple_seq hTc hEx)))) ?_
    omega
  have a1 : 38 * (nK q + 1) * n ≤ 38 * (k + 1) * n :=
    Nat.mul_le_mul_right n (Nat.mul_le_mul_left 38 (by omega))
  have a2 : 64 * (nK q + 1) * (nK q + 1) ≤ 64 * (k + 1) * (k + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 64 (by omega)) (by omega)
  refine triple_cost_mono (triple_seq (phase1_triple (p := p) (ω := ω) (G := G) (q := q) hl)
    (triple_seq (phase2_triple hl) (triple_seq (phase3_triple hl hqi hqs hL) (X_of htail)))) ?_
  unfold pipeCost
  omega

end Final

end

end ExactMinCut.Section05.Pipeline

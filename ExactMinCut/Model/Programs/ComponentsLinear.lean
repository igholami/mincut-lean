import Mathlib
import ExactMinCut.Model.Programs.ConnectedComponents

/-!
# A verified linear-time connected-components program

A second deterministic graph program on the machine model (`Model/Machine.lean`), verified with
the cost-annotated program logic (`Model/Logic.lean`). It labels the components of a multigraph
in `O(n + m)` unit operations, with **normalised** labels `0, …, c − 1`, and returns `c`.

**Input layout** (as in `ConnectedComponents.lean`). A multigraph `G` on `Fin n` with edges
`Fin m`; edge `j` has its endpoints at word addresses `2j`, `2j + 1`. Registers `0 = n`, `1 = m`,
`2 = B` with `2m ≤ B`. Work arrays above `B`: labels `LAB = B`, list heads `HD = B + n`,
next pointers `NX = B + 2n` (one per endpoint slot), and a stack `SK = B + 2n + 2m`.

**Algorithm.**
1. `LAB[x] := n` (unlabelled) and `HD[x] := 0` (empty list) for every vertex.
2. Adjacency lists as linked lists of endpoint slots: for each slot `k < 2m` with vertex
   `x = mem[k]`: `NX[k] := HD[x]`, `HD[x] := k + 1` (pointer `0` is nil, `k + 1` is slot `k`).
3. Depth-first search as one flat loop with constant work per iteration:
   * stack non-empty, top `v`, list of `v` non-empty with first slot `k`: advance `HD[v]`; the
     neighbour is `u = mem[k + 1 − 2(k mod 2)]` (the other end of the same edge); if `u` is
     unlabelled, label it `c − 1` and push it;
   * stack non-empty, list of `v` empty: pop;
   * stack empty: if vertex `s` is unlabelled, label it `c`, push it and increment `c`;
     then increment `s`.

The loop makes exactly `2n + 2m` iterations: the potential is `(n − s)` plus, for every vertex not
yet finished, one more than the length of its remaining list.

**Proof structure.** A pure abstract state `AS` and an abstract invariant `AInv` with a ghost
"remaining list" `R x` per vertex; five abstract step lemmas (one per branch) preserve `AInv` and
decrease the potential `Φ` by exactly one. The machine layer shows that each branch of the loop
body refines the corresponding abstract step (`Rep`).

**Main result.** `componentsLin_triple`: from any state holding the input, with
`2m ≤ B` and `B + 3n + 2m + 2 < 2^w`, the program halts normally and
* `mem (B + x) < c` for every vertex, where `c` is register `5`;
* `mem (B + x) = mem (B + y) ↔ G.Joined univ x y`;
* every value `l < c` is the label of some vertex;
* the edge array is unchanged;
* the cost is at most `352 n + 390 m + 60` unit operations (linear).
-/

namespace ExactMinCut.Model.Programs.CCLin

open ExactMinCut.Model ExactMinCut.Graph Finset

/-! ### Linked lists in memory -/

/-- `Chain nx p l`: following next pointers `nx` from pointer `p` (`0` = nil, `k + 1` = slot `k`)
lists the slots `l`. -/
inductive Chain (nx : ℕ → ℕ) : ℕ → List ℕ → Prop
  | nil : Chain nx 0 []
  | cons {k : ℕ} {l : List ℕ} : Chain nx (nx k) l → Chain nx (k + 1) (k :: l)

lemma Chain.eq_nil {nx : ℕ → ℕ} {l : List ℕ} (h : Chain nx 0 l) : l = [] := by
  cases h; rfl

lemma Chain.succ {nx : ℕ → ℕ} {k : ℕ} {l : List ℕ} (h : Chain nx (k + 1) l) :
    ∃ l', l = k :: l' ∧ Chain nx (nx k) l' := by
  cases h with
  | cons h => exact ⟨_, rfl, h⟩

lemma Chain.congr {nx nx' : ℕ → ℕ} {p : ℕ} {l : List ℕ} (h : Chain nx p l)
    (hc : ∀ k ∈ l, nx' k = nx k) : Chain nx' p l := by
  induction h with
  | nil => exact .nil
  | @cons k l h ih =>
    refine .cons ?_
    rw [hc k (List.mem_cons_self ..)]
    exact ih (fun k' hk' => hc k' (List.mem_cons_of_mem _ hk'))

/-- The slots `k < i` at vertex `x`, newest first. -/
def adjL (EP : ℕ → ℕ) (i x : ℕ) : List ℕ :=
  ((List.range i).filter (fun k => decide (EP k = x))).reverse

lemma mem_adjL {EP : ℕ → ℕ} {i x k : ℕ} : k ∈ adjL EP i x ↔ k < i ∧ EP k = x := by
  simp [adjL]

lemma adjL_zero (EP : ℕ → ℕ) (x : ℕ) : adjL EP 0 x = [] := by simp [adjL]

lemma adjL_succ (EP : ℕ → ℕ) (i x : ℕ) :
    adjL EP (i + 1) x = if EP i = x then i :: adjL EP i x else adjL EP i x := by
  by_cases h : EP i = x <;> simp [adjL, List.range_succ, List.filter_append, h]

lemma sum_len_adjL {EP : ℕ → ℕ} {n : ℕ} :
    ∀ i, (∀ k < i, EP k < n) → ∑ x ∈ range n, (adjL EP i x).length = i
  | 0, _ => by simp [adjL_zero]
  | i + 1, h => by
    have ih := sum_len_adjL i (fun k hk => h k (by omega))
    have hlen : ∀ x, (adjL EP (i + 1) x).length =
        (adjL EP i x).length + if EP i = x then 1 else 0 := by
      intro x; rw [adjL_succ]; split_ifs <;> simp
    have hi : EP i ∈ range n := mem_range.2 (h i (by omega))
    rw [sum_congr rfl (fun x _ => hlen x), sum_add_distrib, ih, sum_ite_eq]
    simp [hi]

lemma append_eq_self {pre l : List ℕ} (h : pre ++ l = l) : pre = [] := by
  have := congrArg List.length h
  rw [List.length_append] at this
  exact List.length_eq_zero_iff.1 (by omega)

/-! ### The other end of an endpoint slot -/

/-- Slot `2j ↔ 2j + 1`. -/
def oth (k : ℕ) : ℕ := k + 1 - 2 * (k % 2)

lemma oth_oth (k : ℕ) : oth (oth k) = k := by
  unfold oth
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have : (k + 1) % 2 = 1 := by omega
    rw [h]; simp only [mul_zero, Nat.sub_zero, this]; omega
  · have : (k - 1) % 2 = 0 := by omega
    have e : k + 1 - 2 * 1 = k - 1 := by omega
    rw [h, e, this]; omega

lemma oth_lt {k M : ℕ} (hk : k < 2 * M) : oth k < 2 * M := by
  unfold oth; omega

/-! ### Pigeonhole -/

lemma lt_of_injOn {a n z : ℕ} (f : ℕ → ℕ) (hf : ∀ i < a, f i < n)
    (hinj : ∀ i < a, ∀ j < a, f i = f j → i = j) (hz : z < n) (hne : ∀ i < a, f i ≠ z) :
    a < n := by
  have h1 : ((range a).image f).card = a := by
    rw [card_image_of_injOn]; · simp
    intro i hi j hj hij; exact hinj i (by simpa using hi) j (by simpa using hj) hij
  have h2 : (range a).image f ⊆ (range n).erase z := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    have hi' : i < a := by simpa using hi
    exact mem_erase.2 ⟨hne i hi', mem_range.2 (hf i hi')⟩
  have h3 := card_le_card h2
  rw [h1, card_erase_of_mem (mem_range.2 hz), card_range] at h3
  omega

/-! ### The abstract search -/

/-- Abstract state of the search: next start vertex `s`, stack height `t`, component counter
`c`, labels, list heads and stack contents. -/
structure AS where
  s : ℕ
  t : ℕ
  c : ℕ
  lab : ℕ → ℕ
  hd : ℕ → ℕ
  stk : ℕ → ℕ

/-- Scan an edge from `v` to the unlabelled `u`: advance `v`'s list, label and push `u`. -/
def pushSt (σ : AS) (v u nk : ℕ) : AS :=
  { σ with hd := Function.update σ.hd v nk, lab := Function.update σ.lab u (σ.c - 1),
           stk := Function.update σ.stk σ.t u, t := σ.t + 1 }

/-- Scan an edge to a labelled vertex: advance `v`'s list. -/
def skipSt (σ : AS) (v nk : ℕ) : AS := { σ with hd := Function.update σ.hd v nk }

/-- Pop the stack. -/
def popSt (σ : AS) : AS := { σ with t := σ.t - 1 }

/-- Open a new component at `s`. -/
def openSt (σ : AS) : AS :=
  { σ with s := σ.s + 1, t := 1, c := σ.c + 1, lab := Function.update σ.lab σ.s σ.c,
           stk := Function.update σ.stk 0 σ.s }

/-- Skip the already labelled start vertex `s`. -/
def nextSt (σ : AS) : AS := { σ with s := σ.s + 1 }

section Abstract

variable (n M2 : ℕ) (EP NX : ℕ → ℕ) (J : ℕ → ℕ → Prop)

/-- `x` is on the stack. -/
def OnS (σ : AS) (x : ℕ) : Prop := ∃ i < σ.t, σ.stk i = x

/-- `x` is finished: labelled and off the stack. -/
def Done (σ : AS) (x : ℕ) : Prop := σ.lab x ≠ n ∧ ¬ OnS σ x

/-- Hypotheses on the endpoint map and the connectivity relation. -/
structure Hyp : Prop where
  ep_lt : ∀ k < M2, EP k < n
  oth_lt : ∀ k < M2, oth k < M2
  J_edge : ∀ k < M2, J (EP k) (EP (oth k))
  J_refl : ∀ x < n, J x x
  J_symm : ∀ x y, J x y → J y x
  J_trans : ∀ x y z, J x y → J y z → J x z

/-- The abstract invariant, with ghost remaining lists `R`. -/
structure AInv (σ : AS) (R : ℕ → List ℕ) : Prop where
  s_le : σ.s ≤ n
  c_le : σ.c ≤ n
  chain : ∀ x < n, Chain NX (σ.hd x) (R x)
  pre : ∀ x < n, ∃ pre, pre ++ R x = adjL EP M2 x ∧ ∀ k ∈ pre, σ.lab (EP (oth k)) = σ.lab x
  unl : ∀ x < n, σ.lab x = n → R x = adjL EP M2 x
  done : ∀ x < n, Done n σ x → R x = []
  stk_lt : ∀ i < σ.t, σ.stk i < n
  stk_lab : ∀ i < σ.t, σ.lab (σ.stk i) + 1 = σ.c
  stk_inj : ∀ i < σ.t, ∀ j < σ.t, σ.stk i = σ.stk j → i = j
  lab_lt : ∀ x < n, σ.lab x = n ∨ σ.lab x < σ.c
  lab_J : ∀ x < n, ∀ y < n, σ.lab x ≠ n → σ.lab x = σ.lab y → J x y
  used : ∀ l < σ.c, ∃ x < n, σ.lab x = l
  below : ∀ x < σ.s, σ.lab x ≠ n

open Classical in
/-- The potential: remaining start positions plus, for every unfinished vertex, one more than
its remaining list. -/
noncomputable def Φ (σ : AS) (R : ℕ → List ℕ) : ℕ :=
  (n - σ.s) + ∑ x ∈ range n, if Done n σ x then 0 else (R x).length + 1

end Abstract

/-! ### Abstract steps -/

section Steps

variable {n M2 : ℕ} {EP NX : ℕ → ℕ} {J : ℕ → ℕ → Prop}

lemma sum_dec {f g : ℕ → ℕ} {v n : ℕ} (hv : v < n)
    (h : ∀ x < n, f x = g x + if x = v then 1 else 0) :
    ∑ x ∈ range n, f x = ∑ x ∈ range n, g x + 1 := by
  rw [sum_congr rfl (fun x hx => h x (mem_range.1 hx)), sum_add_distrib, sum_ite_eq']
  simp [hv]

lemma mem_R {σ : AS} {R : ℕ → List ℕ} (h : AInv n M2 EP NX J σ R) {x k : ℕ} (hx : x < n)
    (hk : k ∈ R x) : k < M2 ∧ EP k = x := by
  obtain ⟨pre, hpre, -⟩ := h.pre x hx
  exact mem_adjL.1 (hpre ▸ List.mem_append_right _ hk)

/-- Facts about the top of a non-empty stack with a non-empty list. -/
lemma scan_facts {σ : AS} {R : ℕ → List ℕ} (hH : Hyp n M2 EP J) (h : AInv n M2 EP NX J σ R)
    (ht : σ.t ≠ 0) {k : ℕ} (hk : σ.hd (σ.stk (σ.t - 1)) = k + 1) :
    σ.stk (σ.t - 1) < n ∧ k < M2 ∧ EP k = σ.stk (σ.t - 1) ∧ EP (oth k) < n ∧
      σ.lab (σ.stk (σ.t - 1)) + 1 = σ.c ∧ ∃ l, R (σ.stk (σ.t - 1)) = k :: l ∧ Chain NX (NX k) l := by
  have hvt : σ.t - 1 < σ.t := by omega
  have hvn := h.stk_lt _ hvt
  have hch := h.chain _ hvn
  rw [hk] at hch
  obtain ⟨l, hl, hcl⟩ := hch.succ
  obtain ⟨hkM, hkv⟩ := mem_R h hvn (k := k) (by rw [hl]; exact List.mem_cons_self ..)
  exact ⟨hvn, hkM, hkv, hH.ep_lt _ (hH.oth_lt _ hkM), h.stk_lab _ hvt, l, hl, hcl⟩

/-- The stack holds at most `n` vertices. -/
lemma stk_le {σ : AS} {R : ℕ → List ℕ} (h : AInv n M2 EP NX J σ R) : σ.t ≤ n := by
  have h1 : ((range σ.t).image σ.stk).card = σ.t := by
    rw [card_image_of_injOn]; · simp
    intro i hi j hj hij; exact h.stk_inj i (by simpa using hi) j (by simpa using hj) hij
  have h2 : (range σ.t).image σ.stk ⊆ range n := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    exact mem_range.2 (h.stk_lt i (by simpa using hi))
  have := card_le_card h2
  rw [h1, card_range] at this
  exact this

/-- An unlabelled vertex can still be pushed: the stack has room. -/
lemma push_room {σ : AS} {R : ℕ → List ℕ} (h : AInv n M2 EP NX J σ R) {u : ℕ} (hu : u < n)
    (hlab : σ.lab u = n) : σ.t < n := by
  refine lt_of_injOn σ.stk h.stk_lt h.stk_inj hu (fun i hi he => ?_)
  have := h.stk_lab i hi
  have := h.c_le
  rw [he, hlab] at *; omega

/-- A new component can be opened: fewer than `n` labels are in use. -/
lemma open_room {σ : AS} {R : ℕ → List ℕ} (h : AInv n M2 EP NX J σ R) {u : ℕ} (hu : u < n)
    (hlab : σ.lab u = n) : σ.c < n := by
  classical
  choose! f hf hfl using h.used
  refine lt_of_injOn f (fun i hi => hf i hi) (fun i hi j hj he => ?_) hu (fun i hi he => ?_)
  · rw [← hfl i hi, ← hfl j hj, he]
  · have := hfl i hi; have := h.c_le
    rw [he, hlab] at *; omega

/-- **Scan, neighbour unlabelled: label and push it.** -/
theorem step_push {σ : AS} {R : ℕ → List ℕ} (hH : Hyp n M2 EP J) (h : AInv n M2 EP NX J σ R)
    (ht : σ.t ≠ 0) {k : ℕ} (hk : σ.hd (σ.stk (σ.t - 1)) = k + 1)
    (hu : σ.lab (EP (oth k)) = n) :
    ∃ R', AInv n M2 EP NX J (pushSt σ (σ.stk (σ.t - 1)) (EP (oth k)) (NX k)) R' ∧
      Φ n (pushSt σ (σ.stk (σ.t - 1)) (EP (oth k)) (NX k)) R' + 1 = Φ n σ R := by
  classical
  obtain ⟨hvn, hkM, hkv, hun, hvlab, l, hRv, hcl⟩ := scan_facts hH h ht hk
  set v := σ.stk (σ.t - 1) with hv
  set u := EP (oth k) with hu_def
  have hvt : σ.t - 1 < σ.t := by omega
  have hc := h.c_le
  have hc1 : 1 ≤ σ.c := by omega
  have hvl : σ.lab v = σ.c - 1 := by omega
  have huv : u ≠ v := by intro e; rw [e] at hu; omega
  have hus : ∀ i < σ.t, σ.stk i ≠ u := by
    intro i hi e; have := h.stk_lab i hi; rw [e, hu] at this; omega
  have hJuv : J u v := hH.J_symm _ _ (hkv ▸ hH.J_edge k hkM)
  have hOn : ∀ x, x ≠ u → (OnS (pushSt σ v u (NX k)) x ↔ OnS σ x) := by
    intro x hxu
    simp only [OnS, pushSt, Function.update_apply]
    constructor
    · rintro ⟨i, hi, hix⟩
      by_cases hit : i = σ.t
      · rw [ite_eq_left hit] at hix; exact absurd hix.symm hxu
      · rw [ite_eq_right hit] at hix; exact ⟨i, by omega, hix⟩
    · rintro ⟨i, hi, hix⟩
      exact ⟨i, by omega, by rw [ite_eq_right (by omega)]; exact hix⟩
  have hOnu : OnS (pushSt σ v u (NX k)) u := ⟨σ.t, by simp [pushSt], by simp [pushSt]⟩
  have hOnv : OnS σ v := ⟨σ.t - 1, hvt, rfl⟩
  have hDone : ∀ x, x ≠ u → (Done n (pushSt σ v u (NX k)) x ↔ Done n σ x) := by
    intro x hxu
    rw [Done, Done, hOn x hxu]
    simp only [pushSt, Function.update_apply, ite_eq_right hxu]
  refine ⟨Function.update R v l, ⟨h.s_le, h.c_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- chain
    intro x hx
    by_cases hxv : x = v
    · rw [hxv]; simpa [pushSt] using hcl
    · simpa [pushSt, Function.update_apply, hxv] using h.chain x hx
  · -- scanned prefixes
    intro x hx
    by_cases hxv : x = v
    · rw [hxv]
      obtain ⟨pre, hpre, hpl⟩ := h.pre _ hvn
      refine ⟨pre ++ [k], ?_, ?_⟩
      · simp only [Function.update_self, List.append_assoc, List.singleton_append]
        rw [← hRv]; exact hpre
      · intro k' hk'
        simp only [pushSt, Function.update_apply, ite_eq_right (Ne.symm huv)]
        rcases List.mem_append.1 hk' with hk' | hk'
        · by_cases he : EP (oth k') = u
          · rw [ite_eq_left he]; omega
          · rw [ite_eq_right he]; exact hpl k' hk'
        · rw [List.mem_singleton.1 hk', ite_eq_left rfl]; omega
    · by_cases hxu : x = u
      · rw [hxu]
        refine ⟨[], ?_, by simp⟩
        simp only [List.nil_append, Function.update_apply, ite_eq_right huv]
        exact h.unl _ hun hu
      · obtain ⟨pre, hpre, hpl⟩ := h.pre _ hx
        refine ⟨pre, by simpa [Function.update_apply, hxv] using hpre, fun k' hk' => ?_⟩
        simp only [pushSt, Function.update_apply, ite_eq_right hxu]
        by_cases he : EP (oth k') = u
        · exfalso
          have h1 := hpl k' hk'
          rw [he, hu] at h1
          have h2 := h.unl x hx h1.symm
          rw [h2] at hpre
          rw [append_eq_self hpre] at hk'
          simp at hk'
        · rw [ite_eq_right he]; exact hpl k' hk'
  · -- unlabelled
    intro x hx hlab
    have hxu : x ≠ u := by
      intro e; rw [e] at hlab; simp [pushSt] at hlab; omega
    simp only [pushSt, Function.update_apply, ite_eq_right hxu] at hlab
    have hxv : x ≠ v := by intro e; rw [e] at hlab; omega
    simpa [Function.update_apply, hxv] using h.unl x hx hlab
  · -- finished
    intro x hx hd
    have hxu : x ≠ u := fun e => hd.2 (e ▸ hOnu)
    have hd' := (hDone x hxu).1 hd
    have hxv : x ≠ v := fun e => hd'.2 (e ▸ hOnv)
    simpa [Function.update_apply, hxv] using h.done x hx hd'
  · -- stack below n
    intro i hi
    simp only [pushSt, Function.update_apply] at hi ⊢
    by_cases hit : i = σ.t
    · rw [ite_eq_left hit]; exact hun
    · rw [ite_eq_right hit]; exact h.stk_lt i (by omega)
  · -- stack labels
    intro i hi
    simp only [pushSt, Function.update_apply] at hi ⊢
    by_cases hit : i = σ.t
    · rw [ite_eq_left hit, ite_eq_left rfl]; omega
    · have := hus i (by omega)
      rw [ite_eq_right hit, ite_eq_right this]; exact h.stk_lab i (by omega)
  · -- stack injective
    intro i hi j hj he
    simp only [pushSt, Function.update_apply] at hi hj he
    by_cases h1 : i = σ.t <;> by_cases h2 : j = σ.t
    · omega
    · rw [ite_eq_left h1, ite_eq_right h2] at he; exact absurd he.symm (hus j (by omega))
    · rw [ite_eq_right h1, ite_eq_left h2] at he; exact absurd he (hus i (by omega))
    · rw [ite_eq_right h1, ite_eq_right h2] at he; exact h.stk_inj i (by omega) j (by omega) he
  · -- labels below c
    intro x hx
    simp only [pushSt, Function.update_apply]
    by_cases hxu : x = u
    · rw [ite_eq_left hxu]; right; omega
    · rw [ite_eq_right hxu]; exact h.lab_lt x hx
  · -- equal labels are joined
    intro x hx y hy hxn hxy
    simp only [pushSt, Function.update_apply] at hxn hxy
    by_cases h1 : x = u <;> by_cases h2 : y = u
    · rw [h1, h2]; exact hH.J_refl _ hun
    · rw [ite_eq_left h1, ite_eq_right h2] at hxy; rw [h1]
      exact hH.J_trans _ _ _ hJuv (h.lab_J v hvn y hy (by omega) (by omega))
    · rw [ite_eq_right h1, ite_eq_left h2] at hxy; rw [ite_eq_right h1] at hxn; rw [h2]
      exact hH.J_trans _ _ _ (h.lab_J x hx v hvn hxn (by omega)) (hH.J_symm _ _ hJuv)
    · rw [ite_eq_right h1, ite_eq_right h2] at hxy; rw [ite_eq_right h1] at hxn
      exact h.lab_J x hx y hy hxn hxy
  · -- every label is used
    intro l hl
    have hl' : l < σ.c := hl
    obtain ⟨x, hx, hxl⟩ := h.used l hl
    have hxu : x ≠ u := by intro e; rw [e, hu] at hxl; omega
    exact ⟨x, hx, by simp [pushSt, hxu, hxl]⟩
  · -- vertices below s are labelled
    intro x hx
    have hxu : x ≠ u := by intro e; rw [e] at hx; exact h.below _ hx hu
    simp only [pushSt, Function.update_apply, ite_eq_right hxu]
    exact h.below x hx
  · -- the potential drops by one
    simp only [Φ]
    rw [Nat.add_assoc]
    show n - σ.s + _ = n - σ.s + _
    congr 1
    symm
    apply sum_dec hvn
    intro x hx
    by_cases hxu : x = u
    · rw [hxu]
      have h1 : ¬ Done n σ u := fun hd => hd.1 hu
      have h2 : ¬ Done n (pushSt σ v u (NX k)) u := fun hd => hd.2 hOnu
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right huv, Function.update_apply,
        ite_eq_right huv]
    · rw [if_congr (hDone x hxu) rfl rfl]
      by_cases hxv : x = v
      · rw [hxv]
        have h1 : ¬ Done n σ v := fun hd => hd.2 hOnv
        rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl, Function.update_self, hRv]
        simp
      · simp [hxv]

/-- **Scan, neighbour already labelled: advance the list.** -/
theorem step_skip {σ : AS} {R : ℕ → List ℕ} (hH : Hyp n M2 EP J) (h : AInv n M2 EP NX J σ R)
    (ht : σ.t ≠ 0) {k : ℕ} (hk : σ.hd (σ.stk (σ.t - 1)) = k + 1)
    (hu : σ.lab (EP (oth k)) ≠ n) :
    ∃ R', AInv n M2 EP NX J (skipSt σ (σ.stk (σ.t - 1)) (NX k)) R' ∧
      Φ n (skipSt σ (σ.stk (σ.t - 1)) (NX k)) R' + 1 = Φ n σ R := by
  classical
  obtain ⟨hvn, hkM, hkv, hun, hvlab, l, hRv, hcl⟩ := scan_facts hH h ht hk
  set v := σ.stk (σ.t - 1) with hv
  set u := EP (oth k) with hu_def
  have hvt : σ.t - 1 < σ.t := by omega
  have hOnv : OnS σ v := ⟨σ.t - 1, hvt, rfl⟩
  -- the neighbour carries the current label
  have huv : σ.lab u = σ.lab v := by
    by_contra hne
    have hnot : ¬ OnS σ u := by
      rintro ⟨i, hi, hiu⟩
      have := h.stk_lab i hi; rw [hiu] at this; omega
    have hRu := h.done u hun ⟨hu, hnot⟩
    obtain ⟨pre, hpre, hpl⟩ := h.pre u hun
    rw [hRu, List.append_nil] at hpre
    have hmem : oth k ∈ pre := by
      rw [hpre]; exact mem_adjL.2 ⟨hH.oth_lt k hkM, rfl⟩
    have := hpl _ hmem
    rw [oth_oth, hkv] at this
    exact hne this.symm
  refine ⟨Function.update R v l, ⟨h.s_le, h.c_le, ?_, ?_, ?_, ?_, h.stk_lt, h.stk_lab, h.stk_inj,
    h.lab_lt, h.lab_J, h.used, h.below⟩, ?_⟩
  · intro x hx
    by_cases hxv : x = v
    · rw [hxv]; simpa [skipSt] using hcl
    · simpa [skipSt, Function.update_apply, hxv] using h.chain x hx
  · intro x hx
    obtain ⟨pre, hpre, hpl⟩ := h.pre _ hx
    by_cases hxv : x = v
    · rw [hxv] at hpre hpl ⊢
      refine ⟨pre ++ [k], ?_, ?_⟩
      · simp only [Function.update_self, List.append_assoc, List.singleton_append]
        rw [← hRv]; exact hpre
      · intro k' hk'
        rcases List.mem_append.1 hk' with hk' | hk'
        · exact hpl k' hk'
        · rw [List.mem_singleton.1 hk']; exact huv
    · exact ⟨pre, by simpa [Function.update_apply, hxv] using hpre, hpl⟩
  · intro x hx hlab
    have hxv : x ≠ v := by
      intro e
      have h1 : σ.lab x = n := hlab
      have h2 : σ.lab v + 1 = σ.c := h.stk_lab (σ.t - 1) hvt
      have h3 := h.c_le
      rw [e] at h1
      omega
    simpa [Function.update_apply, hxv] using h.unl x hx hlab
  · intro x hx hd
    have hxv : x ≠ v := fun e => hd.2 (e ▸ hOnv)
    simpa [Function.update_apply, hxv] using h.done x hx hd
  · simp only [Φ]
    rw [Nat.add_assoc]
    show n - σ.s + _ = n - σ.s + _
    congr 1
    symm
    apply sum_dec hvn
    intro x hx
    show _ = (if Done n σ x then 0 else _) + _
    by_cases hxv : x = v
    · rw [hxv]
      have h1 : ¬ Done n σ v := fun hd => hd.2 hOnv
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl, Function.update_self, hRv]
      simp
    · simp [hxv]

/-- **Pop a vertex whose list is exhausted.** -/
theorem step_pop {σ : AS} {R : ℕ → List ℕ} (h : AInv n M2 EP NX J σ R)
    (ht : σ.t ≠ 0) (hk : σ.hd (σ.stk (σ.t - 1)) = 0) :
    AInv n M2 EP NX J (popSt σ) R ∧ Φ n (popSt σ) R + 1 = Φ n σ R := by
  classical
  have hvt : σ.t - 1 < σ.t := by omega
  set v := σ.stk (σ.t - 1) with hv
  have hvn : v < n := h.stk_lt _ hvt
  have hRv : R v = [] := by have := h.chain v hvn; rw [hk] at this; exact this.eq_nil
  have hc := h.c_le
  have hvlab : σ.lab v + 1 = σ.c := h.stk_lab _ hvt
  have hOn : ∀ x, x ≠ v → (OnS (popSt σ) x ↔ OnS σ x) := by
    intro x hxv
    simp only [OnS, popSt]
    constructor
    · rintro ⟨i, hi, hix⟩; exact ⟨i, by omega, hix⟩
    · rintro ⟨i, hi, hix⟩
      refine ⟨i, ?_, hix⟩
      by_contra hge
      have : i = σ.t - 1 := by omega
      rw [this] at hix; exact hxv hix.symm
  have hnotv : ¬ OnS (popSt σ) v := by
    rintro ⟨i, hi, hiv⟩
    have := h.stk_inj i (by simp [popSt] at hi; omega) (σ.t - 1) hvt hiv
    simp [popSt] at hi; omega
  have hDone : ∀ x, x ≠ v → (Done n (popSt σ) x ↔ Done n σ x) := by
    intro x hxv; rw [Done, Done, hOn x hxv]; rfl
  refine ⟨⟨h.s_le, h.c_le, h.chain, h.pre, h.unl, ?_, ?_, ?_, ?_, h.lab_lt, h.lab_J, h.used,
    h.below⟩, ?_⟩
  · intro x hx hd
    by_cases hxv : x = v
    · rw [hxv]; exact hRv
    · exact h.done x hx ((hDone x hxv).1 hd)
  · intro i hi; exact h.stk_lt i (by simp [popSt] at hi; omega)
  · intro i hi; exact h.stk_lab i (by simp [popSt] at hi; omega)
  · intro i hi j hj he
    exact h.stk_inj i (by simp [popSt] at hi; omega) j (by simp [popSt] at hj; omega) he
  · simp only [Φ]
    rw [Nat.add_assoc]
    show n - σ.s + _ = n - σ.s + _
    congr 1
    symm
    apply sum_dec hvn
    intro x hx
    by_cases hxv : x = v
    · rw [hxv]
      have h1 : ¬ Done n σ v := fun hd => hd.2 ⟨σ.t - 1, hvt, rfl⟩
      have h2 : Done n (popSt σ) v := ⟨by show σ.lab v ≠ n; omega, hnotv⟩
      rw [ite_eq_right h1, ite_eq_left h2, hRv, ite_eq_left rfl]
      rfl
    · rw [if_congr (hDone x hxv) rfl rfl, ite_eq_right hxv]
      rfl

/-- **Open a new component at the unlabelled start vertex `s`.** -/
theorem step_open {σ : AS} {R : ℕ → List ℕ} (hH : Hyp n M2 EP J) (h : AInv n M2 EP NX J σ R)
    (ht : σ.t = 0) (hs : σ.s < n) (hlab : σ.lab σ.s = n) :
    AInv n M2 EP NX J (openSt σ) R ∧ Φ n (openSt σ) R + 1 = Φ n σ R := by
  classical
  have hcn : σ.c < n := open_room h hs hlab
  have hOn : ∀ x, OnS (openSt σ) x ↔ x = σ.s := by
    intro x
    simp only [OnS, openSt, Function.update_apply]
    constructor
    · rintro ⟨i, hi, hix⟩
      rw [ite_eq_left (by omega)] at hix; exact hix.symm
    · rintro rfl; exact ⟨0, by omega, by simp⟩
  have hnoS : ∀ x, ¬ OnS σ x := by rintro x ⟨i, hi, -⟩; omega
  have hlab' : ∀ x, (openSt σ).lab x = if x = σ.s then σ.c else σ.lab x := by
    intro x; simp [openSt, Function.update_apply]
  have hDone : ∀ x, x ≠ σ.s → (Done n (openSt σ) x ↔ Done n σ x) := by
    intro x hxs
    rw [Done, Done, hOn, hlab', ite_eq_right hxs]
    simp [hxs, hnoS]
  refine ⟨⟨?_, ?_, h.chain, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show σ.s + 1 ≤ n; omega
  · show σ.c + 1 ≤ n; omega
  · intro x hx
    obtain ⟨pre, hpre, hpl⟩ := h.pre x hx
    by_cases hxs : x = σ.s
    · rw [hxs]
      exact ⟨[], by rw [List.nil_append]; exact h.unl _ hs hlab, by simp⟩
    · refine ⟨pre, hpre, fun k' hk' => ?_⟩
      rw [hlab', hlab', ite_eq_right hxs]
      by_cases he : EP (oth k') = σ.s
      · exfalso
        have h1 := hpl k' hk'
        rw [he, hlab] at h1
        have h2 := h.unl x hx h1.symm
        rw [h2] at hpre
        rw [append_eq_self hpre] at hk'
        simp at hk'
      · rw [ite_eq_right he]; exact hpl k' hk'
  · intro x hx hl
    rw [hlab'] at hl
    have hxs : x ≠ σ.s := by intro e; rw [ite_eq_left e] at hl; omega
    rw [ite_eq_right hxs] at hl
    exact h.unl x hx hl
  · intro x hx hd
    have hxs : x ≠ σ.s := fun e => hd.2 ((hOn x).2 e)
    exact h.done x hx ((hDone x hxs).1 hd)
  · intro i hi
    have : i = 0 := by simp [openSt] at hi; omega
    rw [this]; simp [openSt]; exact hs
  · intro i hi
    have : i = 0 := by simp [openSt] at hi; omega
    rw [this]; simp [openSt]
  · intro i hi j hj _
    simp [openSt] at hi hj; omega
  · intro x hx
    rw [hlab']
    show _ ∨ _ < σ.c + 1
    by_cases hxs : x = σ.s
    · rw [ite_eq_left hxs]; right; omega
    · rw [ite_eq_right hxs]
      rcases h.lab_lt x hx with h1 | h1
      · left; exact h1
      · right; omega
  · intro x hx y hy hxn hxy
    rw [hlab', hlab'] at hxy; rw [hlab'] at hxn
    by_cases h1 : x = σ.s <;> by_cases h2 : y = σ.s
    · rw [h1, h2]; exact hH.J_refl _ hs
    · exfalso
      rw [ite_eq_left h1, ite_eq_right h2] at hxy
      rcases h.lab_lt y hy with h3 | h3 <;> omega
    · exfalso
      rw [ite_eq_right h1, ite_eq_left h2] at hxy
      rcases h.lab_lt x hx with h3 | h3 <;> omega
    · rw [ite_eq_right h1, ite_eq_right h2] at hxy; rw [ite_eq_right h1] at hxn
      exact h.lab_J x hx y hy hxn hxy
  · intro l hl
    have hl' : l < σ.c + 1 := hl
    by_cases hlc : l = σ.c
    · exact ⟨σ.s, hs, by rw [hlab', ite_eq_left rfl, hlc]⟩
    · obtain ⟨x, hx, hxl⟩ := h.used l (by omega)
      have hxs : x ≠ σ.s := by intro e; rw [e, hlab] at hxl; omega
      exact ⟨x, hx, by rw [hlab', ite_eq_right hxs, hxl]⟩
  · intro x hx
    have hx' : x < σ.s + 1 := hx
    rw [hlab']
    by_cases hxs : x = σ.s
    · rw [ite_eq_left hxs]; omega
    · rw [ite_eq_right hxs]; exact h.below x (by omega)
  · simp only [Φ]
    have hsum : (∑ x ∈ range n, if Done n (openSt σ) x then 0 else (R x).length + 1) =
        ∑ x ∈ range n, if Done n σ x then 0 else (R x).length + 1 := by
      refine sum_congr rfl (fun x _ => ?_)
      by_cases hxs : x = σ.s
      · rw [hxs]
        have h1 : ¬ Done n σ σ.s := fun hd => hd.1 hlab
        have h2 : ¬ Done n (openSt σ) σ.s := fun hd => hd.2 ((hOn _).2 rfl)
        rw [ite_eq_right h1, ite_eq_right h2]
      · rw [if_congr (hDone x hxs) rfl rfl]
    rw [hsum]
    show n - (σ.s + 1) + _ + 1 = n - σ.s + _
    omega

/-- **Skip the labelled start vertex `s`.** -/
theorem step_next {σ : AS} {R : ℕ → List ℕ} (h : AInv n M2 EP NX J σ R)
    (hs : σ.s < n) (hlab : σ.lab σ.s ≠ n) :
    AInv n M2 EP NX J (nextSt σ) R ∧ Φ n (nextSt σ) R + 1 = Φ n σ R := by
  classical
  refine ⟨⟨?_, h.c_le, h.chain, h.pre, h.unl, h.done, h.stk_lt, h.stk_lab, h.stk_inj, h.lab_lt,
    h.lab_J, h.used, ?_⟩, ?_⟩
  · show σ.s + 1 ≤ n; omega
  · intro x hx
    have hx' : x < σ.s + 1 := hx
    by_cases hxs : x = σ.s
    · rw [hxs]; exact hlab
    · exact h.below x (by omega)
  · show n - (σ.s + 1) + _ + 1 = n - σ.s + _
    have : (∑ x ∈ range n, if Done n (nextSt σ) x then 0 else (R x).length + 1) =
        ∑ x ∈ range n, if Done n σ x then 0 else (R x).length + 1 := rfl
    omega

/-! ### Start, termination and the final state -/

/-- The initial state satisfies the invariant, with potential `2n + M2`. -/
theorem init_inv {σ : AS} (hH : Hyp n M2 EP J) (hs : σ.s = 0) (ht : σ.t = 0) (hc : σ.c = 0)
    (hlab : ∀ x < n, σ.lab x = n) (hch : ∀ x < n, Chain NX (σ.hd x) (adjL EP M2 x)) :
    AInv n M2 EP NX J σ (adjL EP M2) ∧ Φ n σ (adjL EP M2) = 2 * n + M2 := by
  classical
  have hnD : ∀ x < n, ¬ Done n σ x := fun x hx hd => hd.1 (hlab x hx)
  refine ⟨⟨by omega, by omega, hch, fun x _ => ⟨[], by simp, by simp⟩, fun _ _ _ => rfl,
    fun x hx hd => absurd hd (hnD x hx), fun i hi => by omega, fun i hi => by omega,
    fun i hi => by omega, fun x hx => Or.inl (hlab x hx), fun x hx _ _ hxn => absurd (hlab x hx) hxn,
    fun l hl => by omega, fun x hx => by omega⟩, ?_⟩
  simp only [Φ]
  rw [sum_congr rfl (fun x hx => ite_eq_right (hnD x (mem_range.1 hx))), sum_add_distrib,
    sum_len_adjL M2 hH.ep_lt]
  simp [hs]; ring

/-- If the potential is positive, the loop guard holds. -/
theorem guard_of_pos {σ : AS} {R : ℕ → List ℕ} (h : AInv n M2 EP NX J σ R)
    (hΦ : Φ n σ R ≠ 0) : σ.t ≠ 0 ∨ σ.s < n := by
  classical
  by_contra hc
  rw [not_or] at hc
  obtain ⟨ht, hs⟩ := hc
  have ht : σ.t = 0 := by omega
  have hs : n ≤ σ.s := by omega
  apply hΦ
  simp only [Φ]
  have hs' : σ.s = n := le_antisymm h.s_le hs
  rw [hs', Nat.sub_self, zero_add]
  refine sum_eq_zero (fun x hx => ite_eq_left ⟨h.below x (by rw [hs']; exact mem_range.1 hx), ?_⟩)
  rintro ⟨i, hi, -⟩; omega

/-- If the potential is zero, the loop guard fails. -/
theorem stop_of_zero {σ : AS} {R : ℕ → List ℕ} (h : AInv n M2 EP NX J σ R)
    (hΦ : Φ n σ R = 0) : σ.t = 0 ∧ σ.s = n := by
  classical
  simp only [Φ] at hΦ
  have h1 : n - σ.s = 0 := by omega
  have h2 : (∑ x ∈ range n, if Done n σ x then 0 else (R x).length + 1) = 0 := by omega
  refine ⟨?_, le_antisymm h.s_le (by omega)⟩
  by_contra ht
  have h0 : 0 < σ.t := Nat.pos_of_ne_zero ht
  have hx := h.stk_lt 0 h0
  have := (sum_eq_zero_iff.1 h2) _ (mem_range.2 hx)
  rw [ite_eq_right (fun hd => hd.2 ⟨0, h0, rfl⟩)] at this
  omega

/-- **The final state.** Every vertex carries a label below `c`; the two ends of every endpoint
slot carry the same label; equal labels mean joined; every label below `c` is used. -/
theorem final_props {σ : AS} {R : ℕ → List ℕ} (hH : Hyp n M2 EP J) (h : AInv n M2 EP NX J σ R)
    (ht : σ.t = 0) (hs : σ.s = n) :
    (∀ x < n, σ.lab x < σ.c) ∧ (∀ k < M2, σ.lab (EP (oth k)) = σ.lab (EP k)) ∧
      (∀ x < n, ∀ y < n, σ.lab x = σ.lab y → J x y) ∧ (∀ l < σ.c, ∃ x < n, σ.lab x = l) := by
  have hlabd : ∀ x < n, σ.lab x ≠ n := fun x hx => h.below x (by omega)
  refine ⟨fun x hx => (h.lab_lt x hx).resolve_left (hlabd x hx), fun k hk => ?_,
    fun x hx y hy hxy => h.lab_J x hx y hy (hlabd x hx) hxy, h.used⟩
  have hx := hH.ep_lt k hk
  have hR := h.done _ hx ⟨hlabd _ hx, by rintro ⟨i, hi, -⟩; omega⟩
  obtain ⟨pre, hpre, hpl⟩ := h.pre _ hx
  rw [hR, List.append_nil] at hpre
  exact hpl k (by rw [hpre]; exact mem_adjL.2 ⟨hk, rfl⟩)

end Steps

/-! ### The graph instance -/

section GraphBridge

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- The vertex at endpoint slot `k` (slot `2j` is the first end of edge `j`, slot `2j + 1` the
second). -/
def ep (k : ℕ) : ℕ :=
  if h : k / 2 < m then (if k % 2 = 0 then ((G.ends ⟨k / 2, h⟩).1 : ℕ) else (G.ends ⟨k / 2, h⟩).2)
  else 0

/-- Connectivity in `G`, on vertex numbers. -/
def JG (x y : ℕ) : Prop := ∃ (hx : x < n) (hy : y < n), G.Joined univ ⟨x, hx⟩ ⟨y, hy⟩

variable {G}

lemma ep_eq {k : ℕ} (j : Fin m) (hj : k / 2 = j) :
    ep G k = if k % 2 = 0 then ((G.ends j).1 : ℕ) else (G.ends j).2 := by
  have h : k / 2 < m := hj ▸ j.2
  have e : (⟨k / 2, h⟩ : Fin m) = j := Fin.ext hj
  simp only [ep, h, ↓reduceDIte, e]

lemma ep_spec {k : ℕ} (hk : k < 2 * m) :
    ∃ j : Fin m, ep G k = (G.ends j).1 ∧ ep G (oth k) = (G.ends j).2 ∨
      ep G k = (G.ends j).2 ∧ ep G (oth k) = (G.ends j).1 := by
  refine ⟨⟨k / 2, by omega⟩, ?_⟩
  have h1 := ep_eq (G := G) (k := k) ⟨k / 2, by omega⟩ rfl
  have h2 := ep_eq (G := G) (k := oth k) ⟨k / 2, by omega⟩ (by simp only; unfold oth; omega)
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · left
    have h3 : oth k % 2 = 1 := by unfold oth; omega
    rw [h1, h2, ite_eq_left hk2, ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h3 : oth k % 2 = 0 := by unfold oth; omega
    rw [h1, h2, ite_eq_right (by omega), ite_eq_left h3]
    exact ⟨rfl, rfl⟩

lemma ep_lt {k : ℕ} (hk : k < 2 * m) : ep G k < n := by
  obtain ⟨j, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := ep_spec (G := G) hk <;> rw [h1] <;> exact Fin.is_lt _

lemma ep_of_edgesIn {mem : ℕ → ℕ} (hE : EdgesIn G mem) {k : ℕ} (hk : k < 2 * m) :
    mem k = ep G k := by
  have hj := hE ⟨k / 2, by omega⟩
  rw [ep_eq (G := G) ⟨k / 2, by omega⟩ rfl]
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · rw [ite_eq_left hk2, ← hj.1]; congr 1; simp only; omega
  · rw [ite_eq_right (by omega), ← hj.2]; congr 1; simp only; omega

lemma hyp_G : Hyp n (2 * m) (ep G) (JG G) where
  ep_lt _ hk := ep_lt hk
  oth_lt _ hk := oth_lt hk
  J_edge k hk := by
    refine ⟨ep_lt hk, ep_lt (oth_lt hk), ?_⟩
    obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ep_spec (G := G) hk
    · have e1 : (⟨ep G k, ep_lt hk⟩ : Fin n) = (G.ends j).1 := Fin.ext h1
      have e2 : (⟨ep G (oth k), ep_lt (oth_lt hk)⟩ : Fin n) = (G.ends j).2 := Fin.ext h2
      rw [e1, e2]; exact Section08.joined_of_mem G (mem_univ j)
    · have e1 : (⟨ep G k, ep_lt hk⟩ : Fin n) = (G.ends j).2 := Fin.ext h1
      have e2 : (⟨ep G (oth k), ep_lt (oth_lt hk)⟩ : Fin n) = (G.ends j).1 := Fin.ext h2
      rw [e1, e2]; exact Section08.joined_symm G (Section08.joined_of_mem G (mem_univ j))
  J_refl x hx := ⟨hx, hx, Section08.joined_refl G _ _⟩
  J_symm _ _ := fun ⟨hx, hy, h⟩ => ⟨hy, hx, Section08.joined_symm G h⟩
  J_trans _ _ _ := fun ⟨hx, hy, h⟩ ⟨_, hz, h'⟩ => ⟨hx, hz, Section08.joined_trans G h h'⟩

lemma ep_edge (e : Fin m) : ep G (2 * e) = (G.ends e).1 ∧ ep G (oth (2 * e)) = (G.ends e).2 := by
  have ho : oth (2 * (e : ℕ)) = 2 * e + 1 := by unfold oth; omega
  rw [ho, ep_eq (G := G) e (by omega), ep_eq (G := G) e (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega)]
  exact ⟨rfl, rfl⟩

/-- If a labelling agrees on the two ends of every slot, it is constant on components. -/
lemma lab_of_joined {f : ℕ → ℕ} (hf : ∀ k < 2 * m, f (ep G (oth k)) = f (ep G k))
    {x y : Fin n} (h : G.Joined univ x y) : f x = f y := by
  induction h with
  | refl => rfl
  | @tail a b _ hab ih =>
    obtain ⟨e, -, he⟩ := hab
    have hfe := hf (2 * e) (by omega)
    obtain ⟨h1, h2⟩ := ep_edge (G := G) e
    rw [h1, h2] at hfe
    rcases he with he | he <;> rw [he] at hfe <;> simp only at hfe <;> omega

end GraphBridge

/-! ### The program -/

/-- Base addresses: `HB = B + n` (`r7`), `NB = B + 2n` (`r8`), `SB = B + 2n + 2m` (`r9`), and
`r10 = 2m`. -/
def setup : Stmt :=
  .seq (.assign 10 (.bin .mul (.const 2) (.reg 1)))
    (.seq (.assign 7 (.bin .add (.reg 2) (.reg 0)))
      (.seq (.assign 8 (.bin .add (.reg 7) (.reg 0)))
        (.assign 9 (.bin .add (.reg 8) (.reg 10)))))

/-- `LAB[x] := n; HD[x] := 0; x := x + 1`. -/
def initBody : Stmt :=
  .seq (.store (.bin .add (.reg 2) (.reg 3)) (.reg 0))
    (.seq (.store (.bin .add (.reg 7) (.reg 3)) (.const 0))
      (.assign 3 (.bin .add (.reg 3) (.const 1))))

/-- `while x < n: initBody`. -/
def initLoopL : Stmt := .loop (.bin .lt (.reg 3) (.reg 0)) initBody

/-- `x := mem[k]; NX[k] := HD[x]; HD[x] := k + 1; k := k + 1`. -/
def buildBody : Stmt :=
  .seq (.assign 6 (.load (.reg 3)))
    (.seq (.store (.bin .add (.reg 8) (.reg 3)) (.load (.bin .add (.reg 7) (.reg 6))))
      (.seq (.store (.bin .add (.reg 7) (.reg 6)) (.bin .add (.reg 3) (.const 1)))
        (.assign 3 (.bin .add (.reg 3) (.const 1)))))

/-- `while k < 2m: buildBody`. -/
def buildLoop : Stmt := .loop (.bin .lt (.reg 3) (.reg 10)) buildBody

/-- Label `u` with `c − 1` and push it. -/
def pushS : Stmt :=
  .seq (.store (.bin .add (.reg 2) (.reg 12)) (.bin .sub (.reg 5) (.const 1)))
    (.seq (.store (.bin .add (.reg 9) (.reg 4)) (.reg 12))
      (.assign 4 (.bin .add (.reg 4) (.const 1))))

/-- Take the first slot `k = p − 1` of `v`'s list, advance the list, and look at the other end
`u` of the slot. -/
def scanS : Stmt :=
  .seq (.assign 13 (.bin .sub (.reg 11) (.const 1)))
    (.seq (.store (.bin .add (.reg 7) (.reg 6)) (.load (.bin .add (.reg 8) (.reg 13))))
      (.seq (.assign 12 (.load (.bin .sub (.bin .add (.reg 13) (.const 1))
          (.bin .mul (.const 2) (.bin .mod (.reg 13) (.const 2))))))
        (.cond (.bin .eq (.load (.bin .add (.reg 2) (.reg 12))) (.reg 0)) pushS .nop)))

/-- Pop. -/
def popS : Stmt := .assign 4 (.bin .sub (.reg 4) (.const 1))

/-- Stack non-empty: `v := top; p := HD[v]; if p ≠ 0 then scan else pop`. -/
def busyS : Stmt :=
  .seq (.assign 6 (.load (.bin .add (.reg 9) (.bin .sub (.reg 4) (.const 1)))))
    (.seq (.assign 11 (.load (.bin .add (.reg 7) (.reg 6))))
      (.cond (.reg 11) scanS popS))

/-- Open a component at `s`. -/
def openS : Stmt :=
  .seq (.store (.bin .add (.reg 2) (.reg 3)) (.reg 5))
    (.seq (.store (.reg 9) (.reg 3))
      (.seq (.assign 4 (.const 1))
        (.seq (.assign 5 (.bin .add (.reg 5) (.const 1)))
          (.assign 3 (.bin .add (.reg 3) (.const 1))))))

/-- Stack empty: open a component at `s` if it is unlabelled; advance `s`. -/
def idleS : Stmt :=
  .cond (.bin .eq (.load (.bin .add (.reg 2) (.reg 3))) (.reg 0)) openS
    (.assign 3 (.bin .add (.reg 3) (.const 1)))

/-- One iteration of the search. -/
def dfsBody : Stmt := .cond (.reg 4) busyS idleS

/-- `while t + [s < n] ≠ 0: dfsBody`. -/
def dfsLoop : Stmt := .loop (.bin .add (.reg 4) (.bin .lt (.reg 3) (.reg 0))) dfsBody

/-- The whole program. -/
def componentsLin : Stmt :=
  .seq setup
    (.seq (.assign 3 (.const 0))
      (.seq initLoopL
        (.seq (.assign 3 (.const 0))
          (.seq buildLoop
            (.seq (.seq (.assign 3 (.const 0)) (.seq (.assign 4 (.const 0)) (.assign 5 (.const 0))))
              dfsLoop)))))

/-! ### Triples about a fixed start state -/

section Exact

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem T_assign {st : State} {r : ℕ} {e : Expr} {v : ℕ} (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.assign r e)
      (fun o st' => o = .normal ∧ st' = { st with regs := Function.update st.regs r v })
      (e.size + 1) :=
  triple_conseq (triple_assign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem T_store {st : State} {a e : Expr} {x v : ℕ} (ha : a.eval w st = some x)
    (he : e.eval w st = some v) :
    Triple w p ω (· = st) (.store a e)
      (fun o st' => o = .normal ∧
        st' = { st with mem := Function.update st.mem x v, touched := st.touch x })
      (a.size + e.size + 1) :=
  triple_conseq (triple_store a e _) (fun st' hst => by subst hst; exact ⟨x, v, ha, he, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

theorem T_seq {st st₁ : State} {s t : Stmt} {Q : Outcome → State → Prop} {B₁ B₂ : ℕ}
    (h₁ : Triple w p ω (· = st) s (fun o x => o = .normal ∧ x = st₁) B₁)
    (h₂ : Triple w p ω (· = st₁) t Q B₂) : Triple w p ω (· = st) (.seq s t) Q (B₁ + B₂ + 1) :=
  triple_seq h₁ h₂

theorem T_condT {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B v : ℕ}
    (he : e.eval w st = some v) (hv : v ≠ 0) (hs : Triple w p ω (· = st) s Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have ht : Triple w p ω (fun x => x = st ∧ e.eval w x = some 0) t Q 0 := by
    rintro x ⟨rfl, h0⟩; rw [he] at h0; exact absurd (Option.some_injective _ h0) hv
  have := triple_cond (Q := Q) (triple_conseq hs (fun x hx => hx.1) (fun _ _ h => h) le_rfl) ht
    (fun x hx => ⟨v, hx ▸ he⟩)
  simpa using this

theorem T_condF {st : State} {e : Expr} {s t : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (he : e.eval w st = some 0) (ht : Triple w p ω (· = st) t Q B) :
    Triple w p ω (· = st) (.cond e s t) Q (e.size + B + 1) := by
  have hs : Triple w p ω (fun x => x = st ∧ ∃ v, e.eval w x = some v ∧ v ≠ 0) s Q 0 := by
    rintro x ⟨rfl, v, hv, hv0⟩; rw [he] at hv; exact absurd (Option.some_injective _ hv).symm hv0
  have := triple_cond (Q := Q) hs (triple_conseq ht (fun x hx => hx.1) (fun _ _ h => h) le_rfl)
    (fun x hx => ⟨0, hx ▸ he⟩)
  simpa using this

theorem T_nop {st : State} :
    Triple w p ω (· = st) .nop (fun o x => o = .normal ∧ x = st) 1 :=
  triple_conseq (triple_nop _) (fun _ hx => ⟨rfl, hx⟩) (fun _ _ h => h) le_rfl

theorem T_fin {st st' : State} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω (· = st) s (fun o x => o = .normal ∧ x = st') B) (hQ : Q .normal st') :
    Triple w p ω (· = st) s Q B :=
  triple_conseq h (fun _ h => h) (fun _ _ ⟨ho, hx⟩ => ho ▸ hx ▸ hQ) le_rfl

end Exact

/-! ### Refinement of the search -/

/-- The machine state represents the abstract search state. -/
structure Rep (n m B : ℕ) (EPf NXf : ℕ → ℕ) (σ : AS) (st : State) : Prop where
  r0 : st.regs 0 = n
  r1 : st.regs 1 = m
  r2 : st.regs 2 = B
  r7 : st.regs 7 = B + n
  r8 : st.regs 8 = B + n + n
  r9 : st.regs 9 = B + n + n + 2 * m
  r10 : st.regs 10 = 2 * m
  r3 : st.regs 3 = σ.s
  r4 : st.regs 4 = σ.t
  r5 : st.regs 5 = σ.c
  ed : ∀ k < 2 * m, st.mem k = EPf k
  nx : ∀ k < 2 * m, st.mem (B + n + n + k) = NXf k
  lab : ∀ x < n, st.mem (B + x) = σ.lab x
  hd : ∀ x < n, st.mem (B + n + x) = σ.hd x
  stk : ∀ i < n, st.mem (B + n + n + 2 * m + i) = σ.stk i

section Machine

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m B : ℕ} {EPf NXf : ℕ → ℕ}

theorem pop_triple {σ : AS} {st : State} (hR : Rep n m B EPf NXf σ st)
    (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (ht : σ.t ≠ 0) (htn : σ.t ≤ n)
    (hvn : σ.stk (σ.t - 1) < n) (hk : σ.hd (σ.stk (σ.t - 1)) = 0) :
    Triple w p ω (· = st) dfsBody (fun o st' => o = .normal ∧ Rep n m B EPf NXf (popSt σ) st')
      60 := by
  have h1 : 1 < 2 ^ w := by omega
  refine triple_cost_mono (T_condT (v := σ.t) (by simp [Expr.eval, hR.r4]) ht
    (T_seq (T_assign (v := σ.stk (σ.t - 1)) ?_) (T_seq (T_assign (v := 0) ?_)
      (T_condF ?_ (T_fin (T_assign (v := σ.t - 1) ?_) ?_))))) ?_
  · have h2 : σ.t - 1 < 2 ^ w := by omega
    have h3 : B + n + n + 2 * m + (σ.t - 1) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r9, hR.r4, h1, h2, h3, hR.stk _ (show σ.t - 1 < n by omega)]
  · have h3 : B + n + σ.stk (σ.t - 1) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r7, h3, hR.hd _ hvn, hk]
  · simp [Expr.eval]
  · have h2 : σ.t - 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r4, h1, h2]
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hR.ed, hR.nx, hR.lab, hR.hd, hR.stk⟩⟩ <;>
      simp [hR.r0, hR.r1, hR.r2, hR.r7, hR.r8, hR.r9, hR.r10, hR.r3, hR.r5, popSt]
  · simp [Expr.size]

theorem skip_triple {σ : AS} {st : State} (hR : Rep n m B EPf NXf σ st)
    (hBm : 2 * m ≤ B) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (ht : σ.t ≠ 0) (htn : σ.t ≤ n)
    {v k u : ℕ} (hv : σ.stk (σ.t - 1) = v) (hvn : v < n) (hk : σ.hd v = k + 1) (hkm : k < 2 * m)
    (hu : EPf (oth k) = u) (hun : u < n) (hlab : σ.lab u ≠ n) :
    Triple w p ω (· = st) dfsBody
      (fun o st' => o = .normal ∧ Rep n m B EPf NXf (skipSt σ v (NXf k)) st') 140 := by
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hothm : oth k < 2 * m := oth_lt hkm
  have hmo : st.mem (k + 1 - 2 * (k % 2)) = u := by rw [← hu]; exact hR.ed _ hothm
  have hne : k + 1 - 2 * (k % 2) ≠ B + n + v := by unfold oth at hothm; omega
  refine triple_cost_mono (T_condT (v := σ.t) (by simp [Expr.eval, hR.r4]) ht
    (T_seq (T_assign (v := v) ?_) (T_seq (T_assign (v := k + 1) ?_)
      (T_condT ?_ (Nat.succ_ne_zero k)
        (T_seq (T_assign (v := k) ?_)
          (T_seq (T_store (x := B + n + v) (v := NXf k) ?_ ?_)
            (T_seq (T_assign (v := u) ?_)
              (T_condF ?_ (T_fin T_nop ?_))))))))) ?_
  · have h2 : σ.t - 1 < 2 ^ w := by omega
    have h3 : B + n + n + 2 * m + (σ.t - 1) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r9, hR.r4, h1, h2, h3, hR.stk _ (show σ.t - 1 < n by omega), hv]
  · have h3 : B + n + v < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r7, h3, hR.hd _ hvn, hk]
  · simp [Expr.eval]
  · have h3 : k < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h1, h3]
  · have h3 : B + n + v < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r7, h3]
  · have h3 : B + n + n + k < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r8, h3, hR.nx _ hkm]
  · have h3 : k + 1 < 2 ^ w := by omega
    have h4 : k + 1 - 2 * (k % 2) < 2 ^ w := by omega
    have h5 : 2 * (k % 2) < 2 ^ w := by omega
    have h6 : k % 2 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h1, h2, h3, h4, h5, h6, hne, hmo]
  · have h3 : B + u < 2 ^ w := by omega
    have hne2 : B + u ≠ B + n + v := by omega
    simp [Expr.eval, BinOp.eval, hR.r2, hR.r0, h3, hne2, hR.lab _ hun, hlab]
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals first | (simp [hR.r0, hR.r1, hR.r2, hR.r7, hR.r8, hR.r9, hR.r10, hR.r3, hR.r4, hR.r5, skipSt]; done) | skip
    · intro k' hk'
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega)]; exact hR.ed k' hk'
    · intro k' hk'
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega)]; exact hR.nx k' hk'
    · intro x hx
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega)]; exact hR.lab x hx
    · intro x hx
      simp only [Function.update_apply, skipSt]
      by_cases hxv : x = v
      · rw [ite_eq_left (by omega), ite_eq_left hxv]
      · rw [ite_eq_right (by omega), ite_eq_right hxv]; exact hR.hd x hx
    · intro i hi
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega)]; exact hR.stk i hi
  · simp [Expr.size]

theorem push_triple {σ : AS} {st : State} (hR : Rep n m B EPf NXf σ st)
    (hBm : 2 * m ≤ B) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (ht : σ.t ≠ 0) (htn : σ.t < n)
    (hc : 1 ≤ σ.c) (hcn : σ.c ≤ n)
    {v k u : ℕ} (hv : σ.stk (σ.t - 1) = v) (hvn : v < n) (hk : σ.hd v = k + 1) (hkm : k < 2 * m)
    (hu : EPf (oth k) = u) (hun : u < n) (hlab : σ.lab u = n) :
    Triple w p ω (· = st) dfsBody
      (fun o st' => o = .normal ∧ Rep n m B EPf NXf (pushSt σ v u (NXf k)) st') 160 := by
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hothm : oth k < 2 * m := oth_lt hkm
  have hmo : st.mem (k + 1 - 2 * (k % 2)) = u := by rw [← hu]; exact hR.ed _ hothm
  have hne : k + 1 - 2 * (k % 2) ≠ B + n + v := by unfold oth at hothm; omega
  refine triple_cost_mono (T_condT (v := σ.t) (by simp [Expr.eval, hR.r4]) ht
    (T_seq (T_assign (v := v) ?_) (T_seq (T_assign (v := k + 1) ?_)
      (T_condT ?_ (Nat.succ_ne_zero k)
        (T_seq (T_assign (v := k) ?_)
          (T_seq (T_store (x := B + n + v) (v := NXf k) ?_ ?_)
            (T_seq (T_assign (v := u) ?_)
              (T_condT (v := 1) ?_ one_ne_zero
                (T_seq (T_store (x := B + u) (v := σ.c - 1) ?_ ?_)
                  (T_seq (T_store (x := B + n + n + 2 * m + σ.t) (v := u) ?_ ?_)
                    (T_fin (T_assign (v := σ.t + 1) ?_) ?_))))))))))) ?_
  · have h2 : σ.t - 1 < 2 ^ w := by omega
    have h3 : B + n + n + 2 * m + (σ.t - 1) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r9, hR.r4, h1, h2, h3, hR.stk _ (show σ.t - 1 < n by omega), hv]
  · have h3 : B + n + v < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r7, h3, hR.hd _ hvn, hk]
  · simp [Expr.eval]
  · have h3 : k < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h1, h3]
  · have h3 : B + n + v < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r7, h3]
  · have h3 : B + n + n + k < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r8, h3, hR.nx _ hkm]
  · have h3 : k + 1 < 2 ^ w := by omega
    have h4 : k + 1 - 2 * (k % 2) < 2 ^ w := by omega
    have h5 : 2 * (k % 2) < 2 ^ w := by omega
    have h6 : k % 2 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h1, h2, h3, h4, h5, h6, hne, hmo]
  · have h3 : B + u < 2 ^ w := by omega
    have hne2 : B + u ≠ B + n + v := by omega
    simp [Expr.eval, BinOp.eval, hR.r2, hR.r0, h3, hne2, hR.lab _ hun, hlab, h1]
  · have h3 : B + u < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r2, h3]
  · have h3 : σ.c - 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r5, h1, h3]
  · have h3 : B + n + n + 2 * m + σ.t < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r9, hR.r4, h3]
  · simp [Expr.eval]
  · have h3 : σ.t + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r4, h1, h3]
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals first | (simp [hR.r0, hR.r1, hR.r2, hR.r7, hR.r8, hR.r9, hR.r10, hR.r3, hR.r5, pushSt]; done) | skip
    · intro k' hk'
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hR.ed k' hk'
    · intro k' hk'
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hR.nx k' hk'
    · intro x hx
      simp only [Function.update_apply, pushSt]
      rw [ite_eq_right (by omega)]
      by_cases hxu : x = u
      · rw [ite_eq_left (by omega), ite_eq_left hxu]
      · rw [ite_eq_right (by omega), ite_eq_right hxu, ite_eq_right (by omega)]
        exact hR.lab x hx
    · intro x hx
      simp only [Function.update_apply, pushSt]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hxv : x = v
      · rw [ite_eq_left (by omega), ite_eq_left hxv]
      · rw [ite_eq_right (by omega), ite_eq_right hxv]; exact hR.hd x hx
    · intro i hi
      simp only [Function.update_apply, pushSt]
      by_cases hit : i = σ.t
      · rw [ite_eq_left (by omega), ite_eq_left hit]
      · rw [ite_eq_right (by omega), ite_eq_right hit, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hR.stk i hi
  · simp [Expr.size]

theorem open_triple {σ : AS} {st : State} (hR : Rep n m B EPf NXf σ st)
    (hBm : 2 * m ≤ B) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (ht : σ.t = 0) (hs : σ.s < n)
    (hcn : σ.c < n) (hlab : σ.lab σ.s = n) :
    Triple w p ω (· = st) dfsBody (fun o st' => o = .normal ∧ Rep n m B EPf NXf (openSt σ) st')
      80 := by
  have h1 : 1 < 2 ^ w := by omega
  refine triple_cost_mono (T_condF (by simp [Expr.eval, hR.r4, ht])
    (T_condT (v := 1) ?_ one_ne_zero
      (T_seq (T_store (x := B + σ.s) (v := σ.c) ?_ ?_)
        (T_seq (T_store (x := B + n + n + 2 * m) (v := σ.s) ?_ ?_)
          (T_seq (T_assign (v := 1) ?_)
            (T_seq (T_assign (v := σ.c + 1) ?_)
              (T_fin (T_assign (v := σ.s + 1) ?_) ?_))))))) ?_
  · have h3 : B + σ.s < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r2, hR.r3, hR.r0, h3, hR.lab _ hs, hlab, h1]
  · have h3 : B + σ.s < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r2, hR.r3, h3]
  · simp [Expr.eval, hR.r5]
  · simp [Expr.eval, hR.r9]
  · simp [Expr.eval, hR.r3]
  · simp [Expr.eval, h1]
  · have h3 : σ.c + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r5, h1, h3]
  · have h3 : σ.s + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r3, h1, h3]
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals first | (simp [hR.r0, hR.r1, hR.r2, hR.r7, hR.r8, hR.r9, hR.r10, openSt]; done) | skip
    · intro k' hk'
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hR.ed k' hk'
    · intro k' hk'
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hR.nx k' hk'
    · intro x hx
      simp only [Function.update_apply, openSt]
      rw [ite_eq_right (by omega)]
      by_cases hxs : x = σ.s
      · rw [ite_eq_left (by omega), ite_eq_left hxs]
      · rw [ite_eq_right (by omega), ite_eq_right hxs]; exact hR.lab x hx
    · intro x hx
      simp only [Function.update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hR.hd x hx
    · intro i hi
      simp only [Function.update_apply, openSt]
      by_cases hi0 : i = 0
      · rw [ite_eq_left (by omega), ite_eq_left hi0]
      · rw [ite_eq_right (by omega), ite_eq_right hi0, ite_eq_right (by omega)]
        exact hR.stk i hi
  · simp [Expr.size]

theorem next_triple {σ : AS} {st : State} (hR : Rep n m B EPf NXf σ st)
    (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (ht : σ.t = 0) (hs : σ.s < n) (hlab : σ.lab σ.s ≠ n) :
    Triple w p ω (· = st) dfsBody (fun o st' => o = .normal ∧ Rep n m B EPf NXf (nextSt σ) st')
      40 := by
  have h1 : 1 < 2 ^ w := by omega
  refine triple_cost_mono (T_condF (by simp [Expr.eval, hR.r4, ht])
    (T_condF ?_ (T_fin (T_assign (v := σ.s + 1) ?_) ?_))) ?_
  · have h3 : B + σ.s < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r2, hR.r3, hR.r0, h3, hR.lab _ hs, hlab]
  · have h3 : σ.s + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hR.r3, h1, h3]
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hR.ed, hR.nx, hR.lab, hR.hd, hR.stk⟩⟩ <;>
      simp [hR.r0, hR.r1, hR.r2, hR.r7, hR.r8, hR.r9, hR.r10, hR.r4, hR.r5, nextSt]
  · simp [Expr.size]

/-! ### One iteration and the search loop -/

/-- Loop invariant of the search, with `K` iterations remaining. -/
def DI (n m B : ℕ) (EPf : ℕ → ℕ) (J : ℕ → ℕ → Prop) (K : ℕ) (st : State) : Prop :=
  ∃ NXf σ R, Rep n m B EPf NXf σ st ∧ AInv n (2 * m) EPf NXf J σ R ∧ Φ n σ R = K

theorem dfsBody_triple {J : ℕ → ℕ → Prop} (hH : Hyp n (2 * m) EPf J) (hBm : 2 * m ≤ B)
    (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (K : ℕ) :
    Triple w p ω (DI n m B EPf J (K + 1)) dfsBody (fun o st => o = .normal ∧ DI n m B EPf J K st)
      160 := by
  rintro st ⟨NXf, σ, R, hR, hA, hΦ⟩
  have hg := guard_of_pos hA (by omega)
  have htn := stk_le hA
  have hcn := hA.c_le
  by_cases ht : σ.t = 0
  · have hs : σ.s < n := by omega
    by_cases hl : σ.lab σ.s = n
    · obtain ⟨hA', hΦ'⟩ := step_open hH hA ht hs hl
      obtain ⟨N, o, st', c, hex, ⟨ho, hR'⟩, hc⟩ :=
        open_triple (p := p) (ω := ω) hR hBm hW ht hs (open_room hA hs hl) hl st rfl
      exact ⟨N, o, st', c, hex, ⟨ho, NXf, _, R, hR', hA', by omega⟩, by omega⟩
    · obtain ⟨hA', hΦ'⟩ := step_next hA hs hl
      obtain ⟨N, o, st', c, hex, ⟨ho, hR'⟩, hc⟩ :=
        next_triple (p := p) (ω := ω) hR hW ht hs hl st rfl
      exact ⟨N, o, st', c, hex, ⟨ho, NXf, _, R, hR', hA', by omega⟩, by omega⟩
  · have hvt : σ.t - 1 < σ.t := by omega
    have hvn := hA.stk_lt _ hvt
    by_cases hk0 : σ.hd (σ.stk (σ.t - 1)) = 0
    · obtain ⟨hA', hΦ'⟩ := step_pop hA ht hk0
      obtain ⟨N, o, st', c, hex, ⟨ho, hR'⟩, hc⟩ :=
        pop_triple (p := p) (ω := ω) hR hW ht htn hvn hk0 st rfl
      exact ⟨N, o, st', c, hex, ⟨ho, NXf, _, R, hR', hA', by omega⟩, by omega⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      obtain ⟨-, hkM, -, hun, hvlab, -⟩ := scan_facts hH hA ht hk
      by_cases hu : σ.lab (EPf (oth k)) = n
      · obtain ⟨R', hA', hΦ'⟩ := step_push hH hA ht hk hu
        obtain ⟨N, o, st', c, hex, ⟨ho, hR'⟩, hc⟩ :=
          push_triple (p := p) (ω := ω) hR hBm hW ht (push_room hA hun hu) (by omega) hcn rfl hvn
            hk hkM rfl hun hu st rfl
        exact ⟨N, o, st', c, hex, ⟨ho, NXf, _, R', hR', hA', by omega⟩, by omega⟩
      · obtain ⟨R', hA', hΦ'⟩ := step_skip hH hA ht hk hu
        obtain ⟨N, o, st', c, hex, ⟨ho, hR'⟩, hc⟩ :=
          skip_triple (p := p) (ω := ω) hR hBm hW ht htn rfl hvn hk hkM rfl hun hu st rfl
        exact ⟨N, o, st', c, hex, ⟨ho, NXf, _, R', hR', hA', by omega⟩, by omega⟩

/-- The search loop: `K` iterations of cost at most `166` each. -/
theorem dfsLoop_triple {J : ℕ → ℕ → Prop} (hH : Hyp n (2 * m) EPf J) (hBm : 2 * m ≤ B)
    (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (K : ℕ) :
    Triple w p ω (DI n m B EPf J K) dfsLoop (fun o st => o = .normal ∧ DI n m B EPf J 0 st)
      (K * 166 + 6) := by
  have h1 : 1 < 2 ^ w := by omega
  have hguard : ∀ NXf σ st, Rep n m B EPf NXf σ st → σ.t ≤ n →
      (Expr.bin .add (.reg 4) (.bin .lt (.reg 3) (.reg 0))).eval w st =
        some (σ.t + if σ.s < n then 1 else 0) := by
    intro NXf σ st hR htn
    by_cases hs : σ.s < n
    · have h3 : σ.t + 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hR.r4, hR.r3, hR.r0, hs, h1, h3]
    · have h3 : σ.t < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hR.r4, hR.r3, hR.r0, hs, h3]
  have h := triple_loop (I := DI n m B EPf J) (e := .bin .add (.reg 4) (.bin .lt (.reg 3) (.reg 0)))
    (b := 160) (fun k st hst => ?_) (fun st hst => ?_) (dfsBody_triple (p := p) (ω := ω) hH hBm hW) K
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨NXf, σ, R, hR, hA, hΦ⟩ := hst
    have hg := guard_of_pos hA (by omega)
    refine ⟨_, hguard NXf σ st hR (stk_le hA), ?_⟩
    rcases hg with hg | hg
    · omega
    · rw [ite_eq_left hg]; omega
  · obtain ⟨NXf, σ, R, hR, hA, hΦ⟩ := hst
    obtain ⟨ht, hs⟩ := stop_of_zero hA hΦ
    rw [hguard NXf σ st hR (stk_le hA), ht, ite_eq_right (by omega)]

end Machine

/-! ### Initialisation and adjacency lists -/

/-- The fixed registers and the edge array. -/
structure Fr (n m B : ℕ) (EPf : ℕ → ℕ) (st : State) : Prop where
  r0 : st.regs 0 = n
  r1 : st.regs 1 = m
  r2 : st.regs 2 = B
  r7 : st.regs 7 = B + n
  r8 : st.regs 8 = B + n + n
  r9 : st.regs 9 = B + n + n + 2 * m
  r10 : st.regs 10 = 2 * m
  ed : ∀ k < 2 * m, st.mem k = EPf k

/-- Initialisation loop invariant, `k` iterations remaining. -/
def II (n m B : ℕ) (EPf : ℕ → ℕ) (k : ℕ) (st : State) : Prop :=
  Fr n m B EPf st ∧ k ≤ n ∧ st.regs 3 = n - k ∧
    ∀ x < n - k, st.mem (B + x) = n ∧ st.mem (B + n + x) = 0

/-- Adjacency-building loop invariant, `k` iterations remaining. -/
def BI (n m B : ℕ) (EPf : ℕ → ℕ) (k : ℕ) (st : State) : Prop :=
  Fr n m B EPf st ∧ k ≤ 2 * m ∧ st.regs 3 = 2 * m - k ∧ (∀ x < n, st.mem (B + x) = n) ∧
    ∀ x < n, Chain (fun j => st.mem (B + n + n + j)) (st.mem (B + n + x)) (adjL EPf (2 * m - k) x)

/-- One step of the list construction, on memory images. -/
lemma build_chain {M : ℕ → ℕ} {EPf : ℕ → ℕ} {B n i x0 : ℕ} (hx0 : x0 < n) (hEi : EPf i = x0)
    (hc : ∀ x < n, Chain (fun j => M (B + n + n + j)) (M (B + n + x)) (adjL EPf i x)) :
    ∀ x < n, Chain (fun j => Function.update (Function.update M (B + n + n + i) (M (B + n + x0)))
        (B + n + x0) (i + 1) (B + n + n + j))
      (Function.update (Function.update M (B + n + n + i) (M (B + n + x0))) (B + n + x0) (i + 1)
        (B + n + x)) (adjL EPf (i + 1) x) := by
  intro x hx
  have hnx : ∀ j, Function.update (Function.update M (B + n + n + i) (M (B + n + x0)))
      (B + n + x0) (i + 1) (B + n + n + j) = if j = i then M (B + n + x0) else M (B + n + n + j) := by
    intro j
    simp only [Function.update_apply]
    rw [ite_eq_right (by omega)]
    by_cases hji : j = i
    · rw [ite_eq_left (by omega), ite_eq_left hji]
    · rw [ite_eq_right (by omega), ite_eq_right hji]
  have hcong : ∀ l, (∀ j ∈ l, j < i) → ∀ q, Chain (fun j => M (B + n + n + j)) q l →
      Chain (fun j => Function.update (Function.update M (B + n + n + i) (M (B + n + x0)))
        (B + n + x0) (i + 1) (B + n + n + j)) q l := by
    intro l hl q hq
    refine hq.congr (fun j hj => ?_)
    rw [hnx, ite_eq_right (by have := hl j hj; omega)]
  have hlt : ∀ y, ∀ j ∈ adjL EPf i y, j < i := fun y j hj => (mem_adjL.1 hj).1
  rw [adjL_succ]
  by_cases hxx : x = x0
  · rw [hxx, ite_eq_left hEi]
    simp only [Function.update_self]
    refine .cons ?_
    rw [hnx, ite_eq_left rfl]
    exact hcong _ (hlt x0) _ (hc x0 hx0)
  · rw [ite_eq_right (fun e => hxx (e.symm.trans hEi)), Function.update_apply,
      ite_eq_right (by omega), Function.update_apply, ite_eq_right (by omega)]
    exact hcong _ (hlt x) _ (hc x hx)

section Phases

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m B : ℕ} {EPf : ℕ → ℕ}

theorem initLoopL_triple (hBm : 2 * m ≤ B) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) (k : ℕ) :
    Triple w p ω (II n m B EPf k) initLoopL (fun o st => o = .normal ∧ II n m B EPf 0 st)
      (k * 20 + 4) := by
  have h1 : 1 < 2 ^ w := by omega
  have hbody : ∀ k, Triple w p ω (II n m B EPf (k + 1)) initBody
      (fun o st => o = .normal ∧ II n m B EPf k st) 16 := by
    intro k st0 ⟨hF, hk, h3, hmem⟩
    have hi : n - (k + 1) < n := by omega
    refine triple_cost_mono (T_seq (T_store (x := B + (n - (k + 1))) (v := n) ?_ ?_)
      (T_seq (T_store (x := B + n + (n - (k + 1))) (v := 0) ?_ ?_)
        (T_fin (T_assign (v := n - (k + 1) + 1) ?_) ?_))) ?_ st0 rfl
    · have h4 : B + (n - (k + 1)) < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hF.r2, h3, h4]
    · simp [Expr.eval, hF.r0]
    · have h4 : B + n + (n - (k + 1)) < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hF.r7, h3, h4]
    · have h0 : 0 < 2 ^ w := by omega
      simp [Expr.eval, h0]
    · have h4 : n - (k + 1) + 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, h3, h1, h4]
    · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by simp; omega, ?_⟩
      all_goals first | (simp [hF.r0, hF.r1, hF.r2, hF.r7, hF.r8, hF.r9, hF.r10]; done) | skip
      · intro k' hk'
        simp only [Function.update_apply]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hF.ed k' hk'
      · intro x hx
        simp only [Function.update_apply]
        by_cases hxi : x = n - (k + 1)
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
          exact ⟨rfl, rfl⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
          exact hmem x (by omega)
    · simp [Expr.size]
  have h := triple_loop (I := II n m B EPf) (e := .bin .lt (.reg 3) (.reg 0)) (b := 16)
    (fun k st hst => ?_) (fun st hst => ?_) hbody k
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨hF, hk, h3, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    rw [eval_lt h1, h3, hF.r0]; simp; omega
  · obtain ⟨hF, -, h3, -⟩ := hst
    rw [eval_lt h1, h3, hF.r0]; simp

theorem buildLoop_triple (hBm : 2 * m ≤ B) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w)
    (hEP : ∀ k < 2 * m, EPf k < n) (k : ℕ) :
    Triple w p ω (BI n m B EPf k) buildLoop (fun o st => o = .normal ∧ BI n m B EPf 0 st)
      (k * 29 + 4) := by
  have h1 : 1 < 2 ^ w := by omega
  have hbody : ∀ k, Triple w p ω (BI n m B EPf (k + 1)) buildBody
      (fun o st => o = .normal ∧ BI n m B EPf k st) 25 := by
    intro k st0 ⟨hF, hk, h3, hlab, hch⟩
    set i := 2 * m - (k + 1) with hi_def
    have hi : i < 2 * m := by omega
    have hx0 := hEP i hi
    refine triple_cost_mono (T_seq (T_assign (v := EPf i) ?_)
      (T_seq (T_store (x := B + n + n + i) (v := st0.mem (B + n + EPf i)) ?_ ?_)
        (T_seq (T_store (x := B + n + EPf i) (v := i + 1) ?_ ?_)
          (T_fin (T_assign (v := i + 1) ?_) ?_)))) ?_ st0 rfl
    · simp [Expr.eval, h3, hF.ed i hi]
    · have h4 : B + n + n + i < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hF.r8, h3, h4]
    · have h4 : B + n + EPf i < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hF.r7, h4]
    · have h4 : B + n + EPf i < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, hF.r7, h4]
    · have h4 : i + 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, h3, h1, h4]
    · have h4 : i + 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, h3, h1, h4]
    · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by simp; omega, ?_, ?_⟩
      all_goals first | (simp [hF.r0, hF.r1, hF.r2, hF.r7, hF.r8, hF.r9, hF.r10]; done) | skip
      · intro k' hk'
        simp only [Function.update_apply]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hF.ed k' hk'
      · intro x hx
        simp only [Function.update_apply]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hlab x hx
      · have e : 2 * m - k = i + 1 := by omega
        rw [e]
        exact build_chain hx0 rfl hch
    · simp [Expr.size]
  have h := triple_loop (I := BI n m B EPf) (e := .bin .lt (.reg 3) (.reg 10)) (b := 25)
    (fun k st hst => ?_) (fun st hst => ?_) hbody k
  · exact triple_cost_mono h (by simp [Expr.size])
  · obtain ⟨hF, hk, h3, -⟩ := hst
    refine ⟨1, ?_, one_ne_zero⟩
    rw [eval_lt h1, h3, hF.r10]; simp; omega
  · obtain ⟨hF, -, h3, -⟩ := hst
    rw [eval_lt h1, h3, hF.r10]; simp

end Phases

/-! ### The whole program -/

section Main

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m B : ℕ} {G : Multigraph (Fin n) (Fin m)}

lemma edgesIn_of_ed {mem : ℕ → ℕ} (h : ∀ k < 2 * m, mem k = ep G k) : EdgesIn G mem := by
  intro j
  obtain ⟨h1, h2⟩ := ep_edge (G := G) j
  have ho : oth (2 * (j : ℕ)) = 2 * j + 1 := by unfold oth; omega
  rw [ho] at h2
  exact ⟨by rw [h _ (by omega), h1], by rw [h _ (by omega), h2]⟩

/-- The final state of the search gives normalised component labels. -/
lemma final_post {st : State} (h : DI n m B (ep G) (JG G) 0 st) :
    EdgesIn G st.mem ∧ (∀ x : Fin n, st.mem (B + x) < st.regs 5) ∧
      (∀ x y : Fin n, st.mem (B + x) = st.mem (B + y) ↔ G.Joined univ x y) ∧
      (∀ l < st.regs 5, ∃ x : Fin n, st.mem (B + x) = l) := by
  obtain ⟨NXf, σ, R, hR, hA, hΦ⟩ := h
  obtain ⟨ht, hs⟩ := stop_of_zero hA hΦ
  obtain ⟨hlt, hslot, hJ, hused⟩ := final_props hyp_G hA ht hs
  refine ⟨edgesIn_of_ed hR.ed, fun x => ?_, fun x y => ?_, fun l hl => ?_⟩
  · rw [hR.lab x x.2, hR.r5]; exact hlt x x.2
  · rw [hR.lab x x.2, hR.lab y y.2]
    constructor
    · intro hxy
      obtain ⟨hx, hy, hj⟩ := hJ x x.2 y y.2 hxy
      exact hj
    · intro hj
      exact lab_of_joined (f := σ.lab) hslot hj
  · rw [hR.r5] at hl
    obtain ⟨x, hx, hxl⟩ := hused l hl
    exact ⟨⟨x, hx⟩, by rw [hR.lab x hx, hxl]⟩

theorem setup_triple (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) :
    Triple w p ω (fun st => st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 2 = B ∧ EdgesIn G st.mem)
      setup (fun o st => o = .normal ∧ Fr n m B (ep G) st) 19 := by
  rintro st0 ⟨h0, h1, h2, hE⟩
  refine triple_cost_mono (T_seq (T_assign (v := 2 * m) ?_) (T_seq (T_assign (v := B + n) ?_)
    (T_seq (T_assign (v := B + n + n) ?_) (T_fin (T_assign (v := B + n + n + 2 * m) ?_) ?_))))
    ?_ st0 rfl
  · have h3 : 2 * m < 2 ^ w := by omega
    have h4 : 2 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h1, h3, h4]
  · have h3 : B + n < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h0, h2, h3]
  · have h3 : B + n + n < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h0, h3]
  · have h3 : B + n + n + 2 * m < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h3]
  · exact ⟨rfl, by simp [h0], by simp [h1], by simp [h2], by simp, by simp, by simp, by simp,
      fun k hk => ep_of_edgesIn hE hk⟩
  · simp [Expr.size]

theorem zero3_init (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) :
    Triple w p ω (Fr n m B (ep G)) (.assign 3 (.const 0))
      (fun o st => o = .normal ∧ II n m B (ep G) n st) 2 := by
  intro st0 hF
  have h0 : 0 < 2 ^ w := by omega
  refine triple_cost_mono (T_fin (T_assign (v := 0) (by simp [Expr.eval, h0])) ?_) le_rfl st0 rfl
  exact ⟨rfl, ⟨by simp [hF.r0], by simp [hF.r1], by simp [hF.r2], by simp [hF.r7], by simp [hF.r8],
    by simp [hF.r9], by simp [hF.r10], hF.ed⟩, le_rfl, by simp, fun x hx => by omega⟩

theorem zero3_build (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) :
    Triple w p ω (II n m B (ep G) 0) (.assign 3 (.const 0))
      (fun o st => o = .normal ∧ BI n m B (ep G) (2 * m) st) 2 := by
  rintro st0 ⟨hF, -, -, hmem⟩
  have h0 : 0 < 2 ^ w := by omega
  refine triple_cost_mono (T_fin (T_assign (v := 0) (by simp [Expr.eval, h0])) ?_) le_rfl st0 rfl
  refine ⟨rfl, ⟨by simp [hF.r0], by simp [hF.r1], by simp [hF.r2], by simp [hF.r7], by simp [hF.r8],
    by simp [hF.r9], by simp [hF.r10], hF.ed⟩, le_rfl, by simp, fun x hx => (hmem x (by omega)).1,
    fun x hx => ?_⟩
  simp only [Nat.sub_self, adjL_zero]
  rw [(hmem x (by omega)).2]
  exact .nil

theorem start_dfs (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) :
    Triple w p ω (BI n m B (ep G) 0)
      (.seq (.assign 3 (.const 0)) (.seq (.assign 4 (.const 0)) (.assign 5 (.const 0))))
      (fun o st => o = .normal ∧ DI n m B (ep G) (JG G) (2 * n + 2 * m) st) 8 := by
  rintro st0 ⟨hF, -, -, hlab, hch⟩
  have h0 : 0 < 2 ^ w := by omega
  refine triple_cost_mono (T_seq (T_assign (v := 0) (by simp [Expr.eval, h0]))
    (T_seq (T_assign (v := 0) (by simp [Expr.eval, h0]))
      (T_fin (T_assign (v := 0) (by simp [Expr.eval, h0])) ?_))) (by simp [Expr.size]) st0 rfl
  refine ⟨rfl, fun j => st0.mem (B + n + n + j),
    ⟨0, 0, 0, fun x => st0.mem (B + x), fun x => st0.mem (B + n + x),
      fun i => st0.mem (B + n + n + 2 * m + i)⟩, adjL (ep G) (2 * m), ?_, ?_⟩
  · exact ⟨by simp [hF.r0], by simp [hF.r1], by simp [hF.r2], by simp [hF.r7], by simp [hF.r8],
      by simp [hF.r9], by simp [hF.r10], by simp, by simp, by simp, hF.ed, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · have := init_inv (NX := fun j => st0.mem (B + n + n + j))
      (σ := ⟨0, 0, 0, fun x => st0.mem (B + x), fun x => st0.mem (B + n + x),
        fun i => st0.mem (B + n + n + 2 * m + i)⟩) hyp_G rfl rfl rfl hlab
      (fun x hx => by simpa using hch x hx)
    exact ⟨this.1, by rw [this.2]⟩

/-- **Linear-time connected components (correctness and cost).** From any state holding the
input — registers `0 = n`, `1 = m`, `2 = B` and the edge array at addresses `< 2m ≤ B` — with
`B + 3n + 2m + 2 < 2^w`, the program halts normally and afterwards, with `c` the value of
register `5`:
* every vertex has a label `mem (B + x) < c`;
* `mem (B + x) = mem (B + y)` iff `x` and `y` are joined in `G`;
* every value `l < c` is used as a label (so `c` is the number of components);
* the edge array is unchanged;
* the cost is at most `352 n + 390 m + 60` unit operations. -/
theorem componentsLin_triple (hBm : 2 * m ≤ B) (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) :
    Triple w p ω (fun st => st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 2 = B ∧ EdgesIn G st.mem)
      componentsLin
      (fun o st => o = .normal ∧ EdgesIn G st.mem ∧ (∀ x : Fin n, st.mem (B + x) < st.regs 5) ∧
        (∀ x y : Fin n, st.mem (B + x) = st.mem (B + y) ↔ G.Joined univ x y) ∧
        (∀ l < st.regs 5, ∃ x : Fin n, st.mem (B + x) = l))
      (352 * n + 390 * m + 60) := by
  have t1 := setup_triple (p := p) (ω := ω) (G := G) hW
  have t2 := zero3_init (p := p) (ω := ω) (G := G) hW
  have t3 := initLoopL_triple (p := p) (ω := ω) (n := n) (m := m) (B := B) (EPf := ep G) hBm hW n
  have t4 := zero3_build (p := p) (ω := ω) (G := G) hW
  have t5 := buildLoop_triple (p := p) (ω := ω) (n := n) (m := m) (B := B) (EPf := ep G) hBm hW
    (fun k hk => ep_lt hk) (2 * m)
  have t6 := start_dfs (p := p) (ω := ω) (G := G) hW
  have t7 := dfsLoop_triple (p := p) (ω := ω) (n := n) (m := m) (B := B) (EPf := ep G)
    (J := JG G) hyp_G hBm hW (2 * n + 2 * m)
  have t7' : Triple w p ω (DI n m B (ep G) (JG G) (2 * n + 2 * m)) dfsLoop
      (fun o st => o = .normal ∧ EdgesIn G st.mem ∧ (∀ x : Fin n, st.mem (B + x) < st.regs 5) ∧
        (∀ x y : Fin n, st.mem (B + x) = st.mem (B + y) ↔ G.Joined univ x y) ∧
        (∀ l < st.regs 5, ∃ x : Fin n, st.mem (B + x) = l)) ((2 * n + 2 * m) * 166 + 6) :=
    triple_conseq t7 (fun _ h => h) (fun _ _ ⟨ho, h⟩ => ⟨ho, final_post h⟩) le_rfl
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4 (triple_seq t5
    (triple_seq t6 t7')))))
  exact triple_cost_mono hall (by omega)

end Main

end ExactMinCut.Model.Programs.CCLin

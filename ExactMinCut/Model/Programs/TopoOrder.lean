import Mathlib
import ExactMinCut.Model.Programs.TreeDP

/-!
# A verified linear-time topological order of a rooted tree (machine level)

Paper reference: the tree passes of §5.4 and §7 (`Model/Programs/TreeDP.lean`,
`Section05/EvalProgram.lean`) take as input an order of the vertices in which every parent comes
before its children (`TreeDP.Topo`). This file builds that order on the machine from the parent
array alone, in linear time.

**Algorithm (climb with an explicit stack).** For `v = 0, …, n − 1`: climb from `v` towards the
root, pushing every vertex not yet visited (and marking it), until a visited vertex is reached
(the root is reached at the latest, because `parent root = root` is marked when pushed); then pop
the stack, appending each popped vertex to the output. A popped vertex's parent is either the
vertex popped just before it, the visited vertex where the climb stopped (already output), or it is
the root itself; so parents are output before their children. Every vertex is pushed once and
popped once, and the outer index advances `n` times, so the main loop runs exactly `3n` single-step
iterations; it is written as one loop with guard a down-counter `R = 3n`.

**Layout.** Register `1` holds `n`; word memory `n + u` holds `parent u` (as in `TreeDP.Layout`);
the output order is written at `0, …, n − 1`; the visited marks at `2n + u`; the stack at `3n + i`.
Registers `0` (`v`), `2` (`x`, the climbing vertex), `3` (stack size), `4` (output size), `5`
(`R`), `6` (scratch). The word size must satisfy `4n + 2 < 2^w`.

**Proof structure.** An abstract state (`AS`: `v`, `x`, the stack and the output as lists) with a
pure invariant (`AInv`) and the potential `mu = 2(n − |out| − |stk|) + |stk| + (n − v)`; the three
abstract steps (`inv_push`, `inv_pop`, `inv_adv`) preserve the invariant and lower `mu` by one.
The machine state encodes the abstract state (`Enc`), and each branch of the loop body refines the
corresponding abstract step.

**Results.**
* `topoProg_triple`: from `regs 1 = n`, the parent array at `n + u` and `regs 0 = 0`, `topoProg`
  halts with `∃ σ, TreeDP.Layout T σ st ∧ TreeDP.Topo T σ`: memory `0, …, n − 1` holds a
  permutation of the vertices in which every parent precedes its children, and the input layout is
  intact; cost `≤ 151 n + 28`.
-/

namespace ExactMinCut.Model.Programs.TopoOrder

open ExactMinCut.Model ExactMinCut.Graph

noncomputable section

variable {n : ℕ} (T : RootedTree (Fin n))

/-! ### The parent map on `ℕ` -/

/-- The parent map on vertex numbers (identity outside `0, …, n − 1`). -/
def par (u : ℕ) : ℕ := if h : u < n then (T.parent ⟨u, h⟩ : ℕ) else u

variable {T}

lemma par_of_lt {u : ℕ} (h : u < n) : par T u = (T.parent ⟨u, h⟩ : ℕ) := by
  simp [par, h]

lemma par_lt {u : ℕ} (h : u < n) : par T u < n := by
  rw [par_of_lt h]; exact (T.parent _).2

lemma iter_par (v : Fin n) (i : ℕ) : (par T)^[i] (v : ℕ) = ((T.parent^[i] v : Fin n) : ℕ) := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, par_of_lt v.2]
    exact ih _

lemma iter_par_lt {v : ℕ} (hv : v < n) (i : ℕ) : (par T)^[i] v < n :=
  calc (par T)^[i] v = ((T.parent^[i] ⟨v, hv⟩ : Fin n) : ℕ) := iter_par ⟨v, hv⟩ i
    _ < n := (T.parent^[i] _).2

lemma par_eq_self_iff {u : ℕ} (h : u < n) : par T u = u ↔ (⟨u, h⟩ : Fin n) = T.root := by
  rw [par_of_lt h, ← TreeDP.parent_eq_self_iff]
  constructor
  · intro e; exact Fin.ext e
  · intro e; rw [e]

/-- A vertex lying on a cycle of the parent map is the root (a fixed point). -/
lemma par_fix_of_cycle {u : ℕ} (hu : u < n) {m : ℕ} (hm : 0 < m) (h : (par T)^[m] u = u) :
    par T u = u := by
  rw [par_eq_self_iff hu]
  apply T.eq_root_of_iterate hm
  apply Fin.ext
  rw [← iter_par]; exact h

/-! ### The abstract algorithm -/

/-- Abstract state: outer index `v`, climbing vertex `x`, the stack (bottom first) and the output
order. -/
structure AS where
  v : ℕ
  x : ℕ
  stk : List ℕ
  out : List ℕ

/-- Visited: output or on the stack. -/
def Vis (a : AS) (u : ℕ) : Prop := u ∈ a.out ∨ u ∈ a.stk

variable (T) in
/-- The invariant of the abstract algorithm. -/
structure AInv (a : AS) : Prop where
  hv : a.v ≤ n
  hlt : ∀ u ∈ a.out ++ a.stk, u < n
  hnd : (a.out ++ a.stk).Nodup
  htopo : ∀ j (hj : j < a.out.length), par T a.out[j] ≠ a.out[j] →
    ∃ j' < j, a.out[j']? = some (par T a.out[j])
  hclimb : a.v < n → ∃ c, a.stk.length ≤ c ∧ a.x = (par T)^[c] a.v ∧
    (∀ i (hi : i < a.stk.length), a.stk[i] = (par T)^[i] a.v) ∧
    (∀ i < c, Vis a ((par T)^[i] a.v)) ∧ (a.stk.length < c → Vis a a.x) ∧
    (∀ i, a.stk.length ≤ i → i < c → (par T)^[i] a.v ∈ a.out)
  hprev : ∀ u < a.v, Vis a u
  hend : a.v = n → a.stk = []

variable (n) in
/-- The potential: the number of remaining single steps. -/
def mu (a : AS) : ℕ := 2 * (n - (a.out.length + a.stk.length)) + a.stk.length + (n - a.v)

lemma len_le_of {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ u ∈ l, u < n) : l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ (Finset.range n).card := Finset.card_le_card (fun u hu => by
        rw [List.mem_toFinset] at hu; exact Finset.mem_range.2 (hlt u hu))
    _ = n := Finset.card_range n

lemma count_le {a : AS} (h : AInv T a) : a.out.length + a.stk.length ≤ n := by
  have := len_le_of h.hnd h.hlt
  simpa using this

lemma v_lt {a : AS} (h : AInv T a) (hmu : mu n a ≠ 0) : a.v < n := by
  rcases Nat.lt_or_ge a.v n with hlt | hge
  · exact hlt
  exfalso
  have hvn : a.v = n := le_antisymm h.hv hge
  have hs := h.hend hvn
  have hall : ∀ u < n, u ∈ a.out := by
    intro u hu
    rcases h.hprev u (by omega) with h1 | h1
    · exact h1
    · rw [hs] at h1; simp at h1
  have hc := count_le h
  have hnd : a.out.Nodup := (List.nodup_append.1 h.hnd).1
  have hn : n ≤ a.out.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    calc n = (Finset.range n).card := (Finset.card_range n).symm
      _ ≤ a.out.toFinset.card := Finset.card_le_card (fun u hu => by
          rw [List.mem_toFinset]; exact hall u (Finset.mem_range.1 hu))
  apply hmu
  unfold mu
  rw [hs] at hc ⊢
  simp only [List.length_nil, add_zero] at hc ⊢
  omega

lemma x_lt {a : AS} (h : AInv T a) (hmu : mu n a ≠ 0) : a.x < n := by
  obtain ⟨c, _, hcx, _⟩ := h.hclimb (v_lt h hmu)
  rw [hcx]; exact iter_par_lt (v_lt h hmu) c

/-- **Push step.** -/
lemma inv_push {a : AS} (h : AInv T a) {k : ℕ} (hk : mu n a = k + 1) (hx : ¬ Vis a a.x) :
    AInv T ⟨a.v, par T a.x, a.stk ++ [a.x], a.out⟩ ∧
      mu n ⟨a.v, par T a.x, a.stk ++ [a.x], a.out⟩ = k ∧
      a.out.length + a.stk.length < n := by
  have hvn := v_lt h (by omega)
  obtain ⟨c, hc1, hcx, hcs, hcv, hcl, hco⟩ := h.hclimb hvn
  have hxn : a.x < n := hcx ▸ iter_par_lt hvn c
  have hsc : a.stk.length = c := by
    by_contra hne
    exact hx (hcl (by omega))
  have hx' : a.x ∉ a.out ++ a.stk := by
    simp only [List.mem_append]; exact hx
  have hnd' : (a.out ++ (a.stk ++ [a.x])).Nodup := by
    rw [← List.append_assoc]
    exact (List.perm_append_singleton a.x _).nodup_iff.2 (List.nodup_cons.2 ⟨hx', h.hnd⟩)
  have hlt' : ∀ u ∈ a.out ++ (a.stk ++ [a.x]), u < n := by
    intro u hu
    rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.hlt u hu
    · exact hxn
  have hlen := len_le_of hnd' hlt'
  simp only [List.length_append, List.length_singleton] at hlen
  have hmono : ∀ u, Vis a u → Vis ⟨a.v, par T a.x, a.stk ++ [a.x], a.out⟩ u := by
    intro u hu
    simp only [Vis, List.mem_append, List.mem_singleton] at hu ⊢
    tauto
  refine ⟨⟨h.hv, hlt', hnd', h.htopo, fun _ => ⟨c + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun u hu => hmono u (h.hprev u hu), fun hv => absurd hv (Nat.ne_of_lt hvn)⟩, ?_, by omega⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only; rw [hcx, Function.iterate_succ_apply']
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i a.stk.length with hi' | hi'
    · simp only
      rw [List.getElem_append_left hi']; exact hcs i hi'
    · have hie : i = a.stk.length := by omega
      subst hie
      simp [hcx, hsc]
  · intro i hi
    rcases Nat.lt_or_ge i c with hi' | hi'
    · exact hmono _ (hcv i hi')
    · have hie : i = c := by omega
      subst hie
      simp [Vis, ← hcx]
  · intro hlt
    simp only [List.length_append, List.length_singleton] at hlt
    omega
  · intro i h1 h2
    simp only [List.length_append, List.length_singleton] at h1
    omega
  · unfold mu at hk ⊢
    simp only [List.length_append, List.length_singleton] at hk ⊢
    omega

/-- **Pop step.** -/
lemma inv_pop {v x t : ℕ} {s out : List ℕ} (h : AInv T ⟨v, x, s ++ [t], out⟩) {k : ℕ}
    (hk : mu n ⟨v, x, s ++ [t], out⟩ = k + 1) (hx : Vis ⟨v, x, s ++ [t], out⟩ x) :
    AInv T ⟨v, x, s, out ++ [t]⟩ ∧ mu n ⟨v, x, s, out ++ [t]⟩ = k ∧ out.length < n := by
  have hvn : v < n := v_lt h (by omega)
  obtain ⟨c, hc1, hcx, hcs, hcv, hcl, hco⟩ := h.hclimb hvn
  dsimp only at hc1 hcx hcs hcv hcl hco
  simp only [List.length_append, List.length_singleton] at hc1 hcl hco
  have hcount := count_le h
  simp only [List.length_append, List.length_singleton] at hcount
  have ht : t = (par T)^[s.length] v := by
    have := hcs s.length (by simp)
    simpa using this
  have hiff : ∀ u, Vis ⟨v, x, s, out ++ [t]⟩ u ↔ Vis ⟨v, x, s ++ [t], out⟩ u := by
    intro u
    simp only [Vis, List.mem_append, List.mem_singleton]
    tauto
  -- the parent of `t` has been output
  have hpt : par T t ≠ t → par T t ∈ out := by
    intro hne
    have hpe : par T t = (par T)^[s.length + 1] v := by
      rw [ht, Function.iterate_succ_apply']
    rcases Nat.lt_or_ge (s.length + 1) c with hlt | hge
    · rw [hpe]; exact hco _ le_rfl hlt
    · have hceq : c = s.length + 1 := by omega
      have hxv : par T t = x := by rw [hpe, hcx, hceq]
      rcases hx with hxo | hxs
      · rw [hxv]; exact hxo
      · exfalso
        obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hxs
        have hi2 : i < s.length + 1 := by simpa using hi
        rw [hcs i hi] at hie
        -- `par^[i] v = par^[s.length+1] v`: a cycle, so `par^[i] v` is the root
        set u := (par T)^[i] v with hu
        have hun : u < n := iter_par_lt hvn i
        have hcyc : (par T)^[s.length + 1 - i] u = u := by
          rw [hu, ← Function.iterate_add_apply, Nat.sub_add_cancel hi2.le, ← hpe, hxv]
          exact hie.symm
        have hfix := par_fix_of_cycle hun (by omega) hcyc
        have htu : t = u := by
          rw [ht, show s.length = (s.length - i) + i by omega, Function.iterate_add_apply,
            ← hu, Function.iterate_fixed hfix]
        exact hne (by rw [htu]; exact hfix)
  have hnd' : (out ++ [t] ++ s).Nodup := by
    rw [List.append_assoc]
    exact (List.perm_append_comm.append_left out).nodup_iff.2 h.hnd
  refine ⟨⟨h.hv, ?_, hnd', ?_, fun _ => ⟨c, by dsimp only; omega, hcx, ?_, ?_, ?_, ?_⟩,
    fun u hu => (hiff u).2 (h.hprev u hu), fun hv => absurd hv (Nat.ne_of_lt hvn)⟩, ?_, by omega⟩
  · intro u hu
    apply h.hlt
    simp only [List.mem_append, List.mem_singleton] at hu ⊢
    tauto
  · intro j hj hne
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j out.length with hj' | hj'
    · simp only [List.getElem_append_left hj'] at hne ⊢
      obtain ⟨j', hj'j, hj'e⟩ := h.htopo j hj' hne
      refine ⟨j', hj'j, ?_⟩
      rw [List.getElem?_append_left (by omega)]; exact hj'e
    · have hje : j = out.length := by omega
      subst hje
      simp only [List.getElem_concat_length] at hne ⊢
      obtain ⟨j', hj'l, hj'e⟩ := List.mem_iff_getElem.1 (hpt hne)
      refine ⟨j', hj'l, ?_⟩
      rw [List.getElem?_append_left hj'l, List.getElem?_eq_getElem hj'l, hj'e]
  · intro i hi
    dsimp only at hi
    have := hcs i (by simp; omega)
    simp only at this ⊢
    rwa [List.getElem_append_left hi] at this
  · intro i hi; exact (hiff _).2 (hcv i hi)
  · intro _; exact (hiff _).2 hx
  · intro i h1 h2
    dsimp only at h1 ⊢
    simp only [List.mem_append, List.mem_singleton]
    rcases Nat.lt_or_ge s.length i with hlt | hge
    · left; exact hco i (by omega) h2
    · right; rw [ht]; congr 1; omega
  · unfold mu at hk ⊢
    simp only [List.length_append, List.length_singleton] at hk ⊢
    omega

/-- **Advance step.** -/
lemma inv_adv {v x : ℕ} {out : List ℕ} (h : AInv T ⟨v, x, [], out⟩) {k : ℕ}
    (hk : mu n ⟨v, x, [], out⟩ = k + 1) (hx : Vis ⟨v, x, [], out⟩ x) :
    AInv T ⟨v + 1, v + 1, [], out⟩ ∧ mu n ⟨v + 1, v + 1, [], out⟩ = k ∧ v < n := by
  have hvn : v < n := v_lt h (by omega)
  obtain ⟨c, _, hcx, _, hcv, _, _⟩ := h.hclimb hvn
  have hvv : Vis ⟨v, x, [], out⟩ v := by
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      obtain rfl : x = v := by simpa using hcx
      exact hx
    · simpa using hcv 0 hc
  refine ⟨⟨by simp only; omega, h.hlt, h.hnd, h.htopo,
    fun _ => ⟨0, le_rfl, rfl, fun i hi => absurd hi (by simp), fun i hi => absurd hi (by omega),
      fun hlt => absurd hlt (by simp), fun i h1 h2 => absurd h2 (by omega)⟩, ?_,
    fun _ => rfl⟩, ?_, hvn⟩
  · intro u hu
    simp only at hu
    rcases Nat.lt_or_ge u v with hlt | hge
    · exact h.hprev u hlt
    · have : u = v := by omega
      subst this; exact hvv
  · unfold mu at hk ⊢
    simp only [List.length_nil] at hk ⊢
    omega

/-- At potential `0` the output is a full order. -/
lemma inv_final {a : AS} (h : AInv T a) (hmu : mu n a = 0) :
    a.v = n ∧ a.stk = [] ∧ a.out.length = n := by
  have hc := count_le h
  have hv := h.hv
  unfold mu at hmu
  have hs : a.stk.length = 0 := by omega
  refine ⟨by omega, List.eq_nil_of_length_eq_zero hs, by omega⟩

/-- The initial abstract state. -/
lemma inv_init : AInv T ⟨0, 0, [], []⟩ ∧ mu n ⟨0, 0, [], []⟩ = 3 * n := by
  refine ⟨⟨Nat.zero_le _, by simp, by simp, fun j hj => absurd hj (by simp),
    fun _ => ⟨0, le_rfl, rfl, fun i hi => absurd hi (by simp), fun i hi => absurd hi (by omega),
      fun hlt => absurd hlt (by simp), fun i h1 h2 => absurd h2 (by omega)⟩,
    fun u hu => absurd hu (Nat.not_lt_zero _), fun _ => rfl⟩, ?_⟩
  unfold mu; simp; omega

/-- The output list, read as a permutation of the vertices. -/
def sigmaOf (out : List ℕ) (hlen : out.length = n) (hlt : ∀ u ∈ out, u < n)
    (hnd : out.Nodup) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun j => ⟨out[j.1]'(by omega), hlt _ (List.getElem_mem _)⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro i j hij
    simp only [Fin.mk.injEq] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij))

lemma sigmaOf_apply (out : List ℕ) (hlen : out.length = n) (hlt : ∀ u ∈ out, u < n)
    (hnd : out.Nodup) (j : Fin n) :
    ((sigmaOf out hlen hlt hnd j : Fin n) : ℕ) = out[j.1]'(by omega) := rfl

/-- The final output is a topological order. -/
theorem topo_of_final {a : AS} (h : AInv T a) (hmu : mu n a = 0) :
    ∃ (hlen : a.out.length = n) (hlt : ∀ u ∈ a.out, u < n) (hnd : a.out.Nodup),
      TreeDP.Topo T (sigmaOf a.out hlen hlt hnd) := by
  obtain ⟨_, hs, hlen⟩ := inv_final h hmu
  have hlt : ∀ u ∈ a.out, u < n := fun u hu => h.hlt u (List.mem_append_left _ hu)
  have hnd : a.out.Nodup := (List.nodup_append.1 h.hnd).1
  refine ⟨hlen, hlt, hnd, ?_⟩
  intro v hv
  set σ := sigmaOf a.out hlen hlt hnd
  set j := σ.symm v with hj
  have hσj : σ j = v := by rw [hj]; exact σ.apply_symm_apply v
  have hjv : a.out[j.1]'(by omega) = (v : ℕ) := by
    rw [← sigmaOf_apply a.out hlen hlt hnd j]; exact congrArg Fin.val hσj
  have hpar : par T a.out[j.1] ≠ a.out[j.1] := by
    rw [hjv, Ne, par_eq_self_iff v.2]; exact hv
  obtain ⟨j', hj'j, hj'e⟩ := h.htopo j.1 (by omega) hpar
  have hj'l : j' < a.out.length := by omega
  rw [List.getElem?_eq_getElem hj'l, Option.some_inj, hjv, par_of_lt v.2] at hj'e
  have hσ' : σ ⟨j', by omega⟩ = T.parent v := by
    apply Fin.ext
    rw [sigmaOf_apply]; exact hj'e
  rw [← hσ', Equiv.symm_apply_apply]
  exact hj'j

/-! ### The machine program -/

/-- `2n` (register `1` holds `n`). -/
def e2N : Expr := .bin .add (.reg 1) (.reg 1)

/-- `3n`. -/
def e3N : Expr := .bin .add e2N (.reg 1)

/-- `vis[u] := 0; u := u + 1` (register `0` is `u`). -/
def zeroBody : Stmt :=
  .seq (.store (.bin .add e2N (.reg 0)) (.const 0)) (.assign 0 (.bin .add (.reg 0) (.const 1)))

/-- Clear the visited marks `2n, …, 3n − 1`. -/
def zeroLoop : Stmt := .loop (.bin .lt (.reg 0) (.reg 1)) zeroBody

/-- Push `x`: `vis[x] := 1; stack[sp] := x; sp := sp + 1; x := parent[x]`. -/
def pushS : Stmt :=
  .seq (.store (.bin .add e2N (.reg 2)) (.const 1))
    (.seq (.store (.bin .add e3N (.reg 3)) (.reg 2))
      (.seq (.assign 3 (.bin .add (.reg 3) (.const 1)))
        (.assign 2 (.load (.bin .add (.reg 1) (.reg 2))))))

/-- Pop: `sp := sp − 1; out[op] := stack[sp]; op := op + 1`. -/
def popS : Stmt :=
  .seq (.assign 3 (.bin .sub (.reg 3) (.const 1)))
    (.seq (.store (.reg 4) (.load (.bin .add e3N (.reg 3))))
      (.assign 4 (.bin .add (.reg 4) (.const 1))))

/-- Advance: `v := v + 1; x := v`. -/
def advS : Stmt := .seq (.assign 0 (.bin .add (.reg 0) (.const 1))) (.assign 2 (.reg 0))

/-- One single step: push if `x` is unvisited, else pop if the stack is nonempty, else advance;
then `R := R − 1`. -/
def mainBody : Stmt :=
  .seq (.assign 6 (.load (.bin .add e2N (.reg 2))))
    (.seq (.cond (.reg 6) (.cond (.reg 3) popS advS) pushS)
      (.assign 5 (.bin .sub (.reg 5) (.const 1))))

/-- The main loop, `R = 3n` single steps. -/
def mainLoop : Stmt := .loop (.reg 5) mainBody

/-- `x := 0; sp := 0; op := 0; v := 0; R := 3n`. -/
def setup : Stmt :=
  .seq (.assign 2 (.const 0)) (.seq (.assign 3 (.const 0))
    (.seq (.assign 4 (.const 0)) (.seq (.assign 0 (.const 0)) (.assign 5 e3N))))

/-- **The topological-order program.** -/
def topoProg : Stmt := .seq zeroLoop (.seq setup mainLoop)

/-! ### Encoding of the abstract state -/

variable (T) in
/-- The machine state encodes the abstract state `a` (registers `0–4` and memory). -/
def Enc (a : AS) (st : State) : Prop :=
  st.regs 1 = n ∧ (∀ u : Fin n, st.mem (n + u) = T.parent u) ∧
    st.regs 0 = a.v ∧ st.regs 2 = a.x ∧ st.regs 3 = a.stk.length ∧ st.regs 4 = a.out.length ∧
    (∀ j (hj : j < a.out.length), st.mem j = a.out[j]) ∧
    (∀ i (hi : i < a.stk.length), st.mem (n + n + n + i) = a.stk[i]) ∧
    (∀ u < n, st.mem (n + n + u) = if u ∈ a.out ∨ u ∈ a.stk then 1 else 0)

lemma enc_frame {a : AS} {st st' : State} (h : Enc T a st)
    (hr : ∀ r, r ≤ 4 → st'.regs r = st.regs r) (hm : st'.mem = st.mem) : Enc T a st' := by
  obtain ⟨h1, hp, h0, h2, h3, h4, hout, hstk, hvis⟩ := h
  refine ⟨by rw [hr 1 (by norm_num)]; exact h1, fun u => by rw [hm]; exact hp u,
    by rw [hr 0 (by norm_num)]; exact h0, by rw [hr 2 (by norm_num)]; exact h2,
    by rw [hr 3 (by norm_num)]; exact h3, by rw [hr 4 (by norm_num)]; exact h4,
    fun j hj => by rw [hm]; exact hout j hj, fun i hi => by rw [hm]; exact hstk i hi,
    fun u hu => by rw [hm]; exact hvis u hu⟩

lemma enc_push {a : AS} {st st' : State} (h : Enc T a st) (hxn : a.x < n)
    (hcnt : a.out.length + a.stk.length < n)
    (hr : ∀ r, r ≠ 2 → r ≠ 3 → st'.regs r = st.regs r) (h2 : st'.regs 2 = par T a.x)
    (h3 : st'.regs 3 = a.stk.length + 1)
    (hm : st'.mem = Function.update (Function.update st.mem (n + n + a.x) 1)
      (n + n + n + a.stk.length) a.x) :
    Enc T ⟨a.v, par T a.x, a.stk ++ [a.x], a.out⟩ st' := by
  obtain ⟨h1, hp, h0, hx, hs, ho, hout, hstk, hvis⟩ := h
  refine ⟨by rw [hr 1 (by norm_num) (by norm_num)]; exact h1, fun u => ?_,
    by rw [hr 0 (by norm_num) (by norm_num)]; exact h0, h2, by rw [h3]; simp,
    by rw [hr 4 (by norm_num) (by norm_num)]; exact ho, fun j hj => ?_, fun i hi => ?_,
    fun u hu => ?_⟩
  · have := u.2
    rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hp u
  · dsimp only at hj
    rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hout j hj
  · simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i a.stk.length with hi' | hi'
    · rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      simp only
      rw [List.getElem_append_left hi']; exact hstk i hi'
    · have hie : i = a.stk.length := by omega
      subst hie
      rw [hm, Function.update_self]
      simp
  · rw [hm, Function.update_of_ne (by omega)]
    by_cases hux : u = a.x
    · rw [hux, Function.update_self]; simp
    · rw [Function.update_of_ne (by omega), hvis u hu]
      simp [hux]

lemma enc_pop {v x t : ℕ} {s out : List ℕ} {st st' : State}
    (h : Enc T ⟨v, x, s ++ [t], out⟩ st) (hon : out.length < n)
    (hr : ∀ r, r ≠ 3 → r ≠ 4 → st'.regs r = st.regs r) (h3 : st'.regs 3 = s.length)
    (h4 : st'.regs 4 = out.length + 1) (hm : st'.mem = Function.update st.mem out.length t) :
    Enc T ⟨v, x, s, out ++ [t]⟩ st' := by
  obtain ⟨h1, hp, h0, hx, hs, ho, hout, hstk, hvis⟩ := h
  refine ⟨by rw [hr 1 (by norm_num) (by norm_num)]; exact h1, fun u => ?_,
    by rw [hr 0 (by norm_num) (by norm_num)]; exact h0,
    by rw [hr 2 (by norm_num) (by norm_num)]; exact hx, h3, by rw [h4]; simp,
    fun j hj => ?_, fun i hi => ?_, fun u hu => ?_⟩
  · have := u.2
    rw [hm, Function.update_of_ne (by omega)]
    exact hp u
  · simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j out.length with hj' | hj'
    · rw [hm, Function.update_of_ne (by omega)]
      simp only
      rw [List.getElem_append_left hj']; exact hout j hj'
    · have hje : j = out.length := by omega
      subst hje
      rw [hm, Function.update_self]
      simp
  · dsimp only at hi
    rw [hm, Function.update_of_ne (by omega)]
    have := hstk i (by simp; omega)
    simp only at this ⊢
    rwa [List.getElem_append_left hi] at this
  · rw [hm, Function.update_of_ne (by omega), hvis u hu]
    simp only [List.mem_append, List.mem_singleton]
    congr 1
    apply propext
    tauto

lemma enc_adv {v x : ℕ} {out : List ℕ} {st st' : State} (h : Enc T ⟨v, x, [], out⟩ st)
    (hr : ∀ r, r ≠ 0 → r ≠ 2 → st'.regs r = st.regs r) (h0 : st'.regs 0 = v + 1)
    (h2 : st'.regs 2 = v + 1) (hm : st'.mem = st.mem) : Enc T ⟨v + 1, v + 1, [], out⟩ st' := by
  obtain ⟨h1, hp, _, _, hs, ho, hout, hstk, hvis⟩ := h
  exact ⟨by rw [hr 1 (by norm_num) (by norm_num)]; exact h1, fun u => by rw [hm]; exact hp u,
    h0, h2, by rw [hr 3 (by norm_num) (by norm_num)]; exact hs,
    by rw [hr 4 (by norm_num) (by norm_num)]; exact ho, fun j hj => by rw [hm]; exact hout j hj,
    fun i hi => by rw [hm]; exact hstk i hi, fun u hu => by rw [hm]; exact hvis u hu⟩

/-! ### The branches and the loop body -/

variable (T) in
/-- Loop invariant with `k` single steps remaining. -/
def I (k : ℕ) (st : State) : Prop :=
  ∃ a, Enc T a st ∧ AInv T a ∧ mu n a = k ∧ st.regs 5 = k

variable (T) in
/-- After a branch: the next abstract state is encoded, `R` not yet decremented. -/
def Mid (k : ℕ) (st : State) : Prop :=
  ∃ a, Enc T a st ∧ AInv T a ∧ mu n a = k ∧ st.regs 5 = k + 1

section Prog

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma pow_facts (hw : 4 * n + 2 < 2 ^ w) : 0 < w ∧ 1 < 2 ^ w := by
  refine ⟨?_, by omega⟩
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h; simp at hw
  · exact h

/-- **Push branch** (cost `≤ 28`). -/
theorem push_triple (hw : 4 * n + 2 < 2 ^ w) (k : ℕ) :
    Triple w p ω (fun st => ∃ a, Enc T a st ∧ AInv T a ∧ mu n a = k + 1 ∧ st.regs 5 = k + 1 ∧
      ¬ Vis a a.x) pushS (fun o st => o = .normal ∧ Mid T k st) 28 := by
  have hw1 := (pow_facts hw).2
  have hb := TreeDP.triple_seq_store (w := w) (p := p) (ω := ω) (a := .bin .add e2N (.reg 2))
    (e := .const 1)
    (TreeDP.triple_seq_store (a := .bin .add e3N (.reg 3)) (e := .reg 2)
      (TreeDP.triple_seq_assign (r := 3) (e := .bin .add (.reg 3) (.const 1))
        (triple_assign 2 (.load (.bin .add (.reg 1) (.reg 2)))
          (fun o st => o = .normal ∧ Mid T k st))))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size, e2N, e3N])
  rintro st ⟨a, hE, hA, hmu, h5, hx⟩
  obtain ⟨hA', hmu', hcnt⟩ := inv_push hA hmu hx
  have hxn := x_lt hA (by omega)
  have hE0 := hE
  obtain ⟨h1, hp, h0, h2, h3, h4, hout, hstk, hvis⟩ := hE
  have hnn : n + n < 2 ^ w := by omega
  have hnnx : n + n + a.x < 2 ^ w := by omega
  have hnnn : n + n + n < 2 ^ w := by omega
  have hnnns : n + n + n + a.stk.length < 2 ^ w := by omega
  have hs1 : a.stk.length + 1 < 2 ^ w := by omega
  have hnx : n + a.x < 2 ^ w := by omega
  have hpx : st.mem (n + a.x) = (T.parent ⟨a.x, hxn⟩ : ℕ) := hp ⟨a.x, hxn⟩
  have hn0 : n ≠ 0 := by omega
  have e2 : n + a.x ≠ n + n + n + a.stk.length := by omega
  refine ⟨n + n + a.x, 1, by simp [Expr.eval, BinOp.eval, e2N, h1, h2, hnn, hnnx],
    by simp [Expr.eval, hw1], ?_⟩
  refine ⟨n + n + n + a.stk.length, a.x,
    by simp [Expr.eval, BinOp.eval, e2N, e3N, h1, h3, hnn, hnnn, hnnns], by simp [Expr.eval, h2], ?_⟩
  refine ⟨a.stk.length + 1, by simp [Expr.eval, BinOp.eval, h3, hs1, hw1], ?_⟩
  refine ⟨(T.parent ⟨a.x, hxn⟩ : ℕ),
    by simp [Expr.eval, BinOp.eval, h1, h2, hnx, hn0, e2, hpx], rfl,
    ⟨a.v, par T a.x, a.stk ++ [a.x], a.out⟩, ?_, hA', hmu', by simp [h5]⟩
  refine enc_push hE0 hxn hcnt (fun r hr2 hr3 => by simp [hr2, hr3]) (by simp [par_of_lt hxn])
    (by simp) rfl

/-- **Pop branch** (cost `≤ 20`). -/
theorem pop_triple (hw : 4 * n + 2 < 2 ^ w) (k : ℕ) :
    Triple w p ω (fun st => ∃ a, Enc T a st ∧ AInv T a ∧ mu n a = k + 1 ∧ st.regs 5 = k + 1 ∧
      Vis a a.x ∧ a.stk ≠ []) popS (fun o st => o = .normal ∧ Mid T k st) 20 := by
  have hw1 := (pow_facts hw).2
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 3)
    (e := .bin .sub (.reg 3) (.const 1))
    (TreeDP.triple_seq_store (a := .reg 4) (e := .load (.bin .add e3N (.reg 3)))
      (triple_assign 4 (.bin .add (.reg 4) (.const 1)) (fun o st => o = .normal ∧ Mid T k st)))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size, e2N, e3N])
  rintro st ⟨⟨v, x, stk, out⟩, hE, hA, hmu, h5, hx, hne⟩
  rcases List.eq_nil_or_concat stk with hst | ⟨s, t, hst⟩
  · exact absurd hst hne
  rw [List.concat_eq_append] at hst
  subst hst
  obtain ⟨hA', hmu', hon⟩ := inv_pop hA hmu hx
  have hcnt := count_le hA
  simp only [List.length_append, List.length_singleton] at hcnt
  have hE0 := hE
  obtain ⟨h1, hp, h0, h2, h3, h4, hout, hstk, hvis⟩ := hE
  simp only [List.length_append, List.length_singleton] at h3
  have hnn : n + n < 2 ^ w := by omega
  have hnnn : n + n + n < 2 ^ w := by omega
  have hnnns : n + n + n + s.length < 2 ^ w := by omega
  have hs1 : s.length + 1 < 2 ^ w := by omega
  have ho1 : out.length + 1 < 2 ^ w := by omega
  have ht : st.mem (n + n + n + s.length) = t := by
    have := hstk s.length (by simp)
    simpa using this
  refine ⟨s.length, by simp [Expr.eval, BinOp.eval, h3, hw1]; omega, ?_⟩
  refine ⟨out.length, t, by simp [Expr.eval, h4],
    by simp [Expr.eval, BinOp.eval, e2N, e3N, h1, hnn, hnnn, hnnns, ht], ?_⟩
  refine ⟨out.length + 1, by simp [Expr.eval, BinOp.eval, h4, ho1, hw1], rfl,
    ⟨v, x, s, out ++ [t]⟩, ?_, hA', hmu', by simp [h5]⟩
  exact enc_pop hE0 hon (fun r hr3 hr4 => by simp [hr3, hr4]) (by simp) (by simp) rfl

/-- **Advance branch** (cost `≤ 7`). -/
theorem adv_triple (hw : 4 * n + 2 < 2 ^ w) (k : ℕ) :
    Triple w p ω (fun st => ∃ a, Enc T a st ∧ AInv T a ∧ mu n a = k + 1 ∧ st.regs 5 = k + 1 ∧
      Vis a a.x ∧ a.stk = []) advS (fun o st => o = .normal ∧ Mid T k st) 7 := by
  have hw1 := (pow_facts hw).2
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 0)
    (e := .bin .add (.reg 0) (.const 1))
    (triple_assign 2 (.reg 0) (fun o st => o = .normal ∧ Mid T k st))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size])
  rintro st ⟨⟨v, x, stk, out⟩, hE, hA, hmu, h5, hx, hst⟩
  dsimp only at hst
  subst hst
  obtain ⟨hA', hmu', hvn⟩ := inv_adv hA hmu hx
  have hE0 := hE
  obtain ⟨h1, hp, h0, h2, h3, h4, hout, hstk, hvis⟩ := hE
  have hv1 : v + 1 < 2 ^ w := by omega
  refine ⟨v + 1, by simp [Expr.eval, BinOp.eval, h0, hv1, hw1], v + 1, by simp [Expr.eval], rfl,
    ⟨v + 1, v + 1, [], out⟩, ?_, hA', hmu', by simp [h5]⟩
  exact enc_adv hE0 (fun r hr0 hr2 => by simp [hr0, hr2]) (by simp) (by simp) rfl

/-- **One single step** (cost `≤ 43`). -/
theorem body_triple (hw : 4 * n + 2 < 2 ^ w) (k : ℕ) :
    Triple w p ω (I T (k + 1)) mainBody (fun o st => o = .normal ∧ I T k st) 43 := by
  have hw1 := (pow_facts hw).2
  -- the inner conditional (pop or advance)
  have hinner : Triple w p ω (fun st => ∃ a, Enc T a st ∧ AInv T a ∧ mu n a = k + 1 ∧
      st.regs 5 = k + 1 ∧ Vis a a.x) (.cond (.reg 3) popS advS)
      (fun o st => o = .normal ∧ Mid T k st) (1 + max 20 7 + 1) := by
    apply triple_cond
    · refine triple_conseq (pop_triple hw k) ?_ (fun _ _ h => h) le_rfl
      rintro st ⟨⟨a, hE, hA, hmu, h5, hx⟩, v, hv, hv0⟩
      refine ⟨a, hE, hA, hmu, h5, hx, fun hnil => ?_⟩
      simp only [Expr.eval, Option.some.injEq] at hv
      rw [hE.2.2.2.2.1, hnil] at hv
      exact hv0 (by simp at hv; omega)
    · refine triple_conseq (adv_triple hw k) ?_ (fun _ _ h => h) le_rfl
      rintro st ⟨⟨a, hE, hA, hmu, h5, hx⟩, hv⟩
      refine ⟨a, hE, hA, hmu, h5, hx, ?_⟩
      simp only [Expr.eval, Option.some.injEq] at hv
      rw [hE.2.2.2.2.1] at hv
      exact List.eq_nil_of_length_eq_zero hv
    · exact fun st _ => ⟨st.regs 3, rfl⟩
  -- the outer conditional (visited or not)
  have hcond : Triple w p ω (fun st => ∃ a, Enc T a st ∧ AInv T a ∧ mu n a = k + 1 ∧
      st.regs 5 = k + 1 ∧ st.regs 6 = if a.x ∈ a.out ∨ a.x ∈ a.stk then 1 else 0)
      (.cond (.reg 6) (.cond (.reg 3) popS advS) pushS)
      (fun o st => o = .normal ∧ Mid T k st) (1 + max (1 + max 20 7 + 1) 28 + 1) := by
    apply triple_cond
    · refine triple_conseq hinner ?_ (fun _ _ h => h) le_rfl
      rintro st ⟨⟨a, hE, hA, hmu, h5, h6⟩, v, hv, hv0⟩
      refine ⟨a, hE, hA, hmu, h5, ?_⟩
      simp only [Expr.eval, Option.some.injEq] at hv
      rw [h6] at hv
      split_ifs at hv with hc
      · exact hc
      · exact absurd hv.symm hv0
    · refine triple_conseq (push_triple hw k) ?_ (fun _ _ h => h) le_rfl
      rintro st ⟨⟨a, hE, hA, hmu, h5, h6⟩, hv⟩
      refine ⟨a, hE, hA, hmu, h5, ?_⟩
      simp only [Expr.eval, Option.some.injEq] at hv
      rw [h6] at hv
      split_ifs at hv with hc
      exact hc
    · exact fun st _ => ⟨st.regs 6, rfl⟩
  -- reading the mark
  have h6 : Triple w p ω (I T (k + 1)) (.assign 6 (.load (.bin .add e2N (.reg 2))))
      (fun o st => o = .normal ∧ ∃ a, Enc T a st ∧ AInv T a ∧ mu n a = k + 1 ∧
        st.regs 5 = k + 1 ∧ st.regs 6 = if a.x ∈ a.out ∨ a.x ∈ a.stk then 1 else 0) 7 := by
    refine triple_conseq (triple_assign 6 _ _) ?_ (fun _ _ h => h) (by simp [Expr.size, e2N])
    rintro st ⟨a, hE, hA, hmu, h5⟩
    have hxn := x_lt hA (by omega)
    have hE0 := hE
    obtain ⟨h1, _, _, h2, _⟩ := hE0
    have hnn : n + n < 2 ^ w := by omega
    have hnnx : n + n + a.x < 2 ^ w := by omega
    refine ⟨st.mem (n + n + a.x), by simp [Expr.eval, BinOp.eval, e2N, h1, h2, hnn, hnnx], rfl,
      a, enc_frame hE (fun r hr => by simp [show r ≠ 6 by omega]) rfl,
      hA, hmu, by simp [h5], ?_⟩
    simp only [Function.update_self]
    exact hE.2.2.2.2.2.2.2.2 a.x hxn
  -- decrementing `R`
  have hdec : Triple w p ω (Mid T k) (.assign 5 (.bin .sub (.reg 5) (.const 1)))
      (fun o st => o = .normal ∧ I T k st) 4 := by
    refine triple_conseq (triple_assign 5 _ _) ?_ (fun _ _ h => h) (by simp [Expr.size])
    rintro st ⟨a, hE, hA, hmu, h5⟩
    have hk : k < 2 ^ w := by
      have := count_le hA
      have : k ≤ 3 * n := by unfold mu at hmu; omega
      omega
    refine ⟨k, by simp [Expr.eval, BinOp.eval, h5, hw1, hk], rfl,
      a, enc_frame hE (fun r hr => by simp [show r ≠ 5 by omega]) rfl,
      hA, hmu, by simp⟩
  refine triple_cost_mono (triple_seq h6 (triple_seq hcond hdec)) (by simp)

/-- **The main loop**: `3n` single steps, cost `≤ 135 n + 2`. -/
theorem mainLoop_triple (hw : 4 * n + 2 < 2 ^ w) :
    Triple w p ω (I T (3 * n)) mainLoop (fun o st => o = .normal ∧ I T 0 st) (135 * n + 2) := by
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := I T) (e := .reg 5) (b := 43)
    (fun k st hI => ⟨k + 1, by obtain ⟨_, _, _, _, h5⟩ := hI; simp [Expr.eval, h5], by omega⟩)
    (fun st hI => by obtain ⟨_, _, _, _, h5⟩ := hI; simp [Expr.eval, h5])
    (body_triple hw) (3 * n)
  refine triple_cost_mono h (by simp [Expr.size]; ring_nf; omega)

/-! ### Clearing the marks and the setup -/

variable (T) in
/-- Invariant of the clearing loop with `k` iterations remaining. -/
def ZInv (k : ℕ) (st : State) : Prop :=
  st.regs 1 = n ∧ (∀ u : Fin n, st.mem (n + u) = T.parent u) ∧ st.regs 0 + k = n ∧
    ∀ u < st.regs 0, st.mem (n + n + u) = 0

theorem zeroLoop_triple (hw : 4 * n + 2 < 2 ^ w) :
    Triple w p ω (ZInv T n) zeroLoop (fun o st => o = .normal ∧ ZInv T 0 st) (16 * n + 4) := by
  have hw1 := (pow_facts hw).2
  have hbody : ∀ k, Triple w p ω (ZInv T (k + 1)) zeroBody
      (fun o st => o = .normal ∧ ZInv T k st) 12 := by
    intro k
    have hb := TreeDP.triple_seq_store (w := w) (p := p) (ω := ω) (a := .bin .add e2N (.reg 0))
      (e := .const 0) (triple_assign 0 (.bin .add (.reg 0) (.const 1))
        (fun o st => o = .normal ∧ ZInv T k st))
    refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size, e2N])
    rintro st ⟨h1, hp, h0, hz⟩
    have hnn : n + n < 2 ^ w := by omega
    have hnnj : n + n + st.regs 0 < 2 ^ w := by omega
    have hj1 : st.regs 0 + 1 < 2 ^ w := by omega
    refine ⟨n + n + st.regs 0, 0, by simp [Expr.eval, BinOp.eval, e2N, h1, hnn, hnnj],
      by simp [Expr.eval], st.regs 0 + 1, by simp [Expr.eval, BinOp.eval, hj1, hw1], rfl,
      by simp [h1], fun u => ?_, by simp; omega, fun u hu => ?_⟩
    · have := u.2
      simp only [Function.update_apply]
      split_ifs with he
      · omega
      · exact hp u
    · simp only [Function.update_self] at hu
      simp only [Function.update_apply]
      split_ifs with he
      · rfl
      · exact hz u (by omega)
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := ZInv T)
    (e := .bin .lt (.reg 0) (.reg 1)) (b := 12)
    (fun k st hI => ⟨1, by
      obtain ⟨h1, _, h0, _⟩ := hI
      have hlt : st.regs 0 < n := by omega
      simp [Expr.eval, BinOp.eval, h1, hlt, hw1], one_ne_zero⟩)
    (fun st hI => by
      obtain ⟨h1, _, h0, _⟩ := hI
      have : st.regs 0 = n := by omega
      simp [Expr.eval, BinOp.eval, h1, this])
    hbody n
  exact triple_cost_mono h (by simp [Expr.size]; ring_nf; omega)

theorem setup_triple (hw : 4 * n + 2 < 2 ^ w) :
    Triple w p ω (ZInv T 0) setup (fun o st => o = .normal ∧ I T (3 * n) st) 18 := by
  have hw1 := (pow_facts hw).2
  have hb := TreeDP.triple_seq_assign (w := w) (p := p) (ω := ω) (r := 2) (e := .const 0)
    (TreeDP.triple_seq_assign (r := 3) (e := .const 0) (TreeDP.triple_seq_assign (r := 4) (e := .const 0)
      (TreeDP.triple_seq_assign (r := 0) (e := .const 0)
        (triple_assign 5 e3N (fun o st => o = .normal ∧ I T (3 * n) st)))))
  refine triple_conseq hb ?_ (fun _ _ h => h) (by simp [Expr.size, e3N, e2N])
  rintro st ⟨h1, hp, h0, hz⟩
  have hnn : n + n < 2 ^ w := by omega
  have hnnn : n + n + n < 2 ^ w := by omega
  have hpos : (0 : ℕ) < 2 ^ w := by omega
  obtain ⟨hinv, hmu⟩ := inv_init (T := T)
  refine ⟨0, by simp [Expr.eval, hpos], 0, by simp [Expr.eval, hpos],
    0, by simp [Expr.eval, hpos], 0, by simp [Expr.eval, hpos],
    n + n + n, by simp [Expr.eval, BinOp.eval, e3N, e2N, h1, hnn, hnnn], rfl,
    ⟨0, 0, [], []⟩, ⟨by simp [h1], fun u => by simpa using hp u, by simp, by simp, by simp,
      by simp, fun j hj => absurd hj (by simp), fun i hi => absurd hi (by simp),
      fun u hu => by simpa using hz u (by omega)⟩, hinv, hmu, by simp; omega⟩

/-- **Topological order on the machine.** From `n` in register `1`, the parent array at
`n, …, 2n − 1` and `0` in register `0`, `topoProg` halts with a permutation `σ` of the vertices at
`0, …, n − 1` in which every parent precedes its children, the input layout intact
(`TreeDP.Layout`), at cost `≤ 151 n + 28`. -/
theorem topoProg_triple (hw : 4 * n + 2 < 2 ^ w) :
    Triple w p ω (fun st => st.regs 1 = n ∧ (∀ u : Fin n, st.mem (n + u) = T.parent u) ∧
        st.regs 0 = 0) topoProg
      (fun o st => o = .normal ∧ ∃ σ : Fin n ≃ Fin n, TreeDP.Layout T σ st ∧ TreeDP.Topo T σ)
      (151 * n + 28) := by
  have h := triple_seq (zeroLoop_triple (T := T) (p := p) (ω := ω) hw)
    (triple_seq (setup_triple hw) (mainLoop_triple hw))
  refine triple_conseq h (fun st ⟨h1, hp, h0⟩ => ⟨h1, hp, by omega, fun u hu => by omega⟩)
    (fun o st ⟨ho, a, hE, hA, hmu, _⟩ => ⟨ho, ?_⟩) (by omega)
  obtain ⟨hlen, hlt, hnd, htopo⟩ := topo_of_final hA hmu
  obtain ⟨h1, hp, _, _, _, _, hout, _, _⟩ := hE
  refine ⟨sigmaOf a.out hlen hlt hnd, ⟨h1, fun j hj => ?_, hp⟩, htopo⟩
  rw [sigmaOf_apply]
  exact hout j (by omega)

end Prog

end

end ExactMinCut.Model.Programs.TopoOrder

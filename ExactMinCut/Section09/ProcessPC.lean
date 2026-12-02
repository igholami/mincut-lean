import Mathlib
import ExactMinCut.Model.Programs.UFPathCompress
import ExactMinCut.Section08.UnionFind

/-!
# The `K` nested partitions with compressed union–find forests (pure model)

Paper reference: §8.3 (the conceptual process: an initial-tree representative is inserted into
every partition; an ordinary occurrence joins only the first partition separating its endpoints).

`Section08/UnionFind.lean` keeps each partition as a union-by-size forest (`O(log n)` per find).
Here each partition `i < K` is a forest of `Model/Programs/UFPathCompress.lean` (union by rank and
path compression), and every event is a sequence of `union` operations of that structure:

* an initial-tree edge `e = uv` performs `union u v` in every partition `i < K`;
* an occurrence of `e = uv` performs `union u v` in partitions `0, 1, …, i*` where `i*` is the
  first partition whose roots of `u, v` differ (`istar`); in the partitions before `i*` the
  roots agree, so the `union` only compresses the two paths; at `i*` it links.

## Main results

* `rep_fstep` / `rep_run`: if the forests represent the connectivity of the process state
  (`Rep`), they still do after an event; hence after any event list the forests represent
  `runEvents G K PState.empty evs` (`rep_runFs`), the state of `ForestProcess.step`.
* `istar_eq`: the scan index is the paper's first separating partition.
* `fs_amort`, **`runFs_cost`**: the total number of parent-pointer steps of all finds over an
  event list of length `q` is `≤ 2K(q + n)(G n + 1)`, i.e. `O(K(q + n) log* n)` (amortised,
  rank-group potential summed over the partitions).
-/

namespace ExactMinCut.Section09.ProcessPC

open Finset ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section08.RunProgram

/-- The forests of the partitions. -/
abbrev Forests := ℕ → (ℕ → ℕ) × (ℕ → ℕ)

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (K : ℕ)

/-- The union operation of an edge. -/
def uop (e : Fin m) : Model.Programs.UFPC.Op := .union ((G.ends e).1 : ℕ) ((G.ends e).2 : ℕ)

/-- Partition `i` separates the ends of `e`. -/
def Sep (F : Forests) (e : Fin m) (i : ℕ) : Prop :=
  Model.Programs.UFPC.rt n (F i).1 (G.ends e).1 ≠ Model.Programs.UFPC.rt n (F i).1 (G.ends e).2

open Classical in
/-- The first partition `< K` separating the ends of `e`, or `K`. -/
noncomputable def istar (F : Forests) (e : Fin m) : ℕ :=
  if h : ∃ i, i < K ∧ Sep G F e i then Nat.find h else K

/-- The number of partitions an event touches. -/
noncomputable def lastT (F : Forests) : Event (Fin m) → ℕ
  | .tree _ => K
  | .occ e => min (istar G K F e + 1) K

/-- The forests after an event. -/
noncomputable def fstep (F : Forests) (ev : Event (Fin m)) : Forests := fun i =>
  if i < lastT G K F ev then Model.Programs.UFPC.step n (F i) (uop G (edgeOf ev)) else F i

/-- The cost of an event: the path lengths of all its finds. -/
noncomputable def evCost (F : Forests) (ev : Event (Fin m)) : ℕ :=
  ∑ i ∈ range (lastT G K F ev), Model.Programs.UFPC.opCost n (F i) (uop G (edgeOf ev))

/-- Forests after an event list. -/
noncomputable def runFs (F : Forests) (evs : List (Event (Fin m))) : Forests :=
  evs.foldl (fstep G K) F

/-- Total cost of an event list. -/
noncomputable def costFs : Forests → List (Event (Fin m)) → ℕ
  | _, [] => 0
  | F, ev :: evs => evCost G K F ev + costFs (fstep G K F ev) evs

/-- The forests represent the connectivity of the process state. -/
def Rep (S : PState (Fin m)) (F : Forests) : Prop :=
  ∀ i < K, (∃ D, Model.Programs.UFPC.Inv n (F i).1 (F i).2 D) ∧
    ∀ x y : Fin n, Model.Programs.UFPC.rt n (F i).1 x = Model.Programs.UFPC.rt n (F i).1 y ↔ joinedAt G S i x y

variable {G K}

lemma istar_le (F : Forests) (e : Fin m) : istar G K F e ≤ K := by
  classical
  unfold istar
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

/-- **The scan index is the first separating partition of the process.** -/
theorem istar_eq {S : PState (Fin m)} {F : Forests} (hR : Rep G K S F) (e : Fin m) :
    (∀ i < K, Sep G F e i ↔ ¬ joinedAt G S i (G.ends e).1 (G.ends e).2) := by
  intro i hi
  unfold Sep
  rw [Ne, (hR i hi).2]

lemma istar_spec (F : Forests) (e : Fin m) :
    (istar G K F e < K → Sep G F e (istar G K F e)) ∧
      ∀ i < istar G K F e, i < K → ¬ Sep G F e i := by
  classical
  unfold istar
  split_ifs with h
  · exact ⟨fun _ => (Nat.find_spec h).2, fun i hi hiK hs => Nat.find_min h hi ⟨hiK, hs⟩⟩
  · exact ⟨fun h' => absurd h' (lt_irrefl _), fun i _ hiK hs => h ⟨i, hiK, hs⟩⟩

/-- One partition: `union u v` turns a representation of `J` into one of `J'`. -/
lemma union_rep {P R : ℕ → ℕ} {D : ℕ → Finset ℕ} (I : Model.Programs.UFPC.Inv n P R D) {J J' : Fin n → Fin n → Prop}
    (hJ : ∀ x y : Fin n, Model.Programs.UFPC.rt n P x = Model.Programs.UFPC.rt n P y ↔ J x y) (u v : Fin n)
    (hJ' : ∀ x y : Fin n, J' x y ↔ J x y ∨ (J x u ∧ J y v) ∨ (J x v ∧ J y u)) :
    (∃ D', Model.Programs.UFPC.Inv n (Model.Programs.UFPC.step n (P, R) (.union u v)).1 (Model.Programs.UFPC.step n (P, R) (.union u v)).2 D') ∧
      ∀ x y : Fin n, Model.Programs.UFPC.rt n (Model.Programs.UFPC.step n (P, R) (.union u v)).1 x =
        Model.Programs.UFPC.rt n (Model.Programs.UFPC.step n (P, R) (.union u v)).1 y ↔ J' x y := by
  obtain ⟨hI, -, hs⟩ := Model.Programs.UFPC.step_spec I (op := .union u v) ⟨u.2, v.2⟩
  refine ⟨hI, fun x y => ?_⟩
  rw [hs x x.2 y y.2, hJ']
  constructor
  · rintro (h | ⟨x', y', h, h' | h'⟩)
    · exact Or.inl ((hJ x y).1 h)
    · cases h
      exact Or.inr (Or.inl ⟨(hJ x u).1 h'.1, (hJ y v).1 h'.2⟩)
    · cases h
      exact Or.inr (Or.inr ⟨(hJ x v).1 h'.1, (hJ y u).1 h'.2⟩)
  · rintro (h | h | h)
    · exact Or.inl ((hJ x y).2 h)
    · exact Or.inr ⟨u, v, rfl, Or.inl ⟨(hJ x u).2 h.1, (hJ y v).2 h.2⟩⟩
    · exact Or.inr ⟨u, v, rfl, Or.inr ⟨(hJ x v).2 h.1, (hJ y u).2 h.2⟩⟩

/-- Adding an edge to a connectivity relation, in the form of `union_rep`. -/
lemma joined_add {F F' : Finset (Fin m)} (e : Fin m) (hF : F' = insert e F) (x y : Fin n) :
    G.Joined F' x y ↔ G.Joined F x y ∨ (G.Joined F x (G.ends e).1 ∧ G.Joined F y (G.ends e).2) ∨
      (G.Joined F x (G.ends e).2 ∧ G.Joined F y (G.ends e).1) := by
  rw [UnionFind.joinedAt_insert G F F' e hF x y]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.1, joined_symm G h.2⟩)
    · exact Or.inr (Or.inr ⟨h.1, joined_symm G h.2⟩)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.1, joined_symm G h.2⟩)
    · exact Or.inr (Or.inr ⟨h.1, joined_symm G h.2⟩)

/-- Adding an edge whose ends are already joined, in the form of `union_rep`. -/
lemma joined_add_joined {F : Finset (Fin m)} (e : Fin m)
    (he : G.Joined F (G.ends e).1 (G.ends e).2) (x y : Fin n) :
    G.Joined F x y ↔ G.Joined F x y ∨ (G.Joined F x (G.ends e).1 ∧ G.Joined F y (G.ends e).2) ∨
      (G.Joined F x (G.ends e).2 ∧ G.Joined F y (G.ends e).1) := by
  constructor
  · exact Or.inl
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h
    · exact joined_trans G h1 (joined_trans G he (joined_symm G h2))
    · exact joined_trans G h1 (joined_trans G (joined_symm G he) (joined_symm G h2))

/-- **One event keeps the representation.** -/
theorem rep_fstep {S : PState (Fin m)} {F : Forests} (hR : Rep G K S F) (ev : Event (Fin m)) :
    Rep G K (step G K S ev) (fstep G K F ev) := by
  classical
  intro i hi
  cases ev with
  | tree e =>
    have hl : i < lastT G K F (.tree e) := hi
    simp only [fstep, hl, ↓reduceIte]
    obtain ⟨⟨D, I⟩, hJ⟩ := hR i hi
    exact union_rep I hJ _ _ (fun x y => joined_add e (by simp [Section08.step, Finset.insert_union]) x y)
  | occ e =>
    set k := istar G K F e
    have hspec := istar_spec (G := G) (n := n) (K := K) F e
    have hsep := istar_eq hR e
    -- the state after the step
    have hst : ∀ j < K, (step G K S (.occ e)).tree = S.tree ∧
        (j ≠ k → (step G K S (.occ e)).acc j = S.acc j) ∧
        (k < K → (step G K S (.occ e)).acc k = insert e (S.acc k)) := by
      intro j hj
      by_cases hex : ∃ i, i < K ∧ ¬ joinedAt G S i (G.ends e).1 (G.ends e).2
      · have hfind : Nat.find hex = k := by
          have hkK : k < K := by
            by_contra hk
            obtain ⟨i0, hi0, hn0⟩ := hex
            exact hspec.2 i0 (by have := istar_le (G := G) (n := n) (K := K) F e; omega) hi0
              ((hsep i0 hi0).2 hn0)
          refine le_antisymm (Nat.find_min' hex ⟨hkK, (hsep k hkK).1 (hspec.1 hkK)⟩) ?_
          by_contra hlt
          rw [not_le] at hlt
          have hs := Nat.find_spec hex
          exact hspec.2 _ hlt hs.1 ((hsep _ hs.1).2 hs.2)
        simp only [Section08.step, hex, ↓reduceDIte, hfind]
        refine ⟨trivial, fun hjk => Function.update_of_ne hjk _ _, fun _ => by simp⟩
      · have hkK : ¬ k < K := by
          intro hkK
          exact hex ⟨k, hkK, (hsep k hkK).1 (hspec.1 hkK)⟩
        simp only [Section08.step, hex, ↓reduceDIte]
        exact ⟨trivial, fun _ => trivial, fun h => absurd h hkK⟩
    obtain ⟨htree, hacc, hacck⟩ := hst i hi
    obtain ⟨⟨D, I⟩, hJ⟩ := hR i hi
    have hjoin : ∀ x y : Fin n, joinedAt G (step G K S (.occ e)) i x y ↔
        G.Joined (S.tree ∪ (step G K S (.occ e)).acc i) x y := by
      intro x y; simp only [joinedAt, htree]
    by_cases hl : i < lastT G K F (.occ e)
    · simp only [fstep, hl, ↓reduceIte]
      have hik : i ≤ k := by simp only [lastT] at hl; omega
      rcases lt_or_eq_of_le hik with hlt | heq
      · -- before the separating partition: the ends are already joined
        have hnsep := hspec.2 i hlt hi
        have hj : joinedAt G S i (G.ends e).1 (G.ends e).2 := by
          by_contra h; exact hnsep ((hsep i hi).2 h)
        refine union_rep I hJ _ _ (fun x y => ?_)
        rw [hjoin, hacc (by omega)]
        exact joined_add_joined e hj x y
      · -- the separating partition: the edge is accepted
        subst heq
        refine union_rep I hJ _ _ (fun x y => ?_)
        rw [hjoin, hacck hi]
        exact joined_add e (by simp [Finset.union_insert]) x y
    · simp only [fstep, hl, ↓reduceIte]
      have hik : k < i := by simp only [lastT] at hl; omega
      refine ⟨⟨D, I⟩, fun x y => ?_⟩
      rw [hJ, hjoin, hacc (by omega)]
      rfl

/-- **The forests represent the process state along an event list.** -/
theorem rep_runFs (evs : List (Event (Fin m))) :
    ∀ (S : PState (Fin m)) (F : Forests), Rep G K S F →
      Rep G K (runEvents G K S evs) (runFs G K F evs) := by
  induction evs with
  | nil => intro S F h; exact h
  | cons ev evs ih =>
    intro S F h
    exact ih _ _ (rep_fstep h ev)

/-! ### Amortised cost -/

/-- Total potential and credit of the partitions. -/
noncomputable def PhiK (F : Forests) : ℕ := ∑ i ∈ range K, Model.Programs.UFPC.Phi n (F i).1 (F i).2
noncomputable def LamK (F : Forests) : ℕ := ∑ i ∈ range K, Model.Programs.UFPC.Lam n (F i).1 (F i).2

/-- **Amortised cost of one event**: `cost + Φ' + Λ ≤ Φ + 2K(G+1) + Λ'`. -/
theorem fs_amort {S : PState (Fin m)} {F : Forests} (hR : Rep G K S F) (ev : Event (Fin m)) :
    evCost G K F ev + PhiK (n := n) (K := K) (fstep G K F ev) + LamK (n := n) (K := K) F ≤
      PhiK (n := n) (K := K) F + 2 * K * (Model.Programs.UFPC.G n + 1) + LamK (n := n) (K := K) (fstep G K F ev) := by
  have hlK : lastT G K F ev ≤ K := by
    cases ev with
    | tree e => exact le_rfl
    | occ e => exact min_le_right _ _
  -- pointwise over partitions
  have hpt : ∀ i ∈ range K,
      (if i < lastT G K F ev then Model.Programs.UFPC.opCost n (F i) (uop G (edgeOf ev)) else 0) +
        Model.Programs.UFPC.Phi n (fstep G K F ev i).1 (fstep G K F ev i).2 + Model.Programs.UFPC.Lam n (F i).1 (F i).2 ≤
      Model.Programs.UFPC.Phi n (F i).1 (F i).2 + 2 * (Model.Programs.UFPC.G n + 1) + Model.Programs.UFPC.Lam n (fstep G K F ev i).1 (fstep G K F ev i).2 := by
    intro i hi
    rw [mem_range] at hi
    obtain ⟨⟨D, I⟩, -⟩ := hR i hi
    by_cases hl : i < lastT G K F ev
    · simp only [fstep, hl, ↓reduceIte]
      have hop : Model.Programs.UFPC.OpOK n (uop G (edgeOf ev)) := ⟨(G.ends _).1.2, (G.ends _).2.2⟩
      have h := (Model.Programs.UFPC.step_spec I hop).2.1
      have h2 : Model.Programs.UFPC.nF [uop G (edgeOf ev)] = 2 := rfl
      simp only [Prod.mk.eta, h2] at h
      omega
    · simp only [fstep, hl, ↓reduceIte]; omega
  have hsum := sum_le_sum hpt
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hsum
  have hc : ∑ i ∈ range K, (if i < lastT G K F ev then Model.Programs.UFPC.opCost n (F i) (uop G (edgeOf ev)) else 0) =
      evCost G K F ev := by
    unfold evCost
    rw [← sum_range_add_sum_Ico _ hlK]
    have h1 : ∑ i ∈ Ico (lastT G K F ev) K,
        (if i < lastT G K F ev then Model.Programs.UFPC.opCost n (F i) (uop G (edgeOf ev)) else 0) = 0 :=
      sum_eq_zero fun i hi => by rw [mem_Ico] at hi; simp [show ¬ i < lastT G K F ev by omega]
    rw [h1, add_zero]
    exact sum_congr rfl fun i hi => by rw [mem_range] at hi; simp [hi]
  rw [hc] at hsum
  unfold PhiK LamK
  nlinarith

/-- **Amortised cost of an event list.** -/
theorem runFs_amort (evs : List (Event (Fin m))) :
    ∀ (S : PState (Fin m)) (F : Forests), Rep G K S F →
      costFs G K F evs + PhiK (n := n) (K := K) (runFs G K F evs) + LamK (n := n) (K := K) F ≤
        PhiK (n := n) (K := K) F + 2 * K * (Model.Programs.UFPC.G n + 1) * evs.length + LamK (n := n) (K := K) (runFs G K F evs) := by
  induction evs with
  | nil =>
    intro S F _
    simp only [costFs, runFs, List.foldl_nil, List.length_nil, mul_zero, add_zero, zero_add]
    exact le_rfl
  | cons ev evs ih =>
    intro S F h
    have h1 := fs_amort h ev
    have h2 := ih _ _ (rep_fstep h ev)
    simp only [costFs, runFs, List.foldl_cons, List.length_cons] at h2 ⊢
    nlinarith

/-- The singleton forests. -/
def initFs : Forests := fun _ => Model.Programs.UFPC.init

lemma rep_init : Rep G K PState.empty (initFs : Forests) := by
  intro i _
  refine ⟨⟨_, Model.Programs.UFPC.inv_single Model.Programs.UFPC.single_init⟩, fun x y => ?_⟩
  simp only [initFs, joinedAt, PState.empty, Finset.empty_union]
  rw [Model.Programs.UFPC.rt_of_root x.2 rfl, Model.Programs.UFPC.rt_of_root y.2 rfl]
  constructor
  · intro h; rw [Fin.ext h]; exact joined_refl G _ _
  · intro h
    rw [(Model.Programs.joined_empty' (G := G)).1 h]

/-- **Total cost**: from the singleton forests, all finds of an event list of length `q` cost
`≤ 2K(q + n)(Model.Programs.UFPC.G n + 1)` parent-pointer steps. -/
theorem runFs_cost (evs : List (Event (Fin m))) :
    Rep G K (runEvents G K PState.empty evs) (runFs G K initFs evs) ∧
      costFs G K initFs evs ≤ 2 * K * (evs.length + n) * (Model.Programs.UFPC.G n + 1) := by
  refine ⟨rep_runFs evs _ _ rep_init, ?_⟩
  have h := runFs_amort evs _ _ (rep_init (G := G) (n := n) (K := K))
  have h0 : PhiK (n := n) (K := K) (initFs : Forests) = 0 := by
    unfold PhiK; exact sum_eq_zero fun i _ => Model.Programs.UFPC.Phi_single Model.Programs.UFPC.single_init
  have h0' : LamK (n := n) (K := K) (initFs : Forests) = 0 := by
    unfold LamK; exact sum_eq_zero fun i _ => Model.Programs.UFPC.Lam_single Model.Programs.UFPC.single_init
  have hL : LamK (n := n) (K := K) (runFs G K initFs evs) ≤ K * (2 * n * (Model.Programs.UFPC.G n + 1)) := by
    have hR := rep_runFs evs _ _ (rep_init (G := G) (n := n) (K := K))
    unfold LamK
    calc ∑ i ∈ range K, Model.Programs.UFPC.Lam n (runFs G K initFs evs i).1 (runFs G K initFs evs i).2
        ≤ ∑ i ∈ range K, 2 * n * (Model.Programs.UFPC.G n + 1) := sum_le_sum fun i hi => by
          obtain ⟨⟨D, I⟩, -⟩ := hR i (mem_range.1 hi)
          exact Model.Programs.UFPC.Lam_le I
      _ = K * (2 * n * (Model.Programs.UFPC.G n + 1)) := by simp
  rw [h0, h0'] at h
  have : 2 * K * (evs.length + n) * (Model.Programs.UFPC.G n + 1) =
      2 * K * (Model.Programs.UFPC.G n + 1) * evs.length + K * (2 * n * (Model.Programs.UFPC.G n + 1)) := by ring
  omega

end ExactMinCut.Section09.ProcessPC

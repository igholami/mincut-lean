import Mathlib
import ExactMinCut.Section08.RoundedPostRun
import ExactMinCut.Section10.LevelContract

/-!
# The contraction stage of the rounded call: from the forest flags to the quotient graph

Paper reference: §10.1 (the recursive call runs on `G / F`, the graph obtained by contracting the
components of the selected forest `F`).

The rounded call (`RoundedPostRun.selProgF`) leaves the selected forest `F` as edge flags
`OUT + e = [e ∈ F]`, with the edge array of `G` intact. The contraction program
`LevelContract.contractProg` needs root labels at `Lab + v` whose equality is connectivity by `F`.
This file builds them and composes the contraction:

`contrStage = gatherProg ; setUF ; initProgUF ; runProgUF ; (r60 := 0) ; rootsProg ; contractProg`

* `gatherProg`: one pass over the flags writes the flagged edges, in increasing order, as
  initial-tree events `(0, e)` at `Ev + 2c` (`UnionFind.EvIn` format); `gather_triple`.
* `runEvents_trees`: running only initial-tree events from the empty state gives the tree part
  `F` and no accepted edges, so the union–find of partition `0` represents `G.Joined F`.
* `initProgUF ; runProgUF` (`UnionFind.runAllUF_triple`, `K = 1`), `rootsProg` (`i = 0`,
  `LevelProgram.rootsProg_triple`) and `contractProg` (`LevelContract.contract_triple`).

**`contrStage_run`**: from the flags of `F` and the edge array, the stage halts with
`LevelOut G F Nl Q`: onto labels `π` at `Nl + x` whose fibres are exactly the components of `F`,
and the edge array of `G.quotient π` at `Q` (by `LevelContract.quotient_equiv`, the graph
`G / CQ(F)` up to vertex renaming). Cost `≤ contrCost n m = 128 m + 108 n + m (evCostU n 1 + 26)
+ n (14 ⌊log₂ n⌋ + 34) + 191`, i.e. `O(m log n)`, the logarithm coming from the
union–find without path compression.
-/

namespace ExactMinCut.Section08.RoundedWire

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08
  ExactMinCut.Section08.UnionFind ExactMinCut.Section08.RunProgram
  ExactMinCut.Section09.CountSamplerProgram Finset

noncomputable section

/-! ### Initial-tree events only -/

/-- Running only initial-tree events adds their edges to the tree part. -/
lemma runEvents_trees {V E : Type*} [DecidableEq E] (G : Multigraph V E) (K : ℕ) :
    ∀ (l : List E) (st : PState E),
      runEvents G K st (l.map Event.tree) = ⟨st.tree ∪ l.toFinset, st.acc⟩
  | [], st => by cases st; simp [runEvents]
  | a :: l, st => by
    have := runEvents_trees G K l ⟨insert a st.tree, st.acc⟩
    simp only [runEvents, List.map_cons, List.foldl_cons] at this ⊢
    rw [show step G K st (Event.tree a) = ⟨insert a st.tree, st.acc⟩ from rfl, this]
    simp [Finset.insert_union, Finset.union_insert]

/-! ### The gathered edge list -/

/-- The flagged edges among the first `j`, in increasing order. -/
def eL {m : ℕ} (M0 : ℕ → ℕ) (OUT : ℕ) : ℕ → List (Fin m)
  | 0 => []
  | j + 1 => if h : j < m ∧ M0 (OUT + j) ≠ 0 then eL M0 OUT j ++ [⟨j, h.1⟩] else eL M0 OUT j

lemma eL_length_le {m : ℕ} (M0 : ℕ → ℕ) (OUT : ℕ) : ∀ j, (eL (m := m) M0 OUT j).length ≤ j
  | 0 => by simp [eL]
  | j + 1 => by
    have := eL_length_le (m := m) M0 OUT j
    simp only [eL]; split_ifs <;> simp <;> omega

lemma mem_eL {m : ℕ} (M0 : ℕ → ℕ) (OUT : ℕ) :
    ∀ j (e : Fin m), e ∈ eL M0 OUT j ↔ (e : ℕ) < j ∧ M0 (OUT + e) ≠ 0
  | 0, e => by simp [eL]
  | j + 1, e => by
    have ih := mem_eL M0 OUT j e
    simp only [eL]
    split_ifs with h
    · rw [List.mem_append, ih, List.mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨by simp, h.2⟩
      · rintro ⟨h1, h2⟩
        by_cases hej : (e : ℕ) = j
        · right; exact Fin.ext hej
        · left; exact ⟨by omega, h2⟩
    · rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hj
        have hej : (e : ℕ) = j := by omega
        exact h ⟨hej ▸ e.2, hej ▸ h2⟩

/-- Appending one initial-tree event keeps the encoding of the earlier ones. -/
lemma evIn_snoc {m Ev : ℕ} {l : List (Fin m)} {M : ℕ → ℕ}
    (h : EvIn Ev (l.map Event.tree) M) (e : Fin m) :
    EvIn Ev ((l ++ [e]).map Event.tree)
      (Function.update (Function.update M (Ev + 2 * l.length) 0) (Ev + 2 * l.length + 1) e) := by
  intro i hi
  simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_map,
    List.length_cons, List.length_nil] at hi
  rcases Nat.lt_or_ge i l.length with hil | hil
  · have hil' : i < (l.map Event.tree).length := by simpa using hil
    obtain ⟨h1, h2⟩ := h i hil'
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.getElem_append_left hil']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ⟨h1, h2⟩
  · have hi' : i = l.length := by omega
    subst hi'
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.getElem_append_right (by simp)]
    simp [kindOf, edgeOf]

/-! ### The gather program -/

/-- `Ev + 2c` (`c` in register `201`). -/
def gAddr (Ev : ℕ) : Expr := .bin .add (.const Ev) (.bin .mul (.const 2) (.reg 201))

/-- One flag: if set, write the event `(0, j)` at `Ev + 2c` and increment `c`; then `j := j + 1`. -/
def gBody (OUT Ev : ℕ) : Stmt :=
  .seq (.cond (.load (.bin .add (.const OUT) (.reg 200)))
      (.seq (.store (gAddr Ev) (.const 0))
        (.seq (.store (.bin .add (gAddr Ev) (.const 1)) (.reg 200))
          (.assign 201 (.bin .add (.reg 201) (.const 1)))))
      .nop)
    (.assign 200 (.bin .add (.reg 200) (.const 1)))

/-- **The gather pass** over the `m` flags at `OUT`. -/
def gatherProg (m OUT Ev : ℕ) : Stmt :=
  .seq (.assign 200 (.const 0)) (.seq (.assign 201 (.const 0)) (.seq (.assign 202 (.const m))
    (.loop (.bin .lt (.reg 200) (.reg 202)) (gBody OUT Ev))))

/-- Loop invariant of the gather pass after `j` flags. -/
def GI (m OUT Ev : ℕ) (M0 : ℕ → ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 200 = j ∧ st.regs 202 = m ∧ st.regs 201 = (eL (m := m) M0 OUT j).length ∧
    (∀ a, (a < Ev ∨ Ev + 2 * m ≤ a) → st.mem a = M0 a) ∧
    EvIn Ev ((eL (m := m) M0 OUT j).map Event.tree) st.mem

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem gBody_triple {m OUT Ev : ℕ} {M0 : ℕ → ℕ} (hOE : OUT + m ≤ Ev)
    (hW : Ev + 2 * m + 2 < 2 ^ w) (j : ℕ) (hj : j < m) :
    Triple w p ω (GI m OUT Ev M0 j) (gBody OUT Ev)
      (fun o st => o = .normal ∧ GI m OUT Ev M0 (j + 1) st) 40 := by
  intro st hst
  obtain ⟨h200, h202, h201, hfr, hev⟩ := hst
  have hflag : st.mem (OUT + j) = M0 (OUT + j) := hfr _ (Or.inl (by omega))
  set c := (eL (m := m) M0 OUT j).length with hcdef
  have hc : c ≤ j := eL_length_le M0 OUT j
  have hOw : OUT < 2 ^ w := by omega
  have hOjw : OUT + j < 2 ^ w := by omega
  have hEw : Ev < 2 ^ w := by omega
  have h2w : 2 < 2 ^ w := by omega
  have h2c : 2 * c < 2 ^ w := by omega
  have hE2c : Ev + 2 * c < 2 ^ w := by omega
  have hE2c1 : Ev + 2 * c + 1 < 2 ^ w := by omega
  have hj1 : j + 1 < 2 ^ w := by omega
  have hc1 : c + 1 < 2 ^ w := by omega
  have h1w : 1 < 2 ^ w := by omega
  by_cases hz : M0 (OUT + j) = 0
  · have t := CCLin.T_seq (w := w) (p := p) (ω := ω)
      (CCLin.T_condF (s := .seq (.store (gAddr Ev) (.const 0))
          (.seq (.store (.bin .add (gAddr Ev) (.const 1)) (.reg 200))
            (.assign 201 (.bin .add (.reg 201) (.const 1)))))
        (e := .load (.bin .add (.const OUT) (.reg 200)))
        (st := st) (by simp [Expr.eval, BinOp.eval, h200, hflag, hz, hOw, hOjw]) CCLin.T_nop)
      (CCLin.T_assign (st := st) (r := 200) (e := .bin .add (.reg 200) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, h200, hj1, h1w]))
    obtain ⟨k, o, st', c', he, ⟨rfl, rfl⟩, hc'⟩ := t st rfl
    refine ⟨k, _, _, c', he, ⟨rfl, ?_⟩, by simp [Expr.size] at hc'; omega⟩
    have heL : eL (m := m) M0 OUT (j + 1) = eL M0 OUT j := by
      simp only [eL]; split_ifs with h
      · exact absurd hz h.2
      · rfl
    refine ⟨by simp, by simp [h202], by rw [heL]; simp [h201, hcdef], fun a ha => hfr a ha, ?_⟩
    rw [heL]; exact hev
  · set s1 : State := { st with mem := Function.update st.mem (Ev + 2 * c) 0, touched := st.touch (Ev + 2 * c) }
    set s2 : State := { s1 with mem := Function.update s1.mem (Ev + 2 * c + 1) j, touched := s1.touch (Ev + 2 * c + 1) }
    set s3 : State := { s2 with regs := Function.update s2.regs 201 (c + 1) }
    have t1 : Triple w p ω (· = st) (.store (gAddr Ev) (.const 0))
        (fun o x => o = .normal ∧ x = s1) _ :=
      CCLin.T_store (by simp [gAddr, Expr.eval, BinOp.eval, h201, hEw, h2w, h2c, hE2c])
        (by simp [Expr.eval])
    have t2 : Triple w p ω (· = s1) (.store (.bin .add (gAddr Ev) (.const 1)) (.reg 200))
        (fun o x => o = .normal ∧ x = s2) _ :=
      CCLin.T_store (by simp [s1, gAddr, Expr.eval, BinOp.eval, h201, hEw, h2w, h2c, hE2c,
        hE2c1, h1w]) (by simp [s1, Expr.eval, h200])
    have t3 : Triple w p ω (· = s2) (.assign 201 (.bin .add (.reg 201) (.const 1)))
        (fun o x => o = .normal ∧ x = s3) _ :=
      CCLin.T_assign (by simp [s2, s1, Expr.eval, BinOp.eval, h201, hc1, h1w])
    have t := CCLin.T_seq (w := w) (p := p) (ω := ω)
      (CCLin.T_condT (t := .nop) (st := st) (v := M0 (OUT + j))
        (e := .load (.bin .add (.const OUT) (.reg 200)))
        (by simp [Expr.eval, BinOp.eval, h200, hflag, hOw, hOjw]) hz
        (CCLin.T_seq t1 (CCLin.T_seq t2 t3)))
      (CCLin.T_assign (st := s3) (r := 200) (e := .bin .add (.reg 200) (.const 1)) (v := j + 1)
        (by simp [s3, s2, s1, Expr.eval, BinOp.eval, h200, hj1, h1w]))
    obtain ⟨k, o, st', c', he, ⟨rfl, rfl⟩, hc'⟩ := t st rfl
    refine ⟨k, _, _, c', he, ⟨rfl, ?_⟩, by simp [Expr.size, gAddr] at hc'; omega⟩
    have heL : eL (m := m) M0 OUT (j + 1) = eL M0 OUT j ++ [⟨j, hj⟩] := by
      simp only [eL]; split_ifs with h
      · rfl
      · exact absurd ⟨hj, hz⟩ h
    refine ⟨by simp [s3], by simp [s3, s2, s1, h202], by simp [s3, heL, ← hcdef], fun a ha => ?_, ?_⟩
    · simp only [s3, s2, s1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hfr a ha
    · rw [heL]
      exact evIn_snoc hev ⟨j, hj⟩

/-- **The gather pass.** From any state, `gatherProg` halts with the flagged edges `eL M0 OUT m`
(increasing order) encoded as initial-tree events at `Ev + 2c`, their number in register `201`,
and the memory outside `[Ev, Ev + 2m)` unchanged; cost `≤ 44 m + 15`. -/
theorem gather_triple {m OUT Ev : ℕ} (hOE : OUT + m ≤ Ev) (hW : Ev + 2 * m + 2 < 2 ^ w)
    (st0 : State) :
    Triple w p ω (· = st0) (gatherProg m OUT Ev)
      (fun o st => o = .normal ∧ GI m OUT Ev st0.mem m st) (m * 44 + 15) := by
  have h1w : 1 < 2 ^ w := by omega
  have hmw : m < 2 ^ w := by omega
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := GI m OUT Ev st0.mem) (r := 200)
    (rb := 202) (N := m) (b := 40) (body := gBody OUT Ev) h1w (fun j st h => ⟨h.1, h.2.1⟩)
    (fun j hj => gBody_triple hOE hW j hj)
  set a1 : State := { st0 with regs := Function.update st0.regs 200 0 }
  set a2 : State := { a1 with regs := Function.update a1.regs 201 0 }
  set a3 : State := { a2 with regs := Function.update a2.regs 202 m }
  have hA : GI m OUT Ev st0.mem 0 a3 :=
    ⟨by simp [a3, a2, a1], by simp [a3], by simp [a3, a2, eL], fun a _ => rfl,
      fun i hi => by simp [eL] at hi⟩
  have t := CCLin.T_seq (CCLin.T_assign (st := st0) (r := 200) (e := .const 0) (v := 0)
    (by simp [Expr.eval]))
    (CCLin.T_seq (CCLin.T_assign (st := a1) (r := 201) (e := .const 0) (v := 0)
      (by simp [Expr.eval]))
      (CCLin.T_seq (CCLin.T_assign (st := a2) (r := 202) (e := .const m) (v := m)
        (by simp [Expr.eval, hmw]))
        (triple_conseq hl (fun x hx => hx ▸ hA) (fun o x h => h) le_rfl)))
  exact triple_cost_mono t (by simp [Expr.size]; omega)

/-! ### Connectivity of the gathered forest -/

lemma eL_toFinset {m OUT : ℕ} {M0 : ℕ → ℕ} {F : Finset (Fin m)}
    (hF : ∀ e : Fin m, M0 (OUT + e) = RecoverSort.ind (e ∈ F)) :
    (eL (m := m) M0 OUT m).toFinset = F := by
  ext e
  rw [List.mem_toFinset, mem_eL, hF]
  simp [RecoverSort.ind, e.2]

/-- The union–find of the gathered events represents connectivity by `F`. -/
lemma joinedAt_trees {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) {OUT : ℕ} {M0 : ℕ → ℕ}
    {F : Finset (Fin m)} (hF : ∀ e : Fin m, M0 (OUT + e) = RecoverSort.ind (e ∈ F)) (x y : Fin n) :
    joinedAt G (runEvents G 1 (PState.empty : PState (Fin m))
      ((eL (m := m) M0 OUT m).map Event.tree)) 0 x y ↔ G.Joined F x y := by
  rw [runEvents_trees, eL_toFinset hF]
  simp [joinedAt, PState.empty]

/-! ### The whole contraction stage -/

/-- The union–find parameter registers (`K = 1`, the event count from register `201`). -/
def setUF (n m P Z A T Ev : ℕ) : Stmt :=
  .seq (.assign 0 (.const n)) (.seq (.assign 1 (.const m)) (.seq (.assign 9 (.const Z))
    (.seq (.assign 10 (.const P)) (.seq (.assign 11 (.const 1)) (.seq (.assign 12 (.const A))
      (.seq (.assign 13 (.const T)) (.seq (.assign 20 (.reg 201)) (.assign 21 (.const Ev)))))))))

lemma setUF_run {n m P Z A T Ev : ℕ} (hn : n < 2 ^ w) (hm : m < 2 ^ w) (hP : P < 2 ^ w)
    (hZ : Z < 2 ^ w) (hA : A < 2 ^ w) (hT : T < 2 ^ w) (hEv : Ev < 2 ^ w) (h1 : 1 < 2 ^ w)
    (st : State) :
    ∃ st' c, Run w p (setUF n m P Z A T Ev) st ω st' c ∧ st'.mem = st.mem ∧
      RunRegsU n m 1 P Z A T (st.regs 201) Ev st'.regs ∧ c ≤ 30 := by
  refine ⟨_, _, (Run.assign (r := 0) (e := .const n) (v := n) (by simp [Expr.eval, hn])).seq
    ((Run.assign (r := 1) (e := .const m) (v := m) (by simp [Expr.eval, hm])).seq
    ((Run.assign (r := 9) (e := .const Z) (v := Z) (by simp [Expr.eval, hZ])).seq
    ((Run.assign (r := 10) (e := .const P) (v := P) (by simp [Expr.eval, hP])).seq
    ((Run.assign (r := 11) (e := .const 1) (v := 1) (by simp [Expr.eval, h1])).seq
    ((Run.assign (r := 12) (e := .const A) (v := A) (by simp [Expr.eval, hA])).seq
    ((Run.assign (r := 13) (e := .const T) (v := T) (by simp [Expr.eval, hT])).seq
    ((Run.assign (r := 20) (e := .reg 201) (v := st.regs 201)
      (by simp [Expr.eval, Function.update])).seq
    (Run.assign (r := 21) (e := .const Ev) (v := Ev) (by simp [Expr.eval, hEv]))))))))), rfl,
    ?_, by simp [Expr.size]⟩
  simp [RunRegsU, Function.update]

/-- **The contraction stage**: gather the flagged edges, build the union–find of `F`, write the
root labels, normalise and contract. -/
def contrStage (n m OUT Ev P Z A T Lab Mp Nl Q : ℕ) : Stmt :=
  .seq (gatherProg m OUT Ev) (.seq (setUF n m P Z A T Ev)
    (.seq (.seq initProgUF runProgUF) (.seq (.assign 60 (.const 0))
      (.seq (Section10.LevelProgram.rootsProg n P Lab)
        (Section10.LevelContract.contractProg n m Lab Mp Nl Q)))))

/-- The cost bound of the contraction stage. -/
def contrCost (n m : ℕ) : ℕ :=
  (m * 44 + 15) + 30 + (m * 12 + m * 12 + n * 28 + m * (evCostU n 1 + 26) + 71) + 2 +
    (n * (14 * Nat.log 2 n + 34) + 28) + (n * 16 + n * 64 + m * 44 + 40) + 5

/-- The layout of the contraction stage: edge array, flags, events, then the union–find blocks
(`K = 1`), the labels and the contraction arrays. -/
structure WLay (w n m OUT Ev P Z A T Lab Mp Nl Q : ℕ) : Prop where
  hmO : 2 * m ≤ OUT
  hOE : OUT + m ≤ Ev
  hEvT : Ev + 2 * m ≤ T
  hU : LayoutU w n m 1 P Z A T
  hPL : P + n ≤ Lab
  hC : Section10.LevelContract.CLay w n m Lab Mp Nl Q
  hw : 2 < 2 ^ w

set_option maxHeartbeats 1600000 in
/-- **The contraction stage, run.** From a state with the edge array of `G` and the flags
`OUT + e = [e ∈ F]`, `contrStage` halts (deterministically, no coin flips are read) with
`LevelOut G F Nl Q`: onto labels at `Nl + x` whose fibres are the components of `F`, and the edge
array of `G.quotient π` at `Q`. Cost `≤ contrCost n m = O(m log n)`. -/
theorem contrStage_run {n m OUT Ev P Z A T Lab Mp Nl Q : ℕ} (G : Multigraph (Fin n) (Fin m))
    (F : Finset (Fin m)) (hL : WLay w n m OUT Ev P Z A T Lab Mp Nl Q) {st0 : State}
    (hE : EdgesIn G st0.mem) (hF : ∀ e : Fin m, st0.mem (OUT + e) = RecoverSort.ind (e ∈ F)) :
    ∃ st' c, Run w p (contrStage n m OUT Ev P Z A T Lab Mp Nl Q) st0 ω st' c ∧
      Section10.LevelContract.LevelOut G F Nl Q st' ∧ c ≤ contrCost n m := by
  obtain ⟨hmO, hOE, hEvT, hU, hPL, hC, hw⟩ := hL
  have hU' := hU
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hU'
  have hCW := hC.hW; have hCE := hC.hE; have hCL := hC.hL; have hCM := hC.hM; have hCN := hC.hN
  have hw1 : 1 < 2 ^ w := by omega
  have hW : Ev + 2 * m + 2 < 2 ^ w := by omega
  -- 1. gather
  obtain ⟨k1, o1, st1, c1, he1, ⟨rfl, h200, h202, h201, hfr, hev⟩, hc1⟩ :=
    gather_triple (p := p) (ω := ω) hOE hW st0 st0 rfl
  set M0 := st0.mem
  set evs := (eL (m := m) M0 OUT m).map Event.tree with hevs
  have hlen : evs.length ≤ m := by rw [hevs, List.length_map]; exact eL_length_le M0 OUT m
  have hE1 : EdgesIn G st1.mem := fun j => by
    rw [hfr _ (Or.inl (by have := j.2; omega)), hfr _ (Or.inl (by have := j.2; omega))]
    exact hE j
  -- 2. registers
  obtain ⟨st2, c2, r2, hm2, hreg2, hc2⟩ := setUF_run (p := p) (ω := ω) (n := n) (m := m) (P := P)
    (Z := Z) (A := A) (T := T) (Ev := Ev) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hw1 st1
  rw [h201] at hreg2
  -- 3. union–find of the gathered events
  have hRL : RunLayoutU w n m 1 P Z A T evs.length Ev := ⟨hU, by omega, by omega⟩
  obtain ⟨k3, o3, st3, c3, he3, ⟨rfl, henc⟩, hc3⟩ :=
    runAllUF_triple (p := p) (ω := ω) G (K := 1) (P := P) (Z := Z) (A := A) (T := T) (Ev := Ev)
      evs st2 hw hRL (by simpa [hevs] using hreg2) (by rw [hm2]; exact hE1)
      (by rw [hm2]; exact hev) st2 rfl
  obtain ⟨hE3, hUF, -, -⟩ := henc
  obtain ⟨dd, hI, hiff⟩ := hUF 0 (by norm_num)
  -- 4. r60 := 0
  have r4 := Run.assign (w := w) (p := p) (ω := ω) (r := 60) (e := .const 0) (v := 0) (st := st3)
    (by simp [Expr.eval])
  set st4 : State := { st3 with regs := Function.update st3.regs 60 0 }
  -- 5. root labels
  obtain ⟨k5, o5, st5, c5, he5, ⟨rfl, hlow5, hlab5⟩, hc5⟩ :=
    Section10.LevelProgram.rootsProg_triple (p := p) (ω := ω) (n := n) (P := P) (Lab := Lab)
      (i := 0) (st0 := st4) hw1 (by simp [st4]) hI (by omega) (by omega) st4 rfl
  have hE5 : EdgesIn G st5.mem := fun j => by
    rw [hlow5 _ (by have := j.2; omega), hlow5 _ (by have := j.2; omega)]; exact hE3 j
  have hroot : ∀ x : Fin n, st5.mem (Lab + x) = rt (pf st3.mem (P + 0 * n)) dd x :=
    fun x => hlab5 x x.2
  -- 6. contraction
  obtain ⟨k6, o6, st6, c6, he6, ⟨rfl, cc, π, h81, hNl, hsurj, hfib, -, hout⟩, hc6⟩ :=
    Section10.LevelContract.contract_triple (p := p) (ω := ω) G hC hE5
      (fun v hv => by rw [hlab5 v hv]; exact rt_lt hI.toShape hv) st5 rfl
  have hrun : Run w p (contrStage n m OUT Ev P Z A T Lab Mp Nl Q) st0 ω st6
      (c1 + (c2 + (c3 + (2 + (c5 + c6 + 1) + 1) + 1) + 1) + 1) := by
    unfold contrStage
    exact Run.seq ⟨k1, he1⟩ (Run.seq r2 (Run.seq ⟨k3, he3⟩ (Run.seq r4
      (Run.seq ⟨k5, he5⟩ ⟨k6, he6⟩))))
  refine ⟨st6, _, hrun, ?_, ?_⟩
  · refine ⟨cc, π, h81, hNl, hsurj, fun x y => ?_, hout⟩
    rw [hfib, hroot, hroot, hiff, hevs, joinedAt_trees G hF]
  · have hq : evs.length * (evCostU n 1 + 26) ≤ m * (evCostU n 1 + 26) :=
      Nat.mul_le_mul_right _ hlen
    simp only [contrCost] at hc1 hc3 hc5 hc6 ⊢
    omega

end

end ExactMinCut.Section08.RoundedWire

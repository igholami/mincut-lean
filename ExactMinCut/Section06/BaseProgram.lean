import Mathlib
import ExactMinCut.Section06.ForestProgram
import ExactMinCut.Section08.UnionFind
import ExactMinCut.Section09.ProcessProgram

/-!
# The forest process of §6.3 on the machine: choices inserted into union–find forests

Paper reference: §6.3: "make exactly `(n−1)L` fresh independent choices", each inserted into the
first forest whose endpoints are disconnected. `Section06/ForestProgram.lean` makes the choices on
the machine and records them; it proves the recorded sequence has exactly the law of `t` independent
certificate choices, but leaves the insertion as a mathematical fold (`runChoices`). This file
performs the insertion on the machine with the verified union–find event programs of
`Section08/UnionFind.lean`, and transfers the law to the machine's final memory.

**The program** `baseProg = procProg; restProg`, `restProg = convProg; setL …; initProgUF;
runProgUF`:
* `procProg` (`ForestProgram`): the `t` certificate choices, recorded as words at `OUT + i`
  (`0` = dummy, `j + 1` = the `j`-th pair in the order `eqE`).
* `convProg`: one pass over the recorded words writing, for each real choice, an ordinary
  occurrence event `(1, e)` into the event list at `Ev` (dummies are skipped); the pair's edge index
  is read from a table `PT + j` holding `eqE j` (`Tab`). `conv_loop`, `conv_run`.
* `setL` loads the union–find parameter registers; `initProgUF; runProgUF` (`runAllUF_triple`)
  initialise `K` empty union–find partitions and run the event list.

**Results.**
* `runChoices_eq_runEvents`: folding the choices with `choose` (§6.3) is running the converted
  occurrence list with `step` (the process of `Section08`).
* `rest_run`: from any memory holding the edge array and the table, `restProg` halts in a memory
  encoding (`EncU`) the state obtained by inserting the recorded choices.
* `base_refines`: `baseProg` refines the reader "`t` independent certificate choices, inserted",
  with the output read off the final memory by `decF` (tree flags and the `K` forest-flag blocks).
* **`base_law`**: the decoded final memory has **exactly** the law `(lawAt G K (certPMF …) t).map
  (proj K)` of the §6.3 process (no error term: `law_exact`).
* **`base_law_state`**: for every state `s` with no accepted edge at an index `≥ K` (every reachable
  state), the machine ends in a memory decoding to `s` with probability exactly
  `lawAt G K (certPMF …) t s`.
* Supporting: `runChoices_shape` (insertion only touches indices `< K` and not the tree),
  `decF_of_encU`, `pstate_eq_of_proj`, `lawAt_map_proj`, `above_procProg` (a syntactic frame:
  `procProg` writes no word memory below `OUT`).

**Not covered here.** The bridge from `MAOrder.lean`'s `lo` output to the real-memory layout that
`procProg` reads (`loF` at `LO + k` in the order `eqE`), the uniform prefix index and the
proportional representatives of `Section06.full`, and the scale selection: the scale `U` is given.
The table `Tab` stands for `Fintype.equivFin (Fin m)`, which is not provably the identity, so the
order of the pairs is an input (as the slot-edge table of `EventGenProgram`).
-/

namespace ExactMinCut.Section06.BaseProgram

open MeasureTheory ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section05
  ExactMinCut.Section08
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section06.ForestProgram
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The recorded words as occurrence events -/

section Pure

variable {n m : ℕ}

/-- The recorded words `M (OUT), …, M (OUT + i − 1)`. -/
def rawWords (OUT : ℕ) (M : ℕ → ℕ) (i : ℕ) : List ℕ := (List.range i).map fun k => M (OUT + k)

lemma rawWords_succ (OUT : ℕ) (M : ℕ → ℕ) (i : ℕ) :
    rawWords OUT M (i + 1) = rawWords OUT M i ++ [M (OUT + i)] := by
  simp [rawWords, List.range_succ]

lemma length_rawWords (OUT : ℕ) (M : ℕ → ℕ) (i : ℕ) : (rawWords OUT M i).length = i := by
  simp [rawWords]

/-- A recorded word as an ordinary occurrence (nothing for the dummy or an out-of-range word). -/
def wordEv (m x : ℕ) : Option (Event (Fin m)) := (toE (E := Fin m) (dec x)).map Event.occ

/-- The occurrences of a list of recorded words. -/
def convEvs (m : ℕ) (l : List ℕ) : List (Event (Fin m)) := l.filterMap (wordEv m)

lemma length_convEvs_le (OUT : ℕ) (M : ℕ → ℕ) (i : ℕ) :
    (convEvs m (rawWords OUT M i)).length ≤ i :=
  (List.length_filterMap_le _ _).trans (by simp [rawWords])

lemma wordEv_of_valid {x : ℕ} (h0 : 0 < x) (hx : x ≤ m) :
    wordEv m x = some (.occ (eqE (Fin m) ⟨x - 1, by simp; omega⟩)) := by
  have hx0 : x ≠ 0 := by omega
  simp [wordEv, dec, toE, hx0]
  omega

lemma wordEv_of_invalid {x : ℕ} (h : ¬ (0 < x ∧ x ≤ m)) : wordEv m x = none := by
  by_cases hx0 : x = 0
  · simp [wordEv, dec, hx0, toE]
  · simp [wordEv, dec, hx0, toE]
    omega

variable [Nonempty (Fin n)] (G : Graph.Multigraph (Fin n) (Fin m)) (K : ℕ)

/-- **Folding the choices is running the occurrence list.** -/
lemma runChoices_eq_runEvents (l : List ℕ) : ∀ st : PState (Fin m),
    runChoices G K st (l.map fun x => toE (E := Fin m) (dec x)) =
      runEvents G K st (convEvs m l) := by
  induction l with
  | nil => intro st; rfl
  | cons x l ih =>
    intro st
    rcases hx : toE (E := Fin m) (dec x) with _ | e
    · have h1 : wordEv m x = none := by simp [wordEv, hx]
      have h2 : convEvs m (x :: l) = convEvs m l := by
        simp [convEvs, h1]
      rw [h2, ← ih st]
      simp [runChoices, hx, choose]
    · have h1 : wordEv m x = some (.occ e) := by simp [wordEv, hx]
      have h2 : convEvs m (x :: l) = .occ e :: convEvs m l := by
        simp [convEvs, h1]
      rw [h2]
      show _ = runEvents G K (step G K st (.occ e)) (convEvs m l)
      rw [← ih]
      simp [runChoices, hx, choose]

/-- Inserting choices leaves the initial trees and every index `≥ K` unchanged. -/
lemma runChoices_shape : ∀ (l : List (Option (Fin m))) (st : PState (Fin m)),
    (runChoices G K st l).tree = st.tree ∧
      ∀ i, K ≤ i → (runChoices G K st l).acc i = st.acc i
  | [], _ => ⟨rfl, fun _ _ => rfl⟩
  | o :: l, st => by
    obtain ⟨h1, h2⟩ := runChoices_shape l (choose G K st o)
    have hc : (choose G K st o).tree = st.tree ∧
        ∀ i, K ≤ i → (choose G K st o).acc i = st.acc i := by
      cases o with
      | none => exact ⟨rfl, fun _ _ => rfl⟩
      | some e =>
        obtain ⟨j, -, -, -, hstep⟩ := StepProgram.step_occ_spec G K st e
        simp only [choose]
        rw [hstep]
        split_ifs with hj
        · refine ⟨rfl, fun i hi => ?_⟩
          simp [Function.update_of_ne (show i ≠ j by omega)]
        · exact ⟨rfl, fun _ _ => rfl⟩
    exact ⟨h1.trans hc.1, fun i hi => (h2 i hi).trans (hc.2 i hi)⟩

end Pure

/-! ### Decoding the final memory -/

section Decode

variable {n m : ℕ}

/-- The finite part of a state: the initial trees and the first `K` forests. -/
def proj (K : ℕ) (s : PState (Fin m)) : Finset (Fin m) × (Fin K → Finset (Fin m)) :=
  (s.tree, fun i => s.acc i)

/-- The flags in memory: initial-tree flags at `T + f`, forest flags at `A + i m + f`. -/
def decF (m K A T : ℕ) (M : ℕ → ℕ) : Finset (Fin m) × (Fin K → Finset (Fin m)) :=
  (Finset.univ.filter fun f : Fin m => M (T + f) = 1,
    fun i => Finset.univ.filter fun f : Fin m => M (A + i * m + f) = 1)

/-- A memory encoding a state decodes to its finite part. -/
lemma decF_of_encU {G : Graph.Multigraph (Fin n) (Fin m)} {K P Z A T : ℕ} {s : PState (Fin m)}
    {M : ℕ → ℕ} (h : UnionFind.EncU G K P Z A T s M) : decF m K A T M = proj K s := by
  obtain ⟨-, -, hacc, htree⟩ := h
  simp only [decF, proj, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact htree f
  · funext i
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hacc i i.2 f

/-- Two states with the same finite part and no forest at an index `≥ K` are equal. -/
lemma pstate_eq_of_proj {K : ℕ} {s s' : PState (Fin m)} (hp : proj K s = proj K s')
    (h1 : ∀ i, K ≤ i → s.acc i = ∅) (h2 : ∀ i, K ≤ i → s'.acc i = ∅) : s = s' := by
  rcases s with ⟨t1, a1⟩
  rcases s' with ⟨t2, a2⟩
  simp only [proj, Prod.mk.injEq] at hp
  simp only [PState.mk.injEq]
  refine ⟨hp.1, funext fun i => ?_⟩
  by_cases hi : i < K
  · exact congrFun hp.2 ⟨i, hi⟩
  · exact (h1 i (by omega)).trans (h2 i (by omega)).symm

/-- On states with no forest at an index `≥ K`, the finite part loses nothing of the law. -/
lemma lawAt_map_proj [Nonempty (Fin n)] (G : Graph.Multigraph (Fin n) (Fin m)) (K : ℕ)
    (q : PMF (Option (Fin m))) (t : ℕ) (s : PState (Fin m)) (hK : ∀ i, K ≤ i → s.acc i = ∅) :
    (lawAt G K q t).map (proj K) (proj K s) = lawAt G K q t s := by
  classical
  rw [PMF.map_apply, tsum_eq_single s]
  · simp
  · intro b hb
    by_cases hp : proj K s = proj K b
    · rw [ite_eq_left hp]
      by_contra hne
      have hmem : b ∈ (lawAt G K q t).support := (PMF.mem_support_iff _ _).2 hne
      rw [← lawFrom_empty G K q t, ← iid_map_run G K q t PState.empty,
        PMF.mem_support_map_iff] at hmem
      obtain ⟨l, -, rfl⟩ := hmem
      refine hb (pstate_eq_of_proj hp hK fun i hi => ?_).symm
      rw [(runChoices_shape G K l PState.empty).2 i hi]
      rfl
    · rw [ite_eq_right hp]

end Decode

/-! ### The conversion pass -/

section Conv

variable {w : ℕ} {p : Program}

/-- Write the occurrence `(1, e)` at `Ev + 2q` (`Ev, q` in registers `53, 20`), the edge index
`e` read from the table at `PT + (x − 1)` (`x` in register `51`); `q := q + 1`. -/
def occBr (PT : ℕ) : Stmt :=
  .seq (.assign 52 (.load (.bin .add (.const PT) (.bin .sub (.reg 51) (.const 1)))))
  (.seq (.store (.bin .add (.reg 53) (.bin .mul (.const 2) (.reg 20))) (.const 1))
  (.seq (.store (.bin .add (.bin .add (.reg 53) (.bin .mul (.const 2) (.reg 20))) (.const 1))
      (.reg 52))
    (.assign 20 (.bin .add (.reg 20) (.const 1)))))

/-- One recorded word: load it (register `51`), convert it if it names a pair, advance. -/
def convBody (OUT PT m : ℕ) : Stmt :=
  .seq (.assign 51 (.load (.bin .add (.const OUT) (.reg 50))))
  (.seq (.cond (.reg 51) (.cond (.bin .lt (.reg 51) (.const (m + 1))) (occBr PT) .nop) .nop)
    (.assign 50 (.bin .add (.reg 50) (.const 1))))

/-- The pass over the `t` recorded words (counter in register `50`). -/
def convLoop (OUT PT m t : ℕ) : Stmt := .loop (.bin .lt (.reg 50) (.const t)) (convBody OUT PT m)

/-- **The conversion program.** -/
def convProg (OUT PT Ev m t : ℕ) : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 20 (.const 0))
    (.seq (.assign 53 (.const Ev)) (convLoop OUT PT m t)))

/-- The pair table: `PT + j` holds the edge `eqE j`. -/
def Tab (PT m : ℕ) (M : ℕ → ℕ) : Prop :=
  ∀ j (h : j < m), M (PT + j) = ((eqE (Fin m) ⟨j, by simpa using h⟩ : Fin m) : ℕ)

/-- Invariant of the conversion pass after `i` words. -/
structure CInv (OUT Ev m : ℕ) (M0 : ℕ → ℕ) (i : ℕ) (st : State) : Prop where
  r50 : st.regs 50 = i
  r53 : st.regs 53 = Ev
  r20 : st.regs 20 = (convEvs m (rawWords OUT M0 i)).length
  low : ∀ a, a < Ev → st.mem a = M0 a
  evs : RunProgram.EvIn Ev (convEvs m (rawWords OUT M0 i)) st.mem

/-- Appending one occurrence to the stored event list. -/
lemma evIn_snoc {m Ev : ℕ} {evs : List (Event (Fin m))} {M : ℕ → ℕ}
    (h : RunProgram.EvIn Ev evs M) (e : Fin m) :
    RunProgram.EvIn Ev (evs ++ [.occ e])
      (Function.update (Function.update M (Ev + 2 * evs.length) 1)
        (Ev + 2 * evs.length + 1) e) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j evs.length with hlt | hge
  · obtain ⟨h1, h2⟩ := h j hlt
    rw [List.getElem_append_left hlt]
    refine ⟨?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h1]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h2]
  · have hj' : j = evs.length := by omega
    subst hj'
    refine ⟨?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      simp [RunProgram.kindOf]
    · rw [Function.update_self]
      simp [RunProgram.edgeOf]

/-- The occurrence branch. -/
lemma occ_run {PT Ev q x : ℕ} {st : State} {ω : ℕ → Bool} (h1 : 1 < 2 ^ w) (hc2 : 2 < 2 ^ w)
    (h51 : st.regs 51 = x) (h53 : st.regs 53 = Ev) (h20 : st.regs 20 = q) (hx : 0 < x)
    (hPx : PT + x < 2 ^ w) (hEq : Ev + 2 * q + 1 < 2 ^ w) :
    ∃ st' c, Run w p (occBr PT) st ω st' c ∧ c ≤ 30 ∧ st'.regs 20 = q + 1 ∧
      (∀ r, r ≠ 20 → r ≠ 52 → st'.regs r = st.regs r) ∧
      st'.mem = Function.update (Function.update st.mem (Ev + 2 * q) 1) (Ev + 2 * q + 1)
        (st.mem (PT + (x - 1))) := by
  set v := st.mem (PT + (x - 1)) with hv
  set a1 : State := { st with regs := Function.update st.regs 52 v } with ha1
  have q1 : Run w p (.assign 52 (.load (.bin .add (.const PT) (.bin .sub (.reg 51) (.const 1)))))
      st ω a1 7 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 52) (ω := ω) (st := st)
      (e := .load (.bin .add (.const PT) (.bin .sub (.reg 51) (.const 1)))) (v := v)
      (by simp [Expr.eval, BinOp.eval, h51, h1, show PT < 2 ^ w by omega,
            show x - 1 < 2 ^ w by omega, show PT + (x - 1) < 2 ^ w by omega, hv])
  have hq2 : 2 * q < 2 ^ w := by omega
  set a2 : State := { a1 with mem := Function.update a1.mem (Ev + 2 * q) 1,
                              touched := a1.touch (Ev + 2 * q) } with ha2
  have q2 : Run w p (.store (.bin .add (.reg 53) (.bin .mul (.const 2) (.reg 20))) (.const 1))
      a1 ω a2 7 := by
    simpa [Expr.size] using Run.store (w := w) (p := p) (ω := ω) (st := a1)
      (a := .bin .add (.reg 53) (.bin .mul (.const 2) (.reg 20))) (e := .const 1)
      (x := Ev + 2 * q) (v := 1)
      (by simp [Expr.eval, BinOp.eval, a1, h53, h20, hc2, hq2, show Ev + 2 * q < 2 ^ w by omega])
      (by simp [Expr.eval, h1])
  set a3 : State := { a2 with mem := Function.update a2.mem (Ev + 2 * q + 1) v,
                              touched := a2.touch (Ev + 2 * q + 1) } with ha3
  have q3 : Run w p (.store (.bin .add (.bin .add (.reg 53) (.bin .mul (.const 2) (.reg 20)))
      (.const 1)) (.reg 52)) a2 ω a3 9 := by
    simpa [Expr.size] using Run.store (w := w) (p := p) (ω := ω) (st := a2)
      (a := .bin .add (.bin .add (.reg 53) (.bin .mul (.const 2) (.reg 20))) (.const 1))
      (e := .reg 52) (x := Ev + 2 * q + 1) (v := v)
      (by simp [Expr.eval, BinOp.eval, a2, a1, h53, h20, hc2, hq2, h1,
            show Ev + 2 * q < 2 ^ w by omega, hEq])
      (by simp [Expr.eval, a2, a1])
  set a4 : State := { a3 with regs := Function.update a3.regs 20 (q + 1) } with ha4
  have q4 : Run w p (.assign 20 (.bin .add (.reg 20) (.const 1))) a3 ω a4 4 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 20) (ω := ω) (st := a3)
      (e := .bin .add (.reg 20) (.const 1)) (v := q + 1)
      (by simp [Expr.eval, BinOp.eval, a3, a2, a1, h20, h1, show q + 1 < 2 ^ w by omega])
  refine ⟨a4, _, Run.seq q1 (Run.seq q2 (Run.seq q3 q4)), by omega, by simp [a4], ?_, ?_⟩
  · intro r hr20 hr52
    simp [a4, a3, a2, a1, Function.update_of_ne hr20, Function.update_of_ne hr52]
  · simp [a4, a3, a2, a1]

/-- **The conversion loop.** -/
theorem conv_loop (hw : 2 ≤ w) {ω : ℕ → Bool} {OUT PT Ev m t : ℕ} {M0 : ℕ → ℕ}
    (hb : Ev + 2 * t + 2 < 2 ^ w) (hO : OUT + t ≤ Ev) (hP : PT + m ≤ Ev) (htab : Tab PT m M0) :
    ∀ (r i : ℕ) (st : State), CInv OUT Ev m M0 i st → i + r = t →
      ∃ st' c, Run w p (convLoop OUT PT m t) st ω st' c ∧ CInv OUT Ev m M0 t st' ∧
        c ≤ 60 * r + 4
  | 0, i, st, hI, hr => by
    have hit : t = i := by omega
    subst hit
    have hpos : 0 < 2 ^ w := by positivity
    have hg : (Expr.bin .lt (.reg 50) (.const t)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, hI.r50, show t < 2 ^ w by omega, hpos]
    exact ⟨st, _, Run.loop_exit hg, hI, by simp [Expr.size]⟩
  | r + 1, i, st, hI, hr => by
    have h1 : 1 < 2 ^ w := pow_pos_one (by omega)
    have hc2 : 2 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
    have hit : i < t := by omega
    have hq := length_convEvs_le (m := m) OUT M0 i
    obtain ⟨x, hx⟩ : ∃ x, M0 (OUT + i) = x := ⟨_, rfl⟩
    have hxm : st.mem (OUT + i) = x := by rw [hI.low _ (by omega), hx]
    have hg : (Expr.bin .lt (.reg 50) (.const t)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, hI.r50, hit, h1, show t < 2 ^ w by omega]
    set s1 : State := { st with regs := Function.update st.regs 51 x } with hs1
    have q1 : Run w p (.assign 51 (.load (.bin .add (.const OUT) (.reg 50)))) st ω s1 5 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 51) (ω := ω) (st := st)
        (e := .load (.bin .add (.const OUT) (.reg 50))) (v := x)
        (by simp [Expr.eval, BinOp.eval, hI.r50, show OUT < 2 ^ w by omega,
              show OUT + i < 2 ^ w by omega, hxm])
    have hraw : rawWords OUT M0 (i + 1) = rawWords OUT M0 i ++ [x] := by
      rw [rawWords_succ, hx]
    -- the conditional part
    have hmid : ∃ s5 c5, Run w p (.cond (.reg 51)
          (.cond (.bin .lt (.reg 51) (.const (m + 1))) (occBr PT) .nop) .nop) s1 ω s5 c5 ∧
        c5 ≤ 36 ∧ s5.regs 50 = i ∧ s5.regs 53 = Ev ∧
        s5.regs 20 = (convEvs m (rawWords OUT M0 (i + 1))).length ∧
        (∀ a, a < Ev → s5.mem a = M0 a) ∧
        RunProgram.EvIn Ev (convEvs m (rawWords OUT M0 (i + 1))) s5.mem := by
      have e51 : (Expr.reg 51).eval w s1 = some x := by simp [Expr.eval, s1]
      by_cases hv : 0 < x ∧ x ≤ m
      · have hwe := wordEv_of_valid (m := m) hv.1 hv.2
        have hconv : convEvs m (rawWords OUT M0 (i + 1)) =
            convEvs m (rawWords OUT M0 i) ++ [.occ (eqE (Fin m) ⟨x - 1, by simp; omega⟩)] := by
          rw [hraw]; simp [convEvs, List.filterMap_append, hwe]
        have e2 : (Expr.bin .lt (.reg 51) (.const (m + 1))).eval w s1 = some 1 := by
          simp [Expr.eval, BinOp.eval, s1, show x < m + 1 by omega, h1,
            show m + 1 < 2 ^ w by omega]
        obtain ⟨s5, c5, hr5, hc5, h20', hoth, hmem⟩ :=
          occ_run (p := p) (ω := ω) (PT := PT) (Ev := Ev)
            (q := (convEvs m (rawWords OUT M0 i)).length) (x := x) (st := s1) h1 hc2
            (by simp [s1]) (by simp [s1, hI.r53]) (by simp [s1, hI.r20]) hv.1 (by omega)
            (by omega)
        have hr51 : Run w p (.cond (.bin .lt (.reg 51) (.const (m + 1))) (occBr PT) .nop) s1 ω
            s5 (3 + c5 + 1) := by
          simpa [Expr.size] using Run.cond (w := w) (p := p) (ω := ω) e2 (by simpa using hr5)
        refine ⟨s5, _, Run.cond (w := w) (p := p) (ω := ω) e51
          (by rw [ite_eq_right (show ¬ x = 0 by omega)]; exact hr51), by simp [Expr.size]; omega,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [hoth 50 (by norm_num) (by norm_num)]; simp [s1, hI.r50]
        · rw [hoth 53 (by norm_num) (by norm_num)]; simp [s1, hI.r53]
        · rw [h20', hconv]; simp
        · intro a ha
          rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          simpa [s1] using hI.low a ha
        · rw [hconv, hmem]
          have hval : s1.mem (PT + (x - 1)) =
              ((eqE (Fin m) ⟨x - 1, by simp; omega⟩ : Fin m) : ℕ) := by
            simp only [s1]
            rw [hI.low _ (by omega)]
            exact htab (x - 1) (by omega)
          rw [hval]
          exact evIn_snoc (by simpa [s1] using hI.evs) _
      · have hwe := wordEv_of_invalid (m := m) hv
        have hconv : convEvs m (rawWords OUT M0 (i + 1)) = convEvs m (rawWords OUT M0 i) := by
          rw [hraw]; simp [convEvs, List.filterMap_append, hwe]
        have hrun : Run w p (.cond (.reg 51)
            (.cond (.bin .lt (.reg 51) (.const (m + 1))) (occBr PT) .nop) .nop) s1 ω s1
            (if x = 0 then 3 else 7) := by
          by_cases hx0 : x = 0
          · have hn := Run.cond (w := w) (p := p) (ω := ω) (s := (.cond (.bin .lt (.reg 51)
              (.const (m + 1))) (occBr PT) .nop)) (t := .nop) e51
              (by rw [ite_eq_left hx0]; exact run_nop)
            simpa [Expr.size, hx0] using hn
          · have e2 : (Expr.bin .lt (.reg 51) (.const (m + 1))).eval w s1 = some 0 := by
              simp [Expr.eval, BinOp.eval, s1, show ¬ x < m + 1 by omega,
                show m + 1 < 2 ^ w by omega]
            have hin0 := Run.cond (w := w) (p := p) (ω := ω) (s := occBr PT) (t := .nop) e2
              (by rw [ite_eq_left rfl]; exact run_nop)
            have hn := Run.cond (w := w) (p := p) (ω := ω)
              (s := .cond (.bin .lt (.reg 51) (.const (m + 1))) (occBr PT) .nop) (t := .nop) e51
              (by rw [ite_eq_right hx0]; exact hin0)
            simpa [Expr.size, hx0] using hn
        refine ⟨s1, _, hrun, by split_ifs <;> omega, by simp [s1, hI.r50], by simp [s1, hI.r53],
          by rw [hconv]; simp [s1, hI.r20], fun a ha => by simpa [s1] using hI.low a ha, ?_⟩
        rw [hconv]; simpa [s1] using hI.evs
    obtain ⟨s5, c5, hr5, hc5, h50, h53, h20, hlow, hevs⟩ := hmid
    set s6 : State := { s5 with regs := Function.update s5.regs 50 (i + 1) } with hs6
    have q6 : Run w p (.assign 50 (.bin .add (.reg 50) (.const 1))) s5 ω s6 4 := by
      simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 50) (ω := ω) (st := s5)
        (e := .bin .add (.reg 50) (.const 1)) (v := i + 1)
        (by simp [Expr.eval, BinOp.eval, h50, h1, show i + 1 < 2 ^ w by omega])
    have hI6 : CInv OUT Ev m M0 (i + 1) s6 :=
      ⟨by simp [s6], by simp [s6, h53], by simp [s6, h20],
        fun a ha => by simpa [s6] using hlow a ha,
        by simpa [s6] using hevs⟩
    obtain ⟨st', c', hr', hI', hc'⟩ := conv_loop hw hb hO hP htab r (i + 1) s6 hI6 (by omega)
    refine ⟨st', _, Run.loop_iter hg one_ne_zero (q1.seq (hr5.seq q6)) hr', hI', ?_⟩
    simp only [Expr.size] at hc' ⊢
    omega

/-- **The conversion program**: from any state, it writes the occurrence list of the recorded
words at `Ev`, keeps the memory below `Ev`, and leaves the number of events in register `20`. -/
theorem conv_run (hw : 2 ≤ w) {ω : ℕ → Bool} {OUT PT Ev m t : ℕ} {st : State}
    (hb : Ev + 2 * t + 2 < 2 ^ w) (hO : OUT + t ≤ Ev) (hP : PT + m ≤ Ev) (htab : Tab PT m st.mem) :
    ∃ st' c, Run w p (convProg OUT PT Ev m t) st ω st' c ∧ CInv OUT Ev m st.mem t st' ∧
      c ≤ 60 * t + 13 := by
  have h1 : 1 < 2 ^ w := pow_pos_one (by omega)
  set s1 : State := { st with regs := Function.update st.regs 50 0 } with hs1
  set s2 : State := { s1 with regs := Function.update s1.regs 20 0 } with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 53 Ev } with hs3
  have q1 : Run w p (.assign 50 (.const 0)) st ω s1 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 50) (ω := ω) (st := st)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have q2 : Run w p (.assign 20 (.const 0)) s1 ω s2 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 20) (ω := ω) (st := s1)
      (e := .const 0) (v := 0) (by simp [Expr.eval])
  have q3 : Run w p (.assign 53 (.const Ev)) s2 ω s3 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 53) (ω := ω) (st := s2)
      (e := .const Ev) (v := Ev) (by simp [Expr.eval, show Ev < 2 ^ w by omega])
  have hI : CInv OUT Ev m st.mem 0 s3 :=
    ⟨by simp [s3, s2, s1], by simp [s3], by simp [s3, s2, rawWords, convEvs],
      fun a _ => by simp [s3, s2, s1], fun i h => by simp [rawWords, convEvs] at h⟩
  obtain ⟨st', c, hr, hI', hc⟩ := conv_loop (p := p) hw hb hO hP htab t 0 s3 hI (by omega)
  exact ⟨st', _, q1.seq (q2.seq (q3.seq hr)), hI', by omega⟩

end Conv

/-! ### Conversion, then the union–find run -/

section Rest

variable {w : ℕ} {p : Program} {n m : ℕ}

/-- The union–find parameter registers (register `20`, the event count, is left as written). -/
def regsL (n m K P Z A T Ev : ℕ) : List (ℕ × ℕ) :=
  [(0, n), (1, m), (9, Z), (10, P), (11, K), (12, A), (13, T), (21, Ev)]

/-- Conversion, parameters, initialisation and the event loop. -/
def restProg (n m K P Z A T PT OUT Ev t : ℕ) : Stmt :=
  .seq (convProg OUT PT Ev m t)
    (.seq (Section09.ProcessProgram.setL (regsL n m K P Z A T Ev))
      (.seq UnionFind.initProgUF UnionFind.runProgUF))

/-- The cost bound of `restProg`. -/
def restCost (n m K t : ℕ) : ℕ :=
  60 * t + 13 + (3 * 8 + 1 + (m * 12 + K * m * 12 + K * n * 28 +
    t * (UnionFind.evCostU n K + 26) + 71) + 1) + 1

/-- **After the choices.** From a memory holding the edge array and the pair table, `restProg`
halts in a memory encoding the state obtained by running the converted occurrences. -/
theorem rest_run (hw : 2 ≤ w) (G : Graph.Multigraph (Fin n) (Fin m)) {K P Z A T PT OUT Ev t : ℕ}
    (hLay : UnionFind.LayoutU w n m K P Z A T) (h2m : 2 * m ≤ PT) (hPO : PT + m ≤ OUT)
    (hOE : OUT + t ≤ Ev) (hET : Ev + 2 * t ≤ T) (hbE : Ev + 2 * t + 2 < 2 ^ w)
    {st1 : State} (hE : Model.Programs.EdgesIn G st1.mem) (htab : Tab PT m st1.mem)
    (ω : ℕ → Bool) :
    ∃ st2 c, Run w p (restProg n m K P Z A T PT OUT Ev t) st1 ω st2 c ∧
      UnionFind.EncU G K P Z A T
        (runEvents G K PState.empty (convEvs m (rawWords OUT st1.mem t))) st2.mem ∧
      c ≤ restCost n m K t := by
  have hLay' := hLay
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩ := hLay'
  obtain ⟨stc, cc, hrc, hI, hcc⟩ :=
    conv_run (p := p) (ω := ω) (OUT := OUT) (PT := PT) (Ev := Ev) (m := m) (t := t) hw hbE hOE
      (by omega) htab
  have hq := length_convEvs_le (m := m) OUT st1.mem t
  have hsmall : ∀ x ∈ regsL n m K P Z A T Ev, x.2 < 2 ^ w := by
    intro x hx
    simp only [regsL, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have tS := Section09.ProcessProgram.setL_triple (p := p) (ω := ω) (regsL n m K P Z A T Ev) stc
    hsmall
  have hl : (regsL n m K P Z A T Ev).length = 8 := rfl
  set evs := convEvs m (rawWords OUT st1.mem t) with hevs
  have tR : Triple w p ω (· = stc)
      (.seq (Section09.ProcessProgram.setL (regsL n m K P Z A T Ev))
        (.seq UnionFind.initProgUF UnionFind.runProgUF))
      (fun o st => o = .normal ∧ UnionFind.EncU G K P Z A T
        (runEvents G K (PState.empty : PState (Fin m)) evs) st.mem)
      (3 * (regsL n m K P Z A T Ev).length + 1 + (m * 12 + K * m * 12 + K * n * 28 +
        evs.length * (UnionFind.evCostU n K + 26) + 71) + 1) := by
    refine triple_seq (M := fun st => st.mem = stc.mem ∧
        st.regs = Section09.ProcessProgram.setRegs stc.regs (regsL n m K P Z A T Ev)) ?_ ?_
    · exact triple_conseq tS (fun _ h => h) (fun o st ⟨ho, hm, hr⟩ => ⟨ho, hm, hr⟩) le_rfl
    · rintro st2 ⟨hm2, hr2⟩
      have hreg : UnionFind.RunRegsU n m K P Z A T evs.length Ev st2.regs := by
        rw [hr2]
        simp [UnionFind.RunRegsU, Section09.ProcessProgram.setRegs, regsL, hI.r20,
          hevs]
      have hRL : UnionFind.RunLayoutU w n m K P Z A T evs.length Ev :=
        ⟨hLay, by omega, by omega⟩
      have hE2 : Model.Programs.EdgesIn G st2.mem := fun j => by
        have hj := j.isLt
        rw [hm2, hI.low _ (by omega), hI.low _ (by omega)]
        exact hE j
      have hEv2 : RunProgram.EvIn Ev evs st2.mem := by rw [hm2]; exact hI.evs
      exact UnionFind.runAllUF_triple (p := p) (ω := ω) G evs st2 (by omega) hRL hreg hE2 hEv2
        st2 rfl
  obtain ⟨k2, o2, st2, c2, he2, ⟨rfl, henc⟩, hc2⟩ := tR stc rfl
  refine ⟨st2, cc + c2 + 1, Run.seq hrc ⟨k2, he2⟩, henc, ?_⟩
  have hmul : evs.length * (UnionFind.evCostU n K + 26) ≤ t * (UnionFind.evCostU n K + 26) :=
    Nat.mul_le_mul_right _ hq
  rw [hl] at hc2
  simp only [restCost]
  omega

end Rest

/-! ### The whole program: choices, conversion, union–find -/

section Base

variable {w : ℕ} {p : Program} {n m : ℕ}

/-- **The forest process of §6.3 on the machine.** -/
def baseProg (n m K P Z A T PT OUT Ev t : ℕ) : Stmt :=
  .seq ForestProgram.procProg (restProg n m K P Z A T PT OUT Ev t)

/-- `procProg` stores only at `OUT + i` (register `41` holds `OUT` and is never assigned). -/
lemma above_procProg : RunProgram.Above (fun r => r = 41) ForestProgram.procProg := by
  simp [RunProgram.Above, RunProgram.lead, ForestProgram.procProg, certPre, clipProg, clipLoop,
    clipBody, mulProg, mulLoop, mulBody, choiceLoop, choiceBody, selProg, selLoop, selBody, loadW,
    testSt, coinBr, recBr, incJ, coinProg, Section04.ratioLoop, Section04.ratioBody]

/-- The recorded choices, as the decoded list. -/
lemma outChoices_eq (OUT t : ℕ) (st : State) :
    outChoices (E := Fin m) OUT t st =
      (rawWords OUT st.mem t).map fun x => toE (E := Fin m) (dec x) := by
  simp [outChoices, rawChoices, rawWords, List.map_map, Function.comp_def]

/-- The cost bound of the choices (`procProg_refines`). -/
def procB (n m t : ℕ) : ℕ :=
  (60 * Fintype.card (Fin m) + 100) * t + 10 + (60 * Fintype.card (Fin m) +
    13 * Fintype.card (Fin n) + 30) + 1

/-- The reader: `t` independent certificate choices, inserted into `K` forests, read off as the
finite part of the state. -/
def baseReader [Nonempty (Fin n)] (G : Graph.Multigraph (Fin n) (Fin m)) (ord : Fin n → ℕ)
    (U : ℝ) (t K : ℕ) : Reader (Finset (Fin m) × (Fin K → Finset (Fin m))) :=
  Reader.map (fun l => proj K (runChoices G K PState.empty l))
    (Reader.map (List.map (toE (E := Fin m)))
      (iidR (selR 0 (certWs G ord U) (((Fintype.card (Fin n) : ℝ) - 1) * U)) t))

variable [Nonempty (Fin n)] {G : Graph.Multigraph (Fin n) (Fin m)} {ord : Fin n → ℕ}

/-- **`baseProg` refines the inserted choices**, for every bit budget. -/
theorem base_refines (hw : 2 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    {LO CP CU OUT t K P Z A T PT Ev : ℕ} {U : ℝ} (hU : 0 < U) {st0 : State}
    (hin : ProcIn G ord LO CP CU OUT t U st0) (hb : CU + Fintype.card (Fin m) + 1 < 2 ^ w)
    (hLO : LO + Fintype.card (Fin m) ≤ CU) (hCP : CP + Fintype.card (Fin m) ≤ CU)
    (hVw : Fintype.card (Fin n) < 2 ^ w) (hO : OUT + t < 2 ^ w)
    (hLay : UnionFind.LayoutU w n m K P Z A T) (h2m : 2 * m ≤ PT) (hPO : PT + m ≤ OUT)
    (hOE : OUT + t ≤ Ev) (hET : Ev + 2 * t ≤ T) (hbE : Ev + 2 * t + 2 < 2 ^ w)
    (hE : Model.Programs.EdgesIn G st0.mem) (htab : Tab PT m st0.mem) (N : ℕ) :
    Refines w p (baseProg n m K P Z A T PT OUT Ev t) st0 (baseReader G ord U t K)
      (fun st => decF m K A T st.mem) N 33 (procB n m t + restCost n m K t + 1) := by
  intro ω a nb h hn
  obtain ⟨l, hl, rfl⟩ := map_eq_some.1 h
  obtain ⟨st1, c1, hr1, hout1, hc1⟩ :=
    procProg_refines (p := p) (by omega) hinj hloop hsimple hU hin hb hLO hCP hVw hO N ω l nb hl hn
  obtain ⟨N1, he1⟩ := hr1
  have hfr := (RunProgram.above_frame (fun r => r = 41) OUT N1 _ st0 _ st1 c1 he1 above_procProg
    (fun r hr => by subst hr; rw [hin.r41])).2
  have hE1 : Model.Programs.EdgesIn G st1.mem := fun j => by
    have hj := j.isLt
    rw [hfr _ (by omega), hfr _ (by omega)]
    exact hE j
  have htab1 : Tab PT m st1.mem := fun j hj => by
    rw [hfr _ (by omega)]
    exact htab j hj
  obtain ⟨st2, c2, hr2, henc, hc2⟩ :=
    rest_run (p := p) hw G hLay h2m hPO hOE hET hbE hE1 htab1 ω
  refine ⟨st2, c1 + c2 + 1, Run.seq ⟨N1, he1⟩ hr2, ?_, ?_⟩
  · show decF m K A T st2.mem = _
    rw [decF_of_encU henc, ← runChoices_eq_runEvents, ← outChoices_eq, hout1]
  · simp only [procB] at hc1 ⊢
    omega

/-- **Exact law of the machine's forests.** The finite part decoded from the final memory of
`baseProg` has exactly the law of the §6.3 process after `t` certificate choices. -/
theorem base_law (hw : 2 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    (hV : 1 < Fintype.card (Fin n)) {LO CP CU OUT t K P Z A T PT Ev : ℕ} {U : ℝ} (hU : 0 < U)
    {st0 : State} (hin : ProcIn G ord LO CP CU OUT t U st0)
    (hb : CU + Fintype.card (Fin m) + 1 < 2 ^ w) (hLO : LO + Fintype.card (Fin m) ≤ CU)
    (hCP : CP + Fintype.card (Fin m) ≤ CU) (hVw : Fintype.card (Fin n) < 2 ^ w)
    (hO : OUT + t < 2 ^ w) (hLay : UnionFind.LayoutU w n m K P Z A T) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + t ≤ Ev) (hET : Ev + 2 * t ≤ T)
    (hbE : Ev + 2 * t + 2 < 2 ^ w) (hE : Model.Programs.EdgesIn G st0.mem)
    (htab : Tab PT m st0.mem) (x : Finset (Fin m) × (Fin K → Finset (Fin m))) :
    coins (ProgOut w p (baseProg n m K P Z A T PT OUT Ev t) st0 (fun st => decF m K A T st.mem) x) =
      (lawAt G K (certPMF hinj hloop hsimple hV hU) t).map (proj K) x := by
  have hv := valid_cert (G := G) (ord := ord) hinj hloop hsimple hU
  have hsel := hasLaw_selR _ 0 _ hv
  have hlaw0 := hasLaw_map (List.map (toE (E := Fin m))) (hasLaw_iidR hsel t)
  rw [iidPMF_map, selPMF_cert hinj hloop hsimple hV hU] at hlaw0
  have hmap : (iidPMF (certPMF hinj hloop hsimple hV hU) t).map
      (fun l => proj K (runChoices G K PState.empty l)) =
      (lawAt G K (certPMF hinj hloop hsimple hV hU) t).map (proj K) := by
    rw [← lawFrom_empty G K _ t, ← iid_map_run G K _ t PState.empty, PMF.map_comp]
    rfl
  have hlaw : (baseReader G ord U t K).HasLaw
      ((lawAt G K (certPMF hinj hloop hsimple hV hU) t).map (proj K)) := by
    rw [← hmap]
    exact hasLaw_map _ hlaw0
  have hE' : EBits (baseReader G ord U t K) ≤ t * (2 * (certWs G ord U).length) := by
    unfold baseReader
    rw [EBits_map _ hlaw0, EBits_map _ (hasLaw_iidR hsel t)]
    exact EBits_iidR hsel (EBits_selR _ 0 _ hv) t
  exact law_exact hlaw hE'
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top t)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)))
    (fun N => base_refines hw hinj hloop hsimple hU hin hb hLO hCP hVw hO hLay h2m hPO hOE hET hbE
      hE htab N) x

/-- **Exact law, state by state.** For every state `s` with no forest at an index `≥ K` (this
holds for every state the process reaches, `runChoices_shape`), the machine ends in a memory
decoding to `s` with probability exactly `lawAt G K (certPMF …) t s`. -/
theorem base_law_state (hw : 2 ≤ w) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Section06.Simple G)
    (hV : 1 < Fintype.card (Fin n)) {LO CP CU OUT t K P Z A T PT Ev : ℕ} {U : ℝ} (hU : 0 < U)
    {st0 : State} (hin : ProcIn G ord LO CP CU OUT t U st0)
    (hb : CU + Fintype.card (Fin m) + 1 < 2 ^ w) (hLO : LO + Fintype.card (Fin m) ≤ CU)
    (hCP : CP + Fintype.card (Fin m) ≤ CU) (hVw : Fintype.card (Fin n) < 2 ^ w)
    (hO : OUT + t < 2 ^ w) (hLay : UnionFind.LayoutU w n m K P Z A T) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + t ≤ Ev) (hET : Ev + 2 * t ≤ T)
    (hbE : Ev + 2 * t + 2 < 2 ^ w) (hE : Model.Programs.EdgesIn G st0.mem)
    (htab : Tab PT m st0.mem) (s : PState (Fin m)) (hK : ∀ i, K ≤ i → s.acc i = ∅) :
    coins (ProgOut w p (baseProg n m K P Z A T PT OUT Ev t) st0 (fun st => decF m K A T st.mem)
      (proj K s)) = lawAt G K (certPMF hinj hloop hsimple hV hU) t s := by
  rw [base_law hw hinj hloop hsimple hV hU hin hb hLO hCP hVw hO hLay h2m hPO hOE hET hbE hE htab,
    lawAt_map_proj G K _ t s hK]

end Base

end

end ExactMinCut.Section06.BaseProgram

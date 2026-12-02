import Mathlib
import ExactMinCut.Section10.LevelProgram

/-!
# One recursion level on the machine: normalised labels and the contracted graph

Paper reference: §10.1 (one level of the recursion: contract the selected forest of a uniform
index and recurse on the quotient).

`Section10/LevelProgram.lean` ends with the **union–find root** of every vertex at `Lab + v`, the
roots being equal exactly when the vertices are joined by the selected forest
`selF G S hs M i` (`levelSel_run`). This file finishes the level:

* `contractProg` — three counting loops (registers `80`–`84`):
  1. clear a map array `[Mp, Mp + n)`;
  2. first-occurrence numbering: for each vertex `v`, with root `r = mem (Lab + v)`, if
     `map[r] = 0` assign it the next number `c + 1`; write `map[r] − 1` at `Nl + v`;
  3. contraction: for each edge `j`, write the labels of its two ends at `Q + 2j`, `Q + 2j + 1`.
* `contract_triple` — from any state holding an edge array of `G` and root labels `< n`, the
  program halts with `c` in register `81` and a map `π : Fin n → Fin c` with labels `π x` at
  `Nl + x`, **onto**, `π x = π y ↔` the roots agree, and the array at `Q` is **the edge array of
  `G.quotient π`**; cost `≤ 30n + 56n + 46m + …` (linear).
* `quotient_equiv` — when the roots represent connectivity by an edge set `F`, the machine's
  quotient is the mathematical quotient `G.quotient (Quotient.mk (jSetoid G F))` (`CQ`) up to a
  vertex bijection `Fin c ≃ CQ G F` commuting with `π`.
* `levelFull_run` — per bit stream: `levelSelProg; contractProg` halts with the uniform index
  `i < K`, normalised labels whose fibres are exactly the components of `selF G S hs M i`, and the
  edge array of the quotient of `G` by those components — the graph the recursive call runs on.
* `levelFull_law` — the law transfer for this event, in the form of `levelSel_law`
  (uniform index × slot law, up to the same `Bad` event).

**Not covered.** The edge list of `selF` itself is not written: `selF` is the Kruskal-pass forest
of Lemma 8.4 (`forest G i (evsOf …)`), which is only contained in `tree ∪ acc i`
(`selF_sub`) and is not stored by the union–find encoding. Only its *components* (hence the
quotient) are produced, which is what the recursive call's input graph depends on.
-/

namespace ExactMinCut.Section10.LevelContract

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph Finset

/-! ### Pure first-occurrence numbering -/

section Pure

/-- The final properties of the first-occurrence map. -/
theorem norm_final {n c : ℕ} {fM lab : ℕ → ℕ} (hlab : ∀ v < n, lab v < n)
    (hseen : ∀ r < n, (fM r ≠ 0 ↔ ∃ v < n, lab v = r)) (hle : ∀ r < n, fM r ≤ c)
    (hinj : ∀ r < n, ∀ r' < n, fM r ≠ 0 → fM r = fM r' → r = r')
    (hsur : ∀ l, 1 ≤ l → l ≤ c → ∃ r < n, fM r = l) :
    (∀ v < n, fM (lab v) - 1 < c) ∧
      (∀ x < n, ∀ y < n, fM (lab x) - 1 = fM (lab y) - 1 ↔ lab x = lab y) ∧
      ∀ l < c, ∃ v < n, fM (lab v) - 1 = l := by
  have hnz : ∀ v < n, fM (lab v) ≠ 0 := fun v hv => (hseen _ (hlab v hv)).2 ⟨v, hv, rfl⟩
  refine ⟨fun v hv => ?_, fun x hx y hy => ⟨fun h => ?_, fun h => by rw [h]⟩, fun l hl => ?_⟩
  · have := hle _ (hlab v hv); have := hnz v hv; omega
  · have h1 := hnz x hx; have h2 := hnz y hy
    exact hinj _ (hlab x hx) _ (hlab y hy) h1 (by omega)
  · obtain ⟨r, hr, hfr⟩ := hsur (l + 1) (by omega) (by omega)
    obtain ⟨v, hv, rfl⟩ := (hseen r hr).1 (by omega)
    exact ⟨v, hv, by omega⟩

end Pure

/-! ### The program -/

section Prog

/-- `base + r`. -/
def eAdd (b r : ℕ) : Expr := .bin .add (.const b) (.reg r)

/-- `r80 := r80 + 1`. -/
def inc80 : Stmt := .assign 80 (.bin .add (.reg 80) (.const 1))

/-- Clear one map cell. -/
def zBody (Mp : ℕ) : Stmt := .seq (.store (eAdd Mp 80) (.const 0)) inc80

/-- One vertex of the first-occurrence numbering. -/
def nBody (Lab Mp Nl : ℕ) : Stmt :=
  .seq (.assign 82 (.load (eAdd Lab 80)))
    (.seq (.cond (.bin .eq (.load (eAdd Mp 82)) (.const 0))
        (.seq (.assign 81 (.bin .add (.reg 81) (.const 1))) (.store (eAdd Mp 82) (.reg 81)))
        .nop)
      (.seq (.store (eAdd Nl 80) (.bin .sub (.load (eAdd Mp 82)) (.const 1))) inc80))

/-- The address `Q + 2·r80 + off`. -/
def qAddr (Q off : ℕ) : Expr :=
  .bin .add (.bin .add (.const Q) (.bin .mul (.const 2) (.reg 80))) (.const off)

/-- The label of the `off`-th end of edge `r80`. -/
def eLab (Nl off : ℕ) : Expr :=
  .load (.bin .add (.const Nl) (.load (.bin .add (.bin .mul (.const 2) (.reg 80)) (.const off))))

/-- One edge of the contraction. -/
def cBody (Nl Q : ℕ) : Stmt :=
  .seq (.store (qAddr Q 0) (eLab Nl 0)) (.seq (.store (qAddr Q 1) (eLab Nl 1)) inc80)

/-- **Normalise the root labels and contract.** -/
def contractProg (n m Lab Mp Nl Q : ℕ) : Stmt :=
  .seq (.assign 83 (.const n)) (.seq (.assign 84 (.const m)) (.seq (.assign 80 (.const 0))
    (.seq (.loop (.bin .lt (.reg 80) (.reg 83)) (zBody Mp))
      (.seq (.assign 80 (.const 0)) (.seq (.assign 81 (.const 0))
        (.seq (.loop (.bin .lt (.reg 80) (.reg 83)) (nBody Lab Mp Nl))
          (.seq (.assign 80 (.const 0)) (.loop (.bin .lt (.reg 80) (.reg 84)) (cBody Nl Q)))))))))

end Prog

/-! ### Layout and invariants -/

/-- The layout: edge array below the root labels, then the map, the normalised labels and the
output array. -/
structure CLay (w n m Lab Mp Nl Q : ℕ) : Prop where
  hE : 2 * m ≤ Lab
  hL : Lab + n ≤ Mp
  hM : Mp + n ≤ Nl
  hN : Nl + n ≤ Q
  hW : Q + 2 * m + n + 4 < 2 ^ w

section Inv

variable (n m Lab Mp Nl Q : ℕ) (M0 : ℕ → ℕ)

/-- Clearing invariant. -/
def JA (j : ℕ) (st : State) : Prop :=
  st.regs 80 = j ∧ st.regs 83 = n ∧ st.regs 84 = m ∧ (∀ a < Mp, st.mem a = M0 a) ∧
    ∀ r < j, st.mem (Mp + r) = 0

/-- Numbering invariant (`c` is register `81`, `map[r]` is `mem (Mp + r)`). -/
def JB (j : ℕ) (st : State) : Prop :=
  st.regs 80 = j ∧ st.regs 83 = n ∧ st.regs 84 = m ∧ (∀ a < Mp, st.mem a = M0 a) ∧
    st.regs 81 ≤ j ∧
    (∀ r < n, (st.mem (Mp + r) ≠ 0 ↔ ∃ v < j, M0 (Lab + v) = r)) ∧
    (∀ r < n, st.mem (Mp + r) ≤ st.regs 81) ∧
    (∀ r < n, ∀ r' < n, st.mem (Mp + r) ≠ 0 → st.mem (Mp + r) = st.mem (Mp + r') → r = r') ∧
    (∀ l, 1 ≤ l → l ≤ st.regs 81 → ∃ r < n, st.mem (Mp + r) = l) ∧
    ∀ v < j, st.mem (Nl + v) = st.mem (Mp + M0 (Lab + v)) - 1

/-- Contraction invariant (`M1` is the memory after numbering). -/
def JC (M1 : ℕ → ℕ) (c : ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 80 = j ∧ st.regs 84 = m ∧ st.regs 81 = c ∧ (∀ a < Q, st.mem a = M1 a) ∧
    ∀ k < j, st.mem (Q + 2 * k) = M1 (Nl + M1 (2 * k)) ∧
      st.mem (Q + 2 * k + 1) = M1 (Nl + M1 (2 * k + 1))

end Inv

/-! ### The loop bodies -/

section Bodies

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Lab Mp Nl Q : ℕ} {M0 : ℕ → ℕ}

lemma eAdd_eval {st : State} {b r v : ℕ} (h : st.regs r = v) (hw : b + v < 2 ^ w) :
    (eAdd b r).eval w st = some (b + v) := by
  have : b < 2 ^ w := by omega
  simp [eAdd, Expr.eval, BinOp.eval, h, this, hw]

lemma load_eval {st : State} {b r v : ℕ} (h : st.regs r = v) (hw : b + v < 2 ^ w) :
    (Expr.load (eAdd b r)).eval w st = some (st.mem (b + v)) := by
  have hb : b < 2 ^ w := by omega
  simp [Expr.eval, eAdd, BinOp.eval, h, hb, hw]

lemma eqz_eval {st : State} {b r v : ℕ} (h : st.regs r = v) (hw : b + v < 2 ^ w)
    (h1 : 1 < 2 ^ w) :
    (Expr.bin .eq (.load (eAdd b r)) (.const 0)).eval w st =
      some (if st.mem (b + v) = 0 then 1 else 0) := by
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  have hb : b < 2 ^ w := by omega
  by_cases hz : st.mem (b + v) = 0 <;> simp [Expr.eval, eAdd, BinOp.eval, h, hb, hw, h0, h1, hz]

lemma sub1_eval {st : State} {b r v : ℕ} (h : st.regs r = v) (hw : b + v < 2 ^ w)
    (h1 : 1 < 2 ^ w) (hm : st.mem (b + v) < 2 ^ w) :
    (Expr.bin .sub (.load (eAdd b r)) (.const 1)).eval w st = some (st.mem (b + v) - 1) := by
  have hb : b < 2 ^ w := by omega
  have hs : st.mem (b + v) - 1 < 2 ^ w := by omega
  simp [Expr.eval, eAdd, BinOp.eval, h, hb, hw, h1, hs]

lemma inc80_T {st : State} {j : ℕ} (h : st.regs 80 = j) (hw : j + 1 < 2 ^ w) :
    Triple w p ω (· = st) inc80
      (fun o st' => o = .normal ∧ st' = { st with regs := Function.update st.regs 80 (j + 1) })
      4 := by
  have h1 : (1 : ℕ) < 2 ^ w := by omega
  simpa [inc80, Expr.size] using
    (CCLin.T_assign (w := w) (p := p) (ω := ω) (st := st) (r := 80)
      (e := .bin .add (.reg 80) (.const 1)) (v := j + 1)
      (by simp [Expr.eval, BinOp.eval, h, h1, hw]))

theorem zBody_T (hL : CLay w n m Lab Mp Nl Q) (j : ℕ) (hj : j < n) :
    Triple w p ω (JA n m Mp M0 j) (zBody Mp)
      (fun o st => o = .normal ∧ JA n m Mp M0 (j + 1) st) 12 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h80, h83, h84, hlow, hz⟩ := hst
  have W := hL.hW; have := hL.hL; have := hL.hM; have := hL.hN
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := Mp + j) (v := 0)
    (eAdd_eval h80 (by omega)) (by simp [Expr.eval]))
    (CCLin.T_fin (inc80_T (j := j) (by simp [h80]) (by omega)) ?_)) ?_
  · refine ⟨rfl, by simp, by simp [h83], by simp [h84], fun a ha => ?_, fun r hr => ?_⟩
    · simp only; rw [Function.update_of_ne (by omega)]; exact hlow a ha
    · simp only
      by_cases hrj : r = j
      · subst hrj; simp
      · rw [Function.update_of_ne (by omega)]; exact hz r (by omega)
  · simp [eAdd, Expr.size]

theorem nBody_T (hL : CLay w n m Lab Mp Nl Q) (hlab : ∀ v < n, M0 (Lab + v) < n) (j : ℕ)
    (hj : j < n) :
    Triple w p ω (JB n m Lab Mp Nl M0 j) (nBody Lab Mp Nl)
      (fun o st => o = .normal ∧ JB n m Lab Mp Nl M0 (j + 1) st) 60 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h80, h83, h84, hlow, hcj, hseen, hle, hinj, hsur, hnl⟩ := hst
  have W := hL.hW; have := hL.hL; have := hL.hM; have := hL.hN; have := hL.hE
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  set r := M0 (Lab + j) with hr_def
  have hr : r < n := hlab j hj
  have hlr : st.mem (Lab + j) = r := hlow _ (by omega)
  set c := st.regs 81 with hc_def
  set s1 : State := { st with regs := Function.update st.regs 82 r }
  have t1 : Triple w p ω (· = st) (.assign 82 (.load (eAdd Lab 80)))
      (fun o x => o = .normal ∧ x = s1) 5 := by
    refine triple_cost_mono (CCLin.T_assign (w := w) (p := p) (ω := ω) (st := st) (r := 82)
        (e := .load (eAdd Lab 80)) (v := r)
        (by rw [load_eval h80 (by omega), hlr])) ?_
    simp [eAdd, Expr.size]
  have s1_82 : s1.regs 82 = r := by simp [s1]
  have s1_80 : s1.regs 80 = j := by simp [s1, h80]
  have s1_81 : s1.regs 81 = c := by simp [s1, c]
  by_cases hz : st.mem (Mp + r) = 0
  · -- a new root: number `c + 1`
    set s2 : State := { s1 with regs := Function.update s1.regs 81 (c + 1) }
    set s3 : State := { s2 with mem := Function.update s2.mem (Mp + r) (c + 1), touched := s2.touch (Mp + r) }
    set s4 : State := { s3 with mem := Function.update s3.mem (Nl + j) c, touched := s3.touch (Nl + j) }
    have hcn : c + 1 < 2 ^ w := by omega
    have tc : Triple w p ω (· = s1)
        (.seq (.assign 81 (.bin .add (.reg 81) (.const 1))) (.store (eAdd Mp 82) (.reg 81)))
        (fun o x => o = .normal ∧ x = s3) 10 := by
      refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := c + 1) ?_)
        (CCLin.T_store (x := Mp + r) (v := c + 1) ?_ ?_)) ?_
      · simp [Expr.eval, BinOp.eval, s1_81, hw1, hcn]
      · exact eAdd_eval (by simp [s1]) (by omega)
      · simp [Expr.eval]
      · simp [eAdd, Expr.size]
    have tcond : Triple w p ω (· = s1)
        (.cond (.bin .eq (.load (eAdd Mp 82)) (.const 0))
          (.seq (.assign 81 (.bin .add (.reg 81) (.const 1))) (.store (eAdd Mp 82) (.reg 81)))
          .nop) (fun o x => o = .normal ∧ x = s3) 20 := by
      refine triple_cost_mono (CCLin.T_condT (v := 1) ?_ one_ne_zero tc) ?_
      · rw [eqz_eval s1_82 (by omega) hw1]; simp [s1, hz]
      · simp [eAdd, Expr.size]
    have t3 : Triple w p ω (· = s3)
        (.seq (.store (eAdd Nl 80) (.bin .sub (.load (eAdd Mp 82)) (.const 1))) inc80)
        (fun o x => o = .normal ∧ x = { s4 with regs := Function.update s4.regs 80 (j + 1) })
        20 := by
      refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := Nl + j) (v := c) ?_ ?_)
        (inc80_T (j := j) (by simp [s3, s2, s1, h80]) (by omega))) ?_
      · exact eAdd_eval (by simp [s3, s2, s1, h80]) (by omega)
      · have h82 : s3.regs 82 = r := by simp [s3, s2, s1]
        have hm3 : s3.mem (Mp + r) = c + 1 := by simp [s3]
        rw [sub1_eval h82 (by omega) hw1 (by rw [hm3]; omega), hm3]; rfl
      · simp [eAdd, Expr.size]
    refine triple_cost_mono (CCLin.T_seq t1 (CCLin.T_seq tcond (CCLin.T_fin t3 ?_))) ?_
    · refine ⟨rfl, ?_⟩
      set nm : ℕ → ℕ := Function.update (Function.update st.mem (Mp + r) (c + 1)) (Nl + j) c
        with hnm
      have hm : ∀ a, ({ s4 with regs := Function.update s4.regs 80 (j + 1) } : State).mem a =
          nm a := fun a => rfl
      have hmp : ∀ r' < n, nm (Mp + r') = if r' = r then c + 1 else st.mem (Mp + r') := by
        intro r' hr'
        rw [hnm, Function.update_of_ne (by omega)]
        by_cases h : r' = r
        · subst h; simp
        · rw [Function.update_of_ne (by omega), ite_eq_right h]
      have hreg81 : ({ s4 with regs := Function.update s4.regs 80 (j + 1) } : State).regs 81 =
          c + 1 := by simp [s4, s3, s2]
      refine ⟨by simp, by simp [s4, s3, s2, s1, h83], by simp [s4, s3, s2, s1, h84],
        fun a ha => ?_, ?_, fun r' hr' => ?_, fun r' hr' => ?_, fun r1 hr1 r2 hr2 => ?_,
        fun l hl1 hl2 => ?_, fun v hv => ?_⟩
      · rw [hm, hnm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hlow a ha
      · rw [hreg81]; omega
      · rw [hm, hmp r' hr']
        by_cases hrr : r' = r
        · rw [ite_eq_left hrr]; subst hrr
          exact ⟨fun _ => ⟨j, by omega, rfl⟩, fun _ => by omega⟩
        · rw [ite_eq_right hrr, hseen r' hr']
          constructor
          · rintro ⟨v, hv, h⟩; exact ⟨v, by omega, h⟩
          · rintro ⟨v, hv, h⟩
            refine ⟨v, ?_, h⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h' | h'
            · exact h'
            · subst h'; exact absurd h.symm hrr
      · rw [hm, hmp r' hr', hreg81]
        by_cases hrr : r' = r
        · rw [ite_eq_left hrr]
        · rw [ite_eq_right hrr]; have := hle r' hr'; omega
      · rw [hm, hm, hmp r1 hr1, hmp r2 hr2]
        intro h1 h2
        by_cases e1 : r1 = r
        · by_cases e2 : r2 = r
          · rw [e1, e2]
          · rw [ite_eq_left e1, ite_eq_right e2] at h2
            have := hle r2 hr2; omega
        · rw [ite_eq_right e1] at h1 h2
          by_cases e2 : r2 = r
          · rw [ite_eq_left e2] at h2
            have := hle r1 hr1; omega
          · rw [ite_eq_right e2] at h2
            exact hinj r1 hr1 r2 hr2 h1 h2
      · rw [hreg81] at hl2
        rcases Nat.lt_or_ge l (c + 1) with hlt | hge
        · obtain ⟨r', hr', hfr⟩ := hsur l hl1 (by omega)
          refine ⟨r', hr', ?_⟩
          have hne : r' ≠ r := by rintro rfl; rw [hz] at hfr; omega
          rw [hm, hmp r' hr', ite_eq_right hne]; exact hfr
        · refine ⟨r, hr, ?_⟩
          rw [hm, hmp r hr, ite_eq_left rfl]; omega
      · rw [hm, hm]
        have hlv : M0 (Lab + v) < n := hlab v (by omega)
        rw [hmp _ hlv]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h' | h'
        · have hrv : M0 (Lab + v) ≠ r := by
            intro he
            have : st.mem (Mp + r) ≠ 0 := (hseen r hr).2 ⟨v, h', he⟩
            exact this hz
          rw [ite_eq_right hrv, hnm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hnl v h'
        · subst h'
          rw [hnm, Function.update_self, ← hr_def, ite_eq_left rfl]; omega
    · simp
  · -- a seen root: nothing changes but the label
    set v0 := st.mem (Mp + r)
    set s4 : State := { s1 with mem := Function.update s1.mem (Nl + j) (v0 - 1), touched := s1.touch (Nl + j) }
    have hv0 : v0 ≤ c := hle r hr
    have tcond : Triple w p ω (· = s1)
        (.cond (.bin .eq (.load (eAdd Mp 82)) (.const 0))
          (.seq (.assign 81 (.bin .add (.reg 81) (.const 1))) (.store (eAdd Mp 82) (.reg 81)))
          .nop) (fun o x => o = .normal ∧ x = s1) 20 := by
      refine triple_cost_mono (CCLin.T_condF ?_ CCLin.T_nop) ?_
      · rw [eqz_eval s1_82 (by omega) hw1]
        show some (if v0 = 0 then 1 else 0) = some 0
        rw [ite_eq_right hz]
      · simp [eAdd, Expr.size]
    have t3 : Triple w p ω (· = s1)
        (.seq (.store (eAdd Nl 80) (.bin .sub (.load (eAdd Mp 82)) (.const 1))) inc80)
        (fun o x => o = .normal ∧ x = { s4 with regs := Function.update s4.regs 80 (j + 1) })
        20 := by
      refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := Nl + j) (v := v0 - 1) ?_ ?_)
        (inc80_T (j := j) (by simp [s1, h80]) (by omega))) ?_
      · exact eAdd_eval s1_80 (by omega)
      · rw [sub1_eval s1_82 (by omega) hw1 (by simp only [s1]; omega)]
      · simp [eAdd, Expr.size]
    refine triple_cost_mono (CCLin.T_seq t1 (CCLin.T_seq tcond (CCLin.T_fin t3 ?_))) ?_
    · refine ⟨rfl, ?_⟩
      have hm : ∀ a, ({ s4 with regs := Function.update s4.regs 80 (j + 1) } : State).mem a =
          Function.update st.mem (Nl + j) (v0 - 1) a := fun a => rfl
      have hreg81 : ({ s4 with regs := Function.update s4.regs 80 (j + 1) } : State).regs 81 =
          c := by simp [s4, s1, c]
      have hmp : ∀ r' < n, Function.update st.mem (Nl + j) (v0 - 1) (Mp + r') =
          st.mem (Mp + r') := fun r' hr' => Function.update_of_ne (by omega) _ _
      refine ⟨by simp, by simp [s4, s1, h83], by simp [s4, s1, h84],
        fun a ha => ?_, ?_, fun r' hr' => ?_, fun r' hr' => ?_, fun r1 hr1 r2 hr2 => ?_,
        fun l hl1 hl2 => ?_, fun v hv => ?_⟩
      · rw [hm, Function.update_of_ne (by omega)]; exact hlow a ha
      · rw [hreg81]; omega
      · rw [hm, hmp r' hr', hseen r' hr']
        constructor
        · rintro ⟨v, hv, h⟩; exact ⟨v, by omega, h⟩
        · rintro ⟨v, hv, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h' | h'
          · exact ⟨v, h', h⟩
          · subst h'
            obtain ⟨v', hv', h''⟩ := (hseen r hr).1 hz
            exact ⟨v', hv', by rw [h'', ← h, ← hr_def]⟩
      · rw [hm, hmp r' hr', hreg81]; exact hle r' hr'
      · rw [hm, hm, hmp r1 hr1, hmp r2 hr2]; exact hinj r1 hr1 r2 hr2
      · rw [hreg81] at hl2
        obtain ⟨r', hr', hfr⟩ := hsur l hl1 hl2
        exact ⟨r', hr', by rw [hm, hmp r' hr']; exact hfr⟩
      · rw [hm, hm]
        have hlv : M0 (Lab + v) < n := hlab v (by omega)
        rw [hmp _ hlv]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h' | h'
        · rw [Function.update_of_ne (by omega)]; exact hnl v h'
        · subst h'; rw [Function.update_self, ← hr_def]
    · simp

theorem cBody_T (hL : CLay w n m Lab Mp Nl Q) {M1 : ℕ → ℕ} {c : ℕ}
    (hend : ∀ k < m, M1 (2 * k) < n ∧ M1 (2 * k + 1) < n) (j : ℕ) (hj : j < m) :
    Triple w p ω (JC m Nl Q M1 c j) (cBody Nl Q)
      (fun o st => o = .normal ∧ JC m Nl Q M1 c (j + 1) st) 40 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h80, h84, h81, hlow, hout⟩ := hst
  have W := hL.hW; have := hL.hL; have := hL.hM; have := hL.hN; have := hL.hE
  have hw2 : (2 : ℕ) < 2 ^ w := by omega
  obtain ⟨hu, hv⟩ := hend j hj
  have e0 : st.mem (2 * j) = M1 (2 * j) := hlow _ (by omega)
  have e1 : st.mem (2 * j + 1) = M1 (2 * j + 1) := hlow _ (by omega)
  have q0 : st.mem (Nl + M1 (2 * j)) = M1 (Nl + M1 (2 * j)) := hlow _ (by omega)
  have q1 : st.mem (Nl + M1 (2 * j + 1)) = M1 (Nl + M1 (2 * j + 1)) := hlow _ (by omega)
  have qa : ∀ (s : State) off, s.regs 80 = j → off < 2 →
      (qAddr Q off).eval w s = some (Q + 2 * j + off) := by
    intro s off h ho
    have : Q + 2 * j + off < 2 ^ w := by omega
    have : Q + 2 * j < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    have : Q < 2 ^ w := by omega
    have : off < 2 ^ w := by omega
    simp [qAddr, Expr.eval, BinOp.eval, *]
  have la : ∀ (s : State) off, s.regs 80 = j → off < 2 → s.mem (2 * j + off) < n →
      (eLab Nl off).eval w s = some (s.mem (Nl + s.mem (2 * j + off))) := by
    intro s off h ho hlt
    have : 2 * j + off < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    have : off < 2 ^ w := by omega
    have : Nl < 2 ^ w := by omega
    have : Nl + s.mem (2 * j + off) < 2 ^ w := by omega
    simp [eLab, Expr.eval, BinOp.eval, *]
  set s1 : State := { st with mem := Function.update st.mem (Q + 2 * j + 0) (M1 (Nl + M1 (2 * j))), touched := st.touch (Q + 2 * j + 0) }
  have s1lo : ∀ a < Q, s1.mem a = st.mem a := fun a ha => Function.update_of_ne (by omega) _ _
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := Q + 2 * j + 0)
      (v := M1 (Nl + M1 (2 * j))) (qa st 0 h80 (by norm_num)) ?_)
    (CCLin.T_seq (CCLin.T_store (x := Q + 2 * j + 1) (v := M1 (Nl + M1 (2 * j + 1)))
      (qa s1 1 (by simp [s1, h80]) (by norm_num)) ?_)
      (CCLin.T_fin (inc80_T (j := j) (by simp [h80]) (by omega)) ?_))) ?_
  · rw [la st 0 h80 (by norm_num) (by simp [e0, hu])]; simp [e0, q0]
  · rw [la s1 1 (by simp [s1, h80]) (by norm_num)
      (by rw [s1lo _ (by omega)]; simp [e1, hv])]
    rw [s1lo (2 * j + 1) (by omega), e1, s1lo (Nl + M1 (2 * j + 1)) (by omega), q1]
  · refine ⟨rfl, by simp, by simp [h84], by simp [h81], fun a ha => ?_, fun k hk => ?_⟩
    · simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hlow a ha
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | h'
      · obtain ⟨o0, o1⟩ := hout k h'
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact o0
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact o1
      · subst h'
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; simp
        · simp
  · simp [qAddr, eLab, Expr.size]

end Bodies

/-! ### The whole contraction -/

section Whole

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-- The postcondition: onto labels `π` at `Nl + x`, fibres the root classes, and the output array
is the edge array of `G.quotient π`. -/
def CPost (G : Multigraph (Fin n) (Fin m)) (Lab Nl Q : ℕ) (M0 : ℕ → ℕ) (st : State) : Prop :=
  ∃ c : ℕ, ∃ π : Fin n → Fin c, st.regs 81 = c ∧ (∀ x : Fin n, st.mem (Nl + x) = π x) ∧
    Function.Surjective π ∧ (∀ x y : Fin n, π x = π y ↔ M0 (Lab + x) = M0 (Lab + y)) ∧
    (∀ a < Lab + n, st.mem a = M0 a) ∧
    ∀ j : Fin m, st.mem (Q + 2 * j) = ((G.quotient π).ends j).1 ∧
      st.mem (Q + 2 * j + 1) = ((G.quotient π).ends j).2

/-- **Normalisation and contraction.** From a state holding the edge array of `G` (word addresses
`2j`, `2j + 1`) and root labels `< n` at `Lab + v`, `contractProg` halts with `CPost`. Linear
cost. -/
theorem contract_triple (G : Multigraph (Fin n) (Fin m)) {Lab Mp Nl Q : ℕ}
    (hL : CLay w n m Lab Mp Nl Q) {st0 : State} (hE : EdgesIn G st0.mem)
    (hlab : ∀ v < n, st0.mem (Lab + v) < n) :
    Triple w p ω (· = st0) (contractProg n m Lab Mp Nl Q)
      (fun o st => o = .normal ∧ CPost G Lab Nl Q st0.mem st)
      (n * 16 + n * 64 + m * 44 + 40) := by
  have W := hL.hW; have := hL.hL; have := hL.hM; have := hL.hN; have := hL.hE
  have hw1 : (1 : ℕ) < 2 ^ w := by omega
  set M0 := st0.mem
  -- phase C, from any numbered state
  have phaseC : ∀ sB, JB n m Lab Mp Nl M0 n sB →
      Triple w p ω (· = sB) (.seq (.assign 80 (.const 0))
        (.loop (.bin .lt (.reg 80) (.reg 84)) (cBody Nl Q)))
        (fun o st => o = .normal ∧ CPost G Lab Nl Q M0 st) (2 + (m * (40 + 4) + 4) + 1) := by
    intro sB hJB
    obtain ⟨g80, g83, g84, hlowB, hcn, hseen, hle, hinj, hsur, hnl⟩ := hJB
    set c := sB.regs 81
    set M1 := sB.mem
    have hendM1 : ∀ k < m, M1 (2 * k) < n ∧ M1 (2 * k + 1) < n := by
      intro k hk
      obtain ⟨e1, e2⟩ := hE ⟨k, hk⟩
      refine ⟨?_, ?_⟩
      · rw [show M1 (2 * k) = M0 (2 * k) from hlowB _ (by omega)]
        rw [show 2 * k = 2 * ((⟨k, hk⟩ : Fin m) : ℕ) from rfl, e1]; exact (G.ends ⟨k, hk⟩).1.2
      · rw [show M1 (2 * k + 1) = M0 (2 * k + 1) from hlowB _ (by omega)]
        rw [show 2 * k + 1 = 2 * ((⟨k, hk⟩ : Fin m) : ℕ) + 1 from rfl, e2]
        exact (G.ends ⟨k, hk⟩).2.2
    have hC := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := JC m Nl Q M1 c) (r := 80)
      (rb := 84) (N := m) (body := cBody Nl Q) (b := 40) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
      (fun j hj => cBody_T hL hendM1 j hj)
    set d1 : State := { sB with regs := Function.update sB.regs 80 0 }
    have hC0 : JC m Nl Q M1 c 0 d1 :=
      ⟨by simp [d1], by simp [d1, g84], by simp [d1, c], fun a _ => rfl,
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    refine CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval]))
      (triple_conseq hC (fun x hx => hx ▸ hC0) (fun o x ⟨ho, hJC⟩ => ⟨ho, ?_⟩) le_rfl)
    obtain ⟨-, -, k81, hlowC, hout⟩ := hJC
    obtain ⟨hlt, hiff, hsurj⟩ := norm_final (c := c) (fM := fun r => M1 (Mp + r))
      (lab := fun v => M0 (Lab + v)) hlab (by simpa using hseen) hle hinj hsur
    let π : Fin n → Fin c := fun x => ⟨M1 (Mp + M0 (Lab + x)) - 1, hlt x x.2⟩
    have hNl : ∀ x : Fin n, M1 (Nl + x) = π x := fun x => hnl x x.2
    refine ⟨c, π, k81, fun x => ?_, fun l => ?_, fun x y => ?_, fun a ha => ?_, fun j => ?_⟩
    · rw [hlowC _ (by have := x.2; omega)]; exact hNl x
    · obtain ⟨v, hv, h⟩ := hsurj l l.2
      exact ⟨⟨v, hv⟩, Fin.ext h⟩
    · rw [Fin.ext_iff]; exact hiff x x.2 y y.2
    · rw [hlowC _ (by omega), hlowB _ (by omega)]
    · obtain ⟨o0, o1⟩ := hout j j.2
      obtain ⟨e1, e2⟩ := hE j
      have m0 : M1 (2 * j) = (G.ends j).1 := by rw [← e1]; exact hlowB _ (by have := j.2; omega)
      have m1 : M1 (2 * j + 1) = (G.ends j).2 := by
        rw [← e2]; exact hlowB _ (by have := j.2; omega)
      refine ⟨?_, ?_⟩
      · rw [o0, m0, hNl]; rfl
      · rw [o1, m1, hNl]; rfl
  -- phase B then C, from any cleared state
  have phaseB : ∀ sA, JA n m Mp M0 n sA →
      Triple w p ω (· = sA) (.seq (.assign 80 (.const 0)) (.seq (.assign 81 (.const 0))
        (.seq (.loop (.bin .lt (.reg 80) (.reg 83)) (nBody Lab Mp Nl))
          (.seq (.assign 80 (.const 0)) (.loop (.bin .lt (.reg 80) (.reg 84)) (cBody Nl Q))))))
        (fun o st => o = .normal ∧ CPost G Lab Nl Q M0 st)
        (2 + (2 + ((n * (60 + 4) + 4) + (2 + (m * (40 + 4) + 4) + 1) + 1) + 1) + 1) := by
    intro sA hJA
    obtain ⟨h80, h83, h84, hlowA, hzA⟩ := hJA
    have hB := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := JB n m Lab Mp Nl M0) (r := 80)
      (rb := 83) (N := n) (body := nBody Lab Mp Nl) (b := 60) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
      (fun j hj => nBody_T hL hlab j hj)
    set b1 : State := { sA with regs := Function.update sA.regs 80 0 }
    set b2 : State := { b1 with regs := Function.update b1.regs 81 0 }
    have hB0 : JB n m Lab Mp Nl M0 0 b2 := by
      refine ⟨by simp [b2, b1], by simp [b2, b1, h83], by simp [b2, b1, h84], hlowA,
        by simp [b2], fun r hr => ?_, fun r hr => ?_, fun r1 hr1 r2 hr2 h1 _ => ?_,
        fun l hl1 hl2 => ?_, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
      · simp only [b2, b1]; rw [hzA r hr]; simp
      · simp only [b2, b1]; rw [hzA r hr]; exact Nat.zero_le _
      · simp only [b2, b1] at h1; exact absurd (hzA r1 hr1) h1
      · simp [b2] at hl2; omega
    exact CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval]))
      (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval]))
        (triple_seq (triple_conseq hB (fun x hx => hx ▸ hB0) (fun o x h => h) le_rfl)
          (Boruvka.lift phaseC)))
  have hA := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := JA n m Mp M0) (r := 80)
    (rb := 83) (N := n) (body := zBody Mp) (b := 12) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => zBody_T hL j hj)
  set a1 : State := { st0 with regs := Function.update st0.regs 83 n }
  set a2 : State := { a1 with regs := Function.update a1.regs 84 m }
  set a3 : State := { a2 with regs := Function.update a2.regs 80 0 }
  have hA0 : JA n m Mp M0 0 a3 :=
    ⟨by simp [a3], by simp [a3, a2, a1], by simp [a3, a2], fun a _ => rfl,
      fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  have hnw : n < 2 ^ w := by omega
  have hmw : m < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := n) (by simp [Expr.eval, hnw]))
    (CCLin.T_seq (CCLin.T_assign (v := m) (by simp [Expr.eval, hmw]))
      (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval]))
        (triple_seq (triple_conseq hA (fun x hx => hx ▸ hA0) (fun o x h => h) le_rfl)
          (Boruvka.lift phaseB))))) ?_
  simp only [Expr.size]; ring_nf; omega

/-- **The machine quotient is the mathematical quotient.** If the root labels represent
connectivity by `F`, the onto map `π` of `CPost` and the quotient map onto `CQ G F` differ by a
vertex bijection `Fin c ≃ CQ G F`; hence the output graph `G.quotient π` is
`G.quotient (Quotient.mk (jSetoid G F))` up to renaming its vertices. -/
theorem quotient_equiv (G : Multigraph (Fin n) (Fin m)) (F : Finset (Fin m)) {c : ℕ}
    (π : Fin n → Fin c) (hπ : Function.Surjective π)
    (hfib : ∀ x y, π x = π y ↔ G.Joined F x y) :
    ∃ e : Fin c ≃ ExactMinCut.Section09.CQ G F,
      ∀ x, e (π x) = Quotient.mk (ExactMinCut.Section09.jSetoid G F) x := by
  classical
  let f : Fin c → ExactMinCut.Section09.CQ G F := fun l =>
    Quotient.mk (ExactMinCut.Section09.jSetoid G F) (Function.surjInv hπ l)
  have hf : ∀ x, f (π x) = Quotient.mk (ExactMinCut.Section09.jSetoid G F) x := by
    intro x
    apply (ExactMinCut.Section09.cq_fib G F _ _).2
    exact (hfib _ _).1 (Function.surjInv_eq hπ (π x))
  have hinj : Function.Injective f := by
    intro l1 l2 h
    rw [← Function.surjInv_eq hπ l1, ← Function.surjInv_eq hπ l2, hf, hf] at h
    rw [← Function.surjInv_eq hπ l1, ← Function.surjInv_eq hπ l2]
    exact (hfib _ _).2 ((ExactMinCut.Section09.cq_fib G F _ _).1 h)
  have hsur : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := ExactMinCut.Section09.cq_surj G F q
    exact ⟨π x, hf x⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, hf⟩

end Whole

/-! ### One full level -/

section Level

open MeasureTheory ExactMinCut.Probability ExactMinCut.Section05
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section09
  ExactMinCut.Section09.ProcessProgramUF ExactMinCut.Section09.ProcessProgram
  ExactMinCut.Section08.UnionFind ExactMinCut.Section10.LevelProgram
open scoped ENNReal

variable {w : ℕ} {p : Program} {n m : ℕ}

/-- **One full level:** the level program with the root labels, then normalisation and
contraction. -/
def levelFullProg (n m K P Z A T Ev L H TO TL OR Lab Mp Nl Q : ℕ) : Stmt :=
  .seq (levelSelProg n m K P Z A T Ev L H TO TL OR Lab) (contractProg n m Lab Mp Nl Q)

/-- The output of a full level: normalised onto labels whose fibres are the components of the
selected forest `F`, and the edge array of the quotient by them. -/
def LevelOut (G : Multigraph (Fin n) (Fin m)) (F : Finset (Fin m)) (Nl Q : ℕ) (st : State) :
    Prop :=
  ∃ c : ℕ, ∃ π : Fin n → Fin c, st.regs 81 = c ∧ (∀ x : Fin n, st.mem (Nl + x) = π x) ∧
    Function.Surjective π ∧ (∀ x y, π x = π y ↔ G.Joined F x y) ∧
    ∀ j : Fin m, st.mem (Q + 2 * j) = ((G.quotient π).ends j).1 ∧
      st.mem (Q + 2 * j + 1) = ((G.quotient π).ends j).2

/-- **One full level on the machine, per bit stream.** Under the hypotheses of `levelSel_run` and
the contraction layout, `levelFullProg` halts with the uniform index `i < K` in register `60` and
`LevelOut` for the selected forest `selF G S hs M i`: the labels are onto `0, …, c − 1`, equal
exactly on the components of `selF`, and the array at `Q` is the edge array of the quotient of `G`
by those components — by `quotient_equiv`, the graph `G / CQ(selF)` of the §10 step, up to vertex
renaming. -/
theorem levelFull_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B Lab M Mp Nl Q : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L ≤ (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    {ω : ℕ → Bool} {i ni nb : ℕ} {hs : List ℕ}
    (hu : uniformU K B (shift st0.pos ω) = some (i, ni))
    (hsl : slotsReader y d L (shift (st0.pos + ni) ω) = some (hs, nb)) (hn : nb + 2 < 2 ^ w)
    (hfit : Fits S Ev T hs) :
    ∃ st' c, Run w p (levelFullProg n m K P Z A T Ev L H TO TL OR Lab Mp Nl Q) st0 ω st' c ∧
      i < K ∧ LevelOut G (selF G S hs M i) Nl Q st' ∧
      c ≤ 40 * ni + 190 * nb + (evsOf S hs).length * (evCostU n K + 60) + procConstU n m K L +
        n * (14 * Nat.log 2 n + 34) + 35 + (n * 16 + n * 64 + m * 44 + 40) + 1 := by
  have hLw : Lab + n < 2 ^ w := by
    have := hCL.hW; have := hCL.hL; have := hCL.hM; have := hCL.hN; omega
  obtain ⟨s1, c1, r1, hiK, hE, hlt, hiff, hc1⟩ := levelSel_run (p := p) (M := M) hw G S hy hd
    hin h15 hT hLay hsmall hHL hYL h64 h65 hBw hB1 hZL hLw hLM hu hsl hn hfit
  obtain ⟨k, o, st', c2, he, ⟨rfl, c, π, h81, hNl, hsurj, hfib, -, hout⟩, hc2⟩ :=
    contract_triple (p := p) (ω := ω) G hCL hE (fun v hv => hlt ⟨v, hv⟩) s1 rfl
  refine ⟨st', c1 + c2 + 1, r1.seq ⟨k, he⟩, hiK,
    ⟨c, π, h81, hNl, hsurj, fun x y => by rw [hfib, hiff], hout⟩, by linarith⟩

/-- **The law of one full level.** For every property `Q'` of (index, slot history), with `E_Q'`
the event that `levelFullProg` halts with `LevelOut` for `selF G S hs M i` for its own draws
`(i, hs)` satisfying `Q'`: `E_level[Q' ∧ Fits] ≤ P[E_Q'] + P[Bad]` and `P[E_Q'] ≤ E_level[Q']`,
with `E_level` the expectation under `levelLaw` (uniform index × slot law) and `Bad` the same event
as in `level_law` / `levelSel_law`. -/
theorem levelFull_law [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B Lab M Mp Nl Q : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLM : L ≤ (M + 1) * m) (hCL : CLay w n m Lab Mp Nl Q)
    (Q' : ℕ → List ℕ → Prop) :
    let Ev' : Set (ℕ → Bool) := {ω | ∃ st' c,
      Run w p (levelFullProg n m K P Z A T Ev L H TO TL OR Lab Mp Nl Q) st0 ω st' c ∧
        ∃ i hs n', levelR K B y d L (shift st0.pos ω) = some ((i, hs), n') ∧ Q' i hs ∧ i < K ∧
          LevelOut G (selF G S hs M i) Nl Q st'}
    let bad := Bad (levelR K B y d L) st0.pos (2 ^ w - 2)
    Probability.Ex (levelLaw S K hK0 L)
        (fun x => ({x | Q' x.1 x.2 ∧ Fits S Ev T x.2} : Set _).indicator 1 x) ≤
        coins Ev' + coins bad ∧
      coins Ev' ≤ Probability.Ex (levelLaw S K hK0 L)
        (fun x => ({x | Q' x.1 x.2} : Set _).indicator 1 x) := by
  intro Ev' bad
  have hlaw := hasLaw_levelR (L := L) S hK0 hK hy hd hm
  refine ⟨?_, ?_⟩
  · rw [← coins_outSet hlaw st0.pos (fun x => Q' x.1 x.2 ∧ Fits S Ev T x.2)]
    refine (MeasureTheory.measure_mono fun ω hω => ?_).trans
      (MeasureTheory.measure_union_le Ev' bad)
    obtain ⟨⟨i, hs⟩, n', h, hQ, hfit⟩ := hω
    by_cases hlt : n' < 2 ^ w - 2
    · left
      obtain ⟨i', ni, m2, hu, hc, rfl⟩ := bind_eq_some.1 h
      obtain ⟨hs', hsl, hx⟩ := map_eq_some.1 hc
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
      subst hx1; subst hx2
      rw [shift_shift] at hsl
      obtain ⟨st', c, hr, hiK, hout, -⟩ := levelFull_run (p := p) (M := M) hw G S hy hd hin
        h15 hT hLay hsmall hHL hYL h64 h65 hBw hB1 hZL hLM hCL hu hsl (by omega) hfit
      exact ⟨st', c, hr, _, _, ni + m2, h, hQ, hiK, hout⟩
    · right
      show ((2 ^ w - 2 : ℕ) : ENNReal) ≤ (levelR K B y d L).bits (shift st0.pos ω)
      rw [bits_of_some h]
      exact_mod_cast (not_lt.1 hlt)
  · rw [← coins_outSet hlaw st0.pos (fun x => Q' x.1 x.2)]
    refine MeasureTheory.measure_mono fun ω hω => ?_
    obtain ⟨st', c, -, i, hs, n', h, hQ, -⟩ := hω
    exact ⟨(i, hs), n', h, hQ⟩

end Level

end ExactMinCut.Section10.LevelContract

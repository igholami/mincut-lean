import Mathlib
import ExactMinCut.Model.Programs.LinPM.IterProg
import ExactMinCut.Model.Programs.LCAProgram

/-!
# The Borůvka tree of a tree on the machine, in linear time

Paper reference: §4 (linear-time tree path minima, [DRT1992, BuchsbaumEtAl2008]); the first stage
of King's reduction: the Borůvka tree of the input tree, built by iterating the machine phase
(`LinPM/TreePhase.lean`) on the contracted trees.

**The program** (`btreeProg`): `off := 0`; while `1 < k`: one phase (`phaseProg`), the record pass
(`recLoop`: the Borůvka-tree records of the current nodes), the copy-back pass (`cpLoop`: the
contracted tree becomes the next input), `off := off + k`, `k := k'`; finally the root record.

**The Borůvka tree written.** Node `off j + c` (phase `j < nph`, `c < k_j`) has parent
`off j + k_j + labF_j c = off (j + 1) + labI (j + 1) x` (for any input vertex `x` with
`labI j x = c`) at word address `TP + off j + c`, and the weight `R_j (best_j c − 1)` of the edge
its component chose at real address `TW + off j + c`; the root `off nph` is its own parent.

**Results.**
* `phase_facts`: the machine phase's outputs, read through the congruence lemmas of
  `LinPM/IterMath.lean`, are the mathematical contracted tree `phase (fo i)`.
* `body_T`: one iteration takes the phase-`i` state `St i` to `St (i + 1)`, cost
  `≤ 340 k_i + 60`.
* **`btreeProg_run`**: from the input tree (`IsTree n P0`, parents at `PA`, weights at real
  `0 … n−1`), the program halts with all records of the Borůvka tree, memory outside the work
  areas unchanged, and cost `≤ 744 n + 20` (**linear**: the phases' sizes halve,
  `IterMath.sum_k_le`).
* **`record_weight`**: the weight record of node `off j + labI j x` is `R0 (selI j x)`, the
  weight of the edge chosen in `machHier` (`LinPM/HierMach.lean`); with `record_parent` this
  identifies the written records with the Borůvka tree of `machHier`, to which King's theorem
  (`machine_king`) applies.
-/

namespace ExactMinCut.Model.Programs.LinPM

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Model.Programs.Boruvka Finset

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-! ### Register frame of the phase -/

theorem phaseProg_not_writes (r : ℕ) (hr : 35 ≤ r) : ¬ phaseProg.Writes r := by
  simp only [phaseProg, zeroJ, Boruvka.initLoop, Boruvka.initBody, incJ, bestLoop, bestBody, updS,
    labLoop, labBody, labThen, labElse, Stmt.Writes]
  simp only [false_or, or_false]
  omega

theorem triple_frame35 {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω P s Q B) (hs : ∀ r, 35 ≤ r → ¬ s.Writes r) (g : ℕ → ℕ) :
    Triple w p ω (fun st => P st ∧ ∀ r, 35 ≤ r → st.regs r = g r) s
      (fun o st => Q o st ∧ ∀ r, 35 ≤ r → st.regs r = g r) B := by
  rintro st ⟨hP, hg⟩
  obtain ⟨n, o, st', c, he, hQ, hc⟩ := h st hP
  exact ⟨n, o, st', c, he,
    ⟨hQ, fun r hr => (regs_frame r n s st o st' c he (hs r hr)).trans (hg r hr)⟩, hc⟩

/-! ### The phase's outputs -/

/-- **The machine phase computes the contracted tree.** -/
theorem phase_facts {F : Fo} (hT : IsTree F.k F.P) {PA BB LB NP NW : ℕ} {M0 : ℕ → ℕ}
    {R0 : ℕ → ℝ} (hP : ∀ c < F.k, M0 (PA + c) = F.P c) (hR : ∀ c < F.k, R0 c = F.R c)
    {st1 : State} (h : J2 F.k PA BB LB NP NW M0 R0 F.k st1) :
    st1.regs 34 = (phase F).k ∧ (∀ x < F.k, st1.mem (BB + x) = F.B x) ∧
      (∀ x < F.k, st1.mem (LB + x) = labF F.P F.B x) ∧
      (∀ c < (phase F).k, st1.mem (NP + c) = (phase F).P c ∧ st1.rmem (NW + c) = (phase F).R c) ∧
      (∀ a, (a < LB ∨ NP + F.k ≤ a) → ¬(BB ≤ a ∧ a < BB + F.k) → st1.mem a = M0 a) ∧
      (∀ a, (a < NW ∨ NW + F.k ≤ a) → st1.rmem a = R0 a) := by
  obtain ⟨-, -, -, h34, hbst, hfr, hrfr, hlab, htop⟩ := h
  have hPar : ∀ j < F.k, Par PA M0 j = F.P j := fun j hj => hP j hj
  have hB : ∀ x, Bst F.k PA M0 R0 x = F.B x := fun x =>
    bestP_congr hPar (fun j hj => hR j hj) x
  have hle : ∀ y < F.k, Par PA M0 y ≤ y := fun y hy => by rw [hPar y hy]; exact hT.le hy
  have hTop : ∀ x < F.k, (topF (Par PA M0) (Bst F.k PA M0 R0) x ↔ topF F.P F.B x) :=
    fun x hx => topF_congr hx (hle x hx) hPar (fun j _ => hB j)
  have hLab := labF_congr hle hPar (fun j _ => hB j)
  refine ⟨?_, fun x hx => by rw [hbst x hx, hB], fun x hx => by rw [hlab x hx, hLab x hx],
    fun c hc => ?_, hfr, hrfr⟩
  · rw [h34]; exact cntF_congr hTop le_rfl
  · obtain ⟨h1, h2, h3⟩ := tp_spec (k := F.k) F.B hc
    have h2' := (hTop _ h1).2 h2
    have h3' : cntF (Par PA M0) (Bst F.k PA M0 R0) (tp F.k F.P F.B c) = c := by
      rw [cntF_congr hTop h1.le]; exact h3
    obtain ⟨e1, e2⟩ := htop _ h1 h2'
    rw [h3'] at e1 e2
    have hPx : F.P (tp F.k F.P F.B c) < F.k := lt_of_le_of_lt (hT.le h1) h1
    refine ⟨?_, ?_⟩
    · rw [e1, hPar _ h1, hLab _ hPx]; rfl
    · rw [e2, hR _ h1]; rfl

/-! ### The tail of one iteration: records, copy back, counters -/

/-- `off := off + k`. -/
def addOff : Stmt := .assign 40 (.bin .add (.reg 40) (.reg 20))

/-- `k := k'`. -/
def setK : Stmt := .assign 20 (.reg 34)

/-- After the phase. -/
def tailS : Stmt := .seq zeroJ (.seq recLoop (.seq zeroJ (.seq cpLoop (.seq addOff setK))))

/-- One iteration of the outer loop. -/
def phBody : Stmt := .seq phaseProg tailS

theorem tail_T {s1 : State} {k k' off TP TW LB BB PA NP NW : ℕ}
    (hH : RecH w k off TP TW LB BB s1.mem) (hC : CpH w k' PA NP NW)
    (g20 : s1.regs 20 = k) (g23 : s1.regs 23 = BB) (g31 : s1.regs 31 = LB)
    (g40 : s1.regs 40 = off) (g41 : s1.regs 41 = TP) (g42 : s1.regs 42 = TW)
    (g30 : s1.regs 30 = PA) (g32 : s1.regs 32 = NP) (g33 : s1.regs 33 = NW) (g34 : s1.regs 34 = k')
    (hok : off + k < 2 ^ w) :
    Triple w p ω (· = s1) tailS
      (fun o s => o = .normal ∧ s.regs 20 = k' ∧ s.regs 40 = off + k ∧
        (∀ r, r ≠ 26 → r ≠ 20 → r ≠ 40 → s.regs r = s1.regs r) ∧
        s.mem = cpM PA NP k' (recM TP off k LB k s1.mem) ∧
        s.rmem = cpR NW k' (recR TW off BB k s1.mem s1.rmem)) (k * 44 + k' * 26 + 30) := by
  have hw := hH.hw
  have z1 : Triple w p ω (· = s1) zeroJ (fun o s => o = .normal ∧ (s.regs 26 = 0 ∧
      (∀ r, r ≠ 26 → s.regs r = s1.regs r) ∧ s.mem = s1.mem ∧ s.rmem = s1.rmem)) 2 :=
    CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval]))
      ⟨rfl, by simp, fun r hr => by simp [Function.update_of_ne hr], rfl, rfl⟩
  have t2 := recLoop_run (w := w) (p := p) (ω := ω) (G := s1.regs) (R0 := s1.rmem) hH
    ⟨g20, g23, g31, g40, g41, g42⟩
  have z2 : Triple w p ω (fun s => (∀ r, r ≠ 26 → s.regs r = s1.regs r) ∧
      s.mem = recM TP off k LB k s1.mem ∧ s.rmem = recR TW off BB k s1.mem s1.rmem) zeroJ
      (fun o s => o = .normal ∧ (s.regs 26 = 0 ∧ (∀ r, r ≠ 26 → s.regs r = s1.regs r) ∧
        s.mem = recM TP off k LB k s1.mem ∧ s.rmem = recR TW off BB k s1.mem s1.rmem)) 2 :=
    lift fun s ⟨hr, hm, hrm⟩ => CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval]))
      ⟨rfl, by simp, fun r hr' => by simp [Function.update_of_ne hr', hr r hr'], hm, hrm⟩
  have t4 := cpLoop_run (w := w) (p := p) (ω := ω) (G := s1.regs)
    (M0 := recM TP off k LB k s1.mem) (R0 := recR TW off BB k s1.mem s1.rmem) hC
    ⟨g30, g32, g33, g34⟩
  have t5 : Triple w p ω (fun s => (∀ r, r ≠ 26 → s.regs r = s1.regs r) ∧
      s.mem = cpM PA NP k' (recM TP off k LB k s1.mem) ∧
      s.rmem = cpR NW k' (recR TW off BB k s1.mem s1.rmem)) (.seq addOff setK)
      (fun o s => o = .normal ∧ s.regs 20 = k' ∧ s.regs 40 = off + k ∧
        (∀ r, r ≠ 26 → r ≠ 20 → r ≠ 40 → s.regs r = s1.regs r) ∧
        s.mem = cpM PA NP k' (recM TP off k LB k s1.mem) ∧
        s.rmem = cpR NW k' (recR TW off BB k s1.mem s1.rmem)) 7 := by
    refine lift fun s ⟨hr, hm, hrm⟩ => ?_
    have r20 : s.regs 20 = k := by rw [hr 20 (by omega), g20]
    have r40 : s.regs 40 = off := by rw [hr 40 (by omega), g40]
    have r34 : s.regs 34 = k' := by rw [hr 34 (by omega), g34]
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := off + k) ?_)
      (CCLin.T_fin (CCLin.T_assign (v := k') ?_) ?_)) ?_
    · simp [Expr.eval, BinOp.eval, r20, r40, hok]
    · simp [Expr.eval, r34]
    · refine ⟨rfl, by simp, by simp, fun r h1 h2 h3 => ?_, hm, hrm⟩
      simp [Function.update_of_ne h2, Function.update_of_ne h3, hr r h1]
    · simp [Expr.size]
  have hall := triple_seq z1 (triple_seq t2 (triple_seq z2 (triple_seq t4 t5)))
  refine triple_conseq hall (fun s hs => hs) (fun o s h => h) ?_
  omega

/-! ### The phase-start state -/

section State

variable (n : ℕ) (P0 : ℕ → ℕ) (R0 : ℕ → ℝ) (PA BB LB NP NW TP TW : ℕ) (Mi : ℕ → ℕ) (Ri : ℕ → ℝ)

/-- The machine state at the start of phase `i`. -/
structure St (i : ℕ) (st : State) : Prop where
  r20 : st.regs 20 = (fo n P0 R0 i).k
  r23 : st.regs 23 = BB
  r30 : st.regs 30 = PA
  r31 : st.regs 31 = LB
  r32 : st.regs 32 = NP
  r33 : st.regs 33 = NW
  r40 : st.regs 40 = off n P0 R0 i
  r41 : st.regs 41 = TP
  r42 : st.regs 42 = TW
  cur : ∀ c < (fo n P0 R0 i).k, st.mem (PA + c) = (fo n P0 R0 i).P c ∧
    st.rmem c = (fo n P0 R0 i).R c
  recs : ∀ j < i, ∀ c < (fo n P0 R0 j).k,
    st.mem (TP + off n P0 R0 j + c) =
        off n P0 R0 j + (fo n P0 R0 j).k + labF (fo n P0 R0 j).P (fo n P0 R0 j).B c ∧
      st.rmem (TW + off n P0 R0 j + c) = (fo n P0 R0 j).R ((fo n P0 R0 j).B c - 1)
  fr : ∀ a, (a < PA ∨ TP + 2 * n + 1 ≤ a) → st.mem a = Mi a
  frR : ∀ a, ((n ≤ a ∧ a < NW) ∨ TW + 2 * n ≤ a) → st.rmem a = Ri a

/-- The memory layout. -/
structure BL (w : ℕ) : Prop where
  tl : TL w n PA BB LB NP NW
  hTP0 : NP + n ≤ TP
  hTP : TP + 2 * n + 1 < 2 ^ w
  hTW0 : NW + n ≤ TW
  hTW : TW + 2 * n < 2 ^ w
  h3n : 3 * n < 2 ^ w

end State

lemma off_mono {n : ℕ} {P0 : ℕ → ℕ} {R0 : ℕ → ℝ} {i j : ℕ} (h : i ≤ j) :
    off n P0 R0 i ≤ off n P0 R0 j :=
  sum_le_sum_of_subset (range_subset_range.2 h)

/-- **One iteration.** -/
theorem body_T {n : ℕ} {P0 : ℕ → ℕ} {R0 : ℕ → ℝ} {PA BB LB NP NW TP TW : ℕ} {Mi : ℕ → ℕ}
    {Ri : ℕ → ℝ} (hT : IsTree n P0) (hL : BL n PA BB LB NP NW TP TW w) {i : ℕ}
    (hi : i < nph n P0 R0) :
    Triple w p ω (St n P0 R0 PA BB LB NP NW TP TW Mi Ri i) phBody
      (fun o st => o = .normal ∧ St n P0 R0 PA BB LB NP NW TP TW Mi Ri (i + 1) st)
      (340 * (fo n P0 R0 i).k + 60) := by
  refine lift fun st hst => ?_
  have I := inv_all (R0 := R0) hT i
  have hTi := I.tree
  have hkn := k_le (R0 := R0) hT i
  have hk1 := k_pos (R0 := R0) hT i
  have hoff := off_add_le (R0 := R0) hT hi.le
  have hk'k : (fo n P0 R0 (i + 1)).k ≤ (fo n P0 R0 i).k := cntF_le _
  have tl := hL.tl
  have := tl.hPA; have := tl.hBB; have := tl.hLB; have := tl.hNP; have := tl.hk; have := tl.hNW
  have := hL.hTP0; have := hL.hTP; have := hL.hTW0; have := hL.hTW; have := hL.h3n
  set F := fo n P0 R0 i with hF
  set k := F.k with hk
  set o := off n P0 R0 i with ho
  have hTL : TL w k PA BB LB NP NW := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hParle : ∀ x < k, Par PA st.mem x ≤ x := fun x hx => by
    show st.mem (PA + x) ≤ x
    rw [(hst.cur x hx).1]; exact hTi.le hx
  have t1 := triple_frame35 (phaseProg_run (w := w) (p := p) (ω := ω) (M0 := st.mem)
    (R0 := st.rmem) hTL hParle) phaseProg_not_writes st.regs
  refine triple_cost_mono (triple_seq (M := fun s => J2 k PA BB LB NP NW st.mem st.rmem k s ∧
      ∀ r, 35 ≤ r → s.regs r = st.regs r)
    (triple_conseq t1 (fun s hs => ?_) (fun o s h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl)
    (lift (B := k * 44 + (phase F).k * 26 + 30) fun s1 hs1 => ?_)) ?_
  · subst hs
    exact ⟨⟨⟨hst.r20, hst.r23, hst.r30, hst.r31, hst.r32, hst.r33⟩, rfl, rfl⟩, fun _ _ => rfl⟩
  · obtain ⟨hJ2, hr35⟩ := hs1
    have hBs := hJ2.1
    obtain ⟨g20, g23, g30, g31, g32, g33⟩ := hBs
    obtain ⟨h34, hbest, hlab, hnew, hfr1, hrfr1⟩ :=
      phase_facts hTi (fun c hc => (hst.cur c hc).1) (fun c hc => (hst.cur c hc).2) hJ2
    have g40 : s1.regs 40 = o := by rw [hr35 40 (by omega)]; exact hst.r40
    have g41 : s1.regs 41 = TP := by rw [hr35 41 (by omega)]; exact hst.r41
    have g42 : s1.regs 42 = TW := by rw [hr35 42 (by omega)]; exact hst.r42
    have hBk : ∀ c < k, F.B c ≤ k := fun c _ => bestP_le (EU := fun c => c) (EV := F.P) (R := F.R) k c
    have hH : RecH w k o TP TW LB BB s1.mem := by
      refine ⟨by omega, by omega, by omega, by omega, by omega, fun c hc => ?_, fun c hc => ?_,
        fun c hc => ?_⟩
      · rw [hlab c hc]
        have := labF_lt F.B hTi hc
        have : cntF F.P F.B k ≤ k := cntF_le _
        omega
      · rw [hbest c hc]; exact hBk c hc
      · rw [hbest c hc]; have := hBk c hc; omega
    have hC : CpH w (phase F).k PA NP NW := ⟨by omega, by
      have : (phase F).k ≤ k := cntF_le _
      omega, by have : (phase F).k ≤ k := cntF_le _; omega, by
      have : (phase F).k ≤ k := cntF_le _; omega, by have : (phase F).k ≤ k := cntF_le _; omega⟩
    refine triple_conseq (tail_T hH hC g20 g23 g31 g40 g41 g42 g30 g32 g33 h34 (by omega))
      (fun s hs => hs) (fun oc s ⟨hoc, s20, s40, sr, sm, srm⟩ => ⟨hoc, ?_⟩) le_rfl
    have hk' : (phase F).k ≤ k := cntF_le _
    have hfo : fo n P0 R0 (i + 1) = phase F := rfl
    -- word reads through the two passes
    have memA : ∀ a, ¬(PA ≤ a ∧ a < PA + (phase F).k) →
        ¬(TP + o ≤ a ∧ a < TP + o + k) → s.mem a = s1.mem a := by
      intro a h1 h2; rw [sm]; unfold cpM recM; rw [ite_eq_right h1, ite_eq_right h2]
    have rmemA : ∀ a, ¬(a < (phase F).k) → ¬(TW + o ≤ a ∧ a < TW + o + k) →
        s.rmem a = s1.rmem a := by
      intro a h1 h2; rw [srm]; unfold cpR recR; rw [ite_eq_right h1, ite_eq_right h2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, fun j hj c hc => ?_,
      fun a ha => ?_, fun a ha => ?_⟩
    · rw [s20, hfo]
    · rw [sr 23 (by omega) (by omega) (by omega), g23]
    · rw [sr 30 (by omega) (by omega) (by omega), g30]
    · rw [sr 31 (by omega) (by omega) (by omega), g31]
    · rw [sr 32 (by omega) (by omega) (by omega), g32]
    · rw [sr 33 (by omega) (by omega) (by omega), g33]
    · rw [s40, off_succ]
    · rw [sr 41 (by omega) (by omega) (by omega), g41]
    · rw [sr 42 (by omega) (by omega) (by omega), g42]
    · rw [hfo] at hc ⊢
      refine ⟨?_, ?_⟩
      · rw [sm]; unfold cpM; rw [ite_eq_left (by omega), show PA + c - PA = c by omega]
        unfold recM; rw [ite_eq_right (by omega)]
        exact (hnew c hc).1
      · rw [srm]; unfold cpR; rw [ite_eq_left hc]
        unfold recR; rw [ite_eq_right (by omega)]
        exact (hnew c hc).2
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hji
      · have hoj := off_mono (n := n) (P0 := P0) (R0 := R0) (show j + 1 ≤ i by omega)
        rw [off_succ] at hoj
        obtain ⟨e1, e2⟩ := hst.recs j hj c hc
        refine ⟨?_, ?_⟩
        · rw [memA _ (by omega) (by omega), hfr1 _ (Or.inr (by omega)) (by omega), e1]
        · rw [rmemA _ (by omega) (by omega), hrfr1 _ (Or.inr (by omega)), e2]
      · rw [hji] at hc ⊢
        change c < k at hc
        change s.mem (TP + o + c) = o + k + labF F.P F.B c ∧ s.rmem (TW + o + c) = F.R (F.B c - 1)
        refine ⟨?_, ?_⟩
        · rw [sm]; unfold cpM; rw [ite_eq_right (by omega)]
          unfold recM; rw [ite_eq_left (by omega), show TP + o + c - (TP + o) = c by omega,
            hlab c hc]
        · rw [srm]; unfold cpR; rw [ite_eq_right (by omega)]
          unfold recR; rw [ite_eq_left (by omega), show TW + o + c - (TW + o) = c by omega,
            hbest c hc]
          have hb := hBk c hc
          rw [hrfr1 _ (Or.inl (by omega))]
          exact (hst.cur (F.B c - 1) (show F.B c - 1 < k by omega)).2
    · rw [memA _ (by omega) (by omega), hfr1 _ (by omega) (by omega)]
      exact hst.fr a ha
    · rw [rmemA _ (by omega) (by omega), hrfr1 _ (by omega)]
      exact hst.frR a ha
  · show 262 * k + 30 + (k * 44 + (phase F).k * 26 + 30) + 1 ≤ 340 * k + 60
    have : (phase F).k ≤ k := cntF_le _
    omega

/-! ### The whole program -/

/-- The outer loop. -/
def btLoop : Stmt := .loop (.bin .lt (.const 1) (.reg 20)) phBody

/-- **The Borůvka tree of a tree.** -/
def btreeProg : Stmt :=
  .seq (.assign 40 (.const 0)) (.seq btLoop (.store (.bin .add (.reg 41) (.reg 40)) (.reg 40)))

/-- The outer loop: from phase `0` to phase `nph`. -/
theorem btLoop_run {n : ℕ} {P0 : ℕ → ℕ} {R0 : ℕ → ℝ} {PA BB LB NP NW TP TW : ℕ} {Mi : ℕ → ℕ}
    {Ri : ℕ → ℝ} (hT : IsTree n P0) (hL : BL n PA BB LB NP NW TP TW w) :
    Triple w p ω (St n P0 R0 PA BB LB NP NW TP TW Mi Ri 0) btLoop
      (fun o st => o = .normal ∧ St n P0 R0 PA BB LB NP NW TP TW Mi Ri (nph n P0 R0) st)
      (744 * n + 4) := by
  have hw : 1 < 2 ^ w := by have := hL.h3n; have := hT.pos; omega
  set N := nph n P0 R0 with hN
  have h := LCA.triple_loop_var (w := w) (p := p) (ω := ω)
    (I := fun r st => r ≤ N ∧ St n P0 R0 PA BB LB NP NW TP TW Mi Ri (N - r) st)
    (e := .bin .lt (.const 1) (.reg 20)) (body := phBody)
    (b := fun r => 340 * (fo n P0 R0 (N - (r + 1))).k + 60)
    (fun r st ⟨hr, hs⟩ => ⟨1, by
      have h2 := (nph_spec (R0 := R0) hT).2 (N - (r + 1)) (by omega)
      have hk1 : 1 < (fo n P0 R0 (N - (r + 1))).k := by omega
      simp [Expr.eval, BinOp.eval, hs.r20, hw, hk1], one_ne_zero⟩)
    (fun st ⟨_, hs⟩ => by
      have h1 := (nph_spec (R0 := R0) hT).1
      rw [← hN] at h1
      have h20 := hs.r20
      rw [Nat.sub_zero, h1] at h20
      simp [Expr.eval, BinOp.eval, h20, hw])
    (fun r => by
      refine lift fun st ⟨hr, hs⟩ => ?_
      have hb := body_T (w := w) (p := p) (ω := ω) (R0 := R0) (Mi := Mi) (Ri := Ri) hT hL
        (i := N - (r + 1)) (by omega)
      have e : N - (r + 1) + 1 = N - r := by omega
      rw [e] at hb
      exact triple_conseq hb (fun x hx => hx ▸ hs) (fun o x ⟨ho, hx⟩ => ⟨ho, by omega, hx⟩)
        le_rfl) N
  refine triple_conseq h (fun st hst => ⟨le_rfl, by simpa using hst⟩)
    (fun o st ⟨ho, _, hx⟩ => ⟨ho, by simpa using hx⟩) ?_
  -- the cost
  have hsum : ∑ j ∈ range N, (340 * (fo n P0 R0 (N - (j + 1))).k + 60 + 3 + 1) =
      ∑ j ∈ range N, (340 * (fo n P0 R0 j).k + 64) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj
    rw [show N - (N - 1 - j + 1) = j by omega]
  simp only [Expr.size]
  rw [show (1 + 1 + 1 : ℕ) = 3 by rfl, hsum, sum_add_distrib, ← mul_sum]
  have h1 := sum_k_le (R0 := R0) hT
  have h2 := nph_le (R0 := R0) hT
  simp only [sum_const, card_range, smul_eq_mul]
  rw [← hN] at h1 h2
  omega

/-- The precondition of the program. -/
structure Pre (n : ℕ) (P0 : ℕ → ℕ) (R0 : ℕ → ℝ) (PA BB LB NP NW TP TW : ℕ) (st : State) : Prop where
  r20 : st.regs 20 = n
  r23 : st.regs 23 = BB
  r30 : st.regs 30 = PA
  r31 : st.regs 31 = LB
  r32 : st.regs 32 = NP
  r33 : st.regs 33 = NW
  r41 : st.regs 41 = TP
  r42 : st.regs 42 = TW
  inp : ∀ c < n, st.mem (PA + c) = P0 c ∧ st.rmem c = R0 c

/-- **The Borůvka tree of a tree on the machine, in linear time.** From the input tree
(`IsTree n P0`: parents at word `PA + c`, weights at real `c`) and the layout `BL`, `btreeProg`
halts with, for every phase `j < nph` and node `c < k_j`: the parent record
`off j + k_j + labF_j c` at `TP + off j + c` and the weight record `R_j (best_j c − 1)` at real
`TW + off j + c`; the root record `off nph` at `TP + off nph`; word memory below `PA` and real
memory in `[n, NW)` unchanged. Cost `≤ 744 n + 20`. -/
theorem btreeProg_run {n : ℕ} {P0 : ℕ → ℕ} {R0 : ℕ → ℝ} {PA BB LB NP NW TP TW : ℕ}
    (hT : IsTree n P0) (hL : BL n PA BB LB NP NW TP TW w) {st0 : State}
    (h0 : Pre n P0 R0 PA BB LB NP NW TP TW st0) :
    Triple w p ω (· = st0) btreeProg
      (fun o st => o = .normal ∧
        (∀ j < nph n P0 R0, ∀ c < (fo n P0 R0 j).k,
          st.mem (TP + off n P0 R0 j + c) =
              off n P0 R0 j + (fo n P0 R0 j).k + labF (fo n P0 R0 j).P (fo n P0 R0 j).B c ∧
            st.rmem (TW + off n P0 R0 j + c) = (fo n P0 R0 j).R ((fo n P0 R0 j).B c - 1)) ∧
        st.mem (TP + off n P0 R0 (nph n P0 R0)) = off n P0 R0 (nph n P0 R0) ∧
        (∀ a < PA, st.mem a = st0.mem a) ∧
        (∀ a, n ≤ a → a < NW → st.rmem a = st0.rmem a))
      (744 * n + 20) := by
  have hw : 1 < 2 ^ w := by have := hL.h3n; have := hT.pos; omega
  have hTP := hL.hTP
  have tl := hL.tl
  have := tl.hPA; have := tl.hBB; have := tl.hLB; have := hL.hTP0
  have hoffN := off_add_le (R0 := R0) hT (le_refl (nph n P0 R0))
  have b1 : TP < 2 ^ w := by omega
  have b2 : TP + off n P0 R0 (nph n P0 R0) < 2 ^ w := by omega
  set st1 : State := { st0 with regs := Function.update st0.regs 40 0 } with hst1
  have hS0 : St n P0 R0 PA BB LB NP NW TP TW st0.mem st0.rmem 0 st1 := by
    have u : ∀ r, r ≠ 40 → st1.regs r = st0.regs r := fun r hr => by
      simp [st1, Function.update_of_ne hr]
    refine ⟨by rw [u 20 (by omega), h0.r20]; rfl, by rw [u 23 (by omega), h0.r23],
      by rw [u 30 (by omega), h0.r30], by rw [u 31 (by omega), h0.r31],
      by rw [u 32 (by omega), h0.r32], by rw [u 33 (by omega), h0.r33], by simp [st1, off],
      by rw [u 41 (by omega), h0.r41], by rw [u 42 (by omega), h0.r42],
      fun c hc => h0.inp c hc, fun j hj => absurd hj (Nat.not_lt_zero _), fun a _ => rfl,
      fun a _ => rfl⟩
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval]))
    (triple_seq (triple_conseq (btLoop_run (w := w) (p := p) (ω := ω) (R0 := R0) hT hL)
      (fun s hs => by rw [hs]; exact hS0) (fun o s h => h) le_rfl) (lift (B := 5) fun s hs => ?_))) ?_
  · have hst := hs
    have hv : (Expr.bin .add (.reg 41) (.reg 40)).eval w s =
        some (TP + off n P0 R0 (nph n P0 R0)) := by
      simp [Expr.eval, BinOp.eval, hst.r41, hst.r40, b2]
    refine CCLin.T_fin (CCLin.T_store hv (v := off n P0 R0 (nph n P0 R0))
      (by simp [Expr.eval, hst.r40])) ⟨rfl, fun j hj c hc => ?_, by simp, fun a ha => ?_,
        fun a h1 h2 => ?_⟩
    · obtain ⟨e1, e2⟩ := hst.recs j hj c hc
      have hoj := off_mono (n := n) (P0 := P0) (R0 := R0) (show j + 1 ≤ nph n P0 R0 by omega)
      rw [off_succ] at hoj
      refine ⟨?_, e2⟩
      simp only []
      rw [Function.update_of_ne (by omega)]; exact e1
    · simp only []
      rw [Function.update_of_ne (by omega)]; exact hst.fr a (Or.inl ha)
    · exact hst.frR a (Or.inl ⟨h1, h2⟩)
  · simp [Expr.size]; omega

/-! ### The records are the Borůvka tree of `machHier` -/

/-- **Weight records are the chosen edges' weights.** For a phase `j < nph` and an input vertex
`x`, the weight record of node `off j + labI j x` is the weight of `selI j x`, the edge chosen by
`x`'s phase-`j` component in `machHier`. -/
theorem record_weight {n : ℕ} {P0 : ℕ → ℕ} {R0 : ℕ → ℝ} (hT : IsTree n P0) {j : ℕ}
    (hj : j < nph n P0 R0) (x : Fin n) :
    (fo n P0 R0 j).R ((fo n P0 R0 j).B (labI n P0 R0 j x) - 1) = R0 (selI R0 hT j x) := by
  have I := inv_all (R0 := R0) hT j
  have hk2 := (nph_spec (R0 := R0) hT).2 j hj
  set c := labI n P0 R0 j x with hc
  have hck : c < (fo n P0 R0 j).k := I.lab_lt x x.2
  -- `c` has an incident edge
  have hat : ∃ d < (fo n P0 R0 j).k, AtV (fun c => c) (fo n P0 R0 j).P d c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have h1 := I.tree.lt 1 (by omega) one_pos
      exact ⟨1, by omega, by dsimp only; omega, Or.inr (by omega)⟩
    · exact ⟨c, hck, (I.tree.ne_of_pos hck h0).symm, Or.inl rfl⟩
  obtain ⟨d, hd, hatd⟩ := hat
  rcases bestP_spec (EU := fun c => c) (EV := (fo n P0 R0 j).P) (R := (fo n P0 R0 j).R)
      (fo n P0 R0 j).k c with ⟨-, hno⟩ | ⟨j', hj', hb, hat', -⟩
  · exact absurd hatd (hno d hd)
  · have hb' : (fo n P0 R0 j).B c = j' + 1 := hb
    have hj0 : 0 < j' := I.tree.pos_of_ne (Ne.symm hat'.1)
    obtain ⟨o1, -, -, -, o5⟩ := I.orig j' hj' hj0
    have hsel : ((selI R0 hT j x : Fin n) : ℕ) = origI n P0 R0 j j' := by
      unfold selI
      have : origI n P0 R0 j ((fo n P0 R0 j).B (labI n P0 R0 j x) - 1) < n := by
        rw [← hc, hb', Nat.add_sub_cancel]; exact o1
      simp only [this, ↓reduceDIte]
      rw [← hc, hb', Nat.add_sub_cancel]
    rw [hb', Nat.add_sub_cancel, o5, hsel]

/-- **Parent records are the next phase's labels.** -/
theorem record_parent {n : ℕ} {P0 : ℕ → ℕ} {R0 : ℕ → ℝ} {j : ℕ} (x : ℕ) :
    off n P0 R0 j + (fo n P0 R0 j).k +
        labF (fo n P0 R0 j).P (fo n P0 R0 j).B (labI n P0 R0 j x) =
      off n P0 R0 (j + 1) + labI n P0 R0 (j + 1) x := by
  rw [off_succ]; rfl

end

end ExactMinCut.Model.Programs.LinPM

import Mathlib
import ExactMinCut.Model.Programs.KKTNode4

/-!
# Compacted-list KKT node, part 5: data-dependent lengths and two Borůvka rounds

The list passes of `KKTNode`–`KKTNode4` load their list length `M` (and the vertex bound `n'`) as
program constants. In the recursion these sizes are data: a child list's length is only known at
run time (register 57 after a filter pass). This file makes the passes read their sizes from
registers and chains two Borůvka rounds.

* **Execution agreement** (`Sim`): two statements agree on a set of states when every fuel gives
  the same result. Agreement is closed under `seq` (`sim_seq`) and transfers triples
  (`triple_of_sim`). `.assign r (.const M)` and `.assign r (.reg s)` agree when register `s`
  holds `M < 2 ^ w` (`sim_assign`): both evaluate to `M` and have size 1.
* **Register-length passes**: `adaptProgR`, `recProgR`, `filtProgR` (hence `compListR`) and the
  register load `setKR` read the length from register 201 and the vertex bound from register 200.
  `round1R` is `round1` built from them; `round1R_triple` is `round1_triple` for it, with the two
  registers preserved.
* **Copy pass** (`copyList`): copies a list whose length is in register 201, keeping every entry
  (`copyList_triple`).
* **Length bound** (`RepL.length_le`): a child list is no longer than its parent.
* **Two rounds** (`round2R`, `round2R_triple`): round 1 from `L` to `O`, copy the child back to
  `L`, round 2 from `L` to `O`. The flags at `FL` gain exactly `KKTRec.boruvka2Sel G w B Y`, the
  list at `O` represents `(B ∪ boruvka2Sel, Y \ boruvka2Sel)`, and the cost is at most
  `732 n' + 2792 M + 500`, linear in the node size.

Hypothesis (inherited from `round1_triple`): the weights are injective.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTFull (eval_bin eval_load eval_const)
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### Execution agreement -/

section Sim

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `s` and `s'` have identical executions, at every fuel, from every state satisfying `I`. -/
def Sim (w : ℕ) (p : Program) (ω : ℕ → Bool) (I : State → Prop) (s s' : Stmt) : Prop :=
  ∀ st, I st → ∀ n, exec w p ω n s st = exec w p ω n s' st

theorem sim_refl (I : State → Prop) (s : Stmt) : Sim w p ω I s s := fun _ _ _ => rfl

theorem sim_trans {I : State → Prop} {a b c : Stmt} (h₁ : Sim w p ω I a b)
    (h₂ : Sim w p ω I b c) : Sim w p ω I a c := fun st hI n => (h₁ st hI n).trans (h₂ st hI n)

theorem sim_mono {I I' : State → Prop} {s s' : Stmt} (h : Sim w p ω I s s')
    (hI : ∀ st, I' st → I st) : Sim w p ω I' s s' := fun st h' n => h st (hI st h') n

theorem sim_seq_left {I : State → Prop} {s s' t : Stmt} (h : Sim w p ω I s s') :
    Sim w p ω I (.seq s t) (.seq s' t) := by
  intro st hI n
  rcases n with _ | n
  · rfl
  · rw [exec_seq_eq, exec_seq_eq, h st hI n]

theorem sim_seq_right {I J : State → Prop} {s t t' : Stmt}
    (hJ : ∀ st, I st → ∀ n st' c, exec w p ω n s st = some (.normal, st', c) → J st')
    (ht : Sim w p ω J t t') : Sim w p ω I (.seq s t) (.seq s t') := by
  intro st hI n
  rcases n with _ | n
  · rfl
  · rw [exec_seq_eq, exec_seq_eq]
    cases h : exec w p ω n s st with
    | none => rfl
    | some r =>
      obtain ⟨o, st', c⟩ := r
      cases o with
      | returned v => rfl
      | normal => simp only; rw [ht st' (hJ st hI n st' c h) n]

/-- Agreement of sequences. -/
theorem sim_seq {I J : State → Prop} {s s' t t' : Stmt} (hs : Sim w p ω I s s')
    (hJ : ∀ st, I st → ∀ n st' c, exec w p ω n s' st = some (.normal, st', c) → J st')
    (ht : Sim w p ω J t t') : Sim w p ω I (.seq s t) (.seq s' t') :=
  sim_trans (sim_seq_left hs) (sim_seq_right hJ ht)

theorem sim_assign {I : State → Prop} {r : ℕ} {e e' : Expr}
    (he : ∀ st, I st → e.eval w st = e'.eval w st) (hs : e.size = e'.size) :
    Sim w p ω I (.assign r e) (.assign r e') := by
  intro st hI n
  rcases n with _ | n
  · rfl
  · simp only [exec]; rw [he st hI, hs]

/-- **Agreement transfers triples.** -/
theorem triple_of_sim {P I : State → Prop} {s s' : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Sim w p ω I s s') (hPI : ∀ st, P st → I st) (ht : Triple w p ω P s Q B) :
    Triple w p ω P s' Q B := by
  intro st hP
  obtain ⟨n, o, st', c, he, hQ, hc⟩ := ht st hP
  exact ⟨n, o, st', c, by rw [← h st (hPI st hP) n]; exact he, hQ, hc⟩

/-- A statement that does not write registers 200 and 201 keeps them. -/
def Keeps (s : Stmt) : Prop := ¬ s.Writes 200 ∧ ¬ s.Writes 201

/-- The register invariant: register 200 holds `n'`, register 201 holds `M`, both words. -/
def RegI (w n' M : ℕ) (st : State) : Prop :=
  st.regs 200 = n' ∧ st.regs 201 = M ∧ n' < 2 ^ w ∧ M < 2 ^ w

theorem keeps_regI {s : Stmt} (hs : Keeps s) {n' M : ℕ} :
    ∀ st, RegI w n' M st → ∀ n st' c, exec w p ω n s st = some (.normal, st', c) →
      RegI w n' M st' := by
  intro st hI n st' c h
  obtain ⟨h0, h1, h2, h3⟩ := hI
  exact ⟨(regs_frame 200 n s st _ st' c h hs.1).trans h0,
    (regs_frame 201 n s st _ st' c h hs.2).trans h1, h2, h3⟩

/-- Triples with the two registers carried along. -/
theorem triple_keeps {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (S0 : State) (hs : Keeps s) (ht : Triple w p ω (· = S0) s Q B) :
    Triple w p ω (· = S0) s (fun o st => Q o st ∧ st.regs 200 = S0.regs 200 ∧
      st.regs 201 = S0.regs 201) B := by
  intro st hst
  obtain ⟨n, o, st', c, he, hQ, hc⟩ := ht st hst
  subst hst
  exact ⟨n, o, st', c, he, ⟨hQ, regs_frame 200 n s st o st' c he hs.1,
    regs_frame 201 n s st o st' c he hs.2⟩, hc⟩

/-- The head pattern `r₁ := c₀; r₂ := M; t` against `r₁ := c₀; r₂ := reg src; t`. -/
theorem sim_head2 {r₁ r₂ src c₀ M : ℕ} {t : Stmt} (h1 : r₁ ≠ src) :
    Sim w p ω (fun st => st.regs src = M ∧ M < 2 ^ w)
      (.seq (.assign r₁ (.const c₀)) (.seq (.assign r₂ (.const M)) t))
      (.seq (.assign r₁ (.const c₀)) (.seq (.assign r₂ (.reg src)) t)) := by
  refine sim_seq_right (J := fun st => st.regs src = M ∧ M < 2 ^ w) ?_
    (sim_seq_left (sim_assign (fun st h => by simp [Expr.eval, h.1, h.2]) rfl))
  intro st hI n st' c h
  refine ⟨(regs_frame src n _ st _ st' c h (by simp [Stmt.Writes, h1])).trans hI.1, hI.2⟩

end Sim

/-! ### Register-length passes -/

section RegLen

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The adaptor with its length in register 201. -/
def adaptProgR (L A RB : ℕ) : Stmt :=
  .seq (.assign 70 (.const 0)) (.seq (.assign 71 (.reg 201))
    (.loop (.bin .lt (.reg 70) (.reg 71)) (adBody L A RB)))

/-- The recording pass with its length in register 201. -/
def recProgR (L FL : ℕ) : Stmt :=
  .seq (.assign 72 (.const 0)) (.seq (.assign 73 (.reg 201))
    (.loop (.bin .lt (.reg 72) (.reg 73)) (recBody L FL)))

/-- The filter-append loop with its length in register 201. -/
def filtProgR (pre : Stmt) (O : ℕ) : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 51 (.reg 201)) (.seq (.assign 57 (.const 0))
    (.loop (.bin .lt (.reg 50) (.reg 51)) (.seq pre (tailS O)))))

/-- The contraction pass with its length in register 201. -/
def compListR (L P O : ℕ) : Stmt := filtProgR (compPre L P) O

/-- The Borůvka register load with `n'` from register 200 and the length from register 201. -/
def setKR (Bc Bb Co A : ℕ) : Stmt :=
  .seq (.assign 20 (.reg 200)) (.seq (.assign 21 (.reg 201))
    (setK [(22, Bc), (23, Bb), (24, Co), (25, A), (9, 0)]))

/-- **One round with run-time sizes.** -/
def round1R (L A RB Bc Bb Co FL O : ℕ) : Stmt :=
  .seq (adaptProgR L A RB) (.seq (setKR Bc Bb Co A) (.seq Boruvka.boruvkaStep
    (.seq (recProgR L FL) (compListR L Bc O))))

theorem sim_adapt {L A RB M : ℕ} :
    Sim w p ω (fun st => st.regs 201 = M ∧ M < 2 ^ w) (adaptProg L A RB M) (adaptProgR L A RB) :=
  sim_head2 (by norm_num)

theorem sim_rec {L FL M : ℕ} :
    Sim w p ω (fun st => st.regs 201 = M ∧ M < 2 ^ w) (recProg L FL M) (recProgR L FL) :=
  sim_head2 (by norm_num)

theorem sim_filt {pre : Stmt} {O M : ℕ} :
    Sim w p ω (fun st => st.regs 201 = M ∧ M < 2 ^ w) (filtProg pre O M) (filtProgR pre O) :=
  sim_head2 (by norm_num)

theorem sim_setK {n' M Bc Bb Co A : ℕ} :
    Sim w p ω (RegI w n' M) (setK (bRegs n' M Bc Bb Co A)) (setKR Bc Bb Co A) := by
  show Sim w p ω (RegI w n' M) (.seq (.assign 20 (.const n')) (.seq (.assign 21 (.const M))
    (setK [(22, Bc), (23, Bb), (24, Co), (25, A), (9, 0)]))) (setKR Bc Bb Co A)
  refine sim_seq (J := RegI w n' M)
    (sim_assign (fun st h => by simp [Expr.eval, h.1, h.2.2.1]) rfl) ?_
    (sim_seq_left (sim_assign (fun st h => by simp [Expr.eval, h.2.1, h.2.2.2]) rfl))
  exact keeps_regI ⟨by simp [Stmt.Writes], by simp [Stmt.Writes]⟩

lemma keeps_adaptR (L A RB : ℕ) : Keeps (adaptProgR L A RB) :=
  ⟨by simp [adaptProgR, adBody, Stmt.Writes], by simp [adaptProgR, adBody, Stmt.Writes]⟩

lemma keeps_recR (L FL : ℕ) : Keeps (recProgR L FL) :=
  ⟨by simp [recProgR, recBody, Stmt.Writes], by simp [recProgR, recBody, Stmt.Writes]⟩

lemma keeps_filtR {pre : Stmt} (O : ℕ) (hp : Keeps pre) : Keeps (filtProgR pre O) :=
  ⟨by simp [filtProgR, tailS, Stmt.Writes, hp.1], by simp [filtProgR, tailS, Stmt.Writes, hp.2]⟩

lemma keeps_compPre (L P : ℕ) : Keeps (compPre L P) :=
  ⟨by simp [compPre, Stmt.Writes], by simp [compPre, Stmt.Writes]⟩

lemma keeps_setKR (Bc Bb Co A : ℕ) : Keeps (setKR Bc Bb Co A) :=
  ⟨by simp [setKR, setK, Stmt.Writes], by simp [setKR, setK, Stmt.Writes]⟩

lemma keeps_bstep : Keeps Boruvka.boruvkaStep :=
  ⟨BoruvkaMSF.boruvkaStep_not_writes 200 (Or.inr (by norm_num)),
    BoruvkaMSF.boruvkaStep_not_writes 201 (Or.inr (by norm_num))⟩

lemma keeps_round1R (L A RB Bc Bb Co FL O : ℕ) : Keeps (round1R L A RB Bc Bb Co FL O) := by
  have a := keeps_adaptR L A RB; have b := keeps_setKR Bc Bb Co A; have c := keeps_bstep
  have d := keeps_recR L FL; have e := keeps_filtR (pre := compPre L Bc) O (keeps_compPre L Bc)
  simp only [Keeps, round1R, compListR, Stmt.Writes, not_or] at a b c d e ⊢
  exact ⟨⟨a.1, b.1, c.1, d.1, e.1⟩, ⟨a.2, b.2, c.2, d.2, e.2⟩⟩

theorem sim_round1 {n' M L A RB Bc Bb Co FL O : ℕ} :
    Sim w p ω (RegI w n' M) (round1 n' M L A RB Bc Bb Co FL O)
      (round1R L A RB Bc Bb Co FL O) := by
  refine sim_seq (sim_mono sim_adapt fun st h => ⟨h.2.1, h.2.2.2⟩)
    (keeps_regI (keeps_adaptR L A RB)) ?_
  refine sim_seq sim_setK (keeps_regI (keeps_setKR Bc Bb Co A)) ?_
  refine sim_seq (sim_refl _ _) (keeps_regI keeps_bstep) ?_
  exact sim_seq (sim_mono sim_rec fun st h => ⟨h.2.1, h.2.2.2⟩)
    (keeps_regI (keeps_recR L FL)) (sim_mono sim_filt fun st h => ⟨h.2.1, h.2.2.2⟩)

end RegLen

/-! ### The copy pass -/

section Copy

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Keep every entry: keep bit 1 and the triple of entry `reg 50` of the list at `L`. -/
def copyPre (L : ℕ) : Stmt :=
  .seq (.assign 53 (.const 1)) (.seq (.assign 54 (.load (aT L 50 0)))
    (.seq (.assign 55 (.load (aT L 50 1))) (.assign 56 (.load (aT L 50 2)))))

/-- **The copy pass**, length in register 201. -/
def copyList (L O : ℕ) : Stmt := filtProgR (copyPre L) O

lemma keeps_copyPre (L : ℕ) : Keeps (copyPre L) :=
  ⟨by simp [copyPre, Stmt.Writes], by simp [copyPre, Stmt.Writes]⟩

theorem copyPre_spec {L O M : ℕ} (S0 : State) (hO : O + 3 * M + 3 < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M)) :
    PreSpec w p ω (copyPre L) O M 0 40 (fun _ => 1) (fun j => entry S0.mem L j) S0 := by
  intro k hk st hst
  obtain ⟨g50, g51, gkM, gpos, g57, glist, gF, gR⟩ := hst
  unfold Disj at dLO
  have rd : ∀ t ≤ 2, st.mem (ad L k t) = S0.mem (ad L k t) := fun t ht =>
    gF _ (by simp [ad]; omega)
  have h1w : (1 : ℕ) < 2 ^ w := by omega
  set s1 : State := { st with regs := Function.update st.regs 53 1 } with hs1
  set s2 : State := { s1 with regs := Function.update s1.regs 54 (S0.mem (ad L k 0)) } with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 55 (S0.mem (ad L k 1)) } with hs3
  set s4 : State := { s3 with regs := Function.update s3.regs 56 (S0.mem (ad L k 2)) } with hs4
  have hb : L + 3 * k + 3 < 2 ^ w := by omega
  have l0 : (Expr.const 1).eval w st = some 1 := by simp [Expr.eval, h1w]
  have l1 : (Expr.load (aT L 50 0)).eval w s1 = some (S0.mem (ad L k 0)) := by
    rw [eval_load s1 (aT_ev s1 (by simp [hs1, g50]) (by norm_num) hb)]
    simpa [hs1] using rd 0 (by norm_num)
  have l2 : (Expr.load (aT L 50 1)).eval w s2 = some (S0.mem (ad L k 1)) := by
    rw [eval_load s2 (aT_ev s2 (by simp [hs2, hs1, g50]) (by norm_num) hb)]
    simpa [hs2, hs1] using rd 1 (by norm_num)
  have l3 : (Expr.load (aT L 50 2)).eval w s3 = some (S0.mem (ad L k 2)) := by
    rw [eval_load s3 (aT_ev s3 (by simp [hs3, hs2, hs1, g50]) (by norm_num) hb)]
    simpa [hs3, hs2, hs1] using rd 2 (by norm_num)
  refine ⟨s4, triple_cost_mono (CCLin.T_seq (CCLin.T_assign l0) (CCLin.T_seq (CCLin.T_assign l1)
      (CCLin.T_seq (CCLin.T_assign l2) (CCLin.T_assign l3)))) ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
  · simp [Expr.size, aT]
  all_goals simp [hs4, hs3, hs2, hs1, entry, g50, g51]

lemma kept_one (tr : ℕ → ℕ × ℕ × ℕ) (k : ℕ) :
    kept (fun _ => 1) tr k = List.ofFn (fun i : Fin k => tr i) := by
  induction k with
  | zero => simp [kept_zero]
  | succ k ih => rw [kept_succ, ih, List.ofFn_succ', List.concat_eq_append]; simp

/-- **The copy pass.** From a state whose register 201 holds `M`, the list at `L` (length `M`) is
copied to `O`; the count is in register 57; memory outside `[O, O + 3M)` is unchanged. -/
theorem copyList_triple {L O M : ℕ} (S0 : State) (h201 : S0.regs 201 = M)
    (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M)) :
    Triple w p ω (· = S0) (copyList L O)
      (fun o st => o = .normal ∧ st.regs 57 = M ∧ listAt st.mem O M = listAt S0.mem L M ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos ∧ st.regs 200 = S0.regs 200 ∧ st.regs 201 = S0.regs 201)
      (M * 104 + 20) := by
  have hM : M < 2 ^ w := by omega
  have base := filtProg_triple (w := w) (p := p) (ω := ω) (pre := copyPre L) (O := O) (M := M)
    (d := 0) (Bp := 40) (kb := fun _ => 1) (tr := fun j => entry S0.mem L j) S0 hO
    (fun _ => le_rfl) (fun S hm _ _ => by
      have := copyPre_spec (w := w) (p := p) (ω := ω) (L := L) (O := O) (M := M) S hO hL dLO
      rwa [hm] at this)
  have t := triple_keeps S0 (keeps_filtR O (keeps_copyPre L))
    (triple_of_sim (sim_filt (M := M)) (fun st h => by subst h; exact ⟨h201, hM⟩) base)
  refine triple_conseq t (fun _ h => h) (fun o st ⟨⟨ho, h57, hl, hF, hR, hp⟩, h0, h1⟩ => ?_)
    (by nlinarith)
  have hlen : (kept (fun _ => 1) (fun j => entry S0.mem L j) M).length = M := by
    rw [kept_one]; simp
  refine ⟨ho, by rw [h57, hlen], ?_, hF, hR, by rw [hp]; simp, h0, h1⟩
  rw [hlen] at hl
  rw [hl, kept_one]; rfl

end Copy

/-! ### Length bound -/

section Len

open Classical

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)}

/-- **A child list is no longer than its parent.** -/
theorem RepL.length_le {B B' Y Y' : Finset (Fin m)} {L L' : Fin n → ℕ}
    {l l' : List (ℕ × ℕ × ℕ)} (hR : RepL G B Y L l) (hR' : RepL G B' Y' L' l')
    (hB : B ⊆ B') (hY : Y' ⊆ Y) : l'.length ≤ l.length := by
  have hsub : (l'.map fun t => t.2.2) ⊆ (l.map fun t => t.2.2) := by
    intro x hx
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hx
    have hlt := hR'.idlt t' ht'
    obtain ⟨hY', hne⟩ := (hR'.cover ⟨_, hlt⟩).2 ⟨t', ht', rfl⟩
    have hne0 : L (G.ends ⟨_, hlt⟩).1 ≠ L (G.ends ⟨_, hlt⟩).2 := fun h =>
      hne ((hR'.lab _ _).2 (Section08.joined_mono G hB ((hR.lab _ _).1 h)))
    obtain ⟨t, ht, hid⟩ := (hR.cover ⟨_, hlt⟩).1 ⟨hY hY', hne0⟩
    exact List.mem_map.2 ⟨t, ht, hid⟩
  have := (List.subperm_of_subset hR'.nodup hsub).length_le
  simpa using this

end Len

/-! ### Two rounds -/

section Round2

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Two Borůvka rounds with run-time sizes.** Round 1 from `L` to `O`, the child list copied
back to `L`, round 2 from `L` to `O`. -/
def round2R (L A RB Bc Bb Co FL O : ℕ) : Stmt :=
  .seq (round1R L A RB Bc Bb Co FL O) (.seq (.assign 201 (.reg 57))
    (.seq (copyList O L) (round1R L A RB Bc Bb Co FL O)))

/-- `round1R` from a state carrying the sizes. -/
theorem round1R_triple {n m M n' L A RB Bc Bb Co FL O w₀ : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y : Finset (Fin m)} {wt : Fin m → ℝ} {Lb : Fin n → ℕ} (S0 : State)
    (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hn : 0 < n') (hn'n : n' ≤ n) (hLay : Boruvka.Lay w₀ n' M Bc Bb Co A) (hle : w₀ ≤ w)
    (hLhi : 2 ^ w₀ ≤ L) (hLF : L + 3 * M ≤ FL) (hFO : FL + m ≤ O) (hBcO : Bc + n ≤ O)
    (hOw : O + 3 * M + 3 < 2 ^ w) (hRB : M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLb : ∀ x, Lb x < n')
    (hwt : ∀ e : Fin m, S0.rmem (RB + e) = wt e) (hw : Function.Injective wt) :
    Triple w p ω (· = S0) (round1R L A RB Bc Bb Co FL O)
      (fun o st => o = .normal ∧ ((∀ e : Fin m, st.mem (FL + e) =
          if e ∈ KKTRec.boruvkaSel G wt B Y then 1 else S0.mem (FL + e)) ∧
        (∃ c, c ≤ n' ∧ ∃ L' : Fin n → ℕ, (∀ x, L' x < c) ∧
          RepL G (B ∪ KKTRec.boruvkaSel G wt B Y) (Y \ KKTRec.boruvkaSel G wt B Y) L'
            (listAt st.mem O (st.regs 57))) ∧
        (∀ x, 2 ^ w₀ ≤ x → (x < FL ∨ FL + m ≤ x) → (x < O ∨ O + 3 * M ≤ x) →
          st.mem x = S0.mem x) ∧
        (∀ x, M ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos) ∧
        st.regs 200 = S0.regs 200 ∧ st.regs 201 = S0.regs 201)
      (366 * n' + 1344 * M + 180) := by
  have base := round1_triple (w := w) (p := p) (ω := ω) S0 hn hn'n hLay hle hLhi hLF hFO hBcO
    hOw hRB hRBw hR hLb hwt hw
  have hnw : n' < 2 ^ w := by omega
  have hMw : M < 2 ^ w := by omega
  exact triple_conseq (triple_keeps S0 (keeps_round1R L A RB Bc Bb Co FL O)
    (triple_of_sim sim_round1 (fun st h => by subst h; exact ⟨h200, h201, hnw, hMw⟩) base))
    (fun _ h => h) (fun o st ⟨⟨ho, a, b, c, d, e⟩, f, g⟩ => ⟨ho, ⟨a, b, c, d, e⟩, f, g⟩) le_rfl

/-- **Two Borůvka rounds.** From a list at `L` (length `M` in register 201, vertex bound `n'` in
register 200) representing `(B, Y)`, `round2R` halts with the flags at `FL` set exactly on
`boruvka2Sel G wt B Y` (other flags unchanged), a list at `O` representing
`(B ∪ boruvka2Sel, Y \ boruvka2Sel)` with labels `< n'` and length `≤ M` in register 57, and the
stream position unchanged, in at most `732 n' + 2792 M + 500` operations. -/
theorem round2R_triple {n m M n' L A RB Bc Bb Co FL O w₀ : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y : Finset (Fin m)} {wt : Fin m → ℝ} {Lb : Fin n → ℕ} (S0 : State)
    (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hn : 0 < n') (hn'n : n' ≤ n) (hLay : ∀ M' ≤ M, Boruvka.Lay w₀ n' M' Bc Bb Co A)
    (hle : w₀ ≤ w) (hLhi : 2 ^ w₀ ≤ L) (hLF : L + 3 * M ≤ FL) (hFO : FL + m ≤ O)
    (hBcO : Bc + n ≤ O) (hOw : O + 3 * M + 3 < 2 ^ w) (hRB : M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLb : ∀ x, Lb x < n')
    (hwt : ∀ e : Fin m, S0.rmem (RB + e) = wt e) (hw : Function.Injective wt) :
    Triple w p ω (· = S0) (round2R L A RB Bc Bb Co FL O)
      (fun o st => o = .normal ∧
        (∀ e : Fin m, st.mem (FL + e) =
          if e ∈ KKTRec.boruvka2Sel G wt B Y then 1 else S0.mem (FL + e)) ∧
        st.regs 57 ≤ M ∧
        (∃ L' : Fin n → ℕ, (∀ x, L' x < n') ∧
          RepL G (B ∪ KKTRec.boruvka2Sel G wt B Y) (Y \ KKTRec.boruvka2Sel G wt B Y) L'
            (listAt st.mem O (st.regs 57))) ∧
        (∀ x, 2 ^ w₀ ≤ x → x < FL → (x < L ∨ L + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, M ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        st.regs 200 = n')
      (732 * n' + 2792 * M + 500) := by
  have hM0 : M ≤ M := le_rfl
  set S₁ := KKTRec.boruvkaSel G wt B Y with hS₁
  -- round 1
  have t1 := round1R_triple (w := w) (p := p) (ω := ω) (G := G) (B := B) (Y := Y) (wt := wt)
    (Lb := Lb) S0 h200 h201 hn hn'n (hLay M hM0) hle hLhi hLF hFO hBcO hOw hRB hRBw hR hLb hwt hw
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := 366 * n' + 1448 * M + 300)
    fun S1 hS1 => ?_)) (by omega)
  obtain ⟨⟨hfl1, ⟨c₁, hc₁, L₁, hL₁, hrep₁⟩, hfr1, hr1, hp1⟩, g200, g201⟩ := hS1
  set M₂ := S1.regs 57 with hM₂
  have hM₂M : M₂ ≤ M := by
    have := RepL.length_le hR hrep₁ subset_union_left sdiff_subset
    simpa [listAt] using this
  -- set the length register
  set S2 : State := { S1 with regs := Function.update S1.regs 201 M₂ } with hS2
  have tA : Triple w p ω (· = S1) (.assign 201 (.reg 57)) (fun o x => o = .normal ∧ x = S2) 2 :=
    CCLin.T_assign (by simp [Expr.eval, hM₂])
  refine triple_cost_mono (triple_seq tA (Boruvka.lift (B := 366 * n' + 1448 * M + 297)
    fun S2' hS2' => ?_)) (by omega)
  subst hS2'
  -- copy the child list back to `L`
  have dOL : Disj O (3 * M₂) L (3 * M₂) := by unfold Disj; omega
  have tC := copyList_triple (w := w) (p := p) (ω := ω) (L := O) (O := L) (M := M₂) S2
    (by simp [hS2]) (by omega) (by omega) dOL
  refine triple_cost_mono (triple_seq tC (Boruvka.lift (B := 366 * n' + 1344 * M + 180)
    fun S3 hS3 => ?_)) (by nlinarith)
  obtain ⟨h57₃, hlist₃, hF3, hR3, hp3, h200₃, h201₃⟩ := hS3
  have hrep₃ : RepL G (B ∪ S₁) (Y \ S₁) L₁ (listAt S3.mem L M₂) := by
    rw [hlist₃]
    exact hrep₁
  -- round 2
  have hLb₁ : ∀ x, L₁ x < n' := fun x => lt_of_lt_of_le (hL₁ x) hc₁
  have hwt3 : ∀ e : Fin m, S3.rmem (RB + e) = wt e := fun e => by
    rw [hR3]; simp only [hS2]; rw [hr1 _ (by omega)]; exact hwt e
  have t2 := round1R_triple (w := w) (p := p) (ω := ω) (G := G) (B := B ∪ S₁) (Y := Y \ S₁)
    (wt := wt) (Lb := L₁) S3 (by rw [h200₃]; simp [hS2, g200, h200])
    (by rw [h201₃]; simp [hS2]) hn hn'n (hLay M₂ hM₂M) hle hLhi (by omega) hFO hBcO
    (by omega) (by omega) hRBw hrep₃ hLb₁ hwt3 hw
  refine triple_conseq t2 (fun _ h => h) (fun o st hst => ?_) (by have := hM₂M; omega)
  obtain ⟨ho, ⟨hfl2, ⟨c₂, hc₂, L₂, hL₂, hrep₂⟩, hfr2, hr2, hp2⟩, f200, f201⟩ := hst
  set S₂ := KKTRec.boruvkaSel G wt (B ∪ S₁) (Y \ S₁) with hS₂
  have e2 : KKTRec.boruvka2Sel G wt B Y = S₁ ∪ S₂ := rfl
  have hM3 : S3.regs 201 = M₂ := by rw [h201₃]; simp [hS2]
  have hlen2 : st.regs 57 ≤ M₂ := by
    have := RepL.length_le hrep₃ hrep₂ subset_union_left sdiff_subset
    simpa [listAt] using this
  refine ⟨ho, fun e => ?_, le_trans hlen2 hM₂M, ⟨L₂, fun x => lt_of_lt_of_le (hL₂ x) hc₂, ?_⟩,
    fun x hx hxF hxL => ?_, fun x hx => ?_, ?_, ?_⟩
  · -- flags
    have he := e.2
    rw [hfl2 e, hF3 _ (Or.inr (by omega))]
    show (if e ∈ S₂ then 1 else S1.mem (FL + e)) = _
    rw [hfl1 e]
    by_cases h2 : e ∈ S₂ <;> by_cases h1 : e ∈ S₁ <;> simp [e2, h1, h2, ← hS₁]
  · rw [e2, ← union_assoc,
      show Y \ (S₁ ∪ S₂) = (Y \ S₁) \ S₂ by ext; simp only [mem_sdiff, mem_union]; tauto]
    exact hrep₂
  · -- memory frame
    rw [hfr2 x hx (Or.inl hxF) (Or.inl (by omega)), hF3 x (by omega)]
    simp only [hS2]
    exact hfr1 x hx (Or.inl hxF) (Or.inl (by omega))
  · rw [hr2 x (by omega), hR3]; simp only [hS2]; exact hr1 x hx
  · rw [hp2, hp3]; simp [hS2, hp1]
  · rw [f200, h200₃]; simp [hS2, g200, h200]

end Round2

end

end ExactMinCut.Model.Programs.KKTNode

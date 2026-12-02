import Mathlib
import ExactMinCut.AggProvider

/-!
# The pair table on the machine, and the base family without a table hypothesis

Paper reference: §6.1–6.2.

`ForestProgram.eqE` is the identity order on `Fin m` (`ForestProgram.eqE_fin_val`), so the pair
table `BaseProgram.Tab PT m` asks only for `PT + j` to hold `j` (`tab_of_id`).

* **`tabProg`**: writes `j` at `PT + j` for `j < m`, cost `≤ 14 m + 10`. `tabProg_run` shows it
  runs the same on every bit stream and leaves every other address unchanged.
* **`MEnvT`**: the machine environment `AggProvider.MEnv` without the table hypothesis `htab`.
  Its start state `Y0` holds only the instance (edge ends at `IB`, capacities at `RB`) and the
  real constant `1` at `C.ONEA`. `progT E` is `tabProg`, then the aggregation program, then the
  machine Section 6 program. `machLawT E` is its decoded output law.
* **`machine_base_lawT`**: on every instance with `λ > 0`, `machLawT E = B.μ.map some` for a
  pair-graph tree law `B` with the common guarantee `1/200`.
* **`selProgT`, `selProgT_law`, `main_machineAggT`**: the base family `B0 (selProgT env)` is the
  law of these machine runs on every instance with `λ > 0` that `env` covers, and the faithful
  main theorem holds with this base family.
-/

namespace ExactMinCut.AggTable

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Model ExactMinCut.Model.Programs
  ExactMinCut.AggProgram
  ExactMinCut.AggProvider ExactMinCut.Section08 ExactMinCut.Section06 ExactMinCut.Section06.ScaleChain
  ExactMinCut.Section06.ScaleChainW ExactMinCut.Section06.Section6Final
  ExactMinCut.Section06.Section6Raw2 ExactMinCut.Section10.DepthRun ExactMinCut.Section10

noncomputable section

lemma tab_of_id {PT m : ℕ} {Mm : ℕ → ℕ} (h : ∀ j < m, Mm (PT + j) = j) :
    BaseProgram.Tab PT m Mm := fun j hj => by
  rw [h j hj, ForestProgram.eqE_fin_val]

/-! ### The table program -/

section Prog

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

open CCLin (T_assign T_store T_seq T_fin)

/-- One table entry: `PT + j := j`, `j := j + 1` (register `66 = j`). -/
def tabBody (PT : ℕ) : Stmt :=
  .seq (.store (.bin .add (.const PT) (.reg 66)) (.reg 66))
    (.assign 66 (.bin .add (.reg 66) (.const 1)))

/-- **The table program**: `PT + j := j` for `j < m`. -/
def tabProg (PT m : ℕ) : Stmt :=
  .seq (.assign 66 (.const 0)) (.seq (.assign 65 (.const m))
    (.loop (.bin .lt (.reg 66) (.reg 65)) (tabBody PT)))

lemma tabProg_noFlip (PT m : ℕ) : NoFlip (tabProg PT m) := by
  simp [NoFlip, tabProg, tabBody]

/-- The table invariant after `j` entries. -/
def TJ (PT m : ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (P0 j : ℕ) (st : State) : Prop :=
  st.regs 66 = j ∧ st.regs 65 = m ∧
    st.mem = (fun a => if PT ≤ a ∧ a < PT + j then a - PT else M0 a) ∧ st.rmem = R0 ∧
    st.pos = P0

theorem tabBody_T {PT m : ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ} {P0 : ℕ} (hw1 : 1 < 2 ^ w)
    (hPT : PT + m < 2 ^ w) {j : ℕ} (hj : j < m) :
    Triple w p ω (TJ PT m M0 R0 P0 j) (tabBody PT)
      (fun o st => o = .normal ∧ TJ PT m M0 R0 P0 (j + 1) st) 10 := by
  refine Boruvka.lift fun st ⟨h66, h65, hm, hr, hp⟩ => ?_
  have b1 : PT < 2 ^ w := by omega
  have b2 : PT + j < 2 ^ w := by omega
  have b3 : j + 1 < 2 ^ w := by omega
  unfold tabBody
  refine triple_cost_mono (T_seq (T_store (x := PT + j) (v := j)
    (by simp [Expr.eval, BinOp.eval, h66, b1, b2]) (by simp [Expr.eval, h66]))
    (T_fin (T_assign (v := j + 1) (by simp [Expr.eval, BinOp.eval, h66, b3, hw1]))
      ⟨rfl, by simp, by simp [h65], ?_, hr, hp⟩)) (by simp [Expr.size])
  funext a
  simp only [Function.update_apply, hm]
  split_ifs <;> omega

/-- **The table program runs deterministically**: from any state it halts on every bit stream in
the state with `PT + j` holding `j` for `j < m`, every other word and all real memory unchanged. -/
theorem tabProg_run {PT m : ℕ} (hw1 : 1 < 2 ^ w) (hPT : PT + m < 2 ^ w) (Y : State) :
    ∃ Y' c, (∀ ω', runS w p (tabProg PT m) Y ω' = some (.normal, Y', c)) ∧ c ≤ 14 * m + 10 ∧
      Y'.mem = (fun a => if PT ≤ a ∧ a < PT + m then a - PT else Y.mem a) ∧
      Y'.rmem = Y.rmem := by
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := fun _ => false)
    (J := TJ PT m Y.mem Y.rmem Y.pos) (r := 66) (rb := 65) (N := m) (b := 10) hw1
    (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ hj => tabBody_T hw1 hPT hj)
  have b0 : 0 < 2 ^ w := by omega
  have bm : m < 2 ^ w := by omega
  have h : Triple w p (fun _ => false) (· = Y) (tabProg PT m)
      (fun o st => o = .normal ∧ TJ PT m Y.mem Y.rmem Y.pos m st) (14 * m + 10) := by
    unfold tabProg
    refine triple_cost_mono (T_seq (T_assign (v := 0) (by simp [Expr.eval, b0]))
      (T_seq (T_assign (v := m) (by simp [Expr.eval, bm]))
        (triple_conseq hloop (fun x hx => by
          subst hx; exact ⟨by simp, by simp, by funext a; simp, rfl, rfl⟩)
          (fun _ _ h => h) le_rfl))) (by simp [Expr.size]; omega)
  obtain ⟨o, Y', c, ⟨rfl, -, -, hm, hr, -⟩, hc, hrun⟩ :=
    Section10.DepthInterface.triple_runS (tabProg_noFlip PT m) h
  exact ⟨Y', c, hrun, hc, hm, hr⟩

end Prog

/-! ### The environment without a table hypothesis -/

section Env

open ExactMinCut.Section08

variable {nv M : ℕ}

/-- **The machine environment without the table.** `AggProvider.MEnv` minus `htab`; the start
state `Y0` holds the instance and the real `1`; the table region `PT` lies inside a word and
away from the input edge array. -/
structure MEnvT (H : Multigraph (Fin nv) (Fin M)) where
  w : ℕ
  w₀ : ℕ
  p : Program
  C : CPar
  h : ℕ
  WA : ℕ
  wB : ℕ
  w₁ : ℕ
  w₂ : ℕ
  La : Programs.MAOrd.Lay
  Ab : ℕ
  Bc : ℕ
  Bb : ℕ
  Co : ℕ
  LO : ℕ
  CP : ℕ
  CU : ℕ
  OUT : ℕ
  P : ℕ
  ZU : ℕ
  UA : ℕ
  TU : ℕ
  PT : ℕ
  Ev : ℕ
  Q : ℕ
  TR : ℕ
  B : ℕ
  RO : ℕ
  WS : ℕ
  PR : ℕ
  CAP : ℕ
  Z : ℕ
  SN : ℕ
  IB : ℕ
  RB : ℕ
  TB : ℕ
  a0 : Fin (moC H)
  Y0 : State
  hh : h = MachineBaseInst.hOf nv C.T
  h21 : w₂ ≤ w₁
  h1w : w₁ ≤ w
  hok : La.ok nv (mC H) w₂
  hC : CLay w w₀ C (mC H) nv (nDraw (LsOf h))
  hWL : WLay w C (mC H) h WA
  hWA : 2 ^ w₀ ≤ WA
  hw : 2 ≤ w
  hCT : (16 * mC H : ℝ) ≤ 2 ^ C.T
  hML : Programs.BoruvkaMSF.MLay wB w₁ nv (mC H) Bc Bb Co Ab Z
  hlMA : ∀ x ∈ regsMA nv (mC H) La, x.2 < 2 ^ w
  hlB : ∀ x ∈ regsB nv (mC H) Bc Bb Co Ab Z, x.2 < 2 ^ w
  hAL : ALay w nv M (agAP IB RB TB C.ZE PR CAP)
  hin : ∀ x < M, Y0.mem (IB + (x + x)) = eu H x ∧ Y0.mem (IB + (x + x) + 1) = ev H x
  hrin : ∀ x < M, Y0.rmem (RB + x) = capx H x
  hPTt : PT + mC H ≤ TB ∨ TB + nv * nv ≤ PT
  hPTz : PT + mC H ≤ C.ZE ∨ C.ZE + 2 * M ≤ PT
  hPTp : PT + mC H ≤ PR ∨ PR + M ≤ PT
  hone : Y0.rmem C.ONEA = 1
  hONEm : M ≤ C.ONEA
  hONEc : C.ONEA < CAP ∨ CAP + M ≤ C.ONEA
  hLH : Section6Raw.LH w (mC H) La.LB 0 C.LOB C.HIB LO CP PT (fun _ => 0)
  hTL : Section6Complete.TLay w (moC H) (mC H) PR Z SN Q (fun _ => 0)
  hZEh : 2 ^ w₁ ≤ C.ZE
  hZEw : C.ZE + 2 * mC H < 2 ^ w
  hPTh1 : 2 ^ w₁ ≤ PT
  hPRh1 : 2 ^ w₁ ≤ PR
  hCAPh2 : 2 ^ w₂ ≤ CAP
  hONEh : 2 ^ w₂ ≤ C.ONEA
  hZEsn : C.ZE + (mC H + mC H) ≤ SN ∨ SN + mC H ≤ C.ZE
  hZEq : C.ZE + (mC H + mC H) ≤ Q ∨ Q + moC H ≤ C.ZE
  hPTsn : PT + mC H ≤ SN ∨ SN + mC H ≤ PT
  hPTq : PT + mC H ≤ Q ∨ Q + moC H ≤ PT
  hWAlo : WA < LO ∨ LO + mC H ≤ WA
  hWAcp : WA < CP ∨ CP + mC H ≤ WA
  hWA1 : WA ≠ C.ONEA
  hWAcap : WA < CAP ∨ CAP + moC H ≤ WA
  h1lo : C.ONEA < LO ∨ LO + mC H ≤ C.ONEA
  h1cp : C.ONEA < CP ∨ CP + mC H ≤ C.ONEA
  hCAPlo : CAP + moC H ≤ C.LOB ∨ C.LOB + mC H ≤ CAP
  hCAPhi : CAP + moC H ≤ C.HIB ∨ C.HIB + mC H ≤ CAP
  hCAPl : CAP + moC H ≤ LO ∨ LO + mC H ≤ CAP
  hCAPc : CAP + moC H ≤ CP ∨ CP + mC H ≤ CAP
  hLOh : 2 ^ w₀ ≤ LO
  hCPh : 2 ^ w₀ ≤ CP
  hPTh : C.TB + (C.T + 1) ≤ PT
  hPRh : C.TB + (C.T + 1) ≤ PR
  hCAPh : 2 ^ w₀ ≤ CAP
  hQh : C.TB + (C.T + 1) ≤ Q
  hZE : mC H + mC H ≤ C.ZE
  hb : CU + Fintype.card (Fin (mC H)) + 1 < 2 ^ w
  hLO : LO + Fintype.card (Fin (mC H)) ≤ CU
  hCP : CP + Fintype.card (Fin (mC H)) ≤ CU
  hVw : Fintype.card (Fin nv) < 2 ^ w
  hO : OUT + (Fintype.card (Fin nv) - 1) * baseLnum nv < 2 ^ w
  hLay : Section08.UnionFind.LayoutU w nv (mC H) (baseLnum nv) P ZU UA TU
  h2m : 2 * mC H ≤ PT
  hPO : PT + mC H ≤ OUT
  hOE : OUT + (Fintype.card (Fin nv) - 1) * baseLnum nv ≤ Ev
  hET : Ev + 2 * ((Fintype.card (Fin nv) - 1) * baseLnum nv) ≤ TU
  hbE : Ev + 2 * ((Fintype.card (Fin nv) - 1) * baseLnum nv) + 2 < 2 ^ w
  hPRo : PR + moC H ≤ OUT
  hQo : Q + moC H ≤ OUT
  hCAPo : CAP + moC H ≤ CU
  hQT : Q + moC H ≤ TR
  hnw : nv < 2 ^ w
  hbA : UA + baseLnum nv * mC H + mC H + 1 < 2 ^ w
  hLw : baseLnum nv + 1 < 2 ^ w
  hLB : baseLnum nv ≤ 2 ^ B
  hB1 : 1 ≤ B
  hBw : 2 ^ B < 2 ^ w
  hWS : WS + moC H + 1 < 2 ^ w
  hPR : PR + moC H ≤ RO
  hCAP : CAP + moC H ≤ WS
  hA : UA + baseLnum nv * mC H ≤ RO
  hRO : RO + mC H ≤ TR
  hTR : TR + moC H < 2 ^ w
  hPTi : PT + mC H ≤ IB ∨ IB + 2 * M ≤ PT
  hPTw : PT + mC H < 2 ^ w

variable {H : Multigraph (Fin nv) (Fin M)}

lemma MEnvT.hw1 (E : MEnvT H) : 1 < 2 ^ E.w := by
  have := E.hw
  have : 2 ^ 2 ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) this
  omega

/-- The state after the table program. -/
def tabState (E : MEnvT H) : State :=
  (tabProg_run (p := E.p) (MEnvT.hw1 E) E.hPTw E.Y0).choose

lemma tabState_spec (E : MEnvT H) :
    ∃ c, (∀ ω', runS E.w E.p (tabProg E.PT (mC H)) E.Y0 ω' = some (.normal, tabState E, c)) ∧
      (tabState E).mem = (fun a => if E.PT ≤ a ∧ a < E.PT + mC H then a - E.PT else E.Y0.mem a) ∧
      (tabState E).rmem = E.Y0.rmem := by
  obtain ⟨c, h1, -, h2, h3⟩ := (tabProg_run (p := E.p) (MEnvT.hw1 E) E.hPTw E.Y0).choose_spec
  exact ⟨c, h1, h2, h3⟩

/-- The full environment (with the table, written by `tabProg`). -/
def toMEnv (E : MEnvT H) : MEnv H :=
  { E with
    Y := tabState E
    hin := fun x hx => by
      obtain ⟨-, -, hm, -⟩ := tabState_spec E
      have := E.hPTi
      rw [hm]; simp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact E.hin x hx
    hrin := fun x hx => by
      obtain ⟨-, -, -, hr⟩ := tabState_spec E
      rw [hr]; exact E.hrin x hx
    htab := tab_of_id fun j hj => by
      obtain ⟨-, -, hm, -⟩ := tabState_spec E
      rw [hm]; simp only; rw [ite_eq_left (by omega)]; omega
    hone := by
      obtain ⟨-, -, -, hr⟩ := tabState_spec E
      rw [hr]; exact E.hone }

/-- **The base program on the machine**: the table, the aggregation, then Section 6. -/
def progT (E : MEnvT H) : Stmt := .seq (tabProg E.PT (mC H)) (progOf (toMEnv E))

/-- The decoded output law of `progT E` from the start state `E.Y0`. -/
def machLawT (E : MEnvT H) : Measure (Option (Finset (Fin (moC H)))) :=
  coins.map (outMap E.w E.p (progT E) E.Y0 (BaseTreeProgram.outTree (moC H) E.TR))

lemma machLawT_eq (E : MEnvT H) : machLawT E = machLaw (toMEnv E) := by
  obtain ⟨c, hrun, -, -⟩ := tabState_spec E
  unfold machLawT progT machLaw
  rw [Section6Raw.prefix_law hrun]
  rfl

/-- **The machine's base law has the guarantee, with no table hypothesis.** On every recursion
instance `H₀` with `λ > 0`, vertices renamed by `e`, for every `MEnvT`: the decoded output law
of the actual machine run (table program, aggregation program, machine Section 6 program) from
a start state holding only the instance and the real `1` is `B.μ.map some` for a tree law `B` on
the rank-labelled original-edge graph with the common guarantee `1/200`. -/
theorem machine_base_lawT {W : Type} [Fintype W] [DecidableEq W] (H₀ : Multigraph W (Fin M))
    (e : W ≃ Fin nv) (hpos : ∀ x, 0 < H₀.cap x) (hlam : 0 < H₀.minCut)
    (E : MEnvT (H₀.quotient e)) :
    ∃ B : TreeLaw (origGraph (pairG (H₀.quotient e)) (pairC _) (cC _) (cC_pos _ hpos)),
      HasCommonGuarantee _ B (1 / 200) ∧ machLawT E = B.μ.map some := by
  rw [machLawT_eq]; exact machine_base_law H₀ e hpos hlam (toMEnv E)

end Env

/-! ### The base family produced by machine runs, with no table hypothesis -/

section Select

variable {M : ℕ}

/-- A table-free machine environment for each instance. -/
abbrev EnvT (M : ℕ) : Type 1 :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H₀ : Multigraph W (Fin M)),
    Option (Σ nv : ℕ, Σ e : W ≃ Fin nv, MEnvT (H₀.quotient e))

/-- **The selection produced by machine runs (no table hypothesis).** -/
def selProgT (env : EnvT M) (W : Type) [Fintype W] [DecidableEq W] (H₀ : Multigraph W (Fin M))
    (hH : ExactMinCut.Section10.Good H₀) : Option (MachineBaseInst.MachData H₀) :=
  if hlam : 0 < H₀.minCut then
    match env W H₀ with
    | some ⟨_, e, E⟩ =>
      some (mkMD H₀ e hH.2.1 (machine_base_lawT H₀ e hH.2.1 hlam E).choose
        (machine_base_lawT H₀ e hH.2.1 hlam E).choose_spec.1)
    | none => none
  else none

/-- **`B0 (selProgT env)` is produced by machine runs.** On every instance with `λ > 0` covered
by `env`, the base family is the relabelled law of a pair-graph tree law `B` with
`machLawT E = B.μ.map some`, the decoded output law of `progT E` run from `E.Y0`. -/
theorem selProgT_law (env : EnvT M) {W : Type} [Fintype W] [DecidableEq W]
    (H₀ : Multigraph W (Fin M)) (hH : ExactMinCut.Section10.Good H₀) (hlam : 0 < H₀.minCut)
    {nv : ℕ} {e : W ≃ Fin nv} {E : MEnvT (H₀.quotient e)} (henv : env W H₀ = some ⟨nv, e, E⟩) :
    ∃ B : TreeLaw (origGraph (pairG (H₀.quotient e)) (pairC _) (cC _) (cC_pos _ hH.2.1)),
      ∃ hB : HasCommonGuarantee _ B (1 / 200),
        selProgT env W H₀ hH = some (mkMD H₀ e hH.2.1 B hB) ∧
        (MachineBaseInst.B0 (selProgT env) W H₀ hH).1 = (mkMD H₀ e hH.2.1 B hB).law ∧
        machLawT E = B.μ.map some := by
  have hs : selProgT env W H₀ hH = some (mkMD H₀ e hH.2.1
      (machine_base_lawT H₀ e hH.2.1 hlam E).choose
      (machine_base_lawT H₀ e hH.2.1 hlam E).choose_spec.1) := by
    unfold selProgT; rw [dite_eq_left hlam, henv]
  exact ⟨_, _, hs, MachineBaseInst.B0_some _ hs,
    (machine_base_lawT H₀ e hH.2.1 hlam E).choose_spec.2⟩

end Select

section Main

open ExactMinCut.MSTBase ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
  ExactMinCut.Section10.LevelStopE4
open scoped ENNReal

variable {m : ℕ} [Nonempty (Fin m)] {V : Type} [Fintype V] [DecidableEq V]

/-- **The faithful main theorem with the base family produced by machine runs, no table
hypothesis** (`selProgT env`, `selProgT_law`). -/
theorem main_machineAggT (env : EnvT m)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card V) (r : V)
    (work : RunΩ (Fin m) s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLawB (sigmaOf LevelStopE.eId) (mem_idL (m := m))
      (List.finRange m) (MachineBaseInst.B0 (selProgT env)) s v G hpos hV))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawB (sigmaOf LevelStopE.eId) (mem_idL (m := m))
      (List.finRange m) (MachineBaseInst.B0 (selProgT env)) s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawB (sigmaOf LevelStopE.eId) (mem_idL (m := m)) (List.finRange m)
        (MachineBaseInst.B0 (selProgT env)) s v G hpos hV).real
          {ω | finalOut G hV r s work W ω = G.minCut} :=
  MachineBaseInst.main_faithful_machineBase (selProgT env) s v G hpos hV r work W hwm hW0 hWt hW

end Main

end

end ExactMinCut.AggTable

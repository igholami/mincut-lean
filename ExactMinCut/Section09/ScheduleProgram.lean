import Mathlib
import ExactMinCut.Section09.ProcessProgramUF
import ExactMinCut.Section10.Step_Data
import ExactMinCut.Section05.CandidatePipeline

/-!
# Building the process program's tables from the grid schedule

Paper reference: §8.2 (the rounded grids and the cell means `c_a × cell length`, initial-tree
insertions batched by time) and §9.1 (the slot schedule).

The randomized §8–9 process program (`ProcessProgram`, `ProcessProgramUF`) reads three inputs from
memory: the slot means `y_k / d_k` (real memory `Y + 2k`, `Y + 2k + 1`), the per-batch initial-tree
lists with their offsets (`TO`, `TL`), and the slot-edge table (`OR`). This file computes the first
two on the machine from a finite description of the truncated grid schedule
`truncS (gridSchedule Γ Tr τ t₀ cap) M`, and proves that what is written is exactly what the
process program's hypotheses (`SlotIn`, `GenIn`) require.

**Input representation (decided here).** The grids `Γ a` are infinite sets and the batch times are
defined by a choice (`batchT`), so a machine cannot compute them; it is given, for the horizon
`M` (so `L = (M + 1) m` slots, `m` edges):
* real memory `P + (b m + a)` (`b ≤ M`, `a < m`): the left end of `a`'s current cell at batch `b`,
  `lp Γ Tr τ t₀ a b` (the last grid point of `a` at or before the batch time `t_b`);
* real memory `R + a`: the reciprocal capacity `1 / c_a` (the model has no real multiplication or
  division, so the mean `c_a (lp_b − lp_{b−1})` is written as the ratio `(lp_b − lp_{b−1}) / (1/c_a)`
  that the Poisson sampler takes);
* word memory `TB + f`: the batch of tree edge `f` plus one (`0` if `f` is not inserted by `M`);
* word memory `OR + j`: the slot-edge table `slotEdge j` (it is defined through
  `Fintype.equivFin`, which is not provably the identity, so it stays an input).

**Programs and results.**
* `meanProg` (one flat loop over the slots, cost `≤ 65 L + 7`): `meanProg_triple` — slot `k` gets
  `y_k = lp_b(a) − lp_{b−1}(a)` (`= lp_0(a)` in batch `0`) and `d_k = 1/c_a`, `a = OR[k mod m]`,
  `b = ⌊k/m⌋`; nothing below `Y` changes. `grid_means`: these are exactly the means of
  `truncS (gridSchedule …) M` (`(mean b a : ℝ) = y_k / d_k`, for every slot, with the values
  extended by `0 / 1` beyond `L`), as `slots_slotLawS` requires; `ySl_nonneg`, `dSl_pos` give its
  sign hypotheses and `means_written` the `SlotIn` memory fields.
* `tabProg` (one flat loop, cost `≤ 51 L + 18`): `tabProg_triple` — writes the per-batch offsets
  at `TO + b` and the tree edges of each batch, in increasing edge order, at `TL`; nothing outside
  `[TO, TL + L)` changes.
* The tree lists of `gridSchedule` are `Finset.toList`s, whose order is not computable. The machine
  writes the same sets in edge order: `machS S tb M` is `S` with these lists. It has the same means
  (so the same slot law, `slotLawS_machS`) and the same process states
  (`stOf_machS`: `stOf G K (machS S tb M) h = stOf G K S h`), because a batch's tree insertions
  commute. `genIn_tables`: the written tables give exactly the tree and layout fields of `GenIn`
  for `machS S tb M` (`tables_spec` batch by batch); `stOf_machS_grid` specialises the state
  equality to the truncated grid schedule.

**Not covered.** The input tables themselves (`lp` values, reciprocal capacities, tree batches,
slot-edge table) are not computed: they depend on the non-computable grid description and
`Fintype.equivFin`. The two programs are separate triples (they touch disjoint memory and
registers `40–48` / `50–58`) and are not yet chained with the sampler and the event generator.
-/

namespace ExactMinCut.Section09.SchedProg

open Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
open ExactMinCut.Section10
open ExactMinCut.Section05.Pipeline (X_of X_assign X_store X_rstore X_seq X_condT X_condF X_nop
  X_fin ev_reg ev_const ev_load ev_bin ev_add ev_sub ev_mul ev_eq ev_lt rev_load rev_sub)
open scoped NNReal

noncomputable section

/-! ### (A) Tree lists: any order of a batch's insertions gives the same process -/

section Trees

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} [Nonempty (Fin m)]

/-- Schedules whose tree lists have the same sets give the same process states. -/
theorem stOf_congr_trees (G : Multigraph V (Fin m)) (K : ℕ) {S S' : Schedule (Fin m)}
    (hS : ∀ b, (S.trees b).toFinset = (S'.trees b).toFinset) (h : List ℕ) :
    stOf G K S h = stOf G K S' h := by
  have hpre : ∀ k st, pre G K S k st = pre G K S' k st := by
    intro k st
    unfold pre
    split_ifs
    · exact runEvents_trees_congr G K st (hS _)
    · rfl
  have hstep : slotStep G K S = slotStep G K S' := by
    funext k st x
    simp only [slotStep, hpre]
  unfold stOf
  rw [hstep]

/-- The machine's tree list of batch `b`: the tree edges `f` with `tb f = b + 1`, in edge order
(empty beyond the horizon `M`). -/
def mtF (tb : ℕ → ℕ) (M b : ℕ) : List (Fin m) :=
  if b ≤ M then (List.finRange m).filter (fun f : Fin m => tb (f : ℕ) = b + 1) else []

/-- `S` with the machine's tree lists. -/
def machS (S : Schedule (Fin m)) (tb : ℕ → ℕ) (M : ℕ) : Schedule (Fin m) :=
  ⟨S.t, mtF tb M, S.mean⟩

lemma machS_trees (S : Schedule (Fin m)) (tb : ℕ → ℕ) {M b : ℕ} (hb : b ≤ M) :
    (machS S tb M).trees b = (List.finRange m).filter (fun f : Fin m => tb (f : ℕ) = b + 1) := by
  simp [machS, mtF, hb]

/-- The machine's tree lists have the schedule's tree sets. -/
lemma machS_toFinset {S : Schedule (Fin m)} {tb : ℕ → ℕ} {M : ℕ}
    (htb : ∀ b ≤ M, ∀ f : Fin m, f ∈ S.trees b ↔ tb f = b + 1)
    (hS0 : ∀ b, M < b → S.trees b = []) (b : ℕ) :
    (S.trees b).toFinset = ((machS S tb M).trees b).toFinset := by
  by_cases hb : b ≤ M
  · ext f
    rw [machS_trees S tb hb, List.mem_toFinset, List.mem_toFinset, List.mem_filter, htb b hb f]
    simp
  · rw [hS0 b (by omega)]
    simp [machS, mtF, hb]

/-- **Same process states.** -/
theorem stOf_machS (G : Multigraph V (Fin m)) (K : ℕ) {S : Schedule (Fin m)} {tb : ℕ → ℕ}
    {M : ℕ} (htb : ∀ b ≤ M, ∀ f : Fin m, f ∈ S.trees b ↔ tb f = b + 1)
    (hS0 : ∀ b, M < b → S.trees b = []) (h : List ℕ) :
    stOf G K (machS S tb M) h = stOf G K S h :=
  (stOf_congr_trees G K (fun b => machS_toFinset htb hS0 b) h).symm

/-- **Same slot law.** -/
theorem slotLawS_machS (S : Schedule (Fin m)) (tb : ℕ → ℕ) (M : ℕ) :
    slotLawS (machS S tb M) = slotLawS S := rfl

/-- The truncated schedule has no trees beyond the horizon. -/
lemma truncS_trees_beyond (S : Schedule (Fin m)) {M b : ℕ} (hb : M < b) :
    (truncS S M).trees b = [] := by
  simp [truncS, show ¬ b ≤ M by omega]

end Trees

/-! ### (B) The grid schedule's means -/

section GridMeans

variable {m : ℕ} [Nonempty (Fin m)] {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ}
  {t₀ : ℝ} {cap : Fin m → ℝ} {δ : ℝ}

lemma grid_mean_zero (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
    (hcap : ∀ a, 0 ≤ cap a) (a : Fin m) :
    ((gridSchedule Γ Tr τ t₀ cap).mean 0 a : ℝ) = cap a * lp Γ Tr τ t₀ a 0 := by
  simp only [gridSchedule, gridMean]
  exact Real.coe_toNNReal _ (mul_nonneg (hcap a) (lp_pos hΓ hδ ht₀ a 0).le)

lemma grid_mean_succ (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
    (hcap : ∀ a, 0 ≤ cap a) (a : Fin m) (j : ℕ) :
    ((gridSchedule Γ Tr τ t₀ cap).mean (j + 1) a : ℝ) =
      cap a * (lp Γ Tr τ t₀ a (j + 1) - lp Γ Tr τ t₀ a j) := by
  simp only [gridSchedule, gridMean]
  exact Real.coe_toNNReal _ (mul_nonneg (hcap a) (sub_nonneg.2 (lp_mono hΓ hδ ht₀ a j)))

end GridMeans

/-! ### (C) The mean program -/

section Eval

variable {w : ℕ}

lemma ifp {c : Prop} [Decidable c] (h : c) {α : Sort*} {a b : α} : (if c then a else b) = a := by
  simp [h]

lemma ifn {c : Prop} [Decidable c] (h : ¬c) {α : Sort*} {a b : α} : (if c then a else b) = b := by
  simp [h]

lemma ev_r {st : State} {r v : ℕ} (h : st.regs r = v) : (Expr.reg r).eval w st = some v := by
  simp [Expr.eval, h]

lemma rev_r {st : State} {r : ℕ} {v : ℝ} (h : st.rregs r = v) :
    (RExpr.reg r).eval w st = some v := by
  simp [RExpr.eval, h]

theorem X_rassign {p : Program} {ω : ℕ → Bool} {st : State} {r : ℕ} {e : RExpr} {v : ℝ}
    (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.rassign r e)
      (fun o st' => o = .normal ∧ st' = { st with rregs := Function.update st.rregs r v })
      (e.size + 1) :=
  triple_conseq (triple_rassign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

lemma ev_mod {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : x < 2 ^ w) :
    (Expr.bin .mod a b).eval w st = some (x % y) :=
  ev_bin ha hb (by simp only [BinOp.eval]; exact lt_of_le_of_lt (Nat.mod_le _ _) h)

lemma ev_div {st : State} {a b : Expr} {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : x < 2 ^ w) :
    (Expr.bin .div a b).eval w st = some (x / y) :=
  ev_bin ha hb (by simp only [BinOp.eval]; exact lt_of_le_of_lt (Nat.div_le_self _ _) h)

end Eval

/-- Slot indices of batches up to the horizon. -/
lemma idx_lt {m M b a : ℕ} (hb : b ≤ M) (ha : a < m) : b * m + a < (M + 1) * m := by
  have : b * m ≤ M * m := Nat.mul_le_mul_right m hb
  nlinarith

lemma batch_le {m M k : ℕ} (hm : 0 < m) (hk : k < (M + 1) * m) : k / m ≤ M := by
  have := (Nat.div_lt_iff_lt_mul hm).2 hk
  omega

section MeanProg

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Guard `k < L`. -/
def guardM : Expr := .bin .lt (.reg 40) (.reg 41)
/-- The edge of slot `k`: `OR[k mod m]`. -/
def aE : Expr := .load (.bin .add (.reg 46) (.bin .mod (.reg 40) (.reg 42)))
/-- The batch of slot `k`: `k / m`. -/
def bE : Expr := .bin .div (.reg 40) (.reg 42)
/-- `lp_b(a)`. -/
def curE : RExpr := .load (.bin .add (.reg 44) (.bin .add (.bin .mul (.reg 48) (.reg 42)) (.reg 47)))
/-- `lp_{b−1}(a)`. -/
def prvE : RExpr :=
  .load (.bin .add (.reg 44) (.bin .add (.bin .mul (.bin .sub (.reg 48) (.const 1)) (.reg 42))
    (.reg 47)))
/-- `lp_0(a)`. -/
def fstE : RExpr := .load (.bin .add (.reg 44) (.reg 47))
/-- Address `Y + 2k`. -/
def yA : Expr := .bin .add (.reg 43) (.bin .add (.reg 40) (.reg 40))
/-- Address `Y + 2k + 1`. -/
def dA : Expr := .bin .add yA (.const 1)
/-- `1 / c_a`. -/
def dE : RExpr := .load (.bin .add (.reg 45) (.reg 47))

/-- One slot. -/
def mBody : Stmt :=
  .seq (.assign 47 aE) (.seq (.assign 48 bE)
    (.seq (.cond (.reg 48) (.rassign 1 (.sub curE prvE)) (.rassign 1 fstE))
    (.seq (.rstore yA (.reg 1)) (.seq (.rstore dA dE)
      (.assign 40 (.bin .add (.reg 40) (.const 1)))))))

/-- **The mean program.** Registers: `40` slot counter, `41 = L`, `42 = m`, `43 = Y`, `44 = P`,
`45 = R`, `46 = OR`; scratch `47, 48` and real register `1`. -/
def meanProg : Stmt := .seq (.assign 40 (.const 0)) (.loop guardM mBody)

/-- The numerator written for slot `k`. -/
def yv (Pv : ℕ → ℝ) (orT : ℕ → ℕ) (m k : ℕ) : ℝ :=
  if k / m = 0 then Pv (orT (k % m))
  else Pv (k / m * m + orT (k % m)) - Pv ((k / m - 1) * m + orT (k % m))

/-- The denominator written for slot `k`. -/
def dv (Rv : ℕ → ℝ) (orT : ℕ → ℕ) (m k : ℕ) : ℝ := Rv (orT (k % m))

/-- The registers of the mean program. -/
def MRegs (L m Y P R OR : ℕ) (st : State) : Prop :=
  st.regs 41 = L ∧ st.regs 42 = m ∧ st.regs 43 = Y ∧ st.regs 44 = P ∧ st.regs 45 = R ∧
    st.regs 46 = OR

/-- The loop invariant after `k` slots. -/
def MInv (L m Y P R OR : ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (Pv Rv : ℕ → ℝ) (orT : ℕ → ℕ) (k : ℕ)
    (st : State) : Prop :=
  st.regs 40 = k ∧ k ≤ L ∧ MRegs L m Y P R OR st ∧ st.mem = M0 ∧ (∀ x < Y, st.rmem x = R0 x) ∧
    ∀ k' < k, st.rmem (Y + (k' + k')) = yv Pv orT m k' ∧ st.rmem (Y + (k' + k') + 1) = dv Rv orT m k'

variable {L m M Y P R OR : ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ} {Pv Rv : ℕ → ℝ} {orT : ℕ → ℕ}

/-- The hypotheses on the input. -/
structure MHyp (L m M Y P R OR : ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (Pv Rv : ℕ → ℝ) (orT : ℕ → ℕ)
    (w : ℕ) : Prop where
  hm : 0 < m
  hL : L = (M + 1) * m
  hPY : P + L ≤ Y
  hRY : R + m ≤ Y
  hW : Y + (L + L) + 1 < 2 ^ w
  hORw : OR + m < 2 ^ w
  hP : ∀ i < L, R0 (P + i) = Pv i
  hR : ∀ a < m, R0 (R + a) = Rv a
  hOR : ∀ j < m, M0 (OR + j) = orT j
  horT : ∀ j < m, orT j < m

/-- **One slot.** -/
theorem mBody_triple (H : MHyp L m M Y P R OR M0 R0 Pv Rv orT w) (k : ℕ) (hk : k < L) :
    Triple w p ω (MInv L m Y P R OR M0 R0 Pv Rv orT k) mBody
      (fun o st => o = .normal ∧ MInv L m Y P R OR M0 R0 Pv Rv orT (k + 1) st) 61 := by
  refine X_of fun st ⟨h40, _, ⟨h41, h42, h43, h44, h45, h46⟩, hmem, hfr, hout⟩ => ?_
  have hm := H.hm
  have hW := H.hW
  have hj : k % m < m := Nat.mod_lt _ hm
  set a := orT (k % m) with ha_def
  have ha : a < m := H.horT _ hj
  set b := k / m with hb_def
  have hbM : b ≤ M := batch_le hm (H.hL ▸ hk)
  have hbk : b ≤ k := Nat.div_le_self k m
  have hidx : b * m + a < L := H.hL ▸ idx_lt hbM ha
  have hidx' : (b - 1) * m + a < L := by
    have : (b - 1) * m ≤ b * m := Nat.mul_le_mul_right m (Nat.sub_le b 1)
    omega
  have hPY := H.hPY
  have hRY := H.hRY
  have hORw := H.hORw
  have hkw : k < 2 ^ w := by omega
  have hmw : m < 2 ^ w := by omega
  -- the edge
  have e1 : aE.eval w st = some a := by
    unfold aE
    rw [ev_load (ev_add (ev_r h46) (ev_mod (ev_r h40) (ev_r h42) hkw) (by omega)), hmem,
      H.hOR _ hj]
  unfold mBody
  refine triple_cost_mono (X_seq (B₂ := 53) (X_assign e1) ?_) (by simp [aE, Expr.size])
  set st1 : State := { st with regs := Function.update st.regs 47 a }
  have r1 : ∀ r, r ≠ 47 → st1.regs r = st.regs r := fun r hr => by
    simp [st1, Function.update_of_ne hr]
  have e2 : bE.eval w st1 = some b := by
    unfold bE
    exact ev_div (ev_r ((r1 40 (by decide)).trans h40)) (ev_r ((r1 42 (by decide)).trans h42)) hkw
  refine triple_cost_mono (X_seq (B₂ := 48) (X_assign e2) ?_) (by simp [bE, Expr.size])
  set st2 : State := { st1 with regs := Function.update st1.regs 48 b }
  have r2 : ∀ r, r ≠ 47 → r ≠ 48 → st2.regs r = st.regs r := fun r hr hr' => by
    simp only [st2, Function.update_of_ne hr']; exact r1 r hr
  have r2a : st2.regs 47 = a := by simp [st2, st1]
  have r2b : st2.regs 48 = b := by simp [st2]
  have hrm2 : st2.rmem = st.rmem := rfl
  -- the value
  set y := yv Pv orT m k with hy
  have e3 : Triple w p ω (· = st2) (.cond (.reg 48) (.rassign 1 (.sub curE prvE)) (.rassign 1 fstE))
      (fun o x => o = .normal ∧ x = { st2 with rregs := Function.update st2.rregs 1 y }) 22 := by
    by_cases hb0 : b = 0
    · have ef : fstE.eval w st2 = some y := by
        unfold fstE
        rw [rev_load (ev_add (ev_r ((r2 44 (by decide) (by decide)).trans h44)) (ev_r r2a)
          (by omega)), hrm2, hfr _ (by omega), H.hP _ (by omega), hy, yv]
        simp [← hb_def, hb0, ha_def]
      exact triple_cost_mono (X_condF (ev_r (r2b.trans hb0)) (X_rassign ef))
        (by simp [fstE, Expr.size, RExpr.size])
    · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 hb0
      have hbm : b * m < 2 ^ w := by
        have : b * m ≤ b * m + a := Nat.le_add_right _ _
        omega
      have hbm' : (b - 1) * m < 2 ^ w := by
        have : (b - 1) * m ≤ b * m := Nat.mul_le_mul_right m (Nat.sub_le b 1)
        omega
      have r44 := (r2 44 (by decide) (by decide)).trans h44
      have r42 := (r2 42 (by decide) (by decide)).trans h42
      have ec : curE.eval w st2 = some (Pv (b * m + a)) := by
        unfold curE
        rw [rev_load (ev_add (ev_r r44) (ev_add (ev_mul (ev_r r2b) (ev_r r42) hbm) (ev_r r2a)
          (by omega)) (by omega)), hrm2, hfr _ (by omega), H.hP _ hidx]
      have ep : prvE.eval w st2 = some (Pv ((b - 1) * m + a)) := by
        unfold prvE
        rw [rev_load (ev_add (ev_r r44) (ev_add (ev_mul (ev_sub (ev_r r2b)
          (ev_const (show 1 < 2 ^ w by omega)) (by omega)) (ev_r r42) hbm') (ev_r r2a)
          (by omega)) (by omega)), hrm2, hfr _ (by omega), H.hP _ hidx']
      have es : (RExpr.sub curE prvE).eval w st2 = some y := by
        rw [rev_sub ec ep, hy, yv]
        simp [← hb_def, hb0, ha_def]
      exact triple_cost_mono (X_condT (ev_r r2b) hb0 (X_rassign es))
        (by simp [curE, prvE, Expr.size, RExpr.size])
  refine triple_cost_mono (X_seq (B₂ := 25) e3 ?_) le_rfl
  set st3 : State := { st2 with rregs := Function.update st2.rregs 1 y }
  have r3 : ∀ r, r ≠ 47 → r ≠ 48 → st3.regs r = st.regs r := r2
  have e4a : yA.eval w st3 = some (Y + (k + k)) := by
    unfold yA
    exact ev_add (ev_r ((r3 43 (by decide) (by decide)).trans h43))
      (ev_add (ev_r ((r3 40 (by decide) (by decide)).trans h40))
        (ev_r ((r3 40 (by decide) (by decide)).trans h40)) (by omega)) (by omega)
  have e4b : (RExpr.reg 1).eval w st3 = some y := rev_r (by simp [st3])
  refine triple_cost_mono (X_seq (B₂ := 17) (X_rstore e4a e4b) ?_) (by simp [yA, Expr.size, RExpr.size])
  set st4 : State := { st3 with rmem := Function.update st3.rmem (Y + (k + k)) y, touched := st3.touch (Y + (k + k)) }
  have r4 : ∀ r, r ≠ 47 → r ≠ 48 → st4.regs r = st.regs r := r3
  have e5a : dA.eval w st4 = some (Y + (k + k) + 1) := by
    unfold dA yA
    exact ev_add (ev_add (ev_r ((r4 43 (by decide) (by decide)).trans h43))
      (ev_add (ev_r ((r4 40 (by decide) (by decide)).trans h40))
        (ev_r ((r4 40 (by decide) (by decide)).trans h40)) (by omega)) (by omega))
      (ev_const (show 1 < 2 ^ w by omega)) (by omega)
  have e5b : dE.eval w st4 = some (dv Rv orT m k) := by
    unfold dE
    rw [rev_load (ev_add (ev_r ((r4 45 (by decide) (by decide)).trans h45)) (ev_r r2a) (by omega))]
    simp only [st4, st3, st2, st1]
    rw [Function.update_of_ne (by omega), hfr _ (by omega), H.hR _ ha, dv]
  refine triple_cost_mono (X_seq (B₂ := 4) (X_rstore e5a e5b) ?_) (by simp [dA, yA, dE, Expr.size, RExpr.size])
  set st5 : State := { st4 with rmem := Function.update st4.rmem (Y + (k + k) + 1) (dv Rv orT m k), touched := st4.touch (Y + (k + k) + 1) }
  have r5 : ∀ r, r ≠ 47 → r ≠ 48 → st5.regs r = st.regs r := r4
  have e6 : (Expr.bin .add (.reg 40) (.const 1)).eval w st5 = some (k + 1) :=
    ev_add (ev_r ((r5 40 (by decide) (by decide)).trans h40)) (ev_const (by omega)) (by omega)
  refine X_fin (X_assign e6) ?_ (by simp [Expr.size])
  refine ⟨rfl, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · simp
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;> simp
    · exact (r5 41 (by decide) (by decide)).trans h41
    · exact (r5 42 (by decide) (by decide)).trans h42
    · exact (r5 43 (by decide) (by decide)).trans h43
    · exact (r5 44 (by decide) (by decide)).trans h44
    · exact (r5 45 (by decide) (by decide)).trans h45
    · exact (r5 46 (by decide) (by decide)).trans h46
  · exact hmem
  · intro x hx
    simp only [st5, st4, st3, st2, st1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hfr x hx
  · intro k' hk'
    simp only [st5, st4, st3, st2, st1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hlt | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hout k' hlt
    · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
      exact ⟨rfl, rfl⟩

/-- **The mean program.** From the registers and the input, it writes the numerator and the
denominator of every slot `k < L` at `Y + 2k`, `Y + 2k + 1`, changes no word memory and no real
memory below `Y`, at cost `≤ 65 L + 7`. -/
theorem meanProg_triple (H : MHyp L m M Y P R OR M0 R0 Pv Rv orT w) :
    Triple w p ω (fun st => MRegs L m Y P R OR st ∧ st.mem = M0 ∧ ∀ x < Y, st.rmem x = R0 x)
      meanProg (fun o st => o = .normal ∧ MInv L m Y P R OR M0 R0 Pv Rv orT L st)
      (L * 65 + 7) := by
  have hW := H.hW
  have hLw : L < 2 ^ w := by omega
  have hloop := triple_loop (w := w) (p := p) (ω := ω)
    (I := fun r st => r ≤ L ∧ MInv L m Y P R OR M0 R0 Pv Rv orT (L - r) st) (e := guardM) (b := 61)
    (fun r st ⟨hr, h40, _, ⟨h41, _⟩, _⟩ => ⟨1, by
      rw [guardM, ev_lt (ev_r h40) (ev_r h41) (by omega)]; simp [show L - (r + 1) < L by omega],
      one_ne_zero⟩)
    (fun st ⟨_, h40, _, ⟨h41, _⟩, _⟩ => by
      rw [guardM, ev_lt (ev_r h40) (ev_r h41) (by omega)]; simp)
    (fun r st hst => by
      obtain ⟨n, o, st', c, he, ⟨ho, hI⟩, hc⟩ :=
        mBody_triple (p := p) (ω := ω) H (L - (r + 1)) (by omega) st hst.2
      exact ⟨n, o, st', c, he, ⟨ho, by omega, by rwa [show L - (r + 1) + 1 = L - r by omega] at hI⟩,
        hc⟩) L
  unfold meanProg
  refine triple_cost_mono (triple_seq (B₁ := 2)
    (M := fun st => MInv L m Y P R OR M0 R0 Pv Rv orT 0 st) ?_
    (triple_conseq (P' := fun st => MInv L m Y P R OR M0 R0 Pv Rv orT 0 st) hloop ?_ ?_ le_rfl))
    (by simp [guardM, Expr.size]; ring_nf; omega)
  · refine X_of fun st ⟨⟨h41, h42, h43, h44, h45, h46⟩, hmem, hfr⟩ => ?_
    refine X_fin (X_assign (ev_const (show 0 < 2 ^ w by omega))) ?_ (by simp [Expr.size])
    refine ⟨rfl, by simp, Nat.zero_le _, ?_, hmem, hfr, fun k' hk' => by omega⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
  · intro st hst
    simpa using hst
  · rintro o st ⟨ho, _, hI⟩
    exact ⟨ho, by simpa using hI⟩

end MeanProg

/-! ### (D) The written means are the grid schedule's means -/

section GridLink

variable {m : ℕ} [Nonempty (Fin m)] {Γ : Fin m → Set ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ}
  {t₀ : ℝ} {cap : Fin m → ℝ} {δ : ℝ}

/-- The slot-edge table. -/
def orTab (m : ℕ) [Nonempty (Fin m)] (j : ℕ) : ℕ := (slotEdge (E := Fin m) j : ℕ)

lemma orTab_lt (j : ℕ) : orTab m j < m := (slotEdge (E := Fin m) j).2

lemma orTab_mod (k : ℕ) : orTab m (k % m) = (slotEdge (E := Fin m) k : ℕ) := by
  rw [orTab, EventGen.slotEdge_mod]

lemma slotBatch_fin (k : ℕ) : slotBatch (E := Fin m) k = k / m := by
  simp [slotBatch]

/-- The numerators, extended by `0` beyond the last slot. -/
def ySl (Pv : ℕ → ℝ) (m L k : ℕ) [Nonempty (Fin m)] : ℝ :=
  if k < L then yv Pv (orTab m) m k else 0

/-- The denominators, extended by `1` beyond the last slot. -/
def dSl (Rv : ℕ → ℝ) (m L k : ℕ) [Nonempty (Fin m)] : ℝ :=
  if k < L then dv Rv (orTab m) m k else 1

variable (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
include hΓ hδ ht₀

/-- **The written means are the truncated grid schedule's means**, for every slot. The input
tables hold `lp Γ Tr τ t₀ a b` at `b m + a` and `1 / c_a` at `a`. -/
theorem grid_means (hcap : ∀ a, 0 < cap a) {M : ℕ} {Pv Rv : ℕ → ℝ}
    (hPv : ∀ b ≤ M, ∀ a : Fin m, Pv (b * m + a) = lp Γ Tr τ t₀ a b)
    (hRv : ∀ a : Fin m, Rv a = (cap a)⁻¹) (k : ℕ) :
    ((truncS (gridSchedule Γ Tr τ t₀ cap) M).mean (slotBatch (E := Fin m) k)
      (slotEdge k) : ℝ) = ySl Pv m ((M + 1) * m) k / dSl Rv m ((M + 1) * m) k := by
  have hm : 0 < m := Fin.pos (Classical.arbitrary (Fin m))
  rw [slotBatch_fin, ySl, dSl]
  by_cases hk : k < (M + 1) * m
  · have hb := batch_le hm hk
    simp only [hk, ↓reduceIte, yv, dv, orTab_mod, truncS, hb]
    rw [hRv]
    set e := slotEdge (E := Fin m) k
    have hcap0 : ∀ a, 0 ≤ cap a := fun a => (hcap a).le
    rcases Nat.eq_zero_or_pos (k / m) with h0 | hpos
    · have h1 := hPv 0 (Nat.zero_le _) e
      simp only [zero_mul, zero_add] at h1
      simp only [h0, ↓reduceIte]
      rw [grid_mean_zero hΓ hδ ht₀ hcap0 e, h1, div_inv_eq_mul, mul_comm]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp only [hj, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      rw [grid_mean_succ hΓ hδ ht₀ hcap0 e, hPv (j + 1) (by omega) e, hPv j (by omega) e,
        div_inv_eq_mul, mul_comm]
  · have hb : ¬ k / m ≤ M := by
      intro h
      exact hk (by
        have := Nat.lt_mul_div_succ k hm
        nlinarith)
    simp [truncS, hb, hk]

/-- The written numerators are nonnegative (the cell lengths are). -/
theorem ySl_nonneg {M : ℕ} {Pv : ℕ → ℝ}
    (hPv : ∀ b ≤ M, ∀ a : Fin m, Pv (b * m + a) = lp Γ Tr τ t₀ a b) (k : ℕ) :
    0 ≤ ySl Pv m ((M + 1) * m) k := by
  have hm : 0 < m := Fin.pos (Classical.arbitrary (Fin m))
  unfold ySl
  split_ifs with hk
  · have hb := batch_le hm hk
    set a : Fin m := ⟨orTab m (k % m), orTab_lt _⟩
    have ha : orTab m (k % m) = (a : ℕ) := rfl
    unfold yv
    split_ifs with h0
    · have h1 := hPv 0 (Nat.zero_le _) a
      simp only [zero_mul, zero_add] at h1
      rw [ha, h1]; exact (lp_pos hΓ hδ ht₀ a 0).le
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [ha, hj, Nat.succ_sub_one, hPv (j + 1) (by omega) a, hPv j (by omega) a]
      exact sub_nonneg.2 (lp_mono hΓ hδ ht₀ a j)
  · exact le_rfl

omit hΓ hδ ht₀ in
/-- The written denominators are positive. -/
theorem dSl_pos (hcap : ∀ a, 0 < cap a) {L : ℕ} {Rv : ℕ → ℝ}
    (hRv : ∀ a : Fin m, Rv a = (cap a)⁻¹) (k : ℕ) : 0 < dSl Rv m L k := by
  unfold dSl dv
  split_ifs
  · rw [show orTab m (k % m) = ((⟨orTab m (k % m), orTab_lt _⟩ : Fin m) : ℕ) from rfl, hRv]
    exact inv_pos.2 (hcap _)
  · exact one_pos

omit hΓ hδ ht₀ in
/-- The truncated grid schedule's tree lists, written in edge order, give the same process. -/
theorem stOf_machS_grid {V : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V (Fin m))
    (K : ℕ) {M : ℕ} {tb : ℕ → ℕ}
    (htb : ∀ b ≤ M, ∀ f : Fin m, f ∈ (gridSchedule Γ Tr τ t₀ cap).trees b ↔ tb f = b + 1)
    (h : List ℕ) :
    stOf G K (machS (truncS (gridSchedule Γ Tr τ t₀ cap) M) tb M) h =
      stOf G K (truncS (gridSchedule Γ Tr τ t₀ cap) M) h :=
  stOf_machS G K (fun b hb f => by simpa [truncS, hb] using htb b hb f)
    (fun b hb => truncS_trees_beyond _ hb) h

end GridLink

/-- **The written slots, as the slot sampler reads them.** -/
theorem means_written {m L Y P R OR : ℕ} [Nonempty (Fin m)] {M0 : ℕ → ℕ} {R0 Pv Rv : ℕ → ℝ}
    {st : State} (hI : MInv L m Y P R OR M0 R0 Pv Rv (orTab m) L st) :
    ∀ k < L, st.rmem (Y + (k + k)) = ySl Pv m L k ∧ st.rmem (Y + (k + k) + 1) = dSl Rv m L k :=
  fun k hk => by
    obtain ⟨h1, h2⟩ := hI.2.2.2.2.2 k hk
    exact ⟨by rw [h1, ySl, ifp hk], by rw [h2, dSl, ifp hk]⟩


/-! ### (E) The tree tables -/

section TreeLists

/-- The tree edges written after `k` slots, in order: slot `k' = b m + f` contributes `f` when
`tb f = b + 1`. -/
def outL (tb : ℕ → ℕ) (m k : ℕ) : List ℕ :=
  ((List.range k).filter (fun k' => tb (k' % m) = k' / m + 1)).map (· % m)

/-- The tree edges of batch `b`, in edge order. -/
def mtl (tb : ℕ → ℕ) (m b : ℕ) : List ℕ := (List.range m).filter (fun f => tb f = b + 1)

lemma outL_zero (tb : ℕ → ℕ) (m : ℕ) : outL tb m 0 = [] := rfl

lemma outL_succ (tb : ℕ → ℕ) (m k : ℕ) :
    outL tb m (k + 1) = outL tb m k ++ (if tb (k % m) = k / m + 1 then [k % m] else []) := by
  unfold outL
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : tb (k % m) = k / m + 1 <;> simp [h]

lemma outL_prefix (tb : ℕ → ℕ) (m j : ℕ) : ∀ d, ∃ t, outL tb m (j + d) = outL tb m j ++ t
  | 0 => ⟨[], by simp⟩
  | d + 1 => by
    obtain ⟨t, ht⟩ := outL_prefix tb m j d
    exact ⟨t ++ _, by rw [← Nat.add_assoc, outL_succ, ht, List.append_assoc]⟩

lemma outL_batch (tb : ℕ → ℕ) {m : ℕ} (hm : 0 < m) (b : ℕ) :
    outL tb m ((b + 1) * m) = outL tb m (b * m) ++ mtl tb m b := by
  have hmod : ∀ f < m, (b * m + f) % m = f ∧ (b * m + f) / m = b := fun f hf => by
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hf, Nat.zero_add]
  rw [show (b + 1) * m = b * m + m by ring, outL, List.range_add, List.filter_append,
    List.map_append]
  congr 1
  rw [List.filter_map, List.map_map, mtl]
  have hf : ((List.range m).filter ((fun k' => decide (tb (k' % m) = k' / m + 1)) ∘ (b * m + ·))) =
      (List.range m).filter (fun f => decide (tb f = b + 1)) := by
    refine List.filter_congr fun f hf => ?_
    have := hmod f (List.mem_range.1 hf)
    simp [this.1, this.2]
  rw [hf]
  conv_rhs => rw [← List.map_id ((List.range m).filter (fun f => decide (tb f = b + 1)))]
  refine List.map_congr_left fun f hf' => ?_
  have := hmod f (List.mem_range.1 (List.mem_of_mem_filter hf'))
  simp [this.1]

lemma mtl_eq_map {m : ℕ} (tb : ℕ → ℕ) (b : ℕ) :
    ((List.finRange m).filter (fun f : Fin m => tb (f : ℕ) = b + 1)).map Fin.val = mtl tb m b := by
  have h := (List.filter_map (f := Fin.val) (p := fun f => decide (tb f = b + 1))
    (l := List.finRange m)).symm
  rw [List.map_coe_finRange_eq_range] at h
  exact h

end TreeLists

section TabProg

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Guard `k < L`. -/
def guardT : Expr := .bin .lt (.reg 50) (.reg 51)

/-- One slot of the tree-table program: at a batch start record the offset; if the slot's edge is
a tree edge of this batch, append it. -/
def tBody : Stmt :=
  .seq (.seq (.assign 57 (.bin .mod (.reg 50) (.reg 52)))
    (.seq (.assign 58 (.bin .div (.reg 50) (.reg 52)))
    (.cond (.bin .eq (.reg 57) (.const 0)) (.store (.bin .add (.reg 54) (.reg 58)) (.reg 56))
      .nop)))
  (.seq (.cond (.bin .eq (.load (.bin .add (.reg 53) (.reg 57))) (.bin .add (.reg 58) (.const 1)))
    (.seq (.store (.bin .add (.reg 55) (.reg 56)) (.reg 57))
      (.assign 56 (.bin .add (.reg 56) (.const 1)))) .nop)
  (.assign 50 (.bin .add (.reg 50) (.const 1))))

/-- **The tree-table program.** Registers: `50` slot counter, `51 = L`, `52 = m`, `53 = TB`,
`54 = TO`, `55 = TL`; `56` the number of tree edges written; scratch `57, 58`. -/
def tabProg : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 56 (.const 0)) (.seq (.loop guardT tBody)
    (.store (.bin .add (.reg 54) (.bin .div (.reg 51) (.reg 52))) (.reg 56))))

/-- The registers of the tree-table program. -/
def TRegs (L m TB TO TL : ℕ) (st : State) : Prop :=
  st.regs 51 = L ∧ st.regs 52 = m ∧ st.regs 53 = TB ∧ st.regs 54 = TO ∧ st.regs 55 = TL

/-- The hypotheses of the tree-table program. -/
structure THyp (L m M TB TO TL : ℕ) (M0 : ℕ → ℕ) (tb : ℕ → ℕ) (w : ℕ) : Prop where
  hm : 0 < m
  hL : L = (M + 1) * m
  hTB : TB + m ≤ TO
  hTO : TO + M + 2 ≤ TL
  hW : TL + L + 1 < 2 ^ w
  htb : ∀ f < m, M0 (TB + f) = tb f

/-- The memory facts after `k` slots. -/
def TMem (L m TO TL : ℕ) (M0 : ℕ → ℕ) (tb : ℕ → ℕ) (k k' : ℕ) (st : State) : Prop :=
  (∀ x, x < TO ∨ TL + L ≤ x → st.mem x = M0 x) ∧
    (∀ i < (outL tb m k).length, st.mem (TL + i) = (outL tb m k).getD i 0) ∧
    ∀ b, b * m < k' → st.mem (TO + b) = (outL tb m (b * m)).length

/-- The loop invariant after `k` slots. -/
def TInv (L m TB TO TL : ℕ) (M0 : ℕ → ℕ) (tb : ℕ → ℕ) (k : ℕ) (st : State) : Prop :=
  st.regs 50 = k ∧ k ≤ L ∧ TRegs L m TB TO TL st ∧ st.regs 56 = (outL tb m k).length ∧
    TMem L m TO TL M0 tb k k st

lemma outL_length_le (tb : ℕ → ℕ) (m k : ℕ) : (outL tb m k).length ≤ k := by
  unfold outL
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

variable {L m M TB TO TL : ℕ} {M0 : ℕ → ℕ} {tb : ℕ → ℕ}

/-- **One slot.** -/
theorem tBody_triple (H : THyp L m M TB TO TL M0 tb w) (k : ℕ) (hk : k < L) :
    Triple w p ω (TInv L m TB TO TL M0 tb k) tBody
      (fun o st => o = .normal ∧ TInv L m TB TO TL M0 tb (k + 1) st) 47 := by
  have hm := H.hm
  have hW := H.hW
  have hTO := H.hTO
  have hTB := H.hTB
  have hj : k % m < m := Nat.mod_lt _ hm
  have hbM : k / m ≤ M := batch_le hm (H.hL ▸ hk)
  have hlen := outL_length_le tb m k
  have hkw : k < 2 ^ w := by omega
  have hdm := Nat.div_add_mod k m
  -- after the two assignments and the offset record
  let A1 : State → Prop := fun st => st.regs 50 = k ∧ st.regs 57 = k % m ∧ st.regs 58 = k / m ∧
    TRegs L m TB TO TL st ∧ st.regs 56 = (outL tb m k).length ∧ TMem L m TO TL M0 tb k (k + 1) st
  have hA1 : Triple w p ω (TInv L m TB TO TL M0 tb k)
      (.seq (.assign 57 (.bin .mod (.reg 50) (.reg 52)))
      (.seq (.assign 58 (.bin .div (.reg 50) (.reg 52)))
      (.cond (.bin .eq (.reg 57) (.const 0)) (.store (.bin .add (.reg 54) (.reg 58)) (.reg 56))
        .nop))) (fun o st => o = .normal ∧ A1 st) 19 := by
    refine X_of fun st ⟨h50, _, ⟨h51, h52, h53, h54, h55⟩, h56, hfr, hTL, hTOm⟩ => ?_
    refine triple_cost_mono (X_seq (B₂ := 14) (X_assign (ev_mod (ev_r h50) (ev_r h52) hkw)) ?_)
      (by simp [Expr.size])
    refine triple_cost_mono (X_seq (B₂ := 9) (X_assign (ev_div (ev_r (v := k) (by simp [h50]))
      (ev_r (v := m) (by simp [h52])) hkw)) ?_) (by simp [Expr.size])
    set st2 : State := { st with regs := Function.update (Function.update st.regs 57 (k % m)) 58 (k / m) }
    have r2 : ∀ r, r ≠ 57 → r ≠ 58 → st2.regs r = st.regs r := fun r h1 h2 => by
      simp [st2, Function.update_of_ne h1, Function.update_of_ne h2]
    have r57 : st2.regs 57 = k % m := by simp [st2]
    have r58 : st2.regs 58 = k / m := by simp [st2]
    have hregs : TRegs L m TB TO TL st2 := ⟨(r2 51 (by decide) (by decide)).trans h51,
      (r2 52 (by decide) (by decide)).trans h52, (r2 53 (by decide) (by decide)).trans h53,
      (r2 54 (by decide) (by decide)).trans h54, (r2 55 (by decide) (by decide)).trans h55⟩
    have ec : (Expr.bin .eq (.reg 57) (.const 0)).eval w st2 = some (if k % m = 0 then 1 else 0) :=
      ev_eq (ev_r r57) (ev_const (by omega)) (by omega)
    by_cases hj0 : k % m = 0
    · have hkb : k = k / m * m := by rw [hj0] at hdm; linarith [Nat.mul_comm m (k / m)]
      refine triple_cost_mono (X_condT ec (by simp [hj0])
        (X_fin (X_store (ev_add (ev_r hregs.2.2.2.1) (ev_r r58) (by omega))
          (ev_r ((r2 56 (by decide) (by decide)).trans h56))) ?_ le_rfl)) (by simp [Expr.size])
      refine ⟨rfl, (r2 50 (by decide) (by decide)).trans h50, r57, r58, hregs,
        (r2 56 (by decide) (by decide)).trans h56, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Function.update_apply]
        rw [ifn (by omega)]
        exact hfr x hx
      · intro i hi
        simp only [Function.update_apply]
        rw [ifn (by omega)]
        exact hTL i hi
      · intro b hb
        simp only [Function.update_apply]
        by_cases hbe : b * m = k
        · have : b = k / m := by
            have := Nat.eq_of_mul_eq_mul_right hm (hbe.trans hkb)
            exact this
          subst this
          rw [ifp rfl, hbe]
        · have hb' : b * m < k := by omega
          have hbb : b < k / m := by
            rw [hkb] at hb'
            exact Nat.lt_of_mul_lt_mul_right hb'
          rw [ifn (by omega)]
          exact hTOm b hb'
    · refine triple_cost_mono (X_condF (by simpa [hj0] using ec) (X_fin X_nop ?_ le_rfl))
        (by simp [Expr.size])
      refine ⟨rfl, (r2 50 (by decide) (by decide)).trans h50, r57, r58, hregs,
        (r2 56 (by decide) (by decide)).trans h56, hfr, hTL, ?_⟩
      intro b hb
      by_cases hbe : b * m = k
      · exact absurd (by rw [← hbe, Nat.mul_mod_left]) hj0
      · exact hTOm b (by omega)
  refine triple_cost_mono (triple_seq (B₂ := 24) hA1 ?_) (by norm_num)
  refine X_of fun st ⟨h50, h57, h58, ⟨h51, h52, h53, h54, h55⟩, h56, hfr, hTL, hTOm⟩ => ?_
  have hTBj : st.mem (TB + k % m) = tb (k % m) := by
    rw [hfr _ (Or.inl (by omega)), H.htb _ hj]
  have ec2 : (Expr.bin .eq (.load (.bin .add (.reg 53) (.reg 57))) (.bin .add (.reg 58) (.const 1))).eval
      w st = some (if tb (k % m) = k / m + 1 then 1 else 0) := by
    have := ev_eq (w := w) (st := st) (ev_load (ev_add (ev_r h53) (ev_r h57) (by omega)))
      (ev_add (ev_r h58) (ev_const (show 1 < 2 ^ w by omega)) (by omega)) (by omega)
    rwa [hTBj] at this
  have hsucc := outL_succ tb m k
  have hkL : k + 1 ≤ L := hk
  by_cases ht : tb (k % m) = k / m + 1
  · rw [ifp ht] at hsucc
    have e1 : (Expr.bin .add (.reg 55) (.reg 56)).eval w st = some (TL + (outL tb m k).length) :=
      ev_add (ev_r h55) (ev_r h56) (by omega)
    refine triple_cost_mono (X_seq (B₂ := 4) (X_condT ec2 (by simp [ht])
      (X_seq (X_store e1 (ev_r h57)) (X_assign (ev_add (ev_r (v := (outL tb m k).length)
        (by simp [h56])) (ev_const (show 1 < 2 ^ w by omega)) (by omega))))) ?_)
      (by simp [Expr.size])
    refine X_fin (X_assign (ev_add (ev_r (v := k) (by simp [h50])) (ev_const (show 1 < 2 ^ w by omega))
      (by omega))) ?_ (by simp [Expr.size])
    refine ⟨rfl, by simp, hkL, ⟨by simp [h51], by simp [h52], by simp [h53], by simp [h54],
      by simp [h55]⟩, by simp [hsucc], ?_, ?_, ?_⟩
    · intro x hx
      simp only [Function.update_apply]
      rw [ifn (by omega)]
      exact hfr x hx
    · intro i hi
      simp only [Function.update_apply]
      rw [hsucc] at hi ⊢
      rw [List.length_append, List.length_singleton] at hi
      by_cases hie : TL + i = TL + (outL tb m k).length
      · have : i = (outL tb m k).length := by omega
        subst this
        rw [ifp hie]
        simp
      · rw [ifn hie]
        have hi' : i < (outL tb m k).length := by omega
        rw [hTL i hi', List.getD_append _ _ _ _ hi']
    · intro b hb
      have hbM' : b * m < k + 1 → b ≤ M := fun h => by
        have := batch_le (k := b * m) hm (by rw [← H.hL]; omega)
        rwa [Nat.mul_div_cancel _ hm] at this
      simp only [Function.update_apply]
      rw [ifn (by have := hbM' hb; omega)]
      exact hTOm b hb
  · rw [ifn ht, List.append_nil] at hsucc
    refine triple_cost_mono (X_seq (B₂ := 4) (X_condF (by simpa [ht] using ec2) X_nop) ?_)
      (by simp [Expr.size])
    refine X_fin (X_assign (ev_add (ev_r h50) (ev_const (show 1 < 2 ^ w by omega))
      (by omega))) ?_ (by simp [Expr.size])
    refine ⟨rfl, by simp, hkL, ⟨by simp [h51], by simp [h52], by simp [h53], by simp [h54],
      by simp [h55]⟩, by simp [hsucc, h56], hfr, by rw [hsucc]; exact hTL, hTOm⟩


/-- The result of the tree-table program. -/
def TPost (L m M TB TO TL : ℕ) (M0 : ℕ → ℕ) (tb : ℕ → ℕ) (st : State) : Prop :=
  TRegs L m TB TO TL st ∧ (∀ x, x < TO ∨ TL + L ≤ x → st.mem x = M0 x) ∧
    (∀ i < (outL tb m L).length, st.mem (TL + i) = (outL tb m L).getD i 0) ∧
    ∀ b ≤ M + 1, st.mem (TO + b) = (outL tb m (b * m)).length

/-- **The tree-table program.** From the registers and the input, it writes the offsets and the
tree lists, changing no word memory outside `[TO, TL + L)`, at cost `≤ 51 L + 18`. -/
theorem tabProg_triple (H : THyp L m M TB TO TL M0 tb w) :
    Triple w p ω (fun st => TRegs L m TB TO TL st ∧ st.mem = M0) tabProg
      (fun o st => o = .normal ∧ TPost L m M TB TO TL M0 tb st) (L * 51 + 18) := by
  have hW := H.hW
  have hm := H.hm
  have hTO := H.hTO
  have hloop := triple_loop (w := w) (p := p) (ω := ω)
    (I := fun r st => r ≤ L ∧ TInv L m TB TO TL M0 tb (L - r) st) (e := guardT) (b := 47)
    (fun r st ⟨hr, h50, _, ⟨h51, _⟩, _⟩ => ⟨1, by
      rw [guardT, ev_lt (ev_r h50) (ev_r h51) (by omega)]; simp [show L - (r + 1) < L by omega],
      one_ne_zero⟩)
    (fun st ⟨_, h50, _, ⟨h51, _⟩, _⟩ => by
      rw [guardT, ev_lt (ev_r h50) (ev_r h51) (by omega)]; simp)
    (fun r st hst => by
      obtain ⟨n, o, st', c, he, ⟨ho, hI⟩, hc⟩ :=
        tBody_triple (p := p) (ω := ω) H (L - (r + 1)) (by omega) st hst.2
      exact ⟨n, o, st', c, he, ⟨ho, by omega, by rwa [show L - (r + 1) + 1 = L - r by omega] at hI⟩,
        hc⟩) L
  unfold tabProg
  refine triple_cost_mono (triple_seq (B₁ := 2)
    (M := fun st => st.regs 50 = 0 ∧ TRegs L m TB TO TL st ∧ st.mem = M0) ?_
    (triple_seq (B₁ := 2) (M := fun st => TInv L m TB TO TL M0 tb 0 st) ?_
    (triple_seq (B₂ := 7) (M := fun st => TInv L m TB TO TL M0 tb L st)
      (triple_conseq (P' := fun st => TInv L m TB TO TL M0 tb 0 st) hloop ?_ ?_ le_rfl) ?_)))
    (by simp [guardT, Expr.size]; ring_nf; omega)
  · refine X_of fun st ⟨⟨h51, h52, h53, h54, h55⟩, hmem⟩ => ?_
    refine X_fin (X_assign (ev_const (show 0 < 2 ^ w by omega))) ?_ (by simp [Expr.size])
    exact ⟨rfl, by simp, ⟨by simp [h51], by simp [h52], by simp [h53], by simp [h54], by simp [h55]⟩,
      hmem⟩
  · refine X_of fun st ⟨h50, ⟨h51, h52, h53, h54, h55⟩, hmem⟩ => ?_
    refine X_fin (X_assign (ev_const (show 0 < 2 ^ w by omega))) ?_ (by simp [Expr.size])
    refine ⟨rfl, by simp [h50], Nat.zero_le _, ⟨by simp [h51], by simp [h52], by simp [h53],
      by simp [h54], by simp [h55]⟩, by simp [outL_zero], ?_, ?_, ?_⟩
    · intro x _; simp [hmem]
    · intro i hi; simp [outL_zero] at hi
    · intro b hb; omega
  · intro st hst; simpa using hst
  · rintro o st ⟨ho, _, hI⟩
    exact ⟨ho, by simpa using hI⟩
  · refine X_of fun st ⟨h50, _, ⟨h51, h52, h53, h54, h55⟩, h56, hfr, hTL, hTOm⟩ => ?_
    have hLm : L / m = M + 1 := by rw [H.hL, Nat.mul_div_cancel _ hm]
    have hlen := outL_length_le tb m L
    refine X_fin (X_store (ev_add (ev_r h54) (ev_div (ev_r h51) (ev_r h52) (by omega))
      (by rw [hLm]; omega)) (ev_r h56)) ?_ (by simp [Expr.size])
    refine ⟨rfl, ⟨h51, h52, h53, h54, h55⟩, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Function.update_apply]
      rw [ifn (by rw [hLm]; omega)]
      exact hfr x hx
    · intro i hi
      simp only [Function.update_apply]
      rw [ifn (by rw [hLm]; omega)]
      exact hTL i hi
    · intro b hb
      simp only [Function.update_apply]
      rw [hLm]
      by_cases hbe : b = M + 1
      · subst hbe
        rw [ifp rfl, ← H.hL]
      · rw [ifn (by omega)]
        have := idx_lt (a := 0) (show b ≤ M by omega) hm
        exact hTOm b (by rw [H.hL]; simpa using this)

/-- **The written tables, batch by batch.** The offsets differ by the batch's number of tree edges,
and the tree list of batch `b` sits at `TL + offset_b`. -/
theorem tables_spec (H : THyp L m M TB TO TL M0 tb w) {st : State}
    (hP : TPost L m M TB TO TL M0 tb st) {b : ℕ} (hb : b ≤ M) :
    st.mem (TO + b + 1) = st.mem (TO + b) + (mtl tb m b).length ∧
      ∀ t < (mtl tb m b).length, st.mem (TL + (st.mem (TO + b) + t)) = (mtl tb m b).getD t 0 := by
  obtain ⟨_, _, hTL, hTOm⟩ := hP
  have hm := H.hm
  have hbat := outL_batch tb hm b
  have h0 := hTOm b (by omega)
  have h1 := hTOm (b + 1) (by omega)
  rw [hbat, List.length_append] at h1
  refine ⟨by rw [Nat.add_assoc, h1, h0], fun t ht => ?_⟩
  have hle : (b + 1) * m ≤ L := by rw [H.hL]; exact Nat.mul_le_mul_right m (by omega)
  obtain ⟨u, hu⟩ := outL_prefix tb m ((b + 1) * m) (L - (b + 1) * m)
  rw [Nat.add_sub_cancel' hle, hbat, List.append_assoc] at hu
  have hi : (outL tb m (b * m)).length + t < (outL tb m L).length := by
    rw [hu, List.length_append, List.length_append]; omega
  rw [h0, hTL _ hi, hu, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ ht]

end TabProg

/-! ### (F) The tables give `GenIn` for the machine schedule -/

section Link

variable {m : ℕ} [Nonempty (Fin m)] {w : ℕ} {L M TB TO TL : ℕ} {M0 tb : ℕ → ℕ}

/-- **The tables satisfy the event generator's input hypotheses** (its tree and layout fields) for
the machine schedule `machS S tb M`; the counts and the slot-edge table are the other inputs. -/
theorem genIn_tables (S : Schedule (Fin m)) (H : THyp L m M TB TO TL M0 tb w) {st : State}
    (hP : TPost L m M TB TO TL M0 tb st) {h : List ℕ} (hh : h.length ≤ L) {Ev Hc OR : ℕ}
    (hcnt : ∀ k (hk : k < h.length), st.mem (Hc + k) = h[k]) (hcntLay : Hc + h.length ≤ Ev)
    (hord : ∀ j < m, st.mem (OR + j) = (slotEdge (E := Fin m) j : ℕ)) (hordLay : OR + m ≤ Ev)
    (hEv : TL + L ≤ Ev) :
    EventGen.GenIn (machS S tb M) h Ev Hc TO TL OR st.mem := by
  have hm := H.hm
  have hTO := H.hTO
  have hb : ∀ k < h.length, k / m ≤ M := fun k hk => batch_le hm (H.hL ▸ (by omega))
  have hmap : ∀ b ≤ M, ((machS S tb M).trees b).map Fin.val = mtl tb m b := fun b hb' => by
    rw [machS_trees S tb hb', mtl_eq_map]
  have hlen : ∀ b ≤ M, ((machS S tb M).trees b).length = (mtl tb m b).length := fun b hb' => by
    rw [← hmap b hb', List.length_map]
  refine ⟨hcnt, hcntLay, hord, hordLay, fun k hk _ => ?_, fun k hk _ => ?_, fun k hk _ => ?_,
    fun k hk _ t ht => ?_⟩
  · have := hb k hk; omega
  · rw [(tables_spec H hP (hb k hk)).1, hlen _ (hb k hk)]
  · have hb' := hb k hk
    rw [(tables_spec H hP hb').1, hP.2.2.2 (k / m) (by omega)]
    have h3 := outL_batch tb hm (k / m)
    have h4 := outL_length_le tb m ((k / m + 1) * m)
    rw [h3, List.length_append] at h4
    have h5 : (k / m + 1) * m ≤ L := by
      rw [H.hL]; exact Nat.mul_le_mul_right m (by omega)
    omega
  · have hb' := hb k hk
    have ht' : t < (mtl tb m (k / m)).length := hlen _ hb' ▸ ht
    rw [(tables_spec H hP hb').2 t ht', ← hmap _ hb']
    simp [ht]

end Link

end

end ExactMinCut.Section09.SchedProg

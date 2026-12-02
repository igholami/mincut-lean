import Mathlib
import ExactMinCut.Model.Programs.KKTMachine3

/-!
# The KKT recursion on the machine, part 4: the Borůvka selection stage

Paper reference: the expected-linear maximum spanning forest of Karger, Klein and Tarjan used in
§8 (mathematics: `Model/Programs/KKTRec.lean`, `Graph/KKTCost.lean`).

**Contents.**
* `mem_boruvkaSel_iff`: a characterisation of one Borůvka round `KKTRec.boruvkaSel B Y` through
  any labelling `L` of the components of `B` (`L x = L y ↔ Joined B x y`): an edge `e ∈ Y` is
  selected iff its ends have different labels and, for one of its ends `x`, no edge of `Y` that
  crosses the component of `x` is strictly heavier than `e`.
* `bsel1`: a machine program for one Borůvka round. It labels the components of `B` (reusing the
  verified build loop and `CCLin.componentsLin` of `KKTMachine.lean` with `P = B`), then for every
  edge `e` counts, for each end, the strictly heavier edges of `Y` crossing that end's component,
  and writes the flag. `bsel1_triple`: it writes exactly the flags of `boruvkaSel B Y`, with a full
  memory frame (every word address `≥ 2^{w₀}` outside the output array and all real memory are
  unchanged). Cost `O(n + m²)`.
-/

namespace ExactMinCut.Model.Programs.KKTMachine

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.Boruvka (EU EV EU_fin EV_fin EU_lt EV_lt W)
open ExactMinCut.Model.Programs.KKTFull (eZ eval_bin eval_load eval_const eq_le_one)

noncomputable section

/-! ### The characterisation -/

section Char

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B : Finset (Fin m)}
  {L : Fin n → ℕ} (hL : ∀ x y, L x = L y ↔ G.Joined B x y)
include hL

lemma mem_comp_lab (x a : Fin n) : a ∈ comp G B x ↔ L a = L x := by
  classical
  unfold comp; simp only [mem_filter, mem_univ, true_and]; rw [← hL, eq_comm]

lemma crosses_lab (x : Fin n) (f : Fin m) :
    G.Crosses (comp G B x) f ↔ ((L (G.ends f).1 = L x) ≠ (L (G.ends f).2 = L x)) := by
  unfold Multigraph.Crosses; rw [mem_comp_lab hL, mem_comp_lab hL]

lemma comp_eq_of_mem {x a : Fin n} (h : a ∈ comp G B x) : comp G B x = comp G B a := by
  ext y; rw [mem_comp_lab hL, mem_comp_lab hL, (mem_comp_lab hL x a).1 h]

/-- **One Borůvka round through labels.** -/
theorem mem_boruvkaSel_iff (w : Fin m → ℝ) (Y : Finset (Fin m)) (e : Fin m) :
    e ∈ KKTRec.boruvkaSel G w B Y ↔ e ∈ Y ∧ L (G.ends e).1 ≠ L (G.ends e).2 ∧
      ((¬∃ f ∈ Y, G.Crosses (comp G B (G.ends e).1) f ∧ w e < w f) ∨
        (¬∃ f ∈ Y, G.Crosses (comp G B (G.ends e).2) f ∧ w e < w f)) := by
  classical
  unfold KKTRec.boruvkaSel
  simp only [Finset.mem_filter]
  have cu : G.Crosses (comp G B (G.ends e).1) e ↔ L (G.ends e).1 ≠ L (G.ends e).2 := by
    rw [crosses_lab hL]
    by_cases hc : L (G.ends e).1 = L (G.ends e).2
    · have hc' : L (G.ends e).2 = L (G.ends e).1 := hc.symm; simp [hc']
    · have hc' : ¬L (G.ends e).2 = L (G.ends e).1 := fun h => hc h.symm; simp [hc, hc']
  have cv : G.Crosses (comp G B (G.ends e).2) e ↔ L (G.ends e).1 ≠ L (G.ends e).2 := by
    rw [crosses_lab hL]
    by_cases hc : L (G.ends e).1 = L (G.ends e).2
    · simp [hc]
    · simp [hc]
  constructor
  · rintro ⟨hY, v, hc, hmax⟩
    refine ⟨hY, ?_, ?_⟩
    · intro h
      apply hc
      by_cases h1 : (G.ends e).1 ∈ comp G B v
      · have h2 : (G.ends e).2 ∈ comp G B v := by
          rw [mem_comp_lab hL] at h1 ⊢; rw [← h]; exact h1
        simp [h1, h2]
      · have h2 : (G.ends e).2 ∉ comp G B v := by
          rw [mem_comp_lab hL] at h1 ⊢; rw [← h]; exact h1
        simp [h1, h2]
    · have hne : (G.ends e).1 ∈ comp G B v ∨ (G.ends e).2 ∈ comp G B v := by
        unfold Multigraph.Crosses at hc
        by_contra hh; rw [not_or] at hh; exact hc (by simp [hh.1, hh.2])
      rcases hne with h1 | h2
      · left; rw [← comp_eq_of_mem hL h1]
        rintro ⟨f, hf, hfc, hlt⟩; exact absurd (hmax f hf hfc) (not_le.2 hlt)
      · right; rw [← comp_eq_of_mem hL h2]
        rintro ⟨f, hf, hfc, hlt⟩; exact absurd (hmax f hf hfc) (not_le.2 hlt)
  · rintro ⟨hY, hne, h | h⟩
    · refine ⟨hY, (G.ends e).1, cu.2 hne, fun f hf hfc => ?_⟩
      by_contra hlt; exact h ⟨f, hf, hfc, not_le.1 hlt⟩
    · refine ⟨hY, (G.ends e).2, cv.2 hne, fun f hf hfc => ?_⟩
      by_contra hlt; exact h ⟨f, hf, hfc, not_le.1 hlt⟩

end Char

/-! ### Counting heavier crossing edges -/

section Count

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (Y : Finset (Fin m))
  (Lf : Fin n → ℕ)

open Classical in
/-- Edge `k` is in `Y`, crosses the component labelled `Lx`, and is heavier than `e`. -/
def pc (Lx e k : ℕ) : Bool :=
  if h : k < m then
    decide (⟨k, h⟩ ∈ Y ∧ ((Lf (G.ends ⟨k, h⟩).1 = Lx) ≠ (Lf (G.ends ⟨k, h⟩).2 = Lx)) ∧ R e < R k)
  else false

/-- The number of such edges among the first `g`. -/
def cnt (Lx e g : ℕ) : ℕ := ((List.range g).filter (pc G R Y Lf Lx e)).length

variable {G R Y Lf}

lemma cnt_zero (Lx e : ℕ) : cnt G R Y Lf Lx e 0 = 0 := by simp [cnt]

lemma cnt_succ (Lx e g : ℕ) :
    cnt G R Y Lf Lx e (g + 1) = cnt G R Y Lf Lx e g + if pc G R Y Lf Lx e g then 1 else 0 := by
  unfold cnt; rw [List.range_succ, List.filter_append]
  by_cases h : pc G R Y Lf Lx e g <;> simp [h]

lemma cnt_le (Lx e g : ℕ) : cnt G R Y Lf Lx e g ≤ g := by
  unfold cnt; exact (List.length_filter_le _ _).trans (by simp)

lemma cnt_eq_zero_iff (Lx e g : ℕ) :
    cnt G R Y Lf Lx e g = 0 ↔ ∀ k < g, pc G R Y Lf Lx e k = false := by
  unfold cnt
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simp

end Count

/-! ### The program -/

/-- The label of an end of the edge in register `r`. -/
def labE (Bc r off : ℕ) : Expr := .load (.bin .add (.const Bc) (.load (eZ r off)))

/-- `1 − [[a = x] = [b = x]]`: the edge with end labels in `47, 48` crosses label `x`. -/
def crE (x : ℕ) : Expr :=
  .bin .sub (.const 1)
    (.bin .eq (.bin .eq (.reg 47) (.reg x)) (.bin .eq (.reg 48) (.reg x)))

/-- One step of the inner (counting) loop. -/
def innerB (Bc : ℕ) : Stmt :=
  .seq (.assign 47 (labE Bc 41 0)) <|
  .seq (.assign 48 (labE Bc 41 1)) <|
  .seq (.assign 46 (.bin .mul (.load (aR 38 41)) (.rlt (.load (.reg 40)) (.load (.reg 41))))) <|
  .seq (.assign 42 (.bin .add (.reg 42) (.bin .mul (.reg 46) (crE 44)))) <|
  .seq (.assign 43 (.bin .add (.reg 43) (.bin .mul (.reg 46) (crE 45)))) <|
  .assign 41 (.bin .add (.reg 41) (.const 1))

/-- The flag of the edge in register `40`. -/
def flagE : Expr :=
  .bin .mul
    (.bin .mul (.load (aR 38 40)) (.bin .sub (.const 1) (.bin .eq (.reg 44) (.reg 45))))
    (.bin .sub (.const 1)
      (.bin .mul (.bin .sub (.const 1) (.bin .eq (.reg 42) (.const 0)))
        (.bin .sub (.const 1) (.bin .eq (.reg 43) (.const 0)))))

/-- One step of the outer loop. -/
def outerB (Bc : ℕ) : Stmt :=
  .seq (.assign 44 (labE Bc 40 0)) <|
  .seq (.assign 45 (labE Bc 40 1)) <|
  .seq (.assign 42 (.const 0)) <|
  .seq (.assign 43 (.const 0)) <|
  .seq (.assign 41 (.const 0)) <|
  .seq (.loop (.bin .lt (.reg 41) (.reg 49)) (innerB Bc)) <|
  .seq (.store (aR 35 40) flagE) <|
  .assign 40 (.bin .add (.reg 40) (.const 1))

/-- Phase A: label the components of `B` (the build loop with `P = B`, then the labelling). -/
def phaseA (n m Bc Z OF BF YF : ℕ) : Stmt :=
  .seq (.assign 30 (.const 0)) (.seq (.assign 33 (.const m)) (.seq (.assign 34 (.const Z))
    (.seq (.assign 35 (.const OF)) (.seq (.assign 36 (.const BF)) (.seq (.assign 37 (.const BF))
      (.seq (.assign 38 (.const YF)) (.seq (.assign 31 (.const 0))
        (.seq jbuildLoop (KKTFull.callCC n m Bc)))))))))

/-- Phase B: the flags. -/
def phaseB (m Bc : ℕ) : Stmt :=
  .seq (.assign 40 (.const 0)) (.seq (.assign 49 (.const m))
    (.loop (.bin .lt (.reg 40) (.reg 49)) (outerB Bc)))

/-- **One Borůvka round on the machine.** -/
def bsel1 (n m Bc Z OF BF YF : ℕ) : Stmt := .seq (phaseA n m Bc Z OF BF YF) (phaseB m Bc)

/-! ### Invariants -/

section Inv

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (B Y : Finset (Fin m))
  (w₀ Z OF YF Bc : ℕ) (S0 : State) (Lf : Fin n → ℕ)

open Classical in
/-- The flag of edge `j`. -/
def bf (j : Fin m) : ℕ := if j ∈ KKTRec.boruvkaSel G (W R) B Y then 1 else 0

/-- The outer invariant after `e` edges. -/
def OB (e : ℕ) (st : State) : Prop :=
  st.regs 40 = e ∧ st.regs 49 = m ∧ st.regs 34 = Z ∧ st.regs 35 = OF ∧ st.regs 38 = YF ∧
    e ≤ m ∧ Fr m w₀ OF S0 st ∧ (∀ a : Fin n, st.mem (Bc + a) = Lf a) ∧
    ∀ j : Fin m, (j : ℕ) < e → st.mem (OF + j) = bf G R B Y j

/-- The inner invariant for edge `e` after `g` edges. -/
def IB (e : Fin m) (g : ℕ) (st : State) : Prop :=
  OB G R B Y w₀ Z OF YF Bc S0 Lf e st ∧ st.regs 41 = g ∧ g ≤ m ∧
    st.regs 44 = Lf (G.ends e).1 ∧ st.regs 45 = Lf (G.ends e).2 ∧
    st.regs 42 = cnt G R Y Lf (Lf (G.ends e).1) e g ∧
    st.regs 43 = cnt G R Y Lf (Lf (G.ends e).2) e g

end Inv

/-! ### Body proofs -/

section Bodies

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Z OF BF YF : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ} {B Y : Finset (Fin m)} {S0 : State}
  {Lf : Fin n → ℕ}

lemma ob_reg {e : ℕ} {st : State} (h : OB G R B Y w₀ Z OF YF Bc S0 Lf e st) {r v : ℕ}
    (hr : r ≠ 40 ∧ r ≠ 49 ∧ r ≠ 34 ∧ r ≠ 35 ∧ r ≠ 38) :
    OB G R B Y w₀ Z OF YF Bc S0 Lf e { st with regs := Function.update st.regs r v } := by
  obtain ⟨a40, a49, a34, a35, a38, he, hF, hL, hO⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, he, hF, hL, hO⟩ <;> dsimp only <;>
    rw [Function.update_of_ne (by omega)] <;> assumption

lemma lab_ev (hL : JLay w₀ w n m Bc Z OF BF BF YF) (st : State) {r g off : ℕ} (hg : g < m)
    (ho : off < 2) (hr : st.regs r = g) (h34 : st.regs 34 = Z) {a : ℕ} (ha : a < n)
    (hm : st.mem (Z + 2 * g + off) = a) :
    (labE Bc r off).eval w st = some (st.mem (Bc + a)) := by
  have W0 := hL.hW0; have hp := pow_le hL
  have cB : Bc < 2 ^ w := by omega
  have e1 := eval_load st (eZ_ev hL st hg ho hr h34)
  rw [hm] at e1
  have e2 := eval_bin .add st (eval_const st cB) e1 (by simp only [BinOp.eval]; omega)
  simp only [labE]
  rw [eval_load st e2]; rfl

lemma crE_val (a b x : ℕ) :
    BinOp.eval .sub 1 (BinOp.eval .eq (BinOp.eval .eq a x) (BinOp.eval .eq b x)) =
      if (a = x) ≠ (b = x) then 1 else 0 := by
  by_cases h1 : a = x <;> by_cases h2 : b = x <;> simp [BinOp.eval, h1, h2]

lemma crE_ev (st : State) (hw : 1 < 2 ^ w) {x a b c : ℕ} (h47 : st.regs 47 = a)
    (h48 : st.regs 48 = b) (hx : st.regs x = c) :
    (crE x).eval w st = some (if (a = c) ≠ (b = c) then 1 else 0) := by
  have e1 := eval_bin .eq st (show (Expr.reg 47).eval w st = some a by simp [Expr.eval, h47])
    (show (Expr.reg x).eval w st = some c by simp [Expr.eval, hx])
    (lt_of_le_of_lt (eq_le_one _ _) hw)
  have e2 := eval_bin .eq st (show (Expr.reg 48).eval w st = some b by simp [Expr.eval, h48])
    (show (Expr.reg x).eval w st = some c by simp [Expr.eval, hx])
    (lt_of_le_of_lt (eq_le_one _ _) hw)
  have e3 := eval_bin .eq st e1 e2 (lt_of_le_of_lt (eq_le_one _ _) hw)
  have e4 := eval_bin .sub st (eval_const st hw) e3
    (lt_of_le_of_lt (by simp only [BinOp.eval]; omega) hw)
  simp only [crE]; rw [e4, crE_val]

set_option maxHeartbeats 2000000 in
/-- One step of the inner loop. -/
theorem innerB_T (hL : JLay w₀ w n m Bc Z OF BF BF YF) (hI : JIn G R B B Y Z BF BF YF S0)
    (e : Fin m) (g : ℕ) (hg : g < m) :
    Triple w p ω (IB G R B Y w₀ Z OF YF Bc S0 Lf e g) (innerB Bc)
      (fun o st => o = .normal ∧ IB G R B Y w₀ Z OF YF Bc S0 Lf e (g + 1) st) 120 := by
  classical
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨hO, h41, hgm, h44, h45, h42, h43⟩ := hst
  have hO' := hO
  obtain ⟨h40, h49, h34, h35, h38, hem, hF, hLab, hD⟩ := hO'
  have WZ := hL.hWZ; have W0 := hL.hW0; have hp := pow_le hL
  have hw1 : 1 < 2 ^ w := by omega
  have hw0 : w ≠ 0 := by rintro rfl; simp at WZ
  have hw0' : 0 < w := Nat.pos_of_ne_zero hw0
  set gf : Fin m := ⟨g, hg⟩ with hgf
  set u : Fin n := (G.ends gf).1
  set v : Fin n := (G.ends gf).2
  obtain ⟨o1, o2⟩ := rd_edges hL hI hF hg
  have mu : st.mem (Z + 2 * g + 0) = u := by rw [add_zero, o1]; exact EU_fin gf
  have mv : st.mem (Z + 2 * g + 1) = v := by rw [o2]; exact EV_fin gf
  have fy := rd_flag hL.hYF hL.dY hI.fY hF gf
  have rr : st.rmem = S0.rmem := hF.2
  have ru : st.mem (Bc + u) = Lf u := hLab u
  have rv : st.mem (Bc + v) = Lf v := hLab v
  -- the successive states
  set s1 : State := { st with regs := Function.update st.regs 47 (Lf u) } with hs1
  set s2 : State := { s1 with regs := Function.update s1.regs 48 (Lf v) } with hs2
  set yv : ℕ := (if gf ∈ Y then 1 else 0) * (if R e < R g then 1 else 0) with hyv
  set s3 : State := { s2 with regs := Function.update s2.regs 46 yv } with hs3
  set cu : ℕ := if (Lf u = Lf (G.ends e).1) ≠ (Lf v = Lf (G.ends e).1) then 1 else 0 with hcu
  set cv : ℕ := if (Lf u = Lf (G.ends e).2) ≠ (Lf v = Lf (G.ends e).2) then 1 else 0 with hcv
  set c1 := cnt G R Y Lf (Lf (G.ends e).1) e g
  set c2 := cnt G R Y Lf (Lf (G.ends e).2) e g
  set s4 : State := { s3 with regs := Function.update s3.regs 42 (c1 + yv * cu) } with hs4
  set s5 : State := { s4 with regs := Function.update s4.regs 43 (c2 + yv * cv) } with hs5
  have yv1 : yv ≤ 1 := by simp only [hyv]; split_ifs <;> simp
  have cu1 : cu ≤ 1 := by simp only [hcu]; split_ifs <;> simp
  have cv1 : cv ≤ 1 := by simp only [hcv]; split_ifs <;> simp
  have c1le : c1 ≤ g := cnt_le _ _ _
  have c2le : c2 ≤ g := cnt_le _ _ _
  have hpc1 : yv * cu = if pc G R Y Lf (Lf (G.ends e).1) e g then 1 else 0 := by
    have hv : pc G R Y Lf (Lf (G.ends e).1) e g = decide (gf ∈ Y ∧
        ((Lf u = Lf (G.ends e).1) ≠ (Lf v = Lf (G.ends e).1)) ∧ R e < R g) := by
      simp only [pc, hg, ↓reduceDIte]; rfl
    rw [hv, hyv, hcu]
    by_cases a : gf ∈ Y <;> by_cases b : R e < R g <;>
      by_cases c : (Lf u = Lf (G.ends e).1) ≠ (Lf v = Lf (G.ends e).1) <;> simp only [a, b, c] <;>
      simp
  have hpc2 : yv * cv = if pc G R Y Lf (Lf (G.ends e).2) e g then 1 else 0 := by
    have hv : pc G R Y Lf (Lf (G.ends e).2) e g = decide (gf ∈ Y ∧
        ((Lf u = Lf (G.ends e).2) ≠ (Lf v = Lf (G.ends e).2)) ∧ R e < R g) := by
      simp only [pc, hg, ↓reduceDIte]; rfl
    rw [hv, hyv, hcv]
    by_cases a : gf ∈ Y <;> by_cases b : R e < R g <;>
      by_cases c : (Lf u = Lf (G.ends e).2) ≠ (Lf v = Lf (G.ends e).2) <;> simp only [a, b, c] <;>
      simp
  have ev1 : (labE Bc 41 0).eval w st = some (Lf u) := by
    rw [lab_ev hL st hg (by norm_num) h41 h34 u.2 mu, ru]
  have ev2 : (labE Bc 41 1).eval w s1 = some (Lf v) := by
    rw [lab_ev hL s1 hg (by norm_num) (by simp [hs1, h41]) (by simp [hs1, h34]) v.2
      (by simpa [hs1] using mv)]
    simpa [hs1] using rv
  have ev3 : (Expr.bin .mul (.load (aR 38 41)) (.rlt (.load (.reg 40)) (.load (.reg 41)))).eval
      w s2 = some yv := by
    have bY : YF + g < 2 ^ w := by have := hL.hWY; omega
    have e1 := eval_load s2 (aR_ev (w := w) s2 (show s2.regs 38 = YF by simp [hs2, hs1, h38])
      (show s2.regs 41 = g by simp [hs2, hs1, h41]) bY)
    have e2 : (Expr.rlt (.load (.reg 40)) (.load (.reg 41))).eval w s2 =
        some (if R e < R g then 1 else 0) := by
      simp [Expr.eval, RExpr.eval, hw0', hs2, hs1, h40, h41, rr, hI.wts e e.2, hI.wts g hg]
    have e3 := eval_bin .mul s2 e1 e2 (by
      simp only [BinOp.eval]
      rw [show s2.mem (YF + g) = if gf ∈ Y then 1 else 0 by simpa [hs2, hs1] using fy]
      calc _ ≤ 1 * 1 := Nat.mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
        _ < 2 ^ w := by omega)
    rw [e3]; simp only [BinOp.eval]
    rw [show s2.mem (YF + g) = if gf ∈ Y then 1 else 0 by simpa [hs2, hs1] using fy]
  have ev4 : (Expr.bin .add (.reg 42) (.bin .mul (.reg 46) (crE 44))).eval w s3 =
      some (c1 + yv * cu) := by
    have ec := crE_ev (w := w) (x := 44) s3 hw1 (a := Lf u) (b := Lf v)
      (c := Lf (G.ends e).1) (by simp [hs3, hs2, hs1]) (by simp [hs3, hs2, hs1])
      (by simp [hs3, hs2, hs1, h44])
    have em := eval_bin .mul s3 (show (Expr.reg 46).eval w s3 = some yv by simp [Expr.eval, hs3])
      ec (by simp only [BinOp.eval, ← hcu]; nlinarith)
    have ea := eval_bin .add s3
      (show (Expr.reg 42).eval w s3 = some c1 by simp [Expr.eval, hs3, hs2, hs1, h42]) em
      (by simp only [BinOp.eval, ← hcu]; nlinarith)
    rw [ea]; simp only [BinOp.eval, ← hcu]
  have ev5 : (Expr.bin .add (.reg 43) (.bin .mul (.reg 46) (crE 45))).eval w s4 =
      some (c2 + yv * cv) := by
    have ec := crE_ev (w := w) (x := 45) s4 hw1 (a := Lf u) (b := Lf v)
      (c := Lf (G.ends e).2) (by simp [hs4, hs3, hs2, hs1]) (by simp [hs4, hs3, hs2, hs1])
      (by simp [hs4, hs3, hs2, hs1, h45])
    have em := eval_bin .mul s4 (show (Expr.reg 46).eval w s4 = some yv by
        simp [Expr.eval, hs4, hs3]) ec (by simp only [BinOp.eval, ← hcv]; nlinarith)
    have ea := eval_bin .add s4
      (show (Expr.reg 43).eval w s4 = some c2 by simp [Expr.eval, hs4, hs3, hs2, hs1, h43]) em
      (by simp only [BinOp.eval, ← hcv]; nlinarith)
    rw [ea]; simp only [BinOp.eval, ← hcv]
  have ev6 : (Expr.bin .add (.reg 41) (.const 1)).eval w s5 = some (g + 1) := by
    have : g + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs5, hs4, hs3, hs2, hs1, h41, this, hw0]
  refine triple_cost_mono
    (CCLin.T_seq (CCLin.T_assign ev1) <|
      CCLin.T_seq (CCLin.T_assign ev2) <|
      CCLin.T_seq (CCLin.T_assign ev3) <|
      CCLin.T_seq (CCLin.T_assign ev4) <|
      CCLin.T_seq (CCLin.T_assign ev5) <|
      CCLin.T_fin (CCLin.T_assign ev6) ?_) ?_
  · refine ⟨rfl, ?_, by simp, by omega, by simp [h44], by simp [h45], ?_, ?_⟩
    · have := ob_reg (r := 47) (v := Lf u) hO (by omega)
      have := ob_reg (r := 48) (v := Lf v) this (by omega)
      have := ob_reg (r := 46) (v := yv) this (by omega)
      have := ob_reg (r := 42) (v := c1 + yv * cu) this (by omega)
      have := ob_reg (r := 43) (v := c2 + yv * cv) this (by omega)
      exact ob_reg (r := 41) (v := g + 1) this (by omega)
    · simp only [Function.update_apply]; simp; rw [cnt_succ, hpc1]
    · simp only [Function.update_apply]; simp; rw [cnt_succ, hpc2]
  · simp only [labE, eZ, aR, crE, Expr.size, RExpr.size]; norm_num

end Bodies

/-! ### The flag value -/

section FlagVal

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ} {B Y : Finset (Fin m)}
  {Lf : Fin n → ℕ}

lemma noHeavy_iff (hLf : ∀ x y, Lf x = Lf y ↔ G.Joined B x y) (e : Fin m) (x : Fin n) :
    (¬∃ f ∈ Y, G.Crosses (comp G B x) f ∧ W R e < W R f) ↔ cnt G R Y Lf (Lf x) e m = 0 := by
  classical
  rw [cnt_eq_zero_iff]
  constructor
  · intro h k hk
    simp only [pc, hk, ↓reduceDIte, decide_eq_false_iff_not]
    rintro ⟨hY, hc, hlt⟩
    exact h ⟨⟨k, hk⟩, hY, (crosses_lab hLf x _).2 hc, hlt⟩
  · rintro h ⟨f, hf, hc, hlt⟩
    have := h f f.2
    simp only [pc, f.2, ↓reduceDIte, decide_eq_false_iff_not] at this
    exact this ⟨hf, (crosses_lab hLf x f).1 hc, hlt⟩

lemma bf_val (hLf : ∀ x y, Lf x = Lf y ↔ G.Joined B x y) (e : Fin m) :
    bf G R B Y e = (if e ∈ Y then 1 else 0) *
      (1 - if Lf (G.ends e).1 = Lf (G.ends e).2 then 1 else 0) *
      (1 - (1 - if cnt G R Y Lf (Lf (G.ends e).1) e m = 0 then 1 else 0) *
        (1 - if cnt G R Y Lf (Lf (G.ends e).2) e m = 0 then 1 else 0)) := by
  classical
  unfold bf
  have h := mem_boruvkaSel_iff hLf (W R) Y e
  rw [noHeavy_iff hLf, noHeavy_iff hLf] at h
  simp only [h]
  by_cases a : e ∈ Y <;> by_cases b : Lf (G.ends e).1 = Lf (G.ends e).2 <;>
    by_cases c : cnt G R Y Lf (Lf (G.ends e).1) e m = 0 <;>
    by_cases d : cnt G R Y Lf (Lf (G.ends e).2) e m = 0 <;> simp [a, b, c, d]

end FlagVal

/-! ### Outer body and phases -/

section Outer

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Z OF BF YF : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ} {B Y : Finset (Fin m)} {S0 : State}
  {Lf : Fin n → ℕ}

/-- The inner loop. -/
theorem innerLoop_T (hL : JLay w₀ w n m Bc Z OF BF BF YF) (hI : JIn G R B B Y Z BF BF YF S0)
    (e : Fin m) :
    Triple w p ω (IB G R B Y w₀ Z OF YF Bc S0 Lf e 0)
      (.loop (.bin .lt (.reg 41) (.reg 49)) (innerB Bc))
      (fun o st => o = .normal ∧ IB G R B Y w₀ Z OF YF Bc S0 Lf e m st) (m * 124 + 4) := by
  have W := hL.hWZ
  have hw1 : 1 < 2 ^ w := by omega
  exact Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := IB G R B Y w₀ Z OF YF Bc S0 Lf e) (r := 41) (rb := 49) (N := m)
    (body := innerB Bc) (b := 120) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩) (fun j hj => innerB_T hL hI e j hj)

set_option maxHeartbeats 2000000 in
/-- One step of the outer loop. -/
theorem outerB_T (hL : JLay w₀ w n m Bc Z OF BF BF YF) (hI : JIn G R B B Y Z BF BF YF S0)
    (hLf : ∀ x y, Lf x = Lf y ↔ G.Joined B x y) (e : ℕ) (he : e < m) :
    Triple w p ω (OB G R B Y w₀ Z OF YF Bc S0 Lf e) (outerB Bc)
      (fun o st => o = .normal ∧ OB G R B Y w₀ Z OF YF Bc S0 Lf (e + 1) st) (m * 124 + 200) := by
  classical
  refine Boruvka.lift fun st hst => ?_
  have hO := hst
  obtain ⟨h40, h49, h34, h35, h38, hem, hF, hLab, hD⟩ := hst
  have WZ := hL.hWZ; have W0 := hL.hW0; have hp := pow_le hL; have WO := hL.hWO
  have hOF := hL.hOF
  have hw1 : 1 < 2 ^ w := by omega
  have hw0 : w ≠ 0 := by rintro rfl; simp at WZ
  set ef : Fin m := ⟨e, he⟩ with hef
  obtain ⟨o1, o2⟩ := rd_edges hL hI hF he
  have mu : st.mem (Z + 2 * e + 0) = (G.ends ef).1 := by rw [add_zero, o1]; exact EU_fin ef
  have mv : st.mem (Z + 2 * e + 1) = (G.ends ef).2 := by rw [o2]; exact EV_fin ef
  set t1 : State := { st with regs := Function.update st.regs 44 (Lf (G.ends ef).1) } with ht1
  set t2 : State := { t1 with regs := Function.update t1.regs 45 (Lf (G.ends ef).2) } with ht2
  set t3 : State := { t2 with regs := Function.update t2.regs 42 0 } with ht3
  set t4 : State := { t3 with regs := Function.update t3.regs 43 0 } with ht4
  set t5 : State := { t4 with regs := Function.update t4.regs 41 0 } with ht5
  have ev1 : (labE Bc 40 0).eval w st = some (Lf (G.ends ef).1) := by
    rw [lab_ev hL st he (by norm_num) h40 h34 (G.ends ef).1.2 mu, hLab]
  have ev2 : (labE Bc 40 1).eval w t1 = some (Lf (G.ends ef).2) := by
    rw [lab_ev hL t1 he (by norm_num) (by simp [ht1, h40]) (by simp [ht1, h34])
      (G.ends ef).2.2 (by simpa [ht1] using mv)]
    simpa [ht1] using hLab (G.ends ef).2
  have c0 : (Expr.const 0).eval w st = some 0 := eval_const st (by omega)
  have hIB : IB G R B Y w₀ Z OF YF Bc S0 Lf ef 0 t5 := by
    refine ⟨?_, by simp [ht5], Nat.zero_le _, by simp [ht5, ht4, ht3, ht2, ht1],
      by simp [ht5, ht4, ht3, ht2], by simp [ht5, ht4, ht3, cnt_zero],
      by simp [ht5, ht4, cnt_zero]⟩
    have := ob_reg (r := 44) (v := (Lf (G.ends ef).1)) hO (by omega)
    have := ob_reg (r := 45) (v := (Lf (G.ends ef).2)) this (by omega)
    have := ob_reg (r := 42) (v := 0) this (by omega)
    have := ob_reg (r := 43) (v := 0) this (by omega)
    exact ob_reg (r := 41) (v := 0) this (by omega)
  have tail : Triple w p ω (IB G R B Y w₀ Z OF YF Bc S0 Lf ef m)
      (.seq (.store (aR 35 40) flagE) (.assign 40 (.bin .add (.reg 40) (.const 1))))
      (fun o st => o = .normal ∧ OB G R B Y w₀ Z OF YF Bc S0 Lf (e + 1) st) 60 := by
    refine Boruvka.lift fun s hs => ?_
    obtain ⟨⟨s40, s49, s34, s35, s38, -, sF, sLab, sD⟩, -, -, s44, s45, s42, s43⟩ := hs
    have adr : OF + e < 2 ^ w := by omega
    have bY : YF + e < 2 ^ w := by have := hL.hWY; omega
    have fy := rd_flag hL.hYF hL.dY hI.fY sF ef
    set c1 := cnt G R Y Lf (Lf (G.ends ef).1) ef m
    set c2 := cnt G R Y Lf (Lf (G.ends ef).2) ef m
    have c1m : c1 ≤ m := cnt_le _ _ _
    have c2m : c2 ≤ m := cnt_le _ _ _
    have ey := eval_load s (aR_ev (w := w) s s38 s40 bY)
    have e44 : (Expr.reg 44).eval w s = some (Lf (G.ends ef).1) := by simp [Expr.eval, s44]
    have e45 : (Expr.reg 45).eval w s = some (Lf (G.ends ef).2) := by simp [Expr.eval, s45]
    have e42 : (Expr.reg 42).eval w s = some c1 := by simp [Expr.eval, s42]
    have e43 : (Expr.reg 43).eval w s = some c2 := by simp [Expr.eval, s43]
    have k0 : (Expr.const 0).eval w s = some 0 := eval_const s (by omega)
    have k1 : (Expr.const 1).eval w s = some 1 := eval_const s hw1
    have q1 := eval_bin .eq s e44 e45 (lt_of_le_of_lt (eq_le_one _ _) hw1)
    have q2 := eval_bin .sub s k1 q1 (lt_of_le_of_lt (by simp only [BinOp.eval]; omega) hw1)
    have hyv : s.mem (YF + e) ≤ 1 := by rw [fy]; split_ifs <;> simp
    have q3 := eval_bin .mul s ey q2 (by
      simp only [BinOp.eval]
      calc _ ≤ 1 * 1 := Nat.mul_le_mul hyv (by omega)
        _ < 2 ^ w := by omega)
    have r1 := eval_bin .eq s e42 k0 (lt_of_le_of_lt (eq_le_one _ _) hw1)
    have r2 := eval_bin .sub s k1 r1 (lt_of_le_of_lt (by simp only [BinOp.eval]; omega) hw1)
    have r3 := eval_bin .eq s e43 k0 (lt_of_le_of_lt (eq_le_one _ _) hw1)
    have r4 := eval_bin .sub s k1 r3 (lt_of_le_of_lt (by simp only [BinOp.eval]; omega) hw1)
    have r5 := eval_bin .mul s r2 r4 (by
      simp only [BinOp.eval]
      calc _ ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ w := by omega)
    have r6 := eval_bin .sub s k1 r5 (lt_of_le_of_lt (by simp only [BinOp.eval]; omega) hw1)
    have q4 := eval_bin .mul s q3 r6 (by
      simp only [BinOp.eval]
      have h1 : s.mem (YF + e) * BinOp.eval .sub 1 (BinOp.eval .eq (Lf (G.ends ef).1)
          (Lf (G.ends ef).2)) ≤ 1 := by
        calc _ ≤ 1 * 1 := Nat.mul_le_mul hyv (by simp only [BinOp.eval]; omega)
          _ = 1 := by norm_num
      calc _ ≤ 1 * 1 := Nat.mul_le_mul h1 (by omega)
        _ < 2 ^ w := by omega)
    have hval : (BinOp.eval .mul (BinOp.eval .mul (s.mem (YF + e))
        (BinOp.eval .sub 1 (BinOp.eval .eq (Lf (G.ends ef).1) (Lf (G.ends ef).2))))
        (BinOp.eval .sub 1 (BinOp.eval .mul (BinOp.eval .sub 1 (BinOp.eval .eq c1 0))
          (BinOp.eval .sub 1 (BinOp.eval .eq c2 0))))) = bf G R B Y ef := by
      rw [bf_val hLf ef, fy]; simp only [BinOp.eval]; rfl
    have f1 : e + 1 < 2 ^ w := by omega
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := OF + e) (v := bf G R B Y ef)
      (aR_ev s s35 s40 adr) (by rw [flagE, q4, hval]))
      (CCLin.T_fin (CCLin.T_assign (v := e + 1) ?_) ?_)) ?_
    · have s40' : s.regs 40 = e := s40
      simp [Expr.eval, BinOp.eval, s40', f1, hw0]
    · refine ⟨rfl, by simp, by simp [s49], by simp [s34], by simp [s35], by simp [s38], by omega,
        ⟨fun y hy hy' => ?_, sF.2⟩, fun a => ?_, fun j hj => ?_⟩
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact sF.1 y hy hy'
      · dsimp only; rw [Function.update_of_ne (by have := a.2; omega)]; exact sLab a
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [Function.update_of_ne (by omega)]; exact sD j hj
        · have : j = ef := Fin.ext hj
          subst this; exact Function.update_self _ _ _
    · simp only [flagE, aR, Expr.size]; norm_num
  refine triple_cost_mono
    (CCLin.T_seq (CCLin.T_assign ev1) <|
      CCLin.T_seq (CCLin.T_assign ev2) <|
      CCLin.T_seq (CCLin.T_assign (v := 0) (eval_const t2 (by omega))) <|
      CCLin.T_seq (CCLin.T_assign (v := 0) (eval_const t3 (by omega))) <|
      CCLin.T_seq (CCLin.T_assign (v := 0) (eval_const t4 (by omega))) <|
      triple_seq (triple_conseq (innerLoop_T (p := p) (ω := ω) hL hI ef)
        (fun x hx => hx ▸ hIB) (fun _ _ h => h) le_rfl) tail) ?_
  · simp only [labE, eZ, Expr.size]; omega

/-- Phase B. -/
theorem phaseB_T (hL : JLay w₀ w n m Bc Z OF BF BF YF) (hI : JIn G R B B Y Z BF BF YF S0)
    (hLf : ∀ x y, Lf x = Lf y ↔ G.Joined B x y) :
    Triple w p ω (fun st => st.regs 34 = Z ∧ st.regs 35 = OF ∧ st.regs 38 = YF ∧
        Fr m w₀ OF S0 st ∧ ∀ a : Fin n, st.mem (Bc + a) = Lf a) (phaseB m Bc)
      (fun o st => o = .normal ∧ OB G R B Y w₀ Z OF YF Bc S0 Lf m st)
      (m * (m * 124 + 204) + 20) := by
  have W := hL.hWZ
  have hw1 : 1 < 2 ^ w := by omega
  have cm : m < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := OB G R B Y w₀ Z OF YF Bc S0 Lf) (r := 40) (rb := 49) (N := m)
    (body := outerB Bc) (b := m * 124 + 200) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => outerB_T hL hI hLf j hj)
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h34, h35, h38, hF, hLab⟩ := hst
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := m) (by simp [Expr.eval, cm]))
      (triple_conseq hl (fun x hx => ?_) (fun _ _ h => h) le_rfl))) ?_
  · subst hx
    refine ⟨by simp, by simp, by simp [h34], by simp [h35], by simp [h38], Nat.zero_le _,
      hF, fun a => hLab a, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · simp [Expr.size]; nlinarith

end Outer

/-! ### Main result -/

section Main

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Z OF BF YF : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ} {B Y : Finset (Fin m)}

/-- The cost bound of one round. -/
def b1Cost (n m : ℕ) : ℕ := 352 * n + 460 * m + 300 + m * (m * 124 + 204)

lemma joined_heavier_self (f : Fin m) (x y : Fin n) :
    G.Joined (B ∪ KKTRec.heavier (W R) B f) x y ↔ G.Joined B x y := by
  unfold KKTRec.heavier; rw [union_eq_left.2 (filter_subset _ _)]

/-- **One Borůvka round on the machine.** From a state holding the edge array at `Z`, the weights
at real addresses `0, …, m − 1` and the flags of `B`, `Y` at `BF`, `YF`, the program halts with
the flags of `boruvkaSel B Y` at `OF`; every word address `≥ 2^{w₀}` outside `[OF, OF + m)` and
all of real memory are unchanged. -/
theorem bsel1_triple (hL : JLay w₀ w n m Bc Z OF BF BF YF) (hm : 0 < m) (S0 : State)
    (hI : JIn G R B B Y Z BF BF YF S0) :
    Triple w p ω (· = S0) (bsel1 n m Bc Z OF BF YF)
      (fun o st => o = .normal ∧ FlagsAt OF (KKTRec.boruvkaSel G (W R) B Y) st.mem ∧
        (∀ x, 2 ^ w₀ ≤ x → (x < OF ∨ OF + m ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem)
      (b1Cost n m) := by
  classical
  have WZ := hL.hWZ; have WO := hL.hWO
  have cm : m < 2 ^ w := by omega
  have cZ : Z < 2 ^ w := by omega
  have cO : OF < 2 ^ w := by omega
  have cB : BF < 2 ^ w := by have := hL.hWB; omega
  have cY : YF < 2 ^ w := by have := hL.hWY; omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  set f0 : Fin m := ⟨0, hm⟩
  have hA : Triple w p ω (JInner G R B B Y w₀ Z OF BF BF YF S0 f0 0)
      (.seq jbuildLoop (KKTFull.callCC n m Bc))
      (fun o st => o = .normal ∧ JMid G R B B Y w₀ Z OF BF BF YF S0 Bc f0 st)
      (m * 64 + 4 + (352 * n + 390 * m + 72) + 1) :=
    triple_seq (jbuildLoop_T hL hI f0) (jcallCC_T hL f0)
  have hPA : Triple w p ω (· = S0) (phaseA n m Bc Z OF BF YF)
      (fun o st => o = .normal ∧ JMid G R B B Y w₀ Z OF BF BF YF S0 Bc f0 st)
      (m * 64 + 352 * n + 390 * m + 120) := by
    refine Boruvka.lift fun st hst => ?_
    subst hst
    unfold phaseA
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
      (CCLin.T_seq (CCLin.T_assign (v := m) (by simp [Expr.eval, cm]))
        (CCLin.T_seq (CCLin.T_assign (v := Z) (by simp [Expr.eval, cZ]))
          (CCLin.T_seq (CCLin.T_assign (v := OF) (by simp [Expr.eval, cO]))
            (CCLin.T_seq (CCLin.T_assign (v := BF) (by simp [Expr.eval, cB]))
              (CCLin.T_seq (CCLin.T_assign (v := BF) (by simp [Expr.eval, cB]))
                (CCLin.T_seq (CCLin.T_assign (v := YF) (by simp [Expr.eval, cY]))
                  (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
                    (triple_conseq hA (fun x hx => ?_) (fun _ _ h => h) le_rfl))))))))) ?_
    · subst hx
      refine ⟨⟨by simp; rfl, by simp, by simp, by simp, by simp, by simp, by simp, Nat.zero_le _,
        ⟨fun y _ _ => rfl, rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, by simp,
        Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · simp [Expr.size]; omega
  have hB : Triple w p ω (JMid G R B B Y w₀ Z OF BF BF YF S0 Bc f0) (phaseB m Bc)
      (fun o st => o = .normal ∧ FlagsAt OF (KKTRec.boruvkaSel G (W R) B Y) st.mem ∧
        (∀ x, 2 ^ w₀ ≤ x → (x < OF ∨ OF + m ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem)
      (m * (m * 124 + 204) + 20) := by
    refine Boruvka.lift fun st hst => ?_
    obtain ⟨⟨h30, h33, h34, h35, h36, h37, h38, hfm, hF, hO⟩, hlab⟩ := hst
    have hLf : ∀ x y : Fin n, st.mem (Bc + x) = st.mem (Bc + y) ↔ G.Joined B x y := by
      intro x y; rw [hlab, hj_joined, joined_heavier_self]
    refine triple_conseq (phaseB_T (Lf := fun a => st.mem (Bc + a)) hL hI hLf)
      (fun x hx => by subst hx; exact ⟨h34, h35, h38, hF, fun a => rfl⟩) ?_ le_rfl
    rintro o x ⟨ho, -, -, -, -, -, -, hFx, -, hD⟩
    exact ⟨ho, fun j => hD j j.2, hFx.1, hFx.2⟩
  unfold bsel1
  exact triple_cost_mono (triple_seq hPA hB) (by simp only [b1Cost]; nlinarith)

end Main

end

end ExactMinCut.Model.Programs.KKTMachine

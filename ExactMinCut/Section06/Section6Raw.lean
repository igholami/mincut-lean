import Mathlib
import ExactMinCut.Section06.Section6One
import ExactMinCut.Section09.ScheduleProgram
import ExactMinCut.Model.Programs.MAOrder

/-!
# Section 6 from raw inputs: machine-computed `lo`/`hi`/certificate tables and the bracket

`Section6One.sec6One_law` proves the exact law of `oneProg` from a state that already holds the
MA-ordering values, the certificate tables, the stored tree and some real constants. This file
computes part of those inputs on the machine and composes deterministic prefixes with `oneProg`.

* **`lhProg` (`lhProg_triple`)**: from the `lo` values written by `MAOrd.maProg` (real memory
  `LB + e`) and the capacities (real memory `CG + e`), one verified pass writes
  `lo` at `LOB + e`, `hi = lo + cap` at `HIB + e` (the scale chain's `CData.lo`/`CData.hi`
  layout), and, through the pair-order table at `PT`, `loF` at `LO + k` and `capF` at `CP + k`
  (the forest stage's layout). Word memory, real registers below `110` and the stream position
  are unchanged.
* **`minProg` (`minProg_triple`)**: the bracket. From 0/1 tree flags at `Z + k` (the output format
  of `BoruvkaMSF.msfB`) and capacities at `CG + k`, it leaves in real register `23` a flagged
  capacity that is at most every flagged capacity — the least edge capacity of the stored tree,
  i.e. the paper's `w`.
* **`prefix_law`**: a deterministic prefix (the same normal run on every bit stream, e.g. any
  flip-free statement, `DepthInterface.det_runS`) followed by `oneProg` has exactly the law of
  `oneProg` from the prefix's final state. With `sec6One_law` this gives the exact `fullAlg` law
  for `pre ; oneProg` as soon as `pre` establishes `oneProg`'s inputs (`sec6Raw_law`).

**Real constants (model convention).** The model's real expressions are `0`, registers, loads,
`+`, `−` (`Model.Machine.RExpr`). The real `1` cannot be produced and is an input; every program
in this development that needs it (`CountSamplerProgram.accProg`, `ScaleProgram`, `ScaleChain`)
reads it from memory, uniformly. Beyond the real `1`, the scale chain as written also reads
`L_s/2` (register 20) and the first denominator `denom (thr w 0) L_s = w·M/L_s` (register 22).
These need **real division** (by `2`, by `L_s`), which the model does not have, and the second
depends on the machine-computed bracket `w`. They cannot be computed by any program of this model
from `w`. Removing them needs a change to the scale chain itself (compare `a + a < L_s` instead of
`a < L_s/2`, and draw with the ratio `(L_s·c)/(k·M)` instead of `c/(k·M/L_s)`, both computable by
repeated addition when `L_s` and `M` are words); that change is **not** made here.

**Not done.** Prepending `MAOrd.maProg` and `BoruvkaMSF.msfB` themselves with all region frames
(their triples state no memory frames beyond what `MatulaStep.front_T` derives for `maProg`), the
map from the pair-graph tree to the original-edge stored tree `T₀`, and the two real constants
above. `sec6Raw_law` therefore takes a prefix and the post-state facts as hypotheses.
-/

namespace ExactMinCut.Section06.Section6Raw

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section06
open ExactMinCut.Model.Programs
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-- `reg b + reg i`. -/
def ad (b i : ℕ) : Expr := .bin .add (.reg b) (.reg i)

section Eval

variable {w : ℕ}

lemma ad_eval {st : State} {b i x y : ℕ} (hb : st.regs b = x) (hi : st.regs i = y)
    (h : x + y < 2 ^ w) : (ad b i).eval w st = some (x + y) := by
  simp [ad, Expr.eval, BinOp.eval, hb, hi, h]

lemma load_eval {st : State} {b i x y : ℕ} (hb : st.regs b = x) (hi : st.regs i = y)
    (h : x + y < 2 ^ w) : (Expr.load (ad b i)).eval w st = some (st.mem (x + y)) := by
  simp [Expr.eval, ad_eval hb hi h]

lemma rload_eval {st : State} {b i x y : ℕ} (hb : st.regs b = x) (hi : st.regs i = y)
    (h : x + y < 2 ^ w) : (RExpr.load (ad b i)).eval w st = some (st.rmem (x + y)) := by
  simp [RExpr.eval, ad_eval hb hi h]

lemma rreg_eval {st : State} {r : ℕ} : (RExpr.reg r).eval w st = some (st.rregs r) := by
  simp [RExpr.eval]

theorem X_rassign {p : Program} {ω : ℕ → Bool} {st : State} {r : ℕ} {e : RExpr} {v : ℝ}
    (h : e.eval w st = some v) :
    Triple w p ω (· = st) (.rassign r e)
      (fun o st' => o = .normal ∧ st' = { st with rregs := Function.update st.rregs r v })
      (e.size + 1) :=
  triple_conseq (triple_rassign r e _) (fun st' hst => by subst hst; exact ⟨v, h, rfl, rfl⟩)
    (fun _ _ h => h) le_rfl

end Eval

/-! ### (1) The `lo`/`hi`/`loF`/`capF` pass -/

/-- One step of the pass at index `k` (register `100`). Real registers `110–113` are scratch. -/
def lhBody : Stmt :=
  .seq (.rassign 110 (.load (ad 102 100)))
  (.seq (.rassign 111 (.load (ad 103 100)))
  (.seq (.assign 109 (.load (ad 108 100)))
  (.seq (.rassign 112 (.load (ad 102 109)))
  (.seq (.rassign 113 (.load (ad 103 109)))
  (.seq (.rstore (ad 104 100) (.reg 110))
  (.seq (.rstore (ad 105 100) (.add (.reg 110) (.reg 111)))
  (.seq (.rstore (ad 106 100) (.reg 112))
  (.seq (.rstore (ad 107 100) (.reg 113))
    (.assign 100 (.bin .add (.reg 100) (.const 1)))))))))))

/-- **The pass.** Registers: `100` index, `101` count `m`, `102` `LB`, `103` `CG`, `104` `LOB`,
`105` `HIB`, `106` `LO`, `107` `CP`, `108` `PT`, `109` scratch. -/
def lhProg : Stmt :=
  .seq (.assign 100 (.const 0)) (.loop (.bin .lt (.reg 100) (.reg 101)) lhBody)

/-- The real memory after `j` steps. -/
def lhR (_m LB CG LOB HIB LO CP PT : ℕ) (R0 : ℕ → ℝ) (M0 : ℕ → ℕ) (j a : ℕ) : ℝ :=
  if LOB ≤ a ∧ a < LOB + j then R0 (LB + (a - LOB))
  else if HIB ≤ a ∧ a < HIB + j then R0 (LB + (a - HIB)) + R0 (CG + (a - HIB))
  else if LO ≤ a ∧ a < LO + j then R0 (LB + M0 (PT + (a - LO)))
  else if CP ≤ a ∧ a < CP + j then R0 (CG + M0 (PT + (a - CP)))
  else R0 a

/-- The pass's address hypotheses: four write regions, pairwise disjoint and disjoint from the two
read regions, all inside a word, and the table entries below `m`. -/
structure LH (w m LB CG LOB HIB LO CP PT : ℕ) (M0 : ℕ → ℕ) : Prop where
  wLB : LB + m < 2 ^ w
  wCG : CG + m < 2 ^ w
  wLOB : LOB + m < 2 ^ w
  wHIB : HIB + m < 2 ^ w
  wLO : LO + m < 2 ^ w
  wCP : CP + m < 2 ^ w
  wPT : PT + m < 2 ^ w
  tab : ∀ k < m, M0 (PT + k) < m
  d1 : ∀ W ∈ [LOB, HIB, LO, CP], ∀ R ∈ [LB, CG], W + m ≤ R ∨ R + m ≤ W
  d2 : LOB + m ≤ HIB ∨ HIB + m ≤ LOB
  d3 : LOB + m ≤ LO ∨ LO + m ≤ LOB
  d4 : LOB + m ≤ CP ∨ CP + m ≤ LOB
  d5 : HIB + m ≤ LO ∨ LO + m ≤ HIB
  d6 : HIB + m ≤ CP ∨ CP + m ≤ HIB
  d7 : LO + m ≤ CP ∨ CP + m ≤ LO

/-- The pass's invariant after `j` steps. -/
def LJ (m LB CG LOB HIB LO CP PT : ℕ) (R0 : ℕ → ℝ) (M0 : ℕ → ℕ) (RR0 : ℕ → ℝ) (P0 : ℕ)
    (j : ℕ) (st : State) : Prop :=
  st.regs 100 = j ∧ st.regs 101 = m ∧ st.regs 102 = LB ∧ st.regs 103 = CG ∧
    st.regs 104 = LOB ∧ st.regs 105 = HIB ∧ st.regs 106 = LO ∧ st.regs 107 = CP ∧
    st.regs 108 = PT ∧ st.mem = M0 ∧ st.pos = P0 ∧
    (∀ r, r < 110 → st.rregs r = RR0 r) ∧ st.rmem = lhR m LB CG LOB HIB LO CP PT R0 M0 j

section LH

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {m LB CG LOB HIB LO CP PT : ℕ} {R0 : ℕ → ℝ} {M0 : ℕ → ℕ} {RR0 : ℕ → ℝ} {P0 : ℕ}

/-- Read addresses are untouched by the first `j ≤ m` steps. -/
lemma lhR_read (hL : LH w m LB CG LOB HIB LO CP PT M0) {j k : ℕ} (hj : j ≤ m) (hk : k < m)
    (R : ℕ) (hR : R = LB ∨ R = CG) :
    lhR m LB CG LOB HIB LO CP PT R0 M0 j (R + k) = R0 (R + k) := by
  have h1 := hL.d1 LOB (by simp) R (by rcases hR with rfl | rfl <;> simp)
  have h2 := hL.d1 HIB (by simp) R (by rcases hR with rfl | rfl <;> simp)
  have h3 := hL.d1 LO (by simp) R (by rcases hR with rfl | rfl <;> simp)
  have h4 := hL.d1 CP (by simp) R (by rcases hR with rfl | rfl <;> simp)
  unfold lhR
  split_ifs <;> first | rfl | omega

theorem lhBody_T (hL : LH w m LB CG LOB HIB LO CP PT M0) (hw1 : 1 < 2 ^ w) (j : ℕ) (hj : j < m) :
    Triple w p ω (LJ m LB CG LOB HIB LO CP PT R0 M0 RR0 P0 j) lhBody
      (fun o st => o = .normal ∧ LJ m LB CG LOB HIB LO CP PT R0 M0 RR0 P0 (j + 1) st) 60 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h100, h101, h102, h103, h104, h105, h106, h107, h108, hM, hP, hRR, hR⟩ := hst
  have hLBj : st.rmem (LB + j) = R0 (LB + j) := by
    rw [hR]; exact lhR_read hL hj.le hj LB (Or.inl rfl)
  have hCGj : st.rmem (CG + j) = R0 (CG + j) := by
    rw [hR]; exact lhR_read hL hj.le hj CG (Or.inr rfl)
  set e := M0 (PT + j) with he
  have hem : e < m := hL.tab j hj
  have hLBe : st.rmem (LB + e) = R0 (LB + e) := by
    rw [hR]; exact lhR_read hL hj.le hem LB (Or.inl rfl)
  have hCGe : st.rmem (CG + e) = R0 (CG + e) := by
    rw [hR]; exact lhR_read hL hj.le hem CG (Or.inr rfl)
  have wLB := hL.wLB; have wCG := hL.wCG; have wLOB := hL.wLOB; have wHIB := hL.wHIB
  have wLO := hL.wLO; have wCP := hL.wCP; have wPT := hL.wPT
  have hj1 : j + 1 < 2 ^ w := by omega
  refine triple_cost_mono
    (CCLin.T_seq (X_rassign (v := R0 (LB + j)) ?_)
    (CCLin.T_seq (X_rassign (v := R0 (CG + j)) ?_)
    (CCLin.T_seq (CCLin.T_assign (v := e) ?_)
    (CCLin.T_seq (X_rassign (v := R0 (LB + e)) ?_)
    (CCLin.T_seq (X_rassign (v := R0 (CG + e)) ?_)
    (CCLin.T_seq (MAOrd.X_rstore (x := LOB + j) (v := R0 (LB + j)) ?_ ?_)
    (CCLin.T_seq (MAOrd.X_rstore (x := HIB + j) (v := R0 (LB + j) + R0 (CG + j)) ?_ ?_)
    (CCLin.T_seq (MAOrd.X_rstore (x := LO + j) (v := R0 (LB + e)) ?_ ?_)
    (CCLin.T_seq (MAOrd.X_rstore (x := CP + j) (v := R0 (CG + e)) ?_ ?_)
    (CCLin.T_fin (CCLin.T_assign (r := 100) (v := j + 1) ?_) ?_)))))))))) ?_
  · simp [RExpr.eval, Expr.eval, ad, BinOp.eval, h102, h100, show LB + j < 2 ^ w by omega,
      hLBj]
  · simp [RExpr.eval, Expr.eval, ad, BinOp.eval, h103, h100, show CG + j < 2 ^ w by omega,
      hCGj]
  · simp [Expr.eval, ad, BinOp.eval, h108, h100, show PT + j < 2 ^ w by omega, hM, he]
  · simp [RExpr.eval, Expr.eval, ad, BinOp.eval, h102, show LB + e < 2 ^ w by omega, hLBe]
  · simp [RExpr.eval, Expr.eval, ad, BinOp.eval, h103, show CG + e < 2 ^ w by omega, hCGe]
  · simp [Expr.eval, ad, BinOp.eval, h104, h100, show LOB + j < 2 ^ w by omega]
  · simp [RExpr.eval]
  · simp [Expr.eval, ad, BinOp.eval, h105, h100, show HIB + j < 2 ^ w by omega]
  · simp [RExpr.eval]
  · simp [Expr.eval, ad, BinOp.eval, h106, h100, show LO + j < 2 ^ w by omega]
  · simp [RExpr.eval]
  · simp [Expr.eval, ad, BinOp.eval, h107, h100, show CP + j < 2 ^ w by omega]
  · simp [RExpr.eval]
  · simp [Expr.eval, BinOp.eval, h100, hj1, hw1]
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [h101]
    · simp [h102]
    · simp [h103]
    · simp [h104]
    · simp [h105]
    · simp [h106]
    · simp [h107]
    · simp [h108]
    · simp [hM]
    · simp [hP]
    · intro r hr
      simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hRR r hr
    · funext a
      simp only
      have d2 := hL.d2; have d3 := hL.d3; have d4 := hL.d4; have d5 := hL.d5
      have d6 := hL.d6; have d7 := hL.d7
      by_cases hcp : a = CP + j
      · subst hcp
        rw [Function.update_self]
        unfold lhR; split_ifs <;> (try simp only [Nat.add_sub_cancel_left] at *) <;> first | rfl | omega
      rw [Function.update_of_ne hcp]
      by_cases hlo : a = LO + j
      · subst hlo
        rw [Function.update_self]
        unfold lhR; split_ifs <;> (try simp only [Nat.add_sub_cancel_left] at *) <;> first | rfl | omega
      rw [Function.update_of_ne hlo]
      by_cases hhi : a = HIB + j
      · subst hhi
        rw [Function.update_self]
        unfold lhR; split_ifs <;> (try simp only [Nat.add_sub_cancel_left] at *) <;> first | rfl | omega
      rw [Function.update_of_ne hhi]
      by_cases hlb : a = LOB + j
      · subst hlb
        rw [Function.update_self]
        unfold lhR; split_ifs <;> (try simp only [Nat.add_sub_cancel_left] at *) <;> first | rfl | omega
      rw [Function.update_of_ne hlb, hR]
      unfold lhR
      split_ifs <;> first | omega | rfl
  · simp [Expr.size, RExpr.size, ad]

/-- **The pass.** From any state holding its registers and satisfying the address hypotheses, the
pass halts normally having written `lo` at `LOB + k`, `lo + cap` at `HIB + k`, and the table-indexed
`lo`/`cap` at `LO + k`/`CP + k`, for every `k < m`; word memory, the position and real registers
below `110` are unchanged, and every other real address keeps its value. -/
theorem lhProg_triple (hL : LH w m LB CG LOB HIB LO CP PT M0) (hw1 : 1 < 2 ^ w) :
    Triple w p ω (fun st => st.regs 101 = m ∧ st.regs 102 = LB ∧ st.regs 103 = CG ∧
        st.regs 104 = LOB ∧ st.regs 105 = HIB ∧ st.regs 106 = LO ∧ st.regs 107 = CP ∧
        st.regs 108 = PT ∧ st.mem = M0 ∧ st.pos = P0 ∧ (∀ r, r < 110 → st.rregs r = RR0 r) ∧
        st.rmem = R0)
      lhProg
      (fun o st => o = .normal ∧ st.mem = M0 ∧ st.pos = P0 ∧
        (∀ r, r < 110 → st.rregs r = RR0 r) ∧
        st.rmem = lhR m LB CG LOB HIB LO CP PT R0 M0 m)
      (m * 64 + 7) := by
  refine Boruvka.lift fun st ⟨h101, h102, h103, h104, h105, h106, h107, h108, hM, hP, hRR, hR⟩ =>
    ?_
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := LJ m LB CG LOB HIB LO CP PT R0 M0 RR0 P0) (r := 100) (rb := 101) (N := m) (b := 60) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => lhBody_T hL hw1 j hj)
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (r := 100) (v := 0) (by
      simp [Expr.eval, h0])) (triple_conseq hloop (fun x hx => ?_) (fun o x hx => ?_) le_rfl)) ?_
  · subst hx
    refine ⟨by simp, by simp [h101], by simp [h102], by simp [h103], by simp [h104],
      by simp [h105], by simp [h106], by simp [h107], by simp [h108], by simp [hM], by simp [hP],
      fun r hr => by simp [hRR r hr], ?_⟩
    funext a; simp only [hR]; unfold lhR; split_ifs <;> first | omega | rfl
  · obtain ⟨ho, hx⟩ := hx
    exact ⟨ho, hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2.2.1,
      hx.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · simp [Expr.size]; omega

/-- The values the pass leaves, read through the address hypotheses. -/
theorem lhR_values (hL : LH w m LB CG LOB HIB LO CP PT M0) {k : ℕ} (hk : k < m) :
    lhR m LB CG LOB HIB LO CP PT R0 M0 m (LOB + k) = R0 (LB + k) ∧
    lhR m LB CG LOB HIB LO CP PT R0 M0 m (HIB + k) = R0 (LB + k) + R0 (CG + k) ∧
    lhR m LB CG LOB HIB LO CP PT R0 M0 m (LO + k) = R0 (LB + M0 (PT + k)) ∧
    lhR m LB CG LOB HIB LO CP PT R0 M0 m (CP + k) = R0 (CG + M0 (PT + k)) := by
  have d2 := hL.d2; have d3 := hL.d3; have d4 := hL.d4; have d5 := hL.d5
  have d6 := hL.d6; have d7 := hL.d7
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold lhR <;> split_ifs <;>
    (try simp only [Nat.add_sub_cancel_left] at *) <;> first | rfl | omega

/-- **The pass computes the tables of the scale chain and the forest stage.** If the input real
memory holds `lo` at `LB + e` (as `MAOrd.maProg` writes it for a simple loopless graph) and the
capacities at `CG + e`, and the pair-order table at `PT` (`BaseProgram.Tab`), then afterwards
`lo`/`hi` sit at `LOB`/`HIB` and `loF`/`capF` at `LO`/`CP`. -/
theorem lh_tables {nv : ℕ} (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)
    (hL : LH w m LB CG LOB HIB LO CP PT M0)
    (hlo : ∀ e : Fin m, R0 (LB + e) = Section06.lo G ord e)
    (hcap : ∀ e : Fin m, R0 (CG + e) = G.cap e) (htab : BaseProgram.Tab PT m M0) :
    (∀ e : Fin m, lhR m LB CG LOB HIB LO CP PT R0 M0 m (LOB + e) = Section06.lo G ord e) ∧
    (∀ e : Fin m, lhR m LB CG LOB HIB LO CP PT R0 M0 m (HIB + e) = Section06.hi G ord e) ∧
    (∀ k < m, lhR m LB CG LOB HIB LO CP PT R0 M0 m (LO + k) = ForestProgram.loF G ord k) ∧
    (∀ k < m, lhR m LB CG LOB HIB LO CP PT R0 M0 m (CP + k) = ForestProgram.capF G k) := by
  refine ⟨fun e => ?_, fun e => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [(lhR_values hL e.isLt).1, hlo]
  · rw [(lhR_values hL e.isLt).2.1, hlo, hcap]; rfl
  · rw [(lhR_values hL hk).2.2.1]
    have ht := htab k hk
    have hkc : k < Fintype.card (Fin m) := by simpa using hk
    have e1 : ForestProgram.loF G ord k =
        Section06.lo G ord (ForestProgram.eqE (Fin m) ⟨k, hkc⟩) := by
      unfold ForestProgram.loF; split_ifs; rfl
    rw [e1, ht]; exact hlo _
  · rw [(lhR_values hL hk).2.2.2]
    have ht := htab k hk
    have hkc : k < Fintype.card (Fin m) := by simpa using hk
    have e1 : ForestProgram.capF G k = G.cap (ForestProgram.eqE (Fin m) ⟨k, hkc⟩) := by
      unfold ForestProgram.capF; split_ifs; rfl
    rw [e1, ht]; exact hcap _

end LH

/-! ### (2) The bracket: least capacity of the flagged (stored) tree -/

/-- One step at index `k` (register `120`): if the flag at `Z + k` is set, keep the smaller of the
running minimum (real register `23`) and the capacity at `CG + k`; register `124` records whether a
flagged edge has been seen. -/
def minBody : Stmt :=
  .seq (.cond (.load (ad 122 120))
      (.cond (.reg 124)
        (.cond (.rlt (.load (ad 123 120)) (.reg 23)) (.rassign 23 (.load (ad 123 120))) .nop)
        (.seq (.rassign 23 (.load (ad 123 120))) (.assign 124 (.const 1))))
      .nop)
    (.assign 120 (.bin .add (.reg 120) (.const 1)))

/-- **The bracket pass.** Registers: `120` index, `121` count, `122` flags base `Z`, `123`
capacity base `CG`, `124` seen flag; result in real register `23`. -/
def minProg : Stmt :=
  .seq (.assign 120 (.const 0)) (.seq (.assign 124 (.const 0))
    (.loop (.bin .lt (.reg 120) (.reg 121)) minBody))

/-- The bracket invariant after `j` steps. -/
def MJ (m Z CG : ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (P0 : ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 120 = j ∧ st.regs 121 = m ∧ st.regs 122 = Z ∧ st.regs 123 = CG ∧ st.mem = M0 ∧
    st.rmem = R0 ∧ st.pos = P0 ∧
    ((st.regs 124 = 0 ∧ ∀ k < j, M0 (Z + k) = 0) ∨
      (st.regs 124 = 1 ∧ (∃ k < j, M0 (Z + k) ≠ 0 ∧ st.rregs 23 = R0 (CG + k)) ∧
        ∀ k < j, M0 (Z + k) ≠ 0 → st.rregs 23 ≤ R0 (CG + k)))

section Min

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {m Z CG : ℕ} {M0 : ℕ → ℕ} {R0 : ℕ → ℝ} {P0 : ℕ}

theorem minBody_T (hw1 : 1 < 2 ^ w) (hZ : Z + m < 2 ^ w) (hC : CG + m < 2 ^ w) (j : ℕ)
    (hj : j < m) :
    Triple w p ω (MJ m Z CG M0 R0 P0 j) minBody
      (fun o st => o = .normal ∧ MJ m Z CG M0 R0 P0 (j + 1) st) 40 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h120, h121, h122, h123, hM, hR, hP, hinv⟩ := hst
  have hj1 : j + 1 < 2 ^ w := by omega
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hw1
    · exact h
  have hfl : (Expr.load (ad 122 120)).eval w st = some (M0 (Z + j)) := by
    simp [Expr.eval, ad, BinOp.eval, h122, h120, show Z + j < 2 ^ w by omega, hM]
  have hcp : (RExpr.load (ad 123 120)).eval w st = some (R0 (CG + j)) := by
    simp [RExpr.eval, Expr.eval, ad, BinOp.eval, h123, h120, show CG + j < 2 ^ w by omega, hR]
  -- the increment, from any state with the same fixed registers and data
  have tail : ∀ S : State, S.regs 120 = j → S.regs 121 = m → S.regs 122 = Z → S.regs 123 = CG →
      S.mem = M0 → S.rmem = R0 → S.pos = P0 →
      ((S.regs 124 = 0 ∧ ∀ k < j + 1, M0 (Z + k) = 0) ∨
        (S.regs 124 = 1 ∧ (∃ k < j + 1, M0 (Z + k) ≠ 0 ∧ S.rregs 23 = R0 (CG + k)) ∧
          ∀ k < j + 1, M0 (Z + k) ≠ 0 → S.rregs 23 ≤ R0 (CG + k))) →
      Triple w p ω (· = S) (.assign 120 (.bin .add (.reg 120) (.const 1)))
        (fun o st => o = .normal ∧ MJ m Z CG M0 R0 P0 (j + 1) st) 4 := by
    intro S s120 s121 s122 s123 sM sR sP sinv
    refine CCLin.T_fin (CCLin.T_assign (r := 120) (v := j + 1)
      (by simp [Expr.eval, BinOp.eval, s120, hj1, hw1])) ⟨rfl, ?_⟩
    refine ⟨by simp, by simp [s121], by simp [s122], by simp [s123], by simp [sM], by simp [sR],
      by simp [sP], ?_⟩
    simpa using sinv
  by_cases hf : M0 (Z + j) = 0
  · -- flag not set
    have hnop := CCLin.T_condF (s := .cond (.reg 124)
        (.cond (.rlt (.load (ad 123 120)) (.reg 23)) (.rassign 23 (.load (ad 123 120))) .nop)
        (.seq (.rassign 23 (.load (ad 123 120))) (.assign 124 (.const 1))))
      (hf ▸ hfl) (CCLin.T_nop (w := w) (p := p) (ω := ω) (st := st))
    refine triple_cost_mono (CCLin.T_seq hnop (tail st h120 h121 h122 h123 hM hR hP ?_)) ?_
    · rcases hinv with ⟨h0, hk⟩ | ⟨h1, ⟨k, hk, hk0, hkv⟩, hle⟩
      · left; exact ⟨h0, fun k hk' => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
          · exact hk k h
          · subst h; exact hf⟩
      · right; refine ⟨h1, ⟨k, by omega, hk0, hkv⟩, fun k' hk' hk0' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
        · exact hle k' h hk0'
        · subst h; exact absurd hf hk0'
    · simp [Expr.size, ad]
  · -- flag set
    rcases hinv with ⟨h0, hk⟩ | ⟨h1, ⟨k, hk, hk0, hkv⟩, hle⟩
    · -- first flagged edge: take it
      set S1 : State := { st with rregs := Function.update st.rregs 23 (R0 (CG + j)) }
      set S2 : State := { S1 with regs := Function.update S1.regs 124 1 }
      have hbr := CCLin.T_condF (p := p) (ω := ω) (st := st) (e := .reg 124)
        (s := (.cond (.rlt (.load (ad 123 120)) (.reg 23)) (.rassign 23 (.load (ad 123 120))) .nop))
        (by simp [Expr.eval, h0])
        (CCLin.T_seq (X_rassign (v := R0 (CG + j)) hcp)
          (CCLin.T_assign (st := S1) (r := 124) (e := .const 1) (v := 1) (by simp [Expr.eval, hw1])))
      have hbr' := CCLin.T_condT (p := p) (ω := ω) (st := st) (e := .load (ad 122 120)) (t := .nop) hfl hf hbr
      refine triple_cost_mono (CCLin.T_seq hbr' (tail S2 (by simp [S2, S1, h120])
        (by simp [S2, S1, h121]) (by simp [S2, S1, h122]) (by simp [S2, S1, h123])
        (by simp [S2, S1, hM]) (by simp [S2, S1, hR]) (by simp [S2, S1, hP]) ?_)) ?_
      · right
        refine ⟨by simp [S2], ⟨j, by omega, hf, by simp [S2, S1]⟩, fun k' hk' hk0' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
        · exact absurd (hk k' h) hk0'
        · subst h; simp [S2, S1]
      · simp [Expr.size, RExpr.size, ad]
    · by_cases hlt : R0 (CG + j) < st.rregs 23
      · set S1 : State := { st with rregs := Function.update st.rregs 23 (R0 (CG + j)) }
        have hc3 := CCLin.T_condT (p := p) (ω := ω) (st := st) (e := .rlt (.load (ad 123 120)) (.reg 23))
          (t := .nop) (v := 1) (by simp [Expr.eval, RExpr.eval, ad, BinOp.eval, h123, h120,
            show CG + j < 2 ^ w by omega, hR, hlt, hw0]) one_ne_zero
          (X_rassign (r := 23) (v := R0 (CG + j)) hcp)
        have hc2 := CCLin.T_condT (p := p) (ω := ω) (st := st) (e := .reg 124)
          (t := .seq (.rassign 23 (.load (ad 123 120))) (.assign 124 (.const 1))) (v := 1)
          (by simp [Expr.eval, h1]) one_ne_zero hc3
        have hc1 := CCLin.T_condT (p := p) (ω := ω) (st := st) (e := .load (ad 122 120)) (t := .nop) hfl hf hc2
        refine triple_cost_mono (CCLin.T_seq hc1 (tail S1 (by simp [S1, h120]) (by simp [S1, h121])
          (by simp [S1, h122]) (by simp [S1, h123]) (by simp [S1, hM]) (by simp [S1, hR])
          (by simp [S1, hP]) ?_)) ?_
        · right
          refine ⟨by simp [S1, h1], ⟨j, by omega, hf, by simp [S1]⟩, fun k' hk' hk0' => ?_⟩
          simp only [S1, Function.update_self]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
          · exact le_trans hlt.le (hle k' h hk0')
          · subst h; exact le_rfl
        · simp [Expr.size, RExpr.size, ad]
      · have hc3 := CCLin.T_condF (p := p) (ω := ω) (st := st) (e := .rlt (.load (ad 123 120)) (.reg 23))
          (s := .rassign 23 (.load (ad 123 120)))
          (by simp [Expr.eval, RExpr.eval, ad, BinOp.eval, h123, h120,
            show CG + j < 2 ^ w by omega, hR, hlt, hw0])
          (CCLin.T_nop (w := w) (p := p) (ω := ω) (st := st))
        have hc2 := CCLin.T_condT (p := p) (ω := ω) (st := st) (e := .reg 124)
          (t := .seq (.rassign 23 (.load (ad 123 120))) (.assign 124 (.const 1))) (v := 1)
          (by simp [Expr.eval, h1]) one_ne_zero hc3
        have hc1 := CCLin.T_condT (p := p) (ω := ω) (st := st) (e := .load (ad 122 120)) (t := .nop) hfl hf hc2
        refine triple_cost_mono (CCLin.T_seq hc1 (tail st h120 h121 h122 h123 hM hR hP ?_)) ?_
        · right
          refine ⟨h1, ⟨k, by omega, hk0, hkv⟩, fun k' hk' hk0' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
          · exact hle k' h hk0'
          · subst h; exact not_lt.1 hlt
        · simp [Expr.size, RExpr.size, ad]

/-- **The bracket.** If some flag is set, `minProg` halts normally with a flagged capacity in real
register `23` that is at most every flagged capacity; memory, real memory and the position are
unchanged. -/
theorem minProg_triple (hw1 : 1 < 2 ^ w) (hZ : Z + m < 2 ^ w) (hC : CG + m < 2 ^ w)
    (hne : ∃ k < m, M0 (Z + k) ≠ 0) :
    Triple w p ω (fun st => st.regs 121 = m ∧ st.regs 122 = Z ∧ st.regs 123 = CG ∧ st.mem = M0 ∧
        st.rmem = R0 ∧ st.pos = P0)
      minProg
      (fun o st => o = .normal ∧ st.mem = M0 ∧ st.rmem = R0 ∧ st.pos = P0 ∧
        (∃ k < m, M0 (Z + k) ≠ 0 ∧ st.rregs 23 = R0 (CG + k)) ∧
        ∀ k < m, M0 (Z + k) ≠ 0 → st.rregs 23 ≤ R0 (CG + k))
      (m * 44 + 12) := by
  refine Boruvka.lift fun st ⟨h121, h122, h123, hM, hR, hP⟩ => ?_
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := MJ m Z CG M0 R0 P0)
    (r := 120) (rb := 121) (N := m) (b := 40) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => minBody_T hw1 hZ hC j hj)
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  set S1 : State := { st with regs := Function.update st.regs 120 0 }
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (r := 120) (v := 0)
      (by simp [Expr.eval, h0]))
    (CCLin.T_seq (CCLin.T_assign (st := S1) (r := 124) (v := 0) (by simp [Expr.eval, h0]))
      (triple_conseq hloop (fun x hx => ?_) (fun o x hx => ?_) le_rfl))) ?_
  · subst hx
    refine ⟨by simp [S1], by simp [S1, h121], by simp [S1, h122], by simp [S1, h123],
      by simp [S1, hM], by simp [S1, hR], by simp [S1, hP], Or.inl ⟨by simp, fun k hk => ?_⟩⟩
    omega
  · obtain ⟨ho, _, _, _, _, hM', hR', hP', hinv⟩ := hx
    refine ⟨ho, hM', hR', hP', ?_⟩
    rcases hinv with ⟨_, hk⟩ | ⟨_, hex, hle⟩
    · obtain ⟨k, hk', hk0⟩ := hne; exact absurd (hk k hk') hk0
    · exact ⟨hex, hle⟩
  · simp [Expr.size]; omega

/-- With the flags of a nonempty tree `T` (`1` on `T`, `0` off it), the bracket is the least
capacity on `T`. -/
theorem minProg_tree {m : ℕ} {T : Finset (Fin m)} (hT : T.Nonempty) {cap : Fin m → ℝ}
    (hflag : ∀ k : Fin m, M0 (Z + k) = if k ∈ T then 1 else 0)
    (hcap : ∀ k : Fin m, R0 (CG + k) = cap k) {x : ℝ}
    (hex : ∃ k < m, M0 (Z + k) ≠ 0 ∧ x = R0 (CG + k))
    (hle : ∀ k < m, M0 (Z + k) ≠ 0 → x ≤ R0 (CG + k)) :
    x = T.inf' hT cap := by
  obtain ⟨k, hk, hk0, hx⟩ := hex
  have hkT : (⟨k, hk⟩ : Fin m) ∈ T := by
    by_contra h; have := hflag ⟨k, hk⟩; simp [h] at this; exact hk0 this
  apply le_antisymm
  · refine Finset.le_inf' hT _ fun b hb => ?_
    have := hle b b.isLt (by rw [hflag b]; simp [hb])
    rwa [hcap b] at this
  · rw [hx, show R0 (CG + k) = cap ⟨k, hk⟩ from hcap ⟨k, hk⟩]
    exact Finset.inf'_le _ hkT

end Min

/-! ### (3) Deterministic prefixes compose with `oneProg` -/

section Prefix

open ExactMinCut.Section10.DepthRun

variable {w : ℕ} {p : Program}

/-- **A deterministic prefix does not change the output law.** If `pre` reaches the same normal
final state `S` on every bit stream, then `pre ; s` has exactly the output law of `s` from `S`. -/
theorem prefix_law {β : Type} [MeasurableSpace β] {pre s : Stmt} {st S : State}
    {f : State → β} {c : ℕ} (h : ∀ ω, runS w p pre st ω = some (.normal, S, c)) :
    coins.map (outMap w p (.seq pre s) st f) = coins.map (outMap w p s S f) := by
  rw [outMap_seq_det h]

end Prefix

/-! ### (4) The composed law -/

section Main

open ExactMinCut.Section10.DepthRun ExactMinCut.Section06.Section6Full
  ExactMinCut.Section06.ScaleChain ExactMinCut.Section06.Section6One

variable {w w₀ : ℕ} {p : Program}
variable {nv m : ℕ} [Nonempty (Fin nv)] (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)
variable {mo : ℕ} {pair : Fin mo → Fin m} {c : Fin mo → ℝ}

/-- **Section 6 from a deterministic prefix.** If a prefix `pre` reaches, on every bit stream, a
state `S` satisfying the inputs of `sec6One_law` (for instance `pre = lhProg ; minProg ; …` after
the MA ordering and the stored tree, with the facts of `lhProg_triple`/`lh_tables`/`minProg_tree`),
then `pre ; oneProg` returns each tree with exactly the probability of `fullAlg`'s returned tree
with the machine's scale law. -/
theorem sec6Raw_law {pre : Stmt} {st S : State} {c0 : ℕ}
    (hpre : ∀ ω, runS w p pre st ω = some (.normal, S, c0))
    {C : CPar} {Ls wr : ℝ} (hC : CLay w w₀ C m nv (nDraw Ls))
    (hD : CData G ord C Ls wr 0 S) (hwr : 0 < wr) (hLs : 0 < Ls) (hw : 2 ≤ w)
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Section06.Simple G) (hV : 1 < Fintype.card (Fin nv)) (L : ℕ)
    (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)
    {LO CP CU OUT P ZU A T PT Ev Q TR B RO WS PR CAP : ℕ} (a0 : Fin mo) (T₀ : Finset (Fin mo))
    (hlos : ∀ k < m, S.rmem (LO + k) = ForestProgram.loF G ord k) (hLOh : 2 ^ w₀ ≤ LO)
    (hcps : ∀ k < m, S.rmem (CP + k) = ForestProgram.capF G k) (hCPh : 2 ^ w₀ ≤ CP)
    (htab : BaseProgram.Tab PT m S.mem) (hPTh : C.TB + (C.T + 1) ≤ PT)
    (hprs : ∀ k (h : k < mo), S.mem (PR + k) = (pair ⟨k, h⟩ : ℕ)) (hPRh : C.TB + (C.T + 1) ≤ PR)
    (hcaps : ∀ k (h : k < mo), S.rmem (CAP + k) = c ⟨k, h⟩) (hCAPh : 2 ^ w₀ ≤ CAP)
    (hT0 : ∀ a : Fin mo, S.mem (Q + a) = 1 ↔ a ∈ T₀) (hQh : C.TB + (C.T + 1) ≤ Q)
    (hZE : m + m ≤ C.ZE)
    (hb : CU + Fintype.card (Fin m) + 1 < 2 ^ w) (hLO : LO + Fintype.card (Fin m) ≤ CU)
    (hCP : CP + Fintype.card (Fin m) ≤ CU) (hVw : Fintype.card (Fin nv) < 2 ^ w)
    (hO : OUT + (Fintype.card (Fin nv) - 1) * L < 2 ^ w)
    (hLay : Section08.UnionFind.LayoutU w nv m L P ZU A T) (h2m : 2 * m ≤ PT)
    (hPO : PT + m ≤ OUT) (hOE : OUT + (Fintype.card (Fin nv) - 1) * L ≤ Ev)
    (hET : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) ≤ T)
    (hbE : Ev + 2 * ((Fintype.card (Fin nv) - 1) * L) + 2 < 2 ^ w)
    (hPRo : PR + mo ≤ OUT) (hQo : Q + mo ≤ OUT) (hCAPo : CAP + mo ≤ CU)
    (hQT : Q + mo ≤ TR) (hnw : nv < 2 ^ w)
    (hbA : A + L * m + m + 1 < 2 ^ w) (hLw : L + 1 < 2 ^ w)
    (hLB : L ≤ 2 ^ B) (hB1 : 1 ≤ B) (hBw : 2 ^ B < 2 ^ w)
    (hWS : WS + mo + 1 < 2 ^ w) (hPR : PR + mo ≤ RO) (hCAP : CAP + mo ≤ WS)
    (hA : A + L * m ≤ RO) (hRO : RO + m ≤ TR) (hTR : TR + mo < 2 ^ w) :
    coins.map (outMap w p (.seq pre (oneProg C m nv (nDraw Ls) LO CP CU OUT
        ((Fintype.card (Fin nv) - 1) * L) L P ZU A T PT Ev mo a0 Q TR B RO WS PR CAP)) st
        (BaseTreeProgram.outTree mo TR)) =
      Section6Program.optLaw
        ((fullAlg G L hinj hloop hsimple hV (μ0 (m := m) (nv := nv) w p C Ls S) (UofM wr)
          (UofM_pos hwr) hc hsurj).map (treeAlg G L T₀)) := by
  rw [prefix_law hpre]
  exact sec6One_law G ord hC hD hwr hLs hw hinj hloop hsimple hV L hc hsurj a0 T₀ hlos hLOh hcps
    hCPh htab hPTh hprs hPRh hcaps hCAPh hT0 hQh hZE hb hLO hCP hVw hO hLay h2m hPO hOE hET hbE
    hPRo hQo hCAPo hQT hnw hbA hLw hLB hB1 hBw hWS hPR hCAP hA hRO hTR

end Main

end

end ExactMinCut.Section06.Section6Raw

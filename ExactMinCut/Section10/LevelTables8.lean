import Mathlib
import ExactMinCut.Section10.LevelTables7

/-!
# Level tables, part 8: the grid-index table and the slot-mean tables on the machine

`LevelTables7.mean_slots` writes every slot mean as `2^{sx k}·cv k / dv`; the exponent `sx k` of a
slot in batch `j+1` needs the grid index `(pSt j).1`, which the merge records do not carry for a
tree record. This file

1. extends the verified merge loop by one store per iteration (`mergeLoop2`): it also writes the
   grid code `encZ (pSt j).1` at `BR + 2M + j` for `j ≤ M` (`merge2_run`); the records are the same
   as `LevelMerge2.merge_run`'s;
2. relates consecutive grid codes to the step kind: `encZ (z+1) = encZ z + 1` (`encZ_succ`), the
   grid index advances exactly on a grid step (`pSt_succ_fst`), so step `j` is a grid step iff the
   code increases (`isG_iff_code`), and `encZ (z₀ - 1) = encZ z₀ - 1` (`encZ_pred`);
3. a word pass (`tabProg`, `tab_run`) writing, for every slot `k < Ln`, the exponent `sxW k` at
   `SX + k` and the cell offset `aW k` at `OR + k`, computed from the code table;
4. a real pass (`cellProg`, `cell_run`) writing the batch-`0` cells `(D+1+j₀)·cap e` at
   `CG + m + e` (by repeated addition, `mulP`) and a zero cell at `CG + 2m`;
5. the bridge (`tables_eq`): with the code table of `merge2_run`, `2^{sxW k}·cell (aW k)` equals
   `2^{sx k}·cv k` of `LevelTables7`, so after `LevelInputs.meanW` reads these tables the
   hypothesis of `LevelTables7.slotIn_means` holds (`hout_of_tables`).
-/

namespace ExactMinCut.Section10.LevelTables8

open ExactMinCut.Model ExactMinCut.Section09 ExactMinCut.Section09.CompSched
open ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section09.GridProgram
open ExactMinCut.Section10.LevelTables ExactMinCut.Section10.LevelMerge
open ExactMinCut.Section10.LevelMerge2

noncomputable section

open Classical

/-- A word store. -/
@[simp] def wrM (st : State) (x v : ℕ) : State :=
  { st with mem := Function.update st.mem x v, touched := st.touch x }

/-- A real store. -/
@[simp] def wrR (st : State) (x : ℕ) (v : ℝ) : State :=
  { st with rmem := Function.update st.rmem x v, touched := st.touch x }

/-! ## (2) Grid codes -/

section Codes

variable {D E0 : ℕ}

/-- **The code of the next grid index.** -/
theorem encZ_succ (hD : 1 ≤ D) (z : ℤ) (hz : 0 ≤ (E0 : ℤ) + z / D) :
    encZ D E0 (z + 1) = encZ D E0 z + 1 := by
  obtain ⟨-, h2, h3⟩ := divmod hD z
  unfold encZ
  by_cases hj : (z % (D : ℤ)).toNat + 1 < D
  · obtain ⟨e1, e2⟩ := succ_in hD z hj
    rw [e1, e2]; ring
  · have hj' : (z % (D : ℤ)).toNat + 1 = D := by omega
    obtain ⟨e1, e2⟩ := succ_out hD z hj'
    rw [e1, e2]
    have : ((E0 : ℤ) + (z / D + 1)).toNat = ((E0 : ℤ) + z / D).toNat + 1 := by omega
    rw [this, Int.toNat_zero, mul_add, mul_one]
    omega

/-- **The code of the previous grid index.** -/
theorem encZ_pred (hD : 1 ≤ D) (z : ℤ) (hz : 0 ≤ (E0 : ℤ) + (z - 1) / D) :
    encZ D E0 (z - 1) = encZ D E0 z - 1 := by
  have h := encZ_succ (E0 := E0) hD (z - 1) hz
  rw [sub_add_cancel] at h
  omega

lemma encZ_div (hD : 1 ≤ D) (z : ℤ) :
    encZ D E0 z / D = ((E0 : ℤ) + z / (D : ℤ)).toNat := by
  obtain ⟨-, h2, h3⟩ := divmod hD z
  have hlt : (z % (D : ℤ)).toNat < D := by omega
  unfold encZ; rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]

lemma encZ_mod (hD : 1 ≤ D) (z : ℤ) : encZ D E0 z % D = (z % (D : ℤ)).toNat := by
  obtain ⟨-, h2, h3⟩ := divmod hD z
  have hlt : (z % (D : ℤ)).toNat < D := by omega
  unfold encZ; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

variable {L : List ℝ} {z₀ : ℤ} {g₀ : ℕ}

/-- **The grid index advances exactly on a grid step.** -/
theorem pSt_succ_fst (j : ℕ) :
    (pSt 1 D L z₀ g₀ (j + 1)).1 =
      if LevelTables7.isG D L (pSt 1 D L z₀ g₀ j) then (pSt 1 D L z₀ g₀ j).1 + 1
      else (pSt 1 D L z₀ g₀ j).1 := by
  show (pStep 1 D L (pSt 1 D L z₀ g₀ j)).1 = _
  set s := pSt 1 D L z₀ g₀ j
  unfold pStep LevelTables7.isG
  by_cases h : s.2 < L.length
  · by_cases h1 : gIdx 1 D s.1 < L[s.2]
    · have hn : ¬ L[s.2] < gIdx 1 D s.1 := not_lt.2 h1.le
      simp [h, h1, hn]
    · by_cases h2 : L[s.2] < gIdx 1 D s.1
      · simp [h, h1, h2]
      · simp [h, h1, h2]
  · simp [h]

/-- **Step `j` is a grid step iff the grid code increases.** -/
theorem code_succ (hD : 1 ≤ D) (j : ℕ) (hz : 0 ≤ (E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D) :
    encZ D E0 (pSt 1 D L z₀ g₀ (j + 1)).1 =
      encZ D E0 (pSt 1 D L z₀ g₀ j).1 +
        (if LevelTables7.isG D L (pSt 1 D L z₀ g₀ j) then 1 else 0) := by
  rw [pSt_succ_fst]
  split_ifs
  · exact encZ_succ hD _ hz
  · rfl

end Codes

/-! ## (1) The merge loop with the grid-code table -/

section Merge

variable {w : ℕ} {p : Program}

/-- The code address `BR + 2M + j`. -/
def zAddr : Expr := .bin .add (.reg 173) (.bin .add (.bin .add (.reg 163) (.reg 163)) (.reg 161))

/-- Store the current grid code. -/
def storeZ : Stmt := .store zAddr grPay

def body2 : Stmt := .seq storeZ body

/-- **The merge loop with the grid-code table.** -/
def mergeLoop2 : Stmt := .seq (.loop (.bin .lt (.reg 161) (.reg 163)) body2) storeZ

/-- The memory reference of the invariant after `j` iterations: the original memory with the
codes of steps `< j` written. -/
def Ref (D E0 M BR : ℕ) (L : List ℝ) (z₀ : ℤ) (g₀ : ℕ) (mem0 : ℕ → ℕ) (j : ℕ) (mm : ℕ → ℕ) :
    Prop :=
  (∀ a, (a < BR + 2 * M ∨ BR + 2 * M + j ≤ a) → mm a = mem0 a) ∧
  ∀ i, i < j → mm (BR + 2 * M + i) = encZ D E0 (pSt 1 D L z₀ g₀ i).1

lemma hyp_congr {D E0 K G M SA OA TD BR Smax : ℕ} {L : List ℝ} {z₀ : ℤ} {g₀ : ℕ}
    {posf ef : ℕ → ℕ} {dg : ℕ → ℝ} {mem0 mm : ℕ → ℕ} {rmem0 : ℕ → ℝ}
    (H : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg mem0 rmem0)
    (hm : ∀ a, a < BR → mm a = mem0 a) :
    Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg mm rmem0 :=
  { H with
    hps := fun g hg => by rw [hm _ (by have := H.hSAB; omega)]; exact H.hps g hg
    he := fun g hg => by rw [hm _ (H.hOAB g hg)]; exact H.he g hg }

lemma grPay_eval {D E0 : ℕ} {z : ℤ} (hD : 1 ≤ D) (st : State)
    (h152 : st.regs 152 = (z % (D : ℤ)).toNat) (h153 : st.regs 153 = D)
    (h154 : st.regs 154 = ((E0 : ℤ) + z / (D : ℤ)).toNat)
    (hs : D * (((E0 : ℤ) + z / D).toNat + 1) + D < 2 ^ w) :
    grPay.eval w st = some (encZ D E0 z) := by
  obtain ⟨-, h2, h3⟩ := divmod hD z
  set s := ((E0 : ℤ) + z / (D : ℤ)).toNat
  have hjp : (z % (D : ℤ)).toNat < D := by omega
  have hm : D * s < 2 ^ w := by nlinarith
  have ha : (z % (D : ℤ)).toNat + D * s < 2 ^ w := by nlinarith
  simp [grPay, Expr.eval, BinOp.eval, h152, h153, h154, hm, ha, encZ, s]

/-- **One iteration of the extended loop.** -/
lemma body2_run {ω : ℕ → Bool} {D E0 K G M SA OA TD BR Smax : ℕ} {L : List ℝ} {z₀ : ℤ}
    {g₀ : ℕ} {posf ef : ℕ → ℕ} {dg : ℕ → ℝ} {mem0 mm : ℕ → ℕ} {rmem0 : ℕ → ℝ} {pos0 j : ℕ}
    {st : State} (H : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg mem0 rmem0)
    (hZw : BR + 3 * M + 1 < 2 ^ w) (hjM : j < M) (hR : Ref D E0 M BR L z₀ g₀ mem0 j mm)
    (hI : Inv D E0 K G M SA OA TD BR L z₀ g₀ mm rmem0 pos0 j st) :
    ∃ st' c mm', Run w p body2 st ω st' c ∧ Ref D E0 M BR L z₀ g₀ mem0 (j + 1) mm' ∧
      Inv D E0 K G M SA OA TD BR L z₀ g₀ mm' rmem0 pos0 (j + 1) st' ∧
      c ≤ 26 * D + 13 * Smax + 214 := by
  have hD := H.hD
  obtain ⟨i152, i153, i154, i160, i161, i162, i163, i170, i171, i172, i173, i22, irm, ipos,
    imem, irec⟩ := id hI
  set x := BR + 2 * M + j with hx
  set v := encZ D E0 (pSt 1 D L z₀ g₀ j).1 with hv
  have hxw : x < 2 ^ w := by omega
  have hMM : M + M < 2 ^ w := by omega
  have hMMj : M + M + j < 2 ^ w := by omega
  have ea : zAddr.eval w st = some x := by
    simp [zAddr, Expr.eval, BinOp.eval, i173, i163, i161, hMM, hMMj, hx,
      show BR + (M + M + j) < 2 ^ w by omega]
    omega
  have ev : grPay.eval w st = some v :=
    grPay_eval hD st i152 i153 i154 (H.hs j hjM.le)
  set st1 : State := { st with mem := Function.update st.mem x v, touched := st.touch x }
  have q1 : Run w p storeZ st ω st1 (zAddr.size + grPay.size + 1) := Run.store ea ev
  set mm' := Function.update mm x v
  have hR' : Ref D E0 M BR L z₀ g₀ mem0 (j + 1) mm' := by
    refine ⟨fun a ha => ?_, fun i hi => ?_⟩
    · have hax : a ≠ x := by omega
      show Function.update mm x v a = _
      rw [Function.update_of_ne hax]; exact hR.1 a (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · have hax : BR + 2 * M + i ≠ x := by omega
        show Function.update mm x v _ = _
        rw [Function.update_of_ne hax]; exact hR.2 i hi
      · subst hi; simp [mm', hx, hv]
  have hI1 : Inv D E0 K G M SA OA TD BR L z₀ g₀ mm' rmem0 pos0 j st1 := by
    refine ⟨i152, i153, i154, i160, i161, i162, i163, i170, i171, i172, i173, i22, irm, ipos,
      fun a ha => ?_, fun i hi => ?_⟩
    · by_cases hax : a = x
      · subst hax; simp [st1, mm']
      · simp only [st1, mm', Function.update_of_ne hax]; exact imem a ha
    · have h1 : BR + 2 * i ≠ x := by omega
      have h2 : BR + 2 * i + 1 ≠ x := by omega
      simp only [st1, Function.update_of_ne h1, Function.update_of_ne h2]
      exact irec i hi
  have H' : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg mm' rmem0 :=
    hyp_congr H (fun a ha => by
      rw [hR'.1 a (by omega)])
  obtain ⟨st2, c2, q2, hI2, hc2⟩ := body_run (p := p) (ω := ω) H' hjM hI1
  refine ⟨st2, _, mm', q1.seq q2, hR', hI2, ?_⟩
  simp [zAddr, grPay, Expr.size]
  omega

lemma loop2_run {ω : ℕ → Bool} {D E0 K G M SA OA TD BR Smax : ℕ} {L : List ℝ} {z₀ : ℤ}
    {g₀ : ℕ} {posf ef : ℕ → ℕ} {dg : ℕ → ℝ} {mem0 : ℕ → ℕ} {rmem0 : ℕ → ℝ} {pos0 : ℕ}
    (H : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg mem0 rmem0)
    (hZw : BR + 3 * M + 1 < 2 ^ w) :
    ∀ (r j : ℕ) (st : State) (mm : ℕ → ℕ), j + r = M → Ref D E0 M BR L z₀ g₀ mem0 j mm →
      Inv D E0 K G M SA OA TD BR L z₀ g₀ mm rmem0 pos0 j st →
      ∃ st' c mm', Run w p (.loop (.bin .lt (.reg 161) (.reg 163)) body2) st ω st' c ∧
        Ref D E0 M BR L z₀ g₀ mem0 M mm' ∧
        Inv D E0 K G M SA OA TD BR L z₀ g₀ mm' rmem0 pos0 M st' ∧
        c ≤ r * (26 * D + 13 * Smax + 218) + 4
  | 0, j, st, mm, hjr, hR, hI => by
    have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by have := H.hw; omega)
    obtain ⟨-, -, -, -, i161, -, i163, -⟩ := id hI
    have hjM : j = M := by omega
    have hg : (Expr.bin .lt (.reg 161) (.reg 163)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, i161, i163, hjM]
    subst hjM
    exact ⟨st, _, mm, Run.loop_exit hg, hR, hI, by simp [Expr.size]⟩
  | r + 1, j, st, mm, hjr, hR, hI => by
    have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by have := H.hw; omega)
    have hjM : j < M := by omega
    obtain ⟨-, -, -, -, i161, -, i163, -⟩ := id hI
    have hg : (Expr.bin .lt (.reg 161) (.reg 163)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, i161, i163, hjM, hp1]
    obtain ⟨st1, c1, mm1, q1, hR1, hI1, k1⟩ := body2_run (p := p) (ω := ω) H hZw hjM hR hI
    obtain ⟨st2, c2, mm2, q2, hR2, hI2, k2⟩ :=
      loop2_run H hZw r (j + 1) st1 mm1 (by omega) hR1 hI1
    refine ⟨st2, _, mm2, Run.loop_iter hg one_ne_zero q1 q2, hR2, hI2, ?_⟩
    simp only [Expr.size]
    have : (r + 1) * (26 * D + 13 * Smax + 218) = r * (26 * D + 13 * Smax + 218) +
      (26 * D + 13 * Smax + 218) := by ring
    omega

/-- **The extended merge loop.** It writes the same records as `mergeLoop` and, in addition, the
grid code `encZ (pSt j).1` at `BR + 2M + j` for every `j ≤ M`. Word memory outside
`[BR, BR + 3M]`, real memory and the stream position are unchanged. -/
theorem merge2_run {ω : ℕ → Bool} {D E0 K G M SA OA TD BR Smax : ℕ} {L : List ℝ} {z₀ : ℤ}
    {g₀ : ℕ} {posf ef : ℕ → ℕ} {dg : ℕ → ℝ} {st : State}
    (H : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg st.mem st.rmem)
    (hI : Inv D E0 K G M SA OA TD BR L z₀ g₀ st.mem st.rmem st.pos 0 st)
    (hZw : BR + 3 * M + 1 < 2 ^ w) :
    ∃ st' c, Run w p mergeLoop2 st ω st' c ∧
      (∀ j, j < M → st'.mem (BR + 2 * j) = recK D L (pSt 1 D L z₀ g₀ j) ∧
        st'.mem (BR + 2 * j + 1) = recP D E0 L (pSt 1 D L z₀ g₀ j)) ∧
      (∀ j, j ≤ M → st'.mem (BR + 2 * M + j) = encZ D E0 (pSt 1 D L z₀ g₀ j).1) ∧
      (∀ a, (a < BR ∨ BR + 3 * M + 1 ≤ a) → st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos ∧
      c ≤ M * (26 * D + 13 * Smax + 218) + 20 := by
  have hD := H.hD
  have hR0 : Ref D E0 M BR L z₀ g₀ st.mem 0 st.mem := ⟨fun _ _ => rfl, fun i hi => absurd hi (by omega)⟩
  obtain ⟨st1, c1, mm, q1, hR, hI1, hc1⟩ :=
    loop2_run (p := p) (ω := ω) (pos0 := st.pos) H hZw M 0 st st.mem (by omega) hR0 hI
  obtain ⟨i152, i153, i154, i160, i161, i162, i163, i170, i171, i172, i173, i22, irm, ipos,
    imem, irec⟩ := id hI1
  set x := BR + 2 * M + M with hx
  set v := encZ D E0 (pSt 1 D L z₀ g₀ M).1 with hv
  have hMM : M + M < 2 ^ w := by omega
  have hMMj : M + M + M < 2 ^ w := by omega
  have ea : zAddr.eval w st1 = some x := by
    simp [zAddr, Expr.eval, BinOp.eval, i173, i163, i161, hMM, hMMj, hx,
      show BR + (M + M + M) < 2 ^ w by omega]
    omega
  have ev : grPay.eval w st1 = some v := grPay_eval hD st1 i152 i153 i154 (H.hs M le_rfl)
  have q2 : Run w p storeZ st1 ω
      { st1 with mem := Function.update st1.mem x v, touched := st1.touch x }
      (zAddr.size + grPay.size + 1) := Run.store ea ev
  refine ⟨_, _, q1.seq q2, fun j hj => ?_, fun j hj => ?_, fun a ha => ?_, irm, ipos, ?_⟩
  · have h1 : BR + 2 * j ≠ x := by omega
    have h2 : BR + 2 * j + 1 ≠ x := by omega
    simp only [Function.update_of_ne h1, Function.update_of_ne h2]
    exact irec j hj
  · rcases Nat.lt_or_eq_of_le hj with hj | hj
    · have h1 : BR + 2 * M + j ≠ x := by omega
      simp only [Function.update_of_ne h1]
      rw [imem _ (Or.inr (by omega))]
      exact hR.2 j hj
    · subst hj; simp [hx, hv]
  · have h1 : a ≠ x := by omega
    simp only [Function.update_of_ne h1]
    rw [imem a (by omega), hR.1 a (by omega)]
  · simp [zAddr, grPay, Expr.size]; omega

end Merge

/-! ## (3) The word tables -/

section Tab

variable (m D : ℕ) (cz : ℕ → ℕ)

/-- The exponent word of slot `k`, read off the code table `cz`. -/
def sxW (k : ℕ) : ℕ := if k / m = 0 then (cz 0 - 1) / D else cz (k / m - 1) / D

/-- The cell offset of slot `k`: `m + a` (batch `0`), `a` (grid batch), `2m` (tree-only batch). -/
def aW (k : ℕ) : ℕ :=
  if k / m = 0 then m + k % m else if cz (k / m) = cz (k / m - 1) + 1 then k % m else m + m

end Tab

section TabRun

variable {w : ℕ} {p : Program}


def bE : Expr := .bin .div (.reg 200) (.reg 202)
def sxA : Expr := .bin .add (.reg 204) (.reg 200)
def orA : Expr := .bin .add (.reg 205) (.reg 200)

/-- A grid or tree-only batch: `c₁ := code(b-1)`, `c₂ := code b`, `SX[k] := c₁ / D`,
`OR[k] := (c₂ = c₁ + 1) ? k mod m : 2m`. -/
def tabGrid : Stmt :=
  .seq (.assign 210 (.load (.bin .add (.reg 203) (.bin .sub bE (.const 1))))) <|
  .seq (.assign 211 (.load (.bin .add (.reg 203) bE))) <|
  .seq (.store sxA (.bin .div (.reg 210) (.reg 206))) <|
  .cond (.bin .eq (.reg 211) (.bin .add (.reg 210) (.const 1)))
    (.store orA (.bin .mod (.reg 200) (.reg 202)))
    (.store orA (.bin .add (.reg 202) (.reg 202)))

/-- Batch `0`: `SX[k] := (code 0 - 1) / D`, `OR[k] := m + k mod m`. -/
def tabZero : Stmt :=
  .seq (.assign 210 (.load (.reg 203))) <|
  .seq (.store sxA (.bin .div (.bin .sub (.reg 210) (.const 1)) (.reg 206))) <|
  .store orA (.bin .add (.reg 202) (.bin .mod (.reg 200) (.reg 202)))

def tabBody : Stmt :=
  .seq (.cond bE tabGrid tabZero) (.assign 200 (.bin .add (.reg 200) (.const 1)))

/-- **The table pass.** Word registers: `200 = k`, `201 = Ln`, `202 = m`, `203 = ZT` (code
table), `204 = SX`, `205 = OR`, `206 = D`; scratch `210`, `211`. -/
def tabProg : Stmt := .loop (.bin .lt (.reg 200) (.reg 201)) tabBody

/-- The fixed registers of the table pass. -/
def TabR (Ln m ZT SX OR D : ℕ) (st : State) : Prop :=
  st.regs 201 = Ln ∧ st.regs 202 = m ∧ st.regs 203 = ZT ∧ st.regs 204 = SX ∧
    st.regs 205 = OR ∧ st.regs 206 = D

lemma tabBody_run (hw : 1 ≤ w) {ω : ℕ → Bool} {m D Ln ZT SX OR NB k : ℕ} {cz : ℕ → ℕ}
    (st : State) (hR : TabR Ln m ZT SX OR D st) (h200 : st.regs 200 = k) (hk : k < Ln)
    (hm : 1 ≤ m) (hNB : k / m < NB) (hZS : ZT + NB ≤ SX) (hSO : SX + Ln ≤ OR)
    (hOR : OR + Ln < 2 ^ w) (hmm : m + m < 2 ^ w) (hcz : ∀ b, b < NB → st.mem (ZT + b) = cz b)
    (hczw : ∀ b, b < NB → cz b + 1 < 2 ^ w) :
    ∃ st' c, Run w p tabBody st ω st' c ∧
      st'.mem = Function.update (Function.update st.mem (SX + k) (sxW m D cz k)) (OR + k)
        (aW m cz k) ∧
      st'.regs 200 = k + 1 ∧ (∀ r, r ≠ 200 → r ≠ 210 → r ≠ 211 → st'.regs r = st.regs r) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ c ≤ 80 := by
  obtain ⟨h201, h202, h203, h204, h205, h206⟩ := hR
  have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hp0 : (0 : ℕ) < 2 ^ w := by omega
  have hkw : k < 2 ^ w := by omega
  have hSk : SX + k < 2 ^ w := by omega
  have hOk : OR + k < 2 ^ w := by omega
  have hbk : k / m ≤ k := Nat.div_le_self _ _
  have hkm : k % m < m := Nat.mod_lt _ (by omega)
  have hbw : k / m < 2 ^ w := by omega
  have hk1 : k + 1 < 2 ^ w := by omega
  have hmk : m + k % m < 2 ^ w := by omega
  have hkmw : k % m < 2 ^ w := by omega
  by_cases hb : k / m = 0
  · have eb : bE.eval w st = some 0 := by
      simp [bE, Expr.eval, BinOp.eval, h200, h202, hb, hp0]
    have c0 : st.mem ZT = cz 0 := by simpa using hcz 0 (by omega)
    have hc0 := hczw 0 (by omega)
    have hc0w : cz 0 - 1 < 2 ^ w := by omega
    have hc0d : (cz 0 - 1) / D < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hc0w
    have q1 := Run.assign (w := w) (p := p) (ω := ω) (st := st) (r := 210)
      (e := .load (.reg 203)) (v := cz 0) (by simp [Expr.eval, h203, c0])
    set s1 : State := { st with regs := Function.update st.regs 210 (cz 0) }
    have q2 := Run.store (w := w) (p := p) (ω := ω) (st := s1) (a := sxA)
      (e := .bin .div (.bin .sub (.reg 210) (.const 1)) (.reg 206)) (x := SX + k)
      (v := sxW m D cz k)
      (by simp [s1, sxA, Expr.eval, BinOp.eval, h204, h200, hSk])
      (by simp [s1, Expr.eval, BinOp.eval, h206, sxW, hb, hc0w, hc0d, hp1])
    set s2 : State := wrM s1 (SX + k) (sxW m D cz k)
    have q3 := Run.store (w := w) (p := p) (ω := ω) (st := s2) (a := orA)
      (e := .bin .add (.reg 202) (.bin .mod (.reg 200) (.reg 202))) (x := OR + k)
      (v := aW m cz k)
      (by simp [s2, s1, orA, Expr.eval, BinOp.eval, h205, h200, hOk])
      (by simp [s2, s1, Expr.eval, BinOp.eval, h202, h200, aW, hb, hmk, hkmw])
    set s3 : State := wrM s2 (OR + k) (aW m cz k)
    have q4 := Run.assign (w := w) (p := p) (ω := ω) (st := s3) (r := 200)
      (e := .bin .add (.reg 200) (.const 1)) (v := k + 1)
      (by simp [s3, s2, s1, Expr.eval, BinOp.eval, h200, hk1, hp1])
    have qc : Run w p (.cond bE tabGrid tabZero) st ω s3 _ :=
      Run.cond eb (q1.seq (q2.seq q3))
    refine ⟨_, _, qc.seq q4, rfl, by simp, fun r a b _ => ?_, rfl, rfl, ?_⟩
    · simp [s3, s2, s1, a, b]
    · simp [bE, sxA, orA, Expr.size]
  · have hb1 : k / m - 1 < NB := lt_of_le_of_lt (Nat.sub_le _ _) hNB
    have eb : bE.eval w st = some (k / m) := by
      simp [bE, Expr.eval, BinOp.eval, h200, h202, hbw]
    have c1 : st.mem (ZT + (k / m - 1)) = cz (k / m - 1) := hcz _ hb1
    have c2 : st.mem (ZT + k / m) = cz (k / m) := hcz _ hNB
    have hc1 := hczw _ hb1
    have hc2 := hczw _ hNB
    have hZ1 : ZT + (k / m - 1) < 2 ^ w := by omega
    have hZ2 : ZT + k / m < 2 ^ w := by omega
    have hb1w : k / m - 1 < 2 ^ w := by omega
    have hc1d : cz (k / m - 1) / D < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have q1 := Run.assign (w := w) (p := p) (ω := ω) (st := st) (r := 210)
      (e := .load (.bin .add (.reg 203) (.bin .sub bE (.const 1)))) (v := cz (k / m - 1))
      (by simp [Expr.eval, BinOp.eval, bE, h203, h200, h202, hbw, hb1w, hZ1, hp1, c1])
    set s1 : State := { st with regs := Function.update st.regs 210 (cz (k / m - 1)) }
    have q2 := Run.assign (w := w) (p := p) (ω := ω) (st := s1) (r := 211)
      (e := .load (.bin .add (.reg 203) bE)) (v := cz (k / m))
      (by simp [s1, Expr.eval, BinOp.eval, bE, h203, h200, h202, hbw, hZ2, c2])
    set s2 : State := { s1 with regs := Function.update s1.regs 211 (cz (k / m)) }
    have q3 := Run.store (w := w) (p := p) (ω := ω) (st := s2) (a := sxA)
      (e := .bin .div (.reg 210) (.reg 206)) (x := SX + k) (v := sxW m D cz k)
      (by simp [s2, s1, sxA, Expr.eval, BinOp.eval, h204, h200, hSk])
      (by simp [s2, s1, Expr.eval, BinOp.eval, h206, sxW, hb, hc1d])
    set s3 : State := wrM s2 (SX + k) (sxW m D cz k)
    have qc : ∃ c, Run w p (.cond (.bin .eq (.reg 211) (.bin .add (.reg 210) (.const 1)))
        (.store orA (.bin .mod (.reg 200) (.reg 202)))
        (.store orA (.bin .add (.reg 202) (.reg 202)))) s3 ω
        (wrM s3 (OR + k) (aW m cz k)) c ∧ c ≤ 20 := by
      have ea : orA.eval w s3 = some (OR + k) := by
        simp [s3, s2, s1, orA, Expr.eval, BinOp.eval, h205, h200, hOk]
      by_cases heq : cz (k / m) = cz (k / m - 1) + 1
      · have eg : (Expr.bin .eq (.reg 211) (.bin .add (.reg 210) (.const 1))).eval w s3 =
            some 1 := by
          simp [s3, s2, s1, Expr.eval, BinOp.eval, hp1, hc1, heq]
        have qs := Run.store (w := w) (p := p) (ω := ω) (st := s3) (a := orA)
          (e := .bin .mod (.reg 200) (.reg 202)) (x := OR + k) (v := aW m cz k) ea
          (by simp [s3, s2, s1, Expr.eval, BinOp.eval, h200, h202, aW, hb, heq, hkmw])
        exact ⟨_, Run.cond eg qs,
          by simp [orA, Expr.size]⟩
      · have eg : (Expr.bin .eq (.reg 211) (.bin .add (.reg 210) (.const 1))).eval w s3 =
            some 0 := by
          simp [s3, s2, s1, Expr.eval, BinOp.eval, hp1, hc1, heq, hp0]
        have qs := Run.store (w := w) (p := p) (ω := ω) (st := s3) (a := orA)
          (e := .bin .add (.reg 202) (.reg 202)) (x := OR + k) (v := aW m cz k) ea
          (by simp [s3, s2, s1, Expr.eval, BinOp.eval, h202, aW, hb, heq, hmm])
        exact ⟨_, Run.cond eg qs, by simp [orA, Expr.size]⟩
    obtain ⟨c4, q4, hc4⟩ := qc
    set s4 : State := wrM s3 (OR + k) (aW m cz k)
    have q5 := Run.assign (w := w) (p := p) (ω := ω) (st := s4) (r := 200)
      (e := .bin .add (.reg 200) (.const 1)) (v := k + 1)
      (by simp [s4, s3, s2, s1, Expr.eval, BinOp.eval, h200, hk1, hp1])
    have qc : Run w p (.cond bE tabGrid tabZero) st ω s4 _ :=
      Run.cond eb (by simp only [hb, ↓reduceIte]; exact q1.seq (q2.seq (q3.seq q4)))
    refine ⟨_, _, qc.seq q5, rfl, by simp, fun r a b c => ?_, rfl, rfl, ?_⟩
    · simp [s4, s3, s2, s1, a, b, c]
    · simp [bE, sxA, Expr.size]; omega

/-- The invariant of the table pass after `j` slots. -/
def TabI (Ln m ZT SX OR D : ℕ) (cz : ℕ → ℕ) (mem0 : ℕ → ℕ) (rmem0 : ℕ → ℝ) (pos0 j : ℕ)
    (st : State) : Prop :=
  TabR Ln m ZT SX OR D st ∧ st.regs 200 = j ∧ st.rmem = rmem0 ∧ st.pos = pos0 ∧
    (∀ a, (∀ i, i < j → a ≠ SX + i ∧ a ≠ OR + i) → st.mem a = mem0 a) ∧
    (∀ i, i < j → st.mem (SX + i) = sxW m D cz i ∧ st.mem (OR + i) = aW m cz i)

lemma tab_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {m D Ln ZT SX OR NB : ℕ} {cz : ℕ → ℕ}
    {mem0 : ℕ → ℕ} {rmem0 : ℕ → ℝ} {pos0 : ℕ}
    (hm : 1 ≤ m) (hNB : ∀ k, k < Ln → k / m < NB) (hZS : ZT + NB ≤ SX) (hSO : SX + Ln ≤ OR)
    (hOR : OR + Ln < 2 ^ w) (hmm : m + m < 2 ^ w) (hcz : ∀ b, b < NB → mem0 (ZT + b) = cz b)
    (hczw : ∀ b, b < NB → cz b + 1 < 2 ^ w) :
    ∀ (r j : ℕ) (st : State), j + r = Ln → TabI Ln m ZT SX OR D cz mem0 rmem0 pos0 j st →
      ∃ st' c, Run w p tabProg st ω st' c ∧ TabI Ln m ZT SX OR D cz mem0 rmem0 pos0 Ln st' ∧
        c ≤ r * 84 + 4
  | 0, j, st, hjr, hI => by
    obtain ⟨hR, h200, -⟩ := id hI
    have hjL : j = Ln := by omega
    have hg : (Expr.bin .lt (.reg 200) (.reg 201)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, h200, hR.1, hjL]
    subst hjL
    exact ⟨st, _, Run.loop_exit hg, hI, by simp [Expr.size]⟩
  | r + 1, j, st, hjr, hI => by
    have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
    obtain ⟨hR, h200, hrm, hpos, hfr, htab⟩ := id hI
    have hjL : j < Ln := by omega
    have hg : (Expr.bin .lt (.reg 200) (.reg 201)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h200, hR.1, hjL, hp1]
    have hcz' : ∀ b, b < NB → st.mem (ZT + b) = cz b := fun b hb => by
      rw [hfr _ (fun i _ => ⟨by omega, by omega⟩)]; exact hcz b hb
    obtain ⟨st1, c1, q1, hm1, h1200, hreg, hrm1, hpos1, hc1⟩ :=
      tabBody_run (p := p) (ω := ω) hw st hR h200 hjL hm (hNB j hjL) hZS hSO hOR hmm hcz' hczw
    have hI1 : TabI Ln m ZT SX OR D cz mem0 rmem0 pos0 (j + 1) st1 := by
      obtain ⟨h201, h202, h203, h204, h205, h206⟩ := hR
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, h1200, hrm1.trans hrm, hpos1.trans hpos, fun a ha => ?_,
        fun i hi => ?_⟩
      · rw [hreg _ (by omega) (by omega) (by omega)]; exact h201
      · rw [hreg _ (by omega) (by omega) (by omega)]; exact h202
      · rw [hreg _ (by omega) (by omega) (by omega)]; exact h203
      · rw [hreg _ (by omega) (by omega) (by omega)]; exact h204
      · rw [hreg _ (by omega) (by omega) (by omega)]; exact h205
      · rw [hreg _ (by omega) (by omega) (by omega)]; exact h206
      · obtain ⟨a1, a2⟩ := ha j (by omega)
        rw [hm1, Function.update_of_ne a2, Function.update_of_ne a1]
        exact hfr a (fun i hi => ha i (by omega))
      · rw [hm1]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · have e1 : SX + i ≠ OR + j := by omega
          have e2 : SX + i ≠ SX + j := by omega
          have e3 : OR + i ≠ OR + j := by omega
          have e4 : OR + i ≠ SX + j := by omega
          rw [Function.update_of_ne e1, Function.update_of_ne e2, Function.update_of_ne e3,
            Function.update_of_ne e4]
          exact htab i hi
        · subst hi
          have e1 : SX + i ≠ OR + i := by omega
          simp [Function.update_of_ne e1]
    obtain ⟨st2, c2, q2, hI2, hc2⟩ := tab_loop hw hm hNB hZS hSO hOR hmm hcz hczw r (j + 1) st1
      (by omega) hI1
    refine ⟨st2, _, Run.loop_iter hg one_ne_zero q1 q2, hI2, ?_⟩
    simp only [Expr.size]
    omega

/-- **The table pass, run.** From `k = 0` it writes `SX[i] = sxW i` and `OR[i] = aW i` for every
slot `i < Ln`, reading the code table at `ZT`; word memory elsewhere, real memory and the stream
position are unchanged. -/
theorem tab_run (hw : 1 ≤ w) {ω : ℕ → Bool} {m D Ln ZT SX OR NB : ℕ} {cz : ℕ → ℕ} (st : State)
    (hR : TabR Ln m ZT SX OR D st) (h200 : st.regs 200 = 0)
    (hm : 1 ≤ m) (hNB : ∀ k, k < Ln → k / m < NB) (hZS : ZT + NB ≤ SX) (hSO : SX + Ln ≤ OR)
    (hOR : OR + Ln < 2 ^ w) (hmm : m + m < 2 ^ w) (hcz : ∀ b, b < NB → st.mem (ZT + b) = cz b)
    (hczw : ∀ b, b < NB → cz b + 1 < 2 ^ w) :
    ∃ st' c, Run w p tabProg st ω st' c ∧
      (∀ i, i < Ln → st'.mem (SX + i) = sxW m D cz i ∧ st'.mem (OR + i) = aW m cz i) ∧
      (∀ a, (∀ i, i < Ln → a ≠ SX + i ∧ a ≠ OR + i) → st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos ∧ TabR Ln m ZT SX OR D st' ∧ c ≤ Ln * 84 + 4 := by
  have hI : TabI Ln m ZT SX OR D cz st.mem st.rmem st.pos 0 st :=
    ⟨hR, h200, rfl, rfl, fun _ _ => rfl, fun i hi => absurd hi (by omega)⟩
  obtain ⟨st', c, q, ⟨hR', -, hrm, hpos, hfr, htab⟩, hc⟩ :=
    tab_loop (p := p) (ω := ω) hw hm hNB hZS hSO hOR hmm hcz hczw Ln 0 st (by omega) hI
  exact ⟨st', c, q, htab, hfr, hrm, hpos, hR', hc⟩

end TabRun

/-! ## (4) The cells -/

section CellRun

variable {w : ℕ} {p : Program}

lemma run_rstore' {a : Expr} {e : RExpr} {st : State} {ω : ℕ → Bool} {x : ℕ} {v : ℝ}
    (ha : a.eval w st = some x) (he : e.eval w st = some v) :
    Run w p (.rstore a e) st ω
      { st with rmem := Function.update st.rmem x v, touched := st.touch x }
      (a.size + e.size + 1) :=
  ⟨1, by simp [exec, ha, he]⟩

/-- The multiplier `D + 1 + j₀` with `j₀ = (code 0 - 1) mod D`. -/
def kE : Expr := .bin .add (.bin .add (.reg 206) (.const 1))
  (.bin .mod (.bin .sub (.load (.reg 203)) (.const 1)) (.reg 206))

/-- One cell: `CG[m + e] := K · CG[e]`. Registers `202 = m`, `220 = e`, `222 = CG`, `36 = K`. -/
def cellBody : Stmt :=
  .seq (.rassign 10 (.load (.bin .add (.reg 222) (.reg 220)))) <|
  .seq mulP <|
  .seq (.rstore (.bin .add (.bin .add (.reg 222) (.reg 202)) (.reg 220)) (.reg 15)) <|
  .assign 220 (.bin .add (.reg 220) (.const 1))

def cellLoop : Stmt := .loop (.bin .lt (.reg 220) (.reg 202)) cellBody

/-- **The cell pass**: the batch-`0` cells `K · cap e` at `CG + m + e` and a zero cell at
`CG + 2m`. -/
def cellProg : Stmt :=
  .seq (.assign 36 kE) <| .seq (.assign 220 (.const 0)) <| .seq cellLoop
    (.rstore (.bin .add (.reg 222) (.bin .add (.reg 202) (.reg 202))) .zero)

/-- The invariant of the cell loop after `e` cells. -/
def CellI (m CG K : ℕ) (regs0 : ℕ → ℕ) (mem0 : ℕ → ℕ) (rmem0 : ℕ → ℝ) (pos0 e : ℕ)
    (st : State) : Prop :=
  st.regs 36 = K ∧ st.regs 220 = e ∧
    (∀ r, r ≠ 35 → r ≠ 36 → r ≠ 220 → st.regs r = regs0 r) ∧ st.mem = mem0 ∧ st.pos = pos0 ∧
    (∀ x, (∀ i, i < e → x ≠ CG + m + i) → st.rmem x = rmem0 x) ∧
    (∀ i, i < e → st.rmem (CG + m + i) = (K : ℝ) * rmem0 (CG + i))

lemma cell_loop (hw : 1 ≤ w) {ω : ℕ → Bool} {m CG K : ℕ} {regs0 mem0 : ℕ → ℕ}
    {rmem0 : ℕ → ℝ} {pos0 : ℕ} (h202 : regs0 202 = m) (h222 : regs0 222 = CG)
    (hK : K < 2 ^ w) (hCG : CG + m + m < 2 ^ w) :
    ∀ (r e : ℕ) (st : State), e + r = m → CellI m CG K regs0 mem0 rmem0 pos0 e st →
      ∃ st' c, Run w p cellLoop st ω st' c ∧ CellI m CG K regs0 mem0 rmem0 pos0 m st' ∧
        c ≤ r * (13 * K + 40) + 4
  | 0, e, st, her, hI => by
    obtain ⟨-, h220, hreg, -⟩ := id hI
    have hem : e = m := by omega
    have hg : (Expr.bin .lt (.reg 220) (.reg 202)).eval w st = some 0 := by
      simp [Expr.eval, BinOp.eval, h220, hreg 202 (by omega) (by omega) (by omega), h202, hem]
    subst hem
    exact ⟨st, _, Run.loop_exit hg, hI, by simp [Expr.size]⟩
  | r + 1, e, st, her, hI => by
    have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
    obtain ⟨h36, h220, hreg, hmem, hpos, hfr, hcell⟩ := id hI
    have r202 : st.regs 202 = m := (hreg 202 (by omega) (by omega) (by omega)).trans h202
    have r222 : st.regs 222 = CG := (hreg 222 (by omega) (by omega) (by omega)).trans h222
    have hem : e < m := by omega
    have hg : (Expr.bin .lt (.reg 220) (.reg 202)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h220, r202, hem, hp1]
    have hCe : CG + e < 2 ^ w := by omega
    set U := rmem0 (CG + e)
    have hU : st.rmem (CG + e) = U := hfr _ (fun i _ => by omega)
    have q1 := Run.rassign (w := w) (p := p) (ω := ω) (st := st) (r := 10)
      (e := .load (.bin .add (.reg 222) (.reg 220))) (v := U)
      (by simp [RExpr.eval, Expr.eval, BinOp.eval, r222, h220, hCe, hU])
    set s1 : State := { st with rregs := Function.update st.rregs 10 U }
    obtain ⟨s2, c2, q2, h15, hpos2, hmem2, hrm2, hreg2, hrr2, hc2⟩ :=
      mulP_run (p := p) (ω := ω) (U := U) hw hK s1 h36 (by simp [s1])
    have g202 : s2.regs 202 = m := by rw [hreg2 _ (by omega)]; exact r202
    have g222 : s2.regs 222 = CG := by rw [hreg2 _ (by omega)]; exact r222
    have g220 : s2.regs 220 = e := by rw [hreg2 _ (by omega)]; exact h220
    have hCm : CG + m < 2 ^ w := by omega
    have hCme : CG + m + e < 2 ^ w := by omega
    have q3 := run_rstore' (w := w) (p := p) (ω := ω) (st := s2)
      (a := .bin .add (.bin .add (.reg 222) (.reg 202)) (.reg 220)) (e := .reg 15)
      (x := CG + m + e) (v := (K : ℝ) * U)
      (by simp [Expr.eval, BinOp.eval, g202, g222, g220, hCm, hCme])
      (by simp [RExpr.eval, h15])
    set s3 : State := wrR s2 (CG + m + e) ((K : ℝ) * U)
    have he1 : e + 1 < 2 ^ w := by omega
    have q4 := Run.assign (w := w) (p := p) (ω := ω) (st := s3) (r := 220)
      (e := .bin .add (.reg 220) (.const 1)) (v := e + 1)
      (by simp [s3, Expr.eval, BinOp.eval, g220, he1, hp1])
    set s4 : State := { s3 with regs := Function.update s3.regs 220 (e + 1) }
    have hI1 : CellI m CG K regs0 mem0 rmem0 pos0 (e + 1) s4 := by
      refine ⟨?_, by simp [s4], fun r a b c => ?_, ?_, ?_, fun x hx => ?_, fun i hi => ?_⟩
      · simp only [wrR, s4, s3, Function.update_apply, show (36 : ℕ) ≠ 220 by omega, ↓reduceIte]
        rw [hreg2 _ (by omega)]; exact h36
      · simp only [wrR, s4, s3, Function.update_apply, c, ↓reduceIte]
        rw [hreg2 _ a]; exact hreg r a b c
      · simp only [wrR, s4, s3]; rw [hmem2]; exact hmem
      · simp only [wrR, s4, s3]; rw [hpos2]; exact hpos
      · obtain hxe := hx e (by omega)
        simp only [wrR, s4, s3, Function.update_of_ne hxe]
        rw [hrm2]; exact hfr x (fun i hi => hx i (by omega))
      · simp only [wrR, s4, s3]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · have hne : CG + m + i ≠ CG + m + e := by omega
          rw [Function.update_of_ne hne, hrm2]; exact hcell i hi
        · subst hi; simp [U]
    obtain ⟨st2, c5, q5, hI2, hc5⟩ := cell_loop hw h202 h222 hK hCG r (e + 1) s4 (by omega) hI1
    refine ⟨st2, _, Run.loop_iter hg one_ne_zero (q1.seq (q2.seq (q3.seq q4))) q5, hI2, ?_⟩
    simp only [Expr.size, RExpr.size]
    have : (r + 1) * (13 * K + 40) = r * (13 * K + 40) + (13 * K + 40) := by ring
    omega

/-- **The cell pass, run.** With `code 0 = mem ZT`, it writes `K · rmem (CG + e)` at
`CG + m + e` for `e < m`, where `K = D + 1 + (code 0 - 1) mod D`, and `0` at `CG + m + m`; real
memory below `CG + m` and above `CG + 2m` is unchanged, word memory and the stream position are
unchanged. -/
theorem cell_run (hw : 1 ≤ w) {ω : ℕ → Bool} {m D CG ZT : ℕ} (st : State) (hD : 1 ≤ D)
    (h202 : st.regs 202 = m) (h203 : st.regs 203 = ZT) (h206 : st.regs 206 = D)
    (h222 : st.regs 222 = CG) (hcw : st.mem ZT < 2 ^ w) (hDw : D + 1 + D < 2 ^ w)
    (hCG : CG + m + m < 2 ^ w) :
    ∃ st' c, Run w p cellProg st ω st' c ∧
      (∀ e, e < m → st'.rmem (CG + m + e) =
        ((D + 1 + (st.mem ZT - 1) % D : ℕ) : ℝ) * st.rmem (CG + e)) ∧
      st'.rmem (CG + (m + m)) = 0 ∧
      (∀ x, (x < CG + m ∨ CG + (m + m) < x) → st'.rmem x = st.rmem x) ∧
      st'.mem = st.mem ∧ st'.pos = st.pos ∧
      (∀ r, r ≠ 35 → r ≠ 36 → r ≠ 220 → st'.regs r = st.regs r) ∧
      c ≤ m * (13 * (D + 1 + D) + 40) + 40 := by
  have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  set K := D + 1 + (st.mem ZT - 1) % D with hKdef
  have hjD : (st.mem ZT - 1) % D < D := Nat.mod_lt _ (by omega)
  have hKw : K < 2 ^ w := by omega
  have hK2 : K ≤ D + 1 + D := by omega
  have hsub : st.mem ZT - 1 < 2 ^ w := by omega
  have hmod : (st.mem ZT - 1) % D < 2 ^ w := by omega
  have hD1 : D + 1 < 2 ^ w := by omega
  have hKw' : D + 1 + (st.mem ZT - 1) % D < 2 ^ w := by omega
  have q1 := Run.assign (w := w) (p := p) (ω := ω) (st := st) (r := 36) (e := kE) (v := K)
    (by simp [kE, Expr.eval, BinOp.eval, h203, h206, hsub, hmod, hD1, hKw', hp1, hKdef])
  set s1 : State := { st with regs := Function.update st.regs 36 K }
  have q2 := Run.assign (w := w) (p := p) (ω := ω) (st := s1) (r := 220) (e := .const 0)
    (v := 0) (by simp [Expr.eval])
  set s2 : State := { s1 with regs := Function.update s1.regs 220 0 }
  have hI : CellI m CG K st.regs st.mem st.rmem st.pos 0 s2 := by
    refine ⟨by simp [s2, s1], by simp [s2], fun r a b c => ?_, rfl, rfl, fun _ _ => rfl,
      fun i hi => absurd hi (by omega)⟩
    simp [s2, s1, b, c]
  obtain ⟨s3, c3, q3, ⟨-, -, hreg3, hmem3, hpos3, hfr3, hcell3⟩, hc3⟩ :=
    cell_loop (p := p) (ω := ω) hw h202 h222 hKw hCG m 0 s2 (by omega) hI
  have r202 : s3.regs 202 = m := (hreg3 202 (by omega) (by omega) (by omega)).trans h202
  have r222 : s3.regs 222 = CG := (hreg3 222 (by omega) (by omega) (by omega)).trans h222
  have hmmw : m + m < 2 ^ w := by omega
  have hCmm : CG + (m + m) < 2 ^ w := by omega
  have q4 := run_rstore' (w := w) (p := p) (ω := ω) (st := s3)
    (a := .bin .add (.reg 222) (.bin .add (.reg 202) (.reg 202))) (e := .zero)
    (x := CG + (m + m)) (v := 0) (by simp [Expr.eval, BinOp.eval, r202, r222, hmmw, hCmm])
    (by simp [RExpr.eval])
  refine ⟨_, _, q1.seq (q2.seq (q3.seq q4)), fun e he => ?_, by simp, fun x hx => ?_, hmem3,
    hpos3, fun r a b c => hreg3 r a b c, ?_⟩
  · have hne : CG + m + e ≠ CG + (m + m) := by omega
    simp only [Function.update_of_ne hne]
    exact hcell3 e he
  · have hne : x ≠ CG + (m + m) := by omega
    simp only [Function.update_of_ne hne]
    exact hfr3 x (fun i hi => by omega)
  · simp only [kE, Expr.size, RExpr.size]
    have : m * (13 * K + 40) ≤ m * (13 * (D + 1 + D) + 40) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end CellRun

/-! ## (5) The tables are the slot means' inputs -/

section Bridge

variable {m : ℕ} [Nonempty (Fin m)] {D E0 M : ℕ} {cap : Fin m → ℝ} {L : List ℝ} {z₀ : ℤ}
  {g₀ : ℕ} {cz : ℕ → ℕ} {cell : ℕ → ℝ}

lemma cap_slot (k : ℕ) (hk : k % m < m) :
    cap ⟨k % m, hk⟩ = cap (slotEdgeE (LevelStopE.eId (m := m)) k) := by
  congr 1; exact Fin.ext (LevelStopE.slotEdgeE_eId k).symm

/-- **The tables give the slot exponent and cell value.** With the code table of `merge2_run`
(`cz b = encZ (pSt b).1` for `b ≤ M`) and the cells of `cell_run` (`cell e = cap e`,
`cell (m + e) = K · cap e`, `cell (2m) = 0`), slot `k` in batch `≤ M` has `sxW k = sx k` and
`cell (aW k) = cv k`. -/
theorem tables_eq (hD : 1 ≤ D) (hcz : ∀ b, b ≤ M → cz b = encZ D E0 (pSt 1 D L z₀ g₀ b).1)
    (hz : ∀ b, b ≤ M → 0 ≤ (E0 : ℤ) + (pSt 1 D L z₀ g₀ b).1 / D)
    (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hc1 : ∀ e (he : e < m), cell e = cap ⟨e, he⟩)
    (hc2 : ∀ e (he : e < m), cell (m + e) = ((D + 1 + (cz 0 - 1) % D : ℕ) : ℝ) * cap ⟨e, he⟩)
    (hc3 : cell (m + m) = 0) (k : ℕ) (hk : k / m ≤ M) :
    sxW m D cz k = LevelTables7.sx m D E0 L z₀ g₀ k ∧
      cell (aW m cz k) = LevelTables7.cv m D cap L z₀ g₀ k := by
  have hm : 0 < m := Fin.pos_iff_nonempty.2 inferInstance
  have hkm : k % m < m := Nat.mod_lt _ hm
  have h0 : cz 0 = encZ D E0 z₀ := hcz 0 (by omega)
  have hpred : cz 0 - 1 = encZ D E0 (z₀ - 1) := by
    rw [h0, encZ_pred hD z₀ hE]
  by_cases hb : k / m = 0
  · refine ⟨?_, ?_⟩
    · simp only [sxW, LevelTables7.sx, hb, ↓reduceIte]
      rw [hpred, encZ_div hD]
    · simp only [aW, LevelTables7.cv, hb, ↓reduceIte]
      rw [hc2 _ hkm, hpred, encZ_mod hD, cap_slot (cap := cap) k hkm]
  · obtain ⟨j, hj⟩ : ∃ j, k / m = j + 1 :=
      ⟨k / m - 1, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hb)).symm⟩
    have hj1 : k / m - 1 = j := by rw [hj, Nat.add_sub_cancel]
    have e1 := hcz j (by omega)
    have e2 := hcz (j + 1) (by omega)
    have hs := code_succ (E0 := E0) (L := L) (z₀ := z₀) (g₀ := g₀) hD j (hz j (by omega))
    refine ⟨?_, ?_⟩
    · simp only [sxW, LevelTables7.sx, hb, ↓reduceIte, hj1]
      rw [e1, encZ_div hD]
    · simp only [aW, LevelTables7.cv, hb, ↓reduceIte, hj1]
      rw [hj, e1, e2, hs]
      by_cases hG : LevelTables7.isG D L (pSt 1 D L z₀ g₀ j)
      · simp only [hG, ↓reduceIte]
        rw [hc1 _ hkm, cap_slot (cap := cap) k hkm]
      · simp [hG, hc3]

/-- **The slot-mean writer on these tables.** If word memory holds the tables of `tab_run` and
real memory the cells (`cell a = rmem (CG + a)`), then `LevelInputs.meanW` writes exactly the
`hout` hypothesis of `LevelTables7.slotIn_means`. -/
theorem means_run {w : ℕ} {p : Program} (hw : 1 ≤ w) {ω : ℕ → Bool} {Ln OR SX CG Y Smax : ℕ}
    (st : State) (hD : 1 ≤ D)
    (hcz : ∀ b, b ≤ M → cz b = encZ D E0 (pSt 1 D L z₀ g₀ b).1)
    (hz : ∀ b, b ≤ M → 0 ≤ (E0 : ℤ) + (pSt 1 D L z₀ g₀ b).1 / D)
    (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D) (hLM : ∀ i, i < Ln → i / m ≤ M)
    (htab : ∀ i, i < Ln → st.mem (SX + i) = sxW m D cz i ∧ st.mem (OR + i) = aW m cz i)
    (hc1 : ∀ e (he : e < m), st.rmem (CG + e) = cap ⟨e, he⟩)
    (hc2 : ∀ e (he : e < m),
      st.rmem (CG + (m + e)) = ((D + 1 + (cz 0 - 1) % D : ℕ) : ℝ) * cap ⟨e, he⟩)
    (hc3 : st.rmem (CG + (m + m)) = 0)
    (hS : Smax < 2 ^ w) (hSm : ∀ i, i < Ln → sxW m D cz i ≤ Smax) (hCY : CG + m + m < Y)
    (hY : Y + (Ln + Ln) + 1 < 2 ^ w) (hOR : OR + Ln < 2 ^ w) (hSX : SX + Ln < 2 ^ w)
    (h60 : st.regs 60 = 0) (h61 : st.regs 61 = Ln) (h62 : st.regs 62 = OR)
    (h63 : st.regs 63 = SX) (h64 : st.regs 64 = CG) (h65 : st.regs 65 = Y)
    (h21 : st.rregs 21 = LevelTables7.dv D E0) :
    ∃ st' c, Run w p LevelInputs.meanW st ω st' c ∧
      (∀ i, i < Ln → st'.rmem (Y + (i + i)) =
          2 ^ LevelTables7.sx m D E0 L z₀ g₀ i * LevelTables7.cv m D cap L z₀ g₀ i ∧
        st'.rmem (Y + (i + i) + 1) = LevelTables7.dv D E0) ∧
      st'.mem = st.mem ∧ st'.pos = st.pos ∧ c ≤ (13 * Smax + 80) * Ln + 10 := by
  have hm : 0 < m := Fin.pos_iff_nonempty.2 inferInstance
  set s : ℕ → ℕ := fun i => if i < Ln then sxW m D cz i else 0 with hsdef
  have hs : ∀ i, s i ≤ Smax := fun i => by
    simp only [hsdef]; split_ifs with h
    · exact hSm i h
    · exact Nat.zero_le _
  have haw : ∀ i, aW m cz i ≤ m + m := fun i => by
    have := Nat.mod_lt i hm
    unfold aW; split_ifs <;> omega
  obtain ⟨st', c, q, hout, -, hmem, hpos, hc⟩ :=
    LevelInputs.mean_run (p := p) (ω := ω) (L := Ln) (OR := OR) (SX := SX) (CG := CG) (Y := Y)
      (a := aW m cz) (s := s) (cap := fun i => st.rmem (CG + aW m cz i))
      (d := LevelTables7.dv D E0) hw hS hs (fun i _ => by have := haw i; omega) hY hOR hSX
      Ln 0 st (by omega) h60 h61 h62 h63 h64 h65 h21
      (fun i _ hi => ⟨(htab i hi).2, by simp [hsdef, hi, (htab i hi).1], rfl⟩)
  refine ⟨st', c, q, fun i hi => ?_, hmem, hpos, hc⟩
  obtain ⟨o1, o2⟩ := hout i (Nat.zero_le _) hi
  obtain ⟨t1, t2⟩ := tables_eq (cell := fun a => st.rmem (CG + a)) (cap := cap) (L := L)
    (g₀ := g₀) hD hcz hz hE hc1 hc2 hc3 i (hLM i hi)
  refine ⟨?_, o2⟩
  rw [o1, ← t1, ← t2]
  simp [hsdef, hi]

end Bridge

end

end ExactMinCut.Section10.LevelTables8

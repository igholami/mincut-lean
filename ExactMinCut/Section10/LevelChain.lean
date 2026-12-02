import Mathlib
import ExactMinCut.Section10.LevelTables8
import ExactMinCut.Section09.ProcessProgram

/-!
# The level table chain, part 1: the slot-mean stage as one program

`meansStage` composes three verified passes of the level's table chain into one program:

1. register load, then the table pass `LevelTables8.tabProg` (exponents `sxW` at `SX + i`, cell
   offsets `aW` at `OR + i`, from the grid-code table at `ZT`);
2. register load, then the cell pass `LevelTables8.cellProg` (batch-`0` cells `K · cap e` at
   `CG + m + e`, zero cell at `CG + 2m`);
3. register load, `dv` loaded from real memory (`rassign 21 (load DVA)`), then the slot-mean writer
   `LevelInputs.meanW`.

**Main result.** `meansStage_run`: from a state holding the grid-code table of
`LevelTables8.merge2_run` (`cz b = encZ (pSt b).1` for `b ≤ M`) at `ZT`, the capacities at `CG`
and `dv` at `DVA`, the stage halts for every bit stream with real memory at `Y` holding exactly the
slot means' numerators `2^{sx k}·cv k` and denominators `dv`. This is verbatim the `hout`
hypothesis of `LevelTables7.slotIn_means`, which then gives `SlotIn`'s mean fields for
`lumpSL idL`.

`setL_run` is the exact-state version of `ProcessProgram.setL_triple`.

**Not covered here.** The earlier passes of the chain (priorities, tree times, sort, tie groups,
group-end store, merge, tree tables) are not composed with this stage in this file.
-/

namespace ExactMinCut.Section10.LevelChain

open ExactMinCut.Model ExactMinCut.Section09 ExactMinCut.Section09.CountSamplerProgram
open ExactMinCut.Section10.LevelTables8 ExactMinCut.Section10.LevelMerge
open ExactMinCut.Section10.LevelMerge2 (encZ)
open ExactMinCut.Section09.ProcessProgram (setL setRegs)

noncomputable section

variable {w : ℕ} {p : Program}

/-! ## Register loads, exactly -/

lemma setL_run {ω : ℕ → Bool} :
    ∀ (l : List (ℕ × ℕ)) (st : State), (∀ x ∈ l, x.2 < 2 ^ w) →
      Run w p (setL l) st ω { st with regs := setRegs st.regs l } (3 * l.length + 1)
  | [], st, _ => ⟨1, by simp [setL, setRegs, exec]⟩
  | (r, c) :: l, st, hl => by
    have hc : c < 2 ^ w := hl (r, c) (by simp)
    have h1 := Run.assign (w := w) (p := p) (ω := ω) (st := st) (r := r) (e := .const c) (v := c)
      (by simp [Expr.eval, hc])
    have h2 := setL_run (ω := ω) l { st with regs := Function.update st.regs r c }
      (fun x hx => hl x (by simp [hx]))
    have h3 := h1.seq h2
    have hcost : (Expr.const c).size + 1 + (3 * l.length + 1) + 1 =
        3 * ((r, c) :: l).length + 1 := by
      simp [Expr.size]; ring
    rw [hcost] at h3
    exact h3

/-! ## The slot-mean stage -/

/-- Registers of the table pass. -/
def tabRegs (Ln m ZT SX OR D : ℕ) : List (ℕ × ℕ) :=
  [(200, 0), (201, Ln), (202, m), (203, ZT), (204, SX), (205, OR), (206, D)]

/-- Registers of `meanW`. -/
def meanRegs (Ln OR SX CG Y : ℕ) : List (ℕ × ℕ) :=
  [(60, 0), (61, Ln), (62, OR), (63, SX), (64, CG), (65, Y)]

/-- **The slot-mean stage.** -/
def meansStage (Ln m ZT SX OR D CG Y DVA : ℕ) : Stmt :=
  .seq (setL (tabRegs Ln m ZT SX OR D))
    (.seq tabProg
      (.seq (setL [(222, CG)])
        (.seq cellProg
          (.seq (setL (meanRegs Ln OR SX CG Y))
            (.seq (.rassign 21 (.load (.const DVA))) LevelInputs.meanW)))))

section Stage

variable {m : ℕ} [Nonempty (Fin m)] {D E0 M : ℕ} {cap : Fin m → ℝ} {L : List ℝ} {z₀ : ℤ}
  {g₀ : ℕ} {cz : ℕ → ℕ}

/-- **The slot-mean stage writes the slot means.** For every bit stream, from a state with the
grid-code table at `ZT`, capacities at `CG`, and `dv` at `DVA`, `meansStage` halts with the
numerators `2^{sx k}·cv k` at `Y + 2k` and the denominator `dv` at `Y + 2k + 1` for every slot
`k < Ln` — the `hout` hypothesis of `LevelTables7.slotIn_means`. -/
theorem meansStage_run (hw : 1 ≤ w) {ω : ℕ → Bool} {Ln ZT SX OR CG Y DVA NB Smax : ℕ}
    (st : State) (hD : 1 ≤ D)
    -- the grid-code table (from `merge2_run`)
    (hcz : ∀ b, b ≤ M → cz b = encZ D E0 (pSt 1 D L z₀ g₀ b).1)
    (hz : ∀ b, b ≤ M → 0 ≤ (E0 : ℤ) + (pSt 1 D L z₀ g₀ b).1 / D)
    (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D) (hLM : ∀ i, i < Ln → i / m ≤ M)
    (hmemZ : ∀ b, b < NB → st.mem (ZT + b) = cz b) (hczw : ∀ b, b < NB → cz b + 1 < 2 ^ w)
    (hNB : ∀ k, k < Ln → k / m < NB) (hNB0 : 0 < NB)
    -- capacities and `dv`
    (hcap : ∀ e (he : e < m), st.rmem (CG + e) = cap ⟨e, he⟩)
    (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (hDVA : DVA < CG + m ∨ CG + (m + m) < DVA) (hDVAw : DVA < 2 ^ w)
    -- layout and word bounds
    (hZS : ZT + NB ≤ SX) (hSO : SX + Ln ≤ OR) (hOR : OR + Ln < 2 ^ w) (hmm : m + m < 2 ^ w)
    (hLnw : Ln < 2 ^ w) (hZTw : ZT < 2 ^ w) (hSXw : SX < 2 ^ w) (hDw : D + 1 + D < 2 ^ w)
    (hCG : CG + m + m < 2 ^ w) (hCY : CG + m + m < Y) (hY : Y + (Ln + Ln) + 1 < 2 ^ w)
    (hS : Smax < 2 ^ w) (hSm : ∀ i, i < Ln → sxW m D cz i ≤ Smax) :
    ∃ st' c, Run w p (meansStage Ln m ZT SX OR D CG Y DVA) st ω st' c ∧
      (∀ i, i < Ln → st'.rmem (Y + (i + i)) =
          2 ^ LevelTables7.sx m D E0 L z₀ g₀ i * LevelTables7.cv m D cap L z₀ g₀ i ∧
        st'.rmem (Y + (i + i) + 1) = LevelTables7.dv D E0) ∧
      st'.pos = st.pos := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (fun h => by
    subst h; exact (not_isEmpty_of_nonempty (Fin 0)) inferInstance)
  have hp1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hOw : OR < 2 ^ w := by omega
  have hmw : m < 2 ^ w := by omega
  have hDw' : D < 2 ^ w := by omega
  have hCGw : CG < 2 ^ w := by omega
  have hYw : Y < 2 ^ w := by omega
  -- stage 1: registers of the table pass
  have q1 := setL_run (w := w) (p := p) (ω := ω) (tabRegs Ln m ZT SX OR D) st
    (by intro x hx; simp only [tabRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s1 : State := { st with regs := setRegs st.regs (tabRegs Ln m ZT SX OR D) } with hs1
  have hR1 : TabR Ln m ZT SX OR D s1 := by
    simp [TabR, hs1, setRegs, tabRegs, Function.update]
  have h200 : s1.regs 200 = 0 := by simp [hs1, setRegs, tabRegs, Function.update]
  -- stage 2: the table pass
  obtain ⟨s2, c2, q2, htab, hfr2, hrm2, hpos2, hR2, -⟩ :=
    tab_run (p := p) (ω := ω) hw (cz := cz) s1 hR1 h200 hm1 hNB hZS hSO hOR hmm
      (fun b hb => hmemZ b hb) hczw
  -- stage 3: register 222
  have q3 := setL_run (w := w) (p := p) (ω := ω) [(222, CG)] s2 (by simpa using hCGw)
  set s3 : State := { s2 with regs := setRegs s2.regs [(222, CG)] } with hs3
  obtain ⟨r201, r202, r203, r204, r205, r206⟩ := hR2
  have e202 : s3.regs 202 = m := by simp [hs3, setRegs, Function.update, r202]
  have e203 : s3.regs 203 = ZT := by simp [hs3, setRegs, Function.update, r203]
  have e206 : s3.regs 206 = D := by simp [hs3, setRegs, Function.update, r206]
  have e222 : s3.regs 222 = CG := by simp [hs3, setRegs, Function.update]
  -- the code at `ZT` survives the table pass
  have hZT2 : s2.mem ZT = cz 0 := by
    rw [hfr2 ZT (fun i hi => ⟨by omega, by omega⟩)]
    simpa using hmemZ 0 hNB0
  have hcw : s3.mem ZT < 2 ^ w := by
    have := hczw 0 hNB0
    simp only [hs3]; rw [hZT2]; omega
  -- stage 4: the cell pass
  obtain ⟨s4, c4, q4, hcell, hzero, hfr4, hmem4, hpos4, -, -⟩ :=
    cell_run (p := p) (ω := ω) hw s3 hD e202 e203 e206 e222 hcw hDw hCG
  -- stage 5: registers of `meanW`
  have q5 := setL_run (w := w) (p := p) (ω := ω) (meanRegs Ln OR SX CG Y) s4
    (by intro x hx; simp only [meanRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s5 : State := { s4 with regs := setRegs s4.regs (meanRegs Ln OR SX CG Y) } with hs5
  -- stage 6: `dv` into real register 21
  have hdv4 : s4.rmem DVA = LevelTables7.dv D E0 := by
    rw [hfr4 DVA (by omega)]
    simp only [hs3]; rw [hrm2]; simpa [hs1] using hdv
  have q6 := Run.rassign (w := w) (p := p) (ω := ω) (st := s5) (r := 21)
    (e := .load (.const DVA)) (v := LevelTables7.dv D E0)
    (by simp [RExpr.eval, Expr.eval, hDVAw, hs5, hdv4])
  set s6 : State := { s5 with rregs := Function.update s5.rregs 21 (LevelTables7.dv D E0) }
    with hs6
  -- stage 7: `meanW`
  have hcz0 : (s3.mem ZT) = cz 0 := by simp only [hs3]; exact hZT2
  obtain ⟨s7, c7, q7, hout, -, hpos7, -⟩ :=
    means_run (p := p) (ω := ω) (Ln := Ln) (OR := OR) (SX := SX) (CG := CG) (Y := Y)
      (M := M) (L := L) (z₀ := z₀) (g₀ := g₀) (cap := cap) (E0 := E0) (Smax := Smax)
      hw s6 hD hcz hz hE hLM
      (fun i hi => by
        have h := htab i hi
        simp only [hs6, hs5, hmem4, hs3]; exact h)
      (fun e he => by
        simp only [hs6, hs5]
        rw [hfr4 (CG + e) (by omega)]
        simp only [hs3]; rw [hrm2]; simpa [hs1] using hcap e he)
      (fun e he => by
        simp only [hs6, hs5]
        have := hcell e he
        rw [show CG + (m + e) = CG + m + e by omega, this, hcz0]
        congr 1
        simp only [hs3]; rw [hrm2]; simpa [hs1] using hcap e he)
      (by simp only [hs6, hs5]; exact hzero)
      hS hSm hCY hY hOR (by omega)
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6, hs5, setRegs, meanRegs, Function.update])
      (by simp [hs6])
  refine ⟨s7, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7))))), hout, ?_⟩
  rw [hpos7]; simp only [hs6, hs5]; rw [hpos4]; simp only [hs3]; rw [hpos2]

end Stage

end

end ExactMinCut.Section10.LevelChain

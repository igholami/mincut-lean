import Mathlib
import ExactMinCut.Section10.LevelChain3
import ExactMinCut.Section10.LevelStopE4

/-!
# The level table chain, part 4: from the bit stream to `levelStop`'s inputs

`chainL` extends `LevelChain3.chain` to the form the level program consumes:

1. **Priorities from the stream.** It starts with the register load and `LevelInputs.priProg`, so
   the priorities `R f = l[f]` are the list `l` that the reader `priR m` reads from the stream.
   `priR_le` bounds each priority by the number `n` of bits read. This replaces `chain_run`'s
   hypothesis `∀ f, R f ≤ Rmax` with `n + 1 < 2^w`, which holds off the overflow event
   (`good_of_not_bad`). `chainL_priLaw` restates the law: `priLaw m` up to the overflow event
   (probability `≤ 2m/N`), and `priLaw m` is the faithful `priorityLaw`.
2. **No `g₀` input.** The level assumes every tree time is above the start time
   (`hτ : ∀ f ∈ Tr, t < τ f`, a hypothesis of `levelStopE_outMap_faithful`), so the merge's
   initial group pointer is `0`. `chainL` writes `0` at `PA` and `midC` reads the pointer there.
   `PInv L 0 t₀` follows from the group-time membership `memL`.
3. **`levelStop` input form.** The last stage sets registers `15–19` (`SlotIn`, register
   `15 = 0`). `lumpSL_relabel` proves that the lumped schedule is equivariant under relabelling:
   `relabelS σ⁻¹ (lumpSL (lstr σ lst) (Γ ∘ σ) (Tr.map σ⁻¹) (τ ∘ σ) (cap ∘ σ) t) =
   lumpSL lst Γ Tr τ cap t`. With it, `chainL_run` states `TabInE` and the mean hypothesis `hm`
   for exactly the schedule `relabelS σ⁻¹ S'` of `DepthConcrete2.levelStopE_outMap_faithful`
   (`e = eId`, `σ = sigmaOf eId`, `lst = idL`, `Γ = gridSet 1 D`).
4. **Cost.** `frontB_runC`, `midC_runC`, `tablesK_runC` and `meansStage_frameC` are the stage
   theorems of `LevelChain3` with the same proofs plus cost bounds. `chainL_run` bounds the total
   cost polynomially in `n, m, M, Ln, D, K, E0` and the largest grid exponent.
   `means_runF` is `LevelTables8.means_run` plus a frame for real memory below `Y`, which keeps
   the real `1` that `SlotIn` reads.

## Not done

* The slot count `Ln` and the merge length `M` are parameters, constrained by
  `i < Ln → i / m ≤ M`. They are not identified with the `L = m + M·m`,
  `M = jx …` of `levelStopE_outMap_faithful`.
* The level constants (`z₀`, `D`, `E0`, `K`) are program parameters. The real `1` and `dv` are
  inputs in real memory. The tree flags are an input; they come from the inner recursive call.
* The law statement is about the priorities only, not a law of the whole chain's output.
-/

namespace ExactMinCut.Section10.LevelChain4

open ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section09.CountSamplerProgram
open ExactMinCut.Section09.ProcessProgram (setL setRegs)
open ExactMinCut.Section10.LevelChain2 ExactMinCut.Section10.LevelChain3
open ExactMinCut.Section10.LevelTables (tauProg tau_run)
open ExactMinCut.Section10.LevelTables2 (sortProg sortProg_sorted rank bef rank_surj rank_inj)
open ExactMinCut.Section10.LevelTables3 (tieProg tie_groups gc bnd InW gc_zero gc_mono gc_le)
open ExactMinCut.Section10.LevelTables6 (cntG ge_table)

noncomputable section

/-! ## `LevelTables8.means_run` with its real-memory frame below `Y` -/

section MeansF

open ExactMinCut.Section09 ExactMinCut.Section09.CompSched ExactMinCut.Section10.LevelTables8
open ExactMinCut.Section10.LevelMerge (pSt)
open ExactMinCut.Section10.LevelMerge2 (encZ)

variable {m : ℕ} [Nonempty (Fin m)] {D E0 M : ℕ} {cap : Fin m → ℝ} {L : List ℝ} {z₀ : ℤ}
  {g₀ : ℕ} {cz : ℕ → ℕ}

/-- `LevelTables8.means_run`, also stating that real memory below `Y` is unchanged. -/
theorem means_runF {w : ℕ} {p : Program} (hw : 1 ≤ w) {ω : ℕ → Bool} {Ln OR SX CG Y Smax : ℕ}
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
      (∀ x, x < Y → st'.rmem x = st.rmem x) ∧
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
  obtain ⟨st', c, q, hout, hfrY, hmem, hpos, hc⟩ :=
    LevelInputs.mean_run (p := p) (ω := ω) (L := Ln) (OR := OR) (SX := SX) (CG := CG) (Y := Y)
      (a := aW m cz) (s := s) (cap := fun i => st.rmem (CG + aW m cz i))
      (d := LevelTables7.dv D E0) hw hS hs (fun i _ => by have := haw i; omega) hY hOR hSX
      Ln 0 st (by omega) h60 h61 h62 h63 h64 h65 h21
      (fun i _ hi => ⟨(htab i hi).2, by simp [hsdef, hi, (htab i hi).1], rfl⟩)
  refine ⟨st', c, q, fun i hi => ?_,
    fun x hx => hfrY x (fun i _ _ => ⟨by omega, by omega⟩), hmem, hpos, hc⟩
  obtain ⟨o1, o2⟩ := hout i (Nat.zero_le _) hi
  obtain ⟨t1, t2⟩ := tables_eq (cell := fun a => st.rmem (CG + a)) (cap := cap) (L := L)
    (g₀ := g₀) hD hcz hz hE hc1 hc2 hc3 i (hLM i hi)
  refine ⟨?_, o2⟩
  rw [o1, ← t1, ← t2]
  simp [hsdef, hi]

end MeansF

/-! ## The stages with cost bounds

These restate `LevelChain3.frontB_run`, `midC_run`, `tablesK_run`, `meansStage_frame` with the
same proofs, additionally bounding the cost. -/

section FrontBC

variable {w : ℕ} {p : Program}

/-- `frontB_run` with a cost bound. -/
theorem frontB_runC (hw : 2 ≤ w) {ω : ℕ → Bool} {m FB CB PB B RB Rmax : ℕ}
    {fl R : ℕ → ℕ} {c : ℕ → ℝ} (st : State)
    (hRm : Rmax < 2 ^ w) (hR : ∀ f, R f ≤ Rmax)
    (hFB : FB + m ≤ B) (hPB : PB + m ≤ B) (hCB : CB + m ≤ RB)
    (hBw : B + 4 * m + 5 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hin : ∀ f, f < m → st.mem (FB + f) = fl f ∧ st.mem (PB + f) = R f ∧
      st.rmem (CB + f) = c f)
    (hc : ∀ f, f < m → fl f ≠ 0 → 0 < c f) :
    ∃ st' cst, Run w p (frontB m FB CB PB B RB) st ω st' cst ∧
      (∀ r, r < kT fl m → st'.mem (B + m + r) = edT fl R c m r) ∧
      (∀ f, f < m → fl f ≠ 0 → st'.rmem (RB + f) = 2 ^ R f * c f) ∧
      st'.mem (B + 4 * m + 3) = kT fl m ∧
      st'.mem (B + 4 * m + 4) = gc (dsT fl R c m) (kT fl m) ∧
      (∀ i, i < kT fl m → bnd (dsT fl R c m) i →
        st'.mem (B + 3 * m + 1 + gc (dsT fl R c m) (i + 1)) = i) ∧
      (∀ h, h ≤ gc (dsT fl R c m) (kT fl m) →
        st'.mem (B + 3 * m + 1 + h + 1) = cntG (dsT fl R c m) (kT fl m) h) ∧
      (∀ a, (a < B ∨ B + 4 * m + 5 ≤ a) → st'.mem a = st.mem a) ∧
      (∀ a, (a < RB ∨ RB + 2 * m ≤ a) → st'.rmem a = st.rmem a) ∧
      st'.pos = st.pos ∧
      cst ≤ (13 * Rmax + 60) * m + (45 * m + 30) * m + 130 * m + 400 := by
  have hw1 : 1 ≤ w := by omega
  have h1 := pow_pos_one hw1
  have hk : kT fl m ≤ m := length_trs_le fl m
  set k := kT fl m with hkdef
  set ds := dsT fl R c m with hdsdef
  -- 1. tau registers
  have q1 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (tauRegs m FB CB PB RB) st (by
      intro x hx; simp only [tauRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s1 : State := { st with regs := setRegs st.regs (tauRegs m FB CB PB RB) } with hs1
  -- 2. tau
  obtain ⟨s2, c2, q2, hTDout, hTDfr, hm2, hp2, hc2⟩ :=
    tau_run (p := p) (ω := ω) (m := m) (FB := FB) (CB := CB) (PB := PB) (TD := RB) (fl := fl) (R := R) (c := c) hw1 hRm hR (by omega) (by omega)
      (by omega) (by omega) (fun f f' hf hf' => by omega) m 0 s1
      (by omega) (by simp [s1, tauRegs, setRegs]) (by simp [s1, tauRegs, setRegs])
      (by simp [s1, tauRegs, setRegs]) (by simp [s1, tauRegs, setRegs])
      (by simp [s1, tauRegs, setRegs]) (by simp [s1, tauRegs, setRegs])
      (fun f _ hf => by simpa [s1] using hin f hf)
  set dd : ℕ → ℝ := fun f => if fl f = 0 then s1.rmem (RB + f) else 2 ^ R f * c f with hdd
  -- 3. gather registers
  have q3 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (gatherRegs m FB RB B (RB + m)) s2 (by
      intro x hx; simp only [gatherRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s3 : State := { s2 with regs := setRegs s2.regs (gatherRegs m FB RB B (RB + m)) } with hs3
  -- 4. gather
  obtain ⟨s4, c4, q4, h116, hidx, hrmD, hsorted, hmemb, hm4, hrm4, -, hp4, hc4⟩ :=
    gather_sortInput (p := p) (ω := ω) (m := m) (TF := FB) (TD := RB) (IA := B) (DA := RB + m) (fl := fl) (dd := dd) hw1 (by omega) (by omega) (by omega)
      (by omega) (fun x f hx hf => by omega) (fun x f hx hf => by omega) s3
      (by simp [s3, gatherRegs, setRegs]) (by simp [s3, gatherRegs, setRegs])
      (by simp [s3, gatherRegs, setRegs]) (by simp [s3, gatherRegs, setRegs])
      (by simp [s3, gatherRegs, setRegs]) (by simp [s3, gatherRegs, setRegs])
      (by simp [s3, gatherRegs, setRegs])
      (fun f hf => by simp only [s3]; rw [hm2]; simpa [s1] using (hin f hf).1)
      (fun f hf => by simp only [s3]; rw [hTDout f (Nat.zero_le _) hf])
  have h116k : s4.regs 116 = k := h116
  have hdx : ∀ x, x < k → s4.rmem (RB + m + x) = dTree fl R c m x := by
    intro x hx
    rw [hrmD x hx]
    have hmem : (trs fl m).getD x 0 ∈ trs fl m := by
      rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
    have hne : fl ((trs fl m).getD x 0) ≠ 0 := (mem_trs.1 hmem).2
    simp only [hdd, dTree, hne, ↓reduceIte]
  have hTDf : ∀ f, f < m → fl f ≠ 0 → s4.rmem (RB + f) = 2 ^ R f * c f := by
    intro f hf hne
    rw [hrm4 _ (fun x hx => by omega)]; simp only [s3]
    rw [hTDout f (Nat.zero_le _) hf]; simp [hne]
  -- 5. store `k`
  have eKA : B + 4 * m + 3 < 2 ^ w := by omega
  have q5 := Run.store (w := w) (p := p) (ω := ω) (st := s4) (a := .const (B + 4 * m + 3))
    (e := .reg 116) (x := B + 4 * m + 3) (v := k) (by simp [Expr.eval, eKA])
    (by simp [Expr.eval, h116k])
  set s5 : State := { s4 with mem := Function.update s4.mem (B + 4 * m + 3) k,
                                touched := s4.touch (B + 4 * m + 3) } with hs5
  -- 6. sort registers
  have q6 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (sortRegs (RB + m) B (B + m)) s5 (by
      intro x hx; simp only [sortRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s6 : State := { s5 with regs := setRegs s5.regs (sortRegs (RB + m) B (B + m)) } with hs6
  have h116' : s6.regs 116 = k := by
    simp [s6, s5, sortRegs, setRegs, Function.update_of_ne, h116k]
  -- 7. k := r116
  set s7 : State := { s6 with regs := Function.update s6.regs 91 k } with hs7
  have q7 : Run w p (.assign 91 (.reg 116)) s6 ω s7 2 := by
    have := Run.assign (w := w) (p := p) (r := 91) (ω := ω) (st := s6) (e := .reg 116)
      (v := k) (by simp [Expr.eval, h116'])
    simpa [Expr.size] using this
  -- 8. sort
  obtain ⟨s8, c8, q8, hsort, -, hmfr, hrm8, hp8, hc8⟩ :=
    sortProg_sorted (p := p) (ω := ω) (d := dTree fl R c m) (idf := fun x => (trs fl m).getD x 0)
      (k := k) (DA := RB + m) (IA := B) (OA := B + m) hw (by omega) (by omega) (by omega)
      (by omega) (fun x r hx hr => by omega) s7
      (by simp [s7, s6, sortRegs, setRegs]) (by simp [s7])
      (by simp [s7, s6, sortRegs, setRegs]) (by simp [s7, s6, sortRegs, setRegs])
      (by simp [s7, s6, sortRegs, setRegs])
      (fun x hx => by simp only [s7, s6, s5]; exact hdx x hx)
      (fun x hx => by
        simp only [s7, s6, s5]
        rw [Function.update_of_ne (by omega)]; exact hidx x hx)
  have hOA8 : ∀ r, r < k → s8.mem (B + m + r) = edT fl R c m r := by
    intro r hr
    obtain ⟨x, hx, hrank, hmem⟩ := hsort r hr
    have hsp := posR_spec (d := dTree fl R c m) hr
    have hxe : x = posT fl R c m r := rank_inj hx hsp.1 (hrank.trans hsp.2.symm)
    rw [hmem, hxe]; rfl
  have hpos_lt : ∀ r, r < k → posT fl R c m r < k := fun r hr =>
    (posR_spec (d := dTree fl R c m) hr).1
  have hed_lt : ∀ r, r < k → edT fl R c m r < m := fun r hr => getD_trs_lt (hpos_lt r hr)
  have hed_tr : ∀ r, r < k → fl (edT fl R c m r) ≠ 0 := by
    intro r hr
    have hx := hpos_lt r hr
    have hmem : (trs fl m).getD (posT fl R c m r) 0 ∈ trs fl m := by
      rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
    exact (mem_trs.1 hmem).2
  have hds_eq : ∀ r, r < k → 2 ^ R (edT fl R c m r) * c (edT fl R c m r) = ds r := by
    intro r _; rfl
  have hKA8 : s8.mem (B + 4 * m + 3) = k := by
    rw [hmfr _ (fun r hr => by omega)]; simp [s7, s6, s5]
  have hrm8' : s8.rmem = s4.rmem := by rw [hrm8]
  -- 9. tie registers
  have q9 := LevelChain.setL_run (w := w) (p := p) (ω := ω)
    (tieRegs (B + m) RB (B + 2 * m + 1) (B + 3 * m + 1)) s8 (by
      intro x hx; simp only [tieRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  set s9 : State := { s8 with regs := setRegs s8.regs (tieRegs (B + m) RB (B + 2 * m + 1) (B + 3 * m + 1)) } with hs9
  -- 10. k into register 141
  set s10 : State := { s9 with regs := Function.update s9.regs 141 k } with hs10
  have q10 : Run w p (.assign 141 (.load (.const (B + 4 * m + 3)))) s9 ω s10 3 := by
    have := Run.assign (w := w) (p := p) (r := 141) (ω := ω) (st := s9)
      (e := .load (.const (B + 4 * m + 3))) (v := k)
      (by simp [Expr.eval, eKA, s9, hKA8])
    simpa [Expr.size] using this
  -- 11. tie groups
  obtain ⟨s11, c11, q11, hGA, hSt, hfr11, hrm11, hp11, hc11⟩ :=
    tie_groups (p := p) (ω := ω) (ds := ds) (k := k) (OA := B + m) (TD := RB)
      (GA := B + 2 * m + 1) (SA := B + 3 * m + 1) hw (by omega) (by omega) (by omega) s10
      (by simp [s10, s9, tieRegs, setRegs]) (by simp [s10])
      (by simp [s10, s9, tieRegs, setRegs]) (by simp [s10, s9, tieRegs, setRegs])
      (by simp [s10, s9, tieRegs, setRegs]) (by simp [s10, s9, tieRegs, setRegs])
      (by simp [s10, s9, tieRegs, setRegs])
      (fun r hr => by
        simp only [s10, s9]; rw [hOA8 r hr]; have := hed_lt r hr; omega)
      (fun r hr => by
        simp only [s10, s9]; rw [hOA8 r hr, hrm8', hTDf _ (hed_lt r hr) (hed_tr r hr)]; exact hds_eq r hr)
  have hKA11 : s11.mem (B + 4 * m + 3) = k := by
    rw [hfr11 _ (by simp only [InW]; omega)]; simp only [s10, s9]; exact hKA8
  have hOA11 : ∀ r, r < k → s11.mem (B + m + r) = edT fl R c m r := by
    intro r hr
    rw [hfr11 _ (by simp only [InW]; omega)]; simp only [s10, s9]; exact hOA8 r hr
  -- 12. the zero cell
  have eGZ : B + 2 * m < 2 ^ w := by omega
  have q12 := Run.store (w := w) (p := p) (ω := ω) (st := s11) (a := .const (B + 2 * m))
    (e := .const 0) (x := B + 2 * m) (v := 0) (by simp [Expr.eval, eGZ])
    (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
  set s12 : State := { s11 with mem := Function.update s11.mem (B + 2 * m) 0,
                                touched := s11.touch (B + 2 * m) } with hs12
  -- 13. the group count `G`
  set G := gc ds k with hG
  have hGk : G ≤ k := gc_le k
  have hGv : s12.mem (B + 2 * m + k) = G := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; simp [s12, hG, h0, gc_zero]
    · have e : B + 2 * m + k = B + 2 * m + 1 + (k - 1) := by omega
      simp only [s12]
      rw [Function.update_of_ne (by omega), e, hGA (k - 1) (by omega),
        show k - 1 + 1 = k by omega]
  have eGC : B + 4 * m + 4 < 2 ^ w := by omega
  have q13 := Run.store (w := w) (p := p) (ω := ω) (st := s12) (a := .const (B + 4 * m + 4))
    (e := .load (.bin .add (.const (B + 2 * m)) (.load (.const (B + 4 * m + 3)))))
    (x := B + 4 * m + 4) (v := G) (by simp [Expr.eval, eGC])
    (by
      have hk12 : s12.mem (B + 4 * m + 3) = k := by
        simp only [s12]; rw [Function.update_of_ne (by omega)]; exact hKA11
      simp [Expr.eval, BinOp.eval, eKA, eGZ, hk12, show B + 2 * m + k < 2 ^ w by omega, hGv])
  set s13 : State := { s12 with mem := Function.update s12.mem (B + 4 * m + 4) G,
                                touched := s12.touch (B + 4 * m + 4) } with hs13
  -- 14. the group-end store `SA + G + 1 := k`
  have hk13 : s13.mem (B + 4 * m + 3) = k := by
    simp only [s13, s12]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hKA11
  have hG13 : s13.mem (B + 4 * m + 4) = G := by simp [s13]
  have q14 := Run.store (w := w) (p := p) (ω := ω) (st := s13)
    (a := .bin .add (.const (B + 3 * m + 2)) (.load (.const (B + 4 * m + 4))))
    (e := .load (.const (B + 4 * m + 3))) (x := B + 3 * m + 2 + G) (v := k)
    (by simp [Expr.eval, BinOp.eval, eGC, hG13, show B + 3 * m + 2 < 2 ^ w by omega,
          show B + 3 * m + 2 + G < 2 ^ w by omega])
    (by simp [Expr.eval, eKA, hk13])
  set s14 : State := { s13 with mem := Function.update s13.mem (B + 3 * m + 2 + G) k,
                                touched := s13.touch (B + 3 * m + 2 + G) } with hs14
  -- the final memory, region by region
  have m14 : ∀ a, a ≠ B + 3 * m + 2 + G → a ≠ B + 4 * m + 4 → a ≠ B + 2 * m →
      s14.mem a = s11.mem a := by
    intro a h1 h2 h3
    simp only [s14, s13, s12]
    rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  have hrm14 : s14.rmem = s4.rmem := by
    simp only [s14, s13, s12]; rw [hrm11]; simp only [s10, s9]; exact hrm8'
  have hOA14 : ∀ r, r < k → s14.mem (B + m + r) = edT fl R c m r := fun r hr => by
    rw [m14 _ (by omega) (by omega) (by omega)]; exact hOA11 r hr
  have hTD14 : ∀ f, f < m → fl f ≠ 0 → s14.rmem (RB + f) = 2 ^ R f * c f := fun f hf hne => by
    rw [hrm14]; exact hTDf f hf hne
  have hSt14 : ∀ i, i < k → bnd ds i → s14.mem (B + 3 * m + 1 + gc ds (i + 1)) = i := by
    intro i hi hb
    have := gc_mono (ds := ds) (show i + 1 ≤ k by omega)
    rw [m14 _ (by omega) (by omega) (by omega)]; exact hSt i hi hb
  have hge : ∀ h, h ≤ G → s14.mem (B + 3 * m + 1 + h + 1) = cntG ds k h := by
    have tt := LevelSchedule.tie_tables (ds := ds) (k := k) (OA := B + m) (TD := RB)
      (SA := B + 3 * m + 1) (K := 0) (mem := s14.mem) (rmem := s14.rmem) hSt14
      (fun r hr => by rw [hOA14 r hr, hTD14 _ (hed_lt r hr) (hed_tr r hr)]; exact hds_eq r hr)
      (fun r hr => by
        rw [← hds_eq r hr]
        have := hc _ (hed_lt r hr) (hed_tr r hr)
        positivity)
    obtain ⟨-, -, -, hps, -⟩ := tt
    exact ge_table (ds := ds) (k := k) (M := s14.mem) (SA := B + 3 * m + 1) hps
      (by simp only [s14]; rw [show B + 3 * m + 1 + gc ds k + 1 = B + 3 * m + 2 + G by omega];
          simp)
  refine ⟨s14, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq (q9.seq
    (q10.seq (q11.seq (q12.seq (q13.seq q14)))))))))))), hOA14, hTD14, ?_, ?_, hSt14, hge,
    fun a ha => ?_, fun a ha => ?_, ?_, ?_⟩
  · rw [m14 _ (by omega) (by omega) (by omega)]; exact hKA11
  · simp only [s14]; rw [Function.update_of_ne (by omega)]; exact hG13
  · rw [m14 _ (by omega) (by omega) (by omega), hfr11 _ (by simp only [InW]; omega)]
    simp only [s10, s9]
    rw [hmfr _ (fun r hr => by omega)]
    simp only [s7, s6, s5]
    rw [Function.update_of_ne (by omega), hm4 _ (fun x hx => by omega)]
    simp only [s3]; rw [hm2]
  · rw [hrm14, hrm4 _ (fun x hx => by omega)]
    simp only [s3]
    rw [hTDfr _ (fun f _ hf => by omega)]
  · simp only [s14, s13, s12]; rw [hp11]; simp only [s10, s9]; rw [hp8]
    simp only [s7, s6, s5]; rw [hp4]; simp only [s3]; rw [hp2]
  · have hk2 : (45 * k + 30) * k ≤ (45 * m + 30) * m := Nat.mul_le_mul (by omega) hk
    simp only [Expr.size, tauRegs, gatherRegs, sortRegs, tieRegs, List.length_cons,
      List.length_nil]
    omega

end FrontBC

section MidC

variable {w : ℕ} {p : Program}

open ExactMinCut.Section10.LevelMerge (pSt PInv)
open ExactMinCut.Section10.LevelMerge2 (Hyp Inv Tb recK recP encZ inv_zero)

/-- `midC_run` with a cost bound. -/
theorem midC_runC {ω : ℕ → Bool} {D E0 K G M SA OA TD BR Smax GC G0A ONE PA : ℕ} {L : List ℝ}
    {z₀ : ℤ} {g₀ : ℕ} {posf ef : ℕ → ℕ} {dg : ℕ → ℝ} (st : State)
    (H : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg st.mem st.rmem)
    (hGC : st.mem GC = G) (hG0 : st.mem G0A = g₀) (hONE : st.rmem ONE = 1)
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0 : E0 < 2 ^ w) (hZw : BR + 3 * M + 1 < 2 ^ w)
    (hOAw : OA < 2 ^ w) (hTDw : TD < 2 ^ w)
    (hGCB : GC < BR) (hG0B : G0A < BR) (hONEw : ONE < 2 ^ w) (hSAg : SA + G + 1 < BR)
    (hPA : PA < BR ∨ BR + 3 * M + 1 ≤ PA) (hPAw : PA < 2 ^ w) :
    ∃ st' c, Run w p (midC D E0 K M SA OA TD BR GC G0A ONE PA z₀) st ω st' c ∧
      (∀ j, j < M → st'.mem (BR + 2 * j) = recK D L (pSt 1 D L z₀ g₀ j) ∧
        st'.mem (BR + 2 * j + 1) = recP D E0 L (pSt 1 D L z₀ g₀ j)) ∧
      (∀ j, j ≤ M → st'.mem (BR + 2 * M + j) = encZ D E0 (pSt 1 D L z₀ g₀ j).1) ∧
      st'.mem PA = st.mem (SA + 1 + g₀) ∧
      (∀ a, (a < BR ∨ BR + 3 * M + 1 ≤ a) → a ≠ PA → st'.mem a = st.mem a) ∧
      st'.rmem = st.rmem ∧ st'.pos = st.pos ∧
      c ≤ 13 * (1024 * K * (2 * D)) + 13 * E0 + M * (26 * D + 13 * Smax + 218) + 200 := by
  have hw := H.hw
  have hD := H.hD
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hSAB := H.hSAB
  have hg₀G := H.hg₀
  -- 1. the real one
  have q1 := Run.rassign (w := w) (p := p) (ω := ω) (st := st) (r := 11)
    (e := .load (.const ONE)) (v := 1) (by simp [RExpr.eval, Expr.eval, hONEw, hONE])
  set s1 : State := { st with rregs := Function.update st.rregs 11 1 } with hs1
  -- 2. `Tb`
  obtain ⟨s2, c2, q2, h22, hp2, hm2, hrm2, hc2⟩ :=
    LevelSchedule.tb_run_Tb (p := p) (ω := ω) (D := D) (E0 := E0) (K := K) hw hN hE0 s1
      (by simp [s1])
  -- 3. merge registers
  have h00 : (z₀ % (D : ℤ)).toNat < D := by
    have := Int.emod_lt_of_pos z₀ (show (0 : ℤ) < D by omega)
    have := Int.emod_nonneg z₀ (show (D : ℤ) ≠ 0 by omega)
    omega
  have hs0 := H.hs 0 (Nat.zero_le _)
  simp only [LevelMerge.pSt] at hs0
  have hsw : ((E0 : ℤ) + z₀ / (D : ℤ)).toNat < 2 ^ w := by
    have : ((E0 : ℤ) + z₀ / (D : ℤ)).toNat ≤ D * (((E0 : ℤ) + z₀ / (D : ℤ)).toNat + 1) := by
      nlinarith
    omega
  have q3 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (mergeRegs D E0 M SA OA TD BR z₀) s2
    (by
      intro x hx; simp only [mergeRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
        first | exact hsw | omega)
  set s3 : State := { s2 with regs := setRegs s2.regs (mergeRegs D E0 M SA OA TD BR z₀) }
    with hs3
  -- 4. `g₀`, `G`
  have hm3 : s3.mem = st.mem := by simp only [s3]; rw [hm2]
  set s4 : State := { s3 with regs := Function.update s3.regs 160 g₀ } with hs4
  have q4 : Run w p (.assign 160 (.load (.const G0A))) s3 ω s4 3 := by
    have := Run.assign (w := w) (p := p) (r := 160) (ω := ω) (st := s3)
      (e := .load (.const G0A)) (v := g₀)
      (by simp [Expr.eval, show G0A < 2 ^ w by omega, hm3, hG0])
    simpa [Expr.size] using this
  set s5 : State := { s4 with regs := Function.update s4.regs 162 G } with hs5
  have q5 : Run w p (.assign 162 (.load (.const GC))) s4 ω s5 3 := by
    have := Run.assign (w := w) (p := p) (r := 162) (ω := ω) (st := s4)
      (e := .load (.const GC)) (v := G)
      (by simp [Expr.eval, show GC < 2 ^ w by omega, s4, hm3, hGC])
    simpa [Expr.size] using this
  have hm5 : s5.mem = st.mem := by simp only [s5, s4]; exact hm3
  have hrm5 : s5.rmem = st.rmem := by simp only [s5, s4, s3]; rw [hrm2]
  -- 5. the merge loop
  have hI : Inv D E0 K G M SA OA TD BR L z₀ g₀ s5.mem s5.rmem s5.pos 0 s5 :=
    inv_zero s5 (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5, s4]) (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5]) (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5, s4, s3, setRegs, mergeRegs]) (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp [s5, s4, s3, setRegs, mergeRegs]) (by simp [s5, s4, s3, setRegs, mergeRegs])
      (by simp only [s5, s4, s3]; exact h22)
  have H' : Hyp w D E0 K G M SA OA TD BR Smax L z₀ g₀ posf ef dg s5.mem s5.rmem := by
    rw [hm5, hrm5]; exact H
  obtain ⟨s6, c6, q6, hrec, hcode, hfr6, hrm6, hp6, hc6⟩ :=
    LevelTables8.merge2_run (p := p) (ω := ω) H' hI hZw
  -- 6. the batch-0 count
  have hg6 : s6.mem G0A = g₀ := by rw [hfr6 _ (Or.inl hG0B), hm5, hG0]
  have hP6 : s6.mem (SA + 1 + g₀) = st.mem (SA + 1 + g₀) := by
    rw [hfr6 _ (Or.inl (by omega)), hm5]
  have q7 := Run.store (w := w) (p := p) (ω := ω) (st := s6) (a := .const PA)
    (e := .load (.bin .add (.const (SA + 1)) (.load (.const G0A)))) (x := PA)
    (v := st.mem (SA + 1 + g₀)) (by simp [Expr.eval, hPAw])
    (by simp [Expr.eval, BinOp.eval, show G0A < 2 ^ w by omega, hg6,
          show SA + 1 < 2 ^ w by omega, show SA + 1 + g₀ < 2 ^ w by omega, hP6])
  refine ⟨_, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7))))), fun j hj => ?_,
    fun j hj => ?_, by simp, fun a ha hne => ?_, ?_, ?_, ?_⟩
  · have hne1 : BR + 2 * j ≠ PA := by omega
    have hne2 : BR + 2 * j + 1 ≠ PA := by omega
    simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]; exact hrec j hj
  · have hne : BR + 2 * M + j ≠ PA := by omega
    simp only [Function.update_of_ne hne]; exact hcode j hj
  · simp only [Function.update_of_ne hne]; rw [hfr6 a ha, hm5]
  · show s6.rmem = st.rmem
    rw [hrm6, hrm5]
  · show s6.pos = st.pos
    rw [hp6]; simp only [s5, s4, s3]; rw [hp2]
  · simp only [Expr.size, RExpr.size, mergeRegs, List.length_cons, List.length_nil]
    omega

end MidC

section TablesKC

variable {w : ℕ} {p : Program}

open ExactMinCut.Section10.LevelTables5 (toProg to_run cf)

/-- `tablesK_run` with a cost bound. -/
theorem tablesK_runC {ω : ℕ → Bool} {k KA OA TL NR BR GE TO PA : ℕ} {kind pay ge : ℕ → ℕ}
    (hw : 1 ≤ w) (st : State) (hKA : st.mem KA = k) (hKAw : KA < 2 ^ w)
    (hT : TO + NR + 2 < 2 ^ w) (hOA : OA + k ≤ TL) (hTL : TL + k ≤ TO)
    (hBR : BR + 2 * NR ≤ TL) (hPA : PA < TL) (hGE : GE < TL)
    (hk : ∀ j, j < NR → st.mem (BR + 2 * j) = kind j)
    (hp : ∀ j, j < NR → st.mem (BR + 2 * j + 1) = pay j)
    (hg : ∀ j, j < NR → kind j ≠ 0 → GE + pay j < TL ∧ st.mem (GE + pay j) = ge (pay j)) :
    ∃ st' c, Run w p (tablesK KA OA TL NR BR GE TO PA) st ω st' c ∧
      (∀ r, r < k → st'.mem (TL + r) = st.mem (OA + r)) ∧ st'.mem TO = 0 ∧
      (∀ b, b ≤ NR → st'.mem (TO + (b + 1)) = cf (st.mem PA) kind pay ge b) ∧
      (∀ a, a < TL → st'.mem a = st.mem a) ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos ∧
      c ≤ k * 22 + NR * 64 + 100 := by
  have hw1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  set s1 : State := { st with regs := Function.update st.regs 96 k } with hs1
  have q1 : Run w p (.assign 96 (.load (.const KA))) st ω s1 3 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 96) (ω := ω) (st := st)
      (e := .load (.const KA)) (v := k) (by simp [Expr.eval, hKAw, hKA])
  set s2 : State := { s1 with regs := Function.update s1.regs 97 OA } with hs2
  have q2 : Run w p (.assign 97 (.const OA)) s1 ω s2 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 97) (ω := ω) (st := s1)
      (e := .const OA) (v := OA) (by simp [Expr.eval]; omega)
  set s3 : State := { s2 with regs := Function.update s2.regs 98 TL } with hs3
  have q3 : Run w p (.assign 98 (.const TL)) s2 ω s3 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 98) (ω := ω) (st := s2)
      (e := .const TL) (v := TL) (by simp [Expr.eval]; omega)
  obtain ⟨s4, c4, q4, ⟨-, hcp, hfr4⟩, hc4, hf4⟩ :=
    run_of_triple (DepthProgram.copyProg_triple (w := w) (p := p) (ω := ω) (M0 := st.mem)
      (Q := OA) (D := TL) (N := k) hw1 (Or.inl hOA) (by omega) (by omega))
      (st := s3) ⟨by simp [s3, s2, s1], by simp [s3, s2, s1], by simp [s3], by simp [s3, s2, s1]⟩
      (fun o x hx => hx.1)
  obtain ⟨hrm4, hp4⟩ := hf4 wordOnly_copy
  have hbel : ∀ a, a < TL → s4.mem a = st.mem a := fun a ha => hfr4 a (Or.inl ha)
  obtain ⟨s5, c5, q5, ⟨-, h0, hb, hout⟩, hc5, hf5⟩ :=
    run_of_triple (to_run (w := w) (p := p) (ω := ω) (M0 := s4.mem) (PA := PA) (NR := NR)
      (BR := BR) (GE := GE) (TO := TO) (kind := kind) (pay := pay) (ge := ge)
      hw1 hT (by omega) (by omega) (by omega)
      (fun j hj => by rw [hbel _ (by omega)]; exact hk j hj)
      (fun j hj => by rw [hbel _ (by omega)]; exact hp j hj)
      (fun j hj hk0 => by
        obtain ⟨h1, h2⟩ := hg j hj hk0
        exact ⟨by omega, by rw [hbel _ h1]; exact h2⟩)) (st := s4) rfl (fun o x hx => hx.1)
  obtain ⟨hrm5, hp5⟩ := hf5 (wordOnly_to _ _ _ _ _)
  refine ⟨s5, _, q1.seq (q2.seq (q3.seq (q4.seq q5))), fun r hr => ?_, h0, fun b hb' => ?_,
    fun a ha => ?_, ?_, ?_, ?_⟩
  · rw [hout _ (Or.inl (by omega))]; exact hcp r hr
  · rw [hb b hb', hbel PA hPA]
  · rw [hout _ (Or.inl (by omega))]; exact hbel a ha
  · rw [hrm5, hrm4]
  · rw [hp5, hp4]
  · omega

end TablesKC

section MeansC

variable {w : ℕ} {p : Program}

open ExactMinCut.Section10.LevelChain (meansStage tabRegs meanRegs setL_run)
open ExactMinCut.Section10.LevelTables8 (TabR tab_run cell_run sxW)
open ExactMinCut.Section10.LevelMerge (pSt)
open ExactMinCut.Section10.LevelMerge2 (encZ)

variable {m : ℕ} [Nonempty (Fin m)] {D E0 M : ℕ} {cap : Fin m → ℝ} {L : List ℝ} {z₀ : ℤ}
  {g₀ : ℕ} {cz : ℕ → ℕ}

/-- `meansStage_frame` with a cost bound. -/
theorem meansStage_frameC (hw : 1 ≤ w) {ω : ℕ → Bool} {Ln ZT SX OR CG Y DVA NB Smax : ℕ}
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
      (∀ a, (∀ i, i < Ln → a ≠ SX + i ∧ a ≠ OR + i) → st'.mem a = st.mem a) ∧
      (∀ x, x < CG + m → st'.rmem x = st.rmem x) ∧ st'.pos = st.pos ∧
      c ≤ Ln * 84 + m * (13 * (D + 1 + D) + 40) + (13 * Smax + 80) * Ln + 200 := by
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
  obtain ⟨s2, c2, q2, htab, hfr2, hrm2, hpos2, hR2, hc2⟩ :=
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
  obtain ⟨s4, c4, q4, hcell, hzero, hfr4, hmem4, hpos4, -, hc4⟩ :=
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
  obtain ⟨s7, c7, q7, hout, hrf7, hmem7, hpos7, hc7⟩ :=
    means_runF (p := p) (ω := ω) (Ln := Ln) (OR := OR) (SX := SX) (CG := CG) (Y := Y)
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
  refine ⟨s7, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7))))), hout, fun a ha => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [hmem7]; simp only [hs6, hs5]; rw [hmem4]; simp only [hs3]; rw [hfr2 a ha]
  · rw [hrf7 x (by omega)]; simp only [hs6, hs5]; rw [hfr4 x (Or.inl hx)]; simp only [hs3]
    rw [hrm2]
  · rw [hpos7]; simp only [hs6, hs5]; rw [hpos4]; simp only [hs3]; rw [hpos2]
  · simp only [Expr.size, RExpr.size, tabRegs, meanRegs, List.length_cons, List.length_nil]
    omega

end MeansC

/-! ## Relabelling the lumped schedule -/

section Relabel

open ExactMinCut.Section09 ExactMinCut.Section09.TieBreak ExactMinCut.Section09.AllCells
open ExactMinCut.Section09.CompSched
open ExactMinCut.Section10.LevelStopE4 (lstr lstr_map permC times_relabel)

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (σ : E ≃ E)
variable (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ)

lemma tset_relabel (t : ℝ) :
    Tset (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b)) t = Tset Γ Tr τ t := by
  ext x
  simp only [Tset, Set.mem_ofPred_eq, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro (h | ⟨h, (⟨a, ha⟩ | ⟨f, ⟨g, hg, rfl⟩, hf⟩)⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl ⟨σ a, ha⟩⟩
    · exact Or.inr ⟨h, Or.inr ⟨g, hg, by simpa using hf⟩⟩
  · rintro (h | ⟨h, (⟨a, ha⟩ | ⟨f, hf, hfx⟩)⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl ⟨σ.symm a, by simpa using ha⟩⟩
    · exact Or.inr ⟨h, Or.inr ⟨σ.symm f, ⟨f, hf, by simp⟩, by simpa using hfx⟩⟩

lemma batchT_relabel (t : ℝ) :
    batchT (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding) (fun b => τ (σ b)) t =
      batchT Γ Tr τ t := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    show nxt _ _ _ t (batchT _ _ _ t j) = nxt Γ Tr τ t (batchT Γ Tr τ t j)
    rw [ih]
    unfold nxt
    rw [tset_relabel σ Γ Tr τ t]

lemma filter_map_relabel (P : ℝ → Prop) [DecidablePred P] :
    ((Tr.map σ.symm.toEmbedding).filter fun f => P (τ (σ f))).map σ.toEmbedding =
      Tr.filter fun f => P (τ f) := by
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨b, ⟨⟨c, hc, rfl⟩, hb⟩, rfl⟩
    simp only [Equiv.apply_symm_apply] at hb ⊢
    exact ⟨hc, hb⟩
  · rintro ⟨ha, hp⟩
    exact ⟨σ.symm a, ⟨⟨a, ha, rfl⟩, by simpa using hp⟩, by simp⟩

/-- **The lumped schedule is equivariant.** Relabelling grids, trees, times, capacities and the
tie listing by `σ` and pulling the schedule back by `σ⁻¹` gives the original lumped schedule. -/
theorem lumpSL_relabel (lst : Finset E → List E) (cap : E → ℝ) (t : ℝ) :
    relabelS σ.symm (lumpSL (lstr σ lst) (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
      (fun b => τ (σ b)) (fun b => cap (σ b)) t) = lumpSL lst Γ Tr τ cap t := by
  have hB := batchT_relabel σ Γ Tr τ t
  unfold relabelS lumpSL gridScheduleL
  simp only [Equiv.symm_symm, hB, Schedule.mk.injEq, true_and]
  constructor
  · funext j
    rcases j with _ | j
    · simp only [↓reduceIte, zeroTreesL]
      have h0 : permC σ (fun _ : E × ℝ => 0) = fun _ => 0 := rfl
      have ht := times_relabel (Γ := Γ) (Tr := Tr) (τ := τ) σ (fun _ => 0) t
      rw [h0] at ht
      rw [ht, List.map_flatMap]
      congr 1
      funext q
      rw [lstr_map, filter_map_relabel σ Tr τ (fun y => y = q)]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, gridTreesL]
      rw [hB, lstr_map,
        filter_map_relabel σ Tr τ (fun y => batchT Γ Tr τ t j < y ∧ y ≤ batchT Γ Tr τ t (j + 1))]
  · have hlp : ∀ a j, Section09.lp (fun b => Γ (σ b)) (Tr.map σ.symm.toEmbedding)
        (fun b => τ (σ b)) t (σ.symm a) j = Section09.lp Γ Tr τ t a j := by
      intro a j
      unfold Section09.lp Section09.lastPt
      rw [hB, show (fun b => Γ (σ b)) (σ.symm a) = Γ a by simp]
    funext j a
    rcases j with _ | j <;> simp [gridMean, hlp]

end Relabel

/-! ## Priorities: bound by the bits read -/

section Pri

open ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
open ExactMinCut.Section10.LevelInputs (priR)

/-- Every priority read by `priR` is below the number of bits read. -/
lemma priR_le : ∀ (k : ℕ) (ω : ℕ → Bool) (l : List ℕ) (n : ℕ),
    priR k ω = some (l, n) → ∀ f, l.getD f 0 ≤ n
  | 0, ω, l, n, h, f => by
    simp only [priR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | k + 1, ω, l, n, h, f => by
    obtain ⟨c0, n1, m, hg, h2, rfl⟩ := bind_eq_some.1 h
    obtain ⟨t, ht, rfl⟩ := map_eq_some.1 h2
    obtain ⟨rfl, -, -⟩ := geomR_eq_some.1 hg
    rcases f with _ | f
    · simp; omega
    · simp only [List.getD_cons_succ]
      have := priR_le k _ t m ht f
      omega

end Pri

/-! ## The level's chain, from the bit stream to `levelStop`'s inputs -/

section ChainL

variable {w : ℕ} {p : Program}

open ExactMinCut.Section09 ExactMinCut.Section09.TieBreak ExactMinCut.Section09.CompSched
open ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
open ExactMinCut.Model.Programs (EdgesIn)
open ExactMinCut.Section10.LevelMerge (pSt PInv)
open ExactMinCut.Section10.LevelMerge2 (Hyp recK recP encZ)
open ExactMinCut.Section10.LevelTables5 (cf)
open ExactMinCut.Section10.LevelInputs (priR priProg)
open ExactMinCut.Section05 (shift)

/-- Registers of `LevelInputs.priProg`. -/
def priRegs (m PB : ℕ) : List (ℕ × ℕ) := [(50, 0), (51, m), (52, PB)]

/-- The registers `15–19` read by the slot sampler (`SlotIn`, `regs 15 = 0`). -/
def slotRegs (Ln H Y ONE : ℕ) : List (ℕ × ℕ) := [(15, 0), (16, Ln), (17, H), (18, Y), (19, ONE)]

/-- **The level's table chain from the bit stream.** The priorities are sampled into `PB`
(`LevelInputs.priProg`); then `frontB`; the zero initial group pointer is written at `PA`; then
`midC` (reading the pointer at `PA`), `tablesK`, `LevelChain.meansStage`, and finally the slot
sampler's registers. Layout as in `LevelChain3.chain`. -/
def chainL (m FB CB PB B RB D E0 K M ONE Ln Y DVA H : ℕ) (z₀ : ℤ) : Stmt :=
  .seq (setL (priRegs m PB)) <|
  .seq priProg <|
  .seq (frontB m FB CB PB B RB) <|
  .seq (.store (.const (B + 4 * m + 5)) (.const 0)) <|
  .seq (midC D E0 K M (B + 3 * m + 1) (B + m) RB (B + 4 * m + 6) (B + 4 * m + 4)
    (B + 4 * m + 5) ONE (B + 4 * m + 5) z₀) <|
  .seq (tablesK (B + 4 * m + 3) (B + m) (B + 4 * m + 3 * M + 2 * Ln + 7) M (B + 4 * m + 6)
    (B + 3 * m + 3) (B + 5 * m + 3 * M + 2 * Ln + 7) (B + 4 * m + 5)) <|
  .seq (LevelChain.meansStage Ln m (B + 4 * m + 2 * M + 6) (B + 4 * m + 3 * M + 7)
    (B + 4 * m + 3 * M + Ln + 7) D CB Y DVA) <|
  setL (slotRegs Ln H Y ONE)

set_option maxHeartbeats 1600000 in
/-- **The level's chain, run, in `levelStop`'s input form.** Fix a bit stream `ω` on which the
priority reader succeeds without overflow (`priR m` reads the list `l` using `n` bits from the
current position, `n + 1 < 2^w`), and put `R f = l[f]` (the sampled priorities; their law is
`LevelInputs.priLaw m`, which `priFLaw_toMeasure` identifies with the faithful `priorityLaw`, see
`priProg_law`). Let `τ f = 1024K / (2^{R f} cap f)` on the initial trees `Tr` (flags `fl`), and let
the start time `t₀` lie below every tree time — the level's own hypothesis
`hτ : ∀ f ∈ Tr, t < τ f`. From the flags, capacities, edge and order tables, the real `1` and `dv`
in memory, and layout / word-size facts, `chainL` halts with

* `SlotIn Ln H Y y d` and register `15 = 0`;
* `TabInE eId G SG Ln Ev H TO TL ORD` for `SG = relabelS σ⁻¹ (lumpSL (lstr σ idL) …)`,
  `σ = sigmaOf eId` — exactly the schedule of `DepthConcrete2.levelStopE_outMap_faithful` with
  `e = eId`, `lst = idL`, `Γ = gridSet 1 D`;
* `y ≥ 0`, `d > 0` and the mean hypothesis `hm` of that theorem;
* stream position `st.pos + n`, and an explicit polynomial cost bound. -/
theorem chainL_run (hw : 2 ≤ w) {ω : ℕ → Bool} {n m : ℕ} [Nonempty (Fin m)]
    (Gr : ExactMinCut.Graph.Multigraph (Fin n) (Fin m))
    {FB CB PB B RB D E0 K M ONE Ln Y DVA Ev H ORD : ℕ} {z₀ : ℤ} {t₀ : ℝ}
    {fl : ℕ → ℕ} {cap : Fin m → ℝ} {Tr : Finset (Fin m)} {τ : Fin m → ℝ} (st : State)
    -- the sampled priorities
    {l : List ℕ} {nb : ℕ} (hl : priR m (shift st.pos ω) = some (l, nb)) (hn : nb + 1 < 2 ^ w)
    -- input data in memory
    (hfl : ∀ f, f < m → st.mem (FB + f) = fl f)
    (hcapm : ∀ f (hf : f < m), st.rmem (CB + f) = cap ⟨f, hf⟩)
    (hONE : st.rmem ONE = 1) (hdv : st.rmem DVA = LevelTables7.dv D E0)
    (edges : EdgesIn Gr st.mem) (ord : ∀ j < m, st.mem (ORD + j) = j)
    -- the initial trees and their times
    (hTr : ∀ f : Fin m, f ∈ Tr ↔ fl f ≠ 0)
    (hτ : ∀ f ∈ Tr, τ f = 1024 * (K : ℝ) / (2 ^ l.getD f 0 * cap f))
    (hcap : ∀ a, 0 ≤ cap a) (hcapT : ∀ f ∈ Tr, 0 < cap f)
    -- the level's grid and start time
    (hD : 1 ≤ D) (hK : 0 < K) (ht₀ : 0 < t₀) (hτ0 : ∀ f ∈ Tr, t₀ < τ f)
    (hz₀ : t₀ < gIdx 1 D z₀) (hz₀' : gIdx 1 D (z₀ - 1) ≤ t₀) (hE : 0 ≤ (E0 : ℤ) + (z₀ - 1) / D)
    (hLM : ∀ i, i < Ln → i / m ≤ M)
    -- word sizes
    (hN : 1024 * K * (2 * D) < 2 ^ w) (hE0w : E0 < 2 ^ w)
    (hSw : D * (((E0 : ℤ) + (z₀ + M) / D).toNat + 1) + D < 2 ^ w)
    (hTop : B + 5 * m + 4 * M + 2 * Ln + 9 < 2 ^ w) (hRBw : RB + 2 * m < 2 ^ w)
    (hY : Y + (Ln + Ln) + 1 < 2 ^ w) (hHw : H < 2 ^ w)
    -- layout
    (hOF : ORD + m ≤ FB) (hFP : FB + m ≤ PB) (hPB : PB + m ≤ B)
    (hCB : CB + 2 * m < RB) (hRY : RB + 2 * m ≤ Y) (hONEc : ONE < CB) (hDVc : DVA < CB)
    (hH : B + 5 * m + 4 * M + 2 * Ln + 9 ≤ H) (hHE : H + Ln ≤ Ev) :
    ∃ st' c y d, Run w p (chainL m FB CB PB B RB D E0 K M ONE Ln Y DVA H z₀) st ω st' c ∧
      SlotIn Ln H Y y d st' ∧ st'.regs 15 = 0 ∧
      LevelStopE3.TabInE LevelStopE.eId Gr
        (relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
          (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
            (fun _ : Fin m => gridSet 1 D)
            (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
            (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
            (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀))
        Ln Ev H (B + 5 * m + 3 * M + 2 * Ln + 7) (B + 4 * m + 3 * M + 2 * Ln + 7) ORD st'.mem ∧
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < d k) ∧
      (∀ k, ((relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
          (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
            (fun _ : Fin m => gridSet 1 D)
            (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
            (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
            (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀)).mean
          (slotBatch (E := Fin m) k) (slotEdgeE (LevelStopE.eId (m := m)) k) : ℝ) = y k / d k) ∧
      st'.pos = st.pos + nb ∧
      c ≤ 9 * nb + (13 * nb + 60) * m + (45 * m + 30) * m + 13 * (1024 * K * (2 * D)) +
        13 * E0 + M * (26 * D + 13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 218) + 64 * M +
        84 * Ln + m * (13 * (D + 1 + D) + 40) + (13 * ((E0 : ℤ) + (z₀ + M) / D).toNat + 80) * Ln +
        182 * m + 1100 := by
  set R : ℕ → ℕ := fun f => l.getD f 0 with hRdef
  have hm0 : 0 < m := Fin.pos_iff_nonempty.2 inferInstance
  have hw1 : 1 ≤ w := by omega
  set c : ℕ → ℝ := fun f => if h : f < m then cap ⟨f, h⟩ else 0 with hcdef
  have hcin : ∀ f (hf : f < m), c f = cap ⟨f, hf⟩ := fun f hf => by simp [hcdef, hf]
  obtain ⟨g₀, hg0def⟩ : ∃ g₀ : ℕ, g₀ = 0 := ⟨0, rfl⟩
  -- 0. the priorities
  have qP0 := LevelChain.setL_run (w := w) (p := p) (ω := ω) (priRegs m PB) st (by
      intro x hx; simp only [priRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp <;> omega)
  set sP0 : State := { st with regs := setRegs st.regs (priRegs m PB) } with hsP0
  obtain ⟨sP, cP, qP, hPout, hPfr, hPpos, hPrm, -, -, hcP⟩ :=
    LevelInputs.pri_run (p := p) (PR := PB) hw1 m 0 sP0 ω l nb
      (by simp [sP0, priRegs, setRegs]) (by simp [sP0, priRegs, setRegs])
      (by simp [sP0, priRegs, setRegs]) (by simpa [sP0] using hl) hn (by omega)
  have hPr : ∀ f, f < m → sP.mem (PB + f) = R f := fun f hf => by
    rw [show PB + f = PB + 0 + f by omega, hPout f hf]
  have hPo : ∀ a, (∀ i, i < m → a ≠ PB + i) → sP.mem a = st.mem a := fun a ha => by
    rw [hPfr a (fun i hi => by have := ha i hi; omega)]
  have hRle : ∀ f, R f ≤ nb := fun f => priR_le m _ l nb hl f
  -- 1. the front
  obtain ⟨sF0, cF, qF0, hOAF, hTDF, hKAF, hGCF, hStF, hgeF, hfrF, hrfF, hpF, hcF⟩ :=
    frontB_runC (p := p) (ω := ω) (m := m) (FB := FB) (CB := CB) (PB := PB) (B := B) (RB := RB)
      (fl := fl) (R := R) (c := c) (Rmax := nb) hw sP (by omega) hRle (by omega) (by omega)
      (by omega) (by omega) hRBw
      (fun f hf => ⟨by rw [hPo _ (fun i _ => by omega)]; exact hfl f hf, hPr f hf,
        by rw [hPrm, hcapm f hf, hcin f hf]⟩)
      (fun f hf hne => by rw [hcin f hf]; exact hcapT _ ((hTr ⟨f, hf⟩).2 hne))
  have hk0 : kT fl m ≤ m := length_trs_le fl m
  -- the zero cell for the initial group pointer
  have qZ := Run.store (w := w) (p := p) (ω := ω) (st := sF0) (a := .const (B + 4 * m + 5))
    (e := .const 0) (x := B + 4 * m + 5) (v := 0) (by simp [Expr.eval]; omega)
    (by simp [Expr.eval, show (0 : ℕ) < 2 ^ w by omega])
  set sF : State := { sF0 with mem := Function.update sF0.mem (B + 4 * m + 5) 0, touched := sF0.touch (B + 4 * m + 5) } with hsF
  have hZ : ∀ a, a ≠ B + 4 * m + 5 → sF.mem a = sF0.mem a := fun a ha => by
    simp only [sF]; rw [Function.update_of_ne ha]
  replace hOAF : ∀ r, r < kT fl m → sF.mem (B + m + r) = edT fl R c m r := fun r hr => by
    rw [hZ _ (by omega)]; exact hOAF r hr
  replace hTDF : ∀ f, f < m → fl f ≠ 0 → sF.rmem (RB + f) = 2 ^ R f * c f := hTDF
  replace hKAF : sF.mem (B + 4 * m + 3) = kT fl m := by rw [hZ _ (by omega)]; exact hKAF
  replace hGCF : sF.mem (B + 4 * m + 4) = gc (dsT fl R c m) (kT fl m) := by
    rw [hZ _ (by omega)]; exact hGCF
  replace hStF : ∀ i, i < kT fl m → bnd (dsT fl R c m) i →
      sF.mem (B + 3 * m + 1 + gc (dsT fl R c m) (i + 1)) = i := fun i hi hb => by
    have := gc_le (ds := dsT fl R c m) (i + 1)
    rw [hZ _ (by omega)]; exact hStF i hi hb
  replace hgeF : ∀ h, h ≤ gc (dsT fl R c m) (kT fl m) →
      sF.mem (B + 3 * m + 1 + h + 1) = cntG (dsT fl R c m) (kT fl m) h := fun h hh => by
    have := gc_le (ds := dsT fl R c m) (kT fl m)
    rw [hZ _ (by omega)]; exact hgeF h hh
  replace hfrF : ∀ a, (a < B ∨ B + 4 * m + 5 ≤ a) → a ≠ B + 4 * m + 5 → sF.mem a = sP.mem a :=
    fun a ha hne => by rw [hZ _ hne]; exact hfrF a ha
  replace hrfF : ∀ a, (a < RB ∨ RB + 2 * m ≤ a) → sF.rmem a = st.rmem a := fun a ha => by
    show sF0.rmem a = _
    rw [hrfF a ha, hPrm]
  replace hpF : sF.pos = st.pos + nb := by show sF0.pos = _; rw [hpF, hPpos]
  set k := kT fl m with hkdef
  set ds := dsT fl R c m with hdsdef
  set T : ℝ := 1024 * (K : ℝ) with hTdef
  set d := dTree fl R c m with hddef
  set pos := posT fl R c m with hposdef
  set idf : ℕ → Fin m := fun x => ⟨(trs fl m).getD x 0 % m, Nat.mod_lt _ hm0⟩ with hidfdef
  have hk : k ≤ m := length_trs_le fl m
  have hidf : ∀ x, x < k → (idf x : ℕ) = (trs fl m).getD x 0 := fun x hx =>
    Nat.mod_eq_of_lt (getD_trs_lt hx)
  have hmemx : ∀ x, x < k → (trs fl m).getD x 0 ∈ trs fl m := fun x hx => by
    rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
  have hxTr : ∀ x, x < k → idf x ∈ Tr := fun x hx => by
    rw [hTr]; rw [hidf x hx]; exact (mem_trs.1 (hmemx x hx)).2
  have hcx : ∀ x, x < k → c ((trs fl m).getD x 0) = cap (idf x) := fun x hx => by
    rw [hcin _ (getD_trs_lt hx)]; congr 1; exact Fin.ext (hidf x hx).symm
  have hdx : ∀ x, x < k → d x = 2 ^ R (idf x) * cap (idf x) := fun x hx => by
    simp only [hddef, dTree]; rw [hcx x hx, hidf x hx]
  have hdpos : ∀ x, x < k → 0 < d x := fun x hx => by
    rw [hdx x hx]; have := hcapT _ (hxTr x hx); positivity
  have hposs : ∀ r, r < k → pos r < k ∧ LevelTables2.rank d k (pos r) = r := fun r hr =>
    posR_spec hr
  have hTr' : Tr = (Finset.range k).image idf := by
    ext f
    rw [hTr, Finset.mem_image]
    constructor
    · intro hf
      have hmem : (f : ℕ) ∈ trs fl m := mem_trs.2 ⟨f.2, hf⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨x, Finset.mem_range.2 hx, Fin.ext ?_⟩
      rw [hidf x hx, List.getD_eq_getElem _ _ hx, hxe]
    · rintro ⟨x, hx, rfl⟩
      have := hxTr x (Finset.mem_range.1 hx)
      rwa [hTr] at this
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hT : 0 < T := by simp only [hTdef]; positivity
  have hτ' : ∀ x, x < k → τ (idf x) = T / d x := fun x hx => by
    rw [hτ _ (hxTr x hx), hdx x hx]
  have hmono : ∀ x y, x < k → y < k → x < y → idf x < idf y := by
    intro x y hx hy hxy
    rw [Fin.lt_def, hidf x hx, hidf y hy, List.getD_eq_getElem _ _ hx,
      List.getD_eq_getElem _ _ hy]
    exact List.pairwise_iff_getElem.1 (trs_sorted fl m) x y hx hy hxy
  set L := LevelTables6.Lg k d T pos with hLdef
  have hLp : L.Pairwise (· < ·) := LevelTables6.pairwise' hT hdpos hposs
  have hLm : ∀ y, y ∈ L ↔ ∃ f ∈ Tr, τ f = y := LevelTables6.memL hT hdpos hposs hTr' hτ'
  have hg₀P : PInv L g₀ t₀ := by
    rw [hg0def]
    refine ⟨Nat.zero_le _, fun i _ hi => absurd hi (Nat.not_lt_zero _), fun i h _ => ?_⟩
    obtain ⟨f, hf, hfe⟩ := (hLm _).1 (List.getElem_mem h)
    rw [← hfe]; exact hτ0 f hf
  -- 2. the tie tables are the merge inputs
  have hed : ∀ r, r < k → edT fl R c m r = (idf (pos r) : ℕ) := fun r hr => by
    rw [hidf _ (hposs r hr).1]; rfl
  have hedm : ∀ r, r < k → edT fl R c m r < m := fun r hr => by
    rw [hed r hr]; exact (idf (pos r)).2
  have hdsr : ∀ r, r < k → ds r = d (pos r) := fun r _ => rfl
  obtain ⟨hlen, hLv, hdg, hps, he, hdd, hposf⟩ :=
    LevelSchedule.tie_tables (ds := ds) (k := k) (OA := B + m) (TD := RB) (SA := B + 3 * m + 1)
      (K := K) (mem := sF.mem) (rmem := sF.rmem) hStF
      (fun r hr => by
        rw [hOAF r hr, hTDF _ (hedm r hr) (by
          rw [hed r hr, ← hTr]; exact hxTr _ (hposs r hr).1)]
        rw [hdsr r hr, hdx _ (hposs r hr).1, hed r hr, hcin _ (idf (pos r)).2])
      (fun r hr => by rw [hdsr r hr]; exact hdpos _ (hposs r hr).1)
  set G := gc ds k with hGdef
  have hGk : G ≤ k := gc_le k
  have hlen' : L.length = G := hlen
  have hg₀G : g₀ ≤ G := by have := hg₀P.1; omega
  set Smax := ((E0 : ℤ) + (z₀ + M) / D).toNat with hSmax
  have hexp : ∀ j, j ≤ M → ((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D).toNat ≤ Smax := fun j hj =>
    exp_le hD (by have := pSt_fst_le (D := D) (L := L) (z₀ := z₀) (g₀ := g₀) j; omega)
  have hz0 : ∀ j, 0 ≤ (E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D := fun j => by
    have h1 := LevelTables7.pSt_ge (D := D) (L := L) (z₀ := z₀) (g₀ := g₀) j
    have : (z₀ - 1) / (D : ℤ) ≤ (pSt 1 D L z₀ g₀ j).1 / (D : ℤ) :=
      Int.ediv_le_ediv (by omega) (by omega)
    omega
  have hSmw : D * (Smax + 1) + D < 2 ^ w := hSw
  have hD2 : 2 * D + 1 ≤ 1024 * K * (2 * D) := by nlinarith
  have Hm : Hyp w D E0 K G M (B + 3 * m + 1) (B + m) RB (B + 4 * m + 6) Smax L z₀ g₀
      (LevelSchedule.posf ds k) (fun g => sF.mem (B + m + LevelSchedule.posf ds k g))
      (fun g => ds (LevelSchedule.posf ds k g)) sF.mem sF.rmem :=
    { hw := hw1, hD := hD, hlen := hlen', hg₀ := hg₀G, hL := hLv, hdg := hdg, hps := hps,
      he := he, hd := hdd, hSAB := by omega,
      hOAB := fun g hg => by have := hposf g hg; omega
      hTDw := fun g hg => by
        have h1 := hposf g hg
        show RB + sF.mem (B + m + LevelSchedule.posf ds k g) < 2 ^ w
        rw [hOAF _ h1]; have := hedm _ h1; omega
      hBR := by omega, hD2 := by omega, hz := fun j _ => hz0 j
      hs := fun j hj => by
        have h1 := hexp j hj
        have : D * (((E0 : ℤ) + (pSt 1 D L z₀ g₀ j).1 / D).toNat + 1) ≤ D * (Smax + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      hSm := hexp }
  -- 3. the middle
  obtain ⟨sM, cM, qM, hrec, hcode, hPAM, hfrM, hrmM, hpM, hcM⟩ :=
    midC_runC (p := p) (ω := ω) (GC := B + 4 * m + 4) (G0A := B + 4 * m + 5) (ONE := ONE)
      (PA := B + 4 * m + 5) sF Hm hGCF (by simp [sF, hg0def])
      (by rw [hrfF _ (Or.inl (by omega)), hONE]) hN hE0w (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
  have hPA : sM.mem (B + 4 * m + 5) = cntG ds k g₀ := by
    rw [hPAM, show B + 3 * m + 1 + 1 + g₀ = B + 3 * m + 1 + g₀ + 1 by omega, hgeF g₀ hg₀G]
  -- 4. the tree tables
  have hbM : ∀ a, a < B + 4 * m + 5 → sM.mem a = sF.mem a := fun a ha =>
    hfrM a (Or.inl (by omega)) (by omega)
  have htree : ∀ j, j < M → recK D L (pSt 1 D L z₀ g₀ j) ≠ 0 →
      B + 3 * m + 3 + recP D E0 L (pSt 1 D L z₀ g₀ j) < B + 4 * m + 3 * M + 2 * Ln + 7 ∧
      sM.mem (B + 3 * m + 3 + recP D E0 L (pSt 1 D L z₀ g₀ j)) =
        cntG ds k (recP D E0 L (pSt 1 D L z₀ g₀ j) + 1) := by
    intro j _ hk0
    have ht : LevelMerge2.isTree D L (pSt 1 D L z₀ g₀ j) := by
      by_contra h; simp [recK, h] at hk0
    have hp : recP D E0 L (pSt 1 D L z₀ g₀ j) = (pSt 1 D L z₀ g₀ j).2 := by
      simp [recP, ht]
    have hlt : (pSt 1 D L z₀ g₀ j).2 + 1 ≤ G := by rw [← hlen']; exact ht.1
    rw [hp]
    refine ⟨by omega, ?_⟩
    rw [hbM _ (by omega), show B + 3 * m + 3 + (pSt 1 D L z₀ g₀ j).2 =
      B + 3 * m + 1 + ((pSt 1 D L z₀ g₀ j).2 + 1) + 1 by omega]
    exact hgeF _ hlt
  obtain ⟨sT, cT, qT, hTLT, hTO0, hTOs, hbelT, hrmT, hpT, hcT⟩ :=
    tablesK_runC (p := p) (ω := ω) (k := k) (KA := B + 4 * m + 3) (OA := B + m)
      (TL := B + 4 * m + 3 * M + 2 * Ln + 7) (NR := M) (BR := B + 4 * m + 6)
      (GE := B + 3 * m + 3) (TO := B + 5 * m + 3 * M + 2 * Ln + 7) (PA := B + 4 * m + 5)
      (kind := fun j => recK D L (pSt 1 D L z₀ g₀ j))
      (pay := fun j => recP D E0 L (pSt 1 D L z₀ g₀ j))
      (ge := fun g => cntG ds k (g + 1)) hw1 sM
      (by rw [hbM _ (by omega)]; exact hKAF) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun j hj => (hrec j hj).1) (fun j hj => (hrec j hj).2)
      htree
  -- 5. the slot means
  set cz : ℕ → ℕ := fun b => encZ D E0 (pSt 1 D L z₀ g₀ b).1 with hczdef
  have hczb : ∀ b, b ≤ M → cz b / D ≤ Smax := fun b hb => by
    simp only [hczdef]; rw [encZ_div hD]; exact hexp b hb
  have hczw : ∀ b, b < M + 1 → cz b + 1 < 2 ^ w := fun b hb => by
    have h1 := encZ_lt (E0 := E0) hD (pSt 1 D L z₀ g₀ b).1
    have h2 := hexp b (by omega)
    have : D * (((E0 : ℤ) + (pSt 1 D L z₀ g₀ b).1 / D).toNat + 1) ≤ D * (Smax + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [hczdef]; omega
  have hrS : ∀ a, a < RB → sT.rmem a = st.rmem a := fun a ha => by
    rw [hrmT, hrmM, hrfF a (Or.inl ha)]
  obtain ⟨sS, cS, qS, hout, hfrS, hrfS, hpS, hcS⟩ :=
    meansStage_frameC (p := p) (ω := ω) (m := m) (D := D) (E0 := E0) (M := M) (cap := cap)
      (L := L) (z₀ := z₀) (g₀ := g₀) (cz := cz) hw1 (Ln := Ln) (ZT := B + 4 * m + 2 * M + 6)
      (SX := B + 4 * m + 3 * M + 7) (OR := B + 4 * m + 3 * M + Ln + 7) (CG := CB) (Y := Y)
      (DVA := DVA) (NB := M + 1) (Smax := Smax) sT hD (fun b _ => rfl) (fun b _ => hz0 b) hE hLM
      (fun b hb => by
        rw [hbelT _ (by omega), show B + 4 * m + 2 * M + 6 + b = B + 4 * m + 6 + 2 * M + b by omega]
        exact hcode b (by omega))
      hczw (fun i hi => by have := hLM i hi; omega) (by omega)
      (fun e he => by rw [hrS _ (by omega)]; exact hcapm e he)
      (by rw [hrS _ (by omega)]; exact hdv) (Or.inl (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hY
      (by have : Smax + 1 ≤ D * (Smax + 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega)
      (fun i hi => by
        unfold LevelTables8.sxW
        split_ifs
        · exact (Nat.div_le_div_right (Nat.sub_le _ _)).trans (hczb 0 (Nat.zero_le _))
        · exact hczb _ (by have := hLM i hi; omega))
  -- 6. assembly
  have hSfr : ∀ a, (a < B + 4 * m + 3 * M + 7 ∨ B + 4 * m + 3 * M + 2 * Ln + 7 ≤ a) →
      sS.mem a = sT.mem a := fun a ha => hfrS a (fun i hi => ⟨by omega, by omega⟩)
  have hbel : ∀ a, a < PB → sS.mem a = st.mem a := fun a ha => by
    rw [hSfr a (Or.inl (by omega)), hbelT a (by omega), hbM a (by omega),
      hfrF a (Or.inl (by omega)) (by omega), hPo a (fun i _ => by omega)]
  have hTab := LevelTables6.tabInE_merge hT hdpos hposs hTr' hτ' hD ht₀ hz₀ hz₀' hg₀P hmono Gr cap
    (L := Ln) (Ev := Ev) (H := H) (TO := B + 5 * m + 3 * M + 2 * Ln + 7)
    (TL := B + 4 * m + 3 * M + 2 * Ln + 7) (OR := ORD) (NR := M)
    (kind := fun j => recK D L (pSt 1 D L z₀ g₀ j))
    (pay := fun j => recP D E0 L (pSt 1 D L z₀ g₀ j)) (M := sS.mem)
    (fun j _ => rfl) (fun j _ => rfl)
    (fun r hr => by
      rw [hSfr _ (Or.inr (by omega)), hTLT r hr, hbM _ (by omega), hOAF r hr, hed r hr])
    (by rw [hSfr _ (Or.inr (by omega))]; exact hTO0)
    (fun b hb => by
      rw [hSfr _ (Or.inr (by omega)), hTOs b hb, hPA]; rfl)
    hLM (by omega) (by omega)
    (fun j => by
      have hj := j.2
      rw [hbel _ (by omega), hbel _ (by omega)]; exact edges j)
    (by omega) hHE
    (fun j hj => by rw [hbel _ (by omega)]; exact ord j hj) (by omega)
  obtain ⟨hys, hds, hmean, hdpos'⟩ := LevelTables7.slotIn_means (Tr := Tr) (τ := τ) (t₀ := t₀)
    hD ht₀ hcap hz₀ hz₀' hLp hLm hg₀P hE (rmem := sS.rmem) (Y := Y) (Ln := Ln) hout
  have hrel : relabelS (sigmaOf (LevelStopE.eId (m := m))).symm
      (lumpSL (LevelStopE4.lstr (sigmaOf (LevelStopE.eId (m := m))) idL)
        (fun _ : Fin m => gridSet 1 D) (Tr.map (sigmaOf (LevelStopE.eId (m := m))).symm.toEmbedding)
        (fun b => τ (sigmaOf (LevelStopE.eId (m := m)) b))
        (fun b => cap (sigmaOf (LevelStopE.eId (m := m)) b)) t₀) =
      lumpSL idL (fun _ : Fin m => gridSet 1 D) Tr τ cap t₀ :=
    lumpSL_relabel (sigmaOf (LevelStopE.eId (m := m))) (fun _ : Fin m => gridSet 1 D) Tr τ idL
      cap t₀
  have hONEs : sS.rmem ONE = 1 := by
    rw [hrfS ONE (by omega), hrS ONE (by omega), hONE]
  have qE := LevelChain.setL_run (w := w) (p := p) (ω := ω) (slotRegs Ln H Y ONE) sS (by
      intro x hx; simp only [slotRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  refine ⟨_, _, _, _, qP0.seq (qP.seq (qF0.seq (qZ.seq (qM.seq (qT.seq (qS.seq qE)))))),
    ⟨by simp [setRegs, slotRegs], by simp [setRegs, slotRegs], by simp [setRegs, slotRegs],
      by simp [setRegs, slotRegs, hONEs], hys, hds⟩, by simp [setRegs, slotRegs],
    by rw [hrel]; exact hTab, fun i => LevelTables7.y_nonneg hD hcap i, hdpos',
    by rw [hrel]; exact hmean, by rw [hpS, hpT, hpM]; exact hpF, ?_⟩
  simp only [Expr.size, priRegs, slotRegs, List.length_cons, List.length_nil]
  omega

/-- **Off the overflow event, `chainL_run` applies.** If the priority reader does not read
`2^w − 1` bits or more from the current position (`ω ∉ Bad (priR m) pos (2^w − 1)`), it succeeds
with a list `l` and a bit count `n` with `n + 1 < 2^w` — the hypotheses `hl`, `hn` of
`chainL_run`. -/
theorem good_of_not_bad {m pos : ℕ} {ω : ℕ → Bool} (hw : 1 ≤ w)
    (h : ω ∉ CountSamplerProgram.Bad (priR m) pos (2 ^ w - 1)) :
    ∃ l nb, priR m (shift pos ω) = some (l, nb) ∧ nb + 1 < 2 ^ w := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [CountSamplerProgram.Bad, Set.mem_ofPred_eq, not_le] at h
  rcases hr : priR m (shift pos ω) with _ | ⟨l, nb⟩
  · rw [bits_of_none hr] at h; exact absurd h (not_lt.2 le_top)
  · rw [bits_of_some hr] at h
    refine ⟨l, nb, rfl, ?_⟩
    have : nb < 2 ^ w - 1 := by exact_mod_cast h
    omega

/-- **The law of the chain's priorities.** The priorities `chainL` uses are those `priProg` stores
after the register load (the list `l` of `chainL_run`); their law is `priLaw m` up to the
overflow event, whose probability is at most `2m/N` (`LevelInputs.priProg_law`), and
`priLaw m` is the faithful `priorityLaw` (`LevelInputs.priFLaw_toMeasure`). -/
theorem chainL_priLaw (hw : 1 ≤ w) {m PB N : ℕ} (hN : N < 2 ^ w) (hN0 : N ≠ 0)
    (hPR : PB + m < 2 ^ w) (st : State) (l : List ℕ) :
    let s0 : State := { st with regs := setRegs st.regs (priRegs m PB) }
    (LevelInputs.priLaw m l ≤ coins (ProgOut w p priProg s0 (LevelInputs.priOut m PB) l) +
        coins (CountSamplerProgram.Bad (priR m) st.pos N) ∧
      coins (ProgOut w p priProg s0 (LevelInputs.priOut m PB) l) ≤
        LevelInputs.priLaw m l + coins (CountSamplerProgram.Bad (priR m) st.pos N)) ∧
      coins (CountSamplerProgram.Bad (priR m) st.pos N) ≤ 2 * m / N ∧
      (LevelInputs.priFLaw m).toMeasure = ExactMinCut.Section07.priorityLaw (E := Fin m) := by
  intro s0
  have := LevelInputs.priProg_law (p := p) hw hN hN0 hPR (st := s0)
    (by simp [s0, priRegs, setRegs]) (by simp [s0, priRegs, setRegs])
    (by simp [s0, priRegs, setRegs]) l
  exact ⟨this.1, this.2, LevelInputs.priFLaw_toMeasure m⟩

end ChainL

end

end ExactMinCut.Section10.LevelChain4

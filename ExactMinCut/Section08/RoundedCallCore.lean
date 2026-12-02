import Mathlib
import ExactMinCut.Section08.RoundedCallBuild
import ExactMinCut.Section08.RoundedCallGenFacts
import ExactMinCut.Section05.CappedSampling

/-!
# One rounded call's §8.2–8.3 core as one machine program

Paper reference: §8.2 (generating rounded occurrences) and §8.3 (recovering the forests). The
program

  `coreProg = genProg ; fixRegs ; buildProg ; recoverProg`

generates the occurrences of every original edge (`ExactMinCut.Section08.GenProgram.genProg`, exact §8.2 law), restores
the vertex count and the union–find block addresses (which the generator's registers overlap),
builds the key records of the occurrences and the initial-tree edges (`buildProg`), and runs the
recovery (`recoverProg`: multiple tables, key order, the `K` ordered passes, selection).

`coreProg_run`: whenever the §8.2 reader stops on the stream after `nb ≤ Nb` bits with per-edge
cells `L`, the program halts with

* register `160` = `selP G K qcap (evS ev ps) tm N`, the selected prefix length of the paper's
  rule (first complete physical time at which the last pass has at most `qcap` components),
* the selection flags `[accP G i (evS ev ps) r]` of every pass `i < K`,

where `N = |evts 0 L| + T`, the events `ev = evOf …` are the generated occurrences followed by the
`T` initial-tree edges, and `ps` is the total-key order; the cost is
`≤ 190 nb + 75 m + (100 N + 60) + recoverCost n N K D + 20`.
-/

namespace ExactMinCut.Section08.RoundedCall

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame ExactMinCut.Section08.RecoverSort
  ExactMinCut.Section08.RecoverPass ExactMinCut.Section08.GenSampler
  ExactMinCut.Section08.GenProgram Classical

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Restore `n, Z, P` (registers `0, 9, 10`) from `193, 194, 195`. -/
def fixRegs : Stmt :=
  .seq (.assign 0 (.reg 193)) (.seq (.assign 9 (.reg 194)) (.assign 10 (.reg 195)))

/-- **The core of one rounded call.** -/
def coreProg : Stmt := .seq genProg (.seq fixRegs (.seq buildProg recoverProg))

/-- An edge identifier as an edge of `Fin m`. -/
def fm (m : ℕ) [NeZero m] (x : ℕ) : Fin m := ⟨x % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- The events: the generated occurrences, then the initial-tree edges. -/
def evOf (m : ℕ) [NeZero m] (evl : List (ℕ × ℕ × ℕ)) (tl : ℕ → ℕ) (j : ℕ) : Event (Fin m) :=
  if j < evl.length then .occ (fm m (evl.getD j (0, 0, 0)).1)
  else .tree (fm m (tl (j - evl.length)))

/-- The `k` values. -/
def kkOf (evl : List (ℕ × ℕ × ℕ)) (D j : ℕ) : ℕ :=
  if j < evl.length then (evl.getD j (0, 0, 0)).2.2 else 2 * D

/-- The copy identifiers. -/
def cpOf (evl : List (ℕ × ℕ × ℕ)) (j : ℕ) : ℕ := if j < evl.length then j else j - evl.length

/-- The key registers: `2^r d_edge` for an occurrence, `κ_f` for an initial-tree edge. -/
def AOf (evl : List (ℕ × ℕ × ℕ)) (d : ℕ → ℝ) (kap : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < evl.length then 2 ^ (evl.getD j (0, 0, 0)).2.1 * d (evl.getD j (0, 0, 0)).1
  else kap (j - evl.length)

lemma genProg_noWrite {r : ℕ} (h : r = 23 ∨ r = 24 ∨ (100 ≤ r ∧ r ≤ 111) ∨ (190 ≤ r ∧ r ≤ 195)) :
    ¬ genProg.Writes r := by
  simp only [Stmt.Writes, ExactMinCut.Section08.GenProgram.genProg, ExactMinCut.Section08.GenProgram.edgeLoop, ExactMinCut.Section08.GenProgram.edgeBody,
    ExactMinCut.Section08.GenProgram.occLoop, ExactMinCut.Section08.GenProgram.occBody, ExactMinCut.Section08.GenProgram.occPre, ExactMinCut.Section08.GenProgram.occPost,
    ExactMinCut.Section08.GenProgram.dblLoop, ExactMinCut.Section08.GenProgram.dblBody, ExactMinCut.Section08.GenProgram.unifProg, ExactMinCut.Section08.GenProgram.unifLoop,
    ExactMinCut.Section08.GenProgram.unifBody, ExactMinCut.Section08.GenProgram.bitsLoop, ExactMinCut.Section08.GenProgram.bitsBody, ratioPoisProg, geomProg,
    geomLoop, coinProg, accBody, accLoop, accProg, roundProg, pois1Loop, pois1Prog, unitsBody,
    unitsLoop, thinBody, thinLoop, ExactMinCut.Section04.ratioLoop,
    ExactMinCut.Section04.ratioBody]
  intro hw; simp only [false_or, or_false] at hw; omega

lemma run_regs {s : Stmt} {st st' : State} {c : ℕ} (h : Run w p s st ω st' c) {r : ℕ}
    (hr : ¬ s.Writes r) : st'.regs r = st.regs r := by
  obtain ⟨k, hk⟩ := h; exact regs_frame r k s st _ st' c hk hr

lemma getD_mem {α : Type} {l : List α} {j : ℕ} (hj : j < l.length) (d : α) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

/-- The core's input registers (beyond the generator's). -/
structure CoreRegs (st : State) (n K D R AR TB OA AL AC P Z qcap TL T KA : ℕ) : Prop where
  r101 : st.regs 101 = K
  r102 : st.regs 102 = D
  r103 : st.regs 103 = R
  r104 : st.regs 104 = AR
  r105 : st.regs 105 = TB
  r106 : st.regs 106 = OA
  r107 : st.regs 107 = AL
  r108 : st.regs 108 = AC
  r110 : st.regs 110 = qcap
  r111 : st.regs 111 = D + 1
  r190 : st.regs 190 = TL
  r191 : st.regs 191 = T
  r192 : st.regs 192 = KA
  r193 : st.regs 193 = n
  r194 : st.regs 194 = Z
  r195 : st.regs 195 = P

/-- The core's layout (with `Nb` the bit budget of the generator, `T` the initial-tree size). -/
structure CoreLayout (w n m K D R TB OA AL AC P Z TL T KA E AR Nb : ℕ) : Prop where
  pl : PLayout w n m (Nb + T) K R OA AL AC P Z
  hTL : 2 * m ≤ TL
  hTE : TL + T ≤ E
  hER : E + 3 * Nb ≤ R
  hRw : R + 4 * (Nb + T) + 4 < 2 ^ w
  hKA : KA + T ≤ AR
  hAT : AR + Nb + T ≤ TB
  hTB : TB + (Nb + T) * D < 2 ^ w

set_option maxHeartbeats 3200000 in
/-- **The core of one rounded call, run.** -/
theorem coreProg_run (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA : ℕ} {y d : ℕ → ℝ} {kap : ℕ → ℝ}
    {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j) (hkap : ∀ t, 0 < kap t)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hD1 : 1 ≤ D)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK : 1 ≤ K) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t)
    {L : List (List (ℕ × ℕ))} {nb : ℕ} (hgen : genFrom y d b D 0 m (ExactMinCut.Section05.shift st0.pos ω) = some (L, nb))
    (hnb : nb ≤ Nb) :
    ∃ st' c, Run w p coreProg st0 ω st' c ∧
      c ≤ 190 * nb + 75 * m + 10 + (100 * ((evts 0 L).length + T) + 60) +
        recoverCost n ((evts 0 L).length + T) K D + 20 ∧
      (∀ i < K, ∀ r < (evts 0 L).length + T,
        st'.mem (AC + (i * ((evts 0 L).length + T) + r)) =
          ind (accP G i (evS (evOf m (evts 0 L) tl)
            (psOf (evOf m (evts 0 L) tl) (kkOf (evts 0 L) D) (cpOf (evts 0 L))
              (AOf (evts 0 L) d kap) ((evts 0 L).length + T))) r)) ∧
      st'.regs 160 = selP G K qcap (evS (evOf m (evts 0 L) tl)
          (psOf (evOf m (evts 0 L) tl) (kkOf (evts 0 L) D) (cpOf (evts 0 L))
            (AOf (evts 0 L) d kap) ((evts 0 L).length + T)))
        (tmOf (evOf m (evts 0 L) tl) (kkOf (evts 0 L) D) (cpOf (evts 0 L)) (AOf (evts 0 L) d kap)
          ((evts 0 L).length + T)) ((evts 0 L).length + T) := by
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  set evl := evts 0 L with hevl
  set No := evl.length
  obtain ⟨fL, fR, fB⟩ := genFrom_facts (y := y) (d := d) hb1 m 0 _ L nb hgen
  have hNo : No ≤ Nb := by have : 2 * No ≤ nb := fB; omega
  have hfac : ∀ e ∈ evl, e.1 < m ∧ D + 1 ≤ e.2.2 ∧ e.2.2 ≤ 2 * D := fun e he => by
    have := evts_facts L 0 fR e he; rw [fL] at this; omega
  have pl := hL.pl
  have hE2 := pl.hE; have hRO := pl.hR; have hOA := pl.hO; have hA' := pl.hA; have hC := pl.hC
  have hP := pl.hP; have hZ := pl.hZ
  have hTL := hL.hTL; have hTE := hL.hTE; have hER := hL.hER; have hRw := hL.hRw
  have hKA := hL.hKA; have hAT := hL.hAT; have hTB := hL.hTB
  -- 1. the generator
  obtain ⟨s1, c1, q1, hout, hArm, hmem1, hrm1, -, hc1⟩ := genProg_run (p := p) (by omega)
    hy hd hb hb1 hD hEN (by omega) hO hY hin hgen hnb
  have h25 : s1.regs 25 = No := by
    have := congrArg List.length hout; simpa [outEv] using this
  have hrd : ∀ s < No, readEv E s1 s = evl.getD s (0, 0, 0) := fun s hs => by
    rw [hevl, ← hout, outEv, getD_map_lt (by simpa [h25] using hs) _ 0,
      List.getD_eq_getElem _ _ (by simpa [h25] using hs), List.getElem_range]
  have g1 : ∀ r, (r = 23 ∨ r = 24 ∨ (100 ≤ r ∧ r ≤ 111) ∨ (190 ≤ r ∧ r ≤ 195)) →
      s1.regs r = st0.regs r := fun r h => run_regs q1 (genProg_noWrite h)
  -- 2. restore n, Z, P
  have q2a := run_assign (w := w) (p := p) (ω := ω) (r := 0) (st := s1) (e := .reg 193) (v := n)
    (by simp [Expr.eval, g1 193 (by omega), hR.r193])
  set s2a := setR s1 0 n
  have q2b := run_assign (w := w) (p := p) (ω := ω) (r := 9) (st := s2a) (e := .reg 194) (v := Z)
    (by simp [s2a, setR, Expr.eval, g1 194 (by omega), hR.r194])
  set s2b := setR s2a 9 Z
  have q2c := run_assign (w := w) (p := p) (ω := ω) (r := 10) (st := s2b) (e := .reg 195) (v := P)
    (by simp [s2b, s2a, setR, Expr.eval, g1 195 (by omega), hR.r195])
  set s2 := setR s2b 10 P
  have q2 : Run w p fixRegs s1 ω s2 _ := q2a.seq (q2b.seq q2c)
  have g2 : ∀ r, r ≠ 0 → r ≠ 9 → r ≠ 10 → s2.regs r = s1.regs r := fun r a b c => by
    simp [s2, s2b, s2a, setR, Function.update_of_ne a, Function.update_of_ne b,
      Function.update_of_ne c]
  have gR : ∀ r, (r = 23 ∨ r = 24 ∨ (100 ≤ r ∧ r ≤ 111) ∨ (190 ≤ r ∧ r ≤ 195)) →
      s2.regs r = st0.regs r := fun r h => by
    rw [g2 r (by omega) (by omega) (by omega), g1 r h]
  have m2 : s2.mem = s1.mem := by simp [s2, s2b, s2a, setR]
  have rm2 : s2.rmem = s1.rmem := by simp [s2, s2b, s2a, setR]
  -- 3. the records
  obtain ⟨s3, c3, q3, hc3, M3, RM3, h100, rg3, -⟩ := buildProg_run (p := p) (ω := ω)
    (E := E) (No := No) (R := R) (AR := AR) (D := D) (TL := TL) (T := T) (KA := KA) hw1 s2
    (by rw [gR 23 (by omega), hin.r23]) (by rw [g2 25 (by omega) (by omega) (by omega), h25])
    (by rw [gR 103 (by omega), hR.r103]) (by rw [gR 24 (by omega), hin.r24])
    (by rw [gR 102 (by omega), hR.r102]) (by rw [gR 190 (by omega), hR.r190])
    (by rw [gR 191 (by omega), hR.r191]) (by rw [gR 192 (by omega), hR.r192])
    (by omega) (by omega) (by omega) hD (by omega) (by omega) (Or.inl (by omega))
  have g3 : ∀ r, (r = 0 ∨ r = 9 ∨ r = 10 ∨ (101 ≤ r ∧ r ≤ 111)) → s3.regs r = s2.regs r :=
    fun r h => rg3 r (by unfold ScrB; omega)
  have memAt : ∀ j < No + T, ∀ f < 4, s3.mem (R + (4 * j + f)) =
      if j < No then gOcc s2.mem E j f else gTree s2.mem TL D (j - No) f := fun j hj f hf => by
    rw [M3]
    by_cases hjN : j < No
    · rw [ite_eq_left hjN, blk_out _ _ _ _ (Or.inl (by omega)), blk_at _ _ _ _ hjN hf]
    · rw [ite_eq_right hjN, show R + (4 * j + f) = R + 4 * No + (4 * (j - No) + f) by omega,
        blk_at _ _ _ _ (by omega) hf]
  have hrdE : ∀ j < No, s2.mem (E + 3 * j) = (evl.getD j (0, 0, 0)).1 ∧
      s2.mem (E + 3 * j + 2) = (evl.getD j (0, 0, 0)).2.2 := fun j hj => by
    rw [← hrd j hj, m2]; exact ⟨rfl, rfl⟩
  have hfj : ∀ j < No, (evl.getD j (0, 0, 0)).1 < m ∧ D + 1 ≤ (evl.getD j (0, 0, 0)).2.2 ∧
      (evl.getD j (0, 0, 0)).2.2 ≤ 2 * D := fun j hj => hfac _ (getD_mem hj _)
  have htl2 : ∀ t < T, s2.mem (TL + t) = tl t := fun t ht => by
    rw [m2, hmem1 _ (by omega)]; exact (htl t ht).1
  set ev := evOf m evl tl
  set kk := kkOf evl D
  set cp := cpOf evl
  set A := AOf evl d kap
  have hRD : RecData G ev kk cp A (No + T) D R AR s3 := by
    refine ⟨edgesIn_congr hE (fun a ha => ?_), fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
      fun j hj => ?_, fun x hx => ?_, fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [M3, blk_out _ _ _ _ (Or.inl (by omega)), blk_out _ _ _ _ (Or.inl (by omega)), m2,
        hmem1 _ (by omega)]
    · rw [show R + 4 * j = R + (4 * j + 0) by omega, memAt j hj 0 (by omega)]
      by_cases hjN : j < No
      · simp [hjN, gOcc, ev, evOf, No, kindN]
      · simp [hjN, gTree, ev, evOf, No, kindN]
    · rw [memAt j hj 1 (by omega)]
      by_cases hjN : j < No
      · simp only [hjN, ↓reduceIte, gOcc]
        simp only [ev, evOf, show j < evl.length from hjN, ↓reduceIte, Event.edge, fm]
        rw [(hrdE j hjN).1, Nat.mod_eq_of_lt (hfj j hjN).1]; simp
      · simp only [hjN, ↓reduceIte, gTree]
        simp only [ev, evOf, show ¬ j < evl.length from hjN, ↓reduceIte, Event.edge, fm]
        rw [htl2 _ (by omega), Nat.mod_eq_of_lt (htl _ (by omega)).2]; simp [No]
    · rw [memAt j hj 2 (by omega)]
      by_cases hjN : j < No
      · simp only [hjN, ↓reduceIte, gOcc, kk, kkOf, show j < evl.length from hjN]
        rw [(hrdE j hjN).2]; simp
      · simp [hjN, gTree, kk, kkOf, No]
    · rw [memAt j hj 3 (by omega)]
      by_cases hjN : j < No
      · simp [hjN, gOcc, cp, cpOf, No]
      · simp [hjN, gTree, cp, cpOf, No]
    · rw [RM3, rm2]
      by_cases hxN : x < No
      · simp only [rcp]; rw [ite_eq_right (by omega), hArm x hxN]
        simp only [A, AOf, show x < evl.length from hxN, ↓reduceIte]; rfl
      · simp only [rcp]; rw [ite_eq_left (by omega), hrm1 _ (by omega),
          show KA + (AR + x - (AR + No)) = KA + (x - No) by omega, hka _ (by omega)]
        simp [A, AOf, show ¬ x < evl.length from hxN, No]
    · simp only [A, AOf]; split_ifs
      · exact mul_pos (pow_pos (by norm_num) _) (hd _)
      · exact hkap _
    · by_cases hjN : j < No
      · simp only [kk, kkOf, show j < evl.length from hjN, ↓reduceIte]; exact (hfj j hjN).2.1
      · simp only [kk, kkOf, show ¬ j < evl.length from hjN, ↓reduceIte]; omega
    · by_cases hjN : j < No
      · simp only [kk, kkOf, show j < evl.length from hjN, ↓reduceIte]; exact (hfj j hjN).2.2
      · simp only [kk, kkOf, show ¬ j < evl.length from hjN, ↓reduceIte]; omega
  have hRR : RecRegs s3 n (No + T) K D R AR TB OA AL AC P Z qcap := by
    refine ⟨?_, ?_, ?_, h100, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g3 0 (by omega)]; simp [s2, s2b, s2a, setR]
    · rw [g3 9 (by omega)]; simp [s2, s2b, s2a, setR]
    · rw [g3 10 (by omega)]; simp [s2, setR]
    · rw [g3 101 (by omega), gR 101 (by omega), hR.r101]
    · rw [g3 102 (by omega), gR 102 (by omega), hR.r102]
    · rw [g3 103 (by omega), gR 103 (by omega), hR.r103]
    · rw [g3 104 (by omega), gR 104 (by omega), hR.r104]
    · rw [g3 105 (by omega), gR 105 (by omega), hR.r105]
    · rw [g3 106 (by omega), gR 106 (by omega), hR.r106]
    · rw [g3 107 (by omega), gR 107 (by omega), hR.r107]
    · rw [g3 108 (by omega), gR 108 (by omega), hR.r108]
    · rw [g3 110 (by omega), gR 110 (by omega), hR.r110]
    · rw [g3 111 (by omega), gR 111 (by omega), hR.r111]
  have hKN : K * (No + T) ≤ K * (Nb + T) := Nat.mul_le_mul_left K (by omega)
  have hND : (No + T) * D ≤ (Nb + T) * D := Nat.mul_le_mul_right D (by omega)
  have hPL : PLayout w n m (No + T) K R OA AL AC P Z :=
    ⟨pl.hE, by omega, by omega, by omega, by omega, pl.hP, pl.hZ, pl.hK, pl.hw⟩
  -- 4. the recovery
  obtain ⟨s4, c4, q4, hc4, hacc, h160, -, -⟩ := recoverProg_run (p := p) (ω := ω) hw G hPL
    (by omega) (by omega) hK s3 hRR hRD
  refine ⟨s4, _, q1.seq (q2.seq (q3.seq q4)), ?_, hacc, h160⟩
  simp only [Expr.size] at hc1 hc3 hc4 ⊢
  omega

end

end ExactMinCut.Section08.RoundedCall

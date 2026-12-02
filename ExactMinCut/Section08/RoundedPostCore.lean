import Mathlib
import ExactMinCut.Section08.RoundedPost

/-!
# The rounded-call core, exporting what the §8.3 extraction reads

`coreProgL_run'` is `RoundedCall.coreProgL_run` with additional conclusions: the sorted order at
`OA + r`, the record edges at `R + 4j + 1`, `N` in register `100`, the edge array of `G` below
`2m`, and the stream position after the generator's bits. The register and stream frames of the
later stages are syntactic: `wB r s = false` (no `assign`/`flip`/`call` to `r`) and
`flB s = false` (no `flip`/`call`) are checked by evaluation (`decide`).
-/

namespace ExactMinCut.Section08.RoundedCall

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame ExactMinCut.Section08.RecoverSort
  ExactMinCut.Section08.RecoverPass ExactMinCut.Section08.RecoverSelect
  ExactMinCut.Section08.GenSampler ExactMinCut.Section08.GenProgram
  ExactMinCut.Section08.RoundedOrder Classical

/-! ### Syntactic frames by evaluation -/

/-- Does the statement write word register `r` (assign, flip or call)? -/
def wB (r : ℕ) : Stmt → Bool
  | .assign r' _ => r' == r
  | .seq s t => wB r s || wB r t
  | .cond _ s t => wB r s || wB r t
  | .loop _ b => wB r b
  | .call r' _ _ => r' == r
  | .flip r' => r' == r
  | _ => false

lemma not_writes_of {r : ℕ} : ∀ {s : Stmt}, wB r s = false → ¬ s.Writes r
  | .nop, _ => by simp [Stmt.Writes]
  | .assign r' _, h => by simp [wB] at h; simp [Stmt.Writes, h]
  | .rassign _ _, _ => by simp [Stmt.Writes]
  | .store _ _, _ => by simp [Stmt.Writes]
  | .rstore _ _, _ => by simp [Stmt.Writes]
  | .flip r', h => by simp [wB] at h; simp [Stmt.Writes, h]
  | .seq s t, h => by
    simp only [wB, Bool.or_eq_false_iff] at h
    simp only [Stmt.Writes, not_or]; exact ⟨not_writes_of h.1, not_writes_of h.2⟩
  | .cond _ s t, h => by
    simp only [wB, Bool.or_eq_false_iff] at h
    simp only [Stmt.Writes, not_or]; exact ⟨not_writes_of h.1, not_writes_of h.2⟩
  | .loop _ b, h => by simp only [wB] at h; simp only [Stmt.Writes]; exact not_writes_of h
  | .call r' _ _, h => by simp [wB] at h; simp [Stmt.Writes, h]
  | .ret _, _ => by simp [Stmt.Writes]

/-- Does the statement contain a `flip` or a `call`? -/
def flB : Stmt → Bool
  | .flip _ => true
  | .call _ _ _ => true
  | .seq s t => flB s || flB t
  | .cond _ s t => flB s || flB t
  | .loop _ b => flB b
  | _ => false

lemma noFl_of : ∀ {s : Stmt}, flB s = false → NoFl s
  | .nop, _ => trivial
  | .assign _ _, _ => trivial
  | .rassign _ _, _ => trivial
  | .store _ _, _ => trivial
  | .rstore _ _, _ => trivial
  | .flip _, h => by simp [flB] at h
  | .seq s t, h => by
    simp only [flB, Bool.or_eq_false_iff] at h; exact ⟨noFl_of h.1, noFl_of h.2⟩
  | .cond _ s t, h => by
    simp only [flB, Bool.or_eq_false_iff] at h; exact ⟨noFl_of h.1, noFl_of h.2⟩
  | .loop _ b, h => (noFl_of (s := b) h : NoFl b)
  | .call _ _ _, h => by simp [flB] at h
  | .ret _, _ => trivial

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

set_option maxHeartbeats 3200000 in
/-- **The core, run, with the data the extraction reads.** Same as `coreProgL_run`, also
exporting the sorted order at `OA`, the record edges at `R + 4j + 1`, `N` in register `100`,
the edge array and the stream position. -/
theorem coreProgL_run' (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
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
    ∃ st' c, Run w p coreProgL st0 ω st' c ∧
      c ≤ 190 * nb + 75 * m + 10 + (100 * ((evts 0 L).length + T) + 60) +
        recoverCostL n ((evts 0 L).length + T) K D + 20 ∧
      (∀ i < K, ∀ r < (evts 0 L).length + T,
        st'.mem (AC + (i * ((evts 0 L).length + T) + r)) =
          ind (accP G i (evS (evOf m (evts 0 L) tl)
            (psOf (evOf m (evts 0 L) tl) (kkOf (evts 0 L) D) (cpOf (evts 0 L))
              (AOf (evts 0 L) d kap) ((evts 0 L).length + T))) r)) ∧
      st'.regs 160 = selP G K qcap (evS (evOf m (evts 0 L) tl)
          (psOf (evOf m (evts 0 L) tl) (kkOf (evts 0 L) D) (cpOf (evts 0 L))
            (AOf (evts 0 L) d kap) ((evts 0 L).length + T)))
        (tmOf (evOf m (evts 0 L) tl) (kkOf (evts 0 L) D) (cpOf (evts 0 L)) (AOf (evts 0 L) d kap)
          ((evts 0 L).length + T)) ((evts 0 L).length + T) ∧
      (∀ r < (evts 0 L).length + T,
        st'.mem (OA + r) = psOf (evOf m (evts 0 L) tl) (kkOf (evts 0 L) D) (cpOf (evts 0 L))
            (AOf (evts 0 L) d kap) ((evts 0 L).length + T) r ∧
          psOf (evOf m (evts 0 L) tl) (kkOf (evts 0 L) D) (cpOf (evts 0 L))
            (AOf (evts 0 L) d kap) ((evts 0 L).length + T) r < (evts 0 L).length + T) ∧
      (∀ j < (evts 0 L).length + T,
        st'.mem (R + (4 * j + 1)) = edOf (evOf m (evts 0 L) tl) j) ∧
      st'.regs 100 = (evts 0 L).length + T ∧ EdgesIn G st'.mem ∧ st'.pos = st0.pos + nb := by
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
  obtain ⟨s1, c1, q1, hout, hArm, hmem1, hrm1, hpos1, hc1⟩ := genProg_run (p := p) (by omega)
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
  obtain ⟨s4, c4, q4, hc4, hacc, h160, hord4, hlo4⟩ := recoverProgL_run (p := p) (ω := ω) hw G hPL
    (by omega) (by omega) hK s3 hRR hRD
  have h100' : s4.regs 100 = No + T := by
    rw [run_regs q4 (not_writes_of (by decide : wB 100 recoverProgL = false)), h100]
  have hp4 : s4.pos = st0.pos + nb := by
    rw [Run.pos_eq q4 (noFl_of (by decide : flB recoverProgL = false)),
      Run.pos_eq q3 (noFl_of (by decide : flB buildProg = false)),
      Run.pos_eq q2 (noFl_of (by decide : flB fixRegs = false)), hpos1]
  refine ⟨s4, _, q1.seq (q2.seq (q3.seq q4)), ?_, hacc, h160, hord4,
    fun j hj => by rw [hlo4 _ (by omega)]; exact hRD.edge j hj, h100',
    edgesIn_congr hRD.edges (fun a ha => hlo4 a (by omega)), hp4⟩
  simp only [Expr.size] at hc1 hc3 hc4 ⊢
  omega


end

end ExactMinCut.Section08.RoundedCall

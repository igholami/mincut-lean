import Mathlib
import ExactMinCut.Section08.RoundedOrder
import ExactMinCut.Section08.RoundedCallCore

/-!
# One rounded call's §8.2–8.3 core with the `O(N log N)` merge-sort ordering

Paper reference: §8.2–8.3 and Lemma 8.4. Same as `RoundedCallCore`/`RoundedCallRecover`, with the
quadratic ranking sort `sortProg` replaced by the merge sort `RoundedOrder.msortProg`
(`msortProg_run`: the same sorted layout `OA + r ↦ pos key N r`, cost `msortCost N =
⌈log₂ N⌉ (370 N + 40) + 16 N + 20`; scratch buffer `[AL, AL + N)`, which the passes initialise
themselves):

  `recoverProgL = tabProg ; msortProg ; passProg ; selProg`,
  `coreProgL = genProg ; fixRegs ; buildProg ; recoverProgL`.

`recoverProgL_run` and `coreProgL_run` have exactly the conclusions of `recoverProg_run` and
`coreProg_run` (selection flags of every pass, the selected prefix length in register `160`), with
`recoverCostL n N K D = N(41D + 30) + 7 + msortCost N + passCost n N K + 120N + 203`, which is
`O(ND + N log N + K(N + n) log n)`: the `N²` term is gone. The union–find passes still cost
`O(log n)` per event (`posCost n = 28 ⌊log₂ n⌋ + 150`), so this is **not** the paper's
`O(K(N + n))` of Lemma 8.4 (KKT minimum spanning trees, no sort).
-/

namespace ExactMinCut.Section08.RoundedCall

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame ExactMinCut.Section08.RecoverSort
  ExactMinCut.Section08.RecoverPass ExactMinCut.Section08.RecoverSelect
  ExactMinCut.Section08.GenSampler ExactMinCut.Section08.GenProgram
  ExactMinCut.Section08.RoundedOrder Classical

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-- **The recovery with the merge-sort ordering.** -/
def recoverProgL : Stmt := .seq tabProg (.seq msortProg (.seq passProg selProg))

/-- Its cost bound. -/
def recoverCostL (n N K D : ℕ) : ℕ :=
  N * (41 * D + 30) + 7 + msortCost N + passCost n N K + (120 * N + 200) + 3

set_option maxHeartbeats 1600000 in
/-- **The recovery with the merge-sort ordering, run.** -/
theorem recoverProgL_run (hw : 3 ≤ w) (G : Multigraph (Fin n) (Fin m)) {ev : ℕ → Event (Fin m)}
    {kk cp : ℕ → ℕ} {A : ℕ → ℝ} {N K D R RA TB OA AL AC P Z qcap : ℕ}
    (hL : PLayout w n m N K R OA AL AC P Z) (hT : TB + N * D < 2 ^ w) (hRA : RA + N ≤ TB)
    (hK : 1 ≤ K) (st : State) (hR : RecRegs st n N K D R RA TB OA AL AC P Z qcap)
    (hD : RecData G ev kk cp A N D R RA st) :
    ∃ st' c, Run w p recoverProgL st ω st' c ∧ c ≤ recoverCostL n N K D ∧
      (∀ i < K, ∀ r < N,
        st'.mem (AC + (i * N + r)) = ind (accP G i (evS ev (psOf ev kk cp A N)) r)) ∧
      st'.regs 160 = selP G K qcap (evS ev (psOf ev kk cp A N)) (tmOf ev kk cp A N) N ∧
      (∀ r < N, st'.mem (OA + r) = psOf ev kk cp A N r ∧ psOf ev kk cp A N r < N) ∧
      (∀ a, a < OA → st'.mem a = st.mem a) := by
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hE := hL.hE; have hRO := hL.hR; have hOA := hL.hO; have hA' := hL.hA; have hC := hL.hC
  have hP := hL.hP; have hZ := hL.hZ; have hKw := hL.hK
  have hN : N < 2 ^ w := by omega
  set kd := kdOf ev
  set ed := edOf ev
  set ps := psOf ev kk cp A N
  -- 1. the multiple tables
  obtain ⟨s1, c1, q1, htab, hrm1, hm1, hrg1, hc1⟩ := tabProg_run (p := p) (ω := ω) (A := A) hw1 hN
    hT hRA st ⟨hR.r100, hR.r102, hR.r104, hR.r105⟩ hD.areg
  have rg1 : ∀ r, (r < 120 ∨ 122 < r) → s1.regs r = st.regs r := fun r hr =>
    hrg1 r (by omega) (by omega) (by omega)
  -- 2. the sort
  have hcmp1 : CmpRegs s1 N D R TB :=
    ⟨by rw [rg1 100 (by omega), hR.r100], by rw [rg1 102 (by omega), hR.r102],
     by rw [rg1 103 (by omega), hR.r103], by rw [rg1 105 (by omega), hR.r105],
     by rw [rg1 111 (by omega), hR.r111]⟩
  have hsin1 : SortIn s1 N D R TB kd ed kk cp A :=
    ⟨fun j hj => by
        rw [hm1]; exact ⟨hD.kind j hj, hD.edge j hj, hD.kkv j hj, hD.cpv j hj⟩,
     htab, hD.kk_lo, hD.kk_hi, hD.A_pos⟩
  obtain ⟨s2, c2, q2, hc2, hord, hm2, hrm2, hrg2⟩ := msortProg_run (p := p) (ω := ω) hw
    ⟨hRO, hOA, by omega, hT⟩ s1 ⟨hcmp1, by rw [rg1 106 (by omega), hR.r106],
      by rw [rg1 107 (by omega), hR.r107]⟩ hsin1
  have hkey : Function.Injective (keyM kd ed kk cp A) := keyR_inj (qOf kk A) kd ed cp
  have hps : ∀ r < N, ps r < N := fun r hr => (pos_spec hkey hr).1
  have rg2 : ∀ r, (r < 120 ∨ (139 < r ∧ r < 170) ∨ 177 < r) → s2.regs r = st.regs r :=
    fun r hr => by rw [hrg2 r (by omega) (by omega), rg1 r (by omega)]
  have mlo2 : ∀ a, a < OA → s2.mem a = st.mem a := fun a ha => by
    rw [hm2 a (Or.inl ha) (Or.inl (by omega)), hm1]
  -- 3. the passes
  have hB : BaseIn G ev ps N R OA s2.mem :=
    ⟨edgesIn_congr hD.edges (fun a ha => mlo2 a (by omega)),
     fun j hj => by rw [mlo2 _ (by omega)]; exact hD.kind j hj,
     fun j hj => by rw [mlo2 _ (by omega)]; exact hD.edge j hj,
     fun r hr => hord r hr, hps⟩
  have hPR : ∀ i, PRegs (setR s2 150 i) n N K R OA AL AC P Z i := fun i => by
    have g : ∀ x, x ≠ 150 → (setR s2 150 i).regs x = s2.regs x := fun x hx => by
      simp [setR, Function.update_of_ne hx]
    exact ⟨by rw [g 0 (by omega), rg2 0 (by omega), hR.r0],
      by rw [g 9 (by omega), rg2 9 (by omega), hR.r9],
      by rw [g 10 (by omega), rg2 10 (by omega), hR.r10],
      by rw [g 100 (by omega), rg2 100 (by omega), hR.r100],
      by rw [g 101 (by omega), rg2 101 (by omega), hR.r101],
      by rw [g 103 (by omega), rg2 103 (by omega), hR.r103],
      by rw [g 106 (by omega), rg2 106 (by omega), hR.r106],
      by rw [g 107 (by omega), rg2 107 (by omega), hR.r107],
      by rw [g 108 (by omega), rg2 108 (by omega), hR.r108],
      by simp [setR]⟩
  obtain ⟨s3, c3, q3, hc3, hacc, hm3, hrg3⟩ := passProg_run (p := p) (ω := ω) G hL s2 hB hPR
  have hrm3 : s3.rmem = s2.rmem := Run.rmem_eq q3 noRs_passProg
  have rg3 : ∀ x, ¬ ScrP x → x ≠ 150 → (x < 120 ∨ (139 < x ∧ x < 170) ∨ 177 < x) →
      s3.regs x = st.regs x :=
    fun x h1 h2 h3 => by rw [hrg3 x h1 h2, rg2 x h3]
  have nscr : ∀ x, (x = 0 ∨ (100 ≤ x ∧ x ≤ 111)) → ¬ ScrP x := fun x hx => by
    unfold ScrP; omega
  have mlo3 : ∀ a, a < AL → s3.mem a = s2.mem a := fun a ha => hm3 a (Or.inl ha)
  -- 4. the selection
  have hsel : SelIn (w := w) s3 N D R TB OA kd ed kk cp A ps :=
    ⟨⟨by rw [rg3 100 (nscr _ (by omega)) (by omega) (by omega), hR.r100],
      by rw [rg3 102 (nscr _ (by omega)) (by omega) (by omega), hR.r102],
      by rw [rg3 103 (nscr _ (by omega)) (by omega) (by omega), hR.r103],
      by rw [rg3 105 (nscr _ (by omega)) (by omega) (by omega), hR.r105],
      by rw [rg3 111 (nscr _ (by omega)) (by omega) (by omega), hR.r111]⟩,
     by rw [rg3 106 (nscr _ (by omega)) (by omega) (by omega), hR.r106],
     ⟨fun j hj => by
        rw [mlo3 _ (by omega), mlo3 _ (by omega), mlo3 _ (by omega), mlo3 _ (by omega),
          mlo2 _ (by omega), mlo2 _ (by omega), mlo2 _ (by omega), mlo2 _ (by omega)]
        exact ⟨hD.kind j hj, hD.edge j hj, hD.kkv j hj, hD.cpv j hj⟩,
      by rw [hrm3, hrm2]; exact htab, hD.kk_lo, hD.kk_hi, hD.A_pos⟩,
     fun r hr => by rw [mlo3 _ (by omega)]; exact hord r hr, hps, by omega, by omega, hT⟩
  have hmono : ∀ r, 1 ≤ r → r < N → qOf kk A (ps (r - 1)) ≤ qOf kk A (ps r) := fun r _ hr =>
    tmS_mono (q := qOf kk A) (kd := kd) (ed := ed) (cp := cp) (N := N) (Nat.sub_le r 1) hr
  obtain ⟨s4, c4, q4, hc4, h160, hm4, -, -⟩ := selProg_run (p := p) (ω := ω) (E := evS ev ps)
    hw G s3 hsel (by rw [rg3 0 (nscr _ (by omega)) (by omega) (by omega), hR.r0])
    (by rw [rg3 101 (nscr _ (by omega)) (by omega) (by omega), hR.r101])
    (by rw [rg3 108 (nscr _ (by omega)) (by omega) (by omega), hR.r108])
    (by rw [rg3 110 (nscr _ (by omega)) (by omega) (by omega), hR.r110]) hK hKw (by omega)
    (by omega) (fun r hr => hacc (K - 1) (by omega) r hr) hmono
  refine ⟨s4, _, q1.seq (q2.seq (q3.seq q4)), ?_, fun i hi r hr => by rw [hm4]; exact hacc i hi r hr,
    h160, fun r hr => ⟨by rw [hm4, mlo3 _ (by omega)]; exact hord r hr, hps r hr⟩,
    fun a ha => by rw [hm4, mlo3 _ (by omega), mlo2 a ha]⟩
  unfold recoverCostL; omega


/-- **The core of one rounded call with the merge-sort ordering.** -/
def coreProgL : Stmt := .seq genProg (.seq fixRegs (.seq buildProg recoverProgL))

set_option maxHeartbeats 3200000 in
/-- **The core with the merge-sort ordering, run.** -/
theorem coreProgL_run (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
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
  obtain ⟨s4, c4, q4, hc4, hacc, h160, -, -⟩ := recoverProgL_run (p := p) (ω := ω) hw G hPL
    (by omega) (by omega) hK s3 hRR hRD
  refine ⟨s4, _, q1.seq (q2.seq (q3.seq q4)), ?_, hacc, h160⟩
  simp only [Expr.size] at hc1 hc3 hc4 ⊢
  omega


end

end ExactMinCut.Section08.RoundedCall

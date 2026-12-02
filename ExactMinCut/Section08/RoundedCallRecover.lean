import Mathlib
import ExactMinCut.Section08.RecoverSelect

/-!
# §8.3 recovery as one machine program

Paper reference: §8.3 and Lemma 8.4. This file composes the verified stages of the recovery into
one program

  `recoverProg = tabProg ; sortProg ; passProg ; selProg`

(multiple tables `uA`, ordering by the total keys, the `K` ordered passes, selection of the first
complete physical time meeting the component bound), and proves its run theorem
(`recoverProg_run`): from the event records and the edge array, the program halts with

* the selection flags `[accP G i evS r]` of every pass `i < K` at every sorted position `r < N`,
* register `160` = `selP G K qcap evS tm N`, the selected prefix length,

where `evS = ev ∘ pos` lists the events in total-key order and `tm r` is the physical time (up to
the factor `L/(2D)`) at sorted position `r`.

**Cost.** `≤ N(41D + 30) + N(204N + 30) + passCost n N K + 120N + 230`. The ordering stage is the
quadratic ranking sort (`RecoverSort.sortProg_run`) and every pass uses union–find without path
compression (`O(log n)` per event), so this is `O(ND + N² + K(N + n) log n)`, **not** the paper's
`O(K(N + n))` (Lemma 8.4 uses the KKT MST per pass, no sort). See `recoverCost`.
-/

namespace ExactMinCut.Section08.RoundedCall

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame ExactMinCut.Section08.RecoverSort
  ExactMinCut.Section08.RecoverPass ExactMinCut.Section08.RecoverSelect Classical

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-- **The recovery program.** -/
def recoverProg : Stmt := .seq tabProg (.seq sortProg (.seq passProg selProg))

/-- The cost bound of the recovery. -/
def recoverCost (n N K D : ℕ) : ℕ :=
  N * (41 * D + 30) + 7 + (N * (204 * N + 30) + 7) + passCost n N K + (120 * N + 200) + 3

/-- The input registers of the recovery. -/
structure RecRegs (st : State) (n N K D R RA TB OA AL AC P Z qcap : ℕ) : Prop where
  r0 : st.regs 0 = n
  r9 : st.regs 9 = Z
  r10 : st.regs 10 = P
  r100 : st.regs 100 = N
  r101 : st.regs 101 = K
  r102 : st.regs 102 = D
  r103 : st.regs 103 = R
  r104 : st.regs 104 = RA
  r105 : st.regs 105 = TB
  r106 : st.regs 106 = OA
  r107 : st.regs 107 = AL
  r108 : st.regs 108 = AC
  r110 : st.regs 110 = qcap
  r111 : st.regs 111 = D + 1

/-- The input data of the recovery: edge array, event records (kind, edge, `k`, copy), key
registers `A` in real memory. -/
structure RecData (G : Multigraph (Fin n) (Fin m)) (ev : ℕ → Event (Fin m)) (kk cp : ℕ → ℕ)
    (A : ℕ → ℝ) (N D R RA : ℕ) (st : State) : Prop where
  edges : EdgesIn G st.mem
  kind : ∀ j < N, st.mem (R + 4 * j) = kindN (ev j)
  edge : ∀ j < N, st.mem (R + (4 * j + 1)) = ((ev j).edge : ℕ)
  kkv : ∀ j < N, st.mem (R + (4 * j + 2)) = kk j
  cpv : ∀ j < N, st.mem (R + (4 * j + 3)) = cp j
  areg : ∀ x < N, st.rmem (RA + x) = A x
  A_pos : ∀ j, 0 < A j
  kk_lo : ∀ j < N, D + 1 ≤ kk j
  kk_hi : ∀ j < N, kk j ≤ 2 * D

/-- The record kinds as a function. -/
def kdOf (ev : ℕ → Event (Fin m)) (j : ℕ) : ℕ := kindN (ev j)

/-- The record edges as a function. -/
def edOf (ev : ℕ → Event (Fin m)) (j : ℕ) : ℕ := ((ev j).edge : ℕ)

/-- The sorted order of the records. -/
def psOf (ev : ℕ → Event (Fin m)) (kk cp : ℕ → ℕ) (A : ℕ → ℝ) (N : ℕ) : ℕ → ℕ :=
  pos (keyM (kdOf ev) (edOf ev) kk cp A) N

/-- The physical time (up to `L/(2D)`) at each sorted position. -/
def tmOf (ev : ℕ → Event (Fin m)) (kk cp : ℕ → ℕ) (A : ℕ → ℝ) (N : ℕ) (r : ℕ) : ℝ :=
  qOf kk A (psOf ev kk cp A N r)

lemma edgesIn_congr {G : Multigraph (Fin n) (Fin m)} {M M' : ℕ → ℕ} (h : EdgesIn G M)
    (hM : ∀ a, a < 2 * m → M' a = M a) : EdgesIn G M' := fun j => by
  have hj := j.isLt
  rw [hM _ (by omega), hM _ (by omega)]; exact h j

lemma noRs_passProg : NoRs passProg := by
  simp [NoRs, passProg, passInit, passLoop, pPass, rLoop, pBody, pUnion, pAct, RunProgram.fill,
    UnionFind.prep, UnionFind.unionP, UnionFind.findP, UnionFind.attach]

set_option maxHeartbeats 1600000 in
/-- **The recovery, run.** -/
theorem recoverProg_run (hw : 3 ≤ w) (G : Multigraph (Fin n) (Fin m)) {ev : ℕ → Event (Fin m)}
    {kk cp : ℕ → ℕ} {A : ℕ → ℝ} {N K D R RA TB OA AL AC P Z qcap : ℕ}
    (hL : PLayout w n m N K R OA AL AC P Z) (hT : TB + N * D < 2 ^ w) (hRA : RA + N ≤ TB)
    (hK : 1 ≤ K) (st : State) (hR : RecRegs st n N K D R RA TB OA AL AC P Z qcap)
    (hD : RecData G ev kk cp A N D R RA st) :
    ∃ st' c, Run w p recoverProg st ω st' c ∧ c ≤ recoverCost n N K D ∧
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
  obtain ⟨s2, c2, q2, hc2, hord, hm2, hrm2, hrg2⟩ := sortProg_run (p := p) (ω := ω) hw
    ⟨hN, hRO, by omega, hT⟩ s1 hcmp1 (by rw [rg1 106 (by omega), hR.r106]) hsin1
  have hkey : Function.Injective (keyM kd ed kk cp A) := keyR_inj (qOf kk A) kd ed cp
  have hps : ∀ r < N, ps r < N := fun r hr => (pos_spec hkey hr).1
  have rg2 : ∀ r, (r < 120 ∨ 139 < r) → s2.regs r = st.regs r := fun r hr => by
    rw [hrg2 r (by omega), rg1 r (by omega)]
  have mlo2 : ∀ a, a < OA → s2.mem a = st.mem a := fun a ha => by
    rw [hm2 a (Or.inl ha), hm1]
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
  have rg3 : ∀ x, ¬ ScrP x → x ≠ 150 → (x < 120 ∨ 139 < x) → s3.regs x = st.regs x :=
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
  unfold recoverCost; omega

end

end ExactMinCut.Section08.RoundedCall

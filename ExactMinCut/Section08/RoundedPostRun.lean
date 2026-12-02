import Mathlib
import ExactMinCut.Section08.RoundedPostCore
import ExactMinCut.Section10.LevelProgram

/-!
# One rounded call through the choice of `F`: core, uniform index, prefix extraction

Paper reference: §8.3, Algorithm "Recursive tree construction", steps 1–4: generate the
occurrences, order them, run the `K` ordered MST passes, select the first complete physical time
meeting the component bound in the last MST, "choose an index uniformly and take its MST prefix
as `F`".

`selProgF = coreProgL ; (r64 := K) ; uniProg ; extractProg`:
* `coreProgL` (`RoundedOrderCore`): generation, records, tables, merge sort, passes, selection;
* `uniProg` (`Section10.LevelProgram`): the index `I` uniform on `{0, …, K − 1}` from fresh fair
  bits (exact law `uniProg_law`);
* `extractProg` (`RoundedPost`): the edge flags of the prefix of `B_I`.

**`selProgF_run`**: on every bit stream where the generator stops within its budget
(`genFrom … = some (L, nb)`) and the index reader stops (`uniformU K B … = some (I, nI)` on the
bits after the generator's), the program halts with `I < K` and the flag array at `OUT` equal to
the indicator of **`F = forest G I (pre evS sel)`** (`selF`), the prefix of the `I`-th ordered MST
`B_I` through the selected position `sel = selP …`; cost `≤` the core's bound
`+ 40 nI + 14 m + 30 N + 40`.
-/

namespace ExactMinCut.Section08.RoundedCall

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame ExactMinCut.Section08.RecoverSort
  ExactMinCut.Section08.RecoverPass ExactMinCut.Section08.RecoverSelect
  ExactMinCut.Section08.GenSampler ExactMinCut.Section08.GenProgram
  ExactMinCut.Section08.RoundedOrder ExactMinCut.Section05 Classical

noncomputable section

/-- The events of a run (occurrences then initial-tree edges), in record order. -/
def evR (m : ℕ) [NeZero m] (L : List (List (ℕ × ℕ))) (tl : ℕ → ℕ) : ℕ → Event (Fin m) :=
  evOf m (evts 0 L) tl

/-- The sorted order of the records. -/
def psR (m : ℕ) [NeZero m] (D T : ℕ) (L : List (List (ℕ × ℕ))) (tl : ℕ → ℕ) (d kap : ℕ → ℝ) : ℕ → ℕ :=
  psOf (evR m L tl) (kkOf (evts 0 L) D) (cpOf (evts 0 L)) (AOf (evts 0 L) d kap)
    ((evts 0 L).length + T)

/-- The selected prefix length. -/
def selR {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m)) (K qcap D T : ℕ) (L : List (List (ℕ × ℕ)))
    (tl : ℕ → ℕ) (d kap : ℕ → ℝ) : ℕ :=
  selP G K qcap (evS (evR m L tl) (psR m D T L tl d kap))
    (tmOf (evR m L tl) (kkOf (evts 0 L) D) (cpOf (evts 0 L)) (AOf (evts 0 L) d kap)
      ((evts 0 L).length + T)) ((evts 0 L).length + T)

/-- **The forest `F`**: the prefix of the `I`-th ordered MST through the selected position. -/
def selF {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m)) (K qcap D T : ℕ) (L : List (List (ℕ × ℕ)))
    (tl : ℕ → ℕ) (d kap : ℕ → ℝ) (I : ℕ) : Finset (Fin m) :=
  forest G I (pre (evS (evR m L tl) (psR m D T L tl d kap)) (selR G K qcap D T L tl d kap))

/-- The steps after the core. -/
def postProg : Stmt :=
  .seq (.assign 64 (.reg 101)) (.seq ExactMinCut.Section10.LevelProgram.uniProg RoundedPost.extractProg)

/-- **One rounded call through the choice of `F`.** -/
def selProgF : Stmt := .seq coreProgL postProg

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

lemma run_ofL {s : Stmt} {st st' : State} {c : ℕ}
    (h : ExactMinCut.Model.Programs.LinLCA.Run w p ω s st st' c) : Run w p s st ω st' c := h

set_option maxHeartbeats 3200000 in
/-- **One rounded call through the choice of `F`, run.** -/
theorem selProgF_run (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA B OUT : ℕ} {y d : ℕ → ℝ} {kap : ℕ → ℝ}
    {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j) (hkap : ∀ t, 0 < kap t)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hD1 : 1 ≤ D)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK : 1 ≤ K) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B) (hOUT : Z + n ≤ OUT) (hOUTw : OUT + m + 2 < 2 ^ w)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (h65 : st0.regs 65 = B) (h196 : st0.regs 196 = m) (h197 : st0.regs 197 = OUT)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t)
    {L : List (List (ℕ × ℕ))} {nb : ℕ} (hgen : genFrom y d b D 0 m (shift st0.pos ω) = some (L, nb))
    (hnb : nb ≤ Nb) {I nI : ℕ}
    (hU : ExactMinCut.Section10.LevelProgram.uniformU K B (shift (st0.pos + nb) ω) = some (I, nI)) :
    ∃ st' c, Run w p selProgF st0 ω st' c ∧ I < K ∧
      (∀ e : Fin m, st'.mem (OUT + e) = ind (e ∈ selF G K qcap D T L tl d kap I)) ∧
      EdgesIn G st'.mem ∧
      c ≤ 190 * nb + 75 * m + 10 + (100 * ((evts 0 L).length + T) + 60) +
        recoverCostL n ((evts 0 L).length + T) K D + 20 +
        (40 * nI + 14 * m + 30 * ((evts 0 L).length + T) + 50) := by
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h4 : 4 < 2 ^ w := by
    calc 4 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  obtain ⟨-, -, fB⟩ := genFrom_facts (y := y) (d := d) hb1 m 0 _ L nb hgen
  set N := (evts 0 L).length + T with hN
  have hNb : N ≤ Nb + T := by omega
  have pl := hL.pl
  -- 1. the core
  obtain ⟨s1, c1, q1, hc1, hacc, h160, hord, hed, h100, hE1, hp1⟩ :=
    coreProgL_run' (p := p) (ω := ω) hw G hy hd hkap hb hb1 hD hD1 hEN hAN hO hY hK hL hin hR hE
      htl hka hgen hnb
  have fr : ∀ r, wB r coreProgL = false → s1.regs r = st0.regs r := fun r h =>
    run_regs q1 (not_writes_of h)
  have g101 : s1.regs 101 = K := by rw [fr 101 (by decide), hR.r101]
  -- 2. r64 := K
  have q2 := Run.assign (w := w) (p := p) (r := 64) (ω := ω) (st := s1) (e := .reg 101) (v := K)
    (by simp [Expr.eval, g101])
  set s2 : State := { s1 with regs := Function.update s1.regs 64 K }
  have g2 : ∀ r, r ≠ 64 → s2.regs r = s1.regs r := fun r h => by
    simp [s2, Function.update_of_ne h]
  -- 3. the index
  obtain ⟨s3, c3, q3, h60, hp3, hc3, hf3⟩ := ExactMinCut.Section10.LevelProgram.uni_run (p := p) (ω := ω) (K := K)
    (B := B) (by omega) hBw hB1 (st := s2) (by simp [s2])
    (by rw [g2 65 (by omega), fr 65 (by decide), h65]) (by simpa [s2, hp1] using hU)
  have hIK : I < K := ExactMinCut.Section10.LevelProgram.uniformU_lt hU
  have g3 : ∀ r, (r < 60 ∨ 64 < r) → s3.regs r = s1.regs r := fun r h => by
    rw [hf3.regs r (by unfold ExactMinCut.Section10.LevelProgram.uniW; omega), g2 r (by omega)]
  have hm3 : s3.mem = s1.mem := by rw [hf3.mem]
  -- 4. the extraction
  set ev := evR m L tl
  set ps := psR m D T L tl d kap
  set sel := selR G K qcap D T L tl d kap
  have hsel : sel ≤ N := selP_le G _ _ _ _ _
  have hKN : (I + 1) * N ≤ K * N := Nat.mul_le_mul_right _ (by omega)
  have hKN' : K * N ≤ K * (Nb + T) := Nat.mul_le_mul_left _ hNb
  have hC := pl.hC; have hP := pl.hP; have hRO := pl.hR; have hOA := pl.hO; have hA := pl.hA
  have hE2 := pl.hE
  have hEx : RoundedPost.ExIn (w := w) s3 m N I sel AC OA R OUT (accP G I (evS ev ps)) ps
      (edOf ev) :=
    { r60 := h60
      r100 := by rw [g3 100 (by omega), h100]
      r103 := by rw [g3 103 (by omega), fr 103 (by decide), hR.r103]
      r106 := by rw [g3 106 (by omega), fr 106 (by decide), hR.r106]
      r108 := by rw [g3 108 (by omega), fr 108 (by decide), hR.r108]
      r160 := by rw [g3 160 (by omega), h160]; rfl
      r196 := by rw [g3 196 (by omega), fr 196 (by decide), h196]
      r197 := by rw [g3 197 (by omega), fr 197 (by decide), h197]
      flag := fun r hr => by
        rw [hm3, add_assoc]; exact hacc I hIK r (by omega)
      ord := fun r hr => by rw [hm3]; exact hord r (by omega)
      edge := fun j hj => ⟨by rw [hm3]; exact hed j hj, by simp [edOf]⟩
      hsel := hsel
      hAC := by nlinarith
      hOA := by omega
      hR := by omega
      hw := hOUTw
      h4 := h4 }
  obtain ⟨s4, c4, q4, hout, hlo, -, -, -, hc4⟩ :=
    RoundedPost.extract_run (w := w) (p := p) (ω := ω) s3 hEx
  refine ⟨s4, _, q1.seq (q2.seq (q3.seq (run_ofL q4))), hIK, fun e => ?_, ?_, ?_⟩
  · rw [hout e e.isLt]
    simp only [ind]
    congr 1
    exact propext (RoundedPost.mk_forest G I ev ps sel e)
  · exact edgesIn_congr (by rw [← hm3] at hE1; exact hE1) (fun a ha => hlo a (Or.inl (by omega)))
  · rw [← hN] at hc1
    simp only [Expr.size] at hc3 ⊢
    omega

end

end ExactMinCut.Section08.RoundedCall

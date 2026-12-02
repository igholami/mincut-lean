import Mathlib
import ExactMinCut.Section08.RoundedWire
import ExactMinCut.Section08.RoundedLink6

/-!
# One rounded call through the contraction: run, output law, faithful law, expected cost

Paper reference: §8.2–8.3 (Algorithm "Recursive tree construction", steps 1–4) and §10.1 (the
recursive call on `G / F`).

`callProg = selProgF ; contrStage`: the §8.2 generation, the ordering, the `K` ordered MST passes,
the selection, the uniform index and the prefix extraction (`RoundedPostRun.selProgF`), then the
contraction stage (`RoundedWire.contrStage`).

The output is read as the partition of the vertices given by the normalised labels at `Nl`
(`outR`: the pairs of vertices with equal labels); by `LevelContract.quotient_equiv` the stored graph
at `Q` is the quotient by this partition, so the partition determines the stored graph up to vertex
renaming.

* **`callProg_refines`**: on every stream where the bits of the call (`selReader`) stop within
  `Nb`, the program halts with `LevelOut G (selF … L I) Nl Q` (labels onto `0…c−1`, fibres the
  components of `F`, the quotient edge array at `Q`), output partition `jR G F` (the relation
  `G.Joined F`), cost `≤ 190 · bits + selFL L + contrCost n m + 1`.
* **`callProg_law`**: for every relation `R`, `P[machine outputs R]` and
  `P_{L ∼ genLaw, I ∼ unif}[jR G (selF L I) = R]` differ by at most `P[Bad]` (reading `≥ Nb + 1`
  bits).
* **`callProg_faithful`**: with the registers encoding the faithful history (`InstR`), the spanning
  initial tree and the generator masses `y_j/d_j = c_j A_j` (`0` for loops), the second probability
  is the faithful aggregated step's: `∫ K⁻¹ ∑_{i<K} [jR G (forest G i (selListAllO …)) = R]
  d lowLaw(paperMean G.cap A D)`, the integrand of `AggStep.algOuterAgg_apply` for a fixed history.
* **`callProg_cost`**: on the complement of `Bad`, the expected cost is at most
  `190 (genBits + E[index bits]) + ∑_L genLaw(L) (selFL L + contrCost n m + 1)`.
-/

namespace ExactMinCut.Section08.RoundedWire

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverSort ExactMinCut.Section08.GenSampler
  ExactMinCut.Section08.GenProgram ExactMinCut.Section08.RoundedCall
  ExactMinCut.Section08.UnionFind ExactMinCut.Section05 ExactMinCut.Section10.LevelProgram
  ExactMinCut.Section09 ExactMinCut.Section09.AllCells ExactMinCut.StopMain ExactMinCut.OrderMain
  Classical
open scoped ENNReal NNReal

noncomputable section

/-- **One rounded call through the contraction.** -/
def callProg (n m OUT Ev P Z A T Lab Mp Nl Q : ℕ) : Stmt :=
  .seq selProgF (contrStage n m OUT Ev P Z A T Lab Mp Nl Q)

/-- The partition output by the machine: pairs of vertices with equal normalised labels. -/
def outR (n Nl : ℕ) (st : State) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun xy => st.mem (Nl + xy.1) = st.mem (Nl + xy.2)

/-- The partition of the components of `F`. -/
def jR {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (F : Finset (Fin m)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun xy => G.Joined F xy.1 xy.2

lemma outR_of_levelOut {n m Nl Q : ℕ} {G : Multigraph (Fin n) (Fin m)} {F : Finset (Fin m)}
    {st : State} (h : Section10.LevelContract.LevelOut G F Nl Q st) : outR n Nl st = jR G F := by
  obtain ⟨c, π, -, hNl, -, hfib, -⟩ := h
  ext xy
  simp only [outR, jR, Finset.mem_filter, Finset.mem_univ, true_and, hNl]
  rw [← hfib, Fin.val_eq_val]

variable {w : ℕ} {p : Program}

set_option maxHeartbeats 1600000 in
/-- **Per stream.** -/
theorem callProg_refines (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA B OUT Ev P' Z' A' T' Lab Mp Nl Q : ℕ}
    {y d : ℕ → ℝ} {kap : ℕ → ℝ}
    {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j) (hkap : ∀ t, 0 < kap t)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w) (hD1 : 1 ≤ D)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK : 1 ≤ K) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B) (hOUT : Z + n ≤ OUT) (hOUTw : OUT + m + 2 < 2 ^ w)
    (hW : WLay w n m OUT Ev P' Z' A' T' Lab Mp Nl Q)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (h65 : st0.regs 65 = B) (h196 : st0.regs 196 = m) (h197 : st0.regs 197 = OUT)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t) (ω : ℕ → Bool) (L : List (List (ℕ × ℕ)))
    (I k : ℕ) (hr : selReader y d b D m K B (shift st0.pos ω) = some ((L, I), k))
    (hk : k < Nb + 1) :
    ∃ st' c, Run w p (callProg n m OUT Ev P' Z' A' T' Lab Mp Nl Q) st0 ω st' c ∧ I < K ∧
      Section10.LevelContract.LevelOut G (selF G K qcap D T L tl d kap I) Nl Q st' ∧
      outR n Nl st' = jR G (selF G K qcap D T L tl d kap I) ∧
      c ≤ 190 * k + (selFL n m K D T L + contrCost n m + 1) := by
  obtain ⟨nb, nI, hg, hu, rfl⟩ := selReader_eq_some.1 hr
  rw [shift_shift] at hu
  obtain ⟨st1, c1, hrun1, hIK, hout, hE1, hc1⟩ := selProgF_run (p := p) (ω := ω) hw G hy hd hkap
    hb hb1 hD hD1 hEN hAN hO hY hK hL hBw hB1 hOUT hOUTw hin hR h65 h196 h197 hE htl hka hg
    (by omega) hu
  obtain ⟨st2, c2, hrun2, hlo, hc2⟩ := contrStage_run (p := p) (ω := ω) G
    (selF G K qcap D T L tl d kap I) hW hE1 hout
  refine ⟨st2, c1 + c2 + 1, hrun1.seq hrun2, hIK, hlo, outR_of_levelOut hlo, ?_⟩
  unfold selFL coreFL at *
  omega

set_option maxHeartbeats 1600000 in
/-- **The output law of one rounded call through the contraction.** For every vertex relation
`R` (as a set of pairs), `P[the machine's output partition is R]` and
`P_{L ∼ genLaw, I ∼ unif}[jR G (selF L I) = R]` differ by at most the probability of reading at
least `Nb + 1` bits. -/
theorem callProg_law (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA B OUT Ev P' Z' A' T' Lab Mp Nl Q : ℕ}
    [NeZero D] {y d : ℕ → ℝ} {kap : ℕ → ℝ} {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hkap : ∀ t, 0 < kap t) (hD1' : D ≤ 2 ^ b)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK0 : 0 < K) (hKB : K ≤ 2 ^ B) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B) (hOUT : Z + n ≤ OUT) (hOUTw : OUT + m + 2 < 2 ^ w)
    (hW : WLay w n m OUT Ev P' Z' A' T' Lab Mp Nl Q)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (h65 : st0.regs 65 = B) (h196 : st0.regs 196 = m) (h197 : st0.regs 197 = OUT)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t) (Rel : Finset (Fin n × Fin n)) :
    let μR := (selLaw (fun j => (y j / d j).toNNReal) D m K hK0).map
      (fun x => jR G (selF G K qcap D T x.1 tl d kap x.2))
    let r := Reader.map (fun x => jR G (selF G K qcap D T x.1 tl d kap x.2))
      (selReader y d b D m K B)
    μR Rel ≤ coins (ProgOut w p (callProg n m OUT Ev P' Z' A' T' Lab Mp Nl Q) st0 (outR n Nl) Rel) +
        coins (Bad r st0.pos (Nb + 1)) ∧
      coins (ProgOut w p (callProg n m OUT Ev P' Z' A' T' Lab Mp Nl Q) st0 (outR n Nl) Rel) ≤
        μR Rel + coins (Bad r st0.pos (Nb + 1)) := by
  intro μR r
  have hm : ∀ j, ((fun j => (y j / d j).toNNReal) j : ℝ) = y j / d j := fun j =>
    Real.coe_toNNReal _ (div_nonneg (hy j) (hd j).le)
  have hlaw : r.HasLaw μR :=
    hasLaw_map _ (hasLaw_selReader hy hd _ hm hD1' m hK0 hKB)
  refine law_of_runs hlaw (fun ω a k hr hk => ?_) Rel
  obtain ⟨⟨L, I⟩, hr', rfl⟩ := map_eq_some.1 hr
  obtain ⟨st', c, hrun, -, -, hout, -⟩ := callProg_refines (p := p) hw G hy hd hkap hb hb1 hD
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne D)) hEN hAN hO hY hK0 hL hBw hB1 hOUT hOUTw hW hin hR
    h65 h196 h197 hE htl hka ω L I k hr' hk
  exact ⟨st', c, hrun, hout⟩

/-- The law of the output partition, as an expectation over the generator and the index. -/
lemma map_selLaw_apply {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m)) (mm : ℕ → ℝ≥0)
    (D : ℕ) [NeZero D] (K qcap T : ℕ) (hK0 : 0 < K) (tl : ℕ → ℕ) (d kap : ℕ → ℝ)
    (Rel : Finset (Fin n × Fin n)) :
    ((selLaw mm D m K hK0).map (fun x => jR G (selF G K qcap D T x.1 tl d kap x.2))) Rel =
      ∑' x, selLaw mm D m K hK0 x *
        (fun (_ : ℕ) (F : Finset (Fin m)) => if jR G F = Rel then (1 : ℝ≥0∞) else 0) x.2
          (selF G K qcap D T x.1 tl d kap x.2) := by
  rw [PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases h : jR G (selF G K qcap D T x.1 tl d kap x.2) = Rel
  · simp [h]
  · have h' : ¬ Rel = jR G (selF G K qcap D T x.1 tl d kap x.2) := Ne.symm h
    simp [h, h']

/-- **The output partition has the faithful aggregated step's law** (fixed initial-tree history).
Under the instance hypotheses of `RoundedLink.rounded_call_law` (registers `InstR`, spanning initial
tree, generator masses `y_j/d_j = c_j A_j`, `0` on loops), the probability that the output
partition of `L ∼ genLaw`, `I ∼ unif` is `R` equals the faithful step's expectation of
`K⁻¹ ∑_{i<K} [jR G (forest G i (selListAllO …)) = R]`. Together with `callProg_law` the machine's
output partition has this law up to `P[Bad]`. -/
theorem callProg_faithful {n m : ℕ} [NeZero m] [Nonempty (Fin n)] (G : Multigraph (Fin n) (Fin m))
    (D : ℕ) [NeZero D] (K qcap : ℕ) (qc : ℝ) (hK : 1 ≤ K)
    (hq : ∀ k : ℕ, ((k : ℝ) - 1 < qc ↔ k ≤ qcap)) (hq1 : 1 ≤ qcap)
    {A τ : Fin m → ℝ} {T : ℕ} {tl : ℕ → ℕ} {y d kap : ℕ → ℝ} {κ0 : ℝ} (hκ : 0 < κ0)
    (hI : RoundedLink.InstR A τ D T tl d kap κ0)
    (hspan : ∀ u v, G.Joined (RoundedLink.TrOf T tl) u v)
    (hcap : ∀ a, 0 ≤ G.cap a)
    (hmm : ∀ a : Fin m, (fun j => (y j / d j).toNNReal) (a : ℕ) =
      if a ∈ AggStep.loops G then 0 else Real.toNNReal (G.cap a * A a))
    (Rel : Finset (Fin n × Fin n)) :
    ((selLaw (fun j => (y j / d j).toNNReal) D m K (by omega)).map
        (fun x => jR G (selF G K qcap D T x.1 tl d kap x.2))) Rel =
      ∫⁻ c, (K : ℝ≥0∞)⁻¹ * ∑ i : Fin K,
          (if jR G (forest G i (selListAllO RoundedLink.ordI RoundedLink.lstS RoundedLink.lstS G K qc
            (RoundedLink.ΓOf A D) (RoundedLink.TrOf T tl) τ
            (Bridge82.embP A D (AggStep.dropRows (AggStep.loops G) c)))) = Rel then (1 : ℝ≥0∞)
            else 0)
        ∂(TZero.lowLaw (Bridge82.paperMean G.cap A D)) := by
  rw [map_selLaw_apply]
  exact RoundedLink.rounded_call_law D G K qcap qc hK hq hq1 hκ hI hspan hcap (fun j => (y j / d j).toNNReal) hmm
    (fun _ F => if jR G F = Rel then (1 : ℝ≥0∞) else 0)

set_option maxHeartbeats 1600000 in
/-- **Expected cost of one rounded call through the contraction.** -/
theorem callProg_cost (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA B OUT Ev P' Z' A' T' Lab Mp Nl Q : ℕ}
    [NeZero D] {y d : ℕ → ℝ}
    {kap : ℕ → ℝ} {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hkap : ∀ t, 0 < kap t) (hD1' : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK0 : 0 < K) (hKB : K ≤ 2 ^ B) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B) (hOUT : Z + n ≤ OUT) (hOUTw : OUT + m + 2 < 2 ^ w)
    (hW : WLay w n m OUT Ev P' Z' A' T' Lab Mp Nl Q)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (h65 : st0.regs 65 = B) (h196 : st0.regs 196 = m) (h197 : st0.regs 197 = OUT)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t) :
    ∫⁻ ω, (Bad (selReader y d b D m K B) st0.pos (Nb + 1))ᶜ.indicator
        (haltCost w p (callProg n m OUT Ev P' Z' A' T' Lab Mp Nl Q) st0) ω ∂coins ≤
      190 * (genBits y d b m + EBits (uniformU K B)) +
        ∑' L, genLaw (fun j => (y j / d j).toNNReal) D 0 m L *
          ((selFL n m K D T L + contrCost n m + 1 : ℕ) : ℝ≥0∞) := by
  set mm : ℕ → ℝ≥0 := fun j => (y j / d j).toNNReal
  have hm : ∀ j, (mm j : ℝ) = y j / d j := fun j =>
    Real.coe_toNNReal _ (div_nonneg (hy j) (hd j).le)
  have hlaw := hasLaw_selReader hy hd mm hm hD1' m hK0 hKB
  have hRC : RefinesC w p (callProg n m OUT Ev P' Z' A' T' Lab Mp Nl Q) st0
      (selReader y d b D m K B) (Nb + 1) 190 0
      (fun x => (selFL n m K D T x.1 + contrCost n m + 1 : ℕ)) := by
    intro ω x k h hk
    obtain ⟨st', c, hr, -, -, -, hc⟩ := callProg_refines (p := p) hw G hy hd hkap hb hb1 hD
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne D)) hEN hAN hO hY hK0 hL hBw hB1 hOUT hOUTw hW hin hR
      h65 h196 h197 hE htl hka ω x.1 x.2 k h hk
    refine ⟨st', c, hr, ?_⟩
    have h' : (c : ℝ≥0∞) ≤ ((190 * k + 0 + (selFL n m K D T x.1 + contrCost n m + 1) : ℕ) :
        ℝ≥0∞) := by
      exact_mod_cast (by omega : c ≤ 190 * k + 0 + (selFL n m K D T x.1 + contrCost n m + 1))
    simpa using h'
  refine (refinesC_cost hlaw hRC).trans ?_
  have hEB : EBits (selReader y d b D m K B) ≤ genBits y d b m + EBits (uniformU K B) := by
    rw [selReader, EBits_bind (hasLaw_genFrom hy hd mm hm hD1' m 0)
      (fun _ => (hasLaw_map _ (hasLaw_uniformU hK0 hKB)).1)]
    simp_rw [EBits_map _ (hasLaw_uniformU hK0 hKB)]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    gcongr
    simpa [genBits] using EBits_genFrom hy hd hD1' hD2 m 0
  rw [tsum_selLaw_fst mm D m K hK0
    (fun L => ((selFL n m K D T L + contrCost n m + 1 : ℕ) : ℝ≥0∞))]
  simp only [Nat.cast_zero, add_zero]
  exact add_le_add (mul_le_mul' le_rfl hEB) le_rfl

end

end ExactMinCut.Section08.RoundedWire

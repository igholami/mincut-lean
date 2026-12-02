import Mathlib
import ExactMinCut.Section08.RoundedPostRun
import ExactMinCut.Section08.RoundedOrderExp

/-!
# One rounded call through the choice of `F`: output law and expected cost

Paper reference: §8.2–8.3 (Algorithm "Recursive tree construction", steps 1–4).

The bits read by `selProgF` (`RoundedPostRun`) are those of the reader
`selReader = genFrom … >>= fun L ↦ (L, ·) <$> uniformU K B`: the §8.2 generator, then the uniform
index on fresh bits. Its law is `selLaw = genLaw ⊗ uniform{0, …, K−1}` (`hasLaw_selReader`).

* **`selProgF_law`**: for every edge set `F`, the probability that the machine halts with the flag
  array of `F` at `OUT` equals the probability of `F = selF G … L I` with `L ∼ genLaw` (the §8.2
  cells of every original edge, independent Poisson counts) and `I` uniform, up to the event of
  reading at least `Nb + 1` bits (in both directions).
* **`selProgF_cost`**: on the complement of that event, the expected operation count is at most
  `190 (genBits + E[index bits]) + ∑_L genLaw(L) · (coreFL(L) + 14 m + 30 N(L) + 50)`, where
  `coreFL` is the core's per-outcome bound (`RoundedOrderExp`), and `E[index bits] ≤ 2B` when
  `2^B ≤ 2K` (`EBits_uniformU`).
-/

namespace ExactMinCut.Section08.RoundedCall

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverSort ExactMinCut.Section08.RecoverPass
  ExactMinCut.Section08.GenSampler ExactMinCut.Section08.GenProgram ExactMinCut.Section05
  ExactMinCut.Section10.LevelProgram Classical
open scoped ENNReal NNReal

noncomputable section

/-- The bits of one rounded call through the choice of `F`: generator, then index. -/
def selReader (y d : ℕ → ℝ) (b D m K B : ℕ) : Reader (List (List (ℕ × ℕ)) × ℕ) :=
  Reader.bind (genFrom y d b D 0 m) fun L => Reader.map (fun I => (L, I)) (uniformU K B)

lemma selReader_eq_some {y d : ℕ → ℝ} {b D m K B : ℕ} {ω : ℕ → Bool}
    {L : List (List (ℕ × ℕ))} {I k : ℕ} :
    selReader y d b D m K B ω = some ((L, I), k) ↔
      ∃ nb nI, genFrom y d b D 0 m ω = some (L, nb) ∧ uniformU K B (shift nb ω) = some (I, nI) ∧
        k = nb + nI := by
  unfold selReader
  rw [bind_eq_some]
  constructor
  · rintro ⟨L', nb, nI, h1, h2, rfl⟩
    obtain ⟨I', h3, h4⟩ := map_eq_some.1 h2
    simp only [Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨nb, nI, h1, h3, rfl⟩
  · rintro ⟨nb, nI, h1, h3, rfl⟩
    exact ⟨L, nb, nI, h1, map_eq_some.2 ⟨I, h3, rfl⟩, rfl⟩

/-- The law of the generator's cells and the index. -/
def selLaw (mm : ℕ → ℝ≥0) (D : ℕ) [NeZero D] (m K : ℕ) (hK0 : 0 < K) :
    PMF (List (List (ℕ × ℕ)) × ℕ) :=
  (genLaw mm D 0 m).bind fun L => (unifPMF K hK0).map fun I => (L, I)

theorem hasLaw_selReader {y d : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (mm : ℕ → ℝ≥0) (hm : ∀ j, (mm j : ℝ) = y j / d j) {b D : ℕ} [NeZero D] (hD : D ≤ 2 ^ b)
    (m : ℕ) {K B : ℕ} (hK0 : 0 < K) (hK : K ≤ 2 ^ B) :
    (selReader y d b D m K B).HasLaw (selLaw mm D m K hK0) :=
  hasLaw_bind (hasLaw_genFrom hy hd mm hm hD m 0) fun _ =>
    hasLaw_map _ (hasLaw_uniformU hK0 hK)

/-- The output of the machine: the set of flagged edges at `OUT`. -/
def outF (m OUT : ℕ) (st : State) : Finset (Fin m) :=
  Finset.univ.filter fun e : Fin m => st.mem (OUT + e) = 1

/-- **Law transfer without a cost term.** -/
theorem law_of_runs {w : ℕ} {p : Program} {α : Type} [Countable α] {s : Stmt} {st : State}
    {r : Reader α} {out : State → α} {N : ℕ} {μ : PMF α} (hr : r.HasLaw μ)
    (hR : ∀ ω a n, r (shift st.pos ω) = some (a, n) → n < N →
      ∃ st' c, Run w p s st ω st' c ∧ out st' = a) (a : α) :
    μ a ≤ coins (ProgOut w p s st out a) + coins (Bad r st.pos N) ∧
      coins (ProgOut w p s st out a) ≤ μ a + coins (Bad r st.pos N) := by
  have hpre : coins (shift st.pos ⁻¹' r.Out a) = μ a := by
    rw [coins_shift st.pos (measurableSet_Out hr.1 a), hr.2]
  constructor
  · rw [← hpre]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    obtain ⟨n, hn⟩ := hω
    by_cases hlt : n < N
    · obtain ⟨st', c, hrun, hout⟩ := hR ω a n hn hlt
      exact Or.inl ⟨st', c, hrun, hout⟩
    · refine Or.inr ?_
      by_contra hb
      obtain ⟨a', n', h', hn'⟩ := not_bad.1 hb
      rw [hn] at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'
      omega
  · rw [← hpre]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases hb : ω ∈ Bad r st.pos N
    · exact Or.inr hb
    · left
      obtain ⟨a', n, h', hn⟩ := not_bad.1 hb
      obtain ⟨st', c, hrun, hout⟩ := hR ω a' n h' hn
      obtain ⟨st'', c'', hrun', hout'⟩ := hω
      obtain ⟨rfl, -⟩ := hrun.unique hrun'
      rw [hout'] at hout
      exact ⟨n, hout ▸ h'⟩

variable {w : ℕ} {p : Program}

/-- The per-outcome cost after the generator's and the index's bits. -/
def selFL (n m K D T : ℕ) (L : List (List (ℕ × ℕ))) : ℕ :=
  coreFL n m K D T L + (14 * m + 30 * ((evts 0 L).length + T) + 50)

set_option maxHeartbeats 1600000 in
/-- **Per stream**: on every stream where `selReader` stops within `Nb` bits, the program halts
with output `selF … L I` at cost `≤ 190 · bits + selFL L`. -/
theorem selProgF_refines (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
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
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t) (ω : ℕ → Bool) (L : List (List (ℕ × ℕ)))
    (I k : ℕ) (hr : selReader y d b D m K B (shift st0.pos ω) = some ((L, I), k))
    (hk : k < Nb + 1) :
    ∃ st' c, Run w p selProgF st0 ω st' c ∧
      outF m OUT st' = selF G K qcap D T L tl d kap I ∧ c ≤ 190 * k + selFL n m K D T L := by
  obtain ⟨nb, nI, hg, hu, rfl⟩ := selReader_eq_some.1 hr
  rw [shift_shift] at hu
  obtain ⟨st', c, hrun, -, hout, -, hc⟩ := selProgF_run (p := p) (ω := ω) hw G hy hd hkap hb hb1
    hD hD1 hEN hAN hO hY hK hL hBw hB1 hOUT hOUTw hin hR h65 h196 h197 hE htl hka hg
    (by omega) hu
  refine ⟨st', c, hrun, ?_, ?_⟩
  · ext e
    simp only [outF, Finset.mem_filter, Finset.mem_univ, true_and, hout e, ind]
    split_ifs with h <;> simp [h]
  · unfold selFL coreFL; omega

set_option maxHeartbeats 1600000 in
/-- **The output law of one rounded call through the choice of `F`.** For every edge set `F`,
`P[machine outputs F]` and `P_{L ∼ genLaw, I ∼ unif}[selF L I = F]` differ by at most the
probability of reading at least `Nb + 1` bits. -/
theorem selProgF_law (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA B OUT : ℕ} [NeZero D] {y d : ℕ → ℝ}
    {kap : ℕ → ℝ} {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hkap : ∀ t, 0 < kap t) (hD1' : D ≤ 2 ^ b)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK0 : 0 < K) (hKB : K ≤ 2 ^ B) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B) (hOUT : Z + n ≤ OUT) (hOUTw : OUT + m + 2 < 2 ^ w)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (h65 : st0.regs 65 = B) (h196 : st0.regs 196 = m) (h197 : st0.regs 197 = OUT)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t) (F : Finset (Fin m)) :
    let μF := (selLaw (fun j => (y j / d j).toNNReal) D m K hK0).map
      (fun x => selF G K qcap D T x.1 tl d kap x.2)
    let r := Reader.map (fun x => selF G K qcap D T x.1 tl d kap x.2) (selReader y d b D m K B)
    μF F ≤ coins (ProgOut w p selProgF st0 (outF m OUT) F) + coins (Bad r st0.pos (Nb + 1)) ∧
      coins (ProgOut w p selProgF st0 (outF m OUT) F) ≤ μF F + coins (Bad r st0.pos (Nb + 1)) := by
  intro μF r
  have hm : ∀ j, ((fun j => (y j / d j).toNNReal) j : ℝ) = y j / d j := fun j =>
    Real.coe_toNNReal _ (div_nonneg (hy j) (hd j).le)
  have hlaw : r.HasLaw μF :=
    hasLaw_map _ (hasLaw_selReader hy hd _ hm hD1' m hK0 hKB)
  refine law_of_runs hlaw (fun ω a k hr hk => ?_) F
  obtain ⟨⟨L, I⟩, hr', rfl⟩ := map_eq_some.1 hr
  obtain ⟨st', c, hrun, hout, -⟩ := selProgF_refines (p := p) hw G hy hd hkap hb hb1 hD
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne D)) hEN hAN hO hY hK0 hL hBw hB1 hOUT hOUTw hin hR h65
    h196 h197 hE htl hka ω L I k hr' hk
  exact ⟨st', c, hrun, hout⟩

lemma tsum_selLaw_fst (mm : ℕ → ℝ≥0) (D : ℕ) [NeZero D] (m K : ℕ) (hK0 : 0 < K)
    (f : List (List (ℕ × ℕ)) → ℝ≥0∞) :
    ∑' x, selLaw mm D m K hK0 x * f x.1 = ∑' L, genLaw mm D 0 m L * f L := by
  simp only [selLaw, PMF.bind_apply, PMF.map_apply]
  refine (tsum_congr fun x => ?_).trans (b := ∑' x, ∑' L, genLaw mm D 0 m L *
      ∑' I, (if x = (L, I) then unifPMF K hK0 I * f L else 0)) ?_
  · rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun L => ?_
    rw [mul_assoc, ← ENNReal.tsum_mul_right]
    congr 1
    refine tsum_congr fun I => ?_
    split_ifs with h
    · rw [h]
    · simp
  rw [ENNReal.tsum_comm]
  congr 1; funext L
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm]
  simp_rw [tsum_ite_eq]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

set_option maxHeartbeats 1600000 in
/-- **Expected cost of one rounded call through the choice of `F`.** -/
theorem selProgF_cost (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA B OUT : ℕ} [NeZero D] {y d : ℕ → ℝ}
    {kap : ℕ → ℝ} {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hkap : ∀ t, 0 < kap t) (hD1' : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK0 : 0 < K) (hKB : K ≤ 2 ^ B) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B) (hOUT : Z + n ≤ OUT) (hOUTw : OUT + m + 2 < 2 ^ w)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (h65 : st0.regs 65 = B) (h196 : st0.regs 196 = m) (h197 : st0.regs 197 = OUT)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t) :
    ∫⁻ ω, (Bad (selReader y d b D m K B) st0.pos (Nb + 1))ᶜ.indicator
        (haltCost w p selProgF st0) ω ∂coins ≤
      190 * (genBits y d b m + EBits (uniformU K B)) +
        ∑' L, genLaw (fun j => (y j / d j).toNNReal) D 0 m L * (selFL n m K D T L : ℝ≥0∞) := by
  set mm : ℕ → ℝ≥0 := fun j => (y j / d j).toNNReal
  have hm : ∀ j, (mm j : ℝ) = y j / d j := fun j =>
    Real.coe_toNNReal _ (div_nonneg (hy j) (hd j).le)
  have hlaw := hasLaw_selReader hy hd mm hm hD1' m hK0 hKB
  have hRC : RefinesC w p selProgF st0 (selReader y d b D m K B) (Nb + 1) 190 0
      (fun x => (selFL n m K D T x.1 : ℝ≥0∞)) := by
    intro ω x k h hk
    obtain ⟨st', c, hr, -, hc⟩ := selProgF_refines (p := p) hw G hy hd hkap hb hb1 hD
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne D)) hEN hAN hO hY hK0 hL hBw hB1 hOUT hOUTw hin hR h65
      h196 h197 hE htl hka ω x.1 x.2 k h hk
    refine ⟨st', c, hr, ?_⟩
    have h' : (c : ℝ≥0∞) ≤ ((190 * k + 0 + selFL n m K D T x.1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : c ≤ 190 * k + 0 + selFL n m K D T x.1)
    simpa using h'
  refine (refinesC_cost hlaw hRC).trans ?_
  have hEB : EBits (selReader y d b D m K B) ≤ genBits y d b m + EBits (uniformU K B) := by
    rw [selReader, EBits_bind (hasLaw_genFrom hy hd mm hm hD1' m 0)
      (fun _ => (hasLaw_map _ (hasLaw_uniformU hK0 hKB)).1)]
    simp_rw [EBits_map _ (hasLaw_uniformU hK0 hKB)]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    gcongr
    simpa [genBits] using EBits_genFrom hy hd hD1' hD2 m 0
  rw [tsum_selLaw_fst mm D m K hK0 (fun L => (selFL n m K D T L : ℝ≥0∞))]
  simp only [Nat.cast_zero, add_zero]
  exact add_le_add (mul_le_mul' le_rfl hEB) le_rfl

end

end ExactMinCut.Section08.RoundedCall

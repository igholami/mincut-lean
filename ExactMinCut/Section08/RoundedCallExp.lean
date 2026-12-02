import Mathlib
import ExactMinCut.Section08.RoundedCallCore
import ExactMinCut.Section08.RoundedCallMoments

/-!
# Expected cost of one rounded call's §8.2–8.3 core

Paper reference: §8.2 (expected generation cost) and Lemma 8.4 ("… can be recovered in expected
`O(K(N + n))` work, conditional on the generated event list").

* `RefinesC`, `refinesC_cost`: a cost-refinement transfer with an output-dependent term. If a
  program, on every stream where a reader with law `μ` stops after `n < N` bits with output `a`,
  halts at cost `≤ A n + B + F a`, then its expected cost on the good event is
  `≤ A · EBits + B + ∑_a μ(a) F(a)`.
* `coreProg_cost`: for the core program `coreProg` (generation, record building, recovery),
  `E[cost; good] ≤ 190 · genBits + ∑_L genLaw(L) · F(L)` with
  `F(L) = 75 m + 100 (N_L) + recoverCost n N_L K D + 90`, `N_L = |evts 0 L| + T`: the expected
  generation cost plus the recovery cost **conditional on the generated event list**, integrated
  against the exact §8.2 law of that list.

**Status relative to the paper.** `recoverCost n N K D = O(N D + N² + K (N + n) log n)`: the key
order is a quadratic ranking sort and the passes use union–find without path compression. The
paper's Lemma 8.4 bound `O(K(N + n))` (KKT MST per pass, no sort) is therefore **not** obtained
here, and `RunningTime.lean`'s hypothesis `hRounded` is not discharged by this file.
-/

namespace ExactMinCut.Section08.RoundedCall

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Section09.CountSampler
  ExactMinCut.Section09.CountSampler.Reader ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section05 ExactMinCut.Section08.GenSampler ExactMinCut.Section08.GenProgram
  ExactMinCut.Graph ExactMinCut.Section08.RecoverPass Classical
open scoped ENNReal NNReal

noncomputable section

variable {w : ℕ} {p : Program}

variable (w p) in
/-- Cost refinement with an output-dependent term `F`. -/
def RefinesC {α : Type} (s : Stmt) (st : State) (r : Reader α) (N A B : ℕ) (F : α → ℝ≥0∞) :
    Prop :=
  ∀ ω a n, r (shift st.pos ω) = some (a, n) → n < N →
    ∃ st' c, Run w p s st ω st' c ∧ (c : ℝ≥0∞) ≤ A * n + B + F a

/-- **Cost transfer with an output-dependent term.** -/
theorem refinesC_cost {α : Type} [Countable α] {s : Stmt} {st : State} {r : Reader α}
    {N A B : ℕ} {F : α → ℝ≥0∞} {μ : PMF α} (hr : r.HasLaw μ) (hR : RefinesC w p s st r N A B F) :
    ∫⁻ ω, (Bad r st.pos N)ᶜ.indicator (haltCost w p s st) ω ∂coins ≤
      A * EBits r + B + ∑' a, μ a * F a := by
  set Gf : (ℕ → Bool) → ℝ≥0∞ := fun ω =>
    ∑' a, (shift st.pos ⁻¹' r.Out a).indicator (fun _ => F a) ω
  have hmS : ∀ a, MeasurableSet (shift st.pos ⁻¹' r.Out a) := fun a =>
    (measurable_shift st.pos) (measurableSet_Out hr.1 a)
  have hpt : ∀ ω, (Bad r st.pos N)ᶜ.indicator (haltCost w p s st) ω ≤
      A * r.bits (shift st.pos ω) + B + Gf ω := by
    intro ω
    by_cases hb : ω ∈ Bad r st.pos N
    · rw [Set.indicator_of_notMem (by simpa using hb)]; exact bot_le
    · rw [Set.indicator_of_mem hb]
      obtain ⟨a, n, h', hn⟩ := not_bad.1 hb
      obtain ⟨st', c, ⟨k, he⟩, hc⟩ := hR ω a n h' hn
      rw [haltCost_eq he, bits_of_some h']
      refine hc.trans (add_le_add le_rfl ?_)
      refine le_trans ?_ (ENNReal.le_tsum a)
      rw [Set.indicator_of_mem (show ω ∈ shift st.pos ⁻¹' r.Out a from ⟨n, h'⟩)]
  have hmb : Measurable fun ω => r.bits (shift st.pos ω) :=
    (measurable_bits hr.1).comp (measurable_shift st.pos)
  have hmG : Measurable Gf :=
    Measurable.tsum fun a => measurable_const.indicator (hmS a)
  have hG : ∫⁻ ω, Gf ω ∂coins = ∑' a, μ a * F a := by
    rw [lintegral_tsum fun a => (measurable_const.indicator (hmS a)).aemeasurable]
    congr 1; funext a
    rw [lintegral_indicator_const (hmS a), coins_shift st.pos (measurableSet_Out hr.1 a), hr.2,
      mul_comm]
  calc ∫⁻ ω, (Bad r st.pos N)ᶜ.indicator (haltCost w p s st) ω ∂coins
      ≤ ∫⁻ ω, (A * r.bits (shift st.pos ω) + B + Gf ω) ∂coins := lintegral_mono hpt
    _ = A * EBits r + B + ∑' a, μ a * F a := by
      rw [lintegral_add_right _ hmG, lintegral_add_right _ measurable_const,
        lintegral_const_mul _ hmb, lintegral_shift st.pos (measurable_bits hr.1), hG]
      simp [EBits]

/-- The conditional cost of the stages after generation, given the per-edge cells `L`. -/
def coreF (n m K D T : ℕ) (L : List (List (ℕ × ℕ))) : ℕ :=
  75 * m + 10 + (100 * ((evts 0 L).length + T) + 60) +
    recoverCost n ((evts 0 L).length + T) K D + 20

set_option maxHeartbeats 1600000 in
/-- **Expected cost of the core of one rounded call.** On the event that the generator reads
fewer than `Nb` bits, the expected cost is at most `190 · genBits` (expected generation bits) plus
the conditional cost of building and recovery integrated against the exact §8.2 law of the
generated list. -/
theorem coreProg_cost (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA : ℕ} [NeZero D] {y d : ℕ → ℝ}
    {kap : ℕ → ℝ} {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hkap : ∀ t, 0 < kap t) (hD1' : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK : 1 ≤ K) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t) :
    ∫⁻ ω, (Bad (genFrom y d b D 0 m) st0.pos Nb)ᶜ.indicator (haltCost w p coreProg st0) ω
        ∂coins ≤
      190 * genBits y d b m +
        ∑' L, genLaw (fun j => (y j / d j).toNNReal) D 0 m L * (coreF n m K D T L : ℝ≥0∞) := by
  set mm : ℕ → ℝ≥0 := fun j => (y j / d j).toNNReal
  have hm : ∀ j, (mm j : ℝ) = y j / d j := fun j =>
    Real.coe_toNNReal _ (div_nonneg (hy j) (hd j).le)
  have hlaw := hasLaw_genFrom hy hd mm hm hD1' m 0
  have hRC : RefinesC w p coreProg st0 (genFrom y d b D 0 m) Nb 190 0
      (fun L => (coreF n m K D T L : ℝ≥0∞)) := by
    intro ω L nb h hnb
    obtain ⟨st', c, hr, hc, -, -⟩ := coreProg_run (p := p) (ω := ω) hw G (kap := kap) (tl := tl)
      hy hd hkap hb hb1 hD (Nat.one_le_iff_ne_zero.2 (NeZero.ne D)) hEN hAN hO hY hK hL hin hR
      hE htl hka h hnb.le
    refine ⟨st', c, hr, ?_⟩
    have : c ≤ 190 * nb + 0 + coreF n m K D T L := by unfold coreF; omega
    have h' : (c : ℝ≥0∞) ≤ ((190 * nb + 0 + coreF n m K D T L : ℕ) : ℝ≥0∞) := by exact_mod_cast this
    simpa using h'
  refine (refinesC_cost hlaw hRC).trans ?_
  have hEB : EBits (genFrom y d b D 0 m) ≤ genBits y d b m := by
    simpa [genBits] using EBits_genFrom hy hd hD1' hD2 m 0
  simp only [Nat.cast_zero, add_zero]
  exact add_le_add (mul_le_mul' (by norm_num) hEB) le_rfl

/-- `coreF` in closed form: `A₀ + B₁ N + 204 N²`. -/
lemma coreF_eq (n m K D T : ℕ) (L : List (List (ℕ × ℕ))) :
    coreF n m K D T L = 75 * m + 351 + K * (26 * n + 49) +
      ((evts 0 L).length + T) * (41 * D + 292 + 12 * K + K * (posCost n + 4)) +
      204 * ((evts 0 L).length + T) ^ 2 := by
  simp only [coreF, recoverCost, passCost, pPassCost]; ring

set_option maxHeartbeats 1600000 in
/-- **Expected cost of the core, explicitly.** With `μ = ∑_j m_j` the expected number of generated
occurrences (`m_j = y_j/d_j`), the expected cost on the good event is at most
`190 · genBits + A₀ + B₁ (μ + T) + 204 (μ + μ² + 2Tμ + T²)` with
`A₀ = 75m + 351 + K(26n + 49)` and `B₁ = 41D + 292 + 12K + K(28 ⌊log₂ n⌋ + 154)`. -/
theorem coreProg_cost_explicit (hw : 3 ≤ w) {n m : ℕ} [NeZero m] (G : Multigraph (Fin n) (Fin m))
    {Y E AR b D O Nb K R TB OA AL AC P Z qcap TL T KA : ℕ} [NeZero D] {y d : ℕ → ℝ}
    {kap : ℕ → ℝ} {tl : ℕ → ℕ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j)
    (hkap : ∀ t, 0 < kap t) (hD1' : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D)
    (hb : 2 ^ b < 2 ^ w) (hb1 : 1 ≤ b) (hD : 2 * D < 2 ^ w)
    (hEN : E + 3 * Nb + 2 < 2 ^ w) (hAN : AR + Nb + T < 2 ^ w) (hO : O < AR) (hY : Y + 2 * m ≤ AR)
    (hK : 1 ≤ K) (hL : CoreLayout w n m K D R TB OA AL AC P Z TL T KA E AR Nb)
    {st0 : State} (hin : GenIn m Y E AR b D O y d st0)
    (hR : CoreRegs st0 n K D R AR TB OA AL AC P Z qcap TL T KA)
    (hE : EdgesIn G st0.mem) (htl : ∀ t < T, st0.mem (TL + t) = tl t ∧ tl t < m)
    (hka : ∀ t < T, st0.rmem (KA + t) = kap t) :
    ∫⁻ ω, (Bad (genFrom y d b D 0 m) st0.pos Nb)ᶜ.indicator (haltCost w p coreProg st0) ω
        ∂coins ≤
      190 * genBits y d b m +
        (((75 * m + 351 + K * (26 * n + 49) : ℕ) : ℝ≥0∞) +
          ((41 * D + 292 + 12 * K + K * (posCost n + 4) : ℕ) : ℝ≥0∞) *
            ((∑ j ∈ Finset.range m, (((y j / d j).toNNReal : ℝ≥0) : ℝ≥0∞)) + T) +
          204 * ((∑ j ∈ Finset.range m, (((y j / d j).toNNReal : ℝ≥0) : ℝ≥0∞)) +
            (∑ j ∈ Finset.range m, (((y j / d j).toNNReal : ℝ≥0) : ℝ≥0∞)) ^ 2 +
            2 * T * (∑ j ∈ Finset.range m, (((y j / d j).toNNReal : ℝ≥0) : ℝ≥0∞)) + (T : ℝ≥0∞) ^ 2))
    := by
  refine (coreProg_cost (p := p) hw G hy hd hkap hD1' hD2 hb hb1 hD hEN hAN hO hY hK hL hin hR hE
    htl hka).trans (add_le_add le_rfl (le_of_eq ?_))
  set mm : ℕ → ℝ≥0 := fun j => (y j / d j).toNNReal
  set μs := ∑ j ∈ Finset.range m, ((mm j : ℝ≥0) : ℝ≥0∞)
  obtain ⟨h1, h2⟩ := genLaw_moments mm D m 0
  simp only [zero_add] at h1 h2
  set A0 : ℝ≥0∞ := ((75 * m + 351 + K * (26 * n + 49) : ℕ) : ℝ≥0∞)
  set B1 : ℝ≥0∞ := ((41 * D + 292 + 12 * K + K * (posCost n + 4) : ℕ) : ℝ≥0∞)
  have e : ∀ L : List (List (ℕ × ℕ)), (coreF n m K D T L : ℝ≥0∞) =
      (A0 + B1 * T + 204 * (T : ℝ≥0∞) ^ 2) +
        ((B1 + 408 * T) * ((evts 0 L).length : ℝ≥0∞) +
          204 * (((evts 0 L).length : ℝ≥0∞) ^ 2)) := fun L => by
    rw [coreF_eq]; simp only [A0, B1]; push_cast; ring
  simp_rw [e]
  rw [tsum_pmf_add, tsum_pmf_const, tsum_pmf_add, tsum_pmf_smul, tsum_pmf_smul, h1, h2]
  ring

end

end ExactMinCut.Section08.RoundedCall

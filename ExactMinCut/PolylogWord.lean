import Mathlib
import ExactMinCut.MainTheoremPrep

/-!
# Polylogarithmic word size

Paper reference: §8.2 (the rounded grids `{A k/(2^r 2D)}`, horizon `t_M ∈ [2.002K/λ, 2.004K/λ]`),
§10 (word-RAM with `w = Θ(log n)`).

`MainTheoremRooting.machine_final_two_thirds_w0` needs `w ≥ w₀ = ⌈log₂(⌈75·B·∑_l X_l⌉ + 3)⌉`,
where `X_l` is the expected number of bits of level `l` at its horizon `t_l = horizonChoice`. This
file bounds `X_l` explicitly for the geometric grid and derives a logarithmic word size.

1. **Grid counting** (`level_window`, `gridSet_window`): a grid point of `gridSet A D` in `(t, x]`
   has dyadic level within `N` of any other such point, where `2^N ≥ 2x/t`. So these points lie in
   the image of a window of `(2N − 1)·D` pairs `(r, k)`.
2. **Batch count** (`jx_le`): on the grid `gridSet A D` (all edges), the number of batches in
   `(t, x]` is `jx ≤ 2·N·D + |Tr|`. The batch times are distinct points of `Tset`, which are grid
   points or tree times.
3. **Slot sums** (`sum_slots`, `slot_mean_sum`): the means of the `L = |E| + jx·|E|` slots of the
   lumped schedule sum to `∑_a c_a·lp_a ≤ c(E)·x` (`cumMean_grid`, `lastPt_spec`).
4. **One level** (`level_bits_le`, `level_events_le`, `lump_trees_le`, `slots_le`): expected bits
   `≤ B·(K·q₂(B))⁻¹ + 9·c(E)·x + 11·L`, and expected events `≤ L·|Tr| + c(E)·x` (for listings of
   length `|s|`), with `L ≤ m·(1 + 2ND + |Tr|)`.
5. **Logarithm arithmetic** (`clog_le_of_le_pow`, `wordThreshold_le_log`): `75·B·∑X + 4 ≤ M^c`
   gives `wordThreshold ≤ c·⌈log₂ M⌉`. `levels_for_horizon`: for the chosen horizon,
   `N = ⌈log₂⌈300·B·D·(H+1)·x⌉⌉` works and `N ≤ 300·B·D·(H+1)·x + 1`. `level_poly`: all
   parameters `≤ U` give expected bits `≤ 60·U³`. `normalized_rate` and `normalized_U` cover the
   paper's normalization: `λ ≥ 1` after scaling, every `c_a ≤ λ` and horizon `x ≤ 3K/λ`. They give
   rate `c(E)·x ≤ 3Km` and `300·B·D·(c(E)+1)·x + 1 ≤ 1000·B·D·K·(m+1)`.
6. **`level_bits_poly`**: one level's expected bits are `≤ 60·U³` once the index bits, `c(E)·x`,
   `m`, the grid resolution `D_g`, `|Tr|` and `300·B·D_l·(H+1)·x + 1` are all `≤ U`. Under the
   normalization, `U = 1024·B·D_l·K·(m+1) + 2·B_idx` works. Here `D_g = 1024K` (§8.2),
   `|Tr| ≤ m`, and index bits `≤ 2·B_idx` when `2^{B_idx} ≤ 2K`.
7. **The main theorems with a logarithmic word size**:
   * `eps_absorbed_log`: suppose the per-level error decomposition and the choices of
     `choices_satisfiable` hold, and every level's `X_l ≤ 60·U³`. Then `w ≥ 3·⌈log₂(17·B·D·U)⌉`
     gives `B·ε ≤ 2/75`.
   * `machine_final_two_thirds_log` (any rooting) and `machine_prog_two_thirds_log` (the complete
     machine procedure of `MainTheoremPrep`): success probability `> 2/3` under
     `w ≥ 3·⌈log₂(17·B·D·U)⌉`. With `U` polynomial in `n, m, B` (`K`, the level count `D` and the
     index bits are at most polynomial in `n`), this is `w ≥ C·log₂(n·m·B) + C'`.

**Not covered.** The per-level error decomposition `hdec` and the closeness `hclose` remain
hypotheses (the composed depth program). `X_l` in the main theorems is the abstract per-level bits
function of `level_errors_absorbed`. `level_bits_poly` bounds the actual `EBits` of a level reader
on the lumped geometric-grid schedule, so `X_l := (EBits …).toReal` satisfies `hXU`. The
normalization (`λ ≥ 1`, `c_a ≤ λ`) is an explicit hypothesis of `normalized_U`. It is not derived
from a preprocessing step.
-/

namespace ExactMinCut.MachineMain.Polylog

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section09
  ExactMinCut.Section09.AllCells
open scoped ENNReal NNReal

noncomputable section

/-! ### (1) Counting grid points of the geometric grid -/

section Grid

/-- The dyadic level `r` of a grid point in `(t, x]` lies in a window of width `< N`, where
`2^N ≥ 2x/t`. -/
lemma level_window {A t x : ℝ} (hA : 0 < A) (ht : 0 < t) {D : ℕ} (hD : 1 ≤ D) {N : ℕ}
    (hN : 2 * x / t ≤ 2 ^ N) {r r' : ℤ} {k k' : ℕ} (hk2 : k ≤ 2 * D)
    (hk' : D < k')
    (hp : t < gridPt A D r k) (hp' : gridPt A D r' k' ≤ x) : r < r' + N := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hkD : (k : ℝ) ≤ 2 * D := by exact_mod_cast hk2
  have hkD' : (D : ℝ) < k' := by exact_mod_cast hk'
  have h2r : (0 : ℝ) < 2 ^ r := zpow_pos (by norm_num) r
  have h2r' : (0 : ℝ) < 2 ^ r' := zpow_pos (by norm_num) r'
  unfold gridPt at hp hp'
  -- `A/2^r ≥ p > t` and `A/(2·2^{r'}) < p' ≤ x`
  have h1 : t < A / 2 ^ r := by
    have : A * k / (2 ^ r * (2 * D)) ≤ A / 2 ^ r := by
      rw [div_le_div_iff₀ (by positivity) h2r]
      nlinarith [mul_pos hA h2r]
    linarith
  have h2 : A / (2 * 2 ^ r') < x := by
    have : A / (2 * 2 ^ r') < A * k' / (2 ^ r' * (2 * D)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hA h2r']
    linarith
  have e1 : A < x * (2 * 2 ^ r') := (div_lt_iff₀ (by positivity)).1 h2
  have e2 : t * 2 ^ r < A := (lt_div_iff₀ h2r).1 h1
  have e3 : 2 * x ≤ 2 ^ N * t := (div_le_iff₀ ht).1 hN
  have h3 : (2 : ℝ) ^ r < 2 ^ r' * 2 ^ (N : ℤ) := by
    rw [zpow_natCast]
    have e4 : x * (2 * 2 ^ r') ≤ 2 ^ N * t * 2 ^ r' := by nlinarith
    have e5 : t * 2 ^ r < t * (2 ^ r' * 2 ^ N) := by nlinarith
    exact lt_of_mul_lt_mul_left e5 ht.le
  rw [← zpow_add₀ (by norm_num)] at h3
  exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3

/-- **Grid points in `(t, x]`.** Every point of `gridSet A D` in `(t, x]` is `gridPt A D r k` with
`D < k ≤ 2D` and `r` in a window of `2N − 1` consecutive integers around a fixed level `r₁`,
where `2^N ≥ 2x/t`. -/
theorem gridSet_window {A t x : ℝ} (hA : 0 < A) (ht : 0 < t) {D : ℕ} (hD : 1 ≤ D) {N : ℕ}
    (hN : 2 * x / t ≤ 2 ^ N) {r₁ : ℤ} {k₁ : ℕ} (hk₁ : D < k₁) (hk₁' : k₁ ≤ 2 * D)
    (h₁ : t < gridPt A D r₁ k₁) (h₁' : gridPt A D r₁ k₁ ≤ x) {p : ℝ}
    (hp : p ∈ gridSet A D) (hpt : t < p) (hpx : p ≤ x) :
    p ∈ ((Ioo (r₁ - N) (r₁ + N) ×ˢ Ioc D (2 * D)).image fun rk : ℤ × ℕ => gridPt A D rk.1 rk.2) := by
  obtain ⟨r, k, hk, hk2, rfl⟩ := hp
  refine mem_image.2 ⟨(r, k), mem_product.2 ⟨mem_Ioo.2 ⟨?_, ?_⟩, mem_Ioc.2 ⟨hk, hk2⟩⟩, rfl⟩
  · have := level_window hA ht hD hN hk₁' hk h₁ hpx; omega
  · exact level_window hA ht hD hN hk2 hk₁ hpt h₁'

end Grid

/-! ### (2) The number of batches up to the horizon -/

section Batches

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- **The batch count up to `x` on the geometric grid.** With every edge on the grid
`gridSet A D` and `2^N ≥ 2x/t`, the number of batches in `(t, x]` is at most
`(2N − 1)·D + |Tr| ≤ 2·N·D + |Tr|`. -/
theorem jx_le {A t x : ℝ} (hA : 0 < A) (ht : 0 < t) (htx : t ≤ x) {D : ℕ} (hD : 1 ≤ D) {N : ℕ}
    (hN : 2 * x / t ≤ 2 ^ N) (Tr : Finset E) (τ : E → ℝ) :
    jx (fun _ => gridSet A D) Tr τ t x ≤ 2 * N * D + Tr.card := by
  set Γ : E → Set ℝ := fun _ => gridSet A D
  have hΓ : ∀ a, IsGrid (1 / ((D : ℝ) + 1)) (Γ a) := fun _ => isGrid_gridSet hA hD
  have hδ : 1 / ((D : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  set J := jx Γ Tr τ t x
  have hJ := jx_spec (Tr := Tr) (τ := τ) hΓ hδ ht htx
  have hmono := batchT_strictMono (Tr := Tr) (τ := τ) hΓ hδ ht
  -- the batch times `batchT (i + 1)`, `i < J`, are distinct points of `Tset` in `(t, x]`
  let bt : ℕ → ℝ := fun i => batchT Γ Tr τ t (i + 1)
  have hin : ∀ i < J, t < bt i ∧ bt i ≤ x ∧ bt i ∈ Tset Γ Tr τ t := by
    intro i hi
    refine ⟨?_, ?_, batchT_mem hΓ hδ ht (i + 1)⟩
    · exact hmono (show 0 < i + 1 by omega)
    · exact (hmono.monotone (show i + 1 ≤ J by omega)).trans hJ.1
  have hinj : Set.InjOn bt (range J : Set ℕ) := fun i _ j _ h => by
    have := hmono.injective h; omega
  have hcard : ((range J).image bt).card = J := by
    rw [card_image_of_injOn hinj, card_range]
  -- they lie in the grid window or are tree times
  by_cases hg : ∃ i < J, bt i ∈ gridSet A D
  · obtain ⟨i₁, hi₁, hg₁⟩ := hg
    obtain ⟨r₁, k₁, hk₁, hk₁', he₁⟩ := hg₁
    obtain ⟨ht₁, hx₁, -⟩ := hin i₁ hi₁
    rw [he₁] at ht₁ hx₁
    set W := ((Ioo (r₁ - N) (r₁ + N) ×ˢ Ioc D (2 * D)).image fun rk : ℤ × ℕ => gridPt A D rk.1 rk.2)
    have hsub : (range J).image bt ⊆ W ∪ Tr.image τ := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
      obtain ⟨hti, hxi, hT⟩ := hin i (mem_range.1 hi)
      rcases hT with h | ⟨-, ⟨a, ha⟩ | ⟨f, hf, hfe⟩⟩
      · exact absurd h (ne_of_gt hti)
      · exact mem_union_left _ (gridSet_window hA ht hD hN hk₁ hk₁' ht₁ hx₁ ha hti hxi)
      · exact mem_union_right _ (mem_image.2 ⟨f, hf, hfe⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le W (Tr.image τ)
    have h3 : W.card ≤ (2 * N) * D := by
      refine card_image_le.trans ?_
      rw [card_product, Int.card_Ioo, Nat.card_Ioc]
      have : (r₁ + N - (r₁ - N) - 1).toNat ≤ 2 * N := by omega
      exact Nat.mul_le_mul this (by omega)
    have h4 := card_image_le (s := Tr) (f := τ)
    omega
  · push Not at hg
    have hsub : (range J).image bt ⊆ Tr.image τ := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
      obtain ⟨hti, -, hT⟩ := hin i (mem_range.1 hi)
      rcases hT with h | ⟨-, ⟨a, ha⟩ | ⟨f, hf, hfe⟩⟩
      · exact absurd h (ne_of_gt hti)
      · exact absurd ha (hg i (mem_range.1 hi))
      · exact mem_image.2 ⟨f, hf, hfe⟩
    have h1 := card_le_card hsub
    have h4 := card_image_le (s := Tr) (f := τ)
    omega

end Batches

/-! ### (3) The level's expected bits and events -/

section Level

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

omit [DecidableEq E] in
/-- Summing over the slots of `J` batches is summing over batches and edges. -/
lemma sum_slots (f : ℕ → E → ℝ) (J : ℕ) :
    ∑ k ∈ range (J * Fintype.card E), f (slotBatch (E := E) k) (slotEdge k) =
      ∑ b ∈ range J, ∑ a, f b a := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    have hm := Fintype.card_pos (α := E)
    rw [Finset.sum_range (fun i => f (slotBatch (E := E) (J * Fintype.card E + i))
      (slotEdge (J * Fintype.card E + i))), ← Equiv.sum_comp (Fintype.equivFin E).symm (f J)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi' := i.2
    have h1 : slotBatch (E := E) (J * Fintype.card E + i) = J := by
      unfold slotBatch
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi', zero_add]
    have h2 : slotEdge (E := E) (J * Fintype.card E + i) = (Fintype.equivFin E).symm i := by
      unfold slotEdge
      congr 2
      simp [Nat.add_mod, Nat.mod_eq_of_lt hi']
    rw [h1, h2]

open ExactMinCut.Section09.TieBreak in
/-- **The total slot mean up to the horizon is at most `c(E)·x`.** For the lumped schedule on the
geometric grid, the means of the `L = |E| + jx·|E|` slots sum to `∑_a c_a · lp_a ≤ c(E)·x`. -/
theorem slot_mean_sum (lst : Finset E → List E) {A t x : ℝ} (hA : 0 < A) (ht : 0 < t) (htx : t ≤ x)
    {D : ℕ} (hD : 1 ≤ D) (Tr : Finset E) (τ : E → ℝ) {cap : E → ℝ} (hcap : ∀ a, 0 ≤ cap a) :
    ∑ k ∈ range (Fintype.card E + jx (fun _ => gridSet A D) Tr τ t x * Fintype.card E),
        ((lumpSL lst (fun _ => gridSet A D) Tr τ cap t).mean (slotBatch (E := E) k) (slotEdge k) : ℝ)
      ≤ (∑ a, cap a) * x := by
  set Γ : E → Set ℝ := fun _ => gridSet A D
  have hΓ : ∀ a, IsGrid (1 / ((D : ℝ) + 1)) (Γ a) := fun _ => isGrid_gridSet hA hD
  have hδ : 1 / ((D : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  set J := jx Γ Tr τ t x
  have hJ := jx_spec (Tr := Tr) (τ := τ) hΓ hδ ht htx
  rw [show Fintype.card E + J * Fintype.card E = (J + 1) * Fintype.card E by ring,
    sum_slots (fun b a => ((lumpSL lst Γ Tr τ cap t).mean b a : ℝ)), Finset.sum_comm,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have hcm := cumMean_grid (Tr := Tr) (τ := τ) hΓ hδ ht hcap a J
  have e : ∑ b ∈ range (J + 1), ((lumpSL lst Γ Tr τ cap t).mean b a : ℝ) =
      cumMean (gridSchedule Γ Tr τ t cap) a (J + 1) := rfl
  rw [e, hcm]
  have hlp : lp Γ Tr τ t a J ≤ x :=
    ((lastPt_spec hΓ hδ ht a
      (batchT_pos (Tr := Tr) (τ := τ) hΓ hδ ht J)).2.1).trans hJ.1
  exact mul_le_mul_of_nonneg_left hlp (hcap a)

end Level


/-! ### (4) Expected bits and events of one level, explicitly -/

section LevelFin

open ExactMinCut.Section09.TieBreak ExactMinCut.Section10.LevelProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgramUF ExactMinCut.Section10.LevelCost
open ExactMinCut.Probability (hist)

variable {m : ℕ} [Nonempty (Fin m)]

omit [Nonempty (Fin m)] in
/-- **The tree lists of the lumped schedule are short**: with a listing of length `|s|`, every
batch inserts at most `|Tr|` trees. -/
theorem lump_trees_le (lst : Finset (Fin m) → List (Fin m)) (hlst : ∀ s, (lst s).length = s.card)
    (Γ : Fin m → Set ℝ) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) (cap : Fin m → ℝ) (t : ℝ) (j : ℕ) :
    ((lumpSL lst Γ Tr τ cap t).trees j).length ≤ Tr.card := by
  show (if j = 0 then zeroTreesL lst Γ Tr τ t else (gridScheduleL lst Γ Tr τ t cap).trees j).length
    ≤ Tr.card
  split_ifs with hj
  · unfold zeroTreesL
    rw [List.length_flatMap]
    set P := times Γ Tr τ (fun _ => 0) t
    have hsum : ((P.sort (· ≤ ·)).map fun p => (lst (Tr.filter fun f => τ f = p)).length).sum =
        ∑ p ∈ P, (Tr.filter fun f => τ f = p).card := by
      rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq P (· ≤ ·), Multiset.map_coe,
        Multiset.sum_coe]
      simp only [hlst]
    rw [hsum, sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  · show (gridTreesL lst Γ Tr τ t j).length ≤ Tr.card
    cases j with
    | zero => exact absurd rfl hj
    | succ j => simp only [gridTreesL, hlst]; exact card_filter_le _ _

variable {A t x : ℝ} {D : ℕ}

/-- **Expected bits of one level, explicit.** On the geometric grid `gridSet A D` with horizon
`t ≤ x`, the level reader reads in expectation at most
`B·(K·q₂(B))⁻¹ + 9·c(E)·x + 11·L` bits, with `L = |E| + jx·|E|` slots. -/
theorem level_bits_le (lst : Finset (Fin m) → List (Fin m)) (hA : 0 < A) (ht : 0 < t)
    (htx : t ≤ x) (hD : 1 ≤ D) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) {cap : Fin m → ℝ}
    (hcap : ∀ a, 0 ≤ cap a) {K B : ℕ} (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, ((lumpSL lst (fun _ => gridSet A D) Tr τ cap t).mean (slotBatch (E := Fin m) k)
      (slotEdge k) : ℝ) = y k / d k) :
    let L := Fintype.card (Fin m) + jx (fun _ => gridSet A D) Tr τ t x * Fintype.card (Fin m)
    EBits (levelR K B y d L) ≤ B * ((K : ℝ≥0∞) * q2 B)⁻¹ +
      9 * ENNReal.ofReal ((∑ a, cap a) * x) + 11 * L := by
  intro L
  refine (EBits_levelR _ hK0 hK hy hd hm).trans ?_
  have hS : ∑ k ∈ range L, ENNReal.ofReal (y k / d k) ≤ ENNReal.ofReal ((∑ a, cap a) * x) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg (hy k) (hd k).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := slot_mean_sum lst hA ht htx hD Tr τ hcap
    simp only [hm] at this
    exact this
  calc (B : ℝ≥0∞) * ((K : ℝ≥0∞) * q2 B)⁻¹ +
        ∑ k ∈ range L, (9 * ENNReal.ofReal (y k / d k) + 11)
      = B * ((K : ℝ≥0∞) * q2 B)⁻¹ +
          (9 * ∑ k ∈ range L, ENNReal.ofReal (y k / d k) + 11 * L) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_range, nsmul_eq_mul,
          mul_comm (L : ℝ≥0∞) 11]
    _ ≤ B * ((K : ℝ≥0∞) * q2 B)⁻¹ + (9 * ENNReal.ofReal ((∑ a, cap a) * x) + 11 * L) := by
        gcongr
    _ = _ := by rw [add_assoc]

/-- **Expected number of events of one level, explicit**: at most `L·|Tr| + c(E)·x`. -/
theorem level_events_le (lst : Finset (Fin m) → List (Fin m)) (hlst : ∀ s, (lst s).length = s.card)
    (hA : 0 < A) (ht : 0 < t) (htx : t ≤ x) (hD : 1 ≤ D) (Tr : Finset (Fin m)) (τ : Fin m → ℝ)
    {cap : Fin m → ℝ} (hcap : ∀ a, 0 ≤ cap a) :
    let L := Fintype.card (Fin m) + jx (fun _ => gridSet A D) Tr τ t x * Fintype.card (Fin m)
    Probability.Ex (hist (slotLawS (lumpSL lst (fun _ => gridSet A D) Tr τ cap t)) L)
        (fun hs => ((evsOf (lumpSL lst (fun _ => gridSet A D) Tr τ cap t) hs).length : ℝ≥0∞)) ≤
      L * Tr.card + ENNReal.ofReal ((∑ a, cap a) * x) := by
  intro L
  set S := lumpSL lst (fun _ => gridSet A D) Tr τ cap t
  rw [Ex_len_evsOf S L, Finset.sum_add_distrib]
  gcongr
  · calc ∑ k ∈ range L, ((trLen S k : ℕ) : ℝ≥0∞) ≤ ∑ _k ∈ range L, (Tr.card : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have : trLen S k ≤ Tr.card := by
            unfold trLen; split_ifs
            · exact lump_trees_le lst hlst _ Tr τ cap t _
            · exact Nat.zero_le _
          exact_mod_cast this
      _ = L * Tr.card := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
  · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => NNReal.coe_nonneg _]
    exact ENNReal.ofReal_le_ofReal (slot_mean_sum lst hA ht htx hD Tr τ hcap)

/-- The slot count is at most `|E|·(1 + 2·N·D + |Tr|)` when `2^N ≥ 2x/t`. -/
theorem slots_le (hA : 0 < A) (ht : 0 < t) (htx : t ≤ x) (hD : 1 ≤ D) {N : ℕ}
    (hN : 2 * x / t ≤ 2 ^ N) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) :
    Fintype.card (Fin m) + jx (fun _ => gridSet A D) Tr τ t x * Fintype.card (Fin m) ≤
      m * (1 + 2 * N * D + Tr.card) := by
  have := jx_le hA ht htx hD hN Tr τ
  rw [Fintype.card_fin]
  nlinarith

end LevelFin

/-! ### (5) The logarithmic word size -/

section Word

/-- `y ≤ M^c` gives `⌈log₂ y⌉ ≤ c·⌈log₂ M⌉`. -/
lemma clog_le_of_le_pow {y M c : ℕ} (h : y ≤ M ^ c) : Nat.clog 2 y ≤ c * Nat.clog 2 M := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  calc y ≤ M ^ c := h
    _ ≤ (2 ^ Nat.clog 2 M) ^ c := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) M) c
    _ = 2 ^ (c * Nat.clog 2 M) := by rw [← pow_mul, mul_comm]

/-- **The word threshold is logarithmic**: if `75·B·∑X + 4 ≤ M^c` then
`wordThreshold B (∑X) ≤ c·⌈log₂ M⌉`. -/
theorem wordThreshold_le_log {B M c : ℕ} {Xs : ℝ} (hXs : 0 ≤ Xs)
    (h : 75 * (B : ℝ) * Xs + 4 ≤ (M : ℝ) ^ c) : wordThreshold B Xs ≤ c * Nat.clog 2 M := by
  unfold wordThreshold
  refine clog_le_of_le_pow ?_
  have h1 : (⌈75 * (B : ℝ) * Xs⌉₊ : ℝ) < 75 * B * Xs + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : ((⌈75 * (B : ℝ) * Xs⌉₊ + 3 : ℕ) : ℝ) ≤ ((M ^ c : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h2

/-- **The per-level bound `60·U³`.** If the index bits, the total rate `c(E)·x`, the edge count,
the grid resolution `D`, the number of initial trees and the dyadic level count `N` are all at most
`U ≥ 1`, then the level's expected bits `B·(K q₂(B))⁻¹ + 9·c(E)·x + 11·m·(1 + 2ND + |Tr|)` are
at most `60·U³`. -/
lemma level_poly {I R m N D Tr U : ℝ} (hU : 1 ≤ U) (hI : I ≤ U) (hR : R ≤ U) (hm : m ≤ U)
    (hN : N ≤ U) (hN0 : 0 ≤ N) (hD : D ≤ U) (hD0 : 0 ≤ D) (hTr : Tr ≤ U)
    (hTr0 : 0 ≤ Tr) : I + 9 * R + 11 * (m * (1 + 2 * N * D + Tr)) ≤ 60 * U ^ 3 := by
  have h1 : m * (1 + 2 * N * D + Tr) ≤ U * (1 + 2 * U * U + U) := by
    apply mul_le_mul hm _ (by positivity) (by positivity)
    have : N * D ≤ U * U := mul_le_mul hN hD hD0 (by positivity)
    linarith
  have hU2 : U ≤ U ^ 2 := by nlinarith
  have hU3 : U ^ 2 ≤ U ^ 3 := by nlinarith
  nlinarith

/-- `2x/t` for the chosen horizon `t = horizonChoice B D H`. -/
lemma two_x_div_horizon {B D : ℕ} (hB : 0 < B) (hD : 0 < D) {H x : ℝ} (hH : 0 ≤ H) :
    2 * x / horizonChoice B D H = 300 * B * D * (H + 1) * x := by
  unfold horizonChoice
  have : (0 : ℝ) < 150 * B * D * (H + 1) := by
    have : (0 : ℝ) < B := by exact_mod_cast hB
    have : (0 : ℝ) < D := by exact_mod_cast hD
    positivity
  field_simp
  ring

/-- The dyadic level count for the chosen horizon: `N = ⌈log₂ ⌈300·B·D·(H+1)·x⌉⌉` satisfies
`2x/t ≤ 2^N` and `N ≤ 300·B·D·(H+1)·x + 1`. -/
lemma levels_for_horizon {B D : ℕ} (hB : 0 < B) (hD : 0 < D) {H x : ℝ} (hH : 0 ≤ H)
    (hx : 0 ≤ x) :
    let N := Nat.clog 2 ⌈300 * (B : ℝ) * D * (H + 1) * x⌉₊
    2 * x / horizonChoice B D H ≤ 2 ^ N ∧ (N : ℝ) ≤ 300 * B * D * (H + 1) * x + 1 := by
  intro N
  rw [two_x_div_horizon hB hD hH]
  set y := 300 * (B : ℝ) * D * (H + 1) * x with hy
  have hpos : 0 ≤ y := by positivity
  have hle : ⌈y⌉₊ ≤ 2 ^ N := Nat.le_pow_clog (by norm_num) _
  have hleR : (⌈y⌉₊ : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hle
  have h1 : N ≤ ⌈y⌉₊ := (Nat.clog_le_iff_le_pow (by norm_num)).2 Nat.lt_two_pow_self.le
  have h1R : (N : ℝ) ≤ ⌈y⌉₊ := by exact_mod_cast h1
  have h2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hpos
  exact ⟨(Nat.le_ceil y).trans hleR, by linarith⟩

/-- **The paper's normalization makes the rate polynomial.** With horizon `x ≤ 3K/λ`, `λ ≥ 1`
(capacities scaled) and every capacity at most `λ`, the total rate is `c(E)·x ≤ 3·K·m` and the
horizon `x ≤ 3K`. -/
lemma normalized_rate {m : ℕ} {cap : Fin m → ℝ} {lam x K : ℝ} (hlam : 1 ≤ lam)
    (hcap : ∀ a, cap a ≤ lam) (hx : x ≤ 3 * K / lam) (hx0 : 0 ≤ x) :
    (∑ a, cap a) * x ≤ 3 * K * m ∧ x ≤ 3 * K := by
  have hl : 0 < lam := by linarith
  have hsum : ∑ a, cap a ≤ m * lam := by
    calc ∑ a, cap a ≤ ∑ _a : Fin m, lam := Finset.sum_le_sum fun a _ => hcap a
      _ = m * lam := by simp
  have hxl : x * lam ≤ 3 * K := by rwa [le_div_iff₀ hl] at hx
  have hK : 0 ≤ 3 * K := le_trans (by positivity) hxl
  refine ⟨?_, ?_⟩
  · calc (∑ a, cap a) * x ≤ (m * lam) * x := by
          rcases le_or_gt 0 (∑ a, cap a) with h | h
          · exact mul_le_mul_of_nonneg_right hsum hx0
          · nlinarith
      _ = m * (x * lam) := by ring
      _ ≤ m * (3 * K) := by gcongr
      _ = 3 * K * m := by ring
  · nlinarith

/-- **Normalized parameters.** With `λ ≥ 1`, `c_a ≤ λ`, horizon `x ≤ 3K/λ` and horizon
coefficient `H = c(E)`: the rate is `c(E)·x ≤ 3·K·m` and
`300·Bt·Dl·(H + 1)·x + 1 ≤ 1000·Bt·Dl·K·(m + 1)`. -/
lemma normalized_U {m Bt Dl : ℕ} (hBt : 0 < Bt) (hDl : 0 < Dl) {cap : Fin m → ℝ} {lam x K : ℝ}
    (hlam : 1 ≤ lam) (hcap : ∀ a, cap a ≤ lam) (hx : x ≤ 3 * K / lam)
    (hx0 : 0 ≤ x) (hK : 1 ≤ K) :
    (∑ a, cap a) * x ≤ 3 * K * m ∧
      300 * (Bt : ℝ) * Dl * ((∑ a, cap a) + 1) * x + 1 ≤ 1000 * Bt * Dl * K * (m + 1) := by
  obtain ⟨h1, h2⟩ := normalized_rate hlam hcap hx hx0
  refine ⟨h1, ?_⟩
  have hB : (1 : ℝ) ≤ Bt := by exact_mod_cast hBt
  have hD : (1 : ℝ) ≤ Dl := by exact_mod_cast hDl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : ((∑ a, cap a) + 1) * x ≤ 3 * K * (m + 1) := by nlinarith
  have hBD : (1 : ℝ) ≤ Bt * Dl := one_le_mul_of_one_le_of_one_le hB hD
  have h4 : (1 : ℝ) ≤ Bt * Dl * K * (m + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hBD hK) (by linarith)
  have h5 : 300 * (Bt : ℝ) * Dl * (((∑ a, cap a) + 1) * x) ≤ 300 * Bt * Dl * (3 * K * (m + 1)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

end Word

/-! ### (6) The level's expected bits are at most `60·U³` -/

section LevelPoly

open ExactMinCut.Section09.TieBreak ExactMinCut.Section10.LevelProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader

variable {m : ℕ} [Nonempty (Fin m)]

/-- **One level's expected bits are `≤ 60·U³`** with the chosen horizon `t = horizonChoice Bt Dl H`
(`Bt` trials, `Dl` levels), when the index bits, the total rate `c(E)·x`, the edge count, the grid
resolution `Dg`, the initial trees and `300·Bt·Dl·(H+1)·x + 1` are all at most `U`. -/
theorem level_bits_poly (lst : Finset (Fin m) → List (Fin m)) {Dg Bt Dl : ℕ} (hDg : 1 ≤ Dg)
    (hBt : 0 < Bt) (hDl : 0 < Dl) {H x : ℝ} (hH : 0 ≤ H)
    (htx : horizonChoice Bt Dl H ≤ x) (Tr : Finset (Fin m)) (τ : Fin m → ℝ) {cap : Fin m → ℝ}
    (hcap : ∀ a, 0 ≤ cap a) {K B : ℕ} (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, ((lumpSL lst (fun _ => gridSet 1 Dg) Tr τ cap (horizonChoice Bt Dl H)).mean
      (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k)
    {U : ℝ} (hU : 1 ≤ U) (hI : (B : ℝ≥0∞) * ((K : ℝ≥0∞) * q2 B)⁻¹ ≤ ENNReal.ofReal U)
    (hR : (∑ a, cap a) * x ≤ U) (hmU : (m : ℝ) ≤ U) (hDU : (Dg : ℝ) ≤ U)
    (hTU : (Tr.card : ℝ) ≤ U) (hNU : 300 * (Bt : ℝ) * Dl * (H + 1) * x + 1 ≤ U) :
    let t := horizonChoice Bt Dl H
    let L := Fintype.card (Fin m) + jx (fun _ => gridSet 1 Dg) Tr τ t x * Fintype.card (Fin m)
    EBits (levelR K B y d L) ≤ ENNReal.ofReal (60 * U ^ 3) := by
  intro t L
  have ht : 0 < t := by
    unfold t horizonChoice
    have : (0 : ℝ) < Bt := by exact_mod_cast hBt
    have : (0 : ℝ) < Dl := by exact_mod_cast hDl
    positivity
  have hx0 : 0 ≤ x := ht.le.trans htx
  obtain ⟨hN, hNle⟩ := levels_for_horizon hBt hDl hH hx0
  set N := Nat.clog 2 ⌈300 * (Bt : ℝ) * Dl * (H + 1) * x⌉₊
  have hL : L ≤ m * (1 + 2 * N * Dg + Tr.card) := slots_le one_pos ht htx hDg hN Tr τ
  have hLR : (L : ℝ) ≤ m * (1 + 2 * N * Dg + Tr.card) := by exact_mod_cast hL
  have hR0 : 0 ≤ (∑ a, cap a) * x := mul_nonneg (Finset.sum_nonneg fun a _ => hcap a) hx0
  have hpoly := level_poly (I := U) (R := (∑ a, cap a) * x) (m := m) (N := N) (D := Dg)
    (Tr := Tr.card) hU le_rfl hR hmU (by linarith) (Nat.cast_nonneg _) hDU (Nat.cast_nonneg _) hTU
    (Nat.cast_nonneg _)
  refine (level_bits_le lst one_pos ht htx hDg Tr τ hcap hK0 hK hy hd hm).trans ?_
  set R := (∑ a, cap a) * x with hRdef
  set Mx : ℝ := m * (1 + 2 * N * Dg + Tr.card) with hMx
  have hMx0 : 0 ≤ Mx := by positivity
  have e9 : ENNReal.ofReal (9 * R) = 9 * ENNReal.ofReal R := by
    rw [ENNReal.ofReal_mul (by norm_num)]; congr 1; exact ENNReal.ofReal_ofNat 9
  have e11 : ENNReal.ofReal (11 * Mx) = 11 * ENNReal.ofReal Mx := by
    rw [ENNReal.ofReal_mul (by norm_num)]; congr 1; exact ENNReal.ofReal_ofNat 11
  calc (B : ℝ≥0∞) * ((K : ℝ≥0∞) * q2 B)⁻¹ + 9 * ENNReal.ofReal R + 11 * L
      ≤ ENNReal.ofReal U + 9 * ENNReal.ofReal R + 11 * ENNReal.ofReal Mx := by
        gcongr
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hLR
    _ = ENNReal.ofReal (U + 9 * R + 11 * Mx) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by linarith) (by positivity), e9, e11]
    _ ≤ ENNReal.ofReal (60 * U ^ 3) := ENNReal.ofReal_le_ofReal hpoly

end LevelPoly

/-! ### (7) The main theorems with `w ≥ 3·⌈log₂(17·B·D·U)⌉` -/

section Final

open ExactMinCut.Section10 ExactMinCut.OrderMain ExactMinCut.WorkMain
  ExactMinCut.Section10.RecursionProgram ExactMinCut.Model
open ExactMinCut.Section05.Alg1Full (alg1Full PIn PLay)

/-- **`B·ε ≤ 2/75` under a logarithmic word size.** With the per-level error decomposition and the
choices of `choices_satisfiable`, if every level's expected bits at its horizon are at most
`60·U³` (`level_bits_poly`) then `w ≥ 3·⌈log₂(17·B·D·U)⌉` gives `B·ε ≤ 2/75`. -/
theorem eps_absorbed_log {B D U w : ℕ} (hB : 0 < B) (hD : 0 < D) (hU : 1 ≤ U) {ε : ℝ≥0∞}
    {H : ℕ → ℝ} (hH : ∀ l, 0 ≤ H l) {Xf Nf : ℕ → ℝ → ℝ} (hX0 : ∀ l t, 0 ≤ Xf l t)
    {bad nf hor : ℕ → ℝ}
    (hdec : ε.toReal ≤ ∑ l ∈ Finset.range D, (bad l + nf l + hor l))
    (hbad : ∀ l < D, bad l ≤ Xf l (horizonChoice B D (H l)) / (2 ^ w - 2))
    (hnf : ∀ l < D, ((capChoice B D (Nf l (horizonChoice B D (H l))) : ℝ) + 1) * nf l ≤
      Nf l (horizonChoice B D (H l)))
    (hhor : ∀ l < D, hor l ≤ H l * horizonChoice B D (H l))
    (hXU : ∀ l < D, Xf l (horizonChoice B D (H l)) ≤ 60 * (U : ℝ) ^ 3)
    (hw : 3 * Nat.clog 2 (17 * B * D * U) ≤ w) : B * ε.toReal ≤ 2 / 75 := by
  set Xs := ∑ l ∈ Finset.range D, Xf l (horizonChoice B D (H l))
  have hXs0 : 0 ≤ Xs := Finset.sum_nonneg fun l _ => hX0 l _
  have hXs : Xs ≤ D * (60 * (U : ℝ) ^ 3) := by
    calc Xs ≤ ∑ _l ∈ Finset.range D, 60 * (U : ℝ) ^ 3 :=
          Finset.sum_le_sum fun l hl => hXU l (Finset.mem_range.1 hl)
      _ = D * (60 * (U : ℝ) ^ 3) := by simp
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hpow : 75 * (B : ℝ) * Xs + 4 ≤ ((17 * B * D * U : ℕ) : ℝ) ^ 3 := by
    push_cast
    have h1 : (B : ℝ) ≤ B ^ 3 := le_self_pow₀ hB1 (by norm_num)
    have h2 : (D : ℝ) ≤ D ^ 3 := le_self_pow₀ hD1 (by norm_num)
    have h3 : (1 : ℝ) ≤ B * D * U ^ 3 := by
      have : (1 : ℝ) ≤ U ^ 3 := one_le_pow₀ hU1
      nlinarith
    have h4 : (B : ℝ) * D ≤ B ^ 3 * D ^ 3 := by nlinarith
    have h5 : 75 * (B : ℝ) * Xs ≤ 4500 * (B * D * U ^ 3) := by nlinarith
    nlinarith
  have hwt : wordThreshold B Xs ≤ w := (wordThreshold_le_log hXs0 hpow).trans hw
  obtain ⟨hw2, hX, hcap, hhc⟩ := choices_satisfiable (Nf := Nf) hB hD hH hX0 hwt
  have hBD : (0 : ℝ) ≤ 150 * B * D := by positivity
  exact level_errors_absorbed (B := B) (D := D) (bad := bad) (nf := nf) (hor := hor)
    (X := fun l => Xf l (horizonChoice B D (H l)))
    (N := fun l => Nf l (horizonChoice B D (H l)))
    (cap := fun l => (capChoice B D (Nf l (horizonChoice B D (H l))) : ℝ)) hw2 hdec hbad hX
    (fun l _ => by positivity) hnf (fun l _ => hcap l)
    (fun l hl => (mul_le_mul_of_nonneg_left (hhor l hl) hBD).trans (hhc l))

/-- **Main theorem with the paper's constant and a logarithmic word size** (any rooting of the
oracle's tree, `MainTheoremRooting`): under the per-level error decomposition, with per-level
expected bits `≤ 60·U³`, the condition `w ≥ 3·⌈log₂(17·B·D·U)⌉` gives success probability `> 2/3`. -/
theorem machine_final_two_thirds_log {n m : ℕ} {L : Section05.Selection.Addr}
    {F0 CB RB a₀ w₀ w : ℕ} {p : Program} (σ : Fin m ≃ Fin m) {lst : Finset (Fin m) → List (Fin m)}
    (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (s : ℕ) (v : ℕ → ℕ) (G : Multigraph (Fin n) (Fin m))
    (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n)) (r : Fin n) (ρ : Rooting G)
    (lay : Section05.Alg1.Layout n m L F0 CB RB w₀ w) (pl : PLay n m L RB w)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr) {oSt : Finset (Fin m) → State}
    (hO : ∀ T, PIn G (ρ.tree T) L RB a₀ (oSt T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    {D U : ℕ} (hD : 0 < D) (hU : 1 ≤ U) {H : ℕ → ℝ} (hH : ∀ l, 0 ≤ H l) {Xf Nf : ℕ → ℝ → ℝ}
    (hX0 : ∀ l t, 0 ≤ Xf l t) {bad nf hor : ℕ → ℝ}
    (hdec : ε.toReal ≤ ∑ l ∈ Finset.range D, (bad l + nf l + hor l))
    (hbad : ∀ l < D, bad l ≤ Xf l (horizonChoice (trialsCount s) D (H l)) / (2 ^ w - 2))
    (hnf : ∀ l < D, ((capChoice (trialsCount s) D (Nf l (horizonChoice (trialsCount s) D (H l))) :
      ℝ) + 1) * nf l ≤ Nf l (horizonChoice (trialsCount s) D (H l)))
    (hhor : ∀ l < D, hor l ≤ H l * horizonChoice (trialsCount s) D (H l))
    (hXU : ∀ l < D, Xf l (horizonChoice (trialsCount s) D (H l)) ≤ 60 * (U : ℝ) ^ 3)
    (hw : 3 * Nat.clog 2 (17 * trialsCount s * D * U) ≤ w)
    {wk : MΩ₂ → ℝ≥0∞} (hwk : Measurable wk) {W₁ : ℝ≥0∞} (hW0 : W₁ ≠ 0) (hWt : W₁ ≠ ⊤)
    (hW : ∫⁻ x, wk x ∂mtrial2 ≤ W₁) :
    2 / 3 < (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
      {ω | machOFinal G r s w p L F0 CB RB tr oSt wk (trialsCount s * W₁) ω = G.minCut} := by
  have hBε := eps_absorbed_log (trialsCount_pos s) hD hU hH hX0 hdec hbad hnf hhor hXU hw
  have := (machine_oracle_finalR (p := p) σ hlst s v G hpos hV r ρ lay pl htr hO hε hclose hwk hW0
    hWt hW).2.2
  linarith

open ExactMinCut.MachineMain.Prep in
/-- **The complete machine procedure (recursion → start-state program → machine Algorithm 1) with
the paper's constant and a logarithmic word size.** `machine_oracle_final_prog` with
`B·ε ≤ 2/75` from `eps_absorbed_log`: success probability `> 2/3` when
`w ≥ 3·⌈log₂(17·B·D·U)⌉`. -/
theorem machine_prog_two_thirds_log {n m : ℕ} {L : Section05.Selection.Addr}
    {F0 CB RB a₀ w₁ w w₀ REC Bw : ℕ} {p : Program} (σ : Fin m ≃ Fin m)
    {lst : Finset (Fin m) → List (Fin m)} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s) (s : ℕ) (v : ℕ → ℕ)
    (G : Multigraph (Fin n) (Fin m)) (hpos : ∀ e, 0 < G.cap e) (hV : 1 < Fintype.card (Fin n))
    (r : Fin n) (lay : Section05.Alg1.Layout n m L F0 CB RB w₁ w) (pl : PLay n m L RB w)
    (hle : w₀ ≤ w) (hBm : 2 * m + 4 * n ≤ Bw) (hW0 : Bw + 3 * n + 2 * m + 2 < 2 ^ w₀)
    (hREC : 2 ^ w₀ ≤ REC) (hEB : 2 ^ w₀ ≤ L.EB) (hPB : 2 ^ w₀ ≤ L.PB) (hRw : REC + m < 2 ^ w)
    (hEw : L.EB + 2 * m < 2 ^ w) (hPw : L.PB + n < 2 ^ w)
    (hPE : L.PB + n ≤ L.EB ∨ L.EB + 2 * m ≤ L.PB)
    {tr : (ℕ → Bool) → Finset (Fin m)} (htr : Measurable tr)
    (htrsp : G.Spans univ → ∀ ω, G.IsSpanningTree (tr ω))
    (ι : Finset (Fin m) → State) (hι : ∀ T, PrepIn G REC L.EB RB a₀ T (ι T))
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hclose : ∀ h : G.Spans univ, Close (coins.map tr)
      (mainLawOrd σ hlst s v G hpos (minCut_pos_of_spans G hpos hV h)).μ ε)
    (prog : Stmt) (st : State) (K : ℝ≥0∞) {good : Set (ℕ → Bool)} (hg : MeasurableSet good)
    {Wrec : ℝ≥0∞}
    (hWrec : ∫⁻ ω, good.indicator (haltCost w p prog st) ω ∂coins + K * coins goodᶜ ≤ Wrec)
    (hW0' : Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ 0)
    (hWt : Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞) ≠ ⊤)
    {D U : ℕ} (hD : 0 < D) (hU : 1 ≤ U) {H : ℕ → ℝ} (hH : ∀ l, 0 ≤ H l) {Xf Nf : ℕ → ℝ → ℝ}
    (hX0 : ∀ l t, 0 ≤ Xf l t) {bad nf hor : ℕ → ℝ}
    (hdec : ε.toReal ≤ ∑ l ∈ Finset.range D, (bad l + nf l + hor l))
    (hbad : ∀ l < D, bad l ≤ Xf l (horizonChoice (trialsCount s) D (H l)) / (2 ^ w - 2))
    (hnf : ∀ l < D, ((capChoice (trialsCount s) D (Nf l (horizonChoice (trialsCount s) D (H l))) :
      ℝ) + 1) * nf l ≤ Nf l (horizonChoice (trialsCount s) D (H l)))
    (hhor : ∀ l < D, hor l ≤ H l * horizonChoice (trialsCount s) D (H l))
    (hXU : ∀ l < D, Xf l (horizonChoice (trialsCount s) D (H l)) ≤ 60 * (U : ℝ) ^ 3)
    (hw : 3 * Nat.clog 2 (17 * trialsCount s * D * U) ≤ w) :
    let oS := oStP w p REC Bw L.EB L.PB G tr ι
    let W₁ : ℝ≥0∞ := Wrec + (prepCostP n m : ℝ≥0∞) +
      ((Section05.Alg1Full.prepCost n m + Section05.Alg1.alg1Cost n m + 1 : ℕ) : ℝ≥0∞)
    let wk : MΩ₂ → ℝ≥0∞ := fun x => min (haltCost w p prog st x.1) K +
      haltCost w p (prepProg n m REC L.EB Bw L.PB) (ι (fixT G tr (tr x.1))) x.2 +
      haltCost w p (alg1Full n m L F0 CB RB) (oS (tr x.1)) x.2
    2 / 3 < (Measure.pi fun _ : Fin (trialsCount s) => mtrial2).real
      {ω | machOFinal G r s w p L F0 CB RB tr oS wk (trialsCount s * W₁) ω = G.minCut} := by
  intro oS W₁ wk
  have hBε := eps_absorbed_log (trialsCount_pos s) hD hU hH hX0 hdec hbad hnf hhor hXU hw
  obtain ⟨-, -, h⟩ := machine_oracle_final_prog (p := p) σ hlst s v G hpos hV r lay pl hle hBm hW0
    hREC hEB hPB hRw hEw hPw hPE htr htrsp ι hι hε hclose prog st K hg hWrec hW0' hWt
  linarith

end Final

end

end ExactMinCut.MachineMain.Polylog

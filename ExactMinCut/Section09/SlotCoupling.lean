import Mathlib
import ExactMinCut.Section09.SlotIdentification
import ExactMinCut.Section09.Lemma_9_1

/-!
# Coupling the rounded-grid occurrences with the slot model

Paper reference: §8.2 (rounded occurrence times on the grids `L k/(2D 2^r κ_f)`), Lemma 8.3, and
§9.1: "For analysis, extend each geometric grid beyond its lifetime and restore the omitted Poisson
cells. Such occurrences are already internal to a component of the shared initial-tree edges when
processed, so all partitions reject them. … Expand each physical grid point into consecutive blocks
in the algorithm's original-edge order. … Insert initial-tree representatives before these blocks.
… The length inserted through physical time `t` is at most `c(E)t`; thus the potential grid points
accumulating at zero cause no problem."

**(1) The batch schedule of the grids.** Each original edge `a` has a grid `Γ a ⊆ (0, ∞)`
(`IsGrid δ`: positive, `δ`-dense — every `t > 0` has a grid point in `[(1 − δ)t, t]` — and locally
finite away from `0`); the extended grids of §8.2 are instances (`isGrid_gridSet`). Initial-tree
edges `f ∈ Tr` are inserted at times `τ f`. Fix a cut-off `t₀ > 0`. The batch times are `t₀`
followed by all grid points and tree times `> t₀`, in increasing order (`batchT`). Batch `0` lumps
all cells ending at or before `t₀`; batch `j + 1` carries, for each edge `a`, its cell ending at
`batchT (j+1)` (if that is a grid point of `a`). `gridSchedule` is the resulting slot `Schedule`, and
* `gridSchedule_hlo`, `gridSchedule_hhi` (Lemma 9.1's envelope (13) for the slot model),
  `gridSchedule_hmesh`, `gridSchedule_mono`, `gridSchedule_t0`: the hypotheses used by
  Lemmas 9.3, 9.6, 9.7 and Theorem 9.9 in slot form;
* `batchT_surj`: every grid point and every tree time above `t₀` is a batch time;
* `gridSchedule_mean_ne_zero`: a batch carries mass for `a` only at a grid point of `a`;
* `gridSchedule_trees_le`: the tree edges inserted through batch `j` are exactly those with
  `τ f ≤ batchT j`.

**(2) Restored cells after the lifetime.** If the tree path of every edge `a` consists of tree
edges inserted by `life a` (in the algorithm: `L/κ_f ≤ L/τ_e` along the path), then zeroing every
slot of `a` at a batch time `> life a` (`cutH`) does not change the process state
(`stOf_cutH`), and the slot law with those cells omitted (`lifeSchedule`) gives every functional of
the state the same expectation (`Ex_lifeSchedule`).

**(3) Cells at or before `t₀`.** All such cells are empty except with probability at most
`∑_a c_a t₀` (`low_cells_nonzero_le`).

**Not proved here (gap).** (a) That the algorithm's sort order on timed events (time, then trees
before occurrences, then original-edge identifier, then copy) applied to the per-cell counts gives
exactly `evsOf` of the corresponding slot history. The ingredients are here: batch times are all
event times in increasing order (`batchT_strictMono`, `batchT_surj`), batch means are cell means
(`gridSchedule_mean_cell`), and tree insertions are batched by time (`gridSchedule_trees_le`); the
list-sorting argument itself is still open. (b) A joint law for the exact low cells (ending
`≤ t₀`) and the slot law, giving `P_alg ≤ P_slot + ∑_a c_a t₀` as a single inequality; only the
probability of the low cells being nonempty is bounded here.
-/

namespace ExactMinCut.Section09

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability Real
open scoped NNReal ENNReal

noncomputable section

/-! ### Grids -/

/-- A rounding grid with relative mesh `δ`. -/
structure IsGrid (δ : ℝ) (Γ : Set ℝ) : Prop where
  pos : ∀ p ∈ Γ, 0 < p
  dense : ∀ t, 0 < t → ∃ p ∈ Γ, (1 - δ) * t ≤ p ∧ p ≤ t
  lfin : ∀ x, 0 < x → ∀ y, (Γ ∩ Set.Icc x y).Finite

/-- The extended grid `{A k/(2^r 2D) : r ∈ ℤ, D < k ≤ 2D}` of §8.2. -/
def gridSet (A : ℝ) (D : ℕ) : Set ℝ :=
  {p | ∃ r : ℤ, ∃ k : ℕ, D < k ∧ k ≤ 2 * D ∧ p = gridPt A D r k}

theorem isGrid_gridSet {A : ℝ} (hA : 0 < A) {D : ℕ} (hD : 1 ≤ D) :
    IsGrid (1 / ((D : ℝ) + 1)) (gridSet A D) where
  pos := by
    rintro p ⟨r, k, hk1, _, rfl⟩
    have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    unfold gridPt; positivity
  dense := by
    intro t ht
    obtain ⟨r, k, hk1, hk2, h1, h2⟩ := grid_floor hA ht hD
    exact ⟨_, ⟨r, k, hk1, hk2, rfl⟩, h1, h2⟩
  lfin := by
    intro x hx y
    have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    -- the dyadic level is bounded on both sides
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (A / x) (by norm_num : (1 : ℝ) < 2)
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 * |y| / A + 1) (by norm_num : (1 : ℝ) < 2)
    refine ((Finset.Icc (-(M : ℤ)) (N : ℤ) ×ˢ Finset.Icc (D + 1) (2 * D)).finite_toSet.image
      (fun rk => gridPt A D rk.1 rk.2)).subset ?_
    rintro p ⟨⟨r, k, hk1, hk2, rfl⟩, hpx, hpy⟩
    have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hkD : (k : ℝ) ≤ 2 * D := by exact_mod_cast hk2
    have hkD' : (D : ℝ) < k := by exact_mod_cast hk1
    have h2r : (0 : ℝ) < 2 ^ r := zpow_pos (by norm_num) r
    unfold gridPt at hpx hpy
    refine ⟨(r, k), ?_, rfl⟩
    simp only [coe_product, coe_Icc, Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, by omega, hk2⟩
    · -- `2^{-M} < 2^r`
      by_contra hr
      push Not at hr
      have h1 : (2 : ℝ) ^ r ≤ 2 ^ (-(M : ℤ) - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-(M : ℤ) - 1) * 2 ^ M = 1 / 2 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), show -(M : ℤ) - 1 + M = -1 by ring]; norm_num
      have hpM : (0 : ℝ) < 2 ^ M := by positivity
      -- `p ≥ A (D+1)/(2^r 2D) > A/(2 · 2^r) ≥ A 2^M / 2 · 2 > |y|`
      have h3 : A * k / (2 ^ r * (2 * D)) ≥ A / (2 * 2 ^ r) := by
        rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hA h2r]
      have h4 : A / (2 * 2 ^ r) ≥ A * 2 ^ M / 1 := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
        have : 2 * 2 ^ r * 2 ^ M ≤ (1 : ℝ) := by nlinarith
        nlinarith
      have h5 : A * 2 ^ M > 2 * |y| := by
        have := (div_lt_iff₀ hA).1 (by linarith : 2 * |y| / A < 2 ^ M)
        linarith
      have := le_abs_self y
      linarith
    · -- `2^r < 2^N`
      by_contra hr
      push Not at hr
      have h1 : (2 : ℝ) ^ (N : ℤ) ≤ 2 ^ r := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_natCast] at h1
      have h3 : A * k / (2 ^ r * (2 * D)) ≤ A / 2 ^ r := by
        rw [div_le_div_iff₀ (by positivity) h2r]
        nlinarith [mul_pos hA h2r]
      have h4 : A / 2 ^ r < x := by
        rw [div_lt_iff₀ h2r]
        have := (div_lt_iff₀ hx).1 (lt_of_lt_of_le hN h1)
        linarith
      linarith

/-! ### The batch times -/

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

variable (Γ : E → Set ℝ) (Tr : Finset E) (τ : E → ℝ) (t₀ : ℝ)

/-- The batch-time set: `t₀`, then all grid points and tree times above `t₀`. -/
def Tset : Set ℝ := {x | x = t₀ ∨ (t₀ < x ∧ ((∃ a, x ∈ Γ a) ∨ ∃ f ∈ Tr, τ f = x))}

/-- The next batch time after `x`. -/
def nxt (x : ℝ) : ℝ :=
  if h : ∃ p ∈ Tset Γ Tr τ t₀, x < p ∧ ∀ q ∈ Tset Γ Tr τ t₀, x < q → p ≤ q then
    Classical.choose h else x + 1

omit [Fintype E] [DecidableEq E] [Nonempty E] in
lemma dif_pos' {c : Prop} [Decidable c] (hc : c) {α : Sort*} {t : c → α} {e : ¬c → α} :
    dite c t e = t hc := by simp [hc]

/-- The batch times. -/
def batchT : ℕ → ℝ
  | 0 => t₀
  | j + 1 => nxt Γ Tr τ t₀ (batchT j)

/-- The last grid point of `Γ a` at or before `t`. -/
def lastPt (a : E) (t : ℝ) : ℝ :=
  if h : ∃ p ∈ Γ a, p ≤ t ∧ ∀ q ∈ Γ a, q ≤ t → q ≤ p then Classical.choose h else 0

/-! ### The schedule -/

variable (cap : E → ℝ)

/-- The last grid point of `a` at or before batch time `j`. -/
def lp (a : E) (j : ℕ) : ℝ := lastPt Γ a (batchT Γ Tr τ t₀ j)

/-- Batch means: batch `0` lumps all cells of `a` ending at or before `t₀`; batch `j + 1` carries
the cell of `a` ending at `batchT (j+1)` (zero if that is not a grid point of `a`). -/
def gridMean : ℕ → E → ℝ≥0
  | 0, a => Real.toNNReal (cap a * lp Γ Tr τ t₀ a 0)
  | j + 1, a => Real.toNNReal (cap a * (lp Γ Tr τ t₀ a (j + 1) - lp Γ Tr τ t₀ a j))

/-- Batch trees: batch `0` inserts the tree edges with `τ f ≤ t₀`, batch `j + 1` those with
`τ f ∈ (batchT j, batchT (j+1)]`. -/
def gridTrees : ℕ → List E
  | 0 => (Tr.filter fun f => τ f ≤ t₀).toList
  | j + 1 => (Tr.filter fun f => batchT Γ Tr τ t₀ j < τ f ∧ τ f ≤ batchT Γ Tr τ t₀ (j + 1)).toList

/-- **The slot schedule of the rounded grids.** -/
def gridSchedule : Schedule E := ⟨batchT Γ Tr τ t₀, gridTrees Γ Tr τ t₀, gridMean Γ Tr τ t₀ cap⟩

variable {Γ Tr τ t₀ cap}
omit [Nonempty E] in
lemma tset_ge {x : ℝ} (hx : x ∈ Tset Γ Tr τ t₀) : t₀ ≤ x := by
  rcases hx with rfl | ⟨h, _⟩
  · exact le_rfl
  · exact h.le

variable {δ : ℝ} (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
include hΓ hδ ht₀

lemma tset_finite (y : ℝ) : (Tset Γ Tr τ t₀ ∩ Set.Iic y).Finite := by
  refine (((Set.finite_singleton t₀).union (Set.finite_iUnion fun a =>
    (hΓ a).lfin t₀ ht₀ y)).union ((Tr.finite_toSet).image τ)).subset ?_
  rintro x ⟨hx | ⟨hx1, ⟨a, ha⟩ | ⟨f, hf, rfl⟩⟩, hxy⟩
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨a, ha, hx1.le, hxy⟩))
  · exact Or.inr ⟨f, hf, rfl⟩

lemma exists_above (x : ℝ) : ∃ p ∈ Tset Γ Tr τ t₀, x < p := by
  set m := max x t₀
  have h1 : 0 < 1 - δ := by linarith
  have hs : 0 < (|m| + 1) / (1 - δ) := by positivity
  obtain ⟨p, hp, hp1, _⟩ := (hΓ (Classical.arbitrary E)).dense _ hs
  rw [mul_div_cancel₀ _ h1.ne'] at hp1
  have hm : m < p := by linarith [le_abs_self m]
  refine ⟨p, Or.inr ⟨lt_of_le_of_lt (le_max_right _ _) hm, Or.inl ⟨_, hp⟩⟩,
    lt_of_le_of_lt (le_max_left _ _) hm⟩

lemma exists_next (x : ℝ) :
    ∃ p ∈ Tset Γ Tr τ t₀, x < p ∧ ∀ q ∈ Tset Γ Tr τ t₀, x < q → p ≤ q := by
  obtain ⟨q0, hq0, hxq0⟩ := exists_above hΓ hδ ht₀ x
  set F := Tset Γ Tr τ t₀ ∩ Set.Iic q0 ∩ Set.Ioi x
  have hF : F.Finite := (tset_finite hΓ hδ ht₀ q0).subset Set.inter_subset_left
  obtain ⟨p, ⟨⟨hp, _⟩, hpx⟩, hmin⟩ := Set.exists_min_image F id hF ⟨q0, ⟨hq0, show q0 ≤ q0 from le_rfl⟩, hxq0⟩
  refine ⟨p, hp, hpx, fun q hq hxq => ?_⟩
  by_cases hqq : q ≤ q0
  · exact hmin q ⟨⟨hq, hqq⟩, hxq⟩
  · exact (hmin q0 ⟨⟨hq0, show q0 ≤ q0 from le_rfl⟩, hxq0⟩).trans (le_of_lt (not_le.1 hqq))

lemma nxt_spec (x : ℝ) :
    nxt Γ Tr τ t₀ x ∈ Tset Γ Tr τ t₀ ∧ x < nxt Γ Tr τ t₀ x ∧
      ∀ q ∈ Tset Γ Tr τ t₀, x < q → nxt Γ Tr τ t₀ x ≤ q := by
  have h := exists_next hΓ hδ ht₀ (Tr := Tr) (τ := τ) x
  unfold nxt
  rw [dif_pos' h]
  exact Classical.choose_spec h

lemma batchT_mem (j : ℕ) : batchT Γ Tr τ t₀ j ∈ Tset Γ Tr τ t₀ := by
  cases j with
  | zero => exact Or.inl rfl
  | succ j => exact (nxt_spec hΓ hδ ht₀ _).1

lemma batchT_lt (j : ℕ) : batchT Γ Tr τ t₀ j < batchT Γ Tr τ t₀ (j + 1) :=
  (nxt_spec hΓ hδ ht₀ _).2.1

lemma batchT_nogap (j : ℕ) {q : ℝ} (hq : q ∈ Tset Γ Tr τ t₀) (hjq : batchT Γ Tr τ t₀ j < q) :
    batchT Γ Tr τ t₀ (j + 1) ≤ q :=
  (nxt_spec hΓ hδ ht₀ _).2.2 q hq hjq

lemma batchT_strictMono : StrictMono (batchT Γ Tr τ t₀) :=
  strictMono_nat_of_lt_succ (batchT_lt hΓ hδ ht₀)

lemma batchT_ge (j : ℕ) : t₀ ≤ batchT Γ Tr τ t₀ j := tset_ge (batchT_mem hΓ hδ ht₀ j)

lemma batchT_pos (j : ℕ) : 0 < batchT Γ Tr τ t₀ j := lt_of_lt_of_le ht₀ (batchT_ge hΓ hδ ht₀ j)

/-- The batch times are unbounded. -/
lemma batchT_unbounded (y : ℝ) : ∃ j, y < batchT Γ Tr τ t₀ j := by
  by_contra hcon
  push Not at hcon
  exact Set.infinite_of_injective_forall_mem (batchT_strictMono hΓ hδ ht₀).injective
    (fun j => show batchT Γ Tr τ t₀ j ∈ Tset Γ Tr τ t₀ ∩ Set.Iic y from
      ⟨batchT_mem hΓ hδ ht₀ j, hcon j⟩) (tset_finite hΓ hδ ht₀ y)

/-- **Every point of the batch-time set is a batch time.** -/
theorem batchT_surj {q : ℝ} (hq : q ∈ Tset Γ Tr τ t₀) : ∃ j, batchT Γ Tr τ t₀ j = q := by
  have hex : ∃ j, q < batchT Γ Tr τ t₀ (j + 1) := by
    obtain ⟨j, hj⟩ := batchT_unbounded hΓ hδ ht₀ q
    exact ⟨j, hj.trans (batchT_lt hΓ hδ ht₀ j)⟩
  set j := Nat.find hex
  have hj : q < batchT Γ Tr τ t₀ (j + 1) := Nat.find_spec hex
  have hjle : batchT Γ Tr τ t₀ j ≤ q := by
    cases hjj : j with
    | zero => exact tset_ge hq
    | succ i =>
      have := Nat.find_min hex (show i < j by omega)
      push Not at this
      rwa [hjj] at *
  refine ⟨j, le_antisymm hjle ?_⟩
  by_contra hlt
  push Not at hlt
  exact absurd (batchT_nogap hΓ hδ ht₀ j hq hlt) (not_le.2 hj)

/-- **Relative mesh.** Consecutive batch times satisfy `t_{j+1} − t_j ≤ δ t_{j+1}`. -/
theorem batchT_mesh (j : ℕ) :
    batchT Γ Tr τ t₀ (j + 1) - batchT Γ Tr τ t₀ j ≤ δ * batchT Γ Tr τ t₀ (j + 1) := by
  set u := batchT Γ Tr τ t₀ j
  set w := batchT Γ Tr τ t₀ (j + 1)
  have hu : u = batchT Γ Tr τ t₀ j := rfl
  have hw : w = batchT Γ Tr τ t₀ (j + 1) := rfl
  have h1 : 0 < 1 - δ := by linarith
  have hu0 : t₀ ≤ u := batchT_ge hΓ hδ ht₀ j
  by_contra hcon
  push Not at hcon
  -- `(1 − δ) w > u`: a grid point strictly between `u` and `w` exists
  have hlt : u < (1 - δ) * w := by linarith
  set s := (u / (1 - δ) + w) / 2
  have hus : u / (1 - δ) < w := by rw [div_lt_iff₀ h1]; linarith
  have hs1 : u < (1 - δ) * s := by
    have : u = (1 - δ) * (u / (1 - δ)) := by field_simp
    have : (1 - δ) * (u / (1 - δ)) < (1 - δ) * s := mul_lt_mul_of_pos_left (by simp only [s]; linarith) h1
    linarith
  have hsw : s < w := by simp only [s]; linarith
  have hs0 : 0 < s := by
    have : 0 < (1 - δ) * s := lt_of_le_of_lt (by linarith) hs1
    exact pos_of_mul_pos_right this h1.le
  obtain ⟨p, hp, hp1, hp2⟩ := (hΓ (Classical.arbitrary E)).dense s hs0
  have hup : u < p := lt_of_lt_of_le hs1 hp1
  have hpT : p ∈ Tset Γ Tr τ t₀ := Or.inr ⟨lt_of_le_of_lt hu0 hup, Or.inl ⟨_, hp⟩⟩
  have := batchT_nogap hΓ hδ ht₀ j hpT hup
  rw [← hw] at this
  linarith

/-! ### Last grid points -/

lemma exists_lastPt (a : E) {t : ℝ} (ht : 0 < t) :
    ∃ p ∈ Γ a, p ≤ t ∧ ∀ q ∈ Γ a, q ≤ t → q ≤ p := by
  obtain ⟨p0, hp0, _, hp0t⟩ := (hΓ a).dense t ht
  have hF : (Γ a ∩ Set.Icc p0 t).Finite := (hΓ a).lfin p0 ((hΓ a).pos p0 hp0) t
  obtain ⟨p, ⟨hp, hp0p, hpt⟩, hmax⟩ := Set.exists_max_image _ id hF ⟨p0, hp0, le_rfl, hp0t⟩
  refine ⟨p, hp, hpt, fun q hq hqt => ?_⟩
  by_cases hq0 : p0 ≤ q
  · exact hmax q ⟨hq, hq0, hqt⟩
  · exact (le_of_lt (not_le.1 hq0)).trans hp0p

lemma lastPt_spec (a : E) {t : ℝ} (ht : 0 < t) :
    lastPt Γ a t ∈ Γ a ∧ lastPt Γ a t ≤ t ∧ ∀ q ∈ Γ a, q ≤ t → q ≤ lastPt Γ a t := by
  have h := exists_lastPt hΓ hδ ht₀ a ht
  unfold lastPt
  rw [dif_pos' h]
  exact Classical.choose_spec h

lemma lastPt_pos (a : E) {t : ℝ} (ht : 0 < t) : 0 < lastPt Γ a t :=
  (hΓ a).pos _ (lastPt_spec hΓ hδ ht₀ a ht).1

lemma lastPt_lower (a : E) {t : ℝ} (ht : 0 < t) : (1 - δ) * t ≤ lastPt Γ a t := by
  obtain ⟨p, hp, hp1, hp2⟩ := (hΓ a).dense t ht
  exact hp1.trans ((lastPt_spec hΓ hδ ht₀ a ht).2.2 p hp hp2)

lemma lastPt_mono (a : E) {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') :
    lastPt Γ a t ≤ lastPt Γ a t' := by
  have h := lastPt_spec hΓ hδ ht₀ a ht
  exact (lastPt_spec hΓ hδ ht₀ a (lt_of_lt_of_le ht htt)).2.2 _ h.1 (h.2.1.trans htt)

/-! ### The schedule satisfies the slot hypotheses -/

lemma lp_pos (a : E) (j : ℕ) : 0 < lp Γ Tr τ t₀ a j :=
  lastPt_pos hΓ hδ ht₀ a (batchT_pos (Tr := Tr) (τ := τ) hΓ hδ ht₀ j)

lemma lp_mono (a : E) (j : ℕ) : lp Γ Tr τ t₀ a j ≤ lp Γ Tr τ t₀ a (j + 1) :=
  lastPt_mono hΓ hδ ht₀ a (batchT_pos (Tr := Tr) (τ := τ) hΓ hδ ht₀ j) (batchT_lt (Tr := Tr) (τ := τ) hΓ hδ ht₀ j).le

omit [Nonempty E] hΓ hδ ht₀ in
lemma cumMean_succ' (S : Schedule E) (a : E) (n : ℕ) :
    cumMean S a (n + 1) = cumMean S a n + S.mean n a := by
  simp [cumMean, sum_range_succ]

/-- The cumulative mean through batch `j` is `c_a` times the last grid point `≤ batchT j`. -/
theorem cumMean_grid (hcap : ∀ a, 0 ≤ cap a) (a : E) (j : ℕ) :
    cumMean (gridSchedule Γ Tr τ t₀ cap) a (j + 1) = cap a * lp Γ Tr τ t₀ a j := by
  induction j with
  | zero =>
    rw [cumMean_succ']
    simp only [cumMean, range_zero, sum_empty, zero_add, gridSchedule, gridMean]
    exact Real.coe_toNNReal _ (mul_nonneg (hcap a) (lp_pos hΓ hδ ht₀ a 0).le)
  | succ j ih =>
    rw [cumMean_succ', ih]
    simp only [gridSchedule, gridMean]
    rw [Real.coe_toNNReal _ (mul_nonneg (hcap a) (sub_nonneg.2 (lp_mono hΓ hδ ht₀ a j)))]
    ring

/-- **Upper envelope (13).** -/
theorem gridSchedule_hhi (hcap : ∀ a, 0 ≤ cap a) (a : E) (j : ℕ) :
    cumMean (gridSchedule Γ Tr τ t₀ cap) a (j + 1) ≤ cap a * (gridSchedule Γ Tr τ t₀ cap).t j := by
  rw [cumMean_grid (Tr := Tr) (τ := τ) hΓ hδ ht₀ hcap]
  exact mul_le_mul_of_nonneg_left (lastPt_spec hΓ hδ ht₀ a (batchT_pos (Tr := Tr) (τ := τ) hΓ hδ ht₀ j)).2.1 (hcap a)

/-- **Lower envelope (13).** -/
theorem gridSchedule_hlo (hcap : ∀ a, 0 ≤ cap a) (a : E) (j : ℕ) :
    (1 - δ) * cap a * (gridSchedule Γ Tr τ t₀ cap).t j ≤
      cumMean (gridSchedule Γ Tr τ t₀ cap) a (j + 1) := by
  rw [cumMean_grid (Tr := Tr) (τ := τ) hΓ hδ ht₀ hcap]
  have := mul_le_mul_of_nonneg_left (lastPt_lower hΓ hδ ht₀ a (batchT_pos (Tr := Tr) (τ := τ) hΓ hδ ht₀ j)) (hcap a)
  simp only [gridSchedule]
  unfold lp
  linarith

theorem gridSchedule_hmesh (j : ℕ) :
    (gridSchedule Γ Tr τ t₀ cap).t (j + 1) - (gridSchedule Γ Tr τ t₀ cap).t j ≤
      δ * (gridSchedule Γ Tr τ t₀ cap).t (j + 1) :=
  batchT_mesh hΓ hδ ht₀ j

theorem gridSchedule_mono (j : ℕ) :
    (gridSchedule Γ Tr τ t₀ cap).t j ≤ (gridSchedule Γ Tr τ t₀ cap).t (j + 1) :=
  (batchT_lt (Tr := Tr) (τ := τ) hΓ hδ ht₀ j).le

omit hΓ hδ ht₀ in
theorem gridSchedule_t0 : (gridSchedule Γ Tr τ t₀ cap).t 0 = t₀ := rfl

/-- The lumped first batch has mean at most `c_a t₀`. -/
theorem gridSchedule_mean_zero (hcap : ∀ a, 0 ≤ cap a) (a : E) :
    ((gridSchedule Γ Tr τ t₀ cap).mean 0 a : ℝ) ≤ cap a * t₀ := by
  have h := cumMean_grid (Tr := Tr) (τ := τ) hΓ hδ ht₀ hcap a 0
  rw [cumMean_succ'] at h
  simp only [cumMean, range_zero, sum_empty, zero_add] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (lastPt_spec hΓ hδ ht₀ a (batchT_pos (Tr := Tr) (τ := τ) hΓ hδ ht₀ 0)).2.1 (hcap a)

/-- Every grid point above `t₀` is a batch time. -/
theorem grid_mem_batch {a : E} {p : ℝ} (hp : p ∈ Γ a) (hp0 : t₀ < p) :
    ∃ j, (gridSchedule Γ Tr τ t₀ cap).t j = p :=
  batchT_surj hΓ hδ ht₀ (Or.inr ⟨hp0, Or.inl ⟨a, hp⟩⟩)

/-- Every tree time above `t₀` is a batch time. -/
theorem tree_mem_batch {f : E} (hf : f ∈ Tr) (hp0 : t₀ < τ f) :
    ∃ j, (gridSchedule Γ Tr τ t₀ cap).t j = τ f :=
  batchT_surj hΓ hδ ht₀ (Or.inr ⟨hp0, Or.inr ⟨f, hf, rfl⟩⟩)

/-- Below `batchT (j+1)`, the last grid point of `a` is already reached at `batchT j`: no grid
point of `a` lies in `(batchT j, batchT (j+1))`. -/
theorem lp_prev {a : E} (j : ℕ) {q : ℝ} (hq : q ∈ Γ a) (hlt : q < batchT Γ Tr τ t₀ (j + 1)) :
    q ≤ lp Γ Tr τ t₀ a j := by
  have hqj : q ≤ batchT Γ Tr τ t₀ j := by
    by_contra hcon
    have hcon := lt_of_not_ge hcon
    have hqT : q ∈ Tset Γ Tr τ t₀ :=
      Or.inr ⟨lt_of_le_of_lt (batchT_ge (Tr := Tr) (τ := τ) hΓ hδ ht₀ j) hcon, Or.inl ⟨a, hq⟩⟩
    exact absurd (batchT_nogap (Tr := Tr) (τ := τ) hΓ hδ ht₀ j hqT hcon) (not_le.2 hlt)
  exact (lastPt_spec hΓ hδ ht₀ a (batchT_pos (Tr := Tr) (τ := τ) hΓ hδ ht₀ j)).2.2 q hq hqj

/-- **Batch means are cell means.** Batch `j + 1` carries mass for `a` only when `batchT (j+1)` is
a grid point of `a`; it is then `c_a` times the length of the cell ending there, whose left
endpoint `lp a j` is the largest grid point of `a` below `batchT (j+1)`. -/
theorem gridSchedule_mean_cell (hcap : ∀ a, 0 ≤ cap a) (a : E) (j : ℕ) :
    ((batchT Γ Tr τ t₀ (j + 1) ∉ Γ a) → (gridSchedule Γ Tr τ t₀ cap).mean (j + 1) a = 0) ∧
    ((batchT Γ Tr τ t₀ (j + 1) ∈ Γ a) →
      ((gridSchedule Γ Tr τ t₀ cap).mean (j + 1) a : ℝ) =
        cap a * (batchT Γ Tr τ t₀ (j + 1) - lp Γ Tr τ t₀ a j) ∧
      lp Γ Tr τ t₀ a j ∈ Γ a ∧ lp Γ Tr τ t₀ a j < batchT Γ Tr τ t₀ (j + 1) ∧
      ∀ q ∈ Γ a, q < batchT Γ Tr τ t₀ (j + 1) → q ≤ lp Γ Tr τ t₀ a j) := by
  have hsp := lastPt_spec hΓ hδ ht₀ a (batchT_pos (Tr := Tr) (τ := τ) hΓ hδ ht₀ (j + 1))
  have hspj := lastPt_spec hΓ hδ ht₀ a (batchT_pos (Tr := Tr) (τ := τ) hΓ hδ ht₀ j)
  have hmean : ((gridSchedule Γ Tr τ t₀ cap).mean (j + 1) a : ℝ) =
      cap a * (lp Γ Tr τ t₀ a (j + 1) - lp Γ Tr τ t₀ a j) := by
    simp only [gridSchedule, gridMean]
    exact Real.coe_toNNReal _ (mul_nonneg (hcap a) (sub_nonneg.2 (lp_mono hΓ hδ ht₀ a j)))
  have hjlt := batchT_lt (Tr := Tr) (τ := τ) hΓ hδ ht₀ j
  refine ⟨fun hn => ?_, fun hm => ?_⟩
  · -- the last grid point at `batchT (j+1)` is strictly below it, hence already at `batchT j`
    have hlt : lp Γ Tr τ t₀ a (j + 1) < batchT Γ Tr τ t₀ (j + 1) := by
      rcases hsp.2.1.lt_or_eq with h | h
      · exact h
      · exact absurd (h ▸ hsp.1) hn
    have h1 := lp_prev hΓ hδ ht₀ j hsp.1 hlt
    have h2 := lp_mono (Tr := Tr) (τ := τ) hΓ hδ ht₀ a j
    have : lp Γ Tr τ t₀ a (j + 1) = lp Γ Tr τ t₀ a j := le_antisymm h1 h2
    apply NNReal.coe_injective
    rw [hmean, this, sub_self, mul_zero, NNReal.coe_zero]
  · have hlpe : lp Γ Tr τ t₀ a (j + 1) = batchT Γ Tr τ t₀ (j + 1) :=
      le_antisymm hsp.2.1 (hsp.2.2 _ hm le_rfl)
    refine ⟨by rw [hmean, hlpe], hspj.1, lt_of_le_of_lt hspj.2.1 hjlt,
      fun q hq hlt => lp_prev hΓ hδ ht₀ j hq hlt⟩

/-- **Tree insertions.** The tree edges inserted through batch `j` are exactly those of `Tr` with
`τ f ≤ batchT j`. -/
theorem gridSchedule_trees_le (j : ℕ) (f : E) :
    (∃ b ≤ j, f ∈ (gridSchedule Γ Tr τ t₀ cap).trees b) ↔ f ∈ Tr ∧ τ f ≤ batchT Γ Tr τ t₀ j := by
  have hmono := (batchT_strictMono (Tr := Tr) (τ := τ) hΓ hδ ht₀).monotone
  constructor
  · rintro ⟨b, hb, hf⟩
    cases b with
    | zero =>
      simp only [gridSchedule, gridTrees, mem_toList, mem_filter] at hf
      exact ⟨hf.1, hf.2.trans (batchT_ge (Tr := Tr) (τ := τ) hΓ hδ ht₀ j)⟩
    | succ b =>
      simp only [gridSchedule, gridTrees, mem_toList, mem_filter] at hf
      exact ⟨hf.1, hf.2.2.trans (hmono hb)⟩
  · rintro ⟨hf, hτ⟩
    by_cases h0 : τ f ≤ t₀
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [gridSchedule, gridTrees, mem_toList, mem_filter]
      exact ⟨hf, h0⟩
    · have hex : ∃ b, τ f ≤ batchT Γ Tr τ t₀ b := ⟨j, hτ⟩
      set b := Nat.find hex
      have hb : τ f ≤ batchT Γ Tr τ t₀ b := Nat.find_spec hex
      have hbj : b ≤ j := Nat.find_min' hex hτ
      cases hbb : b with
      | zero => rw [hbb] at hb; exact absurd hb h0
      | succ b' =>
        have hlt := Nat.find_min hex (show b' < b by omega)
        refine ⟨b' + 1, hbb ▸ hbj, ?_⟩
        simp only [gridSchedule, gridTrees, mem_toList, mem_filter]
        rw [hbb] at hb
        exact ⟨hf, lt_of_not_ge hlt, hb⟩

end

/-! ### (2) Restored cells after the lifetime -/

noncomputable section

/-- Zero the outcomes of the slots in `Zs`. -/
def cutI (Zs : ℕ → Prop) (h : List ℕ) : List ℕ := h.mapIdx fun k x => if Zs k then 0 else x

@[simp] lemma cutI_length (Zs : ℕ → Prop) (h : List ℕ) : (cutI Zs h).length = h.length := by
  simp [cutI]

lemma cutI_snoc (Zs : ℕ → Prop) (h : List ℕ) (x : ℕ) :
    cutI Zs (h ++ [x]) = cutI Zs h ++ [if Zs h.length then 0 else x] := by
  simp [cutI, List.mapIdx_concat]

lemma cutI_take (Zs : ℕ → Prop) (h : List ℕ) (j : ℕ) : (cutI Zs h).take j = cutI Zs (h.take j) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [cutI, List.getElem_take, List.getElem_mapIdx]

lemma poisPMF_zero : poisPMF 0 = PMF.pure 0 := by
  ext n
  rw [poisPMF_apply, PMF.pure_apply]
  rcases n with _ | n
  · simp [pp]
  · simp [pp]

/-- **Omitting cells is zeroing them.** If the step law depends only on the slot index, then the
history law with the slots of `Zs` replaced by point masses at `0` is the image of the original
history law under `cutI Zs`. -/
theorem Ex_hist_cutI (P : List ℕ → PMF ℕ) (hP : ∀ h h' : List ℕ, h.length = h'.length → P h = P h')
    (Zs : ℕ → Prop) (n : ℕ) (f : List ℕ → ℝ≥0∞) :
    Ex (hist (fun h => if Zs h.length then PMF.pure 0 else P h) n) f =
      Ex (hist P n) (fun h => f (cutI Zs h)) := by
  have hb : ∀ (μ : PMF (List ℕ)) (k : List ℕ → PMF (List ℕ)) (g : List ℕ → ℝ≥0∞),
      Ex (μ.bind k) g = Ex μ (fun a => Ex (k a) g) := fun μ k g => Ex_bind μ k g
  induction n generalizing f with
  | zero => simp [hist, Ex_pure, cutI]
  | succ n ih =>
    simp only [hist]
    rw [hb, hb, ih]
    congr 1
    funext h
    rw [Ex_map, Ex_map]
    by_cases hz : Zs h.length
    · simp only [cutI_length, hz, ite_true, Ex_pure, Function.comp_def, cutI_snoc]
      rw [Ex_const]
    · simp only [cutI_length, hz, ite_false, Function.comp_def, cutI_snoc]
      rw [hP (cutI Zs h) h (cutI_length Zs h)]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]

variable (G : Multigraph V E) (K : ℕ) (S : Schedule E)

omit [Nonempty E] in
lemma step_tree_sub (st : PState E) (ev : Event E) : st.tree ⊆ (step G K st ev).tree := by
  cases ev with
  | tree e => simp [step]
  | occ e =>
    simp only [step]
    split_ifs <;> exact Subset.refl _

omit [Nonempty E] in
lemma runEvents_tree_sub (st : PState E) (l : List (Event E)) :
    st.tree ⊆ (runEvents G K st l).tree := by
  induction l generalizing st with
  | nil => exact Subset.refl _
  | cons ev l ih => exact (step_tree_sub G K st ev).trans (ih _)

omit [Nonempty E] in
lemma runEvents_trees_mem (st : PState E) (es : List E) :
    ∀ e ∈ es, e ∈ (runEvents G K st (es.map Event.tree)).tree := by
  induction es generalizing st with
  | nil => simp
  | cons e es ih =>
    intro f hf
    show f ∈ (runEvents G K (step G K st (.tree e)) (es.map Event.tree)).tree
    rcases List.mem_cons.1 hf with rfl | hf
    · exact runEvents_tree_sub G K _ _ (by simp [step])
    · exact ih _ f hf

lemma pre_tree_sub (k : ℕ) (st : PState E) : st.tree ⊆ (pre G K S k st).tree := by
  unfold pre
  split_ifs
  · exact runEvents_tree_sub G K _ _
  · exact Subset.refl _

lemma slotStep_tree_sub (k : ℕ) (st : PState E) (x : ℕ) :
    st.tree ⊆ (slotStep G K S k st x).tree :=
  (pre_tree_sub G K S k st).trans (runEvents_tree_sub G K _ _)

lemma pre_trees_mem (k : ℕ) (st : PState E) (hk : k % Fintype.card E = 0) :
    ∀ f ∈ S.trees (slotBatch (E := E) k), f ∈ (pre G K S k st).tree := by
  intro f hf
  unfold pre
  rw [ite_eq_left hk]
  exact runEvents_trees_mem G K _ _ f hf

lemma slotBatch_mul (b : ℕ) : slotBatch (E := E) (b * Fintype.card E) = b := by
  unfold slotBatch; exact Nat.mul_div_cancel _ Fintype.card_pos

/-- The trees of every batch started within `h` are inserted. -/
theorem stOf_tree (h : List ℕ) (b : ℕ) (hb : b * Fintype.card E < h.length) (f : E)
    (hf : f ∈ S.trees b) : f ∈ (stOf G K S h).tree := by
  induction h using List.reverseRecOn with
  | nil => simp at hb
  | append_singleton h x ih =>
    rw [stOf_snoc]
    rw [List.length_append, List.length_singleton] at hb
    rcases Nat.lt_or_ge (b * Fintype.card E) h.length with hlt | hge
    · exact slotStep_tree_sub G K S _ _ _ (ih hlt)
    · have heq : b * Fintype.card E = h.length := by omega
      unfold slotStep copies
      apply runEvents_tree_sub
      have hk : h.length % Fintype.card E = 0 := by rw [← heq]; simp
      refine pre_trees_mem G K S _ _ hk f ?_
      rw [← heq, slotBatch_mul]; exact hf

/-- Before the occurrences of slot `k = |h|`, the trees of all batches up to its own are in. -/
theorem pre_stOf_tree (h : List ℕ) (b : ℕ) (hb : b ≤ slotBatch (E := E) h.length) (f : E)
    (hf : f ∈ S.trees b) : f ∈ (pre G K S h.length (stOf G K S h)).tree := by
  by_cases hlt : b * Fintype.card E < h.length
  · exact pre_tree_sub G K S _ _ (stOf_tree G K S h b hlt f hf)
  · have h1 : b * Fintype.card E ≤ h.length := (Nat.le_div_iff_mul_le Fintype.card_pos).1 hb
    have heq : b * Fintype.card E = h.length := le_antisymm h1 (not_lt.1 hlt)
    have hk : h.length % Fintype.card E = 0 := by rw [← heq]; simp
    refine pre_trees_mem G K S _ _ hk f ?_
    rw [← heq, slotBatch_mul]; exact hf

variable {G K S}

lemma copies_fixed {Tr : Finset E} (hT : G.IsSpanningTree Tr) (st : PState E) (a : E)
    (hpath : pathSet (G := G) Tr (G.ends a).1 (G.ends a).2 ⊆ st.tree) (x : ℕ) :
    copies G K st a x = st := by
  induction x with
  | zero => rfl
  | succ x ih => rw [copies_succ, ih]; exact step_occ_of_pathSet G K hT a hpath

/-- **Restored cells change nothing.** Let `Tr` be a spanning tree whose edges are the inserted
initial-tree edges, and let `Zs` be a set of slots such that, for every slot `k ∈ Zs`, the tree
path of its edge is inserted no later than its batch. Then zeroing the slots of `Zs` does not
change the process state. -/
theorem stOf_cutI {Tr : Finset E} (hT : G.IsSpanningTree Tr) (Zs : ℕ → Prop)
    (hZ : ∀ k, Zs k → ∀ f ∈ pathSet (G := G) Tr (G.ends (slotEdge (E := E) k)).1
      (G.ends (slotEdge (E := E) k)).2, ∃ b ≤ slotBatch (E := E) k, f ∈ S.trees b)
    (h : List ℕ) : stOf G K S (cutI Zs h) = stOf G K S h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih =>
    rw [cutI_snoc, stOf_snoc, stOf_snoc, cutI_length, ih]
    split_ifs with hz
    · have hsub : pathSet (G := G) Tr (G.ends (slotEdge (E := E) h.length)).1
          (G.ends (slotEdge (E := E) h.length)).2 ⊆ (pre G K S h.length (stOf G K S h)).tree := by
        intro f hf
        obtain ⟨b, hb, hfb⟩ := hZ _ hz f hf
        exact pre_stOf_tree G K S h b hb f hfb
      unfold slotStep
      rw [copies_fixed hT _ _ hsub, copies_fixed hT _ _ hsub]
    · rfl

/-- The schedule with the cells of `Z` (batch, edge) omitted. -/
def lifeSchedule (S : Schedule E) (Z : ℕ → E → Prop) : Schedule E :=
  { S with mean := fun b a => if Z b a then 0 else S.mean b a }

omit [Fintype V] [DecidableEq V] in
lemma stOf_lifeSchedule (Z : ℕ → E → Prop) (h : List ℕ) :
    stOf G K (lifeSchedule S Z) h = stOf G K S h := rfl

omit [Fintype V] [DecidableEq V] in
lemma slotLawS_lifeSchedule (Z : ℕ → E → Prop) :
    slotLawS (lifeSchedule S Z) = fun h =>
      if Z (slotBatch (E := E) h.length) (slotEdge h.length) then PMF.pure 0 else slotLawS S h := by
  funext h
  simp only [slotLawS, lifeSchedule]
  split_ifs
  · exact poisPMF_zero
  · rfl

/-- **Restored cells (law level).** For the analysis, the grids are extended beyond the lifetime
and the omitted cells restored. If the tree path of the edge of every restored cell is inserted by
its batch, every functional of the sequence of prefix states has the same expectation under the
algorithm's law (restored cells omitted) and under the extended slot law. -/
theorem Ex_lifeSchedule {Tr : Finset E} (hT : G.IsSpanningTree Tr) (Z : ℕ → E → Prop)
    (hZ : ∀ b a, Z b a → ∀ f ∈ pathSet (G := G) Tr (G.ends a).1 (G.ends a).2,
      ∃ b' ≤ b, f ∈ S.trees b')
    (n : ℕ) (Φ : (ℕ → PState E) → ℝ≥0∞) :
    Ex (hist (slotLawS (lifeSchedule S Z)) n)
        (fun h => Φ fun j => stOf G K (lifeSchedule S Z) (h.take j)) =
      Ex (hist (slotLawS S) n) (fun h => Φ fun j => stOf G K S (h.take j)) := by
  rw [slotLawS_lifeSchedule]
  rw [Ex_hist_cutI (slotLawS S) (fun h h' hh => by simp only [slotLawS, hh])
    (fun k => Z (slotBatch (E := E) k) (slotEdge k))]
  congr 1
  funext h
  congr 1
  funext j
  rw [stOf_lifeSchedule, cutI_take]
  exact stOf_cutI hT _ (fun k hk => hZ _ _ hk) _

end

/-! ### (3) Cells at or before `t₀` -/

noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
variable {Γ : E → Set ℝ} {Tr : Finset E} {τ : E → ℝ} {t₀ : ℝ} {cap : E → ℝ} {δ : ℝ}

/-- **Cells at or before `t₀`.** In the grid schedule, the lumped first batch (all cells ending at
or before `t₀`) is nonempty with probability at most `∑_a c_a t₀`. -/
theorem low_cells_nonzero_le (hΓ : ∀ a, IsGrid δ (Γ a)) (hδ : δ < 1) (ht₀ : 0 < t₀)
    (hcap : ∀ a, 0 ≤ cap a) {n : ℕ} (hn : Fintype.card E ≤ n) :
    Ex (hist (slotLawS (gridSchedule Γ Tr τ t₀ cap)) n)
        (fun h => if ∃ k ∈ range (Fintype.card E), h.getD k 0 ≠ 0 then 1 else 0) ≤
      ENNReal.ofReal (∑ a, cap a * t₀) :=
  (first_batch_nonzero_le _ hn).trans (ENNReal.ofReal_le_ofReal (sum_le_sum fun a _ =>
    gridSchedule_mean_zero hΓ hδ ht₀ hcap a))

end

end ExactMinCut.Section09

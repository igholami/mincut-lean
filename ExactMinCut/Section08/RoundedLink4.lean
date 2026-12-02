import Mathlib
import ExactMinCut.Section08.RoundedLink3
import ExactMinCut.Section09.TZeroLimit
import ExactMinCut.Section08.Bridge82

/-!
# One edge: the machine's cell counts have the paper's Poisson cell-count law

Paper reference: §8.2–8.3, Lemma 8.3 (the counts of the cells of one edge are independent Poisson
with means `c_a (L/τ_e) 2^{−r−1}/D`).

The faithful step reads, for every edge, the counts of its countably many paper cells, indexed by
`i = rD + (2D − k)` (`Bridge82.paperPt`), with the law `LowCell.poisProd (pm x D)` — independent
`Po(pm x D i)`, `pm x D i = x 2^{−⌊i/D⌋−1}/D`. The machine generates an ordered list of cells
`(r, k)` (`GenSampler.edgeLaw`).

* `idx D (r, k) = rD + (2D − k)`, `cntI D l i`: the number of cells of `l` with index `i`.
* `cntI_iff`: on valid lists, `cntI D l = y` iff the truncated count vector is `yT R D y` (for `y`
  vanishing from `R D` on).
* `poisProd_singleton`: the mass of a finitely supported configuration under an infinite Poisson
  product (independence of the first `M` coordinates and the tail, `iIndepFun_infinitePi`).
* **`edge_law`**: for every finitely supported `y`, the machine's probability of the index count
  vector `y` equals `poisProd (pm x D) {y}` (`x = m`, the edge's mean) — the per-edge law of the
  paper's cell counts.
-/

namespace ExactMinCut.Section08.RoundedLaw

open Finset MeasureTheory ProbabilityTheory ExactMinCut.Section08 ExactMinCut.Section08.GenSampler
  ExactMinCut.Probability ExactMinCut.Section09
open scoped ENNReal NNReal

noncomputable section

/-! ### Cell indices -/

section Index

variable (D : ℕ)

/-- The paper's cell index of `(r, k)`. -/
def idx (c : ℕ × ℕ) : ℕ := c.1 * D + (2 * D - c.2)

/-- The number of cells with index `i`. -/
def cntI (l : List (ℕ × ℕ)) : ℕ → ℕ := fun i => l.countP fun c => idx D c = i

/-- Valid cells: `D < k ≤ 2D`. -/
def ValidL (l : List (ℕ × ℕ)) : Prop := ∀ c ∈ l, D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D

/-- The truncated target: cell `(j, k')` of `Cell R D` has index `jD + (D − 1 − k')`. -/
def yT (R : ℕ) (y : ℕ → ℕ) : Cell R D → ℕ
  | none => 0
  | some p => y (p.1 * D + (D - 1 - p.2))

lemma idx_div {c : ℕ × ℕ} (hc : D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D) : idx D c / D = c.1 := by
  have hD : 0 < D := by omega
  unfold idx
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (by omega), zero_add]

lemma trunc_some_iff (R : ℕ) {c : ℕ × ℕ} (hc : D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D) (p : Fin R × Fin D) :
    cellTrunc R D c = some p ↔ idx D c = p.1 * D + (D - 1 - p.2) := by
  have hp2 := p.2.isLt
  unfold cellTrunc idx
  constructor
  · intro h
    by_cases h' : c.1 < R ∧ D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D
    · rw [dite_eq_left h'] at h
      have h2 := Option.some.inj h
      rw [← h2]
      simp only
      omega
    · rw [dite_eq_right h'] at h; cases h
  · intro h
    have hr : c.1 = p.1 := by
      have := congrArg (fun x => x / D) h
      beta_reduce at this
      rw [Nat.add_comm (c.1 * D), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega), zero_add, Nat.add_comm (p.1 * D),
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add] at this
      exact this
    have hk : c.2 - (D + 1) = p.2 := by
      rw [hr] at h; omega
    rw [dite_eq_left ⟨by rw [hr]; exact p.1.isLt, hc.1, hc.2⟩]
    congr 1
    exact Prod.ext (Fin.ext hr) (Fin.ext hk)

lemma trunc_none_iff (R : ℕ) {c : ℕ × ℕ} (hc : D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D) :
    cellTrunc R D c = none ↔ R * D ≤ idx D c := by
  have hd := idx_div D hc
  unfold cellTrunc
  constructor
  · intro h
    split_ifs at h with h'
    have hr : R ≤ c.1 := by by_contra hr; exact h' ⟨by omega, hc⟩
    have := Nat.mul_le_mul_right D hr
    unfold idx; omega
  · intro h
    rw [dite_eq_right]
    rintro ⟨hr, -⟩
    unfold idx at h
    have : c.1 * D + (2 * D - c.2) < R * D := by
      have h4 : (c.1 + 1) * D ≤ R * D := Nat.mul_le_mul_right _ hr
      have h3 : (c.1 + 1) * D = c.1 * D + D := by ring
      omega
    omega

lemma cntV_map_eq (R : ℕ) (l : List (ℕ × ℕ)) (c : Cell R D) :
    cntV (l.map (cellTrunc R D)) c = l.countP fun x => cellTrunc R D x = c := by
  exact cntV_map_countP _ _ _

/-- **Index counts versus truncated counts.** -/
theorem cntI_iff (R : ℕ) {l : List (ℕ × ℕ)} (hl : ValidL D l) {y : ℕ → ℕ}
    (hy : ∀ i, R * D ≤ i → y i = 0) :
    cntI D l = y ↔ cntV (l.map (cellTrunc R D)) = yT D R y := by
  constructor
  · rintro rfl
    funext c
    rw [cntV_map_eq]
    cases c with
    | some p =>
      simp only [yT, cntI]
      exact List.countP_congr fun x hx => by
        simpa using trunc_some_iff D R (hl x hx) p
    | none =>
      simp only [yT]
      rw [List.countP_eq_zero]
      intro x hx hxn
      have hi := (trunc_none_iff D R (hl x hx)).1 (by simpa using hxn)
      have h1 := hy (idx D x) hi
      unfold cntI at h1
      rw [List.countP_eq_zero] at h1
      exact h1 x hx (by simp)
  · intro h
    funext i
    by_cases hi : i < R * D
    · have hD : 0 < D := by
        rcases Nat.eq_zero_or_pos D with h0 | h0
        · subst h0; simp at hi
        · exact h0
      let p : Fin R × Fin D := (⟨i / D, by
        rw [Nat.div_lt_iff_lt_mul hD]; exact hi⟩, ⟨D - 1 - i % D, by omega⟩)
      have hpi : p.1 * D + (D - 1 - p.2) = i := by
        simp only [p]
        have := Nat.mod_lt i hD
        have h2 : D - 1 - (D - 1 - i % D) = i % D := by omega
        rw [h2, Nat.mul_comm, Nat.div_add_mod]
      have hc := congrFun h (some p)
      rw [cntV_map_eq] at hc
      simp only [yT, hpi] at hc
      rw [← hc]
      unfold cntI
      refine List.countP_congr fun x hx => ?_
      have := trunc_some_iff D R (hl x hx) p
      rw [hpi] at this
      simpa using this.symm
    · rw [hy i (by omega)]
      have hc := congrFun h none
      rw [cntV_map_eq] at hc
      simp only [yT] at hc
      unfold cntI
      rw [List.countP_eq_zero]
      intro x hx hxi
      rw [List.countP_eq_zero] at hc
      apply hc x hx
      simp only [decide_eq_true_eq] at hxi ⊢
      exact (trunc_none_iff D R (hl x hx)).2 (by omega)

end Index

/-! ### Masses of an infinite Poisson product -/

section Mass

variable (μ : ℕ → ℝ≥0)

lemma poisProd_cyl (M : ℕ) (y : ℕ → ℕ) :
    LowCell.poisProd μ {ω | ∀ i < M, ω i = y i} = ∏ i ∈ range M, poisPMF (μ i) (y i) := by
  have : {ω : ℕ → ℕ | ∀ i < M, ω i = y i} = Set.pi (↑(range M)) (fun i => {y i}) := by
    ext ω; simp
  rw [this]
  refine (Measure.infinitePi_pi (μ := fun i => (poisPMF (μ i)).toMeasure) (s := range M)
    (t := fun i => {y i}) (fun i _ => measurableSet_singleton _)).trans ?_
  refine prod_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

lemma poisProd_inter (M : ℕ) (y : ℕ → ℕ) :
    LowCell.poisProd μ ({ω | ∀ i < M, ω i = y i} ∩ {ω | ∀ i, M ≤ i → ω i = 0}) =
      LowCell.poisProd μ {ω | ∀ i < M, ω i = y i} *
        LowCell.poisProd μ {ω | ∀ i, M ≤ i → ω i = 0} := by
  have hi := iIndepFun_infinitePi (P := fun i => (poisPMF (μ i)).toMeasure)
    (X := fun (_ : ℕ) (x : ℕ) => x) (fun _ => measurable_id)
  rw [iIndepFun_iff_iIndep] at hi
  have hind := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi
    (S := {i | i < M}) (T := {i | M ≤ i})
    (by rw [Set.disjoint_left]; intro i h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; omega)
  rw [Indep_iff] at hind
  apply hind
  · have : {ω : ℕ → ℕ | ∀ i < M, ω i = y i} =
        ⋂ i ∈ {i | i < M}, (fun ω : ℕ → ℕ => ω i) ⁻¹' {y i} := by ext; simp
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable _) fun i hi => ?_
    exact (le_iSup₂ (f := fun i (_ : i ∈ {i | i < M}) =>
      MeasurableSpace.comap (fun ω : ℕ → ℕ => ω i) inferInstance) i hi) _
      ⟨{y i}, measurableSet_singleton _, rfl⟩
  · have : {ω : ℕ → ℕ | ∀ i, M ≤ i → ω i = 0} =
        ⋂ i ∈ {i | M ≤ i}, (fun ω : ℕ → ℕ => ω i) ⁻¹' {0} := by ext; simp
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable _) fun i hi => ?_
    exact (le_iSup₂ (f := fun i (_ : i ∈ {i | M ≤ i}) =>
      MeasurableSpace.comap (fun ω : ℕ → ℕ => ω i) inferInstance) i hi) _
      ⟨{0}, measurableSet_singleton _, rfl⟩

lemma prod_poisPMF_zero_pos (M : ℕ) : ∏ i ∈ range M, poisPMF (μ i) 0 ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro _ _
  rw [poisPMF_apply]
  simp [pp, Real.exp_pos]

lemma prod_poisPMF_ne_top (M : ℕ) : ∏ i ∈ range M, poisPMF (μ i) 0 ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _

/-- The tail of an infinite Poisson product is empty with probability `Po(m){0}/∏_{i<M} Po(μ_i){0}`. -/
lemma poisProd_tail {m : ℝ≥0} (hμ : HasSum μ m) (M : ℕ) :
    LowCell.poisProd μ {ω | ∀ i, M ≤ i → ω i = 0} =
      poisPMF m 0 / ∏ i ∈ range M, poisPMF (μ i) 0 := by
  rw [ENNReal.eq_div_iff (prod_poisPMF_zero_pos μ M) (prod_poisPMF_ne_top μ M),
    ← poisProd_cyl, ← poisProd_inter, ← TZero.poisProd_allzero hμ]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ i
    rcases lt_or_ge i M with h | h
    · exact h1 i h
    · exact h2 i h
  · intro h; exact ⟨fun i _ => h i, fun i _ => h i⟩

/-- **The mass of a finitely supported configuration.** -/
theorem poisProd_singleton {m : ℝ≥0} (hμ : HasSum μ m) (M : ℕ) (y : ℕ → ℕ)
    (hy : ∀ i, M ≤ i → y i = 0) :
    LowCell.poisProd μ {y} = (∏ i ∈ range M, poisPMF (μ i) (y i)) *
      (poisPMF m 0 / ∏ i ∈ range M, poisPMF (μ i) 0) := by
  rw [← poisProd_cyl, ← poisProd_tail μ hμ, ← poisProd_inter]
  congr 1
  ext ω
  simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl; exact ⟨fun i _ => rfl, hy⟩
  · rintro ⟨h1, h2⟩
    funext i
    rcases lt_or_ge i M with h | h
    · exact h1 i h
    · rw [h2 i h, hy i h]

end Mass

/-! ### One edge -/

section Edge

variable (D : ℕ) [NeZero D]

/-- The paper's cell means of an edge with total mean `x`: `x 2^{−⌊i/D⌋−1}/D`. -/
def pm (x : ℝ) (i : ℕ) : ℝ≥0 := Real.toNNReal (x * ((1 / 2 : ℝ) ^ (i / D + 1) / D))

lemma hasSum_pm (x : ℝ≥0) : HasSum (pm D x) x := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have h := Bridge82.hasSum_paperMean (E := Unit) (fun _ => (x : ℝ)) (fun _ => 1) D hD () (by simp)
  convert h using 1
  · funext i
    simp [pm, Bridge82.paperMean]
  · simp

lemma sum_range_mul (R : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (R * D), f (i / D) = D * ∑ j ∈ range R, f j := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have : ∀ x ∈ range D, f ((R * D + x) / D) = f R := fun x hx => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (mem_range.1 hx), zero_add]
    rw [Finset.sum_congr rfl this]
    simp

lemma sum_pm (x : ℝ≥0) (R : ℕ) :
    ∑ i ∈ range (R * D), (pm D x i : ℝ) = x * (1 - (1 / 2 : ℝ) ^ R) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have h1 : ∀ i, (pm D x i : ℝ) = x * ((1 / 2 : ℝ) ^ (i / D + 1) / D) := fun i => by
    unfold pm; rw [Real.coe_toNNReal _ (by positivity)]
  simp_rw [h1]
  rw [sum_range_mul D R (fun j => (x : ℝ) * ((1 / 2 : ℝ) ^ (j + 1) / D))]
  have h2 : ∑ j ∈ range R, (x : ℝ) * ((1 / 2 : ℝ) ^ (j + 1) / D) =
      x * (∑ j ∈ range R, (1 / 2 : ℝ) ^ (j + 1)) / D := by
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hg : ∑ j ∈ range R, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ R := by
    linarith [geom_half R]
  rw [h2, hg]
  field_simp

lemma prod_reindex (R : ℕ) (g : ℕ → ℝ≥0∞) :
    ∏ p : Fin R × Fin D, g (p.1 * D + (D - 1 - p.2)) = ∏ i ∈ range (R * D), g i := by
  rw [Finset.prod_range (fun i => g i)]
  let e : Fin R × Fin D ≃ Fin (R * D) :=
    (Equiv.prodCongr (Equiv.refl _) Fin.revPerm).trans finProdFinEquiv
  refine Fintype.prod_equiv e _ _ fun p => ?_
  congr 1
  have h1 : ((e p : Fin (R * D)) : ℕ) = (Fin.rev p.2 : ℕ) + D * p.1 := by
    simp [e, finProdFinEquiv_apply_val]
  rw [h1, Fin.val_rev]
  have := p.2.isLt
  rw [Nat.mul_comm D]; omega

/-- **One edge: the machine's index counts have the paper's cell-count law.** -/
theorem edge_law (x : ℝ≥0) (y : ℕ → ℕ) (R : ℕ) (hy : ∀ i, R * D ≤ i → y i = 0) :
    ((edgeLaw x D).map (cntI D)) y = LowCell.poisProd (pm D x) {y} := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  -- the machine side
  have hmach : ((edgeLaw x D).map (cntI D)) y =
      ((edgeLaw x D).map fun l => cntV (l.map (cellTrunc R D))) (yT D R y) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun l => ?_
    by_cases hl : edgeLaw x D l = 0
    · simp [hl]
    have hv : ValidL D l := by
      intro c hc
      rw [edgeLaw_apply] at hl
      have hne : cellPMF D c ≠ 0 := by
        intro h0
        apply hl
        rw [List.prod_eq_zero (List.mem_map.2 ⟨c, hc, h0⟩), mul_zero]
      by_contra hk
      rw [cellPMF_apply, ite_eq_right hk] at hne
      exact hne rfl
    have := cntI_iff D R hv hy
    by_cases h1 : y = cntI D l
    · rw [ite_eq_left h1, ite_eq_left (this.1 h1.symm).symm]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (this.2 h2.symm).symm]
  rw [hmach, edge_cnt_trunc, Fintype.prod_option]
  rw [poisProd_singleton (pm D x) (hasSum_pm D x) (R * D) y hy]
  simp only [yT]
  -- the `some` cells
  have hsome : ∏ p : Fin R × Fin D, ENNReal.ofReal (pp ((x : ℝ) * cellProb R D (some p))
      (y (p.1 * D + (D - 1 - p.2)))) = ∏ i ∈ range (R * D), poisPMF (pm D x i) (y i) := by
    rw [← prod_reindex D R (fun i => poisPMF (pm D x i) (y i))]
    refine Fintype.prod_congr _ _ fun p => ?_
    rw [poisPMF_apply]
    congr 2
    unfold pm cellProb
    have hidx : (p.1 * D + (D - 1 - p.2)) / D = p.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hidx, Real.coe_toNNReal _ (by positivity)]
  rw [hsome, mul_comm]
  congr 1
  -- the lumped cell
  rw [ENNReal.eq_div_iff (prod_poisPMF_zero_pos _ _) (prod_poisPMF_ne_top _ _)]
  simp only [poisPMF_apply, pp, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    cellProb]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_sum, ← Real.exp_add]
  congr 2
  rw [Finset.sum_neg_distrib, sum_pm D x R]
  ring

end Edge

end

end ExactMinCut.Section08.RoundedLaw

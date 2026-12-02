import Mathlib
import ExactMinCut.Section06.Lemma_6_1_Joint

/-!
# The base tree distribution: the whole §6 procedure as one probability space, and Corollary 6.2

Paper reference: §6, Lemma 6.1 and Corollary 6.2. The procedure: select a scale `U` (§6.2), run
the `(n−1)L` certificate choices at `U` (§6.3), return a uniform member of the first `k` forests,
and choose one proportional original representative for each of its aggregate pairs (§6.4).

**The probability space.** `full` is a PMF on `Outcome` (scale, forest state, index, representative
map) built from
* the joint law `joint` (`Lemma_6_1_Joint.lean`): scale from `μS`, then `lawAt` at that scale;
* `idxLaw k`: the uniform index in `{0, …, k−1}` with `k = ⌊199A/400⌋` (`kOf`);
* `repLaw`: independent proportional representatives, `P[r e = a] = c_a / c_e` for `pair a = e`.

The returned tree of original edges is `tree ω = r(F_j)`, the image of forest `j` under the
representative map. `Outcome` carries the discrete σ-algebra; `full.toMeasure` is the measure.

**Results.**
* `full_bad`: `P[Eᶜ] ≤ δ₁ + δ₂` for `E = {scale good and first k forests complete}`.
* `full_label`: for every `z ∈ [0,1]^O`, `∫ 1_E ∑_{a∈T} z_a ≤ 101/(50λ) ∑_a c_a z_a` (Lemma 6.1's label
  bound for the actual returned original-edge set `T`, as a Bochner integral).
* `scale_bad_le`: **δ₁ from scale selection.** If the scale is the binary-search output
  `U = 2^{bsearch+1} w` of tests `t s i` and each test `i ≤ T` errs (true at `2^i w ≤ λ`, or false at
  `2^i w ≥ 16λ`) with probability `≤ bᵢ`, then `P[scale not good] ≤ ∑ bᵢ` (`w ≤ λ`, `16λ ≤ 2^T w`).
* `base_distribution_cor_6_2`: **Corollary 6.2 for the composed procedure.** With
  `∑ bᵢ + δ₂ ≤ 1/2000` and `L` as in `L_choice`: `P[T avoids B₀] ≥ 97/10000` for `c(B₀) ≤ .49λ`,
  `P[|T ∩ B₁| ≤ 1] ≥ 2521/10000` for `c(B₁) ≤ .74λ`, `P[|T ∩ B₂| ≤ 2] > 326/1000` for `c(B₂) ≤ λ`.

**Remaining hypotheses (stated, not proved here).**
* The per-test error bounds `bᵢ` are hypotheses on the law `μS` of the test outcomes. The
  per-test bounds of `ScaleSelection.lean` (`test_low`, `test_high`) are proved for the independent
  sampler of `ScaleTest.lean` under that file's hypotheses (cut means `(L_s/k) c_k(δS)`, Matula's
  approximation); they are not instantiated into a PMF `μS` here.
* Every aggregate pair has an original edge (`pair` surjective).
* That `T` is a spanning tree on `E` (the first `k` forests span) is not restated here; the
  corollary's three probabilities do not use it.
* Running time / work cap are not addressed.
-/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability MeasureTheory
open scoped ENNReal

noncomputable section

/-! ### Generic PMF ↔ measure bridge -/

section Bridge

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

lemma measureReal_eq_Ex (p : PMF X) {A : Set X} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    p.toMeasure.real A = (Ex p (fun x => if x ∈ A then 1 else 0)).toReal := by
  rw [Ex_indicator_eq, measureReal_def, p.toMeasure_apply_eq_toOuterMeasure_apply hA]

lemma integrable_of_bound (p : PMF X) {f : X → ℝ} (hm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {C : ℝ}
    (hC : ∀ x, f x ≤ C) : Integrable f p.toMeasure :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hC x)

/-- **The integral of a bounded nonnegative function is the `ℝ≥0∞` expectation.** -/
lemma integral_le_of_Ex (p : PMF X) {f : X → ℝ} (hm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {C B : ℝ}
    (hC : ∀ x, f x ≤ C) (hB : 0 ≤ B) (h : Ex p (fun x => ENNReal.ofReal (f x)) ≤ ENNReal.ofReal B) :
    ∫ x, f x ∂p.toMeasure ≤ B := by
  rw [PMF.integral_eq_tsum p f (integrable_of_bound p hm hf0 hC)]
  have : ∑' x, (p x).toReal • f x = (Ex p (fun x => ENNReal.ofReal (f x))).toReal := by
    unfold Ex
    rw [ENNReal.tsum_toReal_eq]
    · refine tsum_congr fun x => ?_
      rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 x)]
    · intro x; exact ENNReal.mul_ne_top (PMF.apply_ne_top p x) ENNReal.ofReal_ne_top
  rw [this]
  exact ENNReal.toReal_le_of_le_ofReal hB h

end Bridge

lemma Ex_finsum {β ι : Type*} (μ : PMF β) (A : Finset ι) (h : ι → β → ℝ≥0∞) :
    Ex μ (fun b => ∑ i ∈ A, h i b) = ∑ i ∈ A, Ex μ (h i) := by
  unfold Ex
  simp_rw [mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

/-! ### Uniform index and representatives -/

/-- The uniform index in `{0, …, k−1}`. -/
def idxLaw (k : ℕ) : PMF ℕ :=
  if h : 0 < k then PMF.uniformOfFinset (range k) (nonempty_range_iff.2 h.ne') else PMF.pure 0

lemma Ex_idxLaw {k : ℕ} (hk : 0 < k) (g : ℕ → ℝ≥0∞) :
    Ex (idxLaw k) g = (∑ j ∈ range k, g j) / k := by
  unfold idxLaw Ex
  simp only [hk, dite_true]
  rw [tsum_eq_sum (s := range k) (fun j hj => by rw [PMF.uniformOfFinset_apply]; simp [hj])]
  rw [ENNReal.div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp [PMF.uniformOfFinset_apply, hj]

section Reps

variable {O E : Type*} [Fintype O] [Fintype E] [DecidableEq E] {pair : O → E} {c : O → ℝ}

lemma repProb_nonneg (hc : ∀ a, 0 < c a) (e : E) (a : O) : 0 ≤ repProb pair c e a := by
  unfold repProb
  split_ifs with h
  · exact div_nonneg (hc a).le (pcap_pos hc ⟨a, h⟩).le
  · exact le_rfl

lemma sum_q (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (e : E) :
    ∑ a, ENNReal.ofReal (repProb pair c e a) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => repProb_nonneg hc e a), sum_repProb hc (hsurj e),
    ENNReal.ofReal_one]

/-- Independent proportional representatives for all pairs. -/
def repLaw (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) : PMF (E → O) :=
  PMF.ofFintype (fun r => ∏ e, ENNReal.ofReal (repProb pair c e (r e))) (by
    rw [← Fintype.prod_sum (fun e a => ENNReal.ofReal (repProb pair c e a))]
    exact prod_eq_one fun e _ => sum_q hc hsurj e)

/-- The representative of `e` has law `repProb e`. -/
lemma Ex_repLaw_coord (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (e : E)
    (f : O → ℝ≥0∞) :
    Ex (repLaw hc hsurj) (fun r => f (r e)) = ∑ a, ENNReal.ofReal (repProb pair c e a) * f a := by
  unfold Ex
  rw [tsum_fintype]
  simp only [repLaw, PMF.ofFintype_apply]
  have key : ∀ r : E → O, (∏ e', ENNReal.ofReal (repProb pair c e' (r e'))) * f (r e) =
      ∏ e', (ENNReal.ofReal (repProb pair c e' (r e')) * (if e' = e then f (r e') else 1)) := by
    intro r
    rw [prod_mul_distrib, prod_ite_eq' univ e]
    simp
  simp_rw [key]
  rw [← Fintype.prod_sum (fun e' a => ENNReal.ofReal (repProb pair c e' a) *
    (if e' = e then f a else 1))]
  have h2 : ∀ e', ∑ a, ENNReal.ofReal (repProb pair c e' a) * (if e' = e then f a else 1) =
      if e' = e then ∑ a, ENNReal.ofReal (repProb pair c e a) * f a else 1 := by
    intro e'
    by_cases h : e' = e
    · subst h; simp
    · simp [h, sum_q hc hsurj]
  rw [Fintype.prod_congr _ _ h2, prod_ite_eq' univ e]
  simp

/-- Expected label of the representatives of a set of pairs. -/
lemma Ex_repLaw_label (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair) (A : Finset E)
    (z : O → ℝ) (hz0 : ∀ a, 0 ≤ z a) :
    Ex (repLaw hc hsurj) (fun r => ∑ e ∈ A, ENNReal.ofReal (z (r e))) =
      ∑ e ∈ A, ENNReal.ofReal (∑ a, repProb pair c e a * z a) := by
  rw [Ex_finsum]
  refine sum_congr rfl fun e _ => ?_
  rw [Ex_repLaw_coord hc hsurj e (fun a => ENNReal.ofReal (z a)),
    ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (repProb_nonneg hc e a) (hz0 a))]
  refine sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_mul (repProb_nonneg hc e a)]

end Reps

lemma sum_image_le' {α β : Type*} [DecidableEq α] [DecidableEq β] (r : α → β) (A : Finset α)
    (z : β → ℝ) (hz : ∀ b, 0 ≤ z b) : ∑ b ∈ A.image r, z b ≤ ∑ a ∈ A, z (r a) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [image_insert, sum_insert hx]
    by_cases h : r x ∈ A.image r
    · rw [insert_eq_of_mem h]; linarith [hz (r x)]
    · rw [sum_insert h]; linarith

/-! ### The composed procedure -/

/-- An outcome of the whole procedure: scale, forest state, index, representative map. -/
structure Outcome (S E O : Type*) where
  scale : S
  st : PState E
  idx : ℕ
  rep : E → O

instance {S E O : Type*} : MeasurableSpace (Outcome S E O) := ⊤

lemma outcome_measurableSet {S E O : Type*} (A : Set (Outcome S E O)) : MeasurableSet A :=
  MeasurableSpace.measurableSet_top

lemma outcome_measurable {S E O Y : Type*} [MeasurableSpace Y] (f : Outcome S E O → Y) :
    Measurable f := fun _ _ => outcome_measurableSet _

instance {S E O : Type*} : MeasurableSingletonClass (Outcome S E O) :=
  ⟨fun _ => outcome_measurableSet _⟩

/-- The returned set of original edges: the representatives of forest `idx`. -/
def tree {S E O : Type*} (ω : Outcome S E O) : Finset O := (ω.st.acc ω.idx).image ω.rep

variable {V E O S : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
  [Fintype O]

variable (G : Multigraph V E) (L : ℕ) {ord : V → ℕ} (hinj : Function.Injective ord)
  (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hV : 1 < Fintype.card V)
  (μS : PMF S) (Uof : S → ℝ) (hpos : ∀ s, 0 < Uof s)
  {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)

/-- Index and representatives after a joint outcome. -/
def tail (p : S × PState E) : PMF (Outcome S E O) :=
  (idxLaw (kOf G L Uof p.1)).bind fun j => (repLaw hc hsurj).map fun r => ⟨p.1, p.2, j, r⟩

/-- **The law of the whole procedure.** -/
def full : PMF (Outcome S E O) :=
  (joint G L hinj hloop hsimple hV μS Uof hpos).bind (tail G L Uof hc hsurj)

/-- The analysis event `E`: good scale and complete prefix. -/
def Ev : Set (Outcome S E O) := {ω | ¬Bad G L Uof (ω.scale, ω.st)}

lemma Ex_tail (p : S × PState E) (f : Outcome S E O → ℝ≥0∞) :
    Ex (tail G L Uof hc hsurj p) f =
      Ex (idxLaw (kOf G L Uof p.1)) (fun j => Ex (repLaw hc hsurj) (fun r => f ⟨p.1, p.2, j, r⟩)) := by
  unfold tail
  rw [Ex_bind]
  simp only [Ex_map]
  rfl

lemma kOf_pos {s : S} (hlam : 0 < G.minCut) (hL : 32000 ≤ L) (hg : GoodScale G Uof s) :
    0 < kOf G L Uof s := by
  obtain ⟨hA, -⟩ := scale_window hlam hg.1 hg.2 hL
  unfold kOf
  exact Nat.floor_pos.2 (by linarith)

variable {G L Uof hinj hloop hsimple hV μS hpos hc hsurj}

/-- **`P[Eᶜ] ≤ δ₁ + δ₂` on the composed space.** -/
theorem full_bad (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    {δ₁ δ₂ : ℝ} (hδ1' : 0 ≤ δ₁) (hδ2 : 0 < δ₂)
    (hδ1 : Ex μS (fun s => if GoodScale G Uof s then 0 else 1) ≤ ENNReal.ofReal δ₁)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / δ₂) ≤ L) :
    (full G L hinj hloop hsimple hV μS Uof hpos hc hsurj).toMeasure.real (Ev G L Uof)ᶜ ≤
      δ₁ + δ₂ := by
  rw [measureReal_eq_Ex _ (outcome_measurableSet _)]
  have h : Ex (full G L hinj hloop hsimple hV μS Uof hpos hc hsurj)
      (fun ω => if ω ∈ (Ev G L Uof)ᶜ then 1 else 0) =
      Ex (joint G L hinj hloop hsimple hV μS Uof hpos) (fun p => if Bad G L Uof p then 1 else 0) := by
    unfold full
    rw [Ex_bind]
    refine tsum_congr fun p => ?_
    congr 1
    rw [Ex_tail]
    have h1 : ∀ j, Ex (repLaw hc hsurj) (fun r =>
        (fun ω => if ω ∈ (Ev G L Uof)ᶜ then (1 : ℝ≥0∞) else 0)
          (⟨p.1, p.2, j, r⟩ : Outcome S E O)) = if Bad G L Uof p then 1 else 0 := by
      intro j
      have : (fun r : E → O => (fun ω => if ω ∈ (Ev G L Uof)ᶜ then (1 : ℝ≥0∞) else 0)
          (⟨p.1, p.2, j, r⟩ : Outcome S E O)) = fun _ => if Bad G L Uof p then 1 else 0 := by
        funext r
        simp [Ev]
      rw [this, Ex_const]
    simp_rw [h1]
    exact Ex_const _ _
  rw [h]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
  refine (joint_bad_le G L hinj hloop hsimple hV μS Uof hpos hMA hlam hL hδ2 hδ1 hLc).trans ?_
  rw [ENNReal.ofReal_add hδ1' hδ2.le]

/-- **Lemma 6.1's label bound for the returned original-edge set (ℝ≥0∞ form).** -/
theorem full_label_Ex (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (hcap : ∀ e, G.cap e = pcap pair c e) (z : O → ℝ) (hz0 : ∀ a, 0 ≤ z a) (hz1 : ∀ a, z a ≤ 1) :
    Ex (full G L hinj hloop hsimple hV μS Uof hpos hc hsurj)
        (fun ω => if ω ∈ Ev G L Uof then ENNReal.ofReal (∑ a ∈ tree ω, z a) else 0) ≤
      ENNReal.ofReal (101 / (50 * G.minCut) * ∑ a, c a * z a) := by
  refine le_trans ?_ (joint_label G L hinj hloop hsimple hV μS Uof hpos hMA hlam hL pair c z hc hz0
    hz1 hcap)
  unfold full
  rw [Ex_bind]
  refine ENNReal.tsum_le_tsum fun p => mul_le_mul_right ?_ _
  rw [Ex_tail]
  by_cases hg : GoodScale G Uof p.1
  · simp only [hg, ite_true]
    have hk := kOf_pos G L Uof hlam hL hg
    rw [← Ex_idxLaw hk]
    refine Ex_mono _ fun j => ?_
    rw [← Ex_repLaw_label hc hsurj _ z hz0]
    refine Ex_mono _ fun r => ?_
    by_cases hE : (⟨p.1, p.2, j, r⟩ : Outcome S E O) ∈ Ev G L Uof
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hE)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => hz0 (r e))]
      exact ENNReal.ofReal_le_ofReal (sum_image_le' r _ z hz0)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hE)]
      exact zero_le
  · simp only [hg, ite_false]
    refine le_of_eq ?_
    have : ∀ j, Ex (repLaw hc hsurj) (fun r =>
        (fun ω => if ω ∈ Ev G L Uof then ENNReal.ofReal (∑ a ∈ tree ω, z a) else 0)
          (⟨p.1, p.2, j, r⟩ : Outcome S E O)) = 0 := by
      intro j
      have : (fun r : E → O =>
          (fun ω => if ω ∈ Ev G L Uof then ENNReal.ofReal (∑ a ∈ tree ω, z a) else 0)
            (⟨p.1, p.2, j, r⟩ : Outcome S E O)) = fun _ => 0 := by
        funext r
        have hb : Bad G L Uof (p.1, p.2) := Or.inl hg
        simp [Ev, hb]
      rw [this, Ex_const]
    simp_rw [this]
    exact Ex_const _ _

/-- **Lemma 6.1's label bound for the returned original-edge set (integral form).** -/
theorem full_label (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (hcap : ∀ e, G.cap e = pcap pair c e) (z : O → ℝ) (hz0 : ∀ a, 0 ≤ z a) (hz1 : ∀ a, z a ≤ 1) :
    ∫ ω, (Ev G L Uof).indicator (fun ω => ∑ a ∈ tree ω, z a) ω
        ∂(full G L hinj hloop hsimple hV μS Uof hpos hc hsurj).toMeasure ≤
      101 / (50 * G.minCut) * ∑ a, c a * z a := by
  have hf0 : ∀ ω, 0 ≤ (Ev G L Uof).indicator (fun ω => ∑ a ∈ tree ω, z a) ω := fun ω =>
    Set.indicator_nonneg (fun ω _ => sum_nonneg fun a _ => hz0 a) ω
  refine integral_le_of_Ex _ (outcome_measurable _) hf0 (C := ∑ a, z a) ?_ ?_ ?_
  · intro ω
    rw [Set.indicator_apply]
    split_ifs
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hz0 a
    · exact sum_nonneg fun a _ => hz0 a
  · exact mul_nonneg (div_nonneg (by norm_num) (by positivity))
      (sum_nonneg fun a _ => mul_nonneg (hc a).le (hz0 a))
  · refine le_trans (le_of_eq ?_) (full_label_Ex (μS := μS) (hinj := hinj) (hloop := hloop)
      (hsimple := hsimple) (hV := hV) (hpos := hpos) (hc := hc) (hsurj := hsurj) hMA hlam hL hcap
      z hz0 hz1)
    unfold Ex
    refine tsum_congr fun ω => ?_
    congr 1
    dsimp only
    rw [Set.indicator_apply]
    split_ifs <;> simp

/-! ### δ₁ from scale selection -/

/-- The binary-search scale `U = 2^{bsearch+1} w`. -/
def Ubs (t : S → ℕ → Bool) (w : ℝ) (T : ℕ) (s : S) : ℝ := 2 ^ (bsearch (t s) 0 T + 1) * w

lemma Ubs_pos (t : S → ℕ → Bool) {w : ℝ} (hw : 0 < w) (T : ℕ) (s : S) : 0 < Ubs t w T s := by
  unfold Ubs; positivity

/-- A test error at index `i`. -/
def TestErr (lam : ℝ) (t : ℕ → Bool) (w : ℝ) (i : ℕ) : Prop :=
  (t i = true ∧ 2 ^ i * w ≤ lam) ∨ (t i = false ∧ 16 * lam ≤ 2 ^ i * w)

/-- **δ₁ from scale selection** (union bound over the `T + 1` tests, then inequality (4)). -/
theorem scale_bad_le (t : S → ℕ → Bool) {w : ℝ} {T : ℕ} (hT : 0 < T) (hwl : w ≤ G.minCut)
    (hTl : 16 * G.minCut ≤ 2 ^ T * w) (b : ℕ → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (hb : ∀ i ≤ T, Ex μS (fun s => if TestErr G.minCut (t s) w i then 1 else 0) ≤
      ENNReal.ofReal (b i)) :
    Ex μS (fun s => if GoodScale G (Ubs t w T) s then 0 else 1) ≤
      ENNReal.ofReal (∑ i ∈ range (T + 1), b i) := by
  have hpt : ∀ s, (if GoodScale G (Ubs t w T) s then (0 : ℝ≥0∞) else 1) ≤
      ∑ i ∈ range (T + 1), (if TestErr G.minCut (t s) w i then 1 else 0) := by
    intro s
    by_cases hg : GoodScale G (Ubs t w T) s
    · simp [hg]
    · simp only [hg, ite_false]
      by_contra hcon
      apply hg
      have hgood : ∀ i ≤ T, ¬TestErr G.minCut (t s) w i := by
        intro i hi he
        apply hcon
        have hmem : i ∈ range (T + 1) := mem_range.2 (by omega)
        calc (1 : ℝ≥0∞) = if TestErr G.minCut (t s) w i then 1 else 0 := by simp [he]
          _ ≤ _ := single_le_sum (f := fun i => if TestErr G.minCut (t s) w i then (1 : ℝ≥0∞) else 0)
              (fun _ _ => zero_le) hmem
      have htrue : ∀ i ≤ T, t s i = true → G.minCut < 2 ^ i * w := by
        intro i hi h; by_contra hc; push Not at hc; exact hgood i hi (Or.inl ⟨h, hc⟩)
      have hfalse : ∀ i ≤ T, t s i = false → 2 ^ i * w < 16 * G.minCut := by
        intro i hi h; by_contra hc; push Not at hc; exact hgood i hi (Or.inr ⟨h, hc⟩)
      have h0 : t s 0 = false := by
        by_contra h
        have h' : t s 0 = true := by simpa using h
        have := htrue 0 (Nat.zero_le _) h'
        simp at this; linarith
      have hTt : t s T = true := by
        by_contra h
        have h' : t s T = false := by simpa using h
        have := hfalse T le_rfl h'
        linarith
      exact scale_bound (t s) hT h0 hTt htrue hfalse
  refine (Ex_mono μS hpt).trans ?_
  rw [Ex_finsum, ENNReal.ofReal_sum_of_nonneg (fun i _ => hb0 i)]
  exact sum_le_sum fun i hi => hb i (Nat.lt_succ_iff.1 (mem_range.1 hi))

/-! ### Corollary 6.2 for the composed procedure -/

/-- **Corollary 6.2 for the base tree distribution.** The scale comes from the binary search over
tests with error bounds `bᵢ`; `L` satisfies `L_choice` for `δ₂`; `∑ bᵢ + δ₂ ≤ 1/2000`. -/
theorem base_distribution_cor_6_2 (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (hcap : ∀ e, G.cap e = pcap pair c e)
    (t : S → ℕ → Bool) {w : ℝ} (hw : 0 < w) {T : ℕ} (hT : 0 < T) (hwl : w ≤ G.minCut)
    (hTl : 16 * G.minCut ≤ 2 ^ T * w) (b : ℕ → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (hb : ∀ i ≤ T, Ex μS (fun s => if TestErr G.minCut (t s) w i then 1 else 0) ≤
      ENNReal.ofReal (b i))
    {δ₂ : ℝ} (hδ2 : 0 < δ₂)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / δ₂) ≤ L)
    (hδ : ∑ i ∈ range (T + 1), b i + δ₂ ≤ 1 / 2000)
    (B₀ B₁ B₂ : Finset O)
    (hc₀ : ∑ a ∈ B₀, c a ≤ 49 / 100 * G.minCut) (hc₁ : ∑ a ∈ B₁, c a ≤ 37 / 50 * G.minCut)
    (hc₂ : ∑ a ∈ B₂, c a ≤ G.minCut) :
    let μ := (full G L hinj hloop hsimple hV μS (Ubs t w T) (Ubs_pos t hw T) hc hsurj).toMeasure
    97 / 10000 ≤ μ.real {ω | (tree ω ∩ B₀).card ≤ 0} ∧
      2521 / 10000 ≤ μ.real {ω | (tree ω ∩ B₁).card ≤ 1} ∧
      326 / 1000 < μ.real {ω | (tree ω ∩ B₂).card ≤ 2} := by
  intro μ
  have hδ1 := scale_bad_le (μS := μS) t hT hwl hTl b hb0 hb
  have hbad := full_bad (hinj := hinj) (hloop := hloop) (hsimple := hsimple) (hV := hV)
    (hpos := Ubs_pos t hw T) (hc := hc) (hsurj := hsurj) hMA hlam hL
    (sum_nonneg fun i _ => hb0 i) hδ2 hδ1 hLc
  have hint : ∀ B : Finset O, Integrable ((Ev G L (Ubs t w T)).indicator
      fun ω => ((tree ω ∩ B).card : ℝ)) μ := fun B =>
    integrable_of_bound _ (outcome_measurable _)
      (fun ω => Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) ω)
      (C := Fintype.card O) (fun ω => by
        rw [Set.indicator_apply]
        split_ifs
        · exact_mod_cast card_le_univ _
        · positivity)
  exact cor_6_2_of_lemma_6_1 (outcome_measurableSet _) c hlam (hbad.trans hδ)
    (fun z hz0 hz1 => full_label hMA hlam hL hcap z hz0 hz1) B₀ B₁ B₂
    (outcome_measurable _) (outcome_measurable _) (outcome_measurable _)
    (hint B₀) (hint B₁) (hint B₂) hc₀ hc₁ hc₂

end

end ExactMinCut.Section06

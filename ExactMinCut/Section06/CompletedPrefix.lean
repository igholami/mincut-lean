import Mathlib
import ExactMinCut.Section06.Base_Distribution3
import ExactMinCut.MainTheoremR
import ExactMinCut.MainTheoremFinal

/-!
# Section 6 with the algorithm's own prefix rule: a uniform member of the *completed* prefix

Paper reference: §6.3 (end): "For analysis only, define `A = Lλ/U`, `k = ⌊199A/400⌋` … The algorithm
does not use either quantity. … The algorithm chooses a fresh uniform member of the actually
completed prefix; an empty prefix returns the stored tree." and §6.4: "On the event that the first
`k` forests span, the average label cost in the completed prefix is at most the total label cost of
all sampled arrivals divided by `k`."

**Why this file.** The composed procedure `full` (`Base_Distribution.lean`) draws its index uniformly
from `{0, …, kOf − 1}` with `kOf = ⌊199·(Lλ/U)/400⌋`, which uses `λ` — unknown to the algorithm.
Here the index is drawn as the algorithm does.

* `kStar G L st`: the length of the completed prefix — the largest `j ≤ L` whose first `j` forests all
  span (`deficit = 0`).
* `tailAlg`, `fullAlg`: as `tail`/`full`, but the index is uniform on `{0, …, kStar − 1}`;
  `treeAlg T₀ ω` is the representatives of forest `idx` when `kStar > 0`, and the stored tree `T₀`
  otherwise.
* `fullAlg_tree_spanning`: if `T₀` is a spanning tree, every outcome in the support returns a
  spanning tree of the original multigraph (no exceptional event at all).
* `fullAlg_bad`: `P[Evᶜ] ≤ δ₁ + δ₂` (the analysis event is unchanged).
* `fullAlg_label`: Lemma 6.1's label bound `E[1_E ∑_{a∈T} z_a] ≤ 101/(50λ) ∑ c_a z_a` for the
  algorithm's tree. On `E` the completed prefix has length `kStar ≥ kOf`, and its average label is
  at most the total label potential divided by `kStar ≤` the potential divided by `kOf`
  (`labelPot_bound`, the general form of `label_bound_6_4`).
* `fullAlg_cor_6_2`, `fullAlg_cor_6_2'`, `base_distribution_alg`: Corollary 6.2 for the algorithm's
  procedure (generic scale law; scale tests; any loopless original multigraph), with the same
  parameter conditions as `base_distribution`.
-/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability MeasureTheory
open scoped ENNReal

noncomputable section

/-! ## The completed prefix -/

section KStar

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E) (L : ℕ)

/-- **The length of the completed prefix**: the largest `j ≤ L` whose first `j` forests all span. -/
def kStar (st : PState E) : ℕ := Nat.findGreatest (fun j => deficit G st j = 0) L

lemma kStar_le (st : PState E) : kStar G L st ≤ L := Nat.findGreatest_le L

lemma deficit_kStar (st : PState E) : deficit G st (kStar G L st) = 0 :=
  Nat.findGreatest_spec (P := fun j => deficit G st j = 0) (Nat.zero_le L) (by simp [deficit])

lemma le_kStar {st : PState E} {k : ℕ} (hk : k ≤ L) (hd : deficit G st k = 0) :
    k ≤ kStar G L st :=
  Nat.le_findGreatest hk hd

end KStar

/-! ## The label potential bound (general form of `label_bound_6_4`) -/

section LabelPot

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
variable {G : Multigraph V E} (L : ℕ) (z : E → ℝ)

/-- **The label bound for any statistic dominated by `Φ/k`.** -/
theorem labelPot_bound {ord : V → ℕ} (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hV : 1 < Fintype.card V)
    {U : ℝ} (hU : 0 < U) (hz : ∀ e, 0 ≤ z e) {k : ℕ} (hk0 : 0 < k)
    (f : PState E → ℝ≥0∞) (hf : ∀ st, f st ≤ labelPot L z st / k) :
    expectE (lawAt G L (certPMF hinj hloop hsimple hV hU) ((Fintype.card V - 1) * L)) f ≤
      ENNReal.ofReal (L / (U * k) * ∑ e, G.cap e * z e) := by
  have hn1 : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hn : (0 : ℝ) < ((Fintype.card V : ℝ) - 1) * U := by nlinarith
  set q := certPMF hinj hloop hsimple hV hU
  set t := (Fintype.card V - 1) * L
  have h1 : expectE (lawAt G L q t) f ≤ expectE (lawAt G L q t) (labelPot L z) / k := by
    unfold expectE
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun st => ?_
    rw [mul_assoc]
    gcongr
    rw [← div_eq_mul_inv]
    exact hf st
  have hm : ∑ e, q (some e) * ENNReal.ofReal (z e) ≤
      ENNReal.ofReal ((∑ e, G.cap e * z e) / (((Fintype.card V : ℝ) - 1) * U)) := by
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun e _ =>
      div_nonneg (mul_nonneg (G.cap_nonneg e) (hz e)) hn.le)]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [q, certPMF, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (clipped_nonneg U e) hn.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (clipped_le_cap (G := G) (ord := ord) U e) (hz e)) hn.le
  have h2 := expect_labelPot G L z q t
  calc expectE (lawAt G L q t) f
      ≤ expectE (lawAt G L q t) (labelPot L z) / k := h1
    _ ≤ (t * ENNReal.ofReal ((∑ e, G.cap e * z e) / (((Fintype.card V : ℝ) - 1) * U))) / k := by
        gcongr; exact h2.trans (by gcongr)
    _ = ENNReal.ofReal (L / (U * k) * ∑ e, G.cap e * z e) := by
        rw [show ((t : ℕ) : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) from (ENNReal.ofReal_natCast t).symm,
          show ((k : ℕ) : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) from (ENNReal.ofReal_natCast k).symm,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hk0)]
        congr 1
        have h1' : 1 ≤ Fintype.card V := by omega
        simp only [t]
        push_cast [Nat.cast_sub h1']
        have hne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
        have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
        field_simp

/-- **The label potential bound with the paper's analysis length** `k = ⌊199A/400⌋`. -/
theorem labelPot_bound' {ord : V → ℕ} (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hV : 1 < Fintype.card V)
    {U : ℝ} (hU : 0 < U) (hlam : 0 < G.minCut) (hz : ∀ e, 0 ≤ z e)
    (hA : 1000 ≤ L * G.minCut / U) (f : PState E → ℝ≥0∞)
    (hf : ∀ st, f st ≤ labelPot L z st / ⌊199 * (L * G.minCut / U) / 400⌋₊) :
    expectE (lawAt G L (certPMF hinj hloop hsimple hV hU) ((Fintype.card V - 1) * L)) f ≤
      ENNReal.ofReal (101 / (50 * G.minCut) * ∑ e, G.cap e * z e) := by
  set A := L * G.minCut / U
  set k := ⌊199 * A / 400⌋₊
  have hkpos : 0 < k := by
    have : (1 : ℝ) ≤ 199 * A / 400 := by linarith
    exact Nat.floor_pos.2 this
  refine (labelPot_bound L z hinj hloop hsimple hV hU hz hkpos f hf).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hS : 0 ≤ ∑ e, G.cap e * z e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (G.cap_nonneg e) (hz e)
  apply mul_le_mul_of_nonneg_right _ hS
  have h6 := ratio_6 hA
  have hk : (0 : ℝ) < k := by exact_mod_cast hkpos
  have : (L : ℝ) / (U * k) = A / k / G.minCut := by
    simp only [A]; field_simp
  rw [this, div_le_div_iff₀ hlam (by positivity)]
  nlinarith

end LabelPot

/-! ## The algorithm's procedure -/

section Alg

variable {V E O S : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
  [Fintype O]

variable (G : Multigraph V E) (L : ℕ) {ord : V → ℕ} (hinj : Function.Injective ord)
  (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hV : 1 < Fintype.card V)
  (μS : PMF S) (Uof : S → ℝ) (hpos : ∀ s, 0 < Uof s)
  {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a) (hsurj : Function.Surjective pair)

/-- Index and representatives after a joint outcome, **as the algorithm does**: the index is a
uniform member of the completed prefix `{0, …, kStar − 1}`. -/
def tailAlg (p : S × PState E) : PMF (Outcome S E O) :=
  (idxLaw (kStar G L p.2)).bind fun j => (repLaw hc hsurj).map fun r => ⟨p.1, p.2, j, r⟩

/-- **The law of the algorithm's Section 6 procedure.** -/
def fullAlg : PMF (Outcome S E O) :=
  (joint G L hinj hloop hsimple hV μS Uof hpos).bind (tailAlg G L hc hsurj)

/-- **The algorithm's returned tree**: the representatives of the chosen forest when the completed
prefix is nonempty, the stored tree `T₀` otherwise. -/
def treeAlg (T₀ : Finset O) (ω : Outcome S E O) : Finset O :=
  if 0 < kStar G L ω.st then tree ω else T₀

lemma Ex_tailAlg (p : S × PState E) (f : Outcome S E O → ℝ≥0∞) :
    Ex (tailAlg G L hc hsurj p) f =
      Ex (idxLaw (kStar G L p.2)) (fun j => Ex (repLaw hc hsurj) (fun r => f ⟨p.1, p.2, j, r⟩)) := by
  unfold tailAlg
  rw [Ex_bind]
  simp only [Ex_map]
  rfl

/-- Off the bad event, the completed prefix contains the analysis prefix. -/
lemma kOf_le_kStar {s : S} {st : PState E} (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (hnb : ¬Bad G L Uof (s, st)) :
    0 < kOf G L Uof s ∧ kOf G L Uof s ≤ kStar G L st := by
  simp only [Bad, not_or, not_not, not_lt, Nat.le_zero] at hnb
  obtain ⟨hg, hd⟩ := hnb
  refine ⟨kOf_pos G L Uof hlam hL hg, ?_⟩
  obtain ⟨-, hkL⟩ := scale_window hlam hg.1 hg.2 hL
  exact le_kStar G L hkL hd

variable {G L Uof hinj hloop hsimple hV μS hpos hc hsurj}

/-- **Every outcome of the algorithm's procedure returns a spanning tree** of the original
multigraph (given a spanning stored tree). -/
theorem fullAlg_tree_spanning {T₀ : Finset O} (hT₀ : (origGraph G pair c hc).IsSpanningTree T₀)
    {ω : Outcome S E O} (hω : ω ∈ (fullAlg G L hinj hloop hsimple hV μS Uof hpos hc hsurj).support) :
    (origGraph G pair c hc).IsSpanningTree (treeAlg G L T₀ ω) := by
  unfold fullAlg at hω
  rw [PMF.mem_support_bind_iff] at hω
  obtain ⟨p, hp, hωp⟩ := hω
  unfold joint at hp
  rw [PMF.mem_support_bind_iff] at hp
  obtain ⟨s, -, hsp⟩ := hp
  rw [PMF.support_map] at hsp
  obtain ⟨st, hst, rfl⟩ := hsp
  unfold tailAlg at hωp
  rw [PMF.mem_support_bind_iff] at hωp
  obtain ⟨j, hj, hωj⟩ := hωp
  rw [PMF.support_map] at hωj
  obtain ⟨r, hr, rfl⟩ := hωj
  unfold treeAlg
  split_ifs with hk
  · have hjk := idxLaw_support hk hj
    have hR := reach_lawAt G L _ _ st hst
    have hI := forestInv_lawAt G L _ _ st hst
    have hsp := spanning_of_deficit G hR hI (deficit_kStar G L st) hjk
    exact spanning_image hc hsp r fun e _ => repLaw_support hr e
  · exact hT₀

/-- **The algorithm's tree is a.s. spanning.** -/
theorem fullAlg_not_spanning_zero {T₀ : Finset O} (hT₀ : (origGraph G pair c hc).IsSpanningTree T₀) :
    (fullAlg G L hinj hloop hsimple hV μS Uof hpos hc hsurj).toMeasure
      {ω | ¬(origGraph G pair c hc).IsSpanningTree (treeAlg G L T₀ ω)} = 0 := by
  rw [PMF.toMeasure_apply_eq_zero_iff _ (outcome_measurableSet _)]
  rw [Set.disjoint_left]
  rintro ω hω hns
  exact hns (fullAlg_tree_spanning hT₀ hω)

/-- **`P[Eᶜ] ≤ δ₁ + δ₂`** for the algorithm's procedure. -/
theorem fullAlg_bad (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    {δ₁ δ₂ : ℝ} (hδ1' : 0 ≤ δ₁) (hδ2 : 0 < δ₂)
    (hδ1 : Ex μS (fun s => if GoodScale G Uof s then 0 else 1) ≤ ENNReal.ofReal δ₁)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / δ₂) ≤ L) :
    (fullAlg G L hinj hloop hsimple hV μS Uof hpos hc hsurj).toMeasure.real (Ev G L Uof)ᶜ ≤
      δ₁ + δ₂ := by
  rw [measureReal_eq_Ex _ (outcome_measurableSet _)]
  have h : Ex (fullAlg G L hinj hloop hsimple hV μS Uof hpos hc hsurj)
      (fun ω => if ω ∈ (Ev G L Uof)ᶜ then 1 else 0) =
      Ex (joint G L hinj hloop hsimple hV μS Uof hpos) (fun p => if Bad G L Uof p then 1 else 0) := by
    unfold fullAlg
    rw [Ex_bind]
    refine tsum_congr fun p => ?_
    congr 1
    rw [Ex_tailAlg]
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

/-- **Lemma 6.1's label bound for the algorithm's tree (ℝ≥0∞ form).** -/
theorem fullAlg_label_Ex (_hMA : MAOrder G ord) (hlam : 0 < G.minCut)
    (hL : 32000 ≤ L) (hcap : ∀ e, G.cap e = pcap pair c e) (T₀ : Finset O)
    (z : O → ℝ) (hz0 : ∀ a, 0 ≤ z a) (hz1 : ∀ a, z a ≤ 1) :
    Ex (fullAlg G L hinj hloop hsimple hV μS Uof hpos hc hsurj)
        (fun ω => if ω ∈ Ev G L Uof then ENNReal.ofReal (∑ a ∈ treeAlg G L T₀ ω, z a) else 0) ≤
      ENNReal.ofReal (101 / (50 * G.minCut) * ∑ a, c a * z a) := by
  -- the averaged pair labels
  set zb : E → ℝ := fun e => ∑ a, repProb pair c e a * z a with hzb
  have hzb0 : ∀ e, 0 ≤ zb e := fun e => by
    rw [hzb]; dsimp only; rw [expected_rep_one]; exact (avg_mem_unit hc hz0 hz1 e).1
  set B := ENNReal.ofReal (101 / (50 * G.minCut) * ∑ a, c a * z a)
  -- the conditional bound given the joint outcome
  set g : S × PState E → ℝ≥0∞ := fun p =>
    if GoodScale G Uof p.1 then labelPot L zb p.2 / kOf G L Uof p.1 else 0 with hg
  have hinner : ∀ p : S × PState E, Ex (tailAlg G L hc hsurj p)
      (fun ω => if ω ∈ Ev G L Uof then ENNReal.ofReal (∑ a ∈ treeAlg G L T₀ ω, z a) else 0) ≤
      g p := by
    intro p
    rw [Ex_tailAlg]
    by_cases hb : Bad G L Uof p
    · have : ∀ j, Ex (repLaw hc hsurj) (fun r =>
          (fun ω => if ω ∈ Ev G L Uof then ENNReal.ofReal (∑ a ∈ treeAlg G L T₀ ω, z a) else 0)
            (⟨p.1, p.2, j, r⟩ : Outcome S E O)) = 0 := by
        intro j
        have : (fun r : E → O =>
            (fun ω => if ω ∈ Ev G L Uof then ENNReal.ofReal (∑ a ∈ treeAlg G L T₀ ω, z a) else 0)
              (⟨p.1, p.2, j, r⟩ : Outcome S E O)) = fun _ => 0 := by
          funext r
          simp [Ev, hb]
        rw [this, Ex_const]
      simp_rw [this, Ex_const]
      exact zero_le
    · obtain ⟨hk0, hkk⟩ := kOf_le_kStar G L Uof (s := p.1) (st := p.2) hlam hL hb
      have hgs : GoodScale G Uof p.1 := by
        by_contra h; exact hb (Or.inl h)
      have hks : 0 < kStar G L p.2 := lt_of_lt_of_le hk0 hkk
      have hev : ∀ j (r : E → O), (⟨p.1, p.2, j, r⟩ : Outcome S E O) ∈ Ev G L Uof := by
        intro j r; exact hb
      -- each index: the representatives' label
      have hj : ∀ j, Ex (repLaw hc hsurj) (fun r =>
          (fun ω => if ω ∈ Ev G L Uof then ENNReal.ofReal (∑ a ∈ treeAlg G L T₀ ω, z a) else 0)
            (⟨p.1, p.2, j, r⟩ : Outcome S E O)) ≤
          ∑ e ∈ p.2.acc j, ENNReal.ofReal (zb e) := by
        intro j
        rw [hzb, ← Ex_repLaw_label hc hsurj _ z hz0]
        refine Ex_mono _ fun r => ?_
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hev j r))]
        simp only [treeAlg, hks, ite_true, tree]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => hz0 (r e))]
        exact ENNReal.ofReal_le_ofReal (sum_image_le' r _ z hz0)
      refine (Ex_mono _ hj).trans ?_
      rw [Ex_idxLaw hks]
      simp only [hg, hgs, ite_true]
      calc (∑ j ∈ range (kStar G L p.2), ∑ e ∈ p.2.acc j, ENNReal.ofReal (zb e)) /
            (kStar G L p.2 : ℝ≥0∞)
          ≤ labelPot L zb p.2 / (kStar G L p.2 : ℝ≥0∞) := by
            gcongr
            exact sum_le_sum_of_subset (range_subset_range.2 (kStar_le G L p.2))
        _ ≤ labelPot L zb p.2 / (kOf G L Uof p.1 : ℝ≥0∞) := by
            gcongr
  -- average over the joint law
  have hjoint : Ex (joint G L hinj hloop hsimple hV μS Uof hpos) g ≤ B := by
    have hs : ∀ s, Ex (lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
        ((Fintype.card V - 1) * L)) (fun st => g (s, st)) ≤ B := by
      intro s
      by_cases hgs : GoodScale G Uof s
      · simp only [hg, hgs, ite_true]
        obtain ⟨hA, -⟩ := scale_window hlam hgs.1 hgs.2 hL
        have h := labelPot_bound' L zb hinj hloop hsimple hV (hpos s) hlam hzb0 hA
          (fun st => labelPot L zb st / kOf G L Uof s) (fun st => le_rfl)
        have hsum : ∑ e, G.cap e * zb e = ∑ a, c a * z a := by
          simp_rw [hcap, hzb, expected_rep_one]; exact sum_cap_avg hc
        rw [hsum] at h
        exact h
      · simp only [hg, hgs, ite_false]
        exact (Ex_le_const _ fun _ => le_rfl).trans zero_le
    unfold joint
    rw [Ex_bind]
    calc ∑' s, μS s * Ex ((lawAt G L (certPMF hinj hloop hsimple hV (hpos s))
          ((Fintype.card V - 1) * L)).map fun st => (s, st)) g
        ≤ ∑' s, μS s * B := by
          refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
          rw [Ex_map]; exact hs s
      _ = B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  unfold fullAlg
  rw [Ex_bind]
  calc ∑' p, (joint G L hinj hloop hsimple hV μS Uof hpos) p * Ex (tailAlg G L hc hsurj p) _
      ≤ ∑' p, (joint G L hinj hloop hsimple hV μS Uof hpos) p * g p :=
        ENNReal.tsum_le_tsum fun p => mul_le_mul_right (hinner p) _
    _ ≤ B := hjoint

/-- **Lemma 6.1's label bound for the algorithm's tree (integral form).** -/
theorem fullAlg_label (hMA : MAOrder G ord) (hlam : 0 < G.minCut)
    (hL : 32000 ≤ L) (hcap : ∀ e, G.cap e = pcap pair c e) (T₀ : Finset O)
    (z : O → ℝ) (hz0 : ∀ a, 0 ≤ z a) (hz1 : ∀ a, z a ≤ 1) :
    ∫ ω, (Ev G L Uof).indicator (fun ω => ∑ a ∈ treeAlg G L T₀ ω, z a) ω
        ∂(fullAlg G L hinj hloop hsimple hV μS Uof hpos hc hsurj).toMeasure ≤
      101 / (50 * G.minCut) * ∑ a, c a * z a := by
  have hf0 : ∀ ω, 0 ≤ (Ev G L Uof).indicator (fun ω => ∑ a ∈ treeAlg G L T₀ ω, z a) ω := fun ω =>
    Set.indicator_nonneg (fun ω _ => sum_nonneg fun a _ => hz0 a) ω
  refine integral_le_of_Ex _ (outcome_measurable _) hf0 (C := ∑ a, z a) ?_ ?_ ?_
  · intro ω
    rw [Set.indicator_apply]
    split_ifs
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hz0 a
    · exact sum_nonneg fun a _ => hz0 a
  · exact mul_nonneg (div_nonneg (by norm_num) (by positivity))
      (sum_nonneg fun a _ => mul_nonneg (hc a).le (hz0 a))
  · refine le_trans (le_of_eq ?_) (fullAlg_label_Ex (μS := μS) (hinj := hinj) (hloop := hloop)
      (hsimple := hsimple) (hV := hV) (hpos := hpos) (hc := hc) (hsurj := hsurj) hMA hlam hL hcap
      T₀ z hz0 hz1)
    unfold ExactMinCut.Probability.Ex
    refine tsum_congr fun ω => ?_
    congr 1
    dsimp only
    rw [Set.indicator_apply]
    split_ifs <;> simp

/-- **Corollary 6.2 for the algorithm's procedure** (generic scale law with test error bounds). -/
theorem fullAlg_cor_6_2 (hMA : MAOrder G ord) (hlam : 0 < G.minCut)
    (hL : 32000 ≤ L) (hcap : ∀ e, G.cap e = pcap pair c e) (T₀ : Finset O)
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
    let μ := (fullAlg G L hinj hloop hsimple hV μS (Ubs t w T) (Ubs_pos t hw T) hc hsurj).toMeasure
    97 / 10000 ≤ μ.real {ω | (treeAlg G L T₀ ω ∩ B₀).card ≤ 0} ∧
      2521 / 10000 ≤ μ.real {ω | (treeAlg G L T₀ ω ∩ B₁).card ≤ 1} ∧
      326 / 1000 < μ.real {ω | (treeAlg G L T₀ ω ∩ B₂).card ≤ 2} := by
  intro μ
  have hδ1 := scale_bad_le (μS := μS) t hT hwl hTl b hb0 hb
  have hbad := fullAlg_bad (hinj := hinj) (hloop := hloop) (hsimple := hsimple) (hV := hV)
    (hpos := Ubs_pos t hw T) (hc := hc) (hsurj := hsurj) hMA hlam hL
    (sum_nonneg fun i _ => hb0 i) hδ2 hδ1 hLc
  have hint : ∀ B : Finset O, Integrable ((Ev G L (Ubs t w T)).indicator
      fun ω => ((treeAlg G L T₀ ω ∩ B).card : ℝ)) μ := fun B =>
    integrable_of_bound _ (outcome_measurable _)
      (fun ω => Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) ω)
      (C := Fintype.card O) (fun ω => by
        rw [Set.indicator_apply]
        split_ifs
        · exact_mod_cast card_le_univ _
        · positivity)
  exact cor_6_2_of_lemma_6_1 (outcome_measurableSet _) c hlam (hbad.trans hδ)
    (fun z hz0 hz1 => fullAlg_label hMA hlam hL hcap T₀ z hz0 hz1) B₀ B₁ B₂
    (outcome_measurable _) (outcome_measurable _) (outcome_measurable _)
    (hint B₀) (hint B₁) (hint B₂) hc₀ hc₁ hc₂

end Alg

end

end ExactMinCut.Section06

/-! ## Corollary 6.2 with the scale tests realised, and on any original multigraph -/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Probability MeasureTheory

noncomputable section

section AlgFinal

variable {V E O : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
  [Fintype O]

/-- **Corollary 6.2 for the algorithm's procedure, with the scale tests realised** (as
`base_distribution_cor_6_2'`, for the completed-prefix rule and stored tree `T₀`). -/
theorem fullAlg_cor_6_2' (G : Multigraph V E) (L : ℕ) {ord : V → ℕ}
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card V) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair)
    (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (hcap : ∀ e, G.cap e = pcap pair c e)
    {w Ls : ℝ} (hw : 0 < w) {T : ℕ} (hT : 0 < T) (hwl : w ≤ G.minCut)
    (hTl : 16 * G.minCut ≤ 2 ^ T * w)
    (hLs : 20 * Real.log (8000 * (T + 1) * (Fintype.card V : ℝ) ^ 4) ≤ Ls)
    (a : ℕ → (E × Fin (nDraw Ls) → Draw E) → ℝ)
    (hlo : ∀ i ω, sampMin G ord hV (2 ^ i * w) Ls ω ≤ a i ω)
    (hhi : ∀ i ω, a i ω ≤ 3 * sampMin G ord hV (2 ^ i * w) Ls ω)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / (1 / 4000)) ≤ L)
    (T₀ : Finset O) (B₀ B₁ B₂ : Finset O)
    (hc₀ : ∑ a ∈ B₀, c a ≤ 49 / 100 * G.minCut) (hc₁ : ∑ a ∈ B₁, c a ≤ 37 / 50 * G.minCut)
    (hc₂ : ∑ a ∈ B₂, c a ≤ G.minCut) :
    let μ := (fullAlg G L hinj hloop hsimple hV (testPMF G ord w Ls T)
      (Ubs (testOut a) w T) (Ubs_pos (testOut a) hw T) hc hsurj).toMeasure
    97 / 10000 ≤ μ.real {ω | (treeAlg G L T₀ ω ∩ B₀).card ≤ 0} ∧
      2521 / 10000 ≤ μ.real {ω | (treeAlg G L T₀ ω ∩ B₁).card ≤ 1} ∧
      326 / 1000 < μ.real {ω | (treeAlg G L T₀ ω ∩ B₂).card ≤ 2} := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
    linarith
  have hLs0 := (Ls_facts hn hLs).1
  have hsum := sum_testBound_le G ord (lam := G.minCut) (w := w) hLs hn
  exact fullAlg_cor_6_2 (hinj := hinj) (hloop := hloop) (hsimple := hsimple) (hV := hV)
    (μS := testPMF G ord w Ls T) (hc := hc) (hsurj := hsurj) hMA hlam hL hcap T₀ (testOut a) hw hT
    hwl hTl (testBound G ord G.minCut w Ls) (testBound_nonneg G ord G.minCut w Ls)
    (fun i hi => testErr_le hV (hinj := hinj) hloop hsimple hMA hlam hw hLs0 a hlo hhi i hi)
    (by norm_num) hLc (by linarith) B₀ B₁ B₂ hc₀ hc₁ hc₂

end AlgFinal

end

end ExactMinCut.Section06

/-! ## The algorithm's base law and the faithful main theorem with it -/

namespace ExactMinCut

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStepFinal
open scoped ENNReal

noncomputable section

section LitAlg

variable {V E O : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
  [Fintype O]

open Section06

/-- **The algorithm's base law**: the law of the tree returned by Section 6's procedure with the
completed-prefix rule (`fullAlg`, `treeAlg` with stored tree `T₀`), as a tree law. The repair is
a no-op almost surely (`fullAlg_not_spanning_zero`). -/
def litLawAlg (G : Multigraph V E) (L : ℕ) {ord : V → ℕ}
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card V) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair) {w Ls : ℝ} (hw : 0 < w) (T : ℕ)
    (a : ℕ → (E × Fin (nDraw Ls) → Draw E) → ℝ) (T₀ : Finset O)
    (hT₀ : (origGraph G pair c hc).IsSpanningTree T₀) : TreeLaw (origGraph G pair c hc) :=
  repairLaw (origGraph G pair c hc)
    (fullAlg G L hinj hloop hsimple hV (testPMF G ord w Ls T)
      (Ubs (testOut (T := T) a) w T) (Ubs_pos (testOut (T := T) a) hw T) hc hsurj).toMeasure
    (fun ω : Outcome (TestΩ E Ls T) E O => treeAlg G L T₀ ω) T₀ hT₀ (outcome_measurable _)

/-- **The algorithm's base law has common guarantee `1/200`.** -/
theorem litLawAlg_guarantee (G : Multigraph V E) (L : ℕ) {ord : V → ℕ}
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card V) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair)
    (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (hcap : ∀ e, G.cap e = pcap pair c e)
    {w Ls : ℝ} (hw : 0 < w) {T : ℕ} (hT : 0 < T) (hwl : w ≤ G.minCut)
    (hTl : 16 * G.minCut ≤ 2 ^ T * w)
    (hLs : 20 * Real.log (8000 * (T + 1) * (Fintype.card V : ℝ) ^ 4) ≤ Ls)
    (a : ℕ → (E × Fin (nDraw Ls) → Draw E) → ℝ)
    (hlo : ∀ i ω, sampMin G ord hV (2 ^ i * w) Ls ω ≤ a i ω)
    (hhi : ∀ i ω, a i ω ≤ 3 * sampMin G ord hV (2 ^ i * w) Ls ω)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / (1 / 4000)) ≤ L)
    (T₀ : Finset O) (hT₀ : (origGraph G pair c hc).IsSpanningTree T₀) :
    HasCommonGuarantee _ (litLawAlg G L hinj hloop hsimple hV hc hsurj hw T a T₀ hT₀) (1 / 200) := by
  set P := fullAlg G L hinj hloop hsimple hV (testPMF G ord w Ls T)
    (Ubs (testOut (T := T) a) w T) (Ubs_pos (testOut (T := T) a) hw T) hc hsurj with hPdef
  set μ := P.toMeasure with hμdef
  set H := origGraph G pair c hc with hHdef
  have hmeas : Measurable (repairF H T₀ (fun ω : Outcome (TestΩ E Ls T) E O => treeAlg G L T₀ ω)) :=
    outcome_measurable _
  have hmin : H.minCut = G.minCut := origGraph_minCut G hc hcap
  have hns : μ.real {ω : Outcome (TestΩ E Ls T) E O | ¬H.IsSpanningTree (treeAlg G L T₀ ω)} ≤
      1 / 2000 := by
    rw [measureReal_def, hμdef, hPdef, fullAlg_not_spanning_zero hT₀, ENNReal.toReal_zero]
    norm_num
  show HasCommonGuarantee H
    (repairLaw H μ (fun ω : Outcome (TestΩ E Ls T) E O => treeAlg G L T₀ ω) T₀ hT₀ hmeas) (1 / 200)
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    have hcB : ∑ x ∈ B, c x ≤ 49 / 100 * G.minCut := by rw [← hmin]; exact hB
    have hcor := (fullAlg_cor_6_2' G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap
      hw hT hwl hTl hLs a hlo hhi hLc T₀ B ∅ ∅ hcB (by simp; positivity) (by simp; positivity)).1
    have hlow := repair_lower H μ (fun ω : Outcome (TestΩ E Ls T) E O => treeAlg G L T₀ ω) T₀ hT₀
      hmeas (fun T => Disjoint T B)
    have heq : {ω : Outcome (TestΩ E Ls T) E O | Disjoint (treeAlg G L T₀ ω) B} =
        {ω : Outcome (TestΩ E Ls T) E O | (treeAlg G L T₀ ω ∩ B).card ≤ 0} := by
      ext ω
      simp [Finset.disjoint_iff_inter_eq_empty]
    rw [heq] at hlow
    have : μ.real {ω : Outcome (TestΩ E Ls T) E O | (treeAlg G L T₀ ω ∩ B).card ≤ 0} ≥
      97 / 10000 := hcor
    linarith
  · intro B hB
    have hcB : ∑ x ∈ B, c x ≤ 37 / 50 * G.minCut := by rw [← hmin]; exact hB
    have hcor := (fullAlg_cor_6_2' G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap
      hw hT hwl hTl hLs a hlo hhi hLc T₀ ∅ B ∅ (by simp; positivity) hcB (by simp; positivity)).2.1
    have hlow := repair_lower H μ (fun ω : Outcome (TestΩ E Ls T) E O => treeAlg G L T₀ ω) T₀ hT₀
      hmeas (fun T => (T ∩ B).card ≤ 1)
    have : μ.real {ω : Outcome (TestΩ E Ls T) E O | (treeAlg G L T₀ ω ∩ B).card ≤ 1} ≥
      2521 / 10000 := hcor
    linarith
  · intro S hS
    have hcB : ∑ x ∈ H.boundary S, c x ≤ G.minCut := by
      have h1 : ∑ x ∈ H.boundary S, c x = H.cutCap S := rfl
      rw [h1, hS.2, hmin]
    have hcor := (fullAlg_cor_6_2' G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap
      hw hT hwl hTl hLs a hlo hhi hLc T₀ ∅ ∅ (H.boundary S) (by simp; positivity)
      (by simp; positivity) hcB).2.2
    have hlow := repair_lower H μ (fun ω : Outcome (TestΩ E Ls T) E O => treeAlg G L T₀ ω) T₀ hT₀
      hmeas (fun T => (T ∩ H.boundary S).card ≤ 2)
    have : μ.real {ω : Outcome (TestΩ E Ls T) E O | (treeAlg G L T₀ ω ∩ H.boundary S).card ≤ 2} >
        326 / 1000 := hcor
    linarith

end LitAlg

/-! ## The algorithm's base family on good graphs -/

section BaseLitAlg

variable {E : Type} [Fintype E] [DecidableEq E]

/-- **The algorithm's base law on a good graph with `λ > 0`**: as `baseLitPos`, but Section 6
returns a uniform member of the completed prefix (or the stored tree). -/
def baseLitPosAlg {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (H : Multigraph W E)
    (hpos : ∀ e, 0 < H.cap e) (hlam : 0 < H.minCut) :
    {L : TreeLaw H // HasCommonGuarantee H L (targetProb 0)} := by
  have h0 : targetProb 0 = 1 / 200 := by simp [targetProb]
  have hV := one_lt_card_of_minCut_pos hlam
  let Go := loopDel H
  have hloop : ∀ a, (Go.ends a).1 ≠ (Go.ends a).2 := fun a => a.2
  have hposo : ∀ a, 0 < Go.cap a := fun a => hpos a.1
  have hR0 : Relabel H Go (Function.Embedding.subtype _) :=
    ⟨fun _ => Or.inl rfl, fun _ => rfl, fun a ha => by
      by_contra h; exact ha ⟨a, h⟩ rfl⟩
  have hlamo : 0 < Go.minCut := by rw [← hR0.minCut]; exact hlam
  have hch := Section06.base_distribution_choices Go hloop hV hlamo
  let ord := hch.1.choose
  have hinj : Function.Injective ord := hch.1.choose_spec.1
  have hMA := hch.1.choose_spec.2
  let Tm := hch.2.choose
  have hTm := hch.2.choose_spec.1
  let f := hch.2.choose_spec.2.choose
  have hf : f ∈ Tm := hch.2.choose_spec.2.choose_spec.1
  have hmin := hch.2.choose_spec.2.choose_spec.2
  obtain ⟨hwl, hTl⟩ := Section06.bracket_agg Go hloop hV hTm hf hmin
  have hw : 0 < (Section06.aggG Go hloop).cap f := Section06.agg_cap_pos Go hloop hposo f
  have hlamG : 0 < (Section06.aggG Go hloop).minCut := by
    rw [Section06.minCut_agg]; exact hlamo
  let L : ℕ := baseLnum (Fintype.card W)
  have hL : 32000 ≤ L := le_max_left _ _
  have hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card W : ℝ) - 1) / (1 / 4000)) ≤
      (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  let Ls : ℝ := baseLs H
  let a := fun i ω => Section06.sampMin (Section06.aggG Go hloop) ord hV
    (2 ^ i * (Section06.aggG Go hloop).cap f) Ls ω
  have hsm : ∀ i ω, 0 ≤ a i ω := fun i ω => le_inf' _ _ fun S _ => Nat.cast_nonneg _
  have hLs : 20 * Real.log (8000 * ((Section06.scaleT Go : ℕ) + 1) *
      (Fintype.card W : ℝ) ^ 4) ≤ Ls := le_rfl
  -- a spanning stored tree of the original multigraph exists
  have hex : ∃ T₀, (Section06.origGraph (Section06.aggG Go hloop) (Section06.aggPair Go hloop)
      Go.cap hposo).IsSpanningTree T₀ := by
    obtain ⟨Lw, -⟩ := base_guarantee (Section06.aggG Go hloop) L hinj
      (Section06.agg_loopless Go hloop) (Section06.agg_simple Go hloop) hV (c := Go.cap) hposo
      (Section06.aggPair_surj Go hloop) hMA hlamG hL (fun e => Section06.agg_cap Go hloop e) hw
      (Section06.scaleT_pos Go) hwl hTl hLs a (fun i ω => le_rfl)
      (fun i ω => by have := hsm i ω; linarith) hLc
    exact TreeLaw.exists_spanning Lw
  let T₀ := hex.choose
  have hT₀ := hex.choose_spec
  have hR : Relabel H (Section06.origGraph (Section06.aggG Go hloop) (Section06.aggPair Go hloop)
      Go.cap hposo) (Function.Embedding.subtype _) := by
    refine ⟨fun e => ?_, fun _ => rfl, hR0.loop⟩
    have hs := matSort_ends (Section06.aggPairV_spec Go hloop e)
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hLw := litLawAlg_guarantee (Section06.aggG Go hloop) L hinj
    (Section06.agg_loopless Go hloop) (Section06.agg_simple Go hloop) hV (c := Go.cap) hposo
    (Section06.aggPair_surj Go hloop) hMA hlamG hL (fun e => Section06.agg_cap Go hloop e) hw
    (Section06.scaleT_pos Go) hwl hTl hLs a (fun i ω => le_rfl)
    (fun i ω => by have := hsm i ω; linarith) hLc T₀ hT₀
  exact ⟨hR.law (litLawAlg (Section06.aggG Go hloop) L hinj (Section06.agg_loopless Go hloop)
      (Section06.agg_simple Go hloop) hV hposo (Section06.aggPair_surj Go hloop) hw
      (Section06.scaleT Go) a T₀ hT₀),
    by rw [h0]; exact hR.guarantee _ (by convert hLw)⟩

/-- **The algorithm's base family**: the point law on one-vertex graphs, `baseLitPosAlg`
otherwise. -/
def baseFamLitAlg : Family E (targetProb 0) := fun W _ _ H hH =>
  if h1 : Fintype.card W = 1 then
    ⟨diracLaw H h1, diracLaw_guarantee H h1 (targetProb_le_one 0)⟩
  else
    haveI : Nonempty W := hH.1
    baseLitPosAlg H hH.2.1 (hH.2.2.resolve_left h1)

lemma baseFamLitAlg_pos {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H)
    (hlam : 0 < H.minCut) :
    haveI : Nonempty W := hH.1
    baseFamLitAlg W H hH = baseLitPosAlg H hH.2.1 hlam := by
  have h1 : Fintype.card W ≠ 1 := by have := one_lt_card_of_minCut_pos hlam; omega
  simp only [baseFamLitAlg, h1, dite_false]

end BaseLitAlg

/-! ## The tower and the main theorems with the algorithm's base -/

section TowerAlg

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- **The algorithm's laws by depth**, with the completed-prefix base and the faithful step. -/
def lawAtAlgP (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFamLitAlg
  | r + 1, _ => stepFamFull s r v (by omega) (lawAtAlgP s v r (by omega))

theorem lawAtAlgP_succ_of_pos (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAtAlgP s v (r + 1) h W H hH).1 =
      mixLaw (lawAtAlgP s v r (by omega) W H hH).1
        (fun T₀ => algStepFull T₀ s r v (lawAtAlgP s v r (by omega)) H hH hlam) := by
  show (stepFamFull s r v _ (lawAtAlgP s v r _) W H hH).1 = _
  unfold stepFamFull
  simp only [hlam, ↓reduceDIte]

end TowerAlg

section MainAlg

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]

/-- The tree law at depth `s` with the algorithm's base. -/
def mainLawAlgP (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtAlgP s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawAlgP_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawAlgP s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact (lawAtAlgP s v s le_rfl V G _).2

/-- **Main correctness theorem with the algorithm's Section 6 base.** -/
theorem main_correctness_algP (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawAlgP s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawAlgP s v G hpos hlam) (mainLawAlgP_guarantee s v G hpos hlam) hmin hlam
    (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  exact ⟨h1, h2, h5⟩

/-- **Main correctness theorem with the work cap and the algorithm's Section 6 base.** -/
theorem main_correctness_algP_cap (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E)
    (hpos : ∀ e, 0 < G.cap e) (hlam : 0 < G.minCut) (r : V)
    (work : (Fin (trialsCount s) → Finset E × (E → ℕ → Bool)) → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (trials G (mainLawAlgP s v G hpos hlam) (trialsCount s)))
    (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(trials G (mainLawAlgP s v G hpos hlam) (trialsCount s)) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) work W ω) ∧
      (∀ ω, G.minCut ≤ cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) work W ω) ∧
      2 / 3 < (trials G (mainLawAlgP s v G hpos hlam) (trialsCount s)).real
          {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) work W ω = G.minCut} := by
  obtain ⟨h1, -, h5⟩ := main_correctness_algP s v G hpos hlam r
  set μ := trials G (mainLawAlgP s v G hpos hlam) (trialsCount s)
  have hcut := cappedOut_isCut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
    (trialsCount_pos s) work W h1
  refine ⟨hcut, fun ω => ?_, ?_⟩
  · obtain ⟨S, hS, hSeq⟩ := hcut ω
    rw [← hSeq]
    exact G.minCut_le hS
  · set A := {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
      (trialsCount_pos s) ω = G.minCut}
    set C := {ω | 6 * W ≤ work ω}
    set P := {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
      (trialsCount_pos s) work W ω = G.minCut}
    have hsub : A ⊆ P ∪ C := by
      intro ω hω
      by_cases hc : 6 * W ≤ work ω
      · exact Or.inr hc
      · left
        show cappedOut _ _ _ _ _ _ _ ω = _
        unfold cappedOut
        simp only [hc, ite_false]
        exact hω
    have hA : μ.real A ≤ μ.real P + μ.real C :=
      (measureReal_mono hsub).trans (measureReal_union_le P C)
    have hC := cap_prob_le μ work hwm hW0 hWt hW
    linarith

/-- The complete procedure's law with the algorithm's Section 6 base. -/
noncomputable def finalLawAlg (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLawAlgP s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (finalLawAlg s v G hpos hV) := by
  unfold finalLawAlg; split_ifs <;> infer_instance

/-- **Main correctness theorem, complete form, with the algorithm's own Section 6 rule.** As
`main_final_all`, with the base level drawing a uniform member of the completed prefix. -/
theorem main_final_all_alg (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) (work : RunΩ E s → ℝ≥0∞) (W : ℝ≥0∞)
    (hwm : AEMeasurable work (finalLawAlg s v G hpos hV)) (hW0 : W ≠ 0) (hWt : W ≠ ⊤)
    (hW : ∫⁻ ω, work ω ∂(finalLawAlg s v G hpos hV) ≤ W) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = finalOut G hV r s work W ω) ∧
      (∀ ω, G.minCut ≤ finalOut G hV r s work W ω) ∧
      2 / 3 < (finalLawAlg s v G hpos hV).real {ω | finalOut G hV r s work W ω = G.minCut} := by
  refine ⟨finalOut_isCut G hV r s work W, minCut_le_finalOut G hV r s work W, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hL : finalLawAlg s v G hpos hV =
        trials G (mainLawAlgP s v G hpos hlam) (trialsCount s) := by
      rw [finalLawAlg, dite_eq_left h]
    rw [hL] at hwm hW
    have hm := (main_correctness_algP_cap s v G hpos hlam r work W hwm hW0 hWt hW).2.2
    have hset : {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} =
        {ω | cappedOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) work W ω = G.minCut} := by
      ext ω; simp [finalOut, dite_eq_left h]
    rw [hset, hL]
    exact hm
  · have : {ω : RunΩ E s | finalOut G hV r s work W ω = G.minCut} = Set.univ := by
      ext ω
      simp [finalOut, dite_eq_right h, minCut_eq_zero_of_not_spans G h]
    rw [this, probReal_univ]
    norm_num

end MainAlg

end

end ExactMinCut

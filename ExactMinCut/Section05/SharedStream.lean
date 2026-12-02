import Mathlib
import ExactMinCut.Section05.SamplingProgram
import ExactMinCut.Section05.Theorem_5_1_Final

/-!
# The shared bit stream: joint independence of the coins

Paper reference: §5.5, Algorithm 1, step 2, with the ratio coin of Lemma 4.1. The program of
`SamplingProgram.lean` runs the coins of the `m` original edges one after another on **one** shared
fair-bit stream: coin `i` starts at the position `posSeq i` right after coin `i − 1` stopped.
`Abort.lean` and `Theorem_5_1_Final.lean` instead give each edge its own independent stream
(`coinSpace`). This file shows that the two models have the same joint law, so Theorem 5.1 holds
verbatim for the program's shared stream.

**Method (strong Markov property at the stopping positions).**
* `shift q ω` is the stream read from position `q` on; `map_shift`: it is again fair bits.
* `StopDet x D F`: membership in `F` is decided by the bits a coin with parameters `x, D` reads
  (up to and including its first difference). `StopDetFun` is the version for functions.
* `prod_formula`: for stop-determined measurable events `F i`,
  `P[for all i < m, the stream from posSeq i lies in F i] = ∏_{i<m} P[F i]`.
  Induction on `m`: conditioned on coin `m` starting at `q`, the earlier events depend only on the
  bits below `q` (`ev_dep`, `startAt_dep`) and the new event only on the bits from `q` on
  (`lintegral_indicator_indep`); the coins terminate almost surely (`coins_not_coinTerm`).
* `shared_law`: for stop-determined measurable functions `Φ i`, the vector
  `(Φ i (stream from posSeq i))_i` under the shared stream has the product law
  `Measure.pi (fun i => coins.map (Φ i))`; the same holds for independent streams (`pi_map_pi`).

**Results.**
* `coinPair x D ω = (coin output, number of iterations)` is stop-determined (`stopDet_coinPair`).
* `shared_eq_coinSpace`: the joint law of all outputs and iteration counts under the shared stream
  equals that under `coinSpace`.
* `outBit_eq`: the program's output bit (`SamplingProgram.outBit`) is the first component.
* `theorem_5_1_shared`: Theorem 5.1 for the shared stream: the output of Algorithm 1 computed from
  the shared-stream sample and work (`outputSW`) equals `λ` with probability `> 1/10`.

Not done here: the abort cap is not part of the machine program `sampLoop` (it enters through the
work, as in `Theorem_5_1_Final.output`).
-/

namespace ExactMinCut.Section05

open MeasureTheory ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Probability ExactMinCut.Graph Finset Classical
open scoped ENNReal

noncomputable section

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

/-! ### Shifts of the stream -/

/-- The stream read from position `q` on. -/
def shift (q : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun k => ω (q + k)

lemma measurable_shift (q : ℕ) : Measurable (shift q) :=
  Measurable.of_eval fun k => measurable_pi_apply (q + k)

/-- **Shift invariance of fair bits.** -/
theorem map_shift (q : ℕ) : coins.map (shift q) = coins := by
  classical
  unfold coins
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_shift q) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : shift q ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.map (addLeftEmbedding q) : Finset ℕ) : Set ℕ) (fun j => t (j - q)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, shift]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      simpa using h i hi
    · intro h i hi
      simpa using h (q + i) ⟨i, hi, by simp⟩
  rw [hpre, Measure.infinitePi_pi _ (fun j _ => ht _), Finset.prod_map]
  simp

lemma coins_shift (q : ℕ) {F : Set (ℕ → Bool)} (hF : MeasurableSet F) :
    coins (shift q ⁻¹' F) = coins F := by
  rw [← Measure.map_apply (measurable_shift q) hF, map_shift]

variable {x D : ℝ}

lemma firstDiff_shift (p : ℕ) (ω : ℕ → Bool) :
    firstDiff x D 0 (shift p ω) = firstDiff x D p ω := by
  simp only [firstDiff, shift, zero_add]

lemma mem_ratioCoinTrue_shift (p : ℕ) (ω : ℕ → Bool) :
    shift p ω ∈ ratioCoinTrue x D 0 ↔ ω ∈ ratioCoinTrue x D p := by
  simp [ratioCoinTrue, stopTrueAt, shift]

lemma mem_prefixMatch_shift (p k : ℕ) (ω : ℕ → Bool) :
    shift p ω ∈ prefixMatch x D 0 k ↔ ω ∈ prefixMatch x D p k := by
  simp [prefixMatch, shift]

lemma ratioIterations_shift (p : ℕ) (ω : ℕ → Bool) :
    ratioIterations x D 0 (shift p ω) = ratioIterations x D p ω := by
  unfold ratioIterations
  congr 1; funext k
  by_cases h : ω ∈ prefixMatch x D p k
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((mem_prefixMatch_shift p k ω).2 h)]; rfl
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (fun h' => h ((mem_prefixMatch_shift p k ω).1 h'))]

/-! ### Measurability of the stopping positions -/

lemma prefixMatch_iff {a : ℕ} {ω : ℕ → Bool} (h : ∃ N, ω (a + N) ≠ ratioDigit x D N) (k : ℕ) :
    ω ∈ prefixMatch x D a k ↔ k ≤ firstDiff x D a ω := by
  obtain ⟨hmatch, hdiff⟩ := firstDiff_spec h
  constructor
  · intro hk
    by_contra hlt
    push Not at hlt
    exact hdiff (hk _ hlt)
  · intro hk j hj
    exact hmatch j (by omega)

lemma firstDiff_eq_iff (a k : ℕ) (ω : ℕ → Bool) :
    firstDiff x D a ω = k ↔ (ω ∈ prefixMatch x D a k ∧ ω (a + k) ≠ ratioDigit x D k) ∨
      (k = 0 ∧ ω ∈ ⋂ n, prefixMatch x D a n) := by
  by_cases h : ∃ N, ω (a + N) ≠ ratioDigit x D N
  · obtain ⟨hmatch, hdiff⟩ := firstDiff_spec h
    constructor
    · rintro rfl
      exact Or.inl ⟨(prefixMatch_iff h _).2 le_rfl, hdiff⟩
    · rintro (⟨hk, hd⟩ | ⟨-, hall⟩)
      · have h1 := (prefixMatch_iff h k).1 hk
        rcases lt_or_eq_of_le h1 with hlt | heq
        · exact absurd (hmatch k hlt) hd
        · exact heq.symm
      · obtain ⟨N, hN⟩ := h
        exact absurd ((Set.mem_iInter.1 hall (N + 1)) N (by omega)) hN
  · have h0 : firstDiff x D a ω = 0 := by simp [firstDiff, h]
    rw [h0]
    push Not at h
    constructor
    · rintro rfl
      exact Or.inr ⟨rfl, Set.mem_iInter.2 fun n j _ => h j⟩
    · rintro (⟨-, hd⟩ | ⟨hk, -⟩)
      · exact absurd (h k) hd
      · exact hk.symm

lemma measurable_firstDiff (x D : ℝ) (a : ℕ) : Measurable (firstDiff x D a) := by
  refine measurable_to_countable' fun k => ?_
  have : firstDiff x D a ⁻¹' {k} = (prefixMatch x D a k ∩ {ω | ω (a + k) ≠ ratioDigit x D k}) ∪
      ({_ω | k = 0} ∩ ⋂ n, prefixMatch x D a n) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact firstDiff_eq_iff a k ω
  rw [this]
  refine ((measurableSet_prefixMatch a k).inter ?_).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun n => measurableSet_prefixMatch a n))
  exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).compl

lemma measurable_posSeq (R : ℕ → ℝ) (a₀ : ℕ) : ∀ i, Measurable fun ω => posSeq R a₀ ω i
  | 0 => measurable_const
  | i + 1 => by
    have hfd : Measurable fun ω => firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω := by
      have hf : Measurable fun p : (ℕ → Bool) × ℕ => firstDiff (xOf R i) (DOf R i) p.2 p.1 :=
        measurable_from_prod_countable_left fun q => measurable_firstDiff _ _ q
      exact hf.comp (measurable_id.prodMk (measurable_posSeq R a₀ i))
    have hsum : Measurable fun p : ℕ × ℕ => p.1 + p.2 + 1 := measurable_of_countable _
    exact hsum.comp ((measurable_posSeq R a₀ i).prodMk hfd)

/-- The stream read by coin `i`. -/
def split (R : ℕ → ℝ) (a₀ : ℕ) (ω : ℕ → Bool) (i : ℕ) : ℕ → Bool :=
  shift (posSeq R a₀ ω i) ω

lemma measurable_split (R : ℕ → ℝ) (a₀ i : ℕ) : Measurable fun ω => split R a₀ ω i := by
  have hf : Measurable fun p : (ℕ → Bool) × ℕ => shift p.2 p.1 :=
    measurable_from_prod_countable_left fun q => measurable_shift q
  exact hf.comp (measurable_id.prodMk (measurable_posSeq R a₀ i))

/-! ### Stop-determined events and the product formula -/

/-- Membership in `F` is decided by the bits a coin with parameters `x, D` reads. -/
def StopDet (x D : ℝ) (F : Set (ℕ → Bool)) : Prop :=
  ∀ ω ω' : ℕ → Bool, (∃ N, ω (0 + N) ≠ ratioDigit x D N) →
    (∀ j ≤ firstDiff x D 0 ω, ω' j = ω j) → (ω ∈ F ↔ ω' ∈ F)

/-- A function determined by the bits a coin with parameters `x, D` reads. -/
def StopDetFun {β : Type*} (x D : ℝ) (Φ : (ℕ → Bool) → β) : Prop :=
  ∀ ω ω' : ℕ → Bool, (∃ N, ω (0 + N) ≠ ratioDigit x D N) →
    (∀ j ≤ firstDiff x D 0 ω, ω' j = ω j) → Φ ω' = Φ ω

lemma StopDetFun.preimage {β : Type*} {Φ : (ℕ → Bool) → β} (h : StopDetFun x D Φ) (s : Set β) :
    StopDet x D (Φ ⁻¹' s) := fun ω ω' hT hag => by
  rw [Set.mem_preimage, Set.mem_preimage, h ω ω' hT hag]

lemma stopDet_univ : StopDet x D Set.univ := fun _ _ _ _ => by simp

variable (R : ℕ → ℝ) (a₀ : ℕ)

/-- The event that, for every `i < m`, the stream read by coin `i` lies in `F i`. -/
def EvS (F : ℕ → Set (ℕ → Bool)) (m : ℕ) : Set (ℕ → Bool) :=
  {ω | ∀ i < m, split R a₀ ω i ∈ F i}

variable {R a₀}

/-- The earlier events depend only on the bits before the start of coin `m`. -/
lemma ev_dep {F : ℕ → Set (ℕ → Bool)} (hdet : ∀ i, StopDet (xOf R i) (DOf R i) (F i)) (m : ℕ)
    {ω ω' : ℕ → Bool} (hT : ∀ j < m, CoinTerm R a₀ ω j)
    (hag : ∀ k < posSeq R a₀ ω m, ω' k = ω k) (h : ω ∈ EvS R a₀ F m) : ω' ∈ EvS R a₀ F m := by
  obtain ⟨-, hpos'⟩ := startAt_dep R a₀ m ω ω' hT hag
  intro i hi
  have hp : posSeq R a₀ ω' i = posSeq R a₀ ω i := hpos' i hi.le
  have hterm : ∃ N, shift (posSeq R a₀ ω i) ω (0 + N) ≠ ratioDigit (xOf R i) (DOf R i) N := by
    obtain ⟨N, hN⟩ := hT i hi
    exact ⟨N, by simpa [shift] using hN⟩
  have hle : posSeq R a₀ ω (i + 1) ≤ posSeq R a₀ ω m := posSeq_mono R a₀ ω hi
  have hsucc : posSeq R a₀ ω (i + 1) =
      posSeq R a₀ ω i + firstDiff (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω + 1 := rfl
  have key := (hdet i _ (shift (posSeq R a₀ ω i) ω') hterm (fun j hj => by
    rw [firstDiff_shift] at hj
    simp only [shift]
    exact hag _ (by omega))).1 (h i hi)
  show shift (posSeq R a₀ ω' i) ω' ∈ F i
  rw [hp]; exact key

/-- An event decided by the bits below `q` is measurable. -/
lemma measurableSet_of_dep (q : ℕ) {C : Set (ℕ → Bool)}
    (hdep : ∀ ω ω' : ℕ → Bool, (∀ k < q, ω k = ω' k) → ω ∈ C → ω' ∈ C) : MeasurableSet C := by
  classical
  have : C = ⋃ l ∈ {l : List Bool | l.length = q ∧ (cylL 0 l ∩ C).Nonempty}, cylL 0 l := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hω
      exact ⟨window ω 0 q, ⟨by simp [window], ω, mem_cylL_window ω 0 q, hω⟩,
        mem_cylL_window ω 0 q⟩
    · rintro ⟨l, ⟨hl, ω₀, h0, hC⟩, hω⟩
      refine hdep ω₀ ω (fun k hk => ?_) hC
      have e1 := h0 k (by omega)
      have e2 := hω k (by omega)
      simp only [zero_add] at e1 e2
      rw [e1, e2]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun l _ => measurableSet_cylL 0 l

/-- **Product formula** for stop-determined events read on the shared stream. -/
theorem prod_formula {F : ℕ → Set (ℕ → Bool)} (hF : ∀ i, MeasurableSet (F i))
    (hdet : ∀ i, StopDet (xOf R i) (DOf R i) (F i)) :
    ∀ m, coins (EvS R a₀ F m) = ∏ i ∈ range m, coins (F i) := by
  intro m
  induction m with
  | zero =>
    have : EvS R a₀ F 0 = Set.univ := by ext ω; simp [EvS]
    rw [this, measure_univ, prod_range_zero]
  | succ m ih =>
    set N : Set (ℕ → Bool) := {ω | ¬ ∀ j < m, CoinTerm R a₀ ω j} with hN
    have hNull : coins N = 0 := by
      have : N ⊆ ⋃ j, {ω | ¬ CoinTerm R a₀ ω j} := by
        intro ω hω
        simp only [hN, Set.mem_ofPred_eq, not_forall] at hω
        obtain ⟨j, -, hj⟩ := hω
        exact Set.mem_iUnion.2 ⟨j, hj⟩
      exact measure_mono_null this (measure_iUnion_null fun j => coins_not_coinTerm R a₀ j)
    have hNc : coins Nᶜᶜ = 0 := by rw [compl_compl]; exact hNull
    set A : ℕ → Set (ℕ → Bool) := fun q => EvS R a₀ F m ∩ StartAt R a₀ m q with hA
    set B : ℕ → Set (ℕ → Bool) := fun q => shift q ⁻¹' F m with hB
    have hAdep : ∀ q ω ω', (∀ k < q, ω k = ω' k) → ω ∈ A q → ω' ∈ A q := by
      rintro q ω ω' hag ⟨hE, hT, hp⟩
      have hag' : ∀ k < posSeq R a₀ ω m, ω' k = ω k := fun k hk => (hag k (hp ▸ hk)).symm
      obtain ⟨hT', hpos'⟩ := startAt_dep R a₀ m ω ω' hT hag'
      exact ⟨ev_dep hdet m hT hag' hE, hT', by rw [hpos' m le_rfl, hp]⟩
    have hAm : ∀ q, MeasurableSet (A q) := fun q => measurableSet_of_dep q (hAdep q)
    have hBm : ∀ q, MeasurableSet (B q) := fun q => measurable_shift q (hF m)
    have hAdisj : Pairwise (Function.onFun Disjoint A) := by
      intro q q' hqq'
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨-, -, h1⟩ ⟨-, -, h2⟩
      exact hqq' (h1.symm.trans h2)
    have hAB : ∀ q, coins (A q ∩ B q) = coins (A q) * coins (F m) := by
      intro q
      have := lintegral_indicator_indep q (hAm q)
        (fun ω ω' hag => ⟨hAdep q ω ω' hag, hAdep q ω' ω (fun k hk => (hag k hk).symm)⟩)
        (g := (B q).indicator 1) (measurable_one.indicator (hBm q))
        (fun ω ω' hag => by
          have hs : shift q ω = shift q ω' := by
            funext k; simp only [shift]; exact hag _ (by omega)
          simp only [hB, Set.indicator, Set.mem_preimage, hs]
          split_ifs <;> rfl)
      rw [Set.indicator_indicator, lintegral_indicator_one ((hAm q).inter (hBm q)),
        lintegral_indicator_one (hBm q)] at this
      rw [this, hB, coins_shift q (hF m)]
    have hU1 : EvS R a₀ F (m + 1) ∩ Nᶜ = ⋃ q, A q ∩ B q := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, hN, Set.mem_ofPred_eq, not_not,
        Set.mem_iUnion, hA, hB, Set.mem_preimage]
      constructor
      · rintro ⟨hE, hT⟩
        exact ⟨posSeq R a₀ ω m, ⟨fun i hi => hE i (by omega), hT, rfl⟩, hE m (by omega)⟩
      · rintro ⟨q, ⟨hE, hT, hp⟩, hFm⟩
        refine ⟨fun i hi => ?_, hT⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hE i hi
        · show shift (posSeq R a₀ ω i) ω ∈ F i
          rw [hp]; exact hFm
    have hU0 : EvS R a₀ F m ∩ Nᶜ = ⋃ q, A q := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, hN, Set.mem_ofPred_eq, not_not,
        Set.mem_iUnion, hA]
      constructor
      · rintro ⟨hE, hT⟩
        exact ⟨posSeq R a₀ ω m, hE, hT, rfl⟩
      · rintro ⟨q, hE, hT, -⟩
        exact ⟨hE, hT⟩
    calc coins (EvS R a₀ F (m + 1)) = coins (EvS R a₀ F (m + 1) ∩ Nᶜ) :=
          (measure_inter_conull hNc).symm
      _ = coins (⋃ q, A q ∩ B q) := by rw [hU1]
      _ = ∑' q, coins (A q ∩ B q) :=
          measure_iUnion (fun q q' h => (hAdisj h).mono Set.inter_subset_left
            Set.inter_subset_left) (fun q => (hAm q).inter (hBm q))
      _ = ∑' q, coins (A q) * coins (F m) := tsum_congr hAB
      _ = coins (⋃ q, A q) * coins (F m) := by
          rw [ENNReal.tsum_mul_right, measure_iUnion hAdisj hAm]
      _ = coins (EvS R a₀ F m) * coins (F m) := by
          rw [← hU0, measure_inter_conull hNc]
      _ = ∏ i ∈ range (m + 1), coins (F i) := by rw [ih, prod_range_succ]

/-! ### The joint law of the coins on the shared stream -/

/-- **Joint law on the shared stream.** For stop-determined measurable functions `Φ i` of the
coins, indexed by any finite type `ι ≃ Fin m`, the vector of values read on the shared stream has
the product law. -/
theorem shared_law {ι β : Type*} [Fintype ι] [MeasurableSpace β] {m : ℕ} (e : ι ≃ Fin m)
    (Φ : ℕ → (ℕ → Bool) → β) (hΦ : ∀ i, Measurable (Φ i))
    (hdet : ∀ i, StopDetFun (xOf R i) (DOf R i) (Φ i)) :
    coins.map (fun ω (a : ι) => Φ (e a) (split R a₀ ω (e a))) =
      Measure.pi (fun a : ι => coins.map (Φ (e a))) := by
  have : ∀ a : ι, IsProbabilityMeasure (coins.map (Φ (e a))) :=
    fun a => (Measure.isProbabilityMeasure_map_iff (hΦ _).aemeasurable).2 inferInstance
  have hmeas : Measurable fun ω (a : ι) => Φ (e a) (split R a₀ ω (e a)) :=
    Measurable.of_eval fun a => (hΦ _).comp (measurable_split R a₀ _)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  set F : ℕ → Set (ℕ → Bool) := fun i =>
    if h : i < m then Φ i ⁻¹' s (e.symm ⟨i, h⟩) else Set.univ with hFdef
  have hFm : ∀ i, MeasurableSet (F i) := by
    intro i; simp only [hFdef]; split_ifs
    · exact hΦ i (hs _)
    · exact MeasurableSet.univ
  have hFd : ∀ i, StopDet (xOf R i) (DOf R i) (F i) := by
    intro i; simp only [hFdef]; split_ifs
    · exact (hdet i).preimage _
    · exact stopDet_univ
  have hset : (fun ω (a : ι) => Φ (e a) (split R a₀ ω (e a))) ⁻¹' Set.pi Set.univ s =
      EvS R a₀ F m := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, EvS, Set.mem_ofPred_eq]
    constructor
    · intro h i hi
      have := h (e.symm ⟨i, hi⟩)
      simp only [Equiv.apply_symm_apply] at this
      simp only [hFdef, hi, ↓reduceDIte, Set.mem_preimage]
      exact this
    · intro h a
      have := h (e a) (e a).2
      simp only [hFdef, Fin.is_lt, ↓reduceDIte, Set.mem_preimage, Fin.eta,
        Equiv.symm_apply_apply] at this
      exact this
  rw [hset, prod_formula hFm hFd m, ← Fin.prod_univ_eq_prod_range]
  rw [← e.prod_comp]
  refine prod_congr rfl fun a _ => ?_
  rw [Measure.map_apply (hΦ _) (hs a)]
  simp only [hFdef, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-! ### The coins: output and number of iterations -/

/-- What a coin produces: its output and its number of iterations (bits read). -/
def coinPair (x D : ℝ) (ω : ℕ → Bool) : Bool × ℝ≥0∞ :=
  (decide (ω ∈ ratioCoinTrue x D 0), ratioIterations x D 0 ω)

lemma measurable_coinPair (x D : ℝ) : Measurable (coinPair x D) :=
  (measurable_decide_mem _ (measurableSet_ratioCoinTrue x D 0)).prodMk
    (measurable_ratioIterations x D 0)

lemma stopDet_coinPair (x D : ℝ) : StopDetFun x D (coinPair x D) := by
  intro ω ω' hT hag
  obtain ⟨hT', hfd⟩ := firstDiff_congr (x := x) (D := D) (a := 0) hT
    (fun j hj => by simpa using hag j hj)
  obtain ⟨hm, hd⟩ := firstDiff_spec hT
  obtain ⟨hm', hd'⟩ := firstDiff_spec hT'
  have hrct : ω' ∈ ratioCoinTrue x D 0 ↔ ω ∈ ratioCoinTrue x D 0 := by
    rw [mem_ratioCoinTrue_iff hm' hd', mem_ratioCoinTrue_iff hm hd, hfd]
  have hit : ratioIterations x D 0 ω' = ratioIterations x D 0 ω := by
    unfold ratioIterations
    congr 1; funext k
    have hk : ω' ∈ prefixMatch x D 0 k ↔ ω ∈ prefixMatch x D 0 k := by
      rw [prefixMatch_iff hT', prefixMatch_iff hT, hfd]
    by_cases h : ω ∈ prefixMatch x D 0 k
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hk.2 h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hk.1 h'))]
  simp only [coinPair, hit, Prod.mk.injEq, and_true]
  exact decide_eq_decide.2 hrct

/-- The program's output bit is the coin output read on the shared stream. -/
lemma outBit_eq (i : ℕ) (ω : ℕ → Bool) :
    outBit R a₀ ω i = bitNat (coinPair (xOf R i) (DOf R i) (split R a₀ ω i)).1 := by
  simp only [outBit, coinPair, split, mem_ratioCoinTrue_shift]

/-- The iteration count of coin `i` on the shared stream. -/
lemma coinPair_split_snd (i : ℕ) (ω : ℕ → Bool) :
    (coinPair (xOf R i) (DOf R i) (split R a₀ ω i)).2 =
      ratioIterations (xOf R i) (DOf R i) (posSeq R a₀ ω i) ω := by
  simp only [coinPair, split, ratioIterations_shift]

/-! ### Comparison with one stream per edge -/

section Compare

variable {α E : Type*} [Fintype α] [DecidableEq α] [DecidableEq E] (P : PathSystem α E)

/-- The coins on independent per-edge streams (`coinSpace`). -/
def coinVec (μ : ℝ) (ω : α → ℕ → Bool) : α → Bool × ℝ≥0∞ :=
  fun a => coinPair (P.coinNum μ a) (2 * μ) (ω a)

/-- The coins on the shared stream, edge `a` being the `e a`-th coin of the pass. -/
def sharedVec {m : ℕ} (e : α ≃ Fin m) (ω : ℕ → Bool) : α → Bool × ℝ≥0∞ :=
  fun a => coinPair (xOf R (e a)) (DOf R (e a)) (split R a₀ ω (e a))

lemma measurable_sharedVec {m : ℕ} (e : α ≃ Fin m) :
    Measurable (sharedVec (R := R) (a₀ := a₀) e) :=
  Measurable.of_eval fun _ => (measurable_coinPair _ _).comp (measurable_split R a₀ _)

lemma coinOut_eq (μ : ℝ) (ω : α → ℕ → Bool) (a : α) :
    P.coinOut μ ω a = (coinVec P μ ω a).1 := rfl

lemma coinWork_eq (μ : ℝ) (ω : α → ℕ → Bool) :
    P.coinWork μ ω = ∑ a, (coinVec P μ ω a).2 := rfl

/-- **Shared stream = independent streams.** If the coin parameters in memory are those of (2)
(`x = min{c(a), 2μ}`, `D = 2μ` for the edge `a` processed `e a`-th), the joint law of all outputs
and iteration counts under the shared stream equals that under `coinSpace`. -/
theorem shared_eq_coinSpace {m : ℕ} (e : α ≃ Fin m) (μ : ℝ)
    (hR : ∀ a, xOf R (e a) = P.coinNum μ a ∧ DOf R (e a) = 2 * μ) :
    coins.map (sharedVec (R := R) (a₀ := a₀) e) = (coinSpace α).map (coinVec P μ) := by
  have h1 := shared_law (R := R) (a₀ := a₀) e (fun i => coinPair (xOf R i) (DOf R i))
    (fun i => measurable_coinPair _ _) (fun i => stopDet_coinPair _ _)
  have hfun : (fun a : α => coinPair (xOf R (e a)) (DOf R (e a))) =
      fun a => coinPair (P.coinNum μ a) (2 * μ) := by
    funext a; rw [(hR a).1, (hR a).2]
  have : ∀ a : α, IsProbabilityMeasure (coins.map (coinPair (P.coinNum μ a) (2 * μ))) :=
    fun a => (Measure.isProbabilityMeasure_map_iff (measurable_coinPair _ _).aemeasurable).2
      inferInstance
  have h2 : (coinSpace α).map (coinVec P μ) =
      Measure.pi (fun a : α => coins.map (coinPair (P.coinNum μ a) (2 * μ))) := by
    unfold coinSpace coinVec
    exact Measure.pi_map_pi (fun a => (measurable_coinPair _ _).aemeasurable)
  unfold sharedVec
  rw [h1, h2]
  congr 1; funext a
  rw [(hR a).1, (hR a).2]

end Compare

/-! ### Theorem 5.1 on the shared stream -/

section Theorem

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
variable {G : Multigraph V α} {T : RootedTree V}

/-- The output of Algorithm 1 as a function of the sample `s` and the total work `wk`. -/
def outputSW (G : Multigraph V α) (T : RootedTree V) (hT : (univ : Finset T.TEdge).Nonempty)
    (samp : Finset α) (wk : ℝ≥0∞) : ℝ :=
  if (((200 * (Fintype.card α + Fintype.card V) : ℕ)) : ℝ≥0∞) < wk then retained G T hT
  else (candVals G T (retained G T hT) samp).min' (insert_nonempty _ _)

/-- The output as a function of the vector of coin results. -/
def outputVec (G : Multigraph V α) (T : RootedTree V) (hT : (univ : Finset T.TEdge).Nonempty)
    (v : α → Bool × ℝ≥0∞) : ℝ :=
  outputSW G T hT (univ.filter fun a => (v a).1 = true) (∑ a, (v a).2)

lemma measurable_outputVec (hT : (univ : Finset T.TEdge).Nonempty) :
    Measurable (outputVec G T hT) := by
  have hg : Measurable fun v : α → Bool × ℝ≥0∞ => ((fun a => (v a).1), ∑ a, (v a).2) :=
    (Measurable.of_eval fun a => measurable_fst.comp (measurable_pi_apply a)).prodMk
      (Finset.measurable_sum _ fun a _ => measurable_snd.comp (measurable_pi_apply a))
  have hf : Measurable fun p : (α → Bool) × ℝ≥0∞ =>
      outputSW G T hT (univ.filter fun a => p.1 a = true) p.2 :=
    measurable_from_prod_countable_right fun _ =>
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (measurable_const' fun _ _ => rfl) (measurable_const' fun _ _ => rfl)
  exact hf.comp hg

lemma output_eq_outputVec (hT : (univ : Finset T.TEdge).Nonempty) (ω : α → ℕ → Bool) :
    output G T hT ω =
      outputVec G T hT (coinVec (treePathSystem G T) (retained G T hT) ω) := by
  have e1 : outputVec G T hT (coinVec (treePathSystem G T) (retained G T hT) ω) =
      outputSW G T hT (sampleSet G T (retained G T hT) ω)
        ((treePathSystem G T).coinWork (retained G T hT) ω) := rfl
  rw [e1]
  unfold output outputSW
  by_cases h : ω ∈ (treePathSystem G T).capAbort (retained G T hT) (Fintype.card V)
  · have h' : (((200 * (Fintype.card α + Fintype.card V) : ℕ)) : ℝ≥0∞) <
        (treePathSystem G T).coinWork (retained G T hT) ω := h
    rw [ite_eq_left_iff.2 (fun hn => absurd h hn), ite_eq_left_iff.2 (fun hn => absurd h' hn)]
  · have h' : ¬ (((200 * (Fintype.card α + Fintype.card V) : ℕ)) : ℝ≥0∞) <
        (treePathSystem G T).coinWork (retained G T hT) ω := h
    rw [ite_eq_right_iff.2 (fun hn => absurd hn h), ite_eq_right_iff.2 (fun hn => absurd hn h')]

/-- **Theorem 5.1 on the shared stream.** Let the pass process the original edges in the order
`e`, with coin parameters `x = min{c(a), 2μ}` and `D = 2μ` in memory (`μ` the retained value).
If `λ > 0` and some minimum cut crosses at most two tree edges, then the output of Algorithm 1
computed from the shared-stream sample and work equals `λ` with probability `> 1/10`. -/
theorem theorem_5_1_shared (hT : (univ : Finset T.TEdge).Nonempty) (hpos : 0 < G.minCut)
    {S : Finset V} (hS : G.IsMinCut S) (hB : (treeBoundary T S).card ≤ 2)
    {m : ℕ} (e : α ≃ Fin m)
    (hR : ∀ a, xOf R (e a) = (treePathSystem G T).coinNum (retained G T hT) a ∧
      DOf R (e a) = 2 * retained G T hT) :
    ENNReal.ofReal (1 / 10) <
      coins {ω | outputVec G T hT (sharedVec (R := R) (a₀ := a₀) e ω) = G.minCut} := by
  have hmeasS : MeasurableSet {v : α → Bool × ℝ≥0∞ | outputVec G T hT v = G.minCut} :=
    measurable_outputVec hT (measurableSet_singleton _)
  have hcv : Measurable (coinVec (treePathSystem G T) (retained G T hT)) :=
    Measurable.of_eval fun a => (measurable_coinPair _ _).comp (measurable_pi_apply a)
  have h1 : coins {ω | outputVec G T hT (sharedVec (R := R) (a₀ := a₀) e ω) = G.minCut} =
      coinSpace α {ω | output G T hT ω = G.minCut} := by
    have e1 : coins {ω | outputVec G T hT (sharedVec (R := R) (a₀ := a₀) e ω) = G.minCut} =
        (coins.map (sharedVec (R := R) (a₀ := a₀) e))
          {v | outputVec G T hT v = G.minCut} := by
      rw [Measure.map_apply (measurable_sharedVec e) hmeasS]; rfl
    rw [e1, shared_eq_coinSpace (treePathSystem G T) e (retained G T hT) hR,
      Measure.map_apply hcv hmeasS]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, output_eq_outputVec]
  rw [h1]
  exact theorem_5_1 hT hpos hS hB

end Theorem

end

end ExactMinCut.Section05

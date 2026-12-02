import Mathlib
import ExactMinCut.MainTheorem
import ExactMinCut.Model.Programs.ComponentsLinear
import ExactMinCut.Model.Programs.Frames

/-!
# Main correctness theorem: the disconnected case and `n^{−d}` amplification

Paper reference: §1, the remark after Theorem 1.2 ("For every fixed positive real `d`, independent
repetition and selection of the least returned capacity give failure probability at most `n^{−d}`
with an additional factor `O_d(log(2n))` in time"), and §2 ("We first remove zero capacities and
test connectivity; a disconnected positive-capacity support gives an immediate zero cut").

## Results

* `minCut_eq_zero_iff`: for positive capacities and `≥ 2` vertices, `λ = 0` iff the graph is
  disconnected (`¬ G.Spans univ`); `minCut_pos_of_spans` is the connected direction.
* `labels_count_one_iff` / `connCheck_triple`: the verified linear-time components program decides
  connectivity: on a graph with `n ≥ 1` vertices it halts with `regs 5 = 1 ↔ G.Spans univ`.
* `fullOut` / `fullLaw`: the complete procedure — test connectivity; if disconnected return `0`,
  otherwise run the `λ > 0` procedure of `main_correctness`.
* `main_correctness_all`: for **every** multigraph with positive capacities and `≥ 2` vertices,
  every returned value is the capacity of a nontrivial cut (hence `≥ λ`), and it equals `λ` with
  probability `> 5/6`.
* `pi_all_fail`: `R` independent repetitions all fail with probability exactly `p_fail^R`.
* `amplified_correctness`: `R ≥ 1` independent repetitions of the complete procedure, returning the
  least value, are always sound and return `λ` with probability `≥ 1 − (1/6)^R`.
* `amplified_whp`: with `R = ⌈d·log₂ n⌉₊ + 1` repetitions (`d > 0`, `n = |V|`), the failure
  probability is at most `n^{−d}`.

Running time is not addressed here (as in `MainTheorem.lean`).
-/

namespace ExactMinCut

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section10
open scoped ENNReal

variable {E : Type} [Fintype E] [DecidableEq E]

/-! ## `λ = 0` iff disconnected -/

section Zero

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A connected graph with positive capacities and `≥ 2` vertices has `λ > 0`. -/
lemma minCut_pos_of_spans (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (hs : G.Spans univ) : 0 < G.minCut := by
  obtain ⟨S, ⟨⟨a, ha⟩, hne⟩, hSeq⟩ := G.exists_minCut hV
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
    by_contra h; push Not at h; exact hne (eq_univ_of_forall h)
  obtain ⟨e, -, he⟩ := Model.Programs.Frames.exists_crosses_of_joined (hs a b) ha hb
  have hmem : e ∈ G.boundary S := by simp [Multigraph.boundary, he]
  rw [← hSeq, Multigraph.cutCap, Multigraph.capOf]
  exact Finset.sum_pos (fun e _ => hpos e) ⟨e, hmem⟩

/-- A disconnected graph has `λ = 0`. -/
lemma minCut_eq_zero_of_not_spans (G : Multigraph V E) (hs : ¬G.Spans univ) : G.minCut = 0 := by
  simp only [Multigraph.Spans, not_forall] at hs
  obtain ⟨u, v, huv⟩ := hs
  set S : Finset V := univ.filter fun x => G.Joined univ u x
  have huS : u ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]; exact Relation.ReflTransGen.refl
  have hvS : v ∉ S := by simp [S, huv]
  have hcut : Multigraph.IsCut S := ⟨⟨u, huS⟩, fun h => hvS (h ▸ mem_univ v)⟩
  have hb : G.boundary S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    simp only [Multigraph.boundary, mem_filter, mem_univ, true_and, Multigraph.Crosses] at he
    have hstep : ∀ a b : V, G.ends e = (a, b) ∨ G.ends e = (b, a) →
        G.Joined univ u a → G.Joined univ u b := fun a b hab h =>
      Relation.ReflTransGen.tail h ⟨e, mem_univ e, hab⟩
    have h1 := hstep (G.ends e).1 (G.ends e).2 (Or.inl rfl)
    have h2 := hstep (G.ends e).2 (G.ends e).1 (Or.inr rfl)
    by_cases hx : G.Joined univ u (G.ends e).1
    · exact he (by simp [S, hx, h1 hx])
    · by_cases hy : G.Joined univ u (G.ends e).2
      · exact hx (h2 hy)
      · exact he (by simp [S, hx, hy])
  have h0 : G.cutCap S = 0 := by simp [Multigraph.cutCap, Multigraph.capOf, hb]
  exact le_antisymm (h0 ▸ G.minCut_le hcut) G.minCut_nonneg

/-- **`λ = 0` iff disconnected** (positive capacities, `≥ 2` vertices). -/
theorem minCut_eq_zero_iff (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : G.minCut = 0 ↔ ¬G.Spans univ := by
  constructor
  · intro h hs; have := minCut_pos_of_spans G hpos hV hs; linarith
  · exact minCut_eq_zero_of_not_spans G

end Zero

/-! ## The machine connectivity check -/

section Machine

open Model Model.Programs

/-- Labels below `c`, every value below `c` used, equal exactly on joined pairs: `c = 1` iff the
graph spans (for `n ≥ 1`). -/
lemma labels_count_one_iff {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (hn : 0 < n) (c : ℕ)
    (L : Fin n → ℕ) (hlt : ∀ x, L x < c) (hJ : ∀ x y, L x = L y ↔ G.Joined univ x y)
    (hsurj : ∀ l < c, ∃ x, L x = l) : c = 1 ↔ G.Spans univ := by
  constructor
  · intro hc x y
    exact (hJ x y).1 (by have := hlt x; have := hlt y; omega)
  · intro hs
    have h0 := hlt ⟨0, hn⟩
    by_contra hc
    obtain ⟨x, hx⟩ := hsurj 0 (by omega)
    obtain ⟨y, hy⟩ := hsurj 1 (by omega)
    have := (hJ x y).2 (hs x y)
    omega

/-- **Verified connectivity check.** The linear components program halts with register 5 equal to
`1` exactly when the graph is connected, at cost `≤ 352n + 390m + 60`. -/
theorem connCheck_triple {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m B : ℕ}
    (G : Multigraph (Fin n) (Fin m)) (hn : 0 < n) (hBm : 2 * m ≤ B)
    (hW : B + 3 * n + 2 * m + 2 < 2 ^ w) :
    Triple w p ω (fun st => st.regs 0 = n ∧ st.regs 1 = m ∧ st.regs 2 = B ∧ EdgesIn G st.mem)
      CCLin.componentsLin
      (fun o st => o = .normal ∧ (st.regs 5 = 1 ↔ G.Spans univ))
      (352 * n + 390 * m + 60) :=
  triple_conseq (CCLin.componentsLin_triple (G := G) hBm hW) (fun _ h => h)
    (fun _ st ⟨ho, _, hlt, hJ, hsurj⟩ =>
      ⟨ho, labels_count_one_iff G hn _ (fun x => st.mem (B + x)) hlt hJ hsurj⟩) le_rfl

end Machine

/-! ## The complete procedure -/

section Full

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The outcome space of one run (trial outcomes at depth `s`). -/
abbrev RunΩ (E : Type) [Fintype E] (s : ℕ) := Fin (trialsCount s) → Finset E × (E → ℕ → Bool)

/-- A fixed outcome (used when no randomness is needed). -/
def runDefault (s : ℕ) : RunΩ E s := fun _ => (∅, fun _ _ => false)

/-- **The complete procedure's output**: test connectivity; if disconnected return `0`, otherwise
the least value over the trials of `main_correctness`. -/
noncomputable def fullOut (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (ω : RunΩ E s) : ℝ :=
  if h : G.Spans univ then minOut G h r hV (trialsCount_pos s) ω else 0

/-- **The complete procedure's law**: on a connected graph the trials' law, otherwise a point mass
(no randomness is used). -/
noncomputable def fullLaw
    (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : Measure (RunΩ E s) :=
  if h : G.Spans univ then
    trials G (mainLaw tp s v G hpos (minCut_pos_of_spans G hpos hV h)) (trialsCount s)
  else Measure.dirac (runDefault s)

instance (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) : IsProbabilityMeasure (fullLaw tp s v G hpos hV) := by
  unfold fullLaw; split_ifs <;> infer_instance

lemma minCut_le_fullOut (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (ω : RunΩ E s) : G.minCut ≤ fullOut G hV r s ω := by
  unfold fullOut
  split_ifs with h
  · exact minCut_le_minOut G h r hV _ ω
  · exact (minCut_eq_zero_of_not_spans G h).le

lemma fullOut_isCut (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    (ω : RunΩ E s) : ∃ S, Multigraph.IsCut S ∧ G.cutCap S = fullOut G hV r s ω := by
  unfold fullOut
  split_ifs with h
  · exact minOut_isCut G h r hV _ ω
  · exact zero_cut_of_minCut_eq_zero G hV (minCut_eq_zero_of_not_spans G h)

lemma measurableSet_fullOut_eq (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ) :
    MeasurableSet {ω : RunΩ E s | fullOut G hV r s ω = G.minCut} := by
  by_cases h : G.Spans univ
  · have : {ω : RunΩ E s | fullOut G hV r s ω = G.minCut} =
        ⋃ i, (fun ω : RunΩ E s => ω i) ⁻¹' {p | trialOut G h r hV p = G.minCut} := by
      ext ω
      simp only [fullOut, dite_eq_left h, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
      exact minOut_eq_iff G h r hV _ ω
    rw [this]
    exact MeasurableSet.iUnion fun i => (measurable_pi_apply i) (measurableSet_win G h r hV)
  · have : {ω : RunΩ E s | fullOut G hV r s ω = G.minCut} = Set.univ := by
      ext ω
      simp [fullOut, dite_eq_right h, minCut_eq_zero_of_not_spans G h]
    rw [this]; exact MeasurableSet.univ

/-- **Main correctness theorem, all cases.** For every multigraph with positive capacities and at
least two vertices (connected or not), every depth `s`, bookkeeping `v`, initial-tree selector
`tp` and root `r`, the complete procedure (connectivity test, then the `λ > 0` procedure)
* always returns the capacity of a nontrivial cut, hence a value `≥ λ`;
* returns exactly `λ` with probability `> 5/6`. -/
theorem main_correctness_all
    (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = fullOut G hV r s ω) ∧
      (∀ ω, G.minCut ≤ fullOut G hV r s ω) ∧
      5 / 6 < (fullLaw tp s v G hpos hV).real {ω | fullOut G hV r s ω = G.minCut} := by
  refine ⟨fullOut_isCut G hV r s, minCut_le_fullOut G hV r s, ?_⟩
  by_cases h : G.Spans univ
  · have hlam := minCut_pos_of_spans G hpos hV h
    have hm := (main_correctness tp s v G hpos hlam r).2.2.1
    have hset : {ω : RunΩ E s | fullOut G hV r s ω = G.minCut} =
        {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω = G.minCut} := by
      ext ω; simp [fullOut, dite_eq_left h]
    rw [hset, fullLaw, dite_eq_left h]
    exact hm
  · have : {ω : RunΩ E s | fullOut G hV r s ω = G.minCut} = Set.univ := by
      ext ω
      simp [fullOut, dite_eq_right h, minCut_eq_zero_of_not_spans G h]
    rw [this, fullLaw, dite_eq_right h, probReal_univ]
    norm_num

end Full

/-! ## Independent repetition -/

section Repeat

/-- **Independence:** `R` independent repetitions all miss a measurable set `W` with probability
exactly `(P[Wᶜ])^R`. -/
theorem pi_all_fail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Set Ω) (R : ℕ) :
    (Measure.pi fun _ : Fin R => μ).real {ω | ∀ j, ω j ∉ W} = (μ.real Wᶜ) ^ R := by
  have hset : {ω : Fin R → Ω | ∀ j, ω j ∉ W} = Set.pi Set.univ fun _ => Wᶜ := by
    ext ω; simp
  rw [hset, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def]

lemma measurableSet_all_fail {Ω : Type*} [MeasurableSpace Ω] {W : Set Ω} (hW : MeasurableSet W)
    (R : ℕ) : MeasurableSet {ω : Fin R → Ω | ∀ j, ω j ∉ W} := by
  have : {ω : Fin R → Ω | ∀ j, ω j ∉ W} = ⋂ j, (fun ω : Fin R → Ω => ω j) ⁻¹' Wᶜ := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun j => (measurable_pi_apply j) hW.compl

/-- **Amplification, generic form.** If a single run succeeds (lands in `W`) with probability
`> 5/6`, then among `R` independent runs some run succeeds with probability `≥ 1 − (1/6)^R`. -/
theorem pi_some_success {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Set Ω} (hW : MeasurableSet W) (h56 : 5 / 6 < μ.real W) (R : ℕ) :
    1 - (1 / 6 : ℝ) ^ R ≤ (Measure.pi fun _ : Fin R => μ).real {ω | ∃ j, ω j ∈ W} := by
  have hc : {ω : Fin R → Ω | ∃ j, ω j ∈ W} = {ω | ∀ j, ω j ∉ W}ᶜ := by
    ext ω; simp
  rw [hc, probReal_compl_eq_one_sub (measurableSet_all_fail hW R), pi_all_fail μ W R]
  have h0 : 0 ≤ μ.real Wᶜ := measureReal_nonneg
  have h1 : μ.real Wᶜ ≤ 1 / 6 := by rw [probReal_compl_eq_one_sub hW]; linarith
  linarith [pow_le_pow_left₀ h0 h1 R]

/-- `(1/6)^R ≤ n^{−d}` once `R ≥ d·log₂ n` (`n ≥ 1`). -/
lemma sixth_pow_le_rpow {n d : ℝ} (hn : 1 ≤ n) {R : ℕ}
    (hR : d * Real.logb 2 n ≤ R) : (1 / 6 : ℝ) ^ R ≤ n ^ (-d) := by
  have hn0 : 0 < n := by linarith
  have h1 : (1 / 6 : ℝ) ^ R ≤ (1 / 2 : ℝ) ^ R :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) R
  have h2 : (1 / 2 : ℝ) ^ R = (2 : ℝ) ^ (-(R : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have h3 : (2 : ℝ) ^ (-(R : ℝ)) ≤ (2 : ℝ) ^ (-(d * Real.logb 2 n)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : (2 : ℝ) ^ (-(d * Real.logb 2 n)) = n ^ (-d) := by
    rw [show -(d * Real.logb 2 n) = Real.logb 2 n * (-d) by ring, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hn0]
  linarith

/-- The number of repetitions for failure probability `n^{−d}`: `⌈d·log₂ n⌉₊ + 1`. -/
noncomputable def repCount (d : ℝ) (n : ℕ) : ℕ := ⌈d * Real.logb 2 n⌉₊ + 1

lemma repCount_pos (d : ℝ) (n : ℕ) : 0 < repCount d n := Nat.succ_pos _

lemma le_repCount (d : ℝ) (n : ℕ) : d * Real.logb 2 n ≤ repCount d n := by
  unfold repCount
  push_cast
  linarith [Nat.le_ceil (d * Real.logb 2 n)]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `R` independent repetitions of the complete procedure. -/
noncomputable def repLaw
    (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (R : ℕ) : Measure (Fin R → RunΩ E s) :=
  Measure.pi fun _ => fullLaw tp s v G hpos hV

/-- The least value over `R ≥ 1` repetitions. -/
noncomputable def repOut (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    {R : ℕ} (hR : 0 < R) (ω : Fin R → RunΩ E s) : ℝ :=
  univ.inf' ⟨⟨0, hR⟩, mem_univ _⟩ fun j => fullOut G hV r s (ω j)

lemma repOut_eq_iff (G : Multigraph V E) (hV : 1 < Fintype.card V) (r : V) (s : ℕ)
    {R : ℕ} (hR : 0 < R) (ω : Fin R → RunΩ E s) :
    repOut G hV r s hR ω = G.minCut ↔ ∃ j, fullOut G hV r s (ω j) = G.minCut := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := exists_mem_eq_inf'
      (⟨⟨0, hR⟩, mem_univ _⟩ : (univ : Finset (Fin R)).Nonempty)
      fun j => fullOut G hV r s (ω j)
    exact ⟨j, hj ▸ h⟩
  · rintro ⟨j, hj⟩
    exact le_antisymm (hj ▸ inf'_le _ (mem_univ j))
      (le_inf' _ _ fun j _ => minCut_le_fullOut G hV r s (ω j))

/-- **Amplified correctness.** `R ≥ 1` independent repetitions of the complete procedure,
returning the least value, always return the capacity of a nontrivial cut (`≥ λ`) and return `λ`
with probability `≥ 1 − (1/6)^R`. -/
theorem amplified_correctness
    (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) {R : ℕ} (hR : 0 < R) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧ G.cutCap S = repOut G hV r s hR ω) ∧
      (∀ ω, G.minCut ≤ repOut G hV r s hR ω) ∧
      1 - (1 / 6 : ℝ) ^ R ≤
        (repLaw tp s v G hpos hV R).real {ω | repOut G hV r s hR ω = G.minCut} := by
  refine ⟨fun ω => ?_, fun ω => le_inf' _ _ fun j _ => minCut_le_fullOut G hV r s (ω j), ?_⟩
  · obtain ⟨j, -, hj⟩ := exists_mem_eq_inf'
      (⟨⟨0, hR⟩, mem_univ _⟩ : (univ : Finset (Fin R)).Nonempty)
      fun j => fullOut G hV r s (ω j)
    rw [repOut, hj]
    exact fullOut_isCut G hV r s (ω j)
  · have hset : {ω : Fin R → RunΩ E s | repOut G hV r s hR ω = G.minCut} =
        {ω | ∃ j, ω j ∈ {ω' : RunΩ E s | fullOut G hV r s ω' = G.minCut}} := by
      ext ω; simp only [Set.mem_ofPred_eq]; exact repOut_eq_iff G hV r s hR ω
    rw [hset, repLaw]
    exact pi_some_success _ (measurableSet_fullOut_eq G hV r s)
      (main_correctness_all tp s v G hpos hV r).2.2 R

/-- **High-probability version** (remark after Theorem 1.2). For every real `d` (the paper takes `d > 0`), with
`R = ⌈d·log₂ n⌉₊ + 1` independent repetitions (`n = |V|`), the least returned value is always a
nontrivial cut capacity and equals `λ` except with probability at most `n^{−d}`. -/
theorem amplified_whp
    (tp : ∀ {W : Type} [Fintype W] [DecidableEq W], Multigraph W E → Finset E)
    (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hV : 1 < Fintype.card V) (r : V) (d : ℝ) :
    (∀ ω, G.minCut ≤ repOut G hV r s (repCount_pos d (Fintype.card V)) ω) ∧
      1 - (Fintype.card V : ℝ) ^ (-d) ≤
        (repLaw tp s v G hpos hV (repCount d (Fintype.card V))).real
          {ω | repOut G hV r s (repCount_pos d (Fintype.card V)) ω = G.minCut} := by
  obtain ⟨-, h2, h3⟩ := amplified_correctness tp s v G hpos hV r
    (repCount_pos d (Fintype.card V))
  refine ⟨h2, ?_⟩
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV.le
  have := sixth_pow_le_rpow hn (le_repCount d (Fintype.card V))
  linarith

end Repeat

end ExactMinCut

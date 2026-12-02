import Mathlib
import ExactMinCut.Section06.Base_Distribution
import ExactMinCut.Section06.Base_Distribution2
import ExactMinCut.Section09.CountSampler
import ExactMinCut.Section09.CountSamplerProgram
import ExactMinCut.Model.Programs.MatulaFull

/-!
# Scale selection (§6.2) as bit readers: the exact law of the scale tests

Paper reference: §6.2, scale selection: "Construct consecutive dyadic thresholds beginning at `w`
… For each threshold `k`, sample the certificate graph … run Matula's approximation; the test is
true iff the approximation is below `L_s/2` … binary-search".

This file gives the randomized part of the scale selection as **bit readers**
(`Section09/CountSampler.lean`) and proves that they draw **exactly** the test law `testPMF` of
`Section06/Base_Distribution2.lean`, from which `scale_bad_le`/`testErr_le` give inequality (4).

* `piR l r d` / `piLaw`: reading the coordinates of a function one after another, in the order of
  the list `l`, each with its own reader; `hasLaw_piR`; `piLaw_full`: on a nodup list covering
  the index type, the law is the product `∏ₓ μₓ(f x)`.
* `drawR x D e`: one draw, the ratio coin `x/D` mapped to `some e` / `none`; law `drawPMF e (x/D)`.
* `testR`: the draws of one test, read in the lexicographic order of `(pair, copy)`, each the ratio
  coin `c_k(e) / D` with `D = k M / L_s`; **`hasLaw_testR`: its law is `Measure.pi (sampler …)`**,
  the per-test law of `testPMF`.
* `allTestsR`: the `T + 1` tests one after another; **`hasLaw_allTestsR`: its law is exactly
  `testPMF G ord w Ls T`.**
* `testGraph`: the sampled multigraph of a draw vector (one unit-capacity edge per successful
  draw, in reading order); **`testGraph_minCut`: its minimum cut is `sampMin`.** Hence any
  approximation with Matula's guarantee on the test graph satisfies the hypotheses `hlo`, `hhi` of
  `testErr_le`.
* **`scale_reader_good`**: the binary-search scale computed from the reader's tests is good
  (`λ < U < 32λ`) except with probability `≤ ∑_{i ≤ T} testBound i`, for **any** approximation
  function within Matula's guarantee on the test graphs.

**Machine programs** (word registers `50–63`, real registers `5, 6, 7, 20`; the ratio coin uses
registers `0–3` and real registers `0, 1`):
* `clipS` computes `c_k(e) = max 0 (min k hi_e − lo_e)` from `lo`, `hi` in real memory (`clip_run`).
* `sampProg` runs the `m M` draws of one test in key order: the ratio coin `c_k(e)/D`
  (`CountSamplerProgram.coinProg`) on one shared bit stream, appending each success as a
  unit-capacity edge in the input layout of `MatulaFull.matulaFull` (`HData`, base `5U`).
  **`sampler_run`**: for every bit stream on which the test reader stops with draws `s` after `n`
  bits, the sampler halts after reading exactly those bits with `testGraph G s` written
  (`HData`), the input kept, cost `≤ 33 n + 210 m M + 20`. **`sampler_law`**: the probability that
  the sampler writes the test graph of `s` is at least its probability under the per-test law of
  `testPMF` (and these lower bounds sum to one).
* `testProg = sampProg; setM; matulaFull; cmpS`. **`test_run`**: for every such bit stream the test
  program halts and its bit is `[a < L_s/2]` for a value `a` with
  `λ(testGraph s) ≤ a ≤ 3 λ(testGraph s)` (`MatulaFull.matulaFull_triple`), i.e. exactly the test
  of `testOut` with an approximation satisfying the hypotheses of `scale_reader_good`.
  The register frames of `matulaFull` (`matulaFull_not_writes`, `matulaFull_no_rassign`) are
  derived syntactically.

**Not covered.** Running the `T + 1` tests one after another on the machine and the binary search
over their bits: this needs frames of `matulaFull` for word memory, real memory and the stream
position (it states none), which are not proved here. The `lo`/`hi` values are inputs in real
memory (`MAOrder.maProg_correct` computes them, not chained here). The machine runs Matula on the
sampled multigraph directly, so the test outcome is a function of the run, and the bridge to
`scale_reader_good` is the per-run guarantee of `test_run`. Cost is polynomial.
-/

namespace ExactMinCut.Section06.ScaleProg

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section06
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Probability
open scoped ENNReal

noncomputable section

/-! ### Reading the coordinates of a function -/

section Pi

variable {X Y : Type} [DecidableEq X] [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Read the coordinates listed in `l` one after another (coordinate `x` with the reader `r x`);
unlisted coordinates take the default `d`. -/
def piR (r : X → Reader Y) (d : X → Y) : List X → Reader (X → Y)
  | [] => Reader.pure d
  | x :: l => Reader.bind (r x) fun y => Reader.map (fun f => Function.update f x y) (piR r d l)

/-- The law of `piR`, built the same way. -/
def piLaw (μ : X → PMF Y) (d : X → Y) : List X → PMF (X → Y)
  | [] => PMF.pure d
  | x :: l => (μ x).bind fun y => (piLaw μ d l).map fun f => Function.update f x y

theorem hasLaw_piR {r : X → Reader Y} {μ : X → PMF Y} (hr : ∀ x, (r x).HasLaw (μ x))
    (d : X → Y) : ∀ l, (piR r d l).HasLaw (piLaw μ d l)
  | [] => hasLaw_pure d
  | x :: l => hasLaw_bind (hr x) fun _ => hasLaw_map _ (hasLaw_piR hr d l)

/-- Every coordinate of a `piR` output is an output of its reader, or the default. -/
theorem piR_out {r : X → Reader Y} {d : X → Y} (Q : X → Y → Prop)
    (hQ : ∀ x ω y n, r x ω = some (y, n) → Q x y) (hd : ∀ x, Q x (d x)) :
    ∀ (l : List X) (ω : ℕ → Bool) (f : X → Y) (n : ℕ), piR r d l ω = some (f, n) →
      ∀ x, Q x (f x)
  | [], ω, f, n, h, x => by
    simp only [piR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hd x
  | y :: l, ω, f, n, h, x => by
    obtain ⟨v, n1, k, h1, h2, -⟩ := bind_eq_some.1 h
    obtain ⟨g, n2, m2, h3, h4, -⟩ := bind_eq_some.1 h2
    simp only [Reader.pure, Option.some.injEq, Prod.mk.injEq] at h4
    rw [← h4.1]
    by_cases hxy : x = y
    · subst hxy; rw [Function.update_self]; exact hQ x ω v n1 h1
    · rw [Function.update_of_ne hxy]; exact piR_out Q hQ hd l _ g n2 h3 x

/-- The value of `piLaw` on a nodup list. -/
theorem piLaw_apply (μ : X → PMF Y) (d : X → Y) : ∀ l : List X, l.Nodup → ∀ f : X → Y,
    piLaw μ d l f = if (∀ z, z ∉ l → f z = d z) then (l.map fun x => μ x (f x)).prod else 0
  | [], _, f => by
    simp only [piLaw, PMF.pure_apply, List.not_mem_nil, not_false_eq_true, forall_const,
      List.map_nil, List.prod_nil]
    by_cases h : f = d
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (funext h'))]
  | x :: l, hnd, f => by
    have hx : x ∉ l := (List.nodup_cons.1 hnd).1
    have hl : l.Nodup := (List.nodup_cons.1 hnd).2
    have ih := piLaw_apply μ d l hl
    -- the inner sum
    have hin : ∀ y : Y, ((piLaw μ d l).map fun g => Function.update g x y) f =
        if y = f x then piLaw μ d l (Function.update f x (d x)) else 0 := by
      intro y
      rw [PMF.map_apply, tsum_fintype]
      rw [Finset.sum_eq_single (Function.update f x (d x))]
      · by_cases hy : y = f x
        · subst hy
          rw [ite_eq_left (by funext z; by_cases hz : z = x <;> simp [hz]), ite_eq_left rfl]
        · rw [ite_eq_right (c := y = f x) hy, ite_eq_right]
          intro h
          exact hy (by rw [h]; simp)
      · intro g _ hg
        by_cases hfg : f = Function.update g x y
        · rw [ite_eq_left hfg]
          rw [ih g]
          by_cases hc : ∀ z, z ∉ l → g z = d z
          · exfalso
            apply hg
            funext z
            by_cases hz : z = x
            · subst hz; simp [hc z hx]
            · rw [Function.update_of_ne hz, hfg, Function.update_of_ne hz]
          · rw [ite_eq_right hc]
        · rw [ite_eq_right hfg]
      · intro h; exact absurd (mem_univ _) h
    simp only [piLaw, PMF.bind_apply, tsum_fintype, hin, mul_ite, mul_zero,
      Finset.sum_ite_eq', mem_univ, ite_true]
    rw [ih]
    have hprod : (l.map fun z => μ z (Function.update f x (d x) z)) =
        l.map fun z => μ z (f z) := by
      refine List.map_congr_left fun z hz => ?_
      rw [Function.update_of_ne (fun h => hx (by rw [← h]; exact hz))]
    rw [hprod]
    by_cases hc : ∀ z, z ∉ x :: l → f z = d z
    · rw [ite_eq_left (c := ∀ z, z ∉ x :: l → f z = d z) hc, List.map_cons, List.prod_cons,
        ite_eq_left]
      intro z hz
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]
        exact hc z (by simp [hzx, hz])
    · rw [ite_eq_right (c := ∀ z, z ∉ x :: l → f z = d z) hc, ite_eq_right, mul_zero]
      intro h
      apply hc
      intro z hz
      have hzx : z ≠ x := fun e => hz (e ▸ List.mem_cons_self)
      have := h z (fun hm => hz (List.mem_cons_of_mem _ hm))
      rwa [Function.update_of_ne hzx] at this

/-- On a nodup list covering `X`, the law of `piR` is the product law. -/
theorem piLaw_full (μ : X → PMF Y) (d : X → Y) {l : List X} (hnd : l.Nodup)
    (hall : ∀ x, x ∈ l) (f : X → Y) : piLaw μ d l f = ∏ x, μ x (f x) := by
  rw [piLaw_apply μ d l hnd, ite_eq_left (fun z hz => absurd (hall z) hz),
    ← List.prod_toFinset _ hnd]
  congr 1
  ext x; simp [hall x]

end Pi

/-! ### The product measure as a PMF -/

section PiMeasure

variable {X Y : Type} [Fintype X] [DecidableEq X] [Countable Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

lemma pi_toPMF_apply (ν : X → Measure Y) [∀ x, IsProbabilityMeasure (ν x)] (f : X → Y) :
    (Measure.pi ν).toPMF f = ∏ x, ν x {f x} := by
  rw [Measure.toPMF_apply, ← Set.univ_pi_singleton, Measure.pi_pi]

end PiMeasure

/-! ### One draw -/

section Draws

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The draw that lands nowhere. -/
def dNone : Draw E := (none : Option E)

/-- The draw that lands on `e`. -/
def dSome (e : E) : Draw E := (some e : Option E)

/-- One draw: the ratio coin `x/D`, landing on `e` on success. -/
def drawR (x D : ℝ) (e : E) : Reader (Draw E) :=
  Reader.map (fun b => if b then dSome e else dNone) (coinR x D)

theorem hasLaw_drawR {x D : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) (e : E) :
    (drawR x D e).HasLaw (drawPMF e (x / D)) := by
  refine (hasLaw_map _ (hasLaw_coinR hD hx0 hxD)).congr ?_
  have hp0 : 0 ≤ x / D := div_nonneg hx0 hD.le
  have hp1 : x / D ≤ 1 := (div_le_one hD).2 hxD
  have hle : ENNReal.ofReal (x / D) ≤ 1 := ENNReal.ofReal_le_one.2 hp1
  ext o
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [show (if True then dSome e else dNone) = dSome e from rfl,
    show (if false = true then dSome e else dNone) = dNone from rfl]
  obtain rfl | ⟨y, rfl⟩ : o = dNone ∨ ∃ y, o = dSome y := by
    cases o with
    | none => exact Or.inl rfl
    | some y => exact Or.inr ⟨y, rfl⟩
  · rw [ite_eq_right (show ¬ (dNone : Draw E) = dSome e from fun h => by simp [dNone, dSome] at h),
      ite_eq_left rfl, zero_add, bern_false hle]
    show _ = ENNReal.ofReal (1 - clamp01 (x / D))
    rw [clamp01_eq hp0 hp1, ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]
  · rw [ite_eq_right (show ¬ (dSome y : Draw E) = dNone from fun h => by simp [dNone, dSome] at h),
      add_zero]
    show _ = if y = e then ENNReal.ofReal (clamp01 (x / D)) else 0
    rw [clamp01_eq hp0 hp1]
    by_cases hy : y = e
    · subst hy; rw [ite_eq_left rfl, ite_eq_left rfl, bern_true hle]
    · rw [ite_eq_right (show ¬ (dSome y : Draw E) = dSome e from
        fun h => hy (Option.some.inj h)), ite_eq_right hy]

end Draws

/-! ### The draws of one test and of all tests -/

section Tests

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
variable (G : Multigraph V (Fin m)) (ord : V → ℕ)

/-- The draw keys `(pair, copy)` in lexicographic order: key `t` is `(t / M, t % M)`. -/
def keys (M : ℕ) : List (Fin m × Fin M) := List.ofFn fun t : Fin (m * M) => finProdFinEquiv.symm t

lemma keys_nodup (M : ℕ) : (keys (m := m) M).Nodup :=
  List.nodup_ofFn_ofInjective finProdFinEquiv.symm.injective

lemma mem_keys {M : ℕ} (x : Fin m × Fin M) : x ∈ keys M :=
  List.mem_ofFn.2 ⟨finProdFinEquiv x, by simp⟩

lemma keys_length (M : ℕ) : (keys (m := m) M).length = m * M := by simp [keys]

lemma keys_getElem_fst {M t : ℕ} (h : t < (keys (m := m) M).length) :
    (((keys (m := m) M)[t]).1 : ℕ) = t / M := by
  simp [keys, Fin.divNat]

/-- The denominator of the coins of the test at threshold `k`: `D = k M / L_s`. -/
def denom (k Ls : ℝ) : ℝ := k * nDraw Ls / Ls

/-- The draws of the test at threshold `k`, read in key order: draw `(e, j)` is the ratio coin
`c_k(e) / D`. -/
def testR (k Ls : ℝ) : Reader (Fin m × Fin (nDraw Ls) → Draw (Fin m)) :=
  piR (fun x => drawR (clipped G ord k x.1) (denom k Ls) x.1) (fun _ => dNone)
    (keys _)

lemma clipped_le_denom {k Ls : ℝ} (hk : 0 < k) (hLs : 0 < Ls) (e : Fin m) :
    clipped G ord k e ≤ denom k Ls := by
  have hM : Ls ≤ (nDraw Ls : ℝ) := by
    unfold nDraw; push_cast; linarith [Nat.le_ceil Ls]
  have h1 := clipped_le G ord k hk.le e
  unfold denom
  rw [le_div_iff₀ hLs]
  calc clipped G ord k e * Ls ≤ k * Ls := mul_le_mul_of_nonneg_right h1 hLs.le
    _ ≤ k * nDraw Ls := mul_le_mul_of_nonneg_left hM hk.le

lemma denom_pos {k Ls : ℝ} (hk : 0 < k) (hLs : 0 < Ls) : 0 < denom k Ls := by
  unfold denom nDraw; positivity

lemma coin_prob {k Ls : ℝ} (e : Fin m) :
    clipped G ord k e / denom k Ls = Ls * clipped G ord k e / (k * nDraw Ls) := by
  unfold denom
  rw [div_div_eq_mul_div]
  ring

/-- **The draws of one test have exactly the per-test law of `testPMF`.** -/
theorem hasLaw_testR {k Ls : ℝ} (hk : 0 < k) (hLs : 0 < Ls) :
    (testR G ord k Ls).HasLaw (Measure.pi (sampler G ord k Ls)).toPMF := by
  have hr : ∀ x : Fin m × Fin (nDraw Ls),
      (drawR (clipped G ord k x.1) (denom k Ls) x.1).HasLaw
        (drawPMF x.1 (Ls * clipped G ord k x.1 / (k * nDraw Ls))) := fun x => by
    rw [← coin_prob G ord]
    exact hasLaw_drawR (denom_pos hk hLs) (clipped_nonneg _ _) (clipped_le_denom G ord hk hLs _) _
  refine (hasLaw_piR hr _ (keys _)).congr ?_
  ext f
  rw [piLaw_full _ _ (keys_nodup _) mem_keys, pi_toPMF_apply]
  refine Finset.prod_congr rfl fun x _ => ?_
  unfold sampler
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- The thresholds `k_i = 2^i w`. -/
def thr (w : ℝ) (i : ℕ) : ℝ := 2 ^ i * w

/-- All `T + 1` tests, one after another. -/
def allTestsR (w Ls : ℝ) (T : ℕ) : Reader (TestΩ (Fin m) Ls T) :=
  piR (fun i : Fin (T + 1) => testR G ord (thr w i) Ls) (fun _ _ => dNone)
    (List.finRange (T + 1))

/-- **The tests read one after another have exactly the law `testPMF`.** -/
theorem hasLaw_allTestsR {w Ls : ℝ} (hw : 0 < w) (hLs : 0 < Ls) (T : ℕ) :
    (allTestsR G ord w Ls T).HasLaw (testPMF G ord w Ls T) := by
  refine (hasLaw_piR (fun i => hasLaw_testR G ord (by unfold thr; positivity) hLs) _ _).congr ?_
  ext s
  rw [piLaw_full _ _ (List.nodup_finRange _) (List.mem_finRange), testPMF]
  unfold testMeasure
  rw [pi_toPMF_apply]
  exact Finset.prod_congr rfl fun i _ => Measure.toPMF_apply _ _

/-! ### The sampled test graph -/

/-- The successful draws, in key order. -/
def succList {M : ℕ} (s : Fin m × Fin M → Draw (Fin m)) : List (Fin m × Fin M) :=
  (keys M).filter fun x => decide (s x ≠ dNone)

lemma succList_nodup {M : ℕ} (s : Fin m × Fin M → Draw (Fin m)) : (succList s).Nodup :=
  (keys_nodup M).filter _

lemma succList_toFinset {M : ℕ} (s : Fin m × Fin M → Draw (Fin m)) :
    (succList s).toFinset = univ.filter fun x => s x ≠ dNone := by
  ext x; simp [succList, mem_keys]

/-- The sampled multigraph: one unit-capacity edge per successful draw, in key order, joining the
ends of the drawn pair. -/
def testGraph {M : ℕ} (s : Fin m × Fin M → Draw (Fin m)) :
    Multigraph V (Fin (succList s).length) where
  ends j := G.ends ((succList s)[j.1]).1
  cap _ := 1
  cap_nonneg _ := zero_le_one

/-- Draws of the reader's form: each draw lands nowhere or on its own pair. -/
def GoodDraws {M : ℕ} (s : Fin m × Fin M → Draw (Fin m)) : Prop :=
  ∀ x, s x = dNone ∨ s x = dSome x.1

/-- **The cut capacities of the test graph are the sampled cut counts.** -/
theorem testGraph_cutCap {M : ℕ} {s : Fin m × Fin M → Draw (Fin m)} (hs : GoodDraws s) (k : ℝ)
    (S : Finset V) :
    (testGraph G s).cutCap S = (ExactMinCut.Probability.cnt (landIn (certGraph G ord k) drawEdge S) s : ℝ) := by
  classical
  set f : Fin m × Fin M → ℝ := fun x => if G.Crosses S x.1 then 1 else 0 with hf
  have h1 : (testGraph G s).cutCap S = ∑ j : Fin (succList s).length, f (succList s)[j.1] := by
    unfold Multigraph.cutCap Multigraph.capOf Multigraph.boundary
    rw [Finset.sum_filter]
    rfl
  rw [h1, Fin.sum_univ_fun_getElem, ← List.sum_toFinset _ (succList_nodup s), succList_toFinset,
    Finset.sum_filter]
  unfold ExactMinCut.Probability.cnt
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hland : s x ∈ landIn (certGraph G ord k) drawEdge S ↔ s x ≠ dNone ∧ G.Crosses S x.1 := by
    rcases hs x with h | h
    · rw [h]
      simp only [ne_eq, not_true_eq_false, false_and, iff_false]
      rintro ⟨e, -, he⟩
      change (none : Option (Fin m)) = some e at he
      exact Option.some_ne_none e he.symm
    · rw [h]
      constructor
      · rintro ⟨e, he, hde⟩
        change (some x.1 : Option (Fin m)) = some e at hde
        have : e = x.1 := (Option.some.inj hde).symm
        subst this
        exact ⟨fun h' => Option.some_ne_none x.1 h', (Finset.mem_filter.1 he).2⟩
      · rintro ⟨-, hc⟩
        exact ⟨x.1, Finset.mem_filter.2 ⟨mem_univ _, hc⟩, rfl⟩
  by_cases hA : s x ≠ dNone ∧ G.Crosses S x.1
  · rw [ite_eq_left hA.1, ite_eq_left hA.2, ite_eq_left (hland.2 hA)]
    simp
  · rw [ite_eq_right ((not_congr hland).2 hA)]
    by_cases h0 : s x ≠ dNone
    · rw [ite_eq_left h0, ite_eq_right (fun hc => hA ⟨h0, hc⟩)]; simp
    · rw [ite_eq_right h0]; simp

/-- **The minimum cut of the test graph is the sampled minimum cut `sampMin`.** -/
theorem testGraph_minCut (hV : 1 < Fintype.card V) {Ls : ℝ}
    {s : Fin m × Fin (nDraw Ls) → Draw (Fin m)} (hs : GoodDraws s) (k : ℝ) :
    (testGraph G s).minCut = sampMin G ord hV k Ls s := by
  unfold Multigraph.minCut sampMin
  rw [dite_eq_left (c := (Multigraph.cuts (V := V)).Nonempty) (cuts_nonempty hV)]
  exact Finset.inf'_congr _ rfl fun S _ => testGraph_cutCap G ord hs k S

/-- The outputs of one draw are `dNone` or `dSome e`. -/
lemma drawR_out {x D : ℝ} {e : Fin m} {ω : ℕ → Bool} {v : Draw (Fin m)} {n : ℕ}
    (h : drawR x D e ω = some (v, n)) : v = dNone ∨ v = dSome e := by
  unfold drawR Reader.map at h
  obtain ⟨b, n1, k, -, h2, -⟩ := bind_eq_some.1 h
  simp only [Reader.pure, Option.some.injEq, Prod.mk.injEq] at h2
  rw [← h2.1]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The reader's draws are of the reader's form. -/
lemma goodDraws_of_testR {k Ls : ℝ} {ω : ℕ → Bool} {s : Fin m × Fin (nDraw Ls) → Draw (Fin m)}
    {n : ℕ} (h : testR G ord k Ls ω = some (s, n)) : GoodDraws s :=
  piR_out (fun (x : Fin m × Fin (nDraw Ls)) (v : Draw (Fin m)) => v = dNone ∨ v = dSome x.1)
    (fun x _ _ _ hr => drawR_out (e := x.1) hr)
    (fun _ => Or.inl rfl) _ ω s n h

/-- Every test read by `allTestsR` is of the reader's form. -/
lemma goodDraws_of_allTestsR {w Ls : ℝ} {T : ℕ} {ω : ℕ → Bool} {s : TestΩ (Fin m) Ls T} {n : ℕ}
    (h : allTestsR G ord w Ls T ω = some (s, n)) (i : Fin (T + 1)) : GoodDraws (s i) :=
  piR_out (fun (_ : Fin (T + 1)) (v : Fin m × Fin (nDraw Ls) → Draw (Fin m)) => GoodDraws v)
    (fun _ _ _ _ hr => goodDraws_of_testR G ord hr) (fun _ _ => Or.inl rfl) _ ω s n h i

lemma sampMin_nonneg (hV : 1 < Fintype.card V) (k Ls : ℝ)
    (s : Fin m × Fin (nDraw Ls) → Draw (Fin m)) : 0 ≤ sampMin G ord hV k Ls s := by
  unfold sampMin
  exact Finset.le_inf' _ _ fun _ _ => Nat.cast_nonneg _

/-- **Inequality (4) for the reader.** The tests are read from the fair bits by `allTestsR` (the
law of `testPMF`); test `i` is true iff `a i < L_s/2` for any approximation `a` with Matula's
guarantee on the sampled test graph. Then the binary-search scale `U = 2^{bsearch+1} w` fails
`λ < U < 32λ` with probability at most `∑_{i ≤ T} testBound i`. -/
theorem scale_reader_good [Nonempty V] (hV : 1 < Fintype.card V) (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) (hMA : MAOrder G ord)
    (hlam : 0 < G.minCut) {w Ls : ℝ} (hw : 0 < w) (hLs : 0 < Ls) {T : ℕ} (hT : 0 < T)
    (hwl : w ≤ G.minCut) (hTl : 16 * G.minCut ≤ 2 ^ T * w)
    (a : ℕ → (Fin m × Fin (nDraw Ls) → Draw (Fin m)) → ℝ)
    (ha : ∀ i s, GoodDraws s →
      (testGraph G s).minCut ≤ a i s ∧ a i s ≤ 3 * (testGraph G s).minCut) :
    coins {ω | ∃ s n, allTestsR G ord w Ls T ω = some (s, n) ∧
        ¬ GoodScale G (Ubs (testOut a) w T) s} ≤
      ENNReal.ofReal (∑ i ∈ range (T + 1), testBound G ord G.minCut w Ls i) := by
  classical
  -- an approximation with the guarantee everywhere, equal to `a` on the reader's draws
  obtain ⟨a', ha'⟩ : ∃ a' : ℕ → (Fin m × Fin (nDraw Ls) → Draw (Fin m)) → ℝ, ∀ i s,
      a' i s = if GoodDraws s then a i s else sampMin G ord hV (2 ^ i * w) Ls s :=
    ⟨_, fun _ _ => rfl⟩
  have hlo : ∀ i s, sampMin G ord hV (2 ^ i * w) Ls s ≤ a' i s := by
    intro i s
    by_cases hs : GoodDraws s
    · rw [ha' i s, ite_eq_left hs, ← testGraph_minCut G ord hV hs]; exact (ha i s hs).1
    · rw [ha' i s, ite_eq_right hs]
  have hhi : ∀ i s, a' i s ≤ 3 * sampMin G ord hV (2 ^ i * w) Ls s := by
    intro i s
    by_cases hs : GoodDraws s
    · rw [ha' i s, ite_eq_left hs, ← testGraph_minCut G ord hV hs]; exact (ha i s hs).2
    · rw [ha' i s, ite_eq_right hs]
      linarith [sampMin_nonneg G ord hV (2 ^ i * w) Ls s]
  have hout : ∀ s : TestΩ (Fin m) Ls T, (∀ i, GoodDraws (s i)) → testOut a s = testOut a' s := by
    intro s hs
    funext i
    unfold testOut
    split_ifs with h
    · rw [ha', ite_eq_left (hs _)]
    · rfl
  set Bad : Finset (TestΩ (Fin m) Ls T) :=
    univ.filter fun s => ¬ GoodScale G (Ubs (testOut a') w T) s with hBad
  have hsub : {ω | ∃ s n, allTestsR G ord w Ls T ω = some (s, n) ∧
      ¬ GoodScale G (Ubs (testOut a) w T) s} ⊆ ⋃ s ∈ Bad, (allTestsR G ord w Ls T).Out s := by
    rintro ω ⟨s, n, h1, h2⟩
    have hg := goodDraws_of_allTestsR G ord h1
    have : Ubs (testOut a) w T s = Ubs (testOut a') w T s := by
      unfold Ubs; rw [hout s hg]
    refine Set.mem_biUnion (x := s) ?_ ⟨n, h1⟩
    simp only [hBad, Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    unfold GoodScale at h2 ⊢
    rwa [← this]
  have hlaw := hasLaw_allTestsR G ord hw hLs T
  calc coins _ ≤ coins (⋃ s ∈ Bad, (allTestsR G ord w Ls T).Out s) := measure_mono hsub
    _ ≤ ∑ s ∈ Bad, coins ((allTestsR G ord w Ls T).Out s) := measure_biUnion_finset_le _ _
    _ = Ex (testPMF G ord w Ls T)
          (fun s => if GoodScale G (Ubs (testOut a') w T) s then 0 else 1) := by
        rw [ExactMinCut.Probability.Ex, tsum_fintype, hBad, Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hlaw.2 s]
        split_ifs <;> simp
    _ ≤ _ := scale_bad_le (μS := testPMF G ord w Ls T) (testOut a') hT hwl hTl
          (testBound G ord G.minCut w Ls) (testBound_nonneg G ord G.minCut w Ls)
          (fun i hi => testErr_le hV (hinj := hinj) hloop hsimple hMA hlam hw hLs.le a' hlo hhi
            i hi)

end Tests

/-! ## The test sampler as a machine program -/

section Machine

open ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section04 ExactMinCut.Section05

variable {w : ℕ} {p : Program}

/-- The pair index `e = t / M` of the current key (`t` in register `50`, `M` in `52`). -/
def eIdx : Expr := .bin .div (.reg 50) (.reg 52)

/-- Real register `7 := max 0 (min k hi_e − lo_e)` (`k` in real register `5`; `hi_e`, `lo_e` in
real memory at `HIB + e`, `LOB + e`; `HIB, LOB` in registers `58, 57`). -/
def clipS : Stmt :=
  .seq (.rassign 7 (.load (.bin .add (.reg 58) eIdx)))
  (.seq (.cond (.rlt (.reg 5) (.reg 7)) (.rassign 7 (.reg 5)) .nop)
  (.seq (.rassign 7 (.sub (.reg 7) (.load (.bin .add (.reg 57) eIdx))))
  (.cond (.rlt (.reg 7) .zero) (.rassign 7 .zero) .nop)))

lemma run_nop {st : State} {ω : ℕ → Bool} : Run w p .nop st ω st 1 := ⟨1, by simp [exec]⟩

lemma run_to {s : Stmt} {st st1 st2 : State} {ω : ℕ → Bool} {c : ℕ} (h : Run w p s st ω st1 c)
    (e : st1 = st2) : Run w p s st ω st2 c := by subst e; exact h

lemma run_rassign' {r : ℕ} {e : RExpr} {st : State} {ω : ℕ → Bool} {v : ℝ}
    (he : e.eval w st = some v) :
    Run w p (.rassign r e) st ω { st with rregs := Function.update st.rregs r v } (e.size + 1) :=
  Run.rassign he

/-- **The clipped capacity.** -/
lemma clip_run (hw : 1 ≤ w) {X : State} {ω : ℕ → Bool} {e : ℕ} {lo hi kk : ℝ}
    (he : eIdx.eval w X = some e) (hhi : X.rmem (X.regs 58 + e) = hi)
    (hlo : X.rmem (X.regs 57 + e) = lo) (hk : X.rregs 5 = kk) (hb58 : X.regs 58 + e < 2 ^ w)
    (hb57 : X.regs 57 + e < 2 ^ w) :
    ∃ c, Run w p clipS X ω
      { X with rregs := Function.update X.rregs 7 (max 0 (min kk hi - lo)) } c ∧ c ≤ 60 := by
  have hw0 : 0 < w := by omega
  have e58 : (Expr.bin .add (.reg 58) eIdx).eval w X = some (X.regs 58 + e) := by
    simp [Expr.eval, he, BinOp.eval, hb58]
  have e57 : (Expr.bin .add (.reg 57) eIdx).eval w X = some (X.regs 57 + e) := by
    simp [Expr.eval, he, BinOp.eval, hb57]
  set s1 : State := { X with rregs := Function.update X.rregs 7 hi } with hs1
  have r1 : Run w p (.rassign 7 (.load (.bin .add (.reg 58) eIdx))) X ω s1 _ :=
    run_rassign' (by simp [RExpr.eval, e58, hhi])
  -- the minimum
  set mn : ℝ := min kk hi with hmn
  set s2 : State := { X with rregs := Function.update X.rregs 7 mn } with hs2
  have r2 : ∃ c2, Run w p (.cond (.rlt (.reg 5) (.reg 7)) (.rassign 7 (.reg 5)) .nop) s1 ω s2 c2 ∧
      c2 ≤ 6 := by
    by_cases hlt : kk < hi
    · have hv : (Expr.rlt (.reg 5) (.reg 7)).eval w s1 = some 1 := by
        simp [Expr.eval, RExpr.eval, s1, hk, hlt, hw0]
      have ra := run_rassign' (w := w) (p := p) (r := 7) (e := .reg 5) (st := s1) (ω := ω)
        (v := kk) (by simp [RExpr.eval, s1, hk])
      have hst : { s1 with rregs := Function.update s1.rregs 7 kk } = s2 := by
        simp only [s1, s2, mn, min_eq_left hlt.le, Function.update_idem]
      rw [hst] at ra
      exact ⟨_, Run.cond hv (by simpa using ra), by simp [Expr.size, RExpr.size]⟩
    · have hv : (Expr.rlt (.reg 5) (.reg 7)).eval w s1 = some 0 := by
        simp [Expr.eval, RExpr.eval, s1, hk, hlt, hw0]
      have hst : s1 = s2 := by
        simp only [s1, s2, mn, min_eq_right (not_lt.1 hlt)]
      exact ⟨_, run_to (Run.cond (s := .rassign 7 (.reg 5)) hv
          (by simpa using (run_nop (w := w) (p := p) (st := s1) (ω := ω)))) hst,
        by simp [Expr.size, RExpr.size]⟩
  obtain ⟨c2, r2, hc2⟩ := r2
  set s3 : State := { X with rregs := Function.update X.rregs 7 (mn - lo) } with hs3
  have r3 : Run w p (.rassign 7 (.sub (.reg 7) (.load (.bin .add (.reg 57) eIdx)))) s2 ω s3
      ((RExpr.sub (.reg 7) (.load (.bin .add (.reg 57) eIdx))).size + 1) := by
    have := run_rassign' (w := w) (p := p) (r := 7) (st := s2) (ω := ω)
      (e := .sub (.reg 7) (.load (.bin .add (.reg 57) eIdx))) (v := mn - lo)
      (by
        have e57' : (Expr.bin .add (.reg 57) eIdx).eval w s2 = some (X.regs 57 + e) := e57
        simp [RExpr.eval, e57', s2, hlo])
    simpa [s2, s3, Function.update_idem] using this
  set s4 : State := { X with rregs := Function.update X.rregs 7 (max 0 (mn - lo)) } with hs4
  have r4 : ∃ c4, Run w p (.cond (.rlt (.reg 7) .zero) (.rassign 7 .zero) .nop) s3 ω s4 c4 ∧
      c4 ≤ 6 := by
    by_cases hneg : mn - lo < 0
    · have hv : (Expr.rlt (.reg 7) .zero).eval w s3 = some 1 := by
        simp [Expr.eval, RExpr.eval, s3, hneg, hw0]
      have ra := run_rassign' (w := w) (p := p) (r := 7) (e := .zero) (st := s3) (ω := ω)
        (v := 0) (by simp [RExpr.eval])
      have hst : { s3 with rregs := Function.update s3.rregs 7 0 } = s4 := by
        simp only [s3, s4, max_eq_left hneg.le, Function.update_idem]
      rw [hst] at ra
      exact ⟨_, Run.cond hv (by simpa using ra), by simp [Expr.size, RExpr.size]⟩
    · have hv : (Expr.rlt (.reg 7) .zero).eval w s3 = some 0 := by
        simp [Expr.eval, RExpr.eval, s3, hneg, hw0]
      have hst : s3 = s4 := by
        simp only [s3, s4, max_eq_right (not_lt.1 hneg)]
      exact ⟨_, run_to (Run.cond (s := .rassign 7 .zero) hv
          (by simpa using (run_nop (w := w) (p := p) (st := s3) (ω := ω)))) hst,
        by simp [Expr.size, RExpr.size]⟩
  obtain ⟨c4, r4, hc4⟩ := r4
  refine ⟨_, r1.seq (r2.seq (r3.seq r4)), ?_⟩
  simp [RExpr.size, Expr.size, eIdx]
  omega

/-- Append the current pair as a new edge `cnt` of the test graph: its ends (from `GE + 2e`,
`GE + 2e + 1`) at `U5 + 2 cnt`, `U5 + 2 cnt + 1`, the capacity `1` (from real memory at `ONEA`) at
real address `cnt`; then `cnt := cnt + 1` (`cnt, U5, GE, ONEA` in registers `53, 54, 56, 59`). -/
def addS : Stmt :=
  .seq (.store (.bin .add (.reg 54) (.bin .add (.reg 53) (.reg 53)))
          (.load (.bin .add (.reg 56) (.bin .add eIdx eIdx))))
  (.seq (.store (.bin .add (.bin .add (.reg 54) (.bin .add (.reg 53) (.reg 53))) (.const 1))
          (.load (.bin .add (.bin .add (.reg 56) (.bin .add eIdx eIdx)) (.const 1))))
  (.seq (.rstore (.reg 53) (.load (.reg 59)))
  (.assign 53 (.bin .add (.reg 53) (.const 1)))))

lemma add_run (hw : 1 ≤ w) {X : State} {ω : ℕ → Bool} {e c U5 GE : ℕ}
    (he : eIdx.eval w X = some e) (h53 : X.regs 53 = c) (h54 : X.regs 54 = U5)
    (h56 : X.regs 56 = GE) (hb1 : U5 + (c + c) + 1 < 2 ^ w) (hb2 : GE + (e + e) + 1 < 2 ^ w)
    (hb3 : c + 1 < 2 ^ w) (hdis : U5 + (c + c) ≠ GE + (e + e) + 1) :
    ∃ Y cst, Run w p addS X ω Y cst ∧
      Y.mem = Function.update (Function.update X.mem (U5 + (c + c)) (X.mem (GE + (e + e))))
        (U5 + (c + c) + 1) (X.mem (GE + (e + e) + 1)) ∧
      Y.rmem = Function.update X.rmem c (X.rmem (X.regs 59)) ∧
      Y.regs = Function.update X.regs 53 (c + 1) ∧ Y.rregs = X.rregs ∧ Y.pos = X.pos ∧
      cst ≤ 60 := by
  have h1 := pow_pos_one hw
  have hcc : c + c < 2 ^ w := by omega
  have hee : e + e < 2 ^ w := by omega
  have hU : U5 + (c + c) < 2 ^ w := by omega
  have hG : GE + (e + e) < 2 ^ w := by omega
  have eA : (Expr.bin .add (.reg 54) (.bin .add (.reg 53) (.reg 53))).eval w X =
      some (U5 + (c + c)) := by simp [Expr.eval, BinOp.eval, h53, h54, hcc, hU]
  have eV : (Expr.load (.bin .add (.reg 56) (.bin .add eIdx eIdx))).eval w X =
      some (X.mem (GE + (e + e))) := by simp [Expr.eval, BinOp.eval, he, h56, hee, hG]
  set s1 : State := { X with mem := Function.update X.mem (U5 + (c + c)) (X.mem (GE + (e + e)))
                             touched := X.touch (U5 + (c + c)) } with hs1
  have r1 := Run.store (w := w) (p := p) (ω := ω) eA eV
  have he1 : eIdx.eval w s1 = some e := he
  have eA2 : (Expr.bin .add (.bin .add (.reg 54) (.bin .add (.reg 53) (.reg 53))) (.const 1)).eval w
      s1 = some (U5 + (c + c) + 1) := by
    simp [Expr.eval, BinOp.eval, s1, h53, h54, hcc, hU, hb1, h1]
  have eV2 : (Expr.load (.bin .add (.bin .add (.reg 56) (.bin .add eIdx eIdx)) (.const 1))).eval w
      s1 = some (X.mem (GE + (e + e) + 1)) := by
    simp [Expr.eval, BinOp.eval, he1, s1, h56, hee, hG, hb2, h1, Function.update_of_ne (Ne.symm hdis)]
  set s2 : State := { s1 with mem := Function.update s1.mem (U5 + (c + c) + 1) (X.mem (GE + (e + e) + 1))
                              touched := s1.touch (U5 + (c + c) + 1) } with hs2
  have r2 := Run.store (w := w) (p := p) (ω := ω) eA2 eV2
  have eR : (Expr.reg 53).eval w s2 = some c := by simp [Expr.eval, s2, s1, h53]
  have eO : (RExpr.load (.reg 59)).eval w s2 = some (X.rmem (X.regs 59)) := by
    simp [RExpr.eval, Expr.eval, s2, s1]
  have r3 : Run w p (.rstore (.reg 53) (.load (.reg 59))) s2 ω
      { s2 with rmem := Function.update s2.rmem c (X.rmem (X.regs 59)), touched := s2.touch c }
      ((Expr.reg 53).size + (RExpr.load (.reg 59)).size + 1) :=
    ⟨1, by simp [exec, eR, eO]⟩
  set s3 : State := { s2 with rmem := Function.update s2.rmem c (X.rmem (X.regs 59))
                              touched := s2.touch c } with hs3
  have eI : (Expr.bin .add (.reg 53) (.const 1)).eval w s3 = some (c + 1) := by
    simp [Expr.eval, BinOp.eval, s3, s2, s1, h53, h1, hb3]
  have r4 := Run.assign (w := w) (p := p) (ω := ω) (r := 53) eI
  refine ⟨_, _, r1.seq (r2.seq (r3.seq r4)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s3, s2, s1]
  · simp [s3, s2, s1]
  · simp [s3, s2, s1]
  · simp [s3, s2, s1]
  · simp [s3, s2, s1]
  · simp [Expr.size, RExpr.size, eIdx]

/-- One draw: clip, run the ratio coin `c_k(e)/D`, append the edge on success, advance `t`. -/
def sampBody : Stmt :=
  .seq clipS (.seq (.rassign 0 (.reg 7)) (.seq (.rassign 1 (.reg 6)) (.seq coinProg
    (.seq (.cond (.reg 0) addS .nop) (.assign 50 (.bin .add (.reg 50) (.const 1)))))))

/-- The guard `t < L`. -/
def sampGuard : Expr := .bin .lt (.reg 50) (.reg 51)

/-- **The sampler loop:** all `L = m M` draws of one test. -/
def sampLoop : Stmt := .loop sampGuard sampBody

/-- The memory layout of the sampler. -/
structure SPar where
  /-- Number of copies per pair. -/
  M : ℕ
  /-- Base of the test graph's edge array (`5U` for `matulaFull`). -/
  U5 : ℕ
  /-- Base of the ends of `G`'s pairs. -/
  GE : ℕ
  /-- Base of the `lo` values (real memory). -/
  LOB : ℕ
  /-- Base of the `hi` values (real memory). -/
  HIB : ℕ
  /-- Address of the real constant `1`. -/
  ONEA : ℕ

variable {nv m : ℕ} (G : Multigraph (Fin nv) (Fin m)) (ord : Fin nv → ℕ)

/-- Disjoint regions, all addresses words. -/
structure SLay (w : ℕ) (P : SPar) : Prop where
  M_pos : 0 < P.M
  ge_u : P.GE + (m + m) ≤ P.U5
  lo_r : m * P.M ≤ P.LOB
  hi_r : m * P.M ≤ P.HIB
  one_r : m * P.M ≤ P.ONEA
  b_u : P.U5 + (m * P.M + m * P.M) + 1 < 2 ^ w
  b_lo : P.LOB + m < 2 ^ w
  b_hi : P.HIB + m < 2 ^ w
  b_l : m * P.M + 1 < 2 ^ w

/-- The sampler's invariant after `t` draws with `c0` successes. -/
structure SInv (P : SPar) (kk D : ℝ) (X : State) (t c0 : ℕ) : Prop where
  r50 : X.regs 50 = t
  r51 : X.regs 51 = m * P.M
  r52 : X.regs 52 = P.M
  r53 : X.regs 53 = c0
  r54 : X.regs 54 = P.U5
  r56 : X.regs 56 = P.GE
  r57 : X.regs 57 = P.LOB
  r58 : X.regs 58 = P.HIB
  r59 : X.regs 59 = P.ONEA
  k : X.rregs 5 = kk
  D : X.rregs 6 = D
  ends : ∀ e : Fin m, X.mem (P.GE + (e + e)) = (G.ends e).1 ∧
    X.mem (P.GE + (e + e) + 1) = (G.ends e).2
  lo : ∀ e : Fin m, X.rmem (P.LOB + e) = lo G ord e
  hi : ∀ e : Fin m, X.rmem (P.HIB + e) = hi G ord e
  one : X.rmem P.ONEA = 1
  c0le : c0 ≤ t

/-- **One draw of the sampler.** -/
lemma body_run (hw : 1 ≤ w) {P : SPar} (hL : SLay (m := m) w P) {kk D : ℝ} {X : State}
    {ω : ℕ → Bool} {t c0 : ℕ} (hI : SInv G ord P kk D X t c0) (ht : t < m * P.M)
    {b : Bool} {n : ℕ}
    (hc : coinR (clipped G ord kk (⟨t / P.M, (Nat.div_lt_iff_lt_mul hL.M_pos).2 ht⟩ : Fin m)) D
      (shift X.pos ω) = some (b, n)) :
    ∃ Y cst, Run w p sampBody X ω Y cst ∧ SInv G ord P kk D Y (t + 1) (c0 + bitNat b) ∧
      Y.pos = X.pos + n ∧
      (b = true → Y.mem (P.U5 + (c0 + c0)) = (G.ends ⟨t / P.M, (Nat.div_lt_iff_lt_mul hL.M_pos).2 ht⟩).1 ∧
        Y.mem (P.U5 + (c0 + c0) + 1) = (G.ends ⟨t / P.M, (Nat.div_lt_iff_lt_mul hL.M_pos).2 ht⟩).2 ∧
        Y.rmem c0 = 1) ∧
      (∀ a, (a < P.U5 + (c0 + c0) ∨ P.U5 + (c0 + c0) + 2 ≤ a) → Y.mem a = X.mem a) ∧
      (∀ a, a ≠ c0 → Y.rmem a = X.rmem a) ∧
      (∀ r, 60 ≤ r → Y.regs r = X.regs r) ∧ (∀ r, 8 ≤ r → Y.rregs r = X.rregs r) ∧
      cst ≤ 33 * n + 200 := by
  have h1 := pow_pos_one hw
  have hM := hL.M_pos
  set e : Fin m := ⟨t / P.M, (Nat.div_lt_iff_lt_mul hM).2 ht⟩ with he_def
  have hem : (e : ℕ) < m := e.2
  have htw : t < 2 ^ w := by have := hL.b_l; omega
  have he : eIdx.eval w X = some (e : ℕ) := by
    have : t / P.M < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) htw
    simp [eIdx, Expr.eval, BinOp.eval, hI.r50, hI.r52, this, e]
  -- clip
  obtain ⟨c1, r1, hc1⟩ := clip_run (p := p) (ω := ω) (lo := lo G ord e) (hi := hi G ord e) hw he
    (by rw [hI.r58]; exact hI.hi e) (by rw [hI.r57]; exact hI.lo e) hI.k
    (by rw [hI.r58]; have := hL.b_hi; omega) (by rw [hI.r57]; have := hL.b_lo; omega)
  set cl : ℝ := clipped G ord kk e with hcl
  have hcl' : max 0 (min kk (hi G ord e) - lo G ord e) = cl := rfl
  rw [hcl'] at r1
  set s1 : State := { X with rregs := Function.update X.rregs 7 cl } with hs1
  have r2 := run_rassign' (w := w) (p := p) (ω := ω) (st := s1) (r := 0) (e := .reg 7) (v := cl)
    (by simp [RExpr.eval, s1])
  set s2 : State := { s1 with rregs := Function.update s1.rregs 0 cl } with hs2
  have r3 := run_rassign' (w := w) (p := p) (ω := ω) (st := s2) (r := 1) (e := .reg 6) (v := D)
    (by simp [RExpr.eval, s2, s1, hI.D])
  set s3 : State := { s2 with rregs := Function.update s2.rregs 1 D } with hs3
  obtain ⟨s4, c4, r4, h40, hp4, -, hc4, hf4⟩ := coin_run (p := p) (st := s3) hw
    (x := cl) (D := D) (by simp [s3, s2]) (by simp [s3]) (by simpa [s3, s2, s1] using hc)
  -- facts about s4
  have m4 : s4.mem = X.mem := by rw [hf4.mem]
  have rm4 : s4.rmem = X.rmem := by rw [hf4.rmem]
  have rg4 : ∀ r, 3 < r → s4.regs r = X.regs r := fun r hr => by
    rw [hf4.regs r (by omega)]
  have rr4 : ∀ r, r ≠ 0 → s4.rregs r = s3.rregs r := fun r hr => hf4.rregs r hr
  have he4 : eIdx.eval w s4 = some (e : ℕ) := by
    have h50 := rg4 50 (by norm_num); have h52 := rg4 52 (by norm_num)
    simpa [eIdx, Expr.eval, h50, h52] using he
  -- the append (or nothing)
  have hcase : ∃ s5 c5, Run w p (.cond (.reg 0) addS .nop) s4 ω s5 c5 ∧
      (b = true → s5.mem = Function.update (Function.update X.mem (P.U5 + (c0 + c0))
          ((G.ends e).1 : ℕ)) (P.U5 + (c0 + c0) + 1) ((G.ends e).2 : ℕ) ∧
        s5.rmem = Function.update X.rmem c0 1) ∧
      (b = false → s5.mem = X.mem ∧ s5.rmem = X.rmem) ∧
      s5.regs = Function.update s4.regs 53 (c0 + bitNat b) ∧ s5.rregs = s4.rregs ∧
      s5.pos = s4.pos ∧ c5 ≤ 70 := by
    have hc0 : c0 < m * P.M := lt_of_le_of_lt hI.c0le ht
    cases b with
    | true =>
      have hv : (Expr.reg 0).eval w s4 = some 1 := by simp [Expr.eval, h40, bitNat]
      obtain ⟨Y, cY, rY, hYm, hYr, hYg, hYrr, hYp, hcY⟩ := add_run (p := p) (ω := ω) hw he4
        (c := c0) (U5 := P.U5) (GE := P.GE) (by rw [rg4 53 (by norm_num), hI.r53])
        (by rw [rg4 54 (by norm_num), hI.r54]) (by rw [rg4 56 (by norm_num), hI.r56])
        (by have := hL.b_u; nlinarith) (by have := hL.ge_u; have := hL.b_u; nlinarith)
        (by have := hL.b_l; omega) (by have := hL.ge_u; omega)
      refine ⟨Y, _, Run.cond hv (by simpa using rY), fun _ => ⟨?_, ?_⟩, fun h => (by cases h),
        ?_, hYrr, hYp, (by simp [Expr.size]; omega)⟩
      · rw [hYm, m4, (hI.ends e).1, (hI.ends e).2]
      · rw [hYr, rm4, rg4 59 (by norm_num), hI.r59, hI.one]
      · rw [hYg]; rfl
    | false =>
      have hv : (Expr.reg 0).eval w s4 = some 0 := by simp [Expr.eval, h40, bitNat]
      refine ⟨s4, _, Run.cond hv (by simpa using (run_nop (w := w) (p := p) (st := s4) (ω := ω))),
        fun h => (by cases h), fun _ => ⟨m4, rm4⟩, ?_, rfl, rfl, (by simp [Expr.size])⟩
      funext r
      by_cases hr : r = 53
      · subst hr; rw [Function.update_self, rg4 53 (by norm_num), hI.r53]; simp [bitNat]
      · rw [Function.update_of_ne hr]
  obtain ⟨s5, c5, r5, hT, hF, hg5, hrr5, hp5, hc5⟩ := hcase
  have h50 : s5.regs 50 = t := by
    rw [hg5, Function.update_of_ne (by norm_num), rg4 50 (by norm_num), hI.r50]
  have ht1 : t + 1 < 2 ^ w := by have := hL.b_l; omega
  have eI : (Expr.bin .add (.reg 50) (.const 1)).eval w s5 = some (t + 1) := by
    simp [Expr.eval, BinOp.eval, h50, h1, ht1]
  have r6 := Run.assign (w := w) (p := p) (ω := ω) (r := 50) eI
  set Y : State := { s5 with regs := Function.update s5.regs 50 (t + 1) } with hY
  have hYreg : ∀ r, r ≠ 50 → r ≠ 53 → 3 < r → Y.regs r = X.regs r := by
    intro r h50' h53' h3
    simp only [Y]
    rw [Function.update_of_ne h50', hg5, Function.update_of_ne h53', rg4 r h3]
  have hYrr : ∀ r, 8 ≤ r → Y.rregs r = X.rregs r := by
    intro r hr
    simp only [Y]
    rw [hrr5, rr4 r (by omega)]
    simp [s3, s2, s1, Function.update_of_ne (show r ≠ 1 by omega),
      Function.update_of_ne (show r ≠ 0 by omega), Function.update_of_ne (show r ≠ 7 by omega)]
  have hYmem : Y.mem = s5.mem := rfl
  have hYrmem : Y.rmem = s5.rmem := rfl
  refine ⟨Y, _, r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the invariant
    have hrr5' : ∀ r, r = 5 ∨ r = 6 → Y.rregs r = X.rregs r := by
      intro r hr
      simp only [Y]
      rw [hrr5, rr4 r (by omega)]
      rcases hr with rfl | rfl <;> simp [s3, s2, s1]
    have hm : ∀ a, P.U5 ≤ a ∨ a < P.GE + (m + m) → True := fun _ _ => trivial
    refine ⟨by simp [Y], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hYreg 51 (by norm_num) (by norm_num) (by norm_num), hI.r51]
    · rw [hYreg 52 (by norm_num) (by norm_num) (by norm_num), hI.r52]
    · simp only [Y]; rw [Function.update_of_ne (by norm_num), hg5, Function.update_self]
    · rw [hYreg 54 (by norm_num) (by norm_num) (by norm_num), hI.r54]
    · rw [hYreg 56 (by norm_num) (by norm_num) (by norm_num), hI.r56]
    · rw [hYreg 57 (by norm_num) (by norm_num) (by norm_num), hI.r57]
    · rw [hYreg 58 (by norm_num) (by norm_num) (by norm_num), hI.r58]
    · rw [hYreg 59 (by norm_num) (by norm_num) (by norm_num), hI.r59]
    · rw [hrr5' 5 (Or.inl rfl), hI.k]
    · rw [hrr5' 6 (Or.inr rfl), hI.D]
    · intro f
      have hf : (f : ℕ) < m := f.2
      have hu := hL.ge_u
      cases b with
      | true =>
        obtain ⟨hm5, -⟩ := hT rfl
        rw [hYmem, hm5, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hI.ends f
      | false =>
        rw [hYmem, (hF rfl).1]; exact hI.ends f
    · intro f
      have hf : (f : ℕ) < m := f.2
      have := hL.lo_r
      have hc0 : c0 < m * P.M := lt_of_le_of_lt hI.c0le ht
      cases b with
      | true =>
        rw [hYrmem, (hT rfl).2, Function.update_of_ne (by omega)]; exact hI.lo f
      | false => rw [hYrmem, (hF rfl).2]; exact hI.lo f
    · intro f
      have hf : (f : ℕ) < m := f.2
      have := hL.hi_r
      have hc0 : c0 < m * P.M := lt_of_le_of_lt hI.c0le ht
      cases b with
      | true =>
        rw [hYrmem, (hT rfl).2, Function.update_of_ne (by omega)]; exact hI.hi f
      | false => rw [hYrmem, (hF rfl).2]; exact hI.hi f
    · have := hL.one_r
      have hc0 : c0 < m * P.M := lt_of_le_of_lt hI.c0le ht
      cases b with
      | true => rw [hYrmem, (hT rfl).2, Function.update_of_ne (by omega), hI.one]
      | false => rw [hYrmem, (hF rfl).2]; exact hI.one
    · have := hI.c0le; cases b <;> simp [bitNat] <;> omega
  · simp only [Y]; rw [hp5, hp4]
  · intro hb
    subst hb
    obtain ⟨hm5, hr5⟩ := hT rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hYmem, hm5, Function.update_of_ne (by omega), Function.update_self]
    · rw [hYmem, hm5, Function.update_self]
    · rw [hYrmem, hr5, Function.update_self]
  · intro a ha
    cases b with
    | true =>
      rw [hYmem, (hT rfl).1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    | false => rw [hYmem, (hF rfl).1]
  · intro a ha
    cases b with
    | true => rw [hYrmem, (hT rfl).2, Function.update_of_ne ha]
    | false => rw [hYrmem, (hF rfl).2]
  · intro r hr; exact hYreg r (by omega) (by omega) (by omega)
  · exact hYrr
  · simp [Expr.size, RExpr.size]
    omega

lemma drawR_eq_some {x D : ℝ} {e : Fin m} {ω : ℕ → Bool} {v : Draw (Fin m)} {n : ℕ}
    (h : drawR x D e ω = some (v, n)) :
    ∃ b, coinR x D ω = some (b, n) ∧ v = if b then dSome e else dNone := by
  unfold drawR Reader.map at h
  obtain ⟨b, n1, k, h1, h2, rfl⟩ := bind_eq_some.1 h
  simp only [Reader.pure, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨b, by simpa using h1, rfl⟩

lemma piR_cons_eq_some {X Y : Type} [DecidableEq X] {r : X → Reader Y} {d : X → Y} {x : X}
    {l : List X} {ω : ℕ → Bool} {g : X → Y} {q : ℕ} (h : piR r d (x :: l) ω = some (g, q)) :
    ∃ y n1 g' n2, r x ω = some (y, n1) ∧ piR r d l (shift n1 ω) = some (g', n2) ∧
      g = Function.update g' x y ∧ q = n1 + n2 := by
  obtain ⟨y, n1, k, h1, h2, rfl⟩ := bind_eq_some.1 h
  obtain ⟨g', n2, k2, h3, h4, rfl⟩ := bind_eq_some.1 h2
  simp only [Reader.pure, Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  exact ⟨y, n1, g', n2, h1, h3, rfl, rfl⟩

/-- The draw reader of the machine's test (threshold `kk`, denominator `D`). -/
def drawsR {M : ℕ} (kk D : ℝ) : Fin m × Fin M → Reader (Draw (Fin m)) :=
  fun x => drawR (clipped G ord kk x.1) D x.1

/-- The successful keys among `keys.drop t`. -/
def sufSucc {M : ℕ} (t : ℕ) (g : Fin m × Fin M → Draw (Fin m)) : List (Fin m × Fin M) :=
  ((keys M).drop t).filter fun z => decide (g z ≠ dNone)

/-- **The sampler loop from draw `t` on.** -/
theorem loop_run (hw : 1 ≤ w) {P : SPar} (hL : SLay (m := m) w P) {kk D : ℝ} {ω : ℕ → Bool} :
    ∀ r t c0 (X : State), t + r = m * P.M → SInv G ord P kk D X t c0 →
    ∀ g q, piR (drawsR G ord kk D) (fun _ => dNone) ((keys P.M).drop t) (shift X.pos ω) =
        some (g, q) →
    ∃ Y cst, Run w p sampLoop X ω Y cst ∧
      SInv G ord P kk D Y (m * P.M) (c0 + (sufSucc t g).length) ∧ Y.pos = X.pos + q ∧
      (∀ j (hj : j < (sufSucc t g).length),
        Y.mem (P.U5 + ((c0 + j) + (c0 + j))) = (G.ends ((sufSucc t g)[j]).1).1 ∧
        Y.mem (P.U5 + ((c0 + j) + (c0 + j)) + 1) = (G.ends ((sufSucc t g)[j]).1).2 ∧
        Y.rmem (c0 + j) = 1) ∧
      (∀ a, (a < P.U5 + (c0 + c0) ∨ P.U5 + (m * P.M + m * P.M) ≤ a) → Y.mem a = X.mem a) ∧
      (∀ a, (a < c0 ∨ m * P.M ≤ a) → Y.rmem a = X.rmem a) ∧
      (∀ r, 60 ≤ r → Y.regs r = X.regs r) ∧ (∀ r, 8 ≤ r → Y.rregs r = X.rregs r) ∧
      cst ≤ 33 * q + 210 * r + 4 := by
  have h1 := pow_pos_one hw
  intro r
  induction r with
  | zero =>
    intro t c0 X ht hI g q hg
    have htL : t = m * P.M := by omega
    have hdrop : (keys (m := m) P.M).drop t = [] := by
      rw [List.drop_eq_nil_iff, keys_length]; omega
    rw [hdrop] at hg
    simp only [piR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    have hsuf : sufSucc (m := m) (M := P.M) t (fun _ => (dNone : Draw (Fin m))) = [] := by
      simp [sufSucc, hdrop]
    have hv : sampGuard.eval w X = some 0 := by
      simp [sampGuard, Expr.eval, BinOp.eval, hI.r50, hI.r51, htL]
    refine ⟨X, _, Run.loop_exit hv, ?_, by simp, ?_, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, by simp [sampGuard, Expr.size]⟩
    · rw [hsuf, List.length_nil, add_zero, ← htL]; exact hI
    · intro j hj; rw [hsuf] at hj; simp at hj
  | succ r ih =>
    intro t c0 X ht hI g q hg
    have htL : t < m * P.M := by omega
    have htk : t < (keys (m := m) P.M).length := by rw [keys_length]; exact htL
    have hdrop := List.drop_eq_getElem_cons htk
    set x := (keys (m := m) P.M)[t] with hx
    have hx1 : x.1 = (⟨t / P.M, (Nat.div_lt_iff_lt_mul hL.M_pos).2 htL⟩ : Fin m) :=
      Fin.ext (keys_getElem_fst htk)
    rw [hdrop] at hg
    obtain ⟨y, n1, g', n2, hy, hg', rfl, rfl⟩ := piR_cons_eq_some hg
    obtain ⟨b, hb, rfl⟩ := drawR_eq_some hy
    rw [hx1] at hb
    obtain ⟨Y1, c1, rb, hI1, hp1, hnew, hmem1, hrmem1, hreg1, hrreg1, hc1⟩ :=
      body_run (p := p) G ord hw hL hI htL hb
    rw [shift_shift, ← hp1] at hg'
    obtain ⟨Y, c2, rl, hI2, hp2, hw2, hmem2, hrmem2, hreg2, hrreg2, hc2⟩ :=
      ih (t + 1) (c0 + bitNat b) Y1 (by omega) hI1 g' n2 hg'
    -- the successes
    have hnd : (x :: (keys (m := m) P.M).drop (t + 1)).Nodup := by
      rw [← hdrop]; exact (keys_nodup P.M).sublist (List.drop_sublist _ _)
    have hxnot : x ∉ (keys (m := m) P.M).drop (t + 1) := (List.nodup_cons.1 hnd).1
    have hrest : ((keys (m := m) P.M).drop (t + 1)).filter
        (fun z => decide (Function.update g' x (if b then dSome x.1 else dNone) z ≠ dNone)) =
        sufSucc (t + 1) g' := by
      unfold sufSucc
      refine List.filter_congr fun z hz => ?_
      rw [Function.update_of_ne (fun h => hxnot (by rw [← h]; exact hz))]
    have hsuf : sufSucc t (Function.update g' x (if b then dSome x.1 else dNone)) =
        (if b then [x] else []) ++ sufSucc (t + 1) g' := by
      show ((keys (m := m) P.M).drop t).filter
        (fun z => decide (Function.update g' x (if b then dSome x.1 else dNone) z ≠ dNone)) = _
      rw [hdrop, List.filter_cons, Function.update_self, hrest]
      cases b
      · rfl
      · rfl
    have hlen : (sufSucc t (Function.update g' x (if b then dSome x.1 else dNone))).length =
        bitNat b + (sufSucc (t + 1) g').length := by
      rw [hsuf]; cases b <;> simp [bitNat, add_comm]
    have hguard : sampGuard.eval w X = some 1 := by
      simp [sampGuard, Expr.eval, BinOp.eval, hI.r50, hI.r51, htL, h1]
    refine ⟨Y, _, Run.loop_iter hguard one_ne_zero rb rl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, ← add_assoc]; exact hI2
    · rw [hp2, hp1]; ring
    · intro j hj
      generalize hS : sufSucc t (Function.update g' x (if b then dSome x.1 else dNone)) = S at hj ⊢
      rw [hsuf] at hS
      subst hS
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hj ⊢
        have := hw2 j hj
        simpa [bitNat] using this
      | true =>
        simp only [↓reduceIte, List.singleton_append, List.length_cons] at hj ⊢
        rcases j with _ | j
        · simp only [List.getElem_cons_zero, add_zero]
          obtain ⟨e1, e2, e3⟩ := hnew rfl
          have hc0 : c0 + c0 < c0 + bitNat true + (c0 + bitNat true) := by simp [bitNat]; omega
          refine ⟨?_, ?_, ?_⟩
          · rw [hmem2 _ (Or.inl (by omega)), e1, hx1]
          · rw [hmem2 _ (Or.inl (by simp [bitNat]; omega)), e2, hx1]
          · rw [hrmem2 _ (Or.inl (by simp [bitNat])), e3]
        · simp only [List.getElem_cons_succ]
          have := hw2 j (by omega)
          simp only [bitNat, ↓reduceIte] at this
          rw [show c0 + (j + 1) = c0 + 1 + j by ring]
          exact this
    · intro a ha
      rw [hmem2 a (by rcases ha with h | h
                      · left; cases b <;> simp [bitNat] <;> omega
                      · right; exact h)]
      exact hmem1 a (by rcases ha with h | h
                        · left; exact h
                        · right; have := hI.c0le; omega)
    · intro a ha
      rw [hrmem2 a (by rcases ha with h | h
                       · left; cases b <;> simp [bitNat] <;> omega
                       · right; exact h)]
      exact hrmem1 a (by rcases ha with h | h
                         · omega
                         · have := hI.c0le; omega)
    · intro r' hr'; rw [hreg2 r' hr', hreg1 r' hr']
    · intro r' hr'; rw [hrreg2 r' hr', hrreg1 r' hr']
    · simp only [sampGuard, Expr.size]
      nlinarith

/-- **The sampler:** `t := 0; cnt := 0;` then the loop over the `m M` draws. -/
def sampProg : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 53 (.const 0)) sampLoop)

/-- The sampler's input (everything of `SInv` except the counters). -/
structure SPre (P : SPar) (kk D : ℝ) (X : State) : Prop where
  r51 : X.regs 51 = m * P.M
  r52 : X.regs 52 = P.M
  r54 : X.regs 54 = P.U5
  r56 : X.regs 56 = P.GE
  r57 : X.regs 57 = P.LOB
  r58 : X.regs 58 = P.HIB
  r59 : X.regs 59 = P.ONEA
  k : X.rregs 5 = kk
  D : X.rregs 6 = D
  ends : ∀ e : Fin m, X.mem (P.GE + (e + e)) = (G.ends e).1 ∧
    X.mem (P.GE + (e + e) + 1) = (G.ends e).2
  lo : ∀ e : Fin m, X.rmem (P.LOB + e) = lo G ord e
  hi : ∀ e : Fin m, X.rmem (P.HIB + e) = hi G ord e
  one : X.rmem P.ONEA = 1

lemma succList_eq_sufSucc {M : ℕ} (s : Fin m × Fin M → Draw (Fin m)) :
    succList s = sufSucc 0 s := by
  simp [succList, sufSucc]

/-- **The sampler refines the test reader.** For every bit stream: if the reader of the test
(threshold `kk`, denominator `D`) stops with draws `s` after `n` bits, the sampler halts after
reading exactly those `n` bits, with the sampled test graph `testGraph G s` written in the input
layout of `MatulaFull.matulaFull` (`HData`, base `5U`), its edge count in register `53`, the input
kept, and cost `≤ 33 n + 210 m M + 20`. -/
theorem sampler_run (hw : 1 ≤ w) {P : SPar} (hL : SLay (m := m) w P) {U : ℕ} (hU : P.U5 = 5 * U)
    {kk D : ℝ} {st : State} (hpre : SPre G ord P kk D st) {ω : ℕ → Bool}
    {s : Fin m × Fin P.M → Draw (Fin m)} {n : ℕ}
    (hs : piR (drawsR G ord kk D) (fun _ => dNone) (keys P.M) (shift st.pos ω) = some (s, n)) :
    ∃ Y cst, Run w p sampProg st ω Y cst ∧ Y.pos = st.pos + n ∧
      Y.regs 53 = (succList s).length ∧
      ExactMinCut.Model.Programs.MatulaFull.HData (testGraph G s) U Y ∧
      SPre G ord P kk D Y ∧
      (∀ a, (a < P.U5 ∨ P.U5 + (m * P.M + m * P.M) ≤ a) → Y.mem a = st.mem a) ∧
      (∀ a, m * P.M ≤ a → Y.rmem a = st.rmem a) ∧
      (∀ r, 60 ≤ r → Y.regs r = st.regs r) ∧ (∀ r, 8 ≤ r → Y.rregs r = st.rregs r) ∧
      cst ≤ 33 * n + 210 * (m * P.M) + 20 := by
  have h1 := pow_pos_one hw
  set s1 : State := { st with regs := Function.update st.regs 50 0 } with hs1
  have r1 := Run.assign (w := w) (p := p) (ω := ω) (st := st) (r := 50) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  set s2 : State := { s1 with regs := Function.update s1.regs 53 0 } with hs2
  have r2 := Run.assign (w := w) (p := p) (ω := ω) (st := s1) (r := 53) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  have hreg : ∀ r, r ≠ 50 → r ≠ 53 → s2.regs r = st.regs r := by
    intro r h50 h53; simp [s2, s1, Function.update_of_ne h50, Function.update_of_ne h53]
  have hI : SInv G ord P kk D s2 0 0 := by
    refine ⟨by simp [s2, s1], ?_, ?_, by simp [s2], ?_, ?_, ?_, ?_, ?_, hpre.k, hpre.D, hpre.ends,
      hpre.lo, hpre.hi, hpre.one, le_rfl⟩
    · rw [hreg 51 (by norm_num) (by norm_num), hpre.r51]
    · rw [hreg 52 (by norm_num) (by norm_num), hpre.r52]
    · rw [hreg 54 (by norm_num) (by norm_num), hpre.r54]
    · rw [hreg 56 (by norm_num) (by norm_num), hpre.r56]
    · rw [hreg 57 (by norm_num) (by norm_num), hpre.r57]
    · rw [hreg 58 (by norm_num) (by norm_num), hpre.r58]
    · rw [hreg 59 (by norm_num) (by norm_num), hpre.r59]
  have hs' : piR (drawsR G ord kk D) (fun _ => dNone) ((keys P.M).drop 0) (shift s2.pos ω) =
      some (s, n) := by simpa [s2, s1] using hs
  obtain ⟨Y, c3, r3, hIY, hpY, hwY, hmY, hrmY, hregY, hrregY, hc3⟩ :=
    loop_run (p := p) G ord hw hL (m * P.M) 0 0 s2 (by ring) hI s n hs'
  rw [← succList_eq_sufSucc] at hIY hwY
  simp only [zero_add] at hIY hwY
  refine ⟨Y, _, r1.seq (r2.seq r3), by rw [hpY], hIY.r53, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨a1, a2, a3⟩ := hwY e e.2
    refine ⟨?_, ?_, ?_⟩
    · rw [← hU, show 2 * (e : ℕ) = e + e by ring]; exact a1
    · rw [← hU, show 2 * (e : ℕ) = e + e by ring]; exact a2
    · exact a3
  · exact ⟨hIY.r51, hIY.r52, hIY.r54, hIY.r56, hIY.r57, hIY.r58, hIY.r59, hIY.k, hIY.D, hIY.ends,
      hIY.lo, hIY.hi, hIY.one⟩
  · intro a ha
    rw [hmY a (by simpa using ha)]
  · intro a ha
    rw [hrmY a (Or.inr ha)]
  · intro r hr
    rw [hregY r hr, hreg r (by omega) (by omega)]
  · intro r hr
    rw [hrregY r hr]
  · simp [Expr.size]
    omega

/-- The machine's test reader is the test reader of the scale tests. -/
lemma drawsR_eq_testR (k Ls : ℝ) :
    piR (drawsR G ord k (denom k Ls)) (fun _ => dNone) (keys (nDraw Ls)) = testR G ord k Ls := rfl

open ExactMinCut.Model.Programs.MatulaFull ExactMinCut.Model.Programs.MatulaStep in
/-- `matulaFull` writes no word register `≥ 60`. -/
lemma matulaFull_not_writes (r : ℕ) (hr : 60 ≤ r) : ¬ matulaFull.Writes r := by
  have h := matulaStep_not_writes r (by omega)
  simp only [matulaFull, finalS, bodyF, postS, updR, zeroRes, setupM, aggProg, aggSetup, p0, p0Body,
    p1, p1Body, p1Edge, ExactMinCut.Model.Programs.MatulaFull.keyS, p2, p2Body, Stmt.Writes, h,
    ExactMinCut.Model.Programs.MAOrd.incr]
  simp only [false_or, or_false]
  omega

open ExactMinCut.Model.Programs.MatulaFull ExactMinCut.Model.Programs.MatulaStep in
/-- `matulaFull` assigns no real register `≥ 12`. -/
lemma matulaFull_no_rassign (r : ℕ) (hr : 12 ≤ r) : ¬ RAssigns r matulaFull := by
  have h := matulaStep_no_rassign r (by omega)
  simp only [matulaFull, finalS, bodyF, postS, updR, zeroRes, setupM, aggProg, aggSetup, p0, p0Body,
    p1, p1Body, p1Edge, ExactMinCut.Model.Programs.MatulaFull.keyS, p2, p2Body, RAssigns, h,
    ExactMinCut.Model.Programs.MAOrd.incr]
  simp only [false_or, or_false]
  omega

/-- Set `matulaFull`'s input registers: `n` (from register `61`), the edge count (register `53`),
`0, 0`, and `U` (from register `62`). -/
def setM : Stmt :=
  .seq (.assign 40 (.reg 61)) (.seq (.assign 41 (.reg 53)) (.seq (.assign 42 (.const 0))
    (.seq (.assign 43 (.const 0)) (.assign 44 (.reg 62)))))

/-- The test bit: register `63 := [a < h]`, `a` the approximation (real register `11`), `h = L_s/2`
(real register `20`). -/
def cmpS : Stmt := .assign 63 (.rlt (.reg 11) (.reg 20))

/-- **One scale test on the machine:** sample the test graph, run Matula's approximation on it,
compare with `L_s/2`. -/
def testProg : Stmt := .seq sampProg (.seq setM (.seq ExactMinCut.Model.Programs.MatulaFull.matulaFull cmpS))

open ExactMinCut.Model.Programs.MatulaFull ExactMinCut.Model.Programs.MatulaStep in
/-- **One scale test, for every bit stream.** If the test reader stops with draws `s`, the test
program halts, and its bit (register `63`) is `[a < h]` for a value `a` within Matula's guarantee on
the sampled test graph: `λ(testGraph s) ≤ a ≤ 3 λ(testGraph s)`. -/
theorem test_run (hw : 1 ≤ w) {P : SPar} (hL : SLay (m := m) w P) {U : ℕ} (hU5 : P.U5 = 5 * U)
    (hn : 1 < nv) (hUb : nv * nv + 3 * nv + 4 * (m * P.M) + 2 ≤ U) (hW : 8 * U < 2 ^ w)
    {kk D h : ℝ} {st : State} (hpre : SPre G ord P kk D st) (h61 : st.regs 61 = nv)
    (h62 : st.regs 62 = U) (h20 : st.rregs 20 = h) {ω : ℕ → Bool}
    {s : Fin m × Fin P.M → Draw (Fin m)} {n : ℕ}
    (hs : piR (drawsR G ord kk D) (fun _ => dNone) (keys P.M) (shift st.pos ω) = some (s, n)) :
    ∃ Z cst a, Run w p testProg st ω Z cst ∧ (testGraph G s).minCut ≤ a ∧
      a ≤ 3 * (testGraph G s).minCut ∧ Z.regs 63 = (if a < h then 1 else 0) ∧
      cst ≤ 33 * n + 210 * (m * P.M) + 60 + fullCost nv (succList s).length := by
  have h1 := pow_pos_one hw
  obtain ⟨Y, c1, r1, -, h53, hD, -, -, -, hregY, hrregY, hc1⟩ :=
    sampler_run (p := p) G ord hw hL hU5 hpre hs
  set len := (succList s).length with hlen
  have hlenle : len ≤ m * P.M := by
    rw [hlen, succList, ← keys_length (m := m) P.M]; exact List.length_filter_le _ _
  have hY61 : Y.regs 61 = nv := by rw [hregY 61 (by norm_num), h61]
  have hY62 : Y.regs 62 = U := by rw [hregY 62 (by norm_num), h62]
  have hnw : nv < 2 ^ w := by nlinarith
  have hUw : U < 2 ^ w := by omega
  -- setM
  set y1 : State := { Y with regs := Function.update Y.regs 40 nv } with hy1
  have q1 := Run.assign (w := w) (p := p) (ω := ω) (st := Y) (r := 40) (e := .reg 61) (v := nv)
    (by simp [Expr.eval, hY61])
  set y2 : State := { y1 with regs := Function.update y1.regs 41 len } with hy2
  have q2 := Run.assign (w := w) (p := p) (ω := ω) (st := y1) (r := 41) (e := .reg 53) (v := len)
    (by simp [Expr.eval, y1, h53])
  set y3 : State := { y2 with regs := Function.update y2.regs 42 0 } with hy3
  have q3 := Run.assign (w := w) (p := p) (ω := ω) (st := y2) (r := 42) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  set y4 : State := { y3 with regs := Function.update y3.regs 43 0 } with hy4
  have q4 := Run.assign (w := w) (p := p) (ω := ω) (st := y3) (r := 43) (e := .const 0) (v := 0)
    (by simp [Expr.eval])
  set y5 : State := { y4 with regs := Function.update y4.regs 44 U } with hy5
  have q5 := Run.assign (w := w) (p := p) (ω := ω) (st := y4) (r := 44) (e := .reg 62) (v := U)
    (by simp [Expr.eval, y4, y3, y2, y1, hY62])
  have rset : Run w p setM Y ω y5 _ := q1.seq (q2.seq (q3.seq (q4.seq q5)))
  -- Matula
  have hpreM : y5.regs 40 = nv ∧ y5.regs 41 = len ∧ y5.regs 42 = 0 ∧ y5.regs 43 = 0 ∧
      y5.regs 44 = U ∧ HData (testGraph G s) U y5 := by
    refine ⟨by simp [y5, y4, y3, y2, y1], by simp [y5, y4, y3, y2], by simp [y5, y4, y3],
      by simp [y5, y4], by simp [y5], ?_⟩
    exact hD
  obtain ⟨N, o, Z1, c3, hex, ⟨rfl, hlo, hhi⟩, hc3⟩ :=
    matulaFull_triple (testGraph G s) hn (by omega) hW y5 hpreM
  have r3 : Run w p matulaFull y5 ω Z1 c3 := ⟨N, hex⟩
  have hZ20 : Z1.rregs 20 = h := by
    rw [rregs_frame 20 N _ _ _ _ _ hex (matulaFull_no_rassign 20 (by norm_num))]
    simp [y5, y4, y3, y2, y1, hrregY 20 (by norm_num), h20]
  -- compare
  have hw0 : 0 < w := by omega
  have ec : (Expr.rlt (.reg 11) (.reg 20)).eval w Z1 =
      some (if Z1.rregs 11 < h then 1 else 0) := by
    simp [Expr.eval, RExpr.eval, hZ20, hw0]
  have r4 := Run.assign (w := w) (p := p) (ω := ω) (st := Z1) (r := 63) ec
  refine ⟨_, _, Z1.rregs 11, r1.seq (rset.seq (r3.seq r4)), hlo, hhi, by simp, ?_⟩
  simp [Expr.size, RExpr.size]
  omega

/-- **The sampler draws the test graph with exactly the test law.** For every draw vector `s`, the
probability that the sampler (threshold `k`, denominator `D = k M / L_s`) halts with the test
graph of `s` in `matulaFull`'s input layout is at least its probability under the per-test law of
`testPMF`; these events are disjoint and their lower bounds sum to `1`. -/
theorem sampler_law (hw : 1 ≤ w) {P : SPar} (hL : SLay (m := m) w P) {U : ℕ} (hU5 : P.U5 = 5 * U)
    {k Ls : ℝ} (hk : 0 < k) (hLs : 0 < Ls) (hM : P.M = nDraw Ls) {st : State}
    (hpre : SPre G ord P k (denom k Ls) st) (s : Fin m × Fin (nDraw Ls) → Draw (Fin m)) :
    (Measure.pi (sampler G ord k Ls)).toPMF s ≤
      coins {ω | ∃ Y cst, Run w p sampProg st ω Y cst ∧
        ExactMinCut.Model.Programs.MatulaFull.HData (testGraph G s) U Y} := by
  obtain ⟨M, U5, GE, LOB, HIB, ONEA⟩ := P
  simp only at hM
  subst hM
  have hlaw := hasLaw_testR G ord hk hLs
  rw [← hlaw.2 s, ← coins_shift st.pos (Reader.measurableSet_Out hlaw.1 s)]
  refine measure_mono fun ω hω => ?_
  obtain ⟨n, hn⟩ := hω
  obtain ⟨Y, c, rY, -, -, hD, -⟩ := sampler_run (p := p) G ord hw hL hU5 hpre hn
  exact ⟨Y, c, rY, hD⟩

end Machine

end

end ExactMinCut.Section06.ScaleProg

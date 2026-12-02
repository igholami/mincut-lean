import Mathlib
import ExactMinCut.Section05.SharedStream
import ExactMinCut.Section04.Lemma_4_3
import ExactMinCut.Section09.SlotDrift
import ExactMinCut.Probability.PoissonSummation

/-!
# Sampling the slot counts from fair bits (Lemma 4.3 and Lemma 8.2, bit-stream semantics)

Paper reference: §4.2, Lemma 4.3 (ratio-Poisson sampling) and §8.1, Lemma 8.2 (independent Poisson
counts), as used by the slot process of §9.

**Readers.** A *reader* `r : Reader α` maps a fair-bit stream `ω` to `some (a, n)` (output `a`
after reading exactly the bits `ω 0, …, ω (n-1)`) or to `none` (it never stops). It is
*stop-determined* (`Det`) when its output and length depend only on the bits it reads. A reader
`HasLaw μ` when it is stop-determined and outputs `a` with probability exactly `μ a`, for a PMF
`μ` (so it stops almost surely).

* `hasLaw_bind`: running `r`, then `g a` on the rest of the stream, has law `μ.bind ν` (strong Markov
  property at the stopping position of `r`: the event `{r stops at n with a}` depends on the bits
  below `n`, the continuation on the bits from `n` on, `lintegral_indicator_indep`, `map_shift`).
* `hasLaw_untilSome`: repeating a round with law `μ : PMF (Option α)` until it returns `some a`
  has law `(1 - μ none)⁻¹ μ (some a)` (rejection sampling).

**The sampler of Lemma 4.3.**
* `coinR x D`: the exact ratio coin of Lemma 4.1 (stop at the first bit differing from the binary
  digits of `x/D`); law `Bernoulli(x/D)`.
* `geomR`: heads before the first tail; law `2^{-k-1}`.
* `accR k`: accept the proposal `k` with probability `2^{k-1}/k!`. **Implementation choice:** the
  paper computes this rational coin with exact multiword integers; here it is the conjunction of the
  word-sized ratio coins `2/j`, `j = 2, …, k` (and the coin `1/2` for `k = 0`), whose success
  probability is the same product `2^{k-1}/k!`.
* `pois1R`: rejection sampling of the proposal; **law `Po(1)`** (`hasLaw_pois1R`).
* `countR j x D`: number of successes of `j` coins `x/D`; law binomial.
* `ratioPoisR y d`: `u = ⌊y/d⌋` mean-one counts plus a mean-one count thinned with `x/d`, where
  `y = u d + x`; **law `Po(y/d)`** (`hasLaw_ratioPoisR`).

**The slot loop.** `slotsR yd L` samples the `L` slot counts in order, slot `k` with mean
`y_k / d_k` (the masses may depend on the earlier counts). `hasLaw_slotsR`: its output has law
`hist (fun h => poisPMF (y_h / d_h)) L`; in particular, for a schedule whose slot means are given as
ratios, it is **exactly the slot law `hist (slotLawS S) L`** (`slots_slotLawS`).

**Expected bits.** `EBits r` is the expected number of fair bits read.
* `EBits_bind`: `EBits (bind r g) = EBits r + ∑ₐ μ a · EBits (g a)` (exact, strong Markov).
* `EBits_untilSome`: a rejection loop reads at most `EBits round / (1 - μ none)` bits.
* `EBits_coinR = 2` (Lemma 4.1), `EBits_pois1R ≤ 9` (`6 · 4/e`),
  `EBits_ratioPoisR ≤ 9 y/d + 11` (**`O(1 + y/d)`**, Lemma 4.3),
  `EBits_slotsR ≤ ∑_{k<L} (9 y_k/d_k + 11)` (**`O(L + ∑ means)`**).

**Not covered here.** This file gives the bit-stream semantics (what is read and returned, its law
and its expected number of fair bits), not a program of the machine model: the refinement of these
readers by `Stmt` programs, and the per-operation cost (each bit read is accompanied by a constant
number of operations, plus the real-register subtractions of the unit loop) are not formalized.
-/

namespace ExactMinCut.Section09.CountSampler

open MeasureTheory ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section05
  ExactMinCut.Probability
open scoped ENNReal NNReal

noncomputable section

/-- A bit reader: from a stream, an output and the number of bits read, or `none`. -/
def Reader (α : Type) : Type := (ℕ → Bool) → Option (α × ℕ)

namespace Reader

variable {α β γ : Type}

/-- Stop-determined: the output and length depend only on the bits read. -/
def Det (r : Reader α) : Prop :=
  ∀ ω ω' a n, r ω = some (a, n) → (∀ i < n, ω i = ω' i) → r ω' = some (a, n)

/-- Output `a` without reading. -/
def pure (a : α) : Reader α := fun _ => some (a, 0)

/-- Sequencing: run `r`, then `g a` on the rest of the stream. -/
def bind (r : Reader α) (g : α → Reader β) : Reader β := fun ω =>
  match r ω with
  | none => none
  | some (a, n) =>
    match g a (shift n ω) with
    | none => none
    | some (b, m) => some (b, n + m)

/-- The event "`r` stops after `n` bits with output `a`". -/
def OutN (r : Reader α) (a : α) (n : ℕ) : Set (ℕ → Bool) := {ω | r ω = some (a, n)}

/-- The event "`r` stops with output `a`". -/
def Out (r : Reader α) (a : α) : Set (ℕ → Bool) := {ω | ∃ n, r ω = some (a, n)}

/-- `r` has law `μ`. -/
def HasLaw (r : Reader α) (μ : PMF α) : Prop := r.Det ∧ ∀ a, coins (r.Out a) = μ a

lemma Out_eq_iUnion (r : Reader α) (a : α) : r.Out a = ⋃ n, r.OutN a n := by
  ext ω; simp [Out, OutN]

lemma bind_eq_some {r : Reader α} {g : α → Reader β} {ω : ℕ → Bool} {b : β} {k : ℕ} :
    bind r g ω = some (b, k) ↔
      ∃ a n m, r ω = some (a, n) ∧ g a (shift n ω) = some (b, m) ∧ k = n + m := by
  constructor
  · intro h
    rcases h1 : r ω with _ | ⟨a, n⟩
    · simp [bind, h1] at h
    · rcases h2 : g a (shift n ω) with _ | ⟨b', m⟩
      · simp [bind, h1, h2] at h
      · simp only [bind, h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨a, n, m, rfl, h2, rfl⟩
  · rintro ⟨a, n, m, h1, h2, rfl⟩
    simp [bind, h1, h2]

lemma det_pure (a : α) : (pure a).Det := by
  intro ω ω' b n h _; exact h

lemma det_bind {r : Reader α} {g : α → Reader β} (hr : r.Det) (hg : ∀ a, (g a).Det) :
    (bind r g).Det := by
  intro ω ω' b k h hag
  obtain ⟨a, n, m, h1, h2, rfl⟩ := bind_eq_some.1 h
  have h1' := hr ω ω' a n h1 (fun i hi => hag i (by omega))
  have h2' := hg a _ (shift n ω') b m h2 (fun i hi => by
    simp only [shift]; exact hag _ (by omega))
  exact bind_eq_some.2 ⟨a, n, m, h1', h2', rfl⟩

lemma measurableSet_OutN {r : Reader α} (hr : r.Det) (a : α) (n : ℕ) :
    MeasurableSet (r.OutN a n) :=
  measurableSet_of_dep n fun ω ω' hag h => hr ω ω' a n h hag

lemma measurableSet_Out {r : Reader α} (hr : r.Det) (a : α) : MeasurableSet (r.Out a) := by
  rw [Out_eq_iUnion]; exact MeasurableSet.iUnion fun n => measurableSet_OutN hr a n

lemma OutN_disjoint (r : Reader α) (a : α) : Pairwise (Function.onFun Disjoint (r.OutN a)) := by
  intro n n' hnn
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  simp only [OutN, Set.mem_ofPred_eq] at h1 h2
  rw [h1] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact hnn h2.2

lemma coins_Out (r : Reader α) (hr : r.Det) (a : α) :
    coins (r.Out a) = ∑' n, coins (r.OutN a n) := by
  rw [Out_eq_iUnion, measure_iUnion (OutN_disjoint r a) (measurableSet_OutN hr a)]

/-- **Strong Markov step.** The stopping event of `r` and the continuation are independent. -/
lemma coins_OutN_inter_shift {r : Reader α} (hr : r.Det) (a : α) (n : ℕ)
    {F : Set (ℕ → Bool)} (hF : MeasurableSet F) :
    coins (r.OutN a n ∩ shift n ⁻¹' F) = coins (r.OutN a n) * coins F := by
  have hC := measurableSet_OutN hr a n
  have hsF : MeasurableSet (shift n ⁻¹' F) := measurable_shift n hF
  have key := lintegral_indicator_indep n hC
    (fun ω ω' hag => ⟨fun h => hr ω ω' a n h hag,
      fun h => hr ω' ω a n h (fun i hi => (hag i hi).symm)⟩)
    (g := (shift n ⁻¹' F).indicator 1) (measurable_one.indicator hsF)
    (fun ω ω' hag => by
      have : shift n ω = shift n ω' := funext fun k => hag (n + k) (by omega)
      by_cases h : shift n ω ∈ F
      · rw [Set.indicator_of_mem (show ω ∈ shift n ⁻¹' F from h),
          Set.indicator_of_mem (show ω' ∈ shift n ⁻¹' F by rw [Set.mem_preimage, ← this]; exact h)]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ shift n ⁻¹' F from h),
          Set.indicator_of_notMem (show ω' ∉ shift n ⁻¹' F by rw [Set.mem_preimage, ← this]; exact h)])
  rw [Set.indicator_indicator, lintegral_indicator_one (hC.inter hsF),
    lintegral_indicator_one hsF, coins_shift n hF] at key
  exact key

lemma Out_bind (r : Reader α) (g : α → Reader β) (b : β) :
    (bind r g).Out b = ⋃ p : α × ℕ, r.OutN p.1 p.2 ∩ shift p.2 ⁻¹' (g p.1).Out b := by
  ext ω
  simp only [Out, OutN, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
    Prod.exists]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨a, n, m, h1, h2, rfl⟩ := bind_eq_some.1 hk
    exact ⟨a, n, h1, m, h2⟩
  · rintro ⟨a, n, h1, m, h2⟩
    exact ⟨n + m, bind_eq_some.2 ⟨a, n, m, h1, h2, rfl⟩⟩

/-- **Law of a sequential composition.** -/
theorem hasLaw_bind [Countable α] {r : Reader α} {g : α → Reader β} {μ : PMF α}
    {ν : α → PMF β} (hr : r.HasLaw μ) (hg : ∀ a, (g a).HasLaw (ν a)) :
    (bind r g).HasLaw (μ.bind ν) := by
  refine ⟨det_bind hr.1 fun a => (hg a).1, fun b => ?_⟩
  rw [Out_bind, measure_iUnion]
  · simp_rw [coins_OutN_inter_shift hr.1 _ _ (measurableSet_Out (hg _).1 b), (hg _).2 b]
    rw [ENNReal.tsum_prod (f := fun a n => coins (r.OutN a n) * ν a b), PMF.bind_apply]
    refine tsum_congr fun a => ?_
    rw [ENNReal.tsum_mul_right, ← coins_Out r hr.1 a, hr.2 a]
  · rintro ⟨a, n⟩ ⟨a', n'⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    simp only [OutN, Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2
    exact hne (Prod.ext h2.1 h2.2)
  · exact fun p => (measurableSet_OutN hr.1 _ _).inter
      (measurable_shift _ (measurableSet_Out (hg _).1 b))

lemma hasLaw_pure (a : α) : (pure a).HasLaw (PMF.pure a) := by
  refine ⟨det_pure a, fun b => ?_⟩
  by_cases hb : b = a
  · subst hb
    have : (pure b).Out b = Set.univ := by ext ω; simp [Out, pure]
    rw [this, measure_univ]; simp
  · have : (pure a).Out b = ∅ := by
      ext ω; simp [Out, pure, Ne.symm hb]
    rw [this, measure_empty]; simp [hb]

/-- Apply a function to the output. -/
def map (f : α → β) (r : Reader α) : Reader β := bind r fun a => pure (f a)

theorem hasLaw_map [Countable α] (f : α → β) {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ) :
    (map f r).HasLaw (μ.map f) := by
  have h := hasLaw_bind hr (fun a => hasLaw_pure (f a))
  rw [show (fun a => PMF.pure (f a)) = PMF.pure ∘ f from rfl, PMF.bind_pure_comp] at h
  exact h

lemma HasLaw.congr {r : Reader α} {μ ν : PMF α} (hr : r.HasLaw μ) (h : μ = ν) : r.HasLaw ν :=
  h ▸ hr

/-! ### Rejection loops -/

lemma tsum_option (f : Option α → ℝ≥0∞) : ∑' o, f o = f none + ∑' a, f (some a) := by
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  have h := (Option.some_injective α).tsum_eq (f := fun o => if o = none then 0 else f o) (by
    intro o ho
    cases o with
    | none => simp at ho
    | some a => exact ⟨a, rfl⟩)
  convert h.symm using 1
  all_goals refine tsum_congr fun c => ?_
  all_goals split_ifs <;> simp_all

/-- Continue after one round: stop on `some`, else run `k`. -/
def cont (k : Reader (Option α)) : Option α → Reader (Option α)
  | some a => pure (some a)
  | none => k

/-- The matching continuation of laws. -/
def contPMF (ν : PMF (Option α)) : Option α → PMF (Option α)
  | some a => PMF.pure (some a)
  | none => ν

/-- At most `t + 1` rounds: the first `some`, or `none` if all of them fail. -/
def tryN (r : Reader (Option α)) : ℕ → Reader (Option α)
  | 0 => r
  | t + 1 => bind r (cont (tryN r t))

lemma det_cont {k : Reader (Option α)} (hk : k.Det) : ∀ o, (cont k o).Det
  | some _ => det_pure _
  | none => hk

lemma det_tryN {r : Reader (Option α)} (hr : r.Det) : ∀ t, (tryN r t).Det
  | 0 => hr
  | t + 1 => det_bind hr (det_cont (det_tryN hr t))

lemma tryN_succ_of {r : Reader (Option α)} :
    ∀ t (ω : ℕ → Bool) (a : α) (n : ℕ), tryN r t ω = some (some a, n) →
      tryN r (t + 1) ω = some (some a, n)
  | 0, ω, a, n, h => bind_eq_some.2 ⟨some a, n, 0, h, rfl, rfl⟩
  | t + 1, ω, a, n, h => by
    obtain ⟨o, n1, m, h1, h2, rfl⟩ := bind_eq_some.1 h
    refine bind_eq_some.2 ⟨o, n1, m, h1, ?_, rfl⟩
    cases o with
    | some a' => exact h2
    | none => exact tryN_succ_of t _ a m h2

lemma tryN_mono_of {r : Reader (Option α)} {t t' : ℕ} (htt : t ≤ t') {ω : ℕ → Bool} {a : α}
    {n : ℕ} (h : tryN r t ω = some (some a, n)) : tryN r t' ω = some (some a, n) := by
  induction htt with
  | refl => exact h
  | step _ ih => exact tryN_succ_of _ _ _ _ ih

open Classical in
/-- Repeat the round until it returns `some`. -/
def untilSome (r : Reader (Option α)) : Reader α := fun ω =>
  if h : ∃ t, ∃ p : α × ℕ, tryN r t ω = some (some p.1, p.2) then
    some (Classical.choose (Classical.choose_spec h))
  else none

lemma untilSome_eq_some {r : Reader (Option α)} {ω : ℕ → Bool} {p : α × ℕ} :
    untilSome r ω = some p ↔ ∃ t, tryN r t ω = some (some p.1, p.2) := by
  constructor
  · intro h
    unfold untilSome at h
    split at h
    · rename_i hex
      simp only [Option.some.injEq] at h
      exact ⟨_, h ▸ Classical.choose_spec (Classical.choose_spec hex)⟩
    · simp at h
  · rintro ⟨t, ht⟩
    have hex : ∃ t, ∃ p : α × ℕ, tryN r t ω = some (some p.1, p.2) := ⟨t, p, ht⟩
    unfold untilSome
    simp only [hex, ↓reduceDIte]
    have h0 := Classical.choose_spec (Classical.choose_spec hex)
    set t0 := Classical.choose hex
    set p0 := Classical.choose (Classical.choose_spec hex)
    have e1 := tryN_mono_of (le_max_left t t0) ht
    have e2 := tryN_mono_of (le_max_right t t0) h0
    rw [e1] at e2
    simp only [Option.some.injEq, Prod.mk.injEq] at e2
    exact congrArg some (Prod.ext e2.1.symm e2.2.symm)

lemma det_untilSome {r : Reader (Option α)} (hr : r.Det) : (untilSome r).Det := by
  intro ω ω' a n h hag
  obtain ⟨t, ht⟩ := untilSome_eq_some.1 h
  exact untilSome_eq_some.2 ⟨t, det_tryN hr t ω ω' _ _ ht hag⟩

/-- The law of `tryN r t`. -/
def tryLaw (μ : PMF (Option α)) : ℕ → PMF (Option α)
  | 0 => μ
  | t + 1 => μ.bind (contPMF (tryLaw μ t))

lemma hasLaw_cont {k : Reader (Option α)} {ν : PMF (Option α)} (hk : k.HasLaw ν) :
    ∀ o, (cont k o).HasLaw (contPMF ν o)
  | some _ => hasLaw_pure _
  | none => hk

lemma hasLaw_tryN [Countable α] {r : Reader (Option α)} {μ : PMF (Option α)} (hr : r.HasLaw μ) :
    ∀ t, (tryN r t).HasLaw (tryLaw μ t)
  | 0 => hr
  | t + 1 => hasLaw_bind hr (hasLaw_cont (hasLaw_tryN hr t))

lemma tryLaw_some (μ : PMF (Option α)) (a : α) :
    ∀ t, tryLaw μ t (some a) = ∑ i ∈ Finset.range (t + 1), μ none ^ i * μ (some a)
  | 0 => by simp [tryLaw]
  | t + 1 => by
    rw [tryLaw, PMF.bind_apply, tsum_option, Finset.sum_range_succ']
    have hrest : ∑' a', μ (some a') * contPMF (tryLaw μ t) (some a') (some a) = μ (some a) := by
      rw [tsum_eq_single a]
      · simp [contPMF]
      · intro a' ha'; simp [contPMF, Ne.symm ha']
    rw [hrest, contPMF, tryLaw_some μ a t, Finset.mul_sum]
    simp only [pow_zero, one_mul, pow_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **Rejection sampling.** If a round has law `μ`, repeating it until it returns `some a` outputs
`a` with probability `∑ᵢ μ(none)^i μ(some a) = (1 - μ none)⁻¹ μ(some a)`. -/
theorem hasLaw_untilSome [Countable α] {r : Reader (Option α)} {μ : PMF (Option α)}
    (hr : r.HasLaw μ) (ν : PMF α) (hν : ∀ a, ν a = (1 - μ none)⁻¹ * μ (some a)) :
    (untilSome r).HasLaw ν := by
  refine ⟨det_untilSome hr.1, fun a => ?_⟩
  have hU : (untilSome r).Out a = ⋃ t, (tryN r t).Out (some a) := by
    ext ω
    simp only [Out, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨t, ht⟩ := untilSome_eq_some.1 hn
      exact ⟨t, n, ht⟩
    · rintro ⟨t, n, ht⟩
      exact ⟨n, untilSome_eq_some.2 ⟨t, ht⟩⟩
  have hmono : Monotone fun t => (tryN r t).Out (some a) := by
    intro t t' htt ω hω
    obtain ⟨n, hn⟩ := hω
    exact ⟨n, tryN_mono_of htt hn⟩
  rw [hU, hmono.measure_iUnion]
  simp_rw [(hasLaw_tryN hr _).2, tryLaw_some]
  rw [hν, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right,
    ENNReal.tsum_eq_iSup_nat' (N := fun t => t + 1) (Filter.tendsto_add_atTop_nat 1)]

end Reader

open Reader

/-! ### Bernoulli laws and the ratio coin -/

/-- The Bernoulli law with success probability `min p 1`. -/
def bern (p : ℝ≥0∞) : PMF Bool :=
  PMF.ofFintype (fun b => if b then min p 1 else 1 - min p 1) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (min_le_right _ _))

lemma bern_true {p : ℝ≥0∞} (hp : p ≤ 1) : bern p true = p := by
  simp [bern, min_eq_left hp]

lemma bern_false {p : ℝ≥0∞} (hp : p ≤ 1) : bern p false = 1 - p := by
  simp [bern, min_eq_left hp]

/-- Two laws on `Bool` agree if they agree at `true`. -/
lemma pmf_bool_ext {μ ν : PMF Bool} (h : μ true = ν true) : μ = ν := by
  have hμ : μ false + μ true = 1 := by
    have := μ.tsum_coe; rwa [tsum_fintype, Fintype.sum_bool, add_comm] at this
  have hν : ν false + ν true = 1 := by
    have := ν.tsum_coe; rwa [tsum_fintype, Fintype.sum_bool, add_comm] at this
  have hf : μ false = ν false := by
    rw [← hν, h] at hμ
    exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top (ν.coe_le_one true))).1 hμ
  ext b; cases b
  · exact hf
  · exact h

open Classical in
/-- The exact ratio coin of Lemma 4.1: compare the fair bits with the binary digits of `x/D` and
stop at the first difference, returning that digit. -/
def coinR (x D : ℝ) : Reader Bool := fun ω =>
  if h : ∃ N, ω N ≠ ratioDigit x D N then some (ratioDigit x D (Nat.find h), Nat.find h + 1)
  else none

lemma coinR_eq_some {x D : ℝ} {ω : ℕ → Bool} {b : Bool} {n : ℕ} :
    coinR x D ω = some (b, n) ↔
      ∃ N, n = N + 1 ∧ b = ratioDigit x D N ∧ ω N ≠ ratioDigit x D N ∧
        ∀ j < N, ω j = ratioDigit x D j := by
  classical
  constructor
  · intro h
    unfold coinR at h
    split at h
    · rename_i hex
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨Nat.find hex, h.2.symm, h.1.symm, Nat.find_spec hex, fun j hj => ?_⟩
      by_contra hne
      exact Nat.find_min hex hj hne
    · simp at h
  · rintro ⟨N, rfl, rfl, hN, hlt⟩
    have hex : ∃ N, ω N ≠ ratioDigit x D N := ⟨N, hN⟩
    have hfind : Nat.find hex = N := by
      rw [Nat.find_eq_iff]
      exact ⟨hN, fun j hj hne => hne (hlt j hj)⟩
    unfold coinR
    simp only [hex, ↓reduceDIte, hfind]

lemma det_coinR (x D : ℝ) : (coinR x D).Det := by
  intro ω ω' b n h hag
  obtain ⟨N, rfl, rfl, hN, hlt⟩ := coinR_eq_some.1 h
  refine coinR_eq_some.2 ⟨N, rfl, rfl, ?_, fun j hj => ?_⟩
  · rw [← hag N (by omega)]; exact hN
  · rw [← hag j (by omega)]; exact hlt j hj

lemma coinR_Out_true (x D : ℝ) : (coinR x D).Out true = ratioCoinTrue x D 0 := by
  ext ω
  simp only [Out, Set.mem_ofPred_eq, ratioCoinTrue, stopTrueAt, Set.mem_iUnion, zero_add]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨N, rfl, hb, hN, hlt⟩ := coinR_eq_some.1 hn
    refine ⟨N, hlt, ?_, hb.symm⟩
    rw [← hb] at hN; simpa using hN
  · rintro ⟨N, hlt, hN, hd⟩
    exact ⟨N + 1, coinR_eq_some.2 ⟨N, rfl, hd.symm, by rw [hN, hd]; simp, hlt⟩⟩

lemma coinR_Out_union (x D : ℝ) :
    (coinR x D).Out true ∪ (coinR x D).Out false = (⋂ k, prefixMatch x D 0 k)ᶜ := by
  ext ω
  simp only [Set.mem_union, Out, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter,
    prefixMatch, zero_add, not_forall]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩) <;>
    · obtain ⟨N, -, -, hN, -⟩ := coinR_eq_some.1 hn
      exact ⟨N + 1, N, by omega, hN⟩
  · rintro ⟨k, j, -, hj⟩
    classical
    have hex : ∃ N, ω N ≠ ratioDigit x D N := ⟨j, hj⟩
    have hs : coinR x D ω = some (ratioDigit x D (Nat.find hex), Nat.find hex + 1) :=
      coinR_eq_some.2 ⟨Nat.find hex, rfl, rfl, Nat.find_spec hex,
        fun i hi => by by_contra hne; exact Nat.find_min hex hi hne⟩
    cases hd : ratioDigit x D (Nat.find hex)
    · exact Or.inr ⟨_, hd ▸ hs⟩
    · exact Or.inl ⟨_, hd ▸ hs⟩

/-- **Lemma 4.1 as a reader:** the ratio coin has law `Bernoulli(x/D)`. -/
theorem hasLaw_coinR {x D : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    (coinR x D).HasLaw (bern (ENNReal.ofReal (x / D))) := by
  have hp : ENNReal.ofReal (x / D) ≤ 1 :=
    ENNReal.ofReal_le_one.2 ((div_le_one hD).2 hxD)
  have htrue : coins ((coinR x D).Out true) = ENNReal.ofReal (x / D) := by
    rw [coinR_Out_true, lemma_4_1_law hD hx0 hxD 0]
  refine ⟨det_coinR x D, fun b => ?_⟩
  cases b
  · rw [bern_false hp, ← htrue]
    have hdisj : Disjoint ((coinR x D).Out true) ((coinR x D).Out false) := by
      rw [Set.disjoint_left]
      rintro ω ⟨n, hn⟩ ⟨n', hn'⟩
      rw [hn] at hn'; simp at hn'
    have hU := measure_union (μ := coins) hdisj (measurableSet_Out (det_coinR x D) false)
    rw [coinR_Out_union, measure_compl (MeasurableSet.iInter fun k => measurableSet_prefixMatch 0 k)
      (measure_ne_top _ _), lemma_4_1_terminates, measure_univ, tsub_zero] at hU
    rw [hU, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  · rw [bern_true hp, htrue]

/-! ### Conjunctions of coins and the acceptance coin -/

/-- Run coins `x/D` from a list until one fails; succeed iff all succeed. -/
def allR : List (ℝ × ℝ) → Reader Bool
  | [] => pure true
  | (x, D) :: l => bind (coinR x D) fun b => if b then allR l else pure false

/-- The product of the ratios. -/
def ratioProd (l : List (ℝ × ℝ)) : ℝ := (l.map fun p => p.1 / p.2).prod

/-- A list of valid coin parameters. -/
def ValidCoins (l : List (ℝ × ℝ)) : Prop := ∀ p ∈ l, 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2

lemma ratioProd_bounds : ∀ l : List (ℝ × ℝ), ValidCoins l → 0 ≤ ratioProd l ∧ ratioProd l ≤ 1
  | [], _ => by simp [ratioProd]
  | (x, D) :: l, h => by
    have hxD := h (x, D) (by simp)
    have ih := ratioProd_bounds l (fun p hp => h p (by simp [hp]))
    have h1 : 0 ≤ x / D := div_nonneg hxD.2.1 hxD.1.le
    have h2 : x / D ≤ 1 := (div_le_one hxD.1).2 hxD.2.2
    simp only [ratioProd, List.map_cons, List.prod_cons] at ih ⊢
    refine ⟨mul_nonneg h1 ih.1, ?_⟩
    calc x / D * (List.map (fun p => p.1 / p.2) l).prod ≤ 1 * 1 := mul_le_mul h2 ih.2 ih.1 zero_le_one
      _ = 1 := one_mul 1

/-- The conjunction of independent coins succeeds with the product probability. -/
theorem hasLaw_allR : ∀ l : List (ℝ × ℝ), ValidCoins l →
    (allR l).HasLaw (bern (ENNReal.ofReal (ratioProd l)))
  | [], _ => by
    refine (hasLaw_pure true).congr (pmf_bool_ext ?_)
    simp [ratioProd, bern_true]
  | (x, D) :: l, h => by
    have hxD := h (x, D) (by simp)
    have hl : ValidCoins l := fun p hp => h p (by simp [hp])
    have hc := hasLaw_coinR hxD.1 hxD.2.1 hxD.2.2
    have hrest := hasLaw_allR l hl
    have hb := hasLaw_bind (g := fun b => if b then allR l else pure false)
      (ν := fun b => if b then bern (ENNReal.ofReal (ratioProd l)) else PMF.pure false) hc
      (fun b => by cases b <;> simp [hrest, hasLaw_pure])
    refine hb.congr (pmf_bool_ext ?_)
    have hp : ENNReal.ofReal (x / D) ≤ 1 := ENNReal.ofReal_le_one.2 ((div_le_one hxD.1).2 hxD.2.2)
    have hq := ratioProd_bounds l hl
    have hpq : ENNReal.ofReal (ratioProd ((x, D) :: l)) ≤ 1 :=
      ENNReal.ofReal_le_one.2 (ratioProd_bounds _ h).2
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, bern_true hpq]
    simp only [↓reduceIte, PMF.pure_apply, Bool.false_eq_true, Bool.true_eq_false, mul_zero,
      add_zero]
    rw [bern_true hp, bern_true (ENNReal.ofReal_le_one.2 hq.2)]
    simp only [ratioProd, List.map_cons, List.prod_cons]
    rw [ENNReal.ofReal_mul (div_nonneg hxD.2.1 hxD.1.le)]

/-! ### Geometric proposals -/

open Classical in
/-- Heads before the first tail. -/
def geomR : Reader ℕ := fun ω =>
  if h : ∃ i, ω i = false then some (Nat.find h, Nat.find h + 1) else none

lemma geomR_eq_some {ω : ℕ → Bool} {k n : ℕ} :
    geomR ω = some (k, n) ↔ n = k + 1 ∧ ω k = false ∧ ∀ j < k, ω j = true := by
  classical
  constructor
  · intro h
    unfold geomR at h
    split at h
    · rename_i hex
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, Nat.find_spec hex, fun j hj => by
        have := Nat.find_min hex hj; simpa using this⟩
    · simp at h
  · rintro ⟨rfl, hk, hlt⟩
    have hex : ∃ i, ω i = false := ⟨k, hk⟩
    have hfind : Nat.find hex = k := by
      rw [Nat.find_eq_iff]
      exact ⟨hk, fun j hj hne => by rw [hlt j hj] at hne; simp at hne⟩
    unfold geomR
    simp only [hex, ↓reduceDIte, hfind]

lemma det_geomR : geomR.Det := by
  intro ω ω' k n h hag
  obtain ⟨rfl, hk, hlt⟩ := geomR_eq_some.1 h
  refine geomR_eq_some.2 ⟨rfl, ?_, fun j hj => ?_⟩
  · rw [← hag k (by omega)]; exact hk
  · rw [← hag j (by omega)]; exact hlt j hj

lemma geom_hasSum : HasSum (fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ (k + 1)) 1 := by
  refine ENNReal.summable.hasSum_iff.2 ?_
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The geometric law `2^{-k-1}`. -/
def geomPMF : PMF ℕ := ⟨fun k => (2⁻¹ : ℝ≥0∞) ^ (k + 1), geom_hasSum⟩

lemma geomPMF_apply (k : ℕ) : geomPMF k = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := rfl

theorem hasLaw_geomR : geomR.HasLaw geomPMF := by
  refine ⟨det_geomR, fun k => ?_⟩
  have hset : geomR.Out k = {ω | ∀ i < k + 1, ω (0 + i) = decide (i ≠ k)} := by
    ext ω
    simp only [Out, Set.mem_ofPred_eq, zero_add]
    constructor
    · rintro ⟨n, hn⟩ i hi
      obtain ⟨-, hk, hlt⟩ := geomR_eq_some.1 hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · simp [hlt i h, Nat.ne_of_lt h]
      · simp [hk]
    · intro h
      refine ⟨k + 1, geomR_eq_some.2 ⟨rfl, by simpa using h k (by omega), fun j hj => ?_⟩⟩
      simpa [Nat.ne_of_lt hj] using h j (by omega)
  rw [hset, coins_prefix_cylinder 0 (k + 1) (fun i => decide (i ≠ k)), geomPMF_apply]

/-! ### The mean-one Poisson sampler -/

/-- The coins of the acceptance test for the proposal `k`: `1/2` for `k = 0`, and `2/j` for
`j = 2, …, k` otherwise. Their product is `2^{k-1}/k!`. -/
def accList (k : ℕ) : List (ℝ × ℝ) :=
  if k = 0 then [(1, 2)] else (List.range (k - 1)).map fun i : ℕ => ((2 : ℝ), (i : ℝ) + 2)

lemma valid_accList (k : ℕ) : ValidCoins (accList k) := by
  intro p hp
  unfold accList at hp
  split_ifs at hp
  · simp at hp; subst hp; norm_num
  · simp only [List.mem_map] at hp
    obtain ⟨i, -, rfl⟩ := hp
    refine ⟨by positivity, by norm_num, ?_⟩
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only; linarith

lemma ratioProd_range (m : ℕ) :
    ratioProd ((List.range m).map fun i : ℕ => ((2 : ℝ), (i : ℝ) + 2)) = accept (m + 1) := by
  induction m with
  | zero => simp [ratioProd, accept]
  | succ m ih =>
    rw [List.range_succ, List.map_append, ratioProd, List.map_append, List.prod_append, ← ratioProd,
      ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, accept]
    rw [Nat.factorial_succ (m + 1)]
    push_cast
    have h1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma ratioProd_accList (k : ℕ) : ratioProd (accList k) = accept k := by
  unfold accList
  split_ifs with hk
  · subst hk; simp [ratioProd, accept]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simpa using ratioProd_range m

/-- One round: propose `k`, accept with probability `2^{k-1}/k!`. -/
def roundR : Reader (Option ℕ) :=
  bind geomR fun k => map (fun b => if b then some k else none) (allR (accList k))

/-- The law of one round. -/
def roundPMF : PMF (Option ℕ) :=
  geomPMF.bind fun k => (bern (ENNReal.ofReal (accept k))).map fun b => if b then some k else none

theorem hasLaw_roundR : roundR.HasLaw roundPMF := by
  refine hasLaw_bind hasLaw_geomR fun k => ?_
  have h := hasLaw_map (fun b => if b then some k else none) (hasLaw_allR _ (valid_accList k))
  rwa [ratioProd_accList] at h

lemma roundPMF_some (k : ℕ) : roundPMF (some k) = ENNReal.ofReal (proposal k * accept k) := by
  have hacc : ENNReal.ofReal (accept k) ≤ 1 := ENNReal.ofReal_le_one.2 (accept_le_one k)
  rw [roundPMF, PMF.bind_apply, tsum_eq_single k]
  · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, reduceCtorEq, add_zero]
    rw [bern_true hacc, geomPMF_apply, ENNReal.ofReal_mul (by unfold proposal; positivity),
      proposal, ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  · intro k' hk'
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [Ne.symm hk']

lemma one_sub_roundPMF_none : 1 - roundPMF none = ENNReal.ofReal (Real.exp 1 / 4) := by
  have htot := roundPMF.tsum_coe
  rw [tsum_option] at htot
  simp_rw [roundPMF_some] at htot
  have hS : ∑' k, ENNReal.ofReal (proposal k * accept k) = ENNReal.ofReal (Real.exp 1 / 4) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by unfold proposal; positivity)
      (accept_nonneg k)) acceptance_total.summable, acceptance_total.tsum_eq]
  rw [hS] at htot
  rw [← htot, ENNReal.add_sub_cancel_left (PMF.apply_ne_top _ _)]

/-- The mean-one Poisson sampler (rejection sampling of the geometric proposal). -/
def pois1R : Reader ℕ := untilSome roundR

/-- **Lemma 4.3, mean one:** `pois1R` has law `Po(1)`. -/
theorem hasLaw_pois1R : pois1R.HasLaw (poisPMF 1) := by
  refine hasLaw_untilSome hasLaw_roundR _ fun k => ?_
  rw [one_sub_roundPMF_none, roundPMF_some, poisPMF_apply,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    inv_mul_eq_div, meanOne_law]
  simp [pp]

/-! ### Thinning: binomial counts of a Poisson count -/

/-- The number of successes among `j` ratio coins `x/D`. -/
def countR (x D : ℝ) : ℕ → Reader ℕ
  | 0 => pure 0
  | j + 1 => bind (coinR x D) fun b => map (fun c => c + if b then 1 else 0) (countR x D j)

/-- The matching binomial law. -/
def binPMF (p : ℝ≥0∞) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | j + 1 => (bern p).bind fun b => (binPMF p j).map fun c => c + if b then 1 else 0

theorem hasLaw_countR {x D : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    ∀ j, (countR x D j).HasLaw (binPMF (ENNReal.ofReal (x / D)) j)
  | 0 => hasLaw_pure 0
  | j + 1 => hasLaw_bind (hasLaw_coinR hD hx0 hxD) fun _ =>
      hasLaw_map _ (hasLaw_countR hD hx0 hxD j)

/-- The binomial probabilities. -/
def binR (r : ℝ) (j i : ℕ) : ℝ := (j.choose i : ℝ) * r ^ i * (1 - r) ^ (j - i)

lemma binR_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (j i : ℕ) : 0 ≤ binR r j i := by
  unfold binR
  have : 0 ≤ 1 - r := by linarith
  positivity

lemma binR_succ_zero (r : ℝ) (j : ℕ) : binR r (j + 1) 0 = (1 - r) * binR r j 0 := by
  simp [binR, pow_succ]; ring

lemma binR_succ_succ (r : ℝ) (j i : ℕ) :
    binR r (j + 1) (i + 1) = r * binR r j i + (1 - r) * binR r j (i + 1) := by
  unfold binR
  rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
  rcases le_or_gt (i + 1) j with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show i + 1 + t - i = t + 1 by omega, show i + 1 + t - (i + 1) = t by omega]
    push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt h]
    push_cast; ring

lemma map_add_zero (μ : PMF ℕ) : μ.map (fun c => c + if false then 1 else 0) = μ := by
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  exact PMF.map_id μ

lemma map_succ_apply (μ : PMF ℕ) (i : ℕ) :
    (μ.map fun c => c + if true then 1 else 0) i = if i = 0 then 0 else μ (i - 1) := by
  rw [PMF.map_apply]
  simp only [↓reduceIte]
  split_ifs with hi
  · subst hi; simp
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [tsum_eq_single i']
    · simp
    · intro c hc; simp [Ne.symm hc]

lemma binPMF_apply {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∀ j i, binPMF (ENNReal.ofReal r) j i = ENNReal.ofReal (binR r j i)
  | 0, i => by
    cases i <;> simp [binPMF, binR]
  | j + 1, i => by
    have hp : ENNReal.ofReal r ≤ 1 := ENNReal.ofReal_le_one.2 h1
    have hq : 1 - ENNReal.ofReal r = ENNReal.ofReal (1 - r) := by
      rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
    have h1r : 0 ≤ 1 - r := by linarith
    rw [binPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, bern_true hp, bern_false hp, hq,
      map_succ_apply, map_add_zero]
    cases i with
    | zero =>
      simp only [↓reduceIte, mul_zero, zero_add]
      rw [binPMF_apply h0 h1 j 0, ← ENNReal.ofReal_mul h1r, binR_succ_zero]
    | succ i =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [binPMF_apply h0 h1 j i, binPMF_apply h0 h1 j (i + 1), ← ENNReal.ofReal_mul h0,
        ← ENNReal.ofReal_mul h1r, ← ENNReal.ofReal_add (mul_nonneg h0 (binR_nonneg h0 h1 _ _))
          (mul_nonneg h1r (binR_nonneg h0 h1 _ _)), binR_succ_succ]

/-- **Poisson thinning** (law level): `Po(1)` units each kept with probability `r` give `Po(r)`. -/
theorem thinning_pmf {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (poisPMF 1).bind (binPMF (ENNReal.ofReal r)) = poisPMF ⟨r, h0⟩ := by
  ext i
  rw [PMF.bind_apply]
  show _ = ENNReal.ofReal (pp r i)
  have e : ∀ a, (poisPMF 1) a * (binPMF (ENNReal.ofReal r) a) i =
      ENNReal.ofReal (pp ((1 : ℝ≥0) : ℝ) a * binR r a i) := fun a => by
    rw [poisPMF_apply, binPMF_apply h0 h1, ENNReal.ofReal_mul (pp_nonneg (NNReal.coe_nonneg 1) _)]
  rw [tsum_congr e]
  have hterm : ∀ j, 0 ≤ pp ((1 : ℝ≥0) : ℝ) j * binR r j i :=
    fun j => mul_nonneg (pp_nonneg (NNReal.coe_nonneg 1) _) (binR_nonneg h0 h1 _ _)
  have hsum : HasSum (fun j => pp ((1 : ℝ≥0) : ℝ) j * binR r j i) (pp r i) := by
    have hz : ∀ j ∈ Finset.range i, pp ((1 : ℝ≥0) : ℝ) j * binR r j i = 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      simp [binR, Nat.choose_eq_zero_of_lt hj]
    refine (hasSum_nat_add_iff' i).1 ?_
    rw [Finset.sum_eq_zero hz, sub_zero]
    refine (thinning_hasSum r i).congr_fun fun l => ?_
    simp only [pp, binR, NNReal.coe_one, one_pow, mul_one, add_comm l i,
      Nat.add_sub_cancel_left]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm hsum.summable, hsum.tsum_eq]

/-! ### Superposition -/

lemma pp_conv (a b : ℝ) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), pp a s * pp b (n - s) = pp (a + b) n := by
  unfold pp
  rw [add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  have hc : (n.choose s : ℝ) * s.factorial * (n - s).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsn
  rw [← hc, neg_add, Real.exp_add]
  have h1 : (s.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n - s).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (n.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsn).ne'
  field_simp

lemma map_add_apply (μ : PMF ℕ) (s n : ℕ) :
    (μ.map (s + ·)) n = if s ≤ n then μ (n - s) else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · rw [tsum_eq_single (n - s)]
    · split_ifs with h'
      · rfl
      · omega
    · intro t ht
      split_ifs with h'
      · omega
      · rfl
  · refine ENNReal.tsum_eq_zero.2 fun t => ?_
    split_ifs with h'
    · omega
    · rfl

/-- **Superposition:** the sum of independent `Po(a)` and `Po(b)` counts is `Po(a + b)`. -/
theorem conv_pmf (a b : ℝ≥0) :
    (poisPMF a).bind (fun s => (poisPMF b).map (s + ·)) = poisPMF (a + b) := by
  ext n
  rw [PMF.bind_apply]
  simp_rw [map_add_apply]
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · rw [Finset.sum_congr rfl fun s hs => by
        rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)), poisPMF_apply,
          poisPMF_apply, ← ENNReal.ofReal_mul (pp_nonneg a.coe_nonneg _)],
      ← ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg (pp_nonneg a.coe_nonneg _)
        (pp_nonneg b.coe_nonneg _)), pp_conv, poisPMF_apply, NNReal.coe_add]
  · intro s hs
    rw [Finset.mem_range, not_lt] at hs
    rw [ite_eq_right (by omega), mul_zero]

lemma poisPMF_zero : poisPMF 0 = PMF.pure 0 := by
  ext n
  rw [poisPMF_apply, PMF.pure_apply]
  cases n <;> simp [pp]

/-- The sum of `u` mean-one counts. -/
def sumR : ℕ → Reader ℕ
  | 0 => pure 0
  | u + 1 => bind (sumR u) fun s => map (s + ·) pois1R

theorem hasLaw_sumR : ∀ u : ℕ, (sumR u).HasLaw (poisPMF u)
  | 0 => by rw [Nat.cast_zero, poisPMF_zero]; exact hasLaw_pure 0
  | u + 1 => by
    have h := hasLaw_bind (hasLaw_sumR u) fun s => hasLaw_map (s + ·) hasLaw_pois1R
    rwa [conv_pmf, ← Nat.cast_one, ← Nat.cast_add] at h

/-! ### The ratio-Poisson sampler (Lemma 4.3) -/

/-- The whole units of `y/d`. -/
def units (y d : ℝ) : ℕ := ⌊y / d⌋₊

/-- The remainder `y - u d`. -/
def remainder (y d : ℝ) : ℝ := y - units y d * d

lemma remainder_bounds {y d : ℝ} (hy : 0 ≤ y) (hd : 0 < d) :
    0 ≤ remainder y d ∧ remainder y d ≤ d := by
  unfold remainder units
  have h1 := Nat.floor_le (div_nonneg hy hd.le)
  have h2 := Nat.lt_floor_add_one (y / d)
  rw [le_div_iff₀ hd] at h1
  rw [div_lt_iff₀ hd] at h2
  constructor <;> nlinarith

/-- **Lemma 4.3 sampler:** `u = ⌊y/d⌋` mean-one counts, plus one mean-one count whose units are
kept with probability `x/d`, `x = y - u d`. -/
def ratioPoisR (y d : ℝ) : Reader ℕ :=
  bind (sumR (units y d)) fun s => bind pois1R fun j => map (s + ·) (countR (remainder y d) d j)

/-- **Lemma 4.3, exact law:** `ratioPoisR y d` has law `Po(y/d)`. -/
theorem hasLaw_ratioPoisR {y d : ℝ} (hy : 0 ≤ y) (hd : 0 < d) (m : ℝ≥0) (hm : (m : ℝ) = y / d) :
    (ratioPoisR y d).HasLaw (poisPMF m) := by
  obtain ⟨hx0, hxd⟩ := remainder_bounds hy hd
  have hr0 : 0 ≤ remainder y d / d := div_nonneg hx0 hd.le
  have hr1 : remainder y d / d ≤ 1 := (div_le_one hd).2 hxd
  have inner : ∀ s, (bind pois1R fun j => map (s + ·) (countR (remainder y d) d j)).HasLaw
      ((poisPMF ⟨remainder y d / d, hr0⟩).map (s + ·)) := by
    intro s
    have h := hasLaw_bind hasLaw_pois1R fun j =>
      hasLaw_map (s + ·) (hasLaw_countR hd hx0 hxd j)
    rwa [← PMF.map_bind, thinning_pmf hr0 hr1] at h
  have h := hasLaw_bind (hasLaw_sumR (units y d)) inner
  refine (h.congr (conv_pmf _ _)).congr (congrArg poisPMF (NNReal.eq ?_))
  rw [hm]
  show ((units y d : ℝ≥0) : ℝ) + remainder y d / d = y / d
  rw [NNReal.coe_natCast, remainder]
  field_simp
  ring

/-! ### The slot loop -/

/-- Sample `L` slot counts in order; slot `k` (after history `h`) has mean `y h / d h`. -/
def slotsR (y d : List ℕ → ℝ) : ℕ → Reader (List ℕ)
  | 0 => pure []
  | L + 1 => bind (slotsR y d L) fun h => map (fun c => h ++ [c]) (ratioPoisR (y h) (d h))

/-- **The slot counts have the sequential Poisson law.** -/
theorem hasLaw_slotsR {y d : List ℕ → ℝ} (m : List ℕ → ℝ≥0) (hy : ∀ h, 0 ≤ y h)
    (hd : ∀ h, 0 < d h) (hm : ∀ h, (m h : ℝ) = y h / d h) :
    ∀ L, (slotsR y d L).HasLaw (hist (fun h => poisPMF (m h)) L)
  | 0 => hasLaw_pure []
  | L + 1 => hasLaw_bind (hasLaw_slotsR m hy hd hm L) fun h =>
      hasLaw_map _ (hasLaw_ratioPoisR (hy h) (hd h) (m h) (hm h))

/-- **The slot law of a schedule.** If slot `k`'s mean is the ratio `y k / d k` of two registers,
the sampler's `L` counts have exactly the law `hist (slotLawS S) L` used by the §9 analysis. -/
theorem slots_slotLawS {E : Type} [Fintype E] [Nonempty E] (S : Schedule E) {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := E) k) (slotEdge k) : ℝ) = y k / d k) (L : ℕ) :
    (slotsR (fun h => y h.length) (fun h => d h.length) L).HasLaw (hist (slotLawS S) L) :=
  hasLaw_slotsR (fun h => S.mean (slotBatch (E := E) h.length) (slotEdge h.length))
    (fun _ => hy _) (fun _ => hd _) (fun _ => hm _) L

/-! ### Expected number of bits read -/

namespace Reader

variable {α β : Type}

/-- The number of bits read (`⊤` if the reader never stops). -/
def bits (r : Reader α) (ω : ℕ → Bool) : ℝ≥0∞ :=
  match r ω with
  | some p => (p.2 : ℝ≥0∞)
  | none => ⊤

/-- The expected number of fair bits read. -/
def EBits (r : Reader α) : ℝ≥0∞ := ∫⁻ ω, r.bits ω ∂coins

lemma OutN_pairwise (r : Reader α) :
    Pairwise (Function.onFun Disjoint fun p : α × ℕ => r.OutN p.1 p.2) := by
  rintro ⟨a, n⟩ ⟨a', n'⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  simp only [OutN, Set.mem_ofPred_eq] at h1 h2
  rw [h1] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact hne (Prod.ext h2.1 h2.2)

lemma none_eq_compl (r : Reader α) :
    {ω | r ω = none} = (⋃ p : α × ℕ, r.OutN p.1 p.2)ᶜ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, OutN, Prod.exists,
    not_exists]
  constructor
  · intro h a n h'; rw [h] at h'; simp at h'
  · intro h
    cases hω : r ω with
    | none => rfl
    | some p => exact absurd hω (h p.1 p.2)

lemma measurableSet_eq [Countable α] {r : Reader α} (hr : r.Det) :
    ∀ o, MeasurableSet {ω | r ω = o}
  | some (a, n) => measurableSet_OutN hr a n
  | none => by
    rw [none_eq_compl]
    exact (MeasurableSet.iUnion fun p : α × ℕ => measurableSet_OutN hr p.1 p.2).compl

lemma measurable_comp [Countable α] {γ : Type*} [MeasurableSpace γ] {r : Reader α} (hr : r.Det)
    (f : Option (α × ℕ) → γ) : Measurable fun ω => f (r ω) := by
  intro S _
  have : (fun ω => f (r ω)) ⁻¹' S = ⋃ o ∈ {o | f o ∈ S}, {ω | r ω = o} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun o _ => measurableSet_eq hr o

lemma measurable_bits [Countable α] {r : Reader α} (hr : r.Det) : Measurable r.bits :=
  measurable_comp hr fun o => match o with
    | some p => (p.2 : ℝ≥0∞)
    | none => ⊤

/-- A reader with a law stops almost surely. -/
lemma coins_none [Countable α] {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ) :
    coins {ω | r ω = none} = 0 := by
  have hU : coins (⋃ p : α × ℕ, r.OutN p.1 p.2) = 1 := by
    rw [measure_iUnion (OutN_pairwise r) (fun p : α × ℕ => measurableSet_OutN hr.1 p.1 p.2),
      ENNReal.tsum_prod (f := fun a n => coins (r.OutN a n))]
    simp_rw [← coins_Out r hr.1, hr.2]
    exact μ.tsum_coe
  rw [none_eq_compl, measure_compl
    (MeasurableSet.iUnion fun p : α × ℕ => measurableSet_OutN hr.1 p.1 p.2)
    (measure_ne_top _ _), hU, measure_univ, tsub_self]

/-- Integrals split over the stopping events. -/
lemma lintegral_decomp [Countable α] {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ)
    (F : (ℕ → Bool) → ℝ≥0∞) :
    ∫⁻ ω, F ω ∂coins = ∑' p : α × ℕ, ∫⁻ ω in r.OutN p.1 p.2, F ω ∂coins := by
  rw [← lintegral_iUnion (fun p : α × ℕ => measurableSet_OutN hr.1 p.1 p.2) (OutN_pairwise r)]
  have : coins.restrict (⋃ p : α × ℕ, r.OutN p.1 p.2) = coins := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    have hc := coins_none hr
    rw [none_eq_compl] at hc
    exact hc
  rw [this]

lemma setLIntegral_bits {r : Reader α} (hr : r.Det) (a : α) (n : ℕ) :
    ∫⁻ ω in r.OutN a n, r.bits ω ∂coins = n * coins (r.OutN a n) := by
  rw [setLIntegral_congr_fun (measurableSet_OutN hr a n) (g := fun _ => (n : ℝ≥0∞)) (fun ω hω => by
    simp only [OutN, Set.mem_ofPred_eq] at hω
    simp [bits, hω]), setLIntegral_const]

/-- The expected number of bits, as a sum over the stopping events. -/
lemma EBits_eq_tsum [Countable α] {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ) :
    EBits r = ∑' p : α × ℕ, (p.2 : ℝ≥0∞) * coins (r.OutN p.1 p.2) := by
  unfold EBits
  rw [lintegral_decomp hr]
  exact tsum_congr fun p => setLIntegral_bits hr.1 p.1 p.2

lemma lintegral_shift (n : ℕ) {G : (ℕ → Bool) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (shift n ω) ∂coins = ∫⁻ ω, G ω ∂coins := by
  rw [← lintegral_map hG (measurable_shift n), map_shift]

/-- **Expected bits of a sequential composition.** -/
theorem EBits_bind [Countable α] [Countable β] {r : Reader α} {g : α → Reader β} {μ : PMF α}
    (hr : r.HasLaw μ) (hg : ∀ a, (g a).Det) :
    EBits (bind r g) = EBits r + ∑' a, μ a * EBits (g a) := by
  have key : ∀ p : α × ℕ, ∫⁻ ω in r.OutN p.1 p.2, (bind r g).bits ω ∂coins =
      (p.2 : ℝ≥0∞) * coins (r.OutN p.1 p.2) + coins (r.OutN p.1 p.2) * EBits (g p.1) := by
    rintro ⟨a, n⟩
    have hC := measurableSet_OutN hr.1 a n
    have hG : Measurable fun ω => (g a).bits (shift n ω) :=
      (measurable_bits (hg a)).comp (measurable_shift n)
    rw [setLIntegral_congr_fun hC (g := fun ω => (n : ℝ≥0∞) + (g a).bits (shift n ω))
      (fun ω hω => by
        simp only [OutN, Set.mem_ofPred_eq] at hω
        simp only [bits, bind, hω]
        rcases h : g a (shift n ω) with _ | ⟨b, m⟩
        · simp
        · simp)]
    rw [lintegral_add_left measurable_const, setLIntegral_const]
    congr 1
    rw [← lintegral_indicator hC]
    have hind := lintegral_indicator_indep n hC
      (fun ω ω' hag => ⟨fun h => hr.1 ω ω' a n h hag,
        fun h => hr.1 ω' ω a n h (fun i hi => (hag i hi).symm)⟩) hG
      (fun ω ω' hag => by
        have : shift n ω = shift n ω' := funext fun k => hag (n + k) (by omega)
        simp only [this])
    rw [hind, lintegral_shift n (measurable_bits (hg a))]
    rfl
  unfold EBits
  rw [lintegral_decomp hr, lintegral_decomp hr]
  simp_rw [key, setLIntegral_bits hr.1]
  rw [ENNReal.tsum_add]
  congr 1
  rw [ENNReal.tsum_prod (f := fun a n => coins (r.OutN a n) * EBits (g a))]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_right, ← coins_Out r hr.1, hr.2]
  rfl

lemma EBits_pure (a : α) : EBits (pure a) = 0 := by
  simp [EBits, bits, pure]

lemma EBits_map [Countable α] [Countable β] (f : α → β) {r : Reader α} {μ : PMF α}
    (hr : r.HasLaw μ) : EBits (map f r) = EBits r := by
  rw [map, EBits_bind hr (fun a => det_pure _)]
  simp [EBits_pure]

lemma geom_step (c q : ℝ≥0∞) (t : ℕ) :
    c + q * (c * ∑ i ∈ Finset.range (t + 1), q ^ i) =
      c * ∑ i ∈ Finset.range (t + 2), q ^ i := by
  rw [Finset.sum_range_succ' (fun i => q ^ i) (t + 1), pow_zero, mul_add, mul_one,
    add_comm (c * _) c]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma EBits_tryN [Countable α] {r : Reader (Option α)} {μ : PMF (Option α)} (hr : r.HasLaw μ) :
    ∀ t, EBits (tryN r t) ≤ EBits r * ∑ i ∈ Finset.range (t + 1), μ none ^ i
  | 0 => by simp [tryN]
  | t + 1 => by
    rw [tryN, EBits_bind hr (det_cont (det_tryN hr.1 t)), tsum_option]
    have h0 : ∀ a, EBits (cont (tryN r t) (some a)) = 0 := fun a => EBits_pure _
    simp only [h0, mul_zero, tsum_zero, add_zero]
    rw [← geom_step]
    gcongr
    exact EBits_tryN hr t

/-- **Expected bits of a rejection loop:** at most the expected bits of one round divided by the
success probability of a round. -/
theorem EBits_untilSome [Countable α] {r : Reader (Option α)} {μ : PMF (Option α)} {ν : PMF α}
    (hr : r.HasLaw μ) (hU : (untilSome r).HasLaw ν) :
    EBits (untilSome r) ≤ EBits r * (1 - μ none)⁻¹ := by
  let B : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun t ω =>
    match tryN r t ω with
    | some (some _, n) => (n : ℝ≥0∞)
    | _ => 0
  have hBm : ∀ t, Measurable (B t) := fun t =>
    measurable_comp (det_tryN hr.1 t) (fun o => match o with
      | some (some _, n) => (n : ℝ≥0∞)
      | _ => 0)
  have hBmono : Monotone B := by
    intro t t' htt ω
    show (match tryN r t ω with | some (some _, n) => (n : ℝ≥0∞) | _ => 0) ≤
      (match tryN r t' ω with | some (some _, n) => (n : ℝ≥0∞) | _ => 0)
    rcases h : tryN r t ω with _ | ⟨_ | a, n⟩
    · exact bot_le
    · exact bot_le
    · rw [tryN_mono_of htt h]
  have hBle : ∀ t ω, B t ω ≤ (tryN r t).bits ω := by
    intro t ω
    show (match tryN r t ω with | some (some _, n) => (n : ℝ≥0∞) | _ => 0) ≤ _
    simp only [bits]
    rcases h : tryN r t ω with _ | ⟨_ | a, n⟩ <;> simp
  have hae : ∀ᵐ ω ∂coins, (untilSome r).bits ω = ⨆ t, B t ω := by
    have hc : ∀ᵐ ω ∂coins, untilSome r ω ≠ none := by
      rw [ae_iff]; simp only [ne_eq, not_not]; exact coins_none hU
    filter_upwards [hc] with ω hω
    rcases hu : untilSome r ω with _ | ⟨a, n⟩
    · exact absurd hu hω
    obtain ⟨t0, ht0⟩ := untilSome_eq_some.1 hu
    simp only [bits, hu]
    refine le_antisymm (le_iSup_of_le t0 (by
      show _ ≤ (match tryN r t0 ω with | some (some _, n) => (n : ℝ≥0∞) | _ => 0)
      rw [ht0])) (iSup_le fun t => ?_)
    show (match tryN r t ω with | some (some _, n) => (n : ℝ≥0∞) | _ => 0) ≤ _
    rcases h : tryN r t ω with _ | ⟨_ | a', n'⟩
    · exact bot_le
    · exact bot_le
    · have e1 := tryN_mono_of (le_max_left t t0) h
      have e2 := tryN_mono_of (le_max_right t t0) ht0
      rw [e1] at e2
      simp only [Option.some.injEq, Prod.mk.injEq] at e2
      rw [e2.2]
  unfold EBits
  rw [lintegral_congr_ae hae, lintegral_iSup hBm hBmono]
  refine iSup_le fun t => ?_
  calc ∫⁻ ω, B t ω ∂coins ≤ EBits (tryN r t) := lintegral_mono (hBle t)
    _ ≤ EBits r * ∑ i ∈ Finset.range (t + 1), μ none ^ i := EBits_tryN hr t
    _ ≤ EBits r * (1 - μ none)⁻¹ := by
      gcongr
      rw [← ENNReal.tsum_geometric]
      exact ENNReal.sum_le_tsum _

end Reader

/-! ### Expected bits of the samplers -/

lemma EBits_eq_of {α : Type} [Countable α] {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ)
    (F : (ℕ → Bool) → ℝ≥0∞) (hF : ∀ ω a n, r ω = some (a, n) → (n : ℝ≥0∞) = F ω) :
    EBits r = ∫⁻ ω, F ω ∂coins := by
  unfold EBits
  refine lintegral_congr_ae ?_
  have hc : ∀ᵐ ω ∂coins, r ω ≠ none := by
    rw [ae_iff]; simp only [ne_eq, not_not]; exact coins_none hr
  filter_upwards [hc] with ω hω
  rcases h : r ω with _ | ⟨a, n⟩
  · exact absurd h hω
  · simp only [bits, h]; exact hF ω a n h

/-- **Lemma 4.1, bits:** the ratio coin reads two fair bits in expectation. -/
theorem EBits_coinR {x D : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    EBits (coinR x D) = 2 := by
  rw [EBits_eq_of (hasLaw_coinR hD hx0 hxD) (ratioIterations x D 0), lemma_4_1_iterations]
  intro ω b n h
  obtain ⟨N, rfl, -, hN, hlt⟩ := coinR_eq_some.1 h
  rw [ratioIterations_eq (N := N) (fun j hj => by rw [zero_add]; exact hlt j hj)
    (by rw [zero_add]; exact hN)]

lemma ratioNum_one (i : ℕ) : ratioNum 1 1 i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [ratioNum, ih]; norm_num

lemma ratioDigit_one (i : ℕ) : ratioDigit 1 1 i = true := by
  simp [ratioDigit, ratioNum_one]

theorem EBits_geomR : EBits geomR = 2 := by
  rw [EBits_eq_of hasLaw_geomR (ratioIterations 1 1 0), lemma_4_1_iterations]
  intro ω k n h
  obtain ⟨rfl, hk, hlt⟩ := geomR_eq_some.1 h
  rw [ratioIterations_eq (N := k) (fun j hj => by rw [zero_add, hlt j hj, ratioDigit_one])
    (by rw [zero_add, hk, ratioDigit_one]; simp)]

/-- The mean of the proposal plus one: `∑ 2^{-k-1} (k+1) = 2`. -/
lemma geom_mean : ∑' k, geomPMF k * ((k : ℝ≥0∞) + 1) = 2 := by
  rw [← EBits_geomR, EBits_eq_tsum hasLaw_geomR,
    ENNReal.tsum_prod (f := fun (k n : ℕ) => (n : ℝ≥0∞) * coins (geomR.OutN k n))]
  refine tsum_congr fun k => ?_
  rw [tsum_eq_single (k + 1)]
  · have hO : geomR.OutN k (k + 1) = geomR.Out k := by
      ext ω
      simp only [OutN, Out, Set.mem_ofPred_eq]
      constructor
      · intro h; exact ⟨_, h⟩
      · rintro ⟨n, hn⟩
        obtain ⟨rfl, -⟩ := geomR_eq_some.1 hn
        exact hn
    rw [hO, hasLaw_geomR.2 k]
    push_cast; ring
  · intro n hn
    have hO : geomR.OutN k n = ∅ := by
      ext ω
      simp only [OutN, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hn (geomR_eq_some.1 h).1
    rw [hO, measure_empty, mul_zero]

theorem EBits_allR : ∀ l : List (ℝ × ℝ), ValidCoins l → EBits (allR l) ≤ 2 * l.length
  | [], _ => by simp [allR, EBits_pure]
  | (x, D) :: l, h => by
    have hxD := h (x, D) (by simp)
    have hl : ValidCoins l := fun p hp => h p (by simp [hp])
    have hdet : ∀ b : Bool, (if b then allR l else Reader.pure false).Det := fun b => by
      cases b
      · exact det_pure _
      · exact (hasLaw_allR l hl).1
    rw [allR, EBits_bind (hasLaw_coinR hxD.1 hxD.2.1 hxD.2.2) hdet,
      EBits_coinR hxD.1 hxD.2.1 hxD.2.2, tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, EBits_pure, mul_zero, add_zero]
    have hp : bern (ENNReal.ofReal (x / D)) true ≤ 1 := PMF.coe_le_one _ _
    calc 2 + bern (ENNReal.ofReal (x / D)) true * EBits (allR l) ≤ 2 + 1 * (2 * l.length) := by
          gcongr
          exact EBits_allR l hl
      _ = 2 * ((x, D) :: l).length := by rw [List.length_cons]; push_cast; ring

lemma length_accList (k : ℕ) : (accList k).length ≤ k + 1 := by
  unfold accList; split_ifs <;> simp; omega

theorem EBits_roundR : EBits roundR ≤ 6 := by
  have hdet : ∀ k, (map (fun b => if b then some k else none) (allR (accList k))).Det :=
    fun k => det_bind (hasLaw_allR _ (valid_accList k)).1 fun _ => det_pure _
  rw [roundR, EBits_bind hasLaw_geomR hdet, EBits_geomR]
  simp_rw [EBits_map _ (hasLaw_allR _ (valid_accList _))]
  calc 2 + ∑' k, geomPMF k * EBits (allR (accList k)) ≤ 2 + ∑' k, geomPMF k * (2 * ((k : ℝ≥0∞) + 1)) := by
        gcongr with k
        calc EBits (allR (accList k)) ≤ 2 * (accList k).length := EBits_allR _ (valid_accList k)
          _ ≤ 2 * ((k : ℝ≥0∞) + 1) := by
            gcongr; exact_mod_cast length_accList k
    _ = 6 := by
      simp_rw [mul_left_comm _ (2 : ℝ≥0∞)]
      rw [ENNReal.tsum_mul_left, geom_mean]; norm_num

/-- **Lemma 4.3, mean one, cost:** the mean-one sampler reads at most `9` fair bits in
expectation (`6 · 4/e`). -/
theorem EBits_pois1R : EBits pois1R ≤ 9 := by
  calc EBits pois1R ≤ EBits roundR * (1 - roundPMF none)⁻¹ :=
        EBits_untilSome hasLaw_roundR hasLaw_pois1R
    _ ≤ 6 * (ENNReal.ofReal (Real.exp 1 / 4))⁻¹ := by
        rw [one_sub_roundPMF_none]; gcongr; exact EBits_roundR
    _ ≤ 9 := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp,
          ← ENNReal.ofReal_mul (by norm_num), show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp]
        refine ENNReal.ofReal_le_ofReal ?_
        have he := Real.exp_one_gt_d9
        rw [inv_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith

theorem EBits_countR {x D : ℝ} (hD : 0 < D) (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    ∀ j, EBits (countR x D j) ≤ 2 * j
  | 0 => by simp [countR, EBits_pure]
  | j + 1 => by
    have hdet : ∀ b : Bool, (map (fun c => c + if b then 1 else 0) (countR x D j)).Det :=
      fun _ => det_bind (hasLaw_countR hD hx0 hxD j).1 fun _ => det_pure _
    rw [countR, EBits_bind (hasLaw_coinR hD hx0 hxD) hdet, EBits_coinR hD hx0 hxD]
    simp_rw [EBits_map _ (hasLaw_countR hD hx0 hxD j)]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc 2 + EBits (countR x D j) ≤ 2 + 2 * j := by gcongr; exact EBits_countR hD hx0 hxD j
      _ = 2 * ((j + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

theorem EBits_sumR : ∀ u, EBits (sumR u) ≤ 9 * u
  | 0 => by simp [sumR, EBits_pure]
  | u + 1 => by
    have hdet : ∀ s, (map (s + ·) pois1R).Det := fun _ => det_bind hasLaw_pois1R.1 fun _ => det_pure _
    rw [sumR, EBits_bind (hasLaw_sumR u) hdet]
    simp_rw [EBits_map _ hasLaw_pois1R]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc EBits (sumR u) + EBits pois1R ≤ 9 * u + 9 := add_le_add (EBits_sumR u) EBits_pois1R
      _ = 9 * ((u + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

/-- The mean of `Po(1)` is one. -/
lemma pois1_mean : ∑' j, poisPMF 1 j * (j : ℝ≥0∞) = 1 := by
  have hs : HasSum (fun j : ℕ => (j : ℝ) * pp 1 j) 1 := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine (hasSum_pp zero_le_one).congr_fun fun x => ?_
    have := pp_succ 1 x
    push_cast at this ⊢
    linarith
  have e : ∀ j, poisPMF 1 j * (j : ℝ≥0∞) = ENNReal.ofReal ((j : ℝ) * pp 1 j) := fun j => by
    rw [poisPMF_apply, ENNReal.ofReal_mul (Nat.cast_nonneg j), mul_comm, ENNReal.ofReal_natCast]
    rfl
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (Nat.cast_nonneg j)
    (pp_nonneg zero_le_one j)) hs.summable, hs.tsum_eq, ENNReal.ofReal_one]

/-- **Lemma 4.3, cost:** the ratio-Poisson sampler reads at most `9⌊y/d⌋ + 11` fair bits in
expectation, so `O(1 + y/d)`. -/
theorem EBits_ratioPoisR {y d : ℝ} (hy : 0 ≤ y) (hd : 0 < d) :
    EBits (ratioPoisR y d) ≤ 9 * ENNReal.ofReal (y / d) + 11 := by
  obtain ⟨hx0, hxd⟩ := remainder_bounds hy hd
  have hinner : ∀ s, (bind pois1R fun j => map (s + ·) (countR (remainder y d) d j)).Det :=
    fun s => det_bind hasLaw_pois1R.1 fun j =>
      det_bind (hasLaw_countR hd hx0 hxd j).1 fun _ => det_pure _
  have hE : ∀ s, EBits (bind pois1R fun j => map (s + ·) (countR (remainder y d) d j)) ≤ 11 := by
    intro s
    rw [EBits_bind (g := fun j => map (s + ·) (countR (remainder y d) d j)) hasLaw_pois1R
      (fun j => det_bind (hasLaw_countR hd hx0 hxd j).1 fun _ => det_pure _)]
    simp_rw [EBits_map _ (hasLaw_countR hd hx0 hxd _)]
    calc EBits pois1R + ∑' j, poisPMF 1 j * EBits (countR (remainder y d) d j)
        ≤ 9 + ∑' j, poisPMF 1 j * (2 * (j : ℝ≥0∞)) := by
          gcongr with j
          · exact EBits_pois1R
          · exact EBits_countR hd hx0 hxd j
      _ = 11 := by
          simp_rw [mul_left_comm _ (2 : ℝ≥0∞)]
          rw [ENNReal.tsum_mul_left, pois1_mean]; norm_num
  rw [ratioPoisR, EBits_bind (hasLaw_sumR _) hinner]
  calc EBits (sumR (units y d)) + ∑' s, poisPMF (units y d) s *
        EBits (bind pois1R fun j => map (s + ·) (countR (remainder y d) d j))
      ≤ 9 * (units y d : ℝ≥0∞) + ∑' s, poisPMF (units y d) s * 11 := by
        gcongr with s
        · exact EBits_sumR _
        · exact hE s
    _ ≤ 9 * ENNReal.ofReal (y / d) + 11 := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le (div_nonneg hy hd.le))

lemma map_eq_some {α β : Type} {f : α → β} {r : Reader α} {ω : ℕ → Bool} {b : β} {n : ℕ} :
    map f r ω = some (b, n) ↔ ∃ a, r ω = some (a, n) ∧ b = f a := by
  rw [map, bind_eq_some]
  constructor
  · rintro ⟨a, n', m, h1, h2, rfl⟩
    simp only [Reader.pure, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨a, by simpa using h1, rfl⟩
  · rintro ⟨a, h1, rfl⟩
    exact ⟨a, n, 0, h1, rfl, rfl⟩

lemma slotsR_length {y d : List ℕ → ℝ} :
    ∀ L (ω : ℕ → Bool) (h : List ℕ) (n : ℕ), slotsR y d L ω = some (h, n) → h.length = L
  | 0, ω, h, n, hs => by
    simp only [slotsR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at hs
    rw [← hs.1]; rfl
  | L + 1, ω, h, n, hs => by
    obtain ⟨h0, n0, m, h1, h2, -⟩ := bind_eq_some.1 hs
    obtain ⟨c, -, rfl⟩ := map_eq_some.1 h2
    rw [List.length_append, slotsR_length L ω h0 n0 h1]; rfl

/-- **The slot loop, cost:** sampling the `L` slot counts of a schedule whose means are given as
register ratios `y_k/d_k` reads at most `∑_{k<L} (9 y_k/d_k + 11)` fair bits in expectation, i.e.
`O(L + ∑ means)`. -/
theorem EBits_slotsR {y d : ℕ → ℝ} (m : List ℕ → ℝ≥0) (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ h, (m h : ℝ) = y h.length / d h.length) :
    ∀ L, EBits (slotsR (fun h => y h.length) (fun h => d h.length) L) ≤
      ∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)
  | 0 => by simp [slotsR, EBits_pure]
  | L + 1 => by
    have hlaw := hasLaw_slotsR m (fun h => hy h.length) (fun h => hd h.length) hm L
    have hdet : ∀ h : List ℕ, (map (fun c => h ++ [c])
        (ratioPoisR (y h.length) (d h.length))).Det := fun h =>
      det_bind (hasLaw_ratioPoisR (hy _) (hd _) (m h) (hm h)).1 fun _ => det_pure _
    rw [slotsR, EBits_bind hlaw hdet, Finset.sum_range_succ]
    simp_rw [EBits_map _ (hasLaw_ratioPoisR (hy _) (hd _) (m _) (hm _))]
    gcongr
    · exact EBits_slotsR m hy hd hm L
    · calc ∑' h, hist (fun h => poisPMF (m h)) L h * EBits (ratioPoisR (y h.length) (d h.length))
          ≤ ∑' h, hist (fun h => poisPMF (m h)) L h * (9 * ENNReal.ofReal (y L / d L) + 11) := by
            refine ENNReal.tsum_le_tsum fun h => ?_
            by_cases hlen : h.length = L
            · rw [hlen]; gcongr; exact EBits_ratioPoisR (hy L) (hd L)
            · have h0 : hist (fun h => poisPMF (m h)) L h = 0 := by
                rw [← hlaw.2 h]
                have : (slotsR (fun h => y h.length) (fun h => d h.length) L).Out h = ∅ := by
                  ext ω
                  simp only [Out, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
                    not_exists]
                  intro n hn
                  exact hlen (slotsR_length L ω h n hn)
                rw [this, measure_empty]
              rw [h0, zero_mul, zero_mul]
        _ = 9 * ENNReal.ofReal (y L / d L) + 11 := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end

end ExactMinCut.Section09.CountSampler

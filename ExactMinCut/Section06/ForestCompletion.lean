import Mathlib
import ExactMinCut.Graph.Components
import ExactMinCut.Section08.ForestCount
import ExactMinCut.Section06.BinomialComparison

/-!
# Completing a prefix of forests (§6.3): the deficit recurrence and (5)

Paper reference: §6.3. `L` empty forests; each of the `(n−1)L` independent choices is a pair `e`
(drawn with probability proportional to its clipped capacity) or a dummy; a real choice is inserted
into the first forest whose endpoints are disconnected, and discarded if there is none. With
`D_i(t) = ∑_{j ≤ i} (c_j(t) − 1)` and `p = λ/(2(n−1)U)`, "summing the cut lower bounds of the
current components and dividing by two gives decrease probability at least `p(c_i(t) − 1)`", hence
`y_i(t+1) ≤ (1 − p) y_i(t) + p y_{i−1}(t)` and (5) `E D_i(t) ≤ (n−1) E[(i − Bin(t,p))₊]`.

**Formulation.** The process is `Section08.step` with ordinary occurrences only (it is exactly the
nested-partition process); the choice law is any `q : PMF (Option E)` (`none` is the dummy) whose
mass on every cut boundary is at least `λ'` (for the paper, `λ' = λ/((n−1)U)` by the certificate
lower bound (3) at `U > λ`); `p = λ'/2`. The state law after `t` choices is `lawAt q t`.

* `deficit_step`: an accepted choice lowers `D_{i+1}` by one exactly when its endpoints are
  disconnected in forest `i` (nestedness).
* `expected_step`: `E[D_{i+1}(next)] ≤ (1−p) D_{i+1} + p D_i` from every reachable state.
* `eq_5_process` (**(5) for the process**): `E D_i(t) ≤ (n−1) E[(i − Bin(t,p))₊]`.
-/

namespace ExactMinCut.Section06

open Finset Classical ExactMinCut.Graph ExactMinCut.Section08
open scoped ENNReal

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]

variable (G : Multigraph V E) (L : ℕ)

/-- One choice: a dummy (`none`) has no effect. -/
def choose (st : PState E) : Option E → PState E
  | none => st
  | some e => step G L st (.occ e)

/-- Law of the next state. -/
def nextLaw (q : PMF (Option E)) (st : PState E) : PMF (PState E) := q.map (choose G L st)

/-- Law of the state after `t` choices. -/
def lawAt (q : PMF (Option E)) : ℕ → PMF (PState E)
  | 0 => PMF.pure PState.empty
  | t + 1 => (lawAt q t).bind (nextLaw G L q)

/-- Component count of forest `j`. -/
def cnt (st : PState E) (j : ℕ) : ℕ := compCount G (st.tree ∪ st.acc j)

/-- The prefix deficit `D_i = ∑_{j < i} (c_j − 1)` (forests `0, …, i−1`). -/
def deficit (st : PState E) (i : ℕ) : ℕ := ∑ j ∈ range i, (cnt G st j - 1)

/-- Reachable states: nested, with no tree edges. -/
def Reach (st : PState E) : Prop := Nested G st ∧ st.tree = ∅

lemma cnt_pos (st : PState E) (j : ℕ) : 1 ≤ cnt G st j :=
  card_pos.2 (comps_nonempty G _)

lemma reach_choose {st : PState E} (h : Reach G st) (o : Option E) : Reach G (choose G L st o) := by
  cases o with
  | none => exact h
  | some e =>
    refine ⟨nested_step G L h.1 _, ?_⟩
    simp only [choose, step]
    split_ifs
    · exact h.2
    · exact h.2

lemma reach_lawAt (q : PMF (Option E)) : ∀ t, ∀ st ∈ (lawAt G L q t).support, Reach G st
  | 0 => by
    intro st hst
    simp only [lawAt, PMF.support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact ⟨nested_empty G, rfl⟩
  | t + 1 => by
    intro st hst
    simp only [lawAt, PMF.mem_support_bind_iff, nextLaw, PMF.support_map, Set.mem_image] at hst
    obtain ⟨st₀, h₀, o, -, rfl⟩ := hst
    exact reach_choose G L (reach_lawAt q t st₀ h₀) o

lemma step_occ_of_exists {st : PState E} {e : E}
    (hex : ∃ j, j < L ∧ ¬joinedAt G st j (G.ends e).1 (G.ends e).2) :
    step G L st (.occ e) =
      { st with acc := Function.update st.acc (Nat.find hex) (insert e (st.acc (Nat.find hex))) } := by
  simp only [step]; rw [dite_eq_left hex]

lemma step_occ_of_not_exists {st : PState E} {e : E}
    (hex : ¬∃ j, j < L ∧ ¬joinedAt G st j (G.ends e).1 (G.ends e).2) :
    step G L st (.occ e) = st := by
  simp only [step]; rw [dite_eq_right hex]

/-- In a nested state, joinedness at `i` implies joinedness at every `k ≤ i`. -/
lemma joined_of_le {st : PState E} (h : Nested G st) {i k : ℕ} (hk : k ≤ i) {u v : V}
    (hj : joinedAt G st i u v) : joinedAt G st k u v := by
  induction i with
  | zero => have : k = 0 := by omega
            subst this; exact hj
  | succ i ih =>
    rcases Nat.lt_or_ge k (i + 1) with hlt | hge
    · exact ih (by omega) (h i u v hj)
    · have : k = i + 1 := by omega
      subst this; exact hj

/-- **One choice and the deficit.** -/
theorem deficit_step {st : PState E} (h : Reach G st) {i : ℕ} (hi : i < L) (e : E) :
    deficit G (step G L st (.occ e)) (i + 1) +
        (if ¬joinedAt G st i (G.ends e).1 (G.ends e).2 then 1 else 0) =
      deficit G st (i + 1) := by
  by_cases hex : ∃ j, j < L ∧ ¬joinedAt G st j (G.ends e).1 (G.ends e).2
  · rw [step_occ_of_exists G L hex]
    set j₀ := Nat.find hex with hj₀
    have hj₀sep : ¬joinedAt G st j₀ (G.ends e).1 (G.ends e).2 := (Nat.find_spec hex).2
    by_cases hsep : joinedAt G st i (G.ends e).1 (G.ends e).2
    · -- joined at `i`: the accepting index is beyond the prefix
      rw [ite_eq_right (not_not.2 hsep), add_zero]
      have hj₀i : i < j₀ := by
        by_contra hle; push Not at hle
        exact hj₀sep (joined_of_le G h.1 hle hsep)
      unfold deficit cnt
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [Function.update_of_ne (show j ≠ j₀ by omega)]
    · -- disconnected at `i`: the accepting index lies in the prefix
      rw [ite_eq_left hsep]
      have hj₀i : j₀ ≤ i := Nat.find_min' hex ⟨hi, hsep⟩
      unfold deficit cnt
      rw [← Finset.sum_erase_add _ _ (mem_range.2 (by omega : j₀ < i + 1)),
        ← Finset.sum_erase_add (range (i + 1)) _ (mem_range.2 (by omega : j₀ < i + 1))]
      have hrest : ∑ j ∈ (range (i + 1)).erase j₀,
          (compCount G (({ st with acc := Function.update st.acc j₀ (insert e (st.acc j₀)) } :
            PState E).tree ∪ ({ st with acc := Function.update st.acc j₀ (insert e (st.acc j₀)) } :
            PState E).acc j) - 1) =
          ∑ j ∈ (range (i + 1)).erase j₀, (compCount G (st.tree ∪ st.acc j) - 1) := by
        refine sum_congr rfl fun j hj => ?_
        simp only [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [hrest]
      simp only [Function.update_self]
      have hdec := compCount_insert_of_not_joined (G := G) hj₀sep
      rw [← union_insert] at hdec
      have hpos : 1 ≤ compCount G (st.tree ∪ insert e (st.acc j₀)) := card_pos.2 (comps_nonempty G _)
      omega
  · -- no forest separates: discarded
    rw [step_occ_of_not_exists G L hex]
    push Not at hex
    rw [ite_eq_right (not_not.2 (hex i hi)), add_zero]

/-! ### Expectations -/

/-- Expectation of a natural-valued function under a PMF. -/
def expect {β : Type*} (μ : PMF β) (f : β → ℕ) : ℝ≥0∞ := ∑' b, μ b * (f b : ℝ≥0∞)

lemma expect_map {α β : Type*} [Fintype α] (q : PMF α) (g : α → β) (f : β → ℕ) :
    expect (q.map g) f = ∑ a, q a * (f (g a) : ℝ≥0∞) := by
  unfold expect
  simp only [PMF.map_apply]
  simp_rw [ENNReal.tsum_mul_right.symm]
  rw [ENNReal.tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb; simp [hb]

lemma expect_bind {α β : Type*} (μ : PMF α) (k : α → PMF β) (f : β → ℕ) :
    expect (μ.bind k) f = ∑' a, μ a * expect (k a) f := by
  unfold expect
  simp only [PMF.bind_apply]
  simp_rw [ENNReal.tsum_mul_right.symm]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => by ring

variable {G L}

/-- The weighted multigraph with capacities `q(e)`. -/
def weighted (q : PMF (Option E)) : Multigraph V E where
  ends := G.ends
  cap e := (q (some e)).toReal
  cap_nonneg _ := ENNReal.toReal_nonneg

lemma compCount_weighted (q : PMF (Option E)) (F : Finset E) :
    compCount (weighted (G := G) q) F = compCount G F := rfl

/-- **The expected one-step decrease.** If every cut carries `q`-mass at least `λ'` and
`p = λ'/2 ≤ 1`, then from every reachable state
`E[D_{i+1}(next)] ≤ (1 − p) D_{i+1} + p D_i`. -/
theorem expected_step (hV : 1 < Fintype.card V) (q : PMF (Option E)) {lam' : ℝ} (_hlam : 0 ≤ lam')
    (_hp1 : lam' / 2 ≤ 1)
    (hcut : ∀ S : Finset V, Multigraph.IsCut S → lam' ≤ (weighted (G := G) q).cutCap S)
    {st : PState E} (h : Reach G st) {i : ℕ} (hi : i < L) :
    expect (nextLaw G L q st) (fun s => deficit G s (i + 1)) ≤
      ENNReal.ofReal ((1 - lam' / 2) * deficit G st (i + 1) + lam' / 2 * deficit G st i) := by
  unfold nextLaw
  rw [expect_map]
  -- real weights
  set r : Option E → ℝ := fun o => (q o).toReal with hr
  have hq : ∀ o, q o = ENNReal.ofReal (r o) := fun o =>
    (ENNReal.ofReal_toReal (PMF.apply_ne_top q o)).symm
  have hsum1 : ∑ o, r o = 1 := by
    have := PMF.tsum_coe q
    rw [tsum_fintype] at this
    rw [hr]; simp only
    rw [← ENNReal.toReal_sum (fun o _ => PMF.apply_ne_top q o), this, ENNReal.toReal_one]
  have hr0 : ∀ o, 0 ≤ r o := fun o => ENNReal.toReal_nonneg
  -- the sum as a real number
  have hlhs : ∑ o, q o * (deficit G (choose G L st o) (i + 1) : ℝ≥0∞) =
      ENNReal.ofReal (∑ o, r o * deficit G (choose G L st o) (i + 1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun o _ => mul_nonneg (hr0 o) (Nat.cast_nonneg _))]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [hq o, ENNReal.ofReal_mul (hr0 o), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal_eq_iff.2
      (PMF.apply_ne_top q o)]
  rw [hlhs]
  apply ENNReal.ofReal_le_ofReal
  -- `∑ r_o D(next o) = D − crossCap`
  set D := (deficit G st (i + 1) : ℝ)
  have hstep : ∀ o, (deficit G (choose G L st o) (i + 1) : ℝ) =
      D - (match o with
        | none => 0
        | some e => if ¬joinedAt G st i (G.ends e).1 (G.ends e).2 then 1 else 0) := by
    intro o
    cases o with
    | none => simp [choose, D]
    | some e =>
      have := deficit_step G L h hi e
      simp only [choose, D]
      split_ifs at this ⊢ <;> push_cast [← this] <;> ring
  simp_rw [hstep, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
  -- the crossing mass is at least `(λ'/2)(c_i − 1)`
  have hcross : ∑ o, r o * (match o with
        | none => (0 : ℝ)
        | some e => if ¬joinedAt G st i (G.ends e).1 (G.ends e).2 then 1 else 0) =
      crossCap (weighted (G := G) q) (st.tree ∪ st.acc i) := by
    rw [Fintype.sum_option]
    simp only [mul_zero, zero_add, crossCap, Multigraph.capOf, mul_ite, mul_one]
    rw [Finset.sum_filter]
    rfl
  rw [hcross]
  have hmin : lam' ≤ (weighted (G := G) q).minCut := (weighted (G := G) q).le_minCut hV hcut
  have hge := crossCap_ge (weighted (G := G) q) (st.tree ∪ st.acc i)
  have hc1 : (1 : ℝ) ≤ (compCount (weighted (G := G) q) (st.tree ∪ st.acc i) : ℝ) := by
    exact_mod_cast card_pos.2 (comps_nonempty _ _)
  have hcnt : (compCount (weighted (G := G) q) (st.tree ∪ st.acc i) : ℝ) - 1 =
      (deficit G st (i + 1) : ℝ) - deficit G st i := by
    unfold deficit
    rw [sum_range_succ]
    have := cnt_pos G st i
    push_cast [Nat.cast_sub this]
    unfold cnt
    rw [compCount_weighted]
    ring
  have : lam' * ((compCount (weighted (G := G) q) (st.tree ∪ st.acc i) : ℝ) - 1) ≤
      2 * crossCap (weighted (G := G) q) (st.tree ∪ st.acc i) := by
    have h0 : 0 ≤ (compCount (weighted (G := G) q) (st.tree ∪ st.acc i) : ℝ) - 1 := by linarith
    nlinarith
  rw [hcnt] at this
  nlinarith

/-! ### The recurrence for the expected deficits, and (5) -/

variable (G L)

/-- `y_i(t) = E D_i(t)` in `ℝ≥0∞`. -/
def Yd (q : PMF (Option E)) (i t : ℕ) : ℝ≥0∞ := expect (lawAt G L q t) (fun s => deficit G s i)

lemma cnt_le (st : PState E) (j : ℕ) : cnt G st j ≤ Fintype.card V := by
  unfold cnt compCount comps
  exact (card_image_le).trans (by rw [card_univ])

lemma deficit_le (st : PState E) (i : ℕ) : deficit G st i ≤ i * Fintype.card V := by
  unfold deficit
  calc ∑ j ∈ range i, (cnt G st j - 1) ≤ ∑ j ∈ range i, Fintype.card V :=
        sum_le_sum fun j _ => (Nat.sub_le _ _).trans (cnt_le G st j)
    _ = i * Fintype.card V := by rw [sum_const, card_range, smul_eq_mul]

lemma expect_le_const {β : Type*} (μ : PMF β) (f : β → ℕ) (c : ℕ) (h : ∀ b, f b ≤ c) :
    expect μ f ≤ c := by
  unfold expect
  calc ∑' b, μ b * (f b : ℝ≥0∞) ≤ ∑' b, μ b * (c : ℝ≥0∞) :=
        ENNReal.tsum_le_tsum fun b => mul_le_mul_right (by exact_mod_cast h b) _
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

lemma Yd_ne_top (q : PMF (Option E)) (i t : ℕ) : Yd G L q i t ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top (i * Fintype.card V))
    (expect_le_const _ _ _ fun st => deficit_le G st i)

variable {G L}

/-- **The deficit recurrence** `y_{i+1}(t+1) ≤ (1−p) y_{i+1}(t) + p y_i(t)` for `i < L`. -/
theorem Yd_rec (hV : 1 < Fintype.card V) (q : PMF (Option E)) {lam' : ℝ} (hlam : 0 ≤ lam')
    (hp1 : lam' / 2 ≤ 1)
    (hcut : ∀ S : Finset V, Multigraph.IsCut S → lam' ≤ (weighted (G := G) q).cutCap S)
    {i : ℕ} (hi : i < L) (t : ℕ) :
    Yd G L q (i + 1) (t + 1) ≤
      ENNReal.ofReal (1 - lam' / 2) * Yd G L q (i + 1) t + ENNReal.ofReal (lam' / 2) * Yd G L q i t := by
  unfold Yd
  rw [show lawAt G L q (t + 1) = (lawAt G L q t).bind (nextLaw G L q) from rfl, expect_bind]
  calc ∑' st, lawAt G L q t st * expect (nextLaw G L q st) (fun s => deficit G s (i + 1))
      ≤ ∑' st, lawAt G L q t st * (ENNReal.ofReal (1 - lam' / 2) * (deficit G st (i + 1) : ℝ≥0∞) +
          ENNReal.ofReal (lam' / 2) * (deficit G st i : ℝ≥0∞)) := by
        refine ENNReal.tsum_le_tsum fun st => ?_
        by_cases hst : st ∈ (lawAt G L q t).support
        · refine mul_le_mul_right ?_ _
          refine (expected_step hV q hlam hp1 hcut (reach_lawAt G L q t st hst) hi).trans
            (le_of_eq ?_)
          rw [ENNReal.ofReal_add (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam' / 2)
              (Nat.cast_nonneg _)) (by positivity),
            ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        · rw [PMF.apply_eq_zero_iff _ _ |>.2 hst, zero_mul, zero_mul]
    _ = ENNReal.ofReal (1 - lam' / 2) * expect (lawAt G L q t) (fun s => deficit G s (i + 1)) +
          ENNReal.ofReal (lam' / 2) * expect (lawAt G L q t) (fun s => deficit G s i) := by
        unfold expect
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        congr 1 <;> refine tsum_congr fun st => by ring

/-- **(5) for the forest-completion process.** For every `t` and every prefix length `i ≤ L`,
`E D_i(t) ≤ (n − 1) E[(i − Bin(t, p))₊]` with `p = λ'/2`. -/
theorem eq_5_process (hV : 1 < Fintype.card V) (q : PMF (Option E)) {lam' : ℝ} (hlam : 0 ≤ lam')
    (hp1 : lam' / 2 ≤ 1)
    (hcut : ∀ S : Finset V, Multigraph.IsCut S → lam' ≤ (weighted (G := G) q).cutCap S) :
    ∀ t, ∀ i ≤ L, (Yd G L q i t).toReal ≤
      ((Fintype.card V : ℝ) - 1) * posPartMean t (lam' / 2) i := by
  apply comparison_5_le (by positivity) hp1 (fun i t => (Yd G L q i t).toReal) L
  · intro t; simp [Yd, deficit, expect]
  · intro i _
    -- initially every forest is empty: `D_i = i (n − 1)`
    have hempty : ∀ j, cnt G (PState.empty : PState E) j = Fintype.card V := by
      intro j
      unfold cnt
      simp only [PState.empty, union_empty]
      exact Section08.compCount_empty G
    have : Yd G L q i 0 = (i * (Fintype.card V - 1) : ℕ) := by
      unfold Yd expect lawAt
      rw [tsum_eq_single PState.empty (fun b hb => by simp [PMF.pure_apply, hb])]
      simp only [PMF.pure_apply, ite_true, one_mul]
      congr 1
      unfold deficit
      simp_rw [hempty]
      rw [sum_const, card_range, smul_eq_mul]
    rw [this, ENNReal.toReal_natCast]
    have h1 : 1 ≤ Fintype.card V := by omega
    push_cast [Nat.cast_sub h1]
    exact le_refl _
  · intro i t hi
    have h := Yd_rec hV q hlam hp1 hcut (by omega : i < L) t
    have hfin := Yd_ne_top G L q
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hfin _ _), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _ _)⟩) h
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by positivity)] at this
    exact this

/-- **Incomplete prefix.** If `k ≤ (1−ε) t p` with `p = λ'/2`, the probability that the first `k`
forests are not all spanning after `t` choices is at most `(n − 1) k e^{−ε² t p / 2}`. -/
theorem incomplete_prefix_process (hV : 1 < Fintype.card V) (q : PMF (Option E)) {lam' ε : ℝ}
    (hlam : 0 ≤ lam') (hp1 : lam' / 2 ≤ 1)
    (hcut : ∀ S : Finset V, Multigraph.IsCut S → lam' ≤ (weighted (G := G) q).cutCap S)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {t k : ℕ} (hkL : k ≤ L)
    (hk : (k : ℝ) ≤ (1 - ε) * (t * (lam' / 2))) :
    (lawAt G L q t).toOuterMeasure {st | 0 < deficit G st k} ≤
      ENNReal.ofReal (((Fintype.card V : ℝ) - 1) * k *
        Real.exp (-(ε ^ 2 * (t * (lam' / 2)) / 2))) := by
  -- Markov: an integer deficit is positive with probability at most its mean
  have hM : (lawAt G L q t).toOuterMeasure {st | 0 < deficit G st k} ≤ Yd G L q k t := by
    rw [PMF.toOuterMeasure_apply]
    unfold Yd expect
    refine ENNReal.tsum_le_tsum fun st => ?_
    by_cases h : 0 < deficit G st k
    · rw [Set.indicator_of_mem (show st ∈ {st | 0 < deficit G st k} from h)]
      calc (lawAt G L q t) st = (lawAt G L q t) st * 1 := (mul_one _).symm
        _ ≤ (lawAt G L q t) st * (deficit G st k : ℝ≥0∞) :=
            mul_le_mul_right (by exact_mod_cast h) _
    · rw [Set.indicator_of_notMem (show st ∉ {st | 0 < deficit G st k} from h)]
      exact zero_le
  refine hM.trans ?_
  rw [← ENNReal.ofReal_toReal (Yd_ne_top G L q k t)]
  apply ENNReal.ofReal_le_ofReal
  have h5 := eq_5_process hV q hlam hp1 hcut t k hkL
  have hN : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    linarith
  exact h5.trans (incomplete_prefix_bound (by positivity) hp1 hε0 hε1 hN hk)

end

end ExactMinCut.Section06

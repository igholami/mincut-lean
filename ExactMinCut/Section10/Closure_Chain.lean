import Mathlib
import ExactMinCut.Section09.Lemma_9_8_Slot
import ExactMinCut.Section09.Theorem_9_9_Slot
import ExactMinCut.Section10.Theorem_10

/-!
# The failure bound (23) at every depth, and the guarantee chain through Theorem 9.9 (slot form)

Paper reference: §9.6 (Lemma 9.8, Theorem 9.9) and §10.2, (27)–(29): with `R = L_r(v)⁴` and
`K = C(s + 1 + L_{r+1}(v))`, the failure bound `A₀(R+1)K^{b₀}e^{−a₀K}` of (23) is at most
`p₀ 1000^{−s}/10000`, hence at most `p/10000` for every guarantee `p ≥ p₀ 1000^{−r}` along the
chain, which is the numeric hypothesis of Theorem 9.9.

This file discharges the hypothesis `hsum` ("stopping + counting failure `≤ p/10000`") of the
slot-form closures in `Theorem_9_9_Slot.lean`.

* `cut_fail_le`, `marked49_fail_le`, `marked74_fail_le`: if the stopping failure is at most the
  bound `2002 R E₀ e^{−K/3000000}` of `markov_15` (with `E₀ = e^{αt₀} ≤ 2`), then the exact
  left-hand side of `hsum` in `cut_closure`, `marked49_closure`, `marked74_closure` is at most
  `4010 (R+1) K e^{−a₀K}` (via `lemma_9_8_bound`, `A₀ = 4010`, `b₀ = 1`, `a₀ = η²/768`).
* `depth_fail` ((29) instantiated): one absolute `C ≥ 1000` such that at every depth `r < s`, with
  `R = L_{s−r}(v_r)⁴` and `K = C(s+1+L_{s−r+1}(v_r))`, `4010 (R+1) K e^{−a₀K} ≤ targetProb r/10000`.
* `hsum_of_depth`: hence `hsum` holds for every `p ≥ targetProb r`.
* `closure_chain`: the guarantee chain `targetProb r ≤ g r` for all `r ≤ s`, assuming at each depth
  (a) the stopping + counting failure is at most the (23) bound (supplied by the `*_fail_le` lemmas
  together with `markov_15`), (b) the slot-closure implication (the conclusion of `cut_closure` /
  `marked49_closure` / `marked74_closure`, whose own hypotheses `hgood`, `hstop`'s indicator form
  etc. remain), and (c) initial-tree avoidance `≥ .998`, cap failure `≤ g r/10000` and the affine
  composition over initial-tree histories (`theorem_9_9_total`'s inputs).
-/

namespace ExactMinCut.Section10

open Real Finset
open scoped ENNReal

/-- `∑_{i ∈ s} ofReal x = ofReal (|s| x)`. -/
lemma sum_const_ofReal (s : Finset ℕ) {x : ℝ} (_hx : 0 ≤ x) :
    ∑ _i ∈ s, ENNReal.ofReal x = ENNReal.ofReal (s.card * x) := by
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

lemma two_mul_ofReal (x : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
  rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-- **`hsum` of `cut_closure` from Lemma 9.8.** -/
theorem cut_fail_le {K : ℕ} (hK : 1 ≤ K) {R E0 : ℝ} (hR : 1 ≤ R) (hE0 : 0 ≤ E0) (hE0' : E0 ≤ 2)
    {Es : ℝ≥0∞} (hEs : Es ≤ ENNReal.ofReal (2002 * R * E0 * exp (-(K / 3000000)))) :
    Es + (∑ _i ∈ Icc 1 K, 2 * ENNReal.ofReal (exp (-(K / 192000000))) +
        ENNReal.ofReal (exp (-(3 / 10 ^ 6 * K)))) ≤
      ENNReal.ofReal (4010 * (R + 1) * K * exp (-(Section09.a₀ * K))) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb := (Section09.lemma_9_8_bound hK1 hR hE0 hE0').1
  simp_rw [two_mul_ofReal]
  rw [sum_const_ofReal _ (by positivity), Nat.card_Icc, Nat.add_sub_cancel]
  calc Es + (ENNReal.ofReal (K * (2 * exp (-(K / 192000000)))) +
        ENNReal.ofReal (exp (-(3 / 10 ^ 6 * K))))
      ≤ ENNReal.ofReal (2002 * R * E0 * exp (-(K / 3000000))) +
        (ENNReal.ofReal (K * (2 * exp (-(K / 192000000)))) +
          ENNReal.ofReal (exp (-(3 / 10 ^ 6 * K)))) := add_le_add hEs le_rfl
    _ = ENNReal.ofReal (2002 * R * E0 * exp (-(K / 3000000)) +
        (2 * K * exp (-(K / 192000000)) + exp (-(3 / 10 ^ 6 * K)))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

/-- **`hsum` of `marked49_closure` from Lemma 9.8.** -/
theorem marked49_fail_le {K : ℕ} (hK : 1 ≤ K) {R E0 : ℝ} (hR : 1 ≤ R) (hE0 : 0 ≤ E0)
    (hE0' : E0 ≤ 2) {Es : ℝ≥0∞}
    (hEs : Es ≤ ENNReal.ofReal (2002 * R * E0 * exp (-(K / 3000000)))) :
    Es + ENNReal.ofReal (exp (-(K / 187500))) ≤
      ENNReal.ofReal (4010 * (R + 1) * K * exp (-(Section09.a₀ * K))) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb := (Section09.lemma_9_8_bound hK1 hR hE0 hE0').2.2
  calc Es + ENNReal.ofReal (exp (-(K / 187500)))
      ≤ ENNReal.ofReal (2002 * R * E0 * exp (-(K / 3000000))) +
          ENNReal.ofReal (exp (-(K / 187500))) := add_le_add hEs le_rfl
    _ = ENNReal.ofReal (2002 * R * E0 * exp (-(K / 3000000)) + exp (-(K / 187500))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

/-- **`hsum` of `marked74_closure` from Lemma 9.8.** -/
theorem marked74_fail_le {K : ℕ} (hK : 1 ≤ K) {R E0 : ℝ} (hR : 1 ≤ R) (hE0 : 0 ≤ E0)
    (hE0' : E0 ≤ 2) {Es : ℝ≥0∞}
    (hEs : Es ≤ ENNReal.ofReal (2002 * R * E0 * exp (-(K / 3000000)))) :
    Es + (∑ _i ∈ range K, ENNReal.ofReal (exp (-((1 / 10 ^ 4) ^ 2 * K / 768))) +
        ENNReal.ofReal (exp (-((1 / 10 ^ 4) ^ 2 * K / 192))) +
        ENNReal.ofReal (exp (-(3 * K / 400)))) ≤
      ENNReal.ofReal (4010 * (R + 1) * K * exp (-(Section09.a₀ * K))) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb := (Section09.lemma_9_8_bound hK1 hR hE0 hE0').2.1
  rw [sum_const_ofReal _ (by positivity), Finset.card_range]
  calc Es + (ENNReal.ofReal (K * exp (-((1 / 10 ^ 4) ^ 2 * K / 768))) +
        ENNReal.ofReal (exp (-((1 / 10 ^ 4) ^ 2 * K / 192))) +
        ENNReal.ofReal (exp (-(3 * K / 400))))
      ≤ ENNReal.ofReal (2002 * R * E0 * exp (-(K / 3000000))) +
        (ENNReal.ofReal (K * exp (-((1 / 10 ^ 4) ^ 2 * K / 768))) +
          ENNReal.ofReal (exp (-((1 / 10 ^ 4) ^ 2 * K / 192))) +
          ENNReal.ofReal (exp (-(3 * K / 400)))) := add_le_add hEs le_rfl
    _ = ENNReal.ofReal (2002 * R * E0 * exp (-(K / 3000000)) +
        (K * exp (-((1 / 10 ^ 4) ^ 2 * K / 768)) + exp (-((1 / 10 ^ 4) ^ 2 * K / 192)) +
          exp (-(3 * K / 400)))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

lemma a₀_pos : 0 < Section09.a₀ := by unfold Section09.a₀; norm_num

/-- **(29) instantiated with Lemma 9.8's constants.** One absolute `C ≥ 1000` makes the failure
bound at every depth `r < s` at most `targetProb r / 10000`. -/
theorem depth_fail :
    ∃ C : ℕ, 1000 ≤ C ∧ ∀ (s r v : ℕ), r < s →
      4010 * (((iterLog (s - r) v : ℝ) ^ 4) + 1) *
          ((C * (s + 1 + iterLog (s - r + 1) v) : ℕ) : ℝ) *
          exp (-(Section09.a₀ * ((C * (s + 1 + iterLog (s - r + 1) v) : ℕ) : ℝ))) ≤
        targetProb r / 10000 := by
  obtain ⟨C, hC, hcc⟩ := constant_choice (A₀ := 4010) (b₀ := 1) (by norm_num) a₀_pos
    (by norm_num) (show (0 : ℝ) < 1 / 200 by norm_num)
  refine ⟨C, hC, fun s r v hrs => ?_⟩
  have h29 := hcc s (s - r) v (by omega)
  rw [Real.rpow_one] at h29
  have hle : (1 / 200 : ℝ) * (1000 : ℝ)⁻¹ ^ s / 10000 ≤ targetProb r / 10000 := by
    unfold targetProb
    have : (1000 : ℝ)⁻¹ ^ s ≤ (1000 : ℝ)⁻¹ ^ r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h1 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 200)
    linarith
  exact h29.trans hle

/-- **`hsum` along the chain.** If the stopping + counting failure at depth `r` is at most the (23)
bound (as the `*_fail_le` lemmas provide), it is at most `p/10000` for every `p ≥ targetProb r`. -/
theorem hsum_of_depth {C : ℕ}
    (hC : ∀ (s r v : ℕ), r < s →
      4010 * (((iterLog (s - r) v : ℝ) ^ 4) + 1) *
          ((C * (s + 1 + iterLog (s - r + 1) v) : ℕ) : ℝ) *
          exp (-(Section09.a₀ * ((C * (s + 1 + iterLog (s - r + 1) v) : ℕ) : ℝ))) ≤
        targetProb r / 10000)
    {s r v : ℕ} (hrs : r < s) {X : ℝ≥0∞}
    (hX : X ≤ ENNReal.ofReal (4010 * (((iterLog (s - r) v : ℝ) ^ 4) + 1) *
          ((C * (s + 1 + iterLog (s - r + 1) v) : ℕ) : ℝ) *
          exp (-(Section09.a₀ * ((C * (s + 1 + iterLog (s - r + 1) v) : ℕ) : ℝ)))))
    {p : ℝ} (hp : targetProb r ≤ p) : X ≤ ENNReal.ofReal (p / 10000) :=
  hX.trans (ENNReal.ofReal_le_ofReal ((hC s r v hrs).trans (by linarith)))

/-- `R = L_{s−r}(v)⁴ ≥ 1` at depths `r < s`. -/
lemma one_le_R {s r : ℕ} (hrs : r < s) (v : ℕ) : (1 : ℝ) ≤ (iterLog (s - r) v : ℝ) ^ 4 := by
  have h2 : (2 : ℝ) ≤ iterLog (s - r) v := by exact_mod_cast iterLog_two_le (by omega) v
  have : (1 : ℝ) ≤ (iterLog (s - r) v : ℝ) := by linarith
  exact one_le_pow₀ this

/-- `K = C(s+1+L_{s−r+1}(v)) ≥ 1`. -/
lemma one_le_K {C : ℕ} (hC : 1000 ≤ C) (s r v : ℕ) :
    1 ≤ C * (s + 1 + iterLog (s - r + 1) v) := by
  have : 1 ≤ s + 1 + iterLog (s - r + 1) v := by omega
  nlinarith

/-- **The guarantee chain through Theorem 9.9 (slot form).** With the constant of `depth_fail`,
at each depth `r < s`:
* `hfail`: stopping + counting failure `Es r + Ec r` is at most the (23) bound with
  `R = L_{s−r}(v_r)⁴`, `K = C(s+1+L_{s−r+1}(v_r))` (the `*_fail_le` lemmas give this from
  `markov_15`'s stopping bound);
* `hcond`: the slot closure — whenever that failure is at most `g r/10000`, the conditional
  success is at least `g r/200 − g r/10000` (the conclusion of `cut_closure` /
  `marked49_closure` / `marked74_closure`, read as a real number);
* `havoid`, `hcap`, `hsucc`: avoidance `≥ .998`, cap failure `≤ g r/10000`, and the composition
  `avoid · conditional − cap ≤ g (r+1)` over initial-tree histories.
Then `g r ≥ targetProb r = (1/200)·1000^{−r}` for every `r ≤ s`. -/
theorem closure_chain :
    ∃ C : ℕ, 1000 ≤ C ∧ ∀ (s : ℕ) (v : ℕ → ℕ) (g sc avoid cap : ℕ → ℝ) (Es Ec : ℕ → ℝ≥0∞),
      1 / 200 ≤ g 0 →
      (∀ r, r < s → Es r + Ec r ≤
        ENNReal.ofReal (4010 * (((iterLog (s - r) (v r) : ℝ) ^ 4) + 1) *
          ((C * (s + 1 + iterLog (s - r + 1) (v r)) : ℕ) : ℝ) *
          exp (-(Section09.a₀ * ((C * (s + 1 + iterLog (s - r + 1) (v r)) : ℕ) : ℝ))))) →
      (∀ r, r < s → Es r + Ec r ≤ ENNReal.ofReal (g r / 10000) →
        g r / 200 - g r / 10000 ≤ sc r) →
      (∀ r, r < s → 998 / 1000 ≤ avoid r) →
      (∀ r, r < s → cap r ≤ g r / 10000) →
      (∀ r, r < s → avoid r * sc r - cap r ≤ g (r + 1)) →
      ∀ r, r ≤ s → targetProb r ≤ g r := by
  obtain ⟨C, hC, hdepth⟩ := depth_fail
  refine ⟨C, hC, fun s v g sc avoid cap Es Ec hbase hfail hcond havoid hcap hsucc => ?_⟩
  intro r hr
  induction r with
  | zero => simpa [targetProb] using hbase
  | succ r ih =>
    have ih' := ih (by omega)
    have hrs : r < s := by omega
    have hgpos : 0 < g r := lt_of_lt_of_le (targetProb_pos r) ih'
    have hsum := hsum_of_depth hdepth hrs (hfail r hrs) ih'
    have hsc := hcond r hrs hsum
    have htot := Section09.theorem_9_9_total hgpos (havoid r hrs) hsc (hcap r hrs)
    have hnext := hsucc r hrs
    rw [targetProb_succ]
    linarith

end ExactMinCut.Section10

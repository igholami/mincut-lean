import Mathlib
import ExactMinCut.Section09.CountSampler
import ExactMinCut.Section08.CellSplitting
import ExactMinCut.Probability.PoissonSummation

/-!
# §8.2 occurrence generation: bit readers, exact laws and expected bits

Paper reference: §8.2 ("Generating rounded occurrences"): for each group `E_f`, Lemma 8.2 with
denominator `κ_f` gives every original edge `a` an independent count `Pois(L c_a/κ_f)`; for each
occurrence, independently, `P[r = j] = 2^{−j−1}` and `k` uniform in `{D+1, …, 2D}`; "sampling the
dyadic interval uses constant expected fair-bit work, and sampling `k` by binary rejection uses
`O(log(K+1))` expected bits".

This file gives the sampler as *bit readers* in the framework of `Section09/CountSampler.lean`
(`Reader`, `HasLaw`, `EBits`).

* `bitsR b`: `b` fair bits read as a binary number (most significant first); law uniform on
  `[0, 2^b)` (`hasLaw_bitsR`), exactly `b` bits (`EBits_bitsR`).
* `unifR b D`: **binary rejection** — repeat `bitsR b` until the value is `< D`; law uniform on
  `[0, D)` (`hasLaw_unifR`), at most `2b` expected bits when `D ≤ 2^b ≤ 2D` (`EBits_unifR`).
* `cellR b D`: the occurrence cell `(r, k)`: `r = geomR` (`P[r = j] = 2^{−j−1}`), then
  `k = D + 1 + u`, `u = unifR b D`. Law `cellPMF D` (`hasLaw_cellR`):
  `cellPMF D (r, k) = 2^{−r−1}/D` for `D + 1 ≤ k ≤ 2D`, else `0` (`cellPMF_apply`); truncated at
  `r < R` with the rest lumped it is exactly `cellProb R D` of `CellSplitting.lean`
  (`cellPMF_trunc`). Expected bits `≤ 2 + 2b` (`EBits_cellR`).
* `repR r n`: `n` independent runs of `r`; law `iidPMF μ n` with
  `iidPMF μ n l = [l.length = n] ∏_{x ∈ l} μ x` (`iidPMF_apply`).
* `edgeR y d b D`: one original edge: a count `N ← ratioPoisR y d` (Lemma 4.3, law `Po(y/d)`),
  then `N` independent cells. Law `edgeLaw m D = Po(m) >>= iid cells` (`hasLaw_edgeR`); expected
  bits `≤ 9 y/d + 11 + (y/d)(2 + 2b)` (`EBits_edgeR`).
* `genFrom y d b D i k`: edges `i, …, i + k − 1` in order. Law `genLaw m D i k` with
  `genLaw m D i k L = [L.length = k] ∏_{j<k} edgeLaw (m (i+j)) D (L_j)` (`genLaw_apply`):
  **independent edges, each with an independent Poisson count and i.i.d. cells**. Expected bits
  `≤ ∑_{j<k} (9 m_{i+j} + 11 + m_{i+j}(2 + 2b))` (`EBits_genFrom`), i.e. `O(m + E[N] log K)` with
  `E[N] = ∑ m_j` (`edgeLaw_mean_count`).
* `evts i L`: the flat event list `(edge id, r, k)` in the order written by the machine program.
-/

namespace ExactMinCut.Section08.GenSampler

open MeasureTheory ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section05
  ExactMinCut.Probability ExactMinCut.Section09.CountSampler
  ExactMinCut.Section09.CountSampler.Reader
open scoped ENNReal NNReal

noncomputable section

/-! ### One fair bit, and `b` fair bits -/

/-- One fair bit. -/
def bitR : Reader Bool := fun ω => some (ω 0, 1)

lemma det_bitR : bitR.Det := by
  intro ω ω' a n h hag
  simp only [bitR, Option.some.injEq, Prod.mk.injEq] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨(hag 0 one_pos).symm, rfl⟩

theorem hasLaw_bitR : bitR.HasLaw (PMF.uniformOfFintype Bool) := by
  refine ⟨det_bitR, fun b => ?_⟩
  have hset : bitR.Out b = {ω | ∀ i < 1, ω (0 + i) = (fun _ => b) i} := by
    ext ω
    simp only [Out, bitR, Option.some.injEq, Prod.mk.injEq, Set.mem_ofPred_eq, Nat.lt_one_iff,
      forall_eq, zero_add]
    constructor
    · rintro ⟨n, h, -⟩; exact h
    · intro h; exact ⟨1, h, rfl⟩
  rw [hset, coins_prefix_cylinder, PMF.uniformOfFintype_apply]
  simp

lemma EBits_bitR : EBits bitR = 1 := by
  simp [EBits, bits, bitR]

/-- `b` fair bits as a binary number, most significant first. -/
def bitsR : ℕ → Reader ℕ
  | 0 => pure 0
  | b + 1 => bind (bitsR b) fun u => map (fun x : Bool => 2 * u + bitNat x) bitR

/-- The uniform law on `[0, 2^b)`. -/
def bitsPMF (b : ℕ) : PMF ℕ := PMF.uniformOfFinset (Finset.range (2 ^ b)) (show (Finset.range (2 ^ b)).Nonempty from ⟨0, by simp⟩)

lemma bitsPMF_apply (b v : ℕ) : bitsPMF b v = if v < 2 ^ b then (2⁻¹ : ℝ≥0∞) ^ b else 0 := by
  rw [bitsPMF, PMF.uniformOfFinset_apply]
  simp only [Finset.mem_range, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

lemma bitsPMF_succ (b : ℕ) :
    (bitsPMF b).bind (fun u => (PMF.uniformOfFintype Bool).map (fun x : Bool => 2 * u + bitNat x))
      = bitsPMF (b + 1) := by
  ext v
  rw [PMF.bind_apply, tsum_eq_single (v / 2)]
  · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool, bitsPMF_apply, bitsPMF_apply]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, bitNat]
    have hlt : v / 2 < 2 ^ b ↔ v < 2 ^ (b + 1) := by
      rw [pow_succ, Nat.div_lt_iff_lt_mul (by norm_num)]
    split_ifs <;> (try omega) <;> (try contradiction) <;> simp [pow_succ]
  · intro u hu
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have e1 : v ≠ 2 * u + bitNat true := by simp [bitNat]; omega
    have e2 : v ≠ 2 * u + bitNat false := by simp [bitNat]; omega
    simp [e1, e2]

theorem hasLaw_bitsR : ∀ b, (bitsR b).HasLaw (bitsPMF b)
  | 0 => (hasLaw_pure 0).congr (by
      ext v; rw [bitsPMF_apply, PMF.pure_apply]; by_cases hv : v = 0 <;> simp [hv])
  | b + 1 => (hasLaw_bind (hasLaw_bitsR b) fun u => hasLaw_map _ hasLaw_bitR).congr
      (bitsPMF_succ b)

theorem EBits_bitsR : ∀ b, EBits (bitsR b) = b
  | 0 => by simp [bitsR, EBits_pure]
  | b + 1 => by
    rw [bitsR, EBits_bind (g := fun u => map (fun x : Bool => 2 * u + bitNat x) bitR)
      (hasLaw_bitsR b) (fun u => (hasLaw_map _ hasLaw_bitR).1)]
    simp_rw [EBits_map _ hasLaw_bitR, EBits_bitR]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, EBits_bitsR b]
    push_cast; rfl

/-! ### Binary rejection: uniform on `[0, D)` -/

/-- One round: `b` bits, accepted if the value is `< D`. -/
def unifRound (b D : ℕ) : Reader (Option ℕ) :=
  map (fun u => if u < D then some u else none) (bitsR b)

/-- **Binary rejection.** -/
def unifR (b D : ℕ) : Reader ℕ := untilSome (unifRound b D)

/-- The uniform law on `[0, D)`. -/
def unifPMF (D : ℕ) [NeZero D] : PMF ℕ :=
  PMF.uniformOfFinset (Finset.range D)
    (show (Finset.range D).Nonempty from ⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne D)]⟩)

lemma unifPMF_apply (D : ℕ) [NeZero D] (u : ℕ) :
    unifPMF D u = if u < D then (D : ℝ≥0∞)⁻¹ else 0 := by
  rw [unifPMF, PMF.uniformOfFinset_apply]; simp

/-- The law of one round. -/
def roundLaw (b D : ℕ) : PMF (Option ℕ) := (bitsPMF b).map fun u => if u < D then some u else none

lemma roundLaw_some {b D : ℕ} (hD : D ≤ 2 ^ b) (a : ℕ) :
    roundLaw b D (some a) = if a < D then (2⁻¹ : ℝ≥0∞) ^ b else 0 := by
  rw [roundLaw, PMF.map_apply, tsum_eq_single a]
  · by_cases ha : a < D
    · simp [ha, bitsPMF_apply, show a < 2 ^ b by omega]
    · simp [ha]
  · intro u hu
    by_cases hu' : u < D <;> simp [hu', Ne.symm hu]

lemma one_sub_roundLaw_none {b D : ℕ} (hD : D ≤ 2 ^ b) :
    1 - roundLaw b D none = D * (2⁻¹ : ℝ≥0∞) ^ b := by
  have hs := (roundLaw b D).tsum_coe
  rw [tsum_option] at hs
  have hsome : ∑' a, roundLaw b D (some a) = D * (2⁻¹ : ℝ≥0∞) ^ b := by
    simp_rw [roundLaw_some hD]
    rw [tsum_eq_sum (s := Finset.range D) (fun a ha => by simp at ha; simp [show ¬ a < D by omega])]
    rw [Finset.sum_congr rfl (fun a ha => by simp at ha; simp [ha] : ∀ a ∈ Finset.range D,
      (if a < D then (2⁻¹ : ℝ≥0∞) ^ b else 0) = (2⁻¹ : ℝ≥0∞) ^ b)]
    simp
  rw [← hsome, ← hs, ENNReal.add_sub_cancel_left (PMF.apply_ne_top _ _)]

theorem hasLaw_unifRound (b D : ℕ) : (unifRound b D).HasLaw (roundLaw b D) :=
  hasLaw_map _ (hasLaw_bitsR b)

theorem hasLaw_unifR {b D : ℕ} [NeZero D] (hD : D ≤ 2 ^ b) : (unifR b D).HasLaw (unifPMF D) := by
  refine hasLaw_untilSome (hasLaw_unifRound b D) _ fun a => ?_
  rw [one_sub_roundLaw_none hD, roundLaw_some hD, unifPMF_apply]
  have hq0 : (2⁻¹ : ℝ≥0∞) ^ b ≠ 0 := by simp
  have hqt : (2⁻¹ : ℝ≥0∞) ^ b ≠ ⊤ := by simp
  split_ifs
  · rw [ENNReal.mul_inv (Or.inl (by simp [NeZero.ne D])) (Or.inl (by simp)), mul_assoc,
      ENNReal.inv_mul_cancel hq0 hqt, mul_one]
  · simp

lemma EBits_unifRound (b D : ℕ) : EBits (unifRound b D) = b := by
  rw [unifRound, EBits_map _ (hasLaw_bitsR b), EBits_bitsR]

/-- **Binary rejection, cost:** at most `2b` expected bits when `D ≤ 2^b ≤ 2D`. -/
theorem EBits_unifR {b D : ℕ} [NeZero D] (hD : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D) :
    EBits (unifR b D) ≤ 2 * b := by
  refine (EBits_untilSome (hasLaw_unifRound b D) (hasLaw_unifR hD)).trans ?_
  rw [EBits_unifRound, one_sub_roundLaw_none hD, mul_comm (2 : ℝ≥0∞)]
  gcongr
  rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  have : ((2 ^ b : ℕ) : ℝ≥0∞) ≤ ((2 * D : ℕ) : ℝ≥0∞) := by exact_mod_cast hD2
  push_cast at this
  calc (2⁻¹ : ℝ≥0∞) * 2 ^ b ≤ 2⁻¹ * (2 * (D : ℝ≥0∞)) := by gcongr
    _ = D := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-! ### One occurrence: the cell `(r, k)` -/

/-- The cell of one occurrence: `r` geometric, then `k = D + 1 + u`, `u` uniform on `[0, D)`. -/
def cellR (b D : ℕ) : Reader (ℕ × ℕ) :=
  bind geomR fun r => map (fun u => (r, D + 1 + u)) (unifR b D)

/-- The §8.2 occurrence law: `P[r = j] = 2^{−j−1}`, `k` uniform in `{D+1, …, 2D}`, independent. -/
def cellPMF (D : ℕ) [NeZero D] : PMF (ℕ × ℕ) :=
  geomPMF.bind fun r => (unifPMF D).map fun u => (r, D + 1 + u)

theorem hasLaw_cellR {b D : ℕ} [NeZero D] (hD : D ≤ 2 ^ b) : (cellR b D).HasLaw (cellPMF D) :=
  hasLaw_bind hasLaw_geomR fun _ => hasLaw_map _ (hasLaw_unifR hD)

/-- **The cell law, explicitly:** `P[(r, k)] = 2^{−r−1} · (1/D)` for `D + 1 ≤ k ≤ 2D`. -/
theorem cellPMF_apply (D : ℕ) [NeZero D] (r k : ℕ) :
    cellPMF D (r, k) = if D + 1 ≤ k ∧ k ≤ 2 * D then (2⁻¹ : ℝ≥0∞) ^ (r + 1) * (D : ℝ≥0∞)⁻¹
      else 0 := by
  rw [cellPMF, PMF.bind_apply, tsum_eq_single r]
  · rw [PMF.map_apply, geomPMF_apply]
    by_cases hk : D + 1 ≤ k ∧ k ≤ 2 * D
    · rw [ite_eq_left hk, tsum_eq_single (k - (D + 1))]
      · rw [ite_eq_left (by ext <;> simp; omega), unifPMF_apply, ite_eq_left (by omega)]
      · intro u hu
        rw [ite_eq_right]; intro h; simp only [Prod.mk.injEq] at h; omega
    · rw [ite_eq_right hk]
      convert mul_zero _
      refine ENNReal.tsum_eq_zero.2 fun u => ?_
      split_ifs with h
      · rw [unifPMF_apply, ite_eq_right]; simp only [Prod.mk.injEq] at h; omega
      · rfl
  · intro r' hr'
    rw [PMF.map_apply]
    convert mul_zero _
    refine ENNReal.tsum_eq_zero.2 fun u => ?_
    rw [ite_eq_right]; intro h; simp only [Prod.mk.injEq] at h; exact hr' h.1.symm

theorem EBits_cellR {b D : ℕ} [NeZero D] (hD : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D) :
    EBits (cellR b D) ≤ 2 + 2 * b := by
  rw [cellR, EBits_bind (g := fun r => map (fun u => (r, D + 1 + u)) (unifR b D)) hasLaw_geomR
    (fun _ => (hasLaw_map _ (hasLaw_unifR hD)).1), EBits_geomR]
  simp_rw [EBits_map _ (hasLaw_unifR hD)]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  gcongr
  exact EBits_unifR hD hD2

/-! ### Truncation to the cells of `CellSplitting.lean` -/

/-- The cell of `CellSplitting.lean`: `some (r, k − D − 1)` for `r < R`, `D < k ≤ 2D`; else `none`. -/
def cellTrunc (R D : ℕ) (c : ℕ × ℕ) : Cell R D :=
  if h : c.1 < R ∧ D + 1 ≤ c.2 ∧ c.2 ≤ 2 * D then some (⟨c.1, h.1⟩, ⟨c.2 - (D + 1), by omega⟩)
  else none

lemma toReal_cellPMF (D : ℕ) [NeZero D] (r k : ℕ) (hk : D + 1 ≤ k ∧ k ≤ 2 * D) :
    (cellPMF D (r, k)).toReal = (1 / 2 : ℝ) ^ (r + 1) / D := by
  rw [cellPMF_apply, ite_eq_left hk, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

/-- **The occurrence law is the cell law `cellProb` of Lemma 8.3:** truncating `r` at `R` (levels
`r ≥ R` lumped into `none`), the occurrence falls in cell `c` with probability exactly
`cellProb R D c`. -/
theorem cellPMF_trunc (R D : ℕ) [NeZero D] (c : Cell R D) :
    ((cellPMF D).map (cellTrunc R D) c).toReal = cellProb R D c := by
  have hDpos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  -- the `some` cells
  have hsome : ∀ (j : Fin R) (k : Fin D),
      ((cellPMF D).map (cellTrunc R D) (some (j, k))).toReal = cellProb R D (some (j, k)) := by
    intro j k
    rw [PMF.map_apply, tsum_eq_single ((j : ℕ), D + 1 + (k : ℕ))]
    · rw [ite_eq_left, toReal_cellPMF D _ _ (by omega)]
      · rfl
      · simp only [cellTrunc]
        rw [dite_eq_left ⟨j.2, by omega, by omega⟩]
        congr 2
        exact Fin.ext (by simp)
    · rintro ⟨r, k'⟩ hne
      rw [ite_eq_right]
      intro h
      simp only [cellTrunc] at h
      split_ifs at h with hc
      · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h
        exact hne (Prod.ext h.1.symm (by simp at h ⊢; omega))
  cases c with
  | some p => exact hsome p.1 p.2
  | none =>
    have h1 : ∑ c : Cell R D, ((cellPMF D).map (cellTrunc R D) c).toReal = 1 := by
      have ht := ((cellPMF D).map (cellTrunc R D)).tsum_coe
      rw [tsum_fintype] at ht
      rw [← ENNReal.toReal_sum (fun c _ => PMF.apply_ne_top _ c), ht, ENNReal.toReal_one]
    have h2 := cellProb_sum R D hDpos
    rw [Fintype.sum_option] at h1 h2
    have : ∑ p : Fin R × Fin D, ((cellPMF D).map (cellTrunc R D) (some p)).toReal =
        ∑ p : Fin R × Fin D, cellProb R D (some p) :=
      Finset.sum_congr rfl fun p _ => hsome p.1 p.2
    linarith

/-! ### Independent repetitions -/

/-- `n` independent runs of `r` (first run first). -/
def repR {α : Type} (r : Reader α) : ℕ → Reader (List α)
  | 0 => pure []
  | n + 1 => bind r fun a => map (a :: ·) (repR r n)

/-- The law of `n` independent draws from `μ`. -/
def iidPMF {α : Type} (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => μ.bind fun a => (iidPMF μ n).map (a :: ·)

theorem hasLaw_repR {α : Type} [Countable α] {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ) :
    ∀ n, (repR r n).HasLaw (iidPMF μ n)
  | 0 => hasLaw_pure []
  | n + 1 => hasLaw_bind hr fun _ => hasLaw_map _ (hasLaw_repR hr n)

/-- `iidPMF μ n l = [l.length = n] ∏_{x ∈ l} μ x`. -/
theorem iidPMF_apply {α : Type} (μ : PMF α) :
    ∀ n l, iidPMF μ n l = if l.length = n then (l.map μ).prod else 0
  | 0, l => by cases l <;> simp [iidPMF]
  | n + 1, l => by
    rw [iidPMF, PMF.bind_apply]
    cases l with
    | nil =>
      simp only [List.length_nil, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]
      refine ENNReal.tsum_eq_zero.2 fun a => ?_
      rw [PMF.map_apply]
      convert mul_zero _
      exact ENNReal.tsum_eq_zero.2 fun l => by simp
    | cons x l =>
      rw [tsum_eq_single x]
      · rw [PMF.map_apply, tsum_eq_single l]
        · simp only [↓reduceIte, iidPMF_apply μ n l, List.length_cons, Nat.add_right_cancel_iff,
            List.map_cons, List.prod_cons]
          split_ifs <;> simp
        · intro l' hl'; simp [Ne.symm hl']
      · intro a ha
        rw [PMF.map_apply]
        convert mul_zero _
        exact ENNReal.tsum_eq_zero.2 fun l' => by simp [Ne.symm ha]

theorem EBits_repR {α : Type} [Countable α] {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ)
    {c : ℝ≥0∞} (hc : EBits r ≤ c) : ∀ n, EBits (repR r n) ≤ n * c
  | 0 => by simp [repR, EBits_pure]
  | n + 1 => by
    rw [repR, EBits_bind (g := fun a => map (a :: ·) (repR r n)) hr
      (fun _ => (hasLaw_map _ (hasLaw_repR hr n)).1)]
    simp_rw [EBits_map _ (hasLaw_repR hr n)]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc EBits r + EBits (repR r n) ≤ c + n * c := add_le_add hc (EBits_repR hr hc n)
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * c := by push_cast; ring

lemma repR_length {α : Type} {r : Reader α} :
    ∀ n (ω : ℕ → Bool) (l : List α) (k : ℕ), repR r n ω = some (l, k) → l.length = n
  | 0, ω, l, k, h => by
    simp only [repR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, ω, l, k, h => by
    obtain ⟨a, k1, k2, -, h2, -⟩ := bind_eq_some.1 h
    obtain ⟨l', h3, rfl⟩ := map_eq_some.1 h2
    rw [List.length_cons, repR_length n _ l' k2 h3]

/-! ### The mean of a Poisson count -/

lemma pois_mean (m : ℝ≥0) : ∑' j, poisPMF m j * (j : ℝ≥0∞) = m := by
  have hs : HasSum (fun j : ℕ => (j : ℝ) * pp m j) m := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    have := (hasSum_pp m.coe_nonneg).mul_left (m : ℝ)
    rw [mul_one] at this
    refine this.congr_fun fun x => ?_
    have := pp_succ m x
    push_cast at this ⊢
    linarith
  have e : ∀ j, poisPMF m j * (j : ℝ≥0∞) = ENNReal.ofReal ((j : ℝ) * pp m j) := fun j => by
    rw [poisPMF_apply, ENNReal.ofReal_mul (Nat.cast_nonneg j), mul_comm, ENNReal.ofReal_natCast]
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (Nat.cast_nonneg j)
    (pp_nonneg m.coe_nonneg j)) hs.summable, hs.tsum_eq, ENNReal.ofReal_coe_nnreal]

/-! ### One original edge -/

/-- One original edge: a count `Po(y/d)` (Lemma 4.3), then that many independent cells. -/
def edgeR (y d : ℝ) (b D : ℕ) : Reader (List (ℕ × ℕ)) :=
  bind (ratioPoisR y d) (repR (cellR b D))

/-- The §8.2 law of one original edge with mean `m`: `N ∼ Po(m)`, then `N` i.i.d. cells. -/
def edgeLaw (m : ℝ≥0) (D : ℕ) [NeZero D] : PMF (List (ℕ × ℕ)) :=
  (poisPMF m).bind (iidPMF (cellPMF D))

theorem hasLaw_edgeR {y d : ℝ} (hy : 0 ≤ y) (hd : 0 < d) (m : ℝ≥0) (hm : (m : ℝ) = y / d)
    {b D : ℕ} [NeZero D] (hD : D ≤ 2 ^ b) : (edgeR y d b D).HasLaw (edgeLaw m D) :=
  hasLaw_bind (hasLaw_ratioPoisR hy hd m hm) (hasLaw_repR (hasLaw_cellR hD))

/-- **Explicit law of one edge:** a list `l` of `N` cells has probability
`Po_m(N) · ∏_{c ∈ l} cellPMF c`. -/
theorem edgeLaw_apply (m : ℝ≥0) (D : ℕ) [NeZero D] (l : List (ℕ × ℕ)) :
    edgeLaw m D l = poisPMF m l.length * (l.map (cellPMF D)).prod := by
  rw [edgeLaw, PMF.bind_apply, tsum_eq_single l.length]
  · rw [iidPMF_apply, ite_eq_left rfl]
  · intro n hn; rw [iidPMF_apply, ite_eq_right (Ne.symm hn), mul_zero]

/-- The number of occurrences of an edge is `Po(m)`. -/
theorem edgeLaw_count (m : ℝ≥0) (D : ℕ) [NeZero D] :
    (edgeLaw m D).map List.length = poisPMF m := by
  rw [edgeLaw, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (poisPMF m)]
  congr 1
  funext n
  ext l
  rw [PMF.map_apply, PMF.pure_apply]
  have key : ∀ n, (iidPMF (cellPMF D) n).map List.length = PMF.pure n := by
    intro n
    induction n with
    | zero => simp [iidPMF, PMF.pure_map]
    | succ n ih =>
      rw [iidPMF, PMF.map_bind]
      simp_rw [PMF.map_comp]
      have : ∀ a : ℕ × ℕ, (iidPMF (cellPMF D) n).map (List.length ∘ (a :: ·)) =
          PMF.pure (n + 1) := by
        intro a
        rw [show (List.length ∘ (a :: ·)) = (· + 1) ∘ List.length from rfl, ← PMF.map_comp, ih,
          PMF.pure_map]
      simp_rw [this, PMF.bind_const]
  have := congrArg (fun μ => μ l) (key n)
  simp only [PMF.map_apply, PMF.pure_apply] at this
  rw [this]

theorem EBits_edgeR {y d : ℝ} (hy : 0 ≤ y) (hd : 0 < d) {b D : ℕ} [NeZero D] (hD : D ≤ 2 ^ b)
    (hD2 : 2 ^ b ≤ 2 * D) :
    EBits (edgeR y d b D) ≤ 9 * ENNReal.ofReal (y / d) + 11 + ENNReal.ofReal (y / d) * (2 + 2 * b) := by
  set m : ℝ≥0 := (y / d).toNNReal
  have hm : (m : ℝ) = y / d := Real.coe_toNNReal _ (div_nonneg hy hd.le)
  rw [edgeR, EBits_bind (hasLaw_ratioPoisR hy hd m hm)
    (fun n => (hasLaw_repR (hasLaw_cellR hD) n).1)]
  gcongr
  · exact EBits_ratioPoisR hy hd
  · calc ∑' n, poisPMF m n * EBits (repR (cellR b D) n)
          ≤ ∑' n, poisPMF m n * ((n : ℝ≥0∞) * (2 + 2 * b)) := by
            gcongr with n; exact EBits_repR (hasLaw_cellR hD) (EBits_cellR hD hD2) n
        _ = ENNReal.ofReal (y / d) * (2 + 2 * b) := by
            simp_rw [← mul_assoc]
            rw [ENNReal.tsum_mul_right, pois_mean, ← hm, ENNReal.ofReal_coe_nnreal]

/-! ### All edges -/

/-- Edges `i, …, i + k − 1` in order; edge `j` has count mean `y j / d j`. -/
def genFrom (y d : ℕ → ℝ) (b D : ℕ) : ℕ → ℕ → Reader (List (List (ℕ × ℕ)))
  | _, 0 => pure []
  | i, k + 1 => bind (edgeR (y i) (d i) b D) fun l => map (l :: ·) (genFrom y d b D (i + 1) k)

/-- The §8.2 law of edges `i, …, i + k − 1`. -/
def genLaw (m : ℕ → ℝ≥0) (D : ℕ) [NeZero D] : ℕ → ℕ → PMF (List (List (ℕ × ℕ)))
  | _, 0 => PMF.pure []
  | i, k + 1 => (edgeLaw (m i) D).bind fun l => (genLaw m D (i + 1) k).map (l :: ·)

theorem hasLaw_genFrom {y d : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j) (m : ℕ → ℝ≥0)
    (hm : ∀ j, (m j : ℝ) = y j / d j) {b D : ℕ} [NeZero D] (hD : D ≤ 2 ^ b) :
    ∀ k i, (genFrom y d b D i k).HasLaw (genLaw m D i k)
  | 0, _ => hasLaw_pure []
  | k + 1, i => hasLaw_bind (hasLaw_edgeR (hy i) (hd i) (m i) (hm i) hD) fun _ =>
      hasLaw_map _ (hasLaw_genFrom hy hd m hm hD k (i + 1))

/-- **§8.2 law, explicitly: independent edges.** The per-edge outputs `L_0, …, L_{k−1}` have
probability `∏_j edgeLaw (m (i+j)) D (L_j)`, and each factor is
`Po_{m}(|L_j|) · ∏_{c ∈ L_j} cellPMF D c` (`edgeLaw_apply`). -/
theorem genLaw_apply (m : ℕ → ℝ≥0) (D : ℕ) [NeZero D] :
    ∀ k i L, genLaw m D i k L =
      if L.length = k then ∏ j ∈ Finset.range k, edgeLaw (m (i + j)) D (L.getD j []) else 0
  | 0, i, L => by cases L <;> simp [genLaw]
  | k + 1, i, L => by
    rw [genLaw, PMF.bind_apply]
    cases L with
    | nil =>
      simp only [List.length_nil, Nat.right_eq_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]
      refine ENNReal.tsum_eq_zero.2 fun a => ?_
      rw [PMF.map_apply]
      convert mul_zero _
      exact ENNReal.tsum_eq_zero.2 fun l => by simp
    | cons l L =>
      rw [tsum_eq_single l]
      · rw [PMF.map_apply, tsum_eq_single L]
        · simp only [↓reduceIte, genLaw_apply m D k (i + 1) L, List.length_cons,
            Nat.add_right_cancel_iff]
          rw [Finset.prod_range_succ']
          split_ifs
          · simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
            rw [mul_comm]
            congr 1
            exact Finset.prod_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by ring]
          · simp
        · intro l' hl'; simp [Ne.symm hl']
      · intro a ha
        rw [PMF.map_apply]
        convert mul_zero _
        exact ENNReal.tsum_eq_zero.2 fun l' => by simp [Ne.symm ha]

/-- **Expected bits of the generation:** `≤ ∑_j (9 m_j + 11 + m_j (2 + 2b))`. -/
theorem EBits_genFrom {y d : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j) (hd : ∀ j, 0 < d j) {b D : ℕ} [NeZero D]
    (hD : D ≤ 2 ^ b) (hD2 : 2 ^ b ≤ 2 * D) :
    ∀ k i, EBits (genFrom y d b D i k) ≤ ∑ j ∈ Finset.range k,
      (9 * ENNReal.ofReal (y (i + j) / d (i + j)) + 11 +
        ENNReal.ofReal (y (i + j) / d (i + j)) * (2 + 2 * b))
  | 0, i => by simp [genFrom, EBits_pure]
  | k + 1, i => by
    set m : ℕ → ℝ≥0 := fun j => (y j / d j).toNNReal
    have hm : ∀ j, (m j : ℝ) = y j / d j := fun j => Real.coe_toNNReal _ (div_nonneg (hy j) (hd j).le)
    rw [genFrom, EBits_bind (g := fun l => map (l :: ·) (genFrom y d b D (i + 1) k))
      (hasLaw_edgeR (hy i) (hd i) (m i) (hm i) hD)
      (fun _ => (hasLaw_map _ (hasLaw_genFrom hy hd m hm hD k (i + 1))).1)]
    simp_rw [EBits_map _ (hasLaw_genFrom hy hd m hm hD k (i + 1))]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Finset.sum_range_succ',
      add_comm (EBits _)]
    refine add_le_add ?_ ?_
    · refine (EBits_genFrom hy hd hD hD2 k (i + 1)).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun j _ => by rw [show i + 1 + j = i + (j + 1) by ring]
    · simpa using EBits_edgeR (hy i) (hd i) hD hD2

/-! ### The flat event list -/

/-- The events `(edge id, r, k)`, edge by edge, starting at edge id `i`. -/
def evts : ℕ → List (List (ℕ × ℕ)) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | i, l :: L => l.map (fun c => (i, c.1, c.2)) ++ evts (i + 1) L

end

end ExactMinCut.Section08.GenSampler

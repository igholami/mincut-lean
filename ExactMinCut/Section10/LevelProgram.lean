import Mathlib
import ExactMinCut.Section09.CountSamplerProgram
import ExactMinCut.Section09.ProcessProgramUF
import ExactMinCut.Section05.CappedSampling
import ExactMinCut.Model.Programs.BoruvkaStep
import ExactMinCut.Section09.GuaranteeTransfer

/-!
# One level of the §10 recursion on the machine: index, process, selected forest

Paper reference: §8.2/§9.5 and §10: a recursive step runs the §8–9 process, picks the recursion
index `I` **uniformly** in `{0, …, K−1}`, and contracts the forest selected at that index (the
law of the step is `stepLaw`/`outerLaw` in `Section10/Step_Law.lean`, whose probabilities are
`E_hist[(1/K) ∑_{i<K} …]`, `stepLaw_real`).

**The uniform index, bit level** (reader framework of `Section09/CountSampler.lean`):
* `valB B ω`: the value of the first `B` bits; every `v < 2^B` has probability `2^{-B}`
  (`valB_eq_iff`, `coins_valB`).
* `roundU K B`: read `B` bits, accept the value if `< K` (`hasLaw_roundU`);
  `uniformU K B = untilSome (roundU K B)` has **exactly the uniform law on `{0, …, K−1}`**
  (`hasLaw_uniformU`, `1 ≤ K ≤ 2^B`) and reads `≤ B (K 2^{-B})^{-1}` bits in expectation
  (`EBits_uniformU`).

**The uniform index, machine** (`uniProg`: registers `64 = K`, `65 = B`, output `60`; writes only
registers `60–63`): `uni_run` (refinement: same bits, same output, cost `≤ 40 n + 5`, frame);
`uniProg_law`: `P[uniProg outputs i] = 1/K` for `i < K`, `0` otherwise — **exactly**, no overflow
term.

**One level** (`levelProg = uniProg; procProgUF`, the union–find process program of
`Section09/ProcessProgramUF.lean`; `procProgUF_not_writes`: the process never writes registers
`≥ 60`, so the index survives):
* `levelR`/`levelLaw`: the reader of one level and its law, the **uniform index × the slot law**
  (`hasLaw_levelR`); `Ex_levelLaw`: expectations under it are
  `E_hist[(1/K) ∑_{i<K} f(i, hs)]`, the averaging form of `stepLaw_real`.
* `level_run`: per bit stream, the program halts with the index `i < K` in register `60` and a
  memory encoding `stOf G K S hs` (`EncU`).
* `level_law`: law transfer: `E_level[Q ∧ Fits] ≤ P[E_Q] + P[Bad]`, `P[E_Q] ≤ E_level[Q]`,
  `P[Bad] ≤ (E[index bits] + ∑_{k<L}(9 y_k/d_k + 11))/(2^w − 2)` (word overflow only).

**The selected forest's components** (`rootsProg`: for every vertex, the union–find root in
partition `i`, stored at `Lab + v`; `rootsProg_triple`, cost `n (14 ⌊log₂ n⌋ + 34) + O(1)`):
* `levelSel_run`: `levelSelProg = levelProg; rootsProg` halts with labels `< n` whose equality is
  **exactly connectivity by `selF G S hs M i`**, the forest the mathematical step contracts
  (`GuaranteeTransfer.selF`, via `selF_joined`), with the edge array intact.
* `levelSel_law`: the same law transfer for this event.

**Not done.** The labels are union–find roots (a quotient map onto the components of `selF`, with
values in `Fin n`), not normalised to `0, …, c−1`; the contracted edge array (the multigraph
`G.quotient π` on the components, `CQ G (selF …)`) is not written, and the output is not yet
identified with `stepLaw`'s lifted tree law `selF ∪ T` (the predecessor kernel on the quotient is
not run on the machine). The schedule tables and the initial-tree lists are inputs in memory, as
in `ProcessProgramUF`.
-/

namespace ExactMinCut.Section10.LevelProgram

open MeasureTheory ExactMinCut.Model ExactMinCut.Probability ExactMinCut.Section05
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.CountSamplerProgram
open scoped ENNReal

noncomputable section

/-! ### Binary values of bit prefixes -/

/-- `1` for a head, `0` for a tail. -/
def bitN (b : Bool) : ℕ := if b then 1 else 0

lemma bitN_le (b : Bool) : bitN b ≤ 1 := by cases b <;> simp [bitN]

/-- The value of the first `B` bits, most significant first. -/
def valB : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | B + 1, ω => 2 * valB B ω + bitN (ω B)

/-- The `i`-th of the `B` binary digits of `v`, most significant first. -/
def dig : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | B + 1, v, i => if i < B then dig B (v / 2) i else decide (v % 2 = 1)

lemma valB_lt : ∀ (B : ℕ) (ω : ℕ → Bool), valB B ω < 2 ^ B
  | 0, _ => by simp [valB]
  | B + 1, ω => by
    have := valB_lt B ω; have := bitN_le (ω B)
    simp only [valB, pow_succ]; omega

lemma valB_congr : ∀ (B : ℕ) (ω ω' : ℕ → Bool), (∀ i < B, ω i = ω' i) → valB B ω = valB B ω'
  | 0, _, _, _ => rfl
  | B + 1, ω, ω', h => by
    simp only [valB, valB_congr B ω ω' (fun i hi => h i (by omega)), h B (by omega)]

lemma valB_eq_iff : ∀ (B v : ℕ) (ω : ℕ → Bool),
    valB B ω = v ↔ v < 2 ^ B ∧ ∀ i < B, ω i = dig B v i
  | 0, v, ω => by simp [valB]; omega
  | B + 1, v, ω => by
    constructor
    · intro h
      have hu := valB_lt B ω
      have hb := bitN_le (ω B)
      have hv2 : v / 2 = valB B ω := by simp only [valB] at h; omega
      have hvm : v % 2 = bitN (ω B) := by simp only [valB] at h; omega
      obtain ⟨-, hIH⟩ := (valB_eq_iff B (valB B ω) ω).1 rfl
      refine ⟨by simp only [valB] at h; rw [pow_succ]; omega, fun i hi => ?_⟩
      by_cases hiB : i < B
      · simp only [dig, hiB, ↓reduceIte, hv2]; exact hIH i hiB
      · obtain rfl : i = B := by omega
        simp only [dig, lt_irrefl, ↓reduceIte, hvm]
        cases ω i <;> simp [bitN]
    · rintro ⟨hv, hd⟩
      have h1 := (valB_eq_iff B (v / 2) ω).2
        ⟨by rw [pow_succ] at hv; omega, fun i hi => by
          have := hd i (by omega); simpa [dig, hi] using this⟩
      have h2 : ω B = decide (v % 2 = 1) := by have := hd B (by omega); simpa [dig] using this
      simp only [valB, h1, h2]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [bitN, h] <;> omega

lemma measurableSet_valB (B v : ℕ) : MeasurableSet {ω : ℕ → Bool | valB B ω = v} :=
  measurableSet_of_dep B fun ω ω' hag h => by
    simp only [Set.mem_ofPred_eq] at h ⊢; rw [← valB_congr B ω ω' hag]; exact h

/-- **Every value below `2^B` has probability `2^{-B}`.** -/
lemma coins_valB {B v : ℕ} (hv : v < 2 ^ B) :
    coins {ω : ℕ → Bool | valB B ω = v} = (2⁻¹ : ℝ≥0∞) ^ B := by
  have hset : {ω : ℕ → Bool | valB B ω = v} = {ω | ∀ i < B, ω (0 + i) = dig B v i} := by
    ext ω; simp only [Set.mem_ofPred_eq, zero_add, valB_eq_iff, hv, true_and]
  rw [hset, coins_prefix_cylinder]

/-! ### One round and the uniform sampler (readers) -/

/-- One round: read `B` bits; accept the value if it is below `K`. -/
def roundU (K B : ℕ) : Reader (Option ℕ) := fun ω =>
  some (if valB B ω < K then some (valB B ω) else none, B)

lemma det_roundU (K B : ℕ) : (roundU K B).Det := by
  intro ω ω' a n h hag
  simp only [roundU, Option.some.injEq, Prod.mk.injEq] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  rw [valB_congr B ω ω' hag]; exact ⟨rfl, rfl⟩

/-- The probability of one value, `2^{-B}`. -/
abbrev q2 (B : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ B

lemma q2_ne_zero (B : ℕ) : q2 B ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)

lemma q2_ne_top (B : ℕ) : q2 B ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)

lemma two_pow_mul_q2 (B : ℕ) : ((2 ^ B : ℕ) : ℝ≥0∞) * q2 B = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero
    ENNReal.ofNat_ne_top, one_pow]

lemma split_one {K B : ℕ} (hK : K ≤ 2 ^ B) :
    (K : ℝ≥0∞) * q2 B + ((2 ^ B - K : ℕ) : ℝ≥0∞) * q2 B = 1 := by
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hK, two_pow_mul_q2]

/-- The law of one round. -/
def roundPMF (K B : ℕ) (hK : K ≤ 2 ^ B) : PMF (Option ℕ) :=
  PMF.ofFinset (fun o => match o with
      | some v => if v < K then q2 B else 0
      | none => ((2 ^ B - K : ℕ) : ℝ≥0∞) * q2 B)
    (insert none ((Finset.range K).image some))
    (by
      rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      have : ∑ x ∈ Finset.range K, (if x < K then q2 B else 0) = (K : ℝ≥0∞) * q2 B := by
        rw [Finset.sum_congr rfl (fun x hx => ite_eq_left_iff.2 (fun h => absurd (Finset.mem_range.1 hx) h))]
        simp
      simp only [this]
      rw [add_comm]; exact split_one hK)
    (by
      intro o ho
      cases o with
      | none => simp at ho
      | some v =>
        have : ¬ v < K := fun h => ho (by simp [h])
        simp [this])

lemma mem_roundU_Out {K B : ℕ} {o : Option ℕ} {ω : ℕ → Bool} :
    ω ∈ (roundU K B).Out o ↔ o = (if valB B ω < K then some (valB B ω) else none) := by
  simp only [Out, roundU, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hn
    exact hn.1.symm
  · intro h; exact ⟨B, by rw [h]⟩

lemma roundU_Out_some {K B v : ℕ} :
    (roundU K B).Out (some v) = if v < K then {ω | valB B ω = v} else ∅ := by
  ext ω
  rw [mem_roundU_Out]
  by_cases h1 : valB B ω < K
  · simp only [h1, ↓reduceIte, Option.some.injEq]
    split_ifs with hv
    · simp only [Set.mem_ofPred_eq]; exact eq_comm
    · simp only [Set.mem_empty_iff_false, iff_false]; intro h; omega
  · simp only [h1, ↓reduceIte]
    split_ifs with hv
    · simp only [Set.mem_ofPred_eq, false_iff]; intro h; omega
    · simp

lemma roundU_Out_none {K B : ℕ} :
    (roundU K B).Out none = ⋃ v ∈ Finset.Ico K (2 ^ B), {ω | valB B ω = v} := by
  ext ω
  rw [mem_roundU_Out]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Ico, exists_prop]
  constructor
  · intro h
    by_cases h1 : valB B ω < K
    · simp only [h1, ↓reduceIte] at h; exact absurd h (by simp)
    · exact ⟨valB B ω, ⟨by omega, valB_lt B ω⟩, rfl⟩
  · rintro ⟨v, ⟨h1, -⟩, rfl⟩; simp [show ¬ valB B ω < K by omega]

/-- **The law of one round.** -/
theorem hasLaw_roundU {K B : ℕ} (hK : K ≤ 2 ^ B) : (roundU K B).HasLaw (roundPMF K B hK) := by
  refine ⟨det_roundU K B, fun o => ?_⟩
  cases o with
  | some v =>
    rw [roundU_Out_some]
    simp only [roundPMF, PMF.ofFinset_apply]
    split_ifs with hv
    · exact coins_valB (by omega)
    · exact measure_empty
  | none =>
    rw [roundU_Out_none, measure_biUnion_finset]
    · simp only [roundPMF, PMF.ofFinset_apply]
      rw [Finset.sum_congr rfl (fun v hv => coins_valB (Finset.mem_Ico.1 hv).2)]
      simp
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun ω h1 h2 => hab (h1.symm.trans h2)
    · exact fun v _ => measurableSet_valB B v

/-- The uniform law on `{0, …, K−1}`. -/
def unifPMF (K : ℕ) (hK : 0 < K) : PMF ℕ :=
  PMF.ofFinset (fun i => if i < K then (K : ℝ≥0∞)⁻¹ else 0) (Finset.range K)
    (by
      rw [Finset.sum_congr rfl (fun x hx => ite_eq_left_iff.2 (fun h => absurd (Finset.mem_range.1 hx) h))]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K))
    (fun i hi => by simp [Finset.mem_range.not.1 hi])

lemma unifPMF_apply {K : ℕ} (hK : 0 < K) (i : ℕ) :
    unifPMF K hK i = if i < K then (K : ℝ≥0∞)⁻¹ else 0 := by
  simp [unifPMF]

/-- The uniform sampler: rounds until one accepts. -/
def uniformU (K B : ℕ) : Reader ℕ := untilSome (roundU K B)

lemma one_sub_none {K B : ℕ} (hK : K ≤ 2 ^ B) :
    1 - roundPMF K B hK none = (K : ℝ≥0∞) * q2 B := by
  simp only [roundPMF, PMF.ofFinset_apply]
  rw [← split_one hK, ENNReal.add_sub_cancel_right
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (q2_ne_top B))]

/-- **The uniform sampler has exactly the uniform law** on `{0, …, K−1}`. -/
theorem hasLaw_uniformU {K B : ℕ} (hK0 : 0 < K) (hK : K ≤ 2 ^ B) :
    (uniformU K B).HasLaw (unifPMF K hK0) := by
  refine hasLaw_untilSome (hasLaw_roundU hK) _ fun i => ?_
  rw [one_sub_none hK, unifPMF_apply]
  simp only [roundPMF, PMF.ofFinset_apply]
  split_ifs with hi
  · have hK' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK0.ne'
    rw [ENNReal.mul_inv (Or.inl hK') (Or.inl (ENNReal.natCast_ne_top K)), mul_assoc,
      ENNReal.inv_mul_cancel (q2_ne_zero B) (q2_ne_top B), mul_one]
  · simp

lemma EBits_roundU (K B : ℕ) : EBits (roundU K B) = B := by
  simp [EBits, bits, roundU]

/-- **Expected number of bits** of the uniform sampler: at most `B (K 2^{-B})^{-1}`. -/
theorem EBits_uniformU {K B : ℕ} (hK0 : 0 < K) (hK : K ≤ 2 ^ B) :
    EBits (uniformU K B) ≤ B * ((K : ℝ≥0∞) * q2 B)⁻¹ := by
  have h := EBits_untilSome (hasLaw_roundU hK) (hasLaw_uniformU hK0 hK)
  rwa [EBits_roundU, one_sub_none hK] at h

/-! ### The uniform sampler on the machine -/

variable {w : ℕ} {p : Program}

/-- One bit: `flip`, then `r := 2r + bit`, then count down. -/
def uBitBody : Stmt :=
  .seq (.flip 62) (.seq (.assign 60 (.bin .add (.bin .mul (.const 2) (.reg 60)) (.reg 62)))
    (.assign 61 (.bin .sub (.reg 61) (.const 1))))

/-- `B` bits (counter in register `61`). -/
def uBitLoop : Stmt := .loop (.reg 61) uBitBody

/-- One round: read `B` bits (register `65`), flag `[r < K]` (register `64`) in register `63`. -/
def uRound : Stmt :=
  .seq (.assign 60 (.const 0)) (.seq (.assign 61 (.reg 65))
    (.seq uBitLoop (.assign 63 (.bin .lt (.reg 60) (.reg 64)))))

/-- Rounds until one accepts. -/
def uLoop : Stmt := .loop (.bin .eq (.reg 63) (.const 0)) uRound

/-- **The uniform sampler.** Input `K` in register `64`, `B` in register `65`; output in
register `60`. -/
def uniProg : Stmt := .seq (.assign 63 (.const 0)) uLoop

/-- The registers written by the sampler. -/
def uniW (r : ℕ) : Prop := 60 ≤ r ∧ r ≤ 63

lemma ok_uniProg : OK uniW (fun _ => False) uniProg := by
  simp [OK, uniProg, uLoop, uRound, uBitLoop, uBitBody, uniW]

lemma ok_uRound : OK uniW (fun _ => False) uRound := by
  simp [OK, uRound, uBitLoop, uBitBody, uniW]

lemma uBitLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} {a B : ℕ} (hBw : 2 ^ B < 2 ^ w) :
    ∀ m j (st : State), j + m = B → st.regs 60 = valB j (shift a ω) → st.regs 61 = m →
      st.pos = a + j →
      ∃ st' c, Run w p uBitLoop st ω st' c ∧ st'.regs 60 = valB B (shift a ω) ∧
        st'.pos = a + B ∧ c ≤ 16 * m + 2 := by
  intro m
  induction m with
  | zero =>
    intro j st hjm h60 h61 hp
    obtain rfl : j = B := by omega
    exact ⟨st, _, Run.loop_exit (by simp [Expr.eval, h61]), h60, hp, by simp [Expr.size]⟩
  | succ m ih =>
    intro j st hjm h60 h61 hp
    have hw0 : 0 < w := by omega
    set v := valB j (shift a ω) with hv
    set b := bitN (ω (a + j)) with hb
    have hvlt : 2 * v + b < 2 ^ w := by
      have h1 : valB (j + 1) (shift a ω) < 2 ^ (j + 1) := valB_lt _ _
      have h2 : 2 ^ (j + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : valB (j + 1) (shift a ω) = 2 * v + b := by simp [valB, v, b, shift]
      omega
    have h2w : 2 < 2 ^ w := by
      have : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by
        by_contra hB; have : B = 0 := by omega
        subst this; omega)
      omega
    have hm1 : m + 1 < 2 ^ w := by
      have : B < 2 ^ B := Nat.lt_two_pow_self
      omega
    have r1 := Run.flip (w := w) (p := p) (r := 62) (st := st) (ω := ω) hw0
    set s1 := flipSt 62 ω st with hs1
    have hs1_62 : s1.regs 62 = b := by simp [s1, flipSt, hp, b, bitN]
    have hs1_60 : s1.regs 60 = v := by simp [s1, flipSt, h60, v]
    have hs1_61 : s1.regs 61 = m + 1 := by simp [s1, flipSt, h61]
    set s2 : State := { s1 with regs := Function.update s1.regs 60 (2 * v + b) } with hs2
    have r2 : Run w p (.assign 60 (.bin .add (.bin .mul (.const 2) (.reg 60)) (.reg 62))) s1 ω
        s2 6 := by
      have := Run.assign (w := w) (p := p) (r := 60) (ω := ω) (st := s1)
        (e := .bin .add (.bin .mul (.const 2) (.reg 60)) (.reg 62)) (v := 2 * v + b)
        (by simp [Expr.eval, BinOp.eval, hs1_60, hs1_62, h2w, show 2 * v < 2 ^ w by omega, hvlt])
      simpa [Expr.size] using this
    set s3 : State := { s2 with regs := Function.update s2.regs 61 m } with hs3
    have r3 : Run w p (.assign 61 (.bin .sub (.reg 61) (.const 1))) s2 ω s3 4 := by
      have := Run.assign (w := w) (p := p) (r := 61) (ω := ω) (st := s2)
        (e := .bin .sub (.reg 61) (.const 1)) (v := m)
        (by simp [Expr.eval, BinOp.eval, s2, hs1_61, show 1 < 2 ^ w by omega,
          show m < 2 ^ w by omega])
      simpa [Expr.size] using this
    obtain ⟨st', c, hr, h60', hp', hc⟩ := ih (j + 1) s3 (by omega)
      (by simp [s3, s2, valB, v, b, shift]) (by simp [s3])
      (by simp [s3, s2, s1, flipSt, hp]; omega)
    refine ⟨st', _, Run.loop_iter (v := m + 1) (by simp [Expr.eval, h61]) (by omega)
      (r1.seq (r2.seq r3)) hr, h60', hp', ?_⟩
    simp only [Expr.size]; omega

/-- **One round on the machine.** -/
lemma uRound_run (hw : 1 ≤ w) {ω : ℕ → Bool} {K B : ℕ} (hBw : 2 ^ B < 2 ^ w) {st : State}
    (h64 : st.regs 64 = K) (h65 : st.regs 65 = B) :
    ∃ st' c, Run w p uRound st ω st' c ∧ st'.regs 60 = valB B (shift st.pos ω) ∧
      st'.regs 63 = (if valB B (shift st.pos ω) < K then 1 else 0) ∧ st'.pos = st.pos + B ∧
      c ≤ 16 * B + 16 ∧ Fr uniW (fun _ => False) st st' := by
  have h1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  set s1 : State := { st with regs := Function.update st.regs 60 0 } with hs1
  have r1 : Run w p (.assign 60 (.const 0)) st ω s1 2 := by
    have := Run.assign (w := w) (p := p) (r := 60) (ω := ω) (st := st) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  set s2 : State := { s1 with regs := Function.update s1.regs 61 B } with hs2
  have r2 : Run w p (.assign 61 (.reg 65)) s1 ω s2 2 := by
    have := Run.assign (w := w) (p := p) (r := 61) (ω := ω) (st := s1) (e := .reg 65) (v := B)
      (by simp [Expr.eval, s1, h65])
    simpa [Expr.size] using this
  obtain ⟨s3, c3, r3, h60, hp3, hc3⟩ := uBitLoop_run (p := p) (ω := ω) (a := st.pos) hw hBw B 0
    s2 (by omega) (by simp [s2, s1, valB]) (by simp [s2]) (by simp [s2, s1])
  have hf3 := r3.frame (W := uniW) (RW := fun _ => False) (by simp [OK, uBitLoop, uBitBody, uniW])
  have h64' : s3.regs 64 = K := by
    rw [hf3.regs 64 (by simp [uniW])]; simp [s2, s1, h64]
  set v := valB B (shift st.pos ω)
  set s4 : State := { s3 with regs := Function.update s3.regs 63 (if v < K then 1 else 0) }
    with hs4
  have r4 : Run w p (.assign 63 (.bin .lt (.reg 60) (.reg 64))) s3 ω s4 4 := by
    have := Run.assign (w := w) (p := p) (r := 63) (ω := ω) (st := s3)
      (e := .bin .lt (.reg 60) (.reg 64)) (v := if v < K then 1 else 0)
      (by split_ifs with h <;> simp [Expr.eval, BinOp.eval, h60, h64', h, h1])
    simpa [Expr.size] using this
  have hrun : Run w p uRound st ω s4 (2 + (2 + (c3 + 4 + 1) + 1) + 1) := r1.seq (r2.seq (r3.seq r4))
  refine ⟨s4, _, hrun, by simp [s4, h60], by simp [s4], by simp [s4, hp3], by omega,
    hrun.frame ok_uRound⟩

/-- **The rejection loop on the machine.** -/
lemma uLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} {K B : ℕ} (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B) :
    ∀ t (st : State) (i n : ℕ), st.regs 63 = 0 → st.regs 64 = K → st.regs 65 = B →
      tryN (roundU K B) t (shift st.pos ω) = some (some i, n) →
      ∃ st' c, Run w p uLoop st ω st' c ∧ st'.regs 60 = i ∧ st'.pos = st.pos + n ∧
        c ≤ 40 * n + 2 := by
  have h1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hgo : ∀ st : State, st.regs 63 = 0 →
      (Expr.bin .eq (.reg 63) (.const 0)).eval w st = some 1 := by
    intro st h; simp [Expr.eval, BinOp.eval, h, h1]
  have hstop : ∀ st : State, st.regs 63 = 1 →
      (Expr.bin .eq (.reg 63) (.const 0)).eval w st = some 0 := by
    intro st h; simp [Expr.eval, BinOp.eval, h]
  have hround : ∀ (st : State) (o : Option ℕ) (n : ℕ), st.regs 64 = K → st.regs 65 = B →
      roundU K B (shift st.pos ω) = some (o, n) →
      ∃ st' c, Run w p uRound st ω st' c ∧ n = B ∧
        (o = none → st'.regs 63 = 0) ∧ (∀ i, o = some i → st'.regs 63 = 1 ∧ st'.regs 60 = i) ∧
        st'.pos = st.pos + n ∧ c ≤ 16 * B + 16 ∧ st'.regs 64 = K ∧ st'.regs 65 = B := by
    intro st o n h64 h65 h
    simp only [roundU, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨ho, rfl⟩ := h
    obtain ⟨s1, c1, r1, h60, h63, hp, hc, hf⟩ := uRound_run (p := p) (ω := ω) hw hBw h64 h65
    refine ⟨s1, c1, r1, rfl, fun hn => ?_, fun i hi => ?_, hp, hc,
      by rw [hf.regs 64 (by simp [uniW]), h64], by rw [hf.regs 65 (by simp [uniW]), h65]⟩
    · rw [← ho] at hn; split_ifs at hn with hlt; rw [h63]; simp [hlt]
    · rw [← ho] at hi; split_ifs at hi with hlt
      exact ⟨by rw [h63]; simp [hlt], by rw [h60]; exact (Option.some.inj hi)⟩
  intro t
  induction t with
  | zero =>
    intro st i n h63 h64 h65 h
    obtain ⟨s1, c1, r1, rfl, -, hs, hp, hc, -, -⟩ := hround st (some i) n h64 h65 h
    obtain ⟨h63', h60'⟩ := hs i rfl
    refine ⟨s1, _, Run.loop_iter (hgo st h63) one_ne_zero r1 (Run.loop_exit (hstop s1 h63')),
      h60', hp, ?_⟩
    simp only [Expr.size]; omega
  | succ t ih =>
    intro st i n h63 h64 h65 h
    obtain ⟨o, n1, m2, hr, hc, rfl⟩ := bind_eq_some.1 h
    obtain ⟨s1, c1, r1, rfl, hnone, hsome, hp, hc1, h64', h65'⟩ := hround st o n1 h64 h65 hr
    cases o with
    | some k =>
      simp only [cont, Reader.pure, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨⟨rfl⟩, rfl⟩ := hc
      obtain ⟨h63', h60'⟩ := hsome i rfl
      refine ⟨s1, _, Run.loop_iter (hgo st h63) one_ne_zero r1 (Run.loop_exit (hstop s1 h63')),
        h60', by rw [hp]; simp, ?_⟩
      simp only [Expr.size]; omega
    | none =>
      simp only [cont] at hc
      rw [shift_shift, ← hp] at hc
      obtain ⟨s2, c2, r2, h60, hp2, hc2⟩ := ih s1 i m2 (hnone rfl) h64' h65' hc
      refine ⟨s2, _, Run.loop_iter (hgo st h63) one_ne_zero r1 r2, h60, by rw [hp2, hp]; ring,
        ?_⟩
      simp only [Expr.size]; omega

/-- **The uniform sampler refines `uniformU`.** For every bit stream on which the reader stops
with `(i, n)`, the program halts with `i` in register `60`, the position advanced by exactly `n`,
cost `≤ 40 n + 5`, and nothing outside registers `60–63` changed. -/
theorem uni_run (hw : 1 ≤ w) {ω : ℕ → Bool} {K B : ℕ} (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    {st : State} (h64 : st.regs 64 = K) (h65 : st.regs 65 = B) {i n : ℕ}
    (h : uniformU K B (shift st.pos ω) = some (i, n)) :
    ∃ st' c, Run w p uniProg st ω st' c ∧ st'.regs 60 = i ∧ st'.pos = st.pos + n ∧
      c ≤ 40 * n + 5 ∧ Fr uniW (fun _ => False) st st' := by
  obtain ⟨t, ht⟩ := untilSome_eq_some.1 h
  set s1 : State := { st with regs := Function.update st.regs 63 0 } with hs1
  have r1 : Run w p (.assign 63 (.const 0)) st ω s1 2 := by
    have := Run.assign (w := w) (p := p) (r := 63) (ω := ω) (st := st) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  obtain ⟨s2, c2, r2, h60, hp, hc⟩ := uLoop_run (p := p) (K := K) (B := B) hw hBw hB1 t s1 i n (by simp [s1])
    (by simp [s1, h64]) (by simp [s1, h65]) (by simpa [s1] using ht)
  have hrun := r1.seq r2
  refine ⟨s2, _, hrun, h60, ?_, ?_, hrun.frame ok_uniProg⟩
  · rw [hp]
  · omega

/-- **The machine's index has exactly the uniform law.** -/
theorem uniProg_law (hw : 1 ≤ w) {K B : ℕ} (hK0 : 0 < K) (hK : K ≤ 2 ^ B) (hB1 : 1 ≤ B)
    (hBw : 2 ^ B < 2 ^ w) {st : State} (h64 : st.regs 64 = K) (h65 : st.regs 65 = B) (i : ℕ) :
    coins (ProgOut w p uniProg st (fun st' => st'.regs 60) i) = unifPMF K hK0 i := by
  have hlaw := hasLaw_uniformU hK0 hK
  have hpre : coins (shift st.pos ⁻¹' (uniformU K B).Out i) = unifPMF K hK0 i := by
    rw [coins_shift st.pos (measurableSet_Out hlaw.1 i), hlaw.2]
  have hnone : coins (shift st.pos ⁻¹' {ω | uniformU K B ω = none}) = 0 := by
    rw [coins_shift st.pos (measurableSet_eq hlaw.1 none)]; exact coins_none hlaw
  apply le_antisymm
  · calc coins (ProgOut w p uniProg st (fun st' => st'.regs 60) i)
        ≤ coins (shift st.pos ⁻¹' (uniformU K B).Out i ∪
            shift st.pos ⁻¹' {ω | uniformU K B ω = none}) := by
          refine measure_mono fun ω hω => ?_
          obtain ⟨st', c, hrun, hout⟩ := hω
          rcases hr : uniformU K B (shift st.pos ω) with _ | ⟨i', n⟩
          · exact Or.inr hr
          · obtain ⟨st'', c'', hrun', h60, -⟩ := uni_run (p := p) hw hBw hB1 h64 h65 hr
            obtain ⟨rfl, -⟩ := hrun.unique hrun'
            refine Or.inl ⟨n, ?_⟩
            show uniformU K B (shift st.pos ω) = some (i, n)
            rw [hr, ← h60]; exact congrArg (fun x => some (x, n)) hout
      _ ≤ _ := measure_union_le _ _
      _ = unifPMF K hK0 i := by rw [hpre, hnone, add_zero]
  · rw [← hpre]
    refine measure_mono fun ω hω => ?_
    obtain ⟨n, hn⟩ := hω
    obtain ⟨st', c, hrun, h60, -⟩ := uni_run (p := p) hw hBw hB1 h64 h65 hn
    exact ⟨st', c, hrun, h60⟩

/-! ### The process program does not touch the index registers -/

open ExactMinCut.Section09.ProcessProgramUF ExactMinCut.Section09.ProcessProgram in
lemma procProgUF_not_writes {n m K P Z A T Ev L H TO TL OR : ℕ} (r : ℕ) (hr : 60 ≤ r) :
    ¬ (procProgUF n m K P Z A T Ev L H TO TL OR).Writes r := by
  simp only [procProgUF, procRegsU, setL, Stmt.Writes,
    ExactMinCut.Section09.CountSamplerProgram.slotsProg, ExactMinCut.Section09.CountSamplerProgram.slotBody, ExactMinCut.Section09.CountSamplerProgram.ratioPoisProg,
    ExactMinCut.Section09.CountSamplerProgram.unitsLoop, ExactMinCut.Section09.CountSamplerProgram.unitsBody, ExactMinCut.Section09.CountSamplerProgram.thinLoop,
    ExactMinCut.Section09.CountSamplerProgram.thinBody, ExactMinCut.Section09.CountSamplerProgram.pois1Prog, ExactMinCut.Section09.CountSamplerProgram.pois1Loop,
    ExactMinCut.Section09.CountSamplerProgram.roundProg, ExactMinCut.Section09.CountSamplerProgram.geomProg, ExactMinCut.Section09.CountSamplerProgram.geomLoop,
    ExactMinCut.Section09.CountSamplerProgram.accProg, ExactMinCut.Section09.CountSamplerProgram.accLoop, ExactMinCut.Section09.CountSamplerProgram.accBody,
    ExactMinCut.Section09.CountSamplerProgram.coinProg, ExactMinCut.Section04.ratioLoop, ExactMinCut.Section04.ratioBody,
    ExactMinCut.Section09.EventGen.genProg, ExactMinCut.Section09.EventGen.genLoop,
    ExactMinCut.Section09.EventGen.slotBody, ExactMinCut.Section09.EventGen.treesPart,
    ExactMinCut.Section09.EventGen.treeLoop, ExactMinCut.Section09.EventGen.treeBody,
    ExactMinCut.Section09.EventGen.copyLoop, ExactMinCut.Section09.EventGen.copyBody,
    ExactMinCut.Section09.EventGen.incC, ExactMinCut.Section09.EventGen.emit,
    ExactMinCut.Section08.UnionFind.initProgUF, ExactMinCut.Section08.UnionFind.runProgUF,
    ExactMinCut.Section08.UnionFind.runLoopUF, ExactMinCut.Section08.UnionFind.runBodyUF,
    ExactMinCut.Section08.UnionFind.treeProgUF, ExactMinCut.Section08.UnionFind.treeLoopUF,
    ExactMinCut.Section08.UnionFind.treeBodyUF, ExactMinCut.Section08.UnionFind.occProgUF,
    ExactMinCut.Section08.UnionFind.occLoopUF, ExactMinCut.Section08.UnionFind.occBodyUF,
    ExactMinCut.Section08.UnionFind.occFinal, ExactMinCut.Section08.UnionFind.findP,
    ExactMinCut.Section08.UnionFind.attach, ExactMinCut.Section08.UnionFind.unionP,
    ExactMinCut.Section08.UnionFind.prep, ExactMinCut.Section08.UnionFind.incr,
    ExactMinCut.Section08.RunProgram.initProg, ExactMinCut.Section08.RunProgram.fill, false_or, or_false, or_self]
  intro h
  omega

/-- The reader's output is always below `K`. -/
lemma tryN_roundU_lt {K B : ℕ} : ∀ t (ω : ℕ → Bool) {i n : ℕ},
    tryN (roundU K B) t ω = some (some i, n) → i < K
  | 0, ω, i, n, h => by
    simp only [tryN, roundU, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h, -⟩ := h
    split_ifs at h with hlt
    exact (Option.some.inj h) ▸ hlt
  | t + 1, ω, i, n, h => by
    obtain ⟨o, n1, m2, hr, hc, rfl⟩ := bind_eq_some.1 h
    cases o with
    | some k =>
      simp only [cont, Reader.pure, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨⟨rfl⟩, -⟩ := hc
      exact tryN_roundU_lt 0 ω hr
    | none => exact tryN_roundU_lt t _ hc

lemma uniformU_lt {K B : ℕ} {ω : ℕ → Bool} {i n : ℕ} (h : uniformU K B ω = some (i, n)) :
    i < K := by
  obtain ⟨t, ht⟩ := untilSome_eq_some.1 h
  exact tryN_roundU_lt t ω ht

/-! ### One level: the index, then the process -/

open ExactMinCut.Graph ExactMinCut.Section09 ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section08.UnionFind ExactMinCut.Probability

/-- **One level on the machine:** draw the index (registers `64 = K`, `65 = B`; result in
register `60`), then run the §8–9 process with union–find partitions. -/
def levelProg (n m K P Z A T Ev L H TO TL OR : ℕ) : Stmt :=
  .seq uniProg (procProgUF n m K P Z A T Ev L H TO TL OR)

/-- The reader of one level: the index, then the slot counts. -/
def levelR (K B : ℕ) (y d : ℕ → ℝ) (L : ℕ) : Reader (ℕ × List ℕ) :=
  bind (uniformU K B) fun i => map (fun hs => (i, hs)) (slotsReader y d L)

/-- The law of one level: a uniform index and, independently, the slot history. -/
def levelLaw {E : Type} [Fintype E] [Nonempty E] (S : Schedule E) (K : ℕ) (hK0 : 0 < K)
    (L : ℕ) : PMF (ℕ × List ℕ) :=
  (unifPMF K hK0).bind fun i => (hist (slotLawS S) L).map fun hs => (i, hs)

/-- **The reader of one level has the product law.** -/
theorem hasLaw_levelR {E : Type} [Fintype E] [Nonempty E] (S : Schedule E) {K B L : ℕ}
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := E) k) (slotEdge k) : ℝ) = y k / d k) :
    (levelR K B y d L).HasLaw (levelLaw S K hK0 L) :=
  hasLaw_bind (hasLaw_uniformU hK0 hK) fun _ => hasLaw_map _ (slots_slotLawS S hy hd hm L)

/-- **Averaging form.** The expectation over one level is the expectation over the slot history
of the average over the `K` indices, the form in which `Section10/Step_Law.lean` writes the step's
probabilities (`stepLaw_real`). -/
theorem Ex_levelLaw {E : Type} [Fintype E] [Nonempty E] (S : Schedule E) {K : ℕ} (hK0 : 0 < K)
    (L : ℕ) (f : ℕ × List ℕ → ℝ≥0∞) :
    Probability.Ex (levelLaw S K hK0 L) f =
      Probability.Ex (hist (slotLawS S) L)
        fun hs => (K : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range K, f (i, hs) := by
  rw [levelLaw, Probability.Ex_bind]
  simp_rw [Probability.Ex_map]
  rw [tsum_eq_sum (s := Finset.range K) (fun i hi => by
    rw [unifPMF_apply, ite_eq_right_iff.2 (fun h => absurd (Finset.mem_range.2 h) hi), zero_mul])]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [unifPMF_apply, ite_eq_left_iff.2 (fun h => absurd (Finset.mem_range.1 hi) h)])]
  simp only [Probability.Ex, Function.comp_def]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1; ext hs
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {n m : ℕ}

/-- **One level on the machine, per bit stream.** If the index reader stops with `(i, ni)` and
then the slot reader stops with `(hs, nb)` (`nb + 2 < 2^w`, events fitting their region), the level
program halts with the index `i` in register `60` and a memory encoding the process state
`stOf G K S hs`. -/
theorem level_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    {ω : ℕ → Bool} {i ni nb : ℕ} {hs : List ℕ}
    (hu : uniformU K B (shift st0.pos ω) = some (i, ni))
    (hsl : slotsReader y d L (shift (st0.pos + ni) ω) = some (hs, nb)) (hn : nb + 2 < 2 ^ w)
    (hfit : Fits S Ev T hs) :
    ∃ st' c, Run w p (levelProg n m K P Z A T Ev L H TO TL OR) st0 ω st' c ∧ i < K ∧
      st'.regs 60 = i ∧ EncU G K P Z A T (stOf G K S hs) st'.mem ∧
      c ≤ 40 * ni + 190 * nb + (evsOf S hs).length * (evCostU n K + 60) + procConstU n m K L +
        6 := by
  obtain ⟨s1, c1, r1, h60, hp1, hc1, hf1⟩ := uni_run (p := p) (by omega) hBw hB1 h64 h65 hu
  have hu16 : ¬ uniW 16 := by simp [uniW]
  have hin1 : SlotIn L H Y y d s1 :=
    ⟨by rw [hf1.regs 16 (by simp [uniW])]; exact hin.r16,
     by rw [hf1.regs 17 (by simp [uniW])]; exact hin.r17,
     by rw [hf1.regs 18 (by simp [uniW])]; exact hin.r18,
     by rw [hf1.rmem, hf1.regs 19 (by simp [uniW])]; exact hin.one,
     fun k hk => by rw [hf1.rmem]; exact hin.ys k hk,
     fun k hk => by rw [hf1.rmem]; exact hin.ds k hk⟩
  have h15' : s1.regs 15 = 0 := by rw [hf1.regs 15 (by simp [uniW])]; exact h15
  have hT1 : TabIn G S L Ev H TO TL OR s1.mem := by rw [hf1.mem]; exact hT
  have hsl' : slotsReader y d L (shift s1.pos ω) = some (hs, nb) := by rw [hp1]; exact hsl
  obtain ⟨s2, c2, r2, henc, hc2⟩ := procUF_run (p := p) hw G S hy hd hin1 h15' hT1 hLay hsmall
    hHL hYL hsl' hn hfit
  have h60' : s2.regs 60 = i := by
    obtain ⟨k, he⟩ := r2
    rw [regs_frame 60 k _ s1 _ s2 c2 he (procProgUF_not_writes 60 le_rfl), h60]
  exact ⟨s2, _, r1.seq r2, uniformU_lt hu, h60', henc, by omega⟩

/-- **The law of one level on the machine.** For every property `Q` of (index, slot history),
with `E_Q` the event that the level program halts with index `i` in register `60` and a memory
encoding `stOf G K S hs` for its own draws `(i, hs)` satisfying `Q`:
`E_level[Q ∧ Fits] ≤ P[E_Q] + P[Bad]`, `P[E_Q] ≤ E_level[Q]`, and `P[Bad]` (the reader needs at
least `2^w − 2` bits) is at most `(E[index bits] + ∑_{k<L} (9 y_k/d_k + 11))/(2^w − 2)`. Here
`E_level` is the expectation under `levelLaw`, the product of the uniform index and the slot law,
whose averaging form is `Ex_levelLaw`. -/
theorem level_law [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (Q : ℕ → List ℕ → Prop) :
    let Ev' : Set (ℕ → Bool) := {ω | ∃ st' c,
      Run w p (levelProg n m K P Z A T Ev L H TO TL OR) st0 ω st' c ∧
        ∃ i hs n, levelR K B y d L (shift st0.pos ω) = some ((i, hs), n) ∧ Q i hs ∧
          st'.regs 60 = i ∧ EncU G K P Z A T (stOf G K S hs) st'.mem}
    let bad := Bad (levelR K B y d L) st0.pos (2 ^ w - 2)
    Probability.Ex (levelLaw S K hK0 L) (fun x => ({x | Q x.1 x.2 ∧ Fits S Ev T x.2} : Set _).indicator 1 x)
        ≤ coins Ev' + coins bad ∧
      coins Ev' ≤ Probability.Ex (levelLaw S K hK0 L) (fun x => ({x | Q x.1 x.2} : Set _).indicator 1 x) ∧
      coins bad ≤ (EBits (uniformU K B) +
        ∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) /
          ((2 ^ w - 2 : ℕ) : ℝ≥0∞) := by
  intro Ev' bad
  have hlaw := hasLaw_levelR (L := L) S hK0 hK hy hd hm
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  refine ⟨?_, ?_, ?_⟩
  · rw [← coins_outSet hlaw st0.pos (fun x => Q x.1 x.2 ∧ Fits S Ev T x.2)]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le Ev' bad)
    obtain ⟨⟨i, hs⟩, n, h, hQ, hfit⟩ := hω
    by_cases hlt : n < 2 ^ w - 2
    · left
      obtain ⟨i', ni, m2, hu, hc, rfl⟩ := bind_eq_some.1 h
      obtain ⟨hs', hsl, hx⟩ := map_eq_some.1 hc
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
      subst hx1; subst hx2
      rw [shift_shift] at hsl
      obtain ⟨st', c, hr, -, h60, henc, -⟩ := level_run (p := p) hw G S hy hd hin h15 hT hLay
        hsmall hHL hYL h64 h65 hBw hB1 hu hsl (by omega) hfit
      exact ⟨st', c, hr, _, _, ni + m2, h, hQ, h60, henc⟩
    · right
      show ((2 ^ w - 2 : ℕ) : ℝ≥0∞) ≤ (levelR K B y d L).bits (shift st0.pos ω)
      rw [bits_of_some h]
      exact_mod_cast (not_lt.1 hlt)
  · rw [← coins_outSet hlaw st0.pos (fun x => Q x.1 x.2)]
    refine measure_mono fun ω hω => ?_
    obtain ⟨st', c, -, i, hs, n, h, hQ, -⟩ := hω
    exact ⟨(i, hs), n, h, hQ⟩
  · refine (bad_le hlaw.1 st0.pos (by omega)).trans (ENNReal.div_le_div_right ?_ _)
    have hsl : (slotsReader y d L).HasLaw (hist (slotLawS S) L) := slots_slotLawS S hy hd hm L
    rw [levelR, EBits_bind (g := fun i => map (fun hs => (i, hs)) (slotsReader y d L))
      (hasLaw_uniformU hK0 hK) (fun _ => (hasLaw_map _ hsl).1)]
    simp_rw [EBits_map _ hsl]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    gcongr
    exact EBits_slotsReader hy hd L

/-! ### The selected forest's components: root labels of partition `i` -/

/-- One vertex: find its root in the partition (block base in register `2`) and store it at
`Lab + v`. -/
def rootsBody (Lab : ℕ) : Stmt :=
  .seq (.assign 72 (.reg 70)) (.seq (findP 72)
    (.seq (.store (.bin .add (.const Lab) (.reg 70)) (.reg 72))
      (.assign 70 (.bin .add (.reg 70) (.const 1)))))

/-- **Root labels of partition `i`** (index in register `60`): block base `P + i·n` into
register `2`, then for every vertex `v < n` its union–find root at `Lab + v`. -/
def rootsProg (n P Lab : ℕ) : Stmt :=
  .seq (.assign 2 (.bin .add (.const P) (.bin .mul (.reg 60) (.const n))))
    (.seq (.assign 70 (.const 0)) (.seq (.assign 71 (.const n))
      (.loop (.bin .lt (.reg 70) (.reg 71)) (rootsBody Lab))))

/-- The loop invariant: `j` vertices labelled, the memory below `Lab` untouched. -/
def RInv (n Bp Lab : ℕ) (M0 : ℕ → ℕ) (d : ℕ → ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 70 = j ∧ st.regs 71 = n ∧ st.regs 2 = Bp ∧ (∀ a, a < Lab → st.mem a = M0 a) ∧
    ∀ v < j, st.mem (Lab + v) = rt (pf M0 Bp) d v

lemma rootsBody_triple (hw1 : 1 < 2 ^ w) {ω : ℕ → Bool} {n Bp Lab j : ℕ} {M0 d : ℕ → ℕ}
    (hs : Shape n (pf M0 Bp) d) (hBL : Bp + n ≤ Lab) (hLw : Lab + n < 2 ^ w) (hj : j < n) :
    Triple w p ω (RInv n Bp Lab M0 d j) (rootsBody Lab)
      (fun o st => o = .normal ∧ RInv n Bp Lab M0 d (j + 1) st) (14 * d j + 30) := by
  rintro st ⟨h70, h71, h2, hlow, hlab⟩
  have hshape : Shape n (pf st.mem Bp) d :=
    shape_congr hs (fun x hx => by simp only [pf]; rw [hlow _ (by omega)])
  have hrt : rt (pf st.mem Bp) d j = rt (pf M0 Bp) d j :=
    (rt_congr hs (fun x hx => by simp only [pf]; rw [hlow _ (by omega)]) hj).symm
  set st1 : State := { st with regs := Function.update st.regs 72 j }
  have t1 : Triple w p ω (· = st) (.assign 72 (.reg 70))
      (fun o st' => o = .normal ∧ st' = st1) 2 := by
    have := E_assign (w := w) (p := p) (ω := ω) (st := st) (r := 72) (e := .reg 70) (v := j)
      (by simp [Expr.eval, h70])
    simpa [Expr.size] using this
  have t2 := findP_triple (p := p) (ω := ω) st (r := 72) (Bp := Bp) (x := j) (n := n) (d := d)
    (by norm_num) hw1 h2 hj (by omega) hshape
  set rv := rt (pf st.mem Bp) d j
  set st2 : State := { st with regs := Function.update st.regs 72 rv }
  have hroot : rv < n := rt_lt hshape hj
  set st3 : State := { st2 with mem := Function.update st2.mem (Lab + j) rv, touched := st2.touch (Lab + j) }
  have t3 : Triple w p ω (· = st2) (.store (.bin .add (.const Lab) (.reg 70)) (.reg 72))
      (fun o st' => o = .normal ∧ st' = st3) 5 := by
    have := E_store (w := w) (p := p) (ω := ω) (st := st2) (a := .bin .add (.const Lab) (.reg 70))
      (e := .reg 72) (x := Lab + j) (v := rv)
      (by simp [Expr.eval, BinOp.eval, st2, h70, show Lab < 2 ^ w by omega,
        show Lab + j < 2 ^ w by omega])
      (by simp [Expr.eval, st2])
    simpa [Expr.size] using this
  set st4 : State := { st3 with regs := Function.update st3.regs 70 (j + 1) }
  have t4 : Triple w p ω (· = st3) (.assign 70 (.bin .add (.reg 70) (.const 1)))
      (fun o st' => o = .normal ∧ st' = st4) 4 := by
    have := E_assign (w := w) (p := p) (ω := ω) (st := st3) (r := 70)
      (e := .bin .add (.reg 70) (.const 1)) (v := j + 1)
      (by simp [Expr.eval, BinOp.eval, st3, st2, h70, hw1, show j + 1 < 2 ^ w by omega])
    simpa [Expr.size] using this
  have t := triple_seq t1 (triple_seq (triple_conseq t2 (fun x hx => hx)
    (fun o x ⟨ho, hx⟩ => ⟨ho, hx⟩) le_rfl) (triple_seq t3 t4))
  obtain ⟨k, o, st', c, he, ⟨rfl, rfl⟩, hc⟩ := t st rfl
  refine ⟨k, .normal, st4, c, he, ⟨rfl, ?_⟩, by omega⟩
  refine ⟨by simp [st4], by simp [st4, st3, st2, h71], by simp [st4, st3, st2, h2], ?_, ?_⟩
  · intro a ha
    simp only [st4, st3, st2]
    rw [Function.update_of_ne (by omega)]; exact hlow a ha
  · intro v hv
    simp only [st4, st3, st2]
    by_cases hvj : v = j
    · subst hvj; rw [Function.update_self, hrt]
    · rw [Function.update_of_ne (by omega)]; exact hlab v (by omega)

/-- **Root labels.** From a state whose memory holds a union–find forest for partition `i`
(parent block at `P + i·n`, invariant `Inv` with ghost depth `d`), with `i` in register `60`,
`rootsProg` halts with the root of every vertex `v < n` at `Lab + v`, leaving the memory below `Lab`
unchanged, at cost `≤ n (14 ⌊log₂ n⌋ + 34) + 4 + …`. -/
theorem rootsProg_triple (hw1 : 1 < 2 ^ w) {ω : ℕ → Bool} {n P Lab i : ℕ} {st0 : State}
    {S0 d : ℕ → ℕ} (h60 : st0.regs 60 = i)
    (hI : Inv n (pf st0.mem (P + i * n)) S0 d) (hBL : P + i * n + n ≤ Lab)
    (hLw : Lab + n < 2 ^ w) :
    Triple w p ω (· = st0) (rootsProg n P Lab)
      (fun o st => o = .normal ∧ (∀ a, a < Lab → st.mem a = st0.mem a) ∧
        ∀ v < n, st.mem (Lab + v) = rt (pf st0.mem (P + i * n)) d v)
      (n * (14 * Nat.log 2 n + 34) + 4 + 15 + 3 + 6) := by
  set Bp := P + i * n
  have hnw : n < 2 ^ w := by omega
  have hPw : P < 2 ^ w := by omega
  set s1 : State := { st0 with regs := Function.update st0.regs 2 Bp }
  have t1 : Triple w p ω (· = st0) (.assign 2 (.bin .add (.const P) (.bin .mul (.reg 60) (.const n))))
      (fun o st' => o = .normal ∧ st' = s1) 6 := by
    have := E_assign (w := w) (p := p) (ω := ω) (st := st0) (r := 2)
      (e := .bin .add (.const P) (.bin .mul (.reg 60) (.const n))) (v := Bp)
      (by simp [Expr.eval, BinOp.eval, h60, hPw, hnw, Bp, show i * n < 2 ^ w by omega,
        show P + i * n < 2 ^ w by omega])
    simpa [Expr.size] using this
  set s2 : State := { s1 with regs := Function.update s1.regs 70 0 }
  have t2 : Triple w p ω (· = s1) (.assign 70 (.const 0)) (fun o st' => o = .normal ∧ st' = s2) 2 := by
    have := E_assign (w := w) (p := p) (ω := ω) (st := s1) (r := 70) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  set s3 : State := { s2 with regs := Function.update s2.regs 71 n }
  have t3 : Triple w p ω (· = s2) (.assign 71 (.const n)) (fun o st' => o = .normal ∧ st' = s3) 2 := by
    have := E_assign (w := w) (p := p) (ω := ω) (st := s2) (r := 71) (e := .const n) (v := n)
      (by simp [Expr.eval, hnw])
    simpa [Expr.size] using this
  have hlog : ∀ j < n, 14 * d j + 30 ≤ 14 * Nat.log 2 n + 30 := fun j hj => by
    have := d_le_log hI hj; omega
  have tl := ExactMinCut.Model.Programs.Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := RInv n Bp Lab st0.mem d) (r := 70) (rb := 71)
    (N := n) (b := 14 * Nat.log 2 n + 30) (body := rootsBody Lab) hw1
    (fun j st h => ⟨h.1, h.2.1⟩)
    (fun j hj => triple_cost_mono (rootsBody_triple hw1 hI.toShape (by omega) hLw hj) (hlog j hj))
  have t := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_conseq tl
    (fun x hx => by
      subst hx
      exact ⟨by simp [s3, s2], by simp [s3], by simp [s3, s2, s1], fun a _ => rfl,
        fun v hv => absurd hv (by omega)⟩)
    (fun o x hx => hx) le_rfl)))
  refine triple_conseq t (fun x hx => hx) (fun o x ⟨ho, _, _, _, hlow, hlab⟩ => ⟨ho, hlow, hlab⟩) ?_
  ring_nf; omega

/-! ### One level with the selected forest's components -/

lemma slotsR_length {y d : List ℕ → ℝ} : ∀ (L : ℕ) (ω : ℕ → Bool) {h : List ℕ} {n : ℕ},
    slotsR y d L ω = some (h, n) → h.length = L
  | 0, ω, h, n, hh => by
    simp only [slotsR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at hh
    rw [← hh.1]; rfl
  | L + 1, ω, h, n, hh => by
    obtain ⟨h', n1, m2, h1, h2, rfl⟩ := bind_eq_some.1 hh
    obtain ⟨c, -, rfl⟩ := map_eq_some.1 h2
    rw [List.length_append, slotsR_length L ω h1]; rfl

/-- **One level with the components of the selected forest:** the level program, then the root
labels of partition `i` at `Lab + v`. -/
def levelSelProg (n m K P Z A T Ev L H TO TL OR Lab : ℕ) : Stmt :=
  .seq (levelProg n m K P Z A T Ev L H TO TL OR) (rootsProg n P Lab)

/-- **One level on the machine, per bit stream, with the selected forest.** Under the hypotheses
of `level_run`, with the slot horizon `L ≤ (M+1)·m` and the label region `[Lab, Lab + n)` above all
the process's memory, the program halts with the uniform index `i < K` in register `60`, the edge
array intact, and labels at `Lab + v` (values `< n`) that are equal **exactly when the vertices
are joined by the selected forest `selF G S hs M i`** of the §9/§10 analysis — that is, the labels
are a quotient map onto the components of the forest the mathematical step contracts. -/
theorem levelSel_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B Lab M : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLw : Lab + n < 2 ^ w) (hLM : L ≤ (M + 1) * m)
    {ω : ℕ → Bool} {i ni nb : ℕ} {hs : List ℕ}
    (hu : uniformU K B (shift st0.pos ω) = some (i, ni))
    (hsl : slotsReader y d L (shift (st0.pos + ni) ω) = some (hs, nb)) (hn : nb + 2 < 2 ^ w)
    (hfit : Fits S Ev T hs) :
    ∃ st' c, Run w p (levelSelProg n m K P Z A T Ev L H TO TL OR Lab) st0 ω st' c ∧ i < K ∧
      ExactMinCut.Model.Programs.EdgesIn G st'.mem ∧ (∀ x : Fin n, st'.mem (Lab + x) < n) ∧
      (∀ x y : Fin n, st'.mem (Lab + x) = st'.mem (Lab + y) ↔ G.Joined (selF G S hs M i) x y) ∧
      c ≤ 40 * ni + 190 * nb + (evsOf S hs).length * (evCostU n K + 60) + procConstU n m K L +
        n * (14 * Nat.log 2 n + 34) + 35 := by
  obtain ⟨s1, c1, r1, hiK, h60, henc, hc1⟩ := level_run (p := p) hw G S hy hd hin h15 hT hLay
    hsmall hHL hYL h64 h65 hBw hB1 hu hsl hn hfit
  obtain ⟨hE, hU, -, -⟩ := henc
  obtain ⟨dd, hI, hiff⟩ := hU i hiK
  have hw1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨hTm, hTA, hAP, hPZ, hZw, -⟩ := hLay
  have hin : i * n + n ≤ K * n := by
    have := Nat.mul_le_mul_right n (show i + 1 ≤ K by omega); rw [Nat.succ_mul] at this; exact this
  obtain ⟨k, o, st', c, he, ⟨rfl, hlow, hlab⟩, hc⟩ :=
    rootsProg_triple (p := p) (ω := ω) (n := n) (P := P) (Lab := Lab) hw1 h60 hI (by omega) hLw
      s1 rfl
  have hroot : ∀ x : Fin n, st'.mem (Lab + x) = rt (pf s1.mem (P + i * n)) dd x :=
    fun x => hlab x x.2
  have hlen : hs.length = L := slotsR_length L _ hsl
  have htake : hs.take ((M + 1) * Fintype.card (Fin m)) = hs := by
    rw [Fintype.card_fin]; exact List.take_of_length_le (by omega)
  refine ⟨st', _, r1.seq ⟨k, he⟩, hiK, fun j => ?_, fun x => ?_, fun x y => ?_, ?_⟩
  · rw [hlow _ (by have := j.2; omega), hlow _ (by have := j.2; omega)]; exact hE j
  · rw [hroot]; exact rt_lt hI.toShape x.2
  · rw [hroot, hroot, hiff, selF_joined G K S hs M hiK]; simp only [stB, htake]
  · omega

/-- **The law of one level with the selected forest.** For every property `Q` of (index, slot
history), with `E_Q` the event that `levelSelProg` halts with labels whose equality is exactly
connectivity by `selF G S hs M i` for its own draws `(i, hs)` satisfying `Q`, and with the edge
array intact: `E_level[Q ∧ Fits] ≤ P[E_Q] + P[Bad]` and `P[E_Q] ≤ E_level[Q]`, where `E_level`
is the expectation under `levelLaw` (uniform index × slot law; `Ex_levelLaw` gives its averaging
form) and `P[Bad]` is bounded in `level_law`. -/
theorem levelSel_law [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y B Lab M : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ B) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w)
    (h64 : st0.regs 64 = K) (h65 : st0.regs 65 = B) (hBw : 2 ^ B < 2 ^ w) (hB1 : 1 ≤ B)
    (hZL : Z + K * n ≤ Lab) (hLw : Lab + n < 2 ^ w) (hLM : L ≤ (M + 1) * m)
    (Q : ℕ → List ℕ → Prop) :
    let Ev' : Set (ℕ → Bool) := {ω | ∃ st' c,
      Run w p (levelSelProg n m K P Z A T Ev L H TO TL OR Lab) st0 ω st' c ∧
        ∃ i hs n', levelR K B y d L (shift st0.pos ω) = some ((i, hs), n') ∧ Q i hs ∧ i < K ∧
          ExactMinCut.Model.Programs.EdgesIn G st'.mem ∧
          ∀ x y : Fin n, st'.mem (Lab + x) = st'.mem (Lab + y) ↔ G.Joined (selF G S hs M i) x y}
    let bad := Bad (levelR K B y d L) st0.pos (2 ^ w - 2)
    Probability.Ex (levelLaw S K hK0 L)
        (fun x => ({x | Q x.1 x.2 ∧ Fits S Ev T x.2} : Set _).indicator 1 x) ≤
        coins Ev' + coins bad ∧
      coins Ev' ≤ Probability.Ex (levelLaw S K hK0 L)
        (fun x => ({x | Q x.1 x.2} : Set _).indicator 1 x) := by
  intro Ev' bad
  have hlaw := hasLaw_levelR (L := L) S hK0 hK hy hd hm
  refine ⟨?_, ?_⟩
  · rw [← coins_outSet hlaw st0.pos (fun x => Q x.1 x.2 ∧ Fits S Ev T x.2)]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le Ev' bad)
    obtain ⟨⟨i, hs⟩, n', h, hQ, hfit⟩ := hω
    by_cases hlt : n' < 2 ^ w - 2
    · left
      obtain ⟨i', ni, m2, hu, hc, rfl⟩ := bind_eq_some.1 h
      obtain ⟨hs', hsl, hx⟩ := map_eq_some.1 hc
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
      subst hx1; subst hx2
      rw [shift_shift] at hsl
      obtain ⟨st', c, hr, hiK, hE, -, hlab, -⟩ := levelSel_run (p := p) (M := M) hw G S hy hd hin
        h15 hT hLay hsmall hHL hYL h64 h65 hBw hB1 hZL hLw hLM hu hsl (by omega) hfit
      exact ⟨st', c, hr, _, _, ni + m2, h, hQ, hiK, hE, hlab⟩
    · right
      show ((2 ^ w - 2 : ℕ) : ℝ≥0∞) ≤ (levelR K B y d L).bits (shift st0.pos ω)
      rw [bits_of_some h]
      exact_mod_cast (not_lt.1 hlt)
  · rw [← coins_outSet hlaw st0.pos (fun x => Q x.1 x.2)]
    refine measure_mono fun ω hω => ?_
    obtain ⟨st', c, -, i, hs, n', h, hQ, -⟩ := hω
    exact ⟨(i, hs), n', h, hQ⟩

end

end ExactMinCut.Section10.LevelProgram

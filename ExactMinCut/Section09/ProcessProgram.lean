import Mathlib
import ExactMinCut.Section09.CountSamplerProgram
import ExactMinCut.Section09.EventGenProgram

/-!
# The slot process as one randomized machine program

Paper reference: §8.2–§8.3 and §9.2 (the slot process), with Lemma 4.3 (ratio-Poisson sampling).

This file chains three verified machine programs into one randomized program `procProg`:

1. `CountSamplerProgram.slotsProg` draws the slot counts `h[0], …, h[L−1]` from the fair-bit stream
   and stores them at `H, …, H + L − 1` (it refines the bit reader `slotsReader`, whose law is the
   slot law `hist (slotLawS S) L`, `slots_slotLawS`);
2. `setL (procRegs …)` loads the parameter registers (the sampler uses registers `0`–`19` as
   scratch);
3. `EventGen.genProg` writes the event list `evsOf S h`, and `RunProgram.initProg; runProg` runs it
   from the empty state (`EventGen.genRun_triple`).

**Layout** (`TabIn`, word memory): the edge array at `[0, 2m)`, the slot-edge table, the per-batch
offsets and the initial-tree lists all below `H`; the counts at `[H, H + L)`; the event list from
`Ev ≥ H + L`; the flag and label regions from `T` on (`Layout`). The sampler writes only
`[H, H + L)`, so all tables survive it.

**Results.**
* `proc_run` (deterministic, every bit stream): if the slot reader, run on the stream from the
  current position, stops with counts `hs` after `nb` bits, `nb + 2 < 2^w`, and the event list fits
  (`Fits`: `Ev + 2·|evsOf S hs| ≤ T`), then `procProg` halts normally with a memory encoding
  `stOf G K S hs` — the state of the slot model after the history it sampled — at cost
  `≤ 190 nb + (evCost n K + 60)·|evsOf S hs| + procConst`.
* `proc_law` (law transfer): for every property `P` of histories, the probability that `procProg`
  halts encoding `stOf G K S hs` for its sampled history `hs` with `P hs` is
  - at least `E_slot[P ∧ Fits] − P[Bad]` and
  - at most `E_slot[P]`,
  where `E_slot = Probability.Ex (hist (slotLawS S) L)` is the slot model of the §9 analysis and
  `P[Bad] ≤ ∑_{k<L} (9 y_k/d_k + 11)/(2^w − 2)` is the probability that the sampler needs
  `≥ 2^w − 2` bits (a word overflow).
* `proc_cost` (expected cost): on the event that the sampler reads `< 2^w − 2` bits and the events
  fit, the expected operation count is
  `≤ 190 ∑_{k<L}(9 y_k/d_k + 11) + (evCost n K + 60)·E_slot[|evsOf S h|] + procConst`.

**What is not covered.** The merges are quick-find (`evCost n K = O(Kn)` per event), not the
near-linear union–find of the running-time analysis. The tables (slot-edge order, per-batch initial
trees) and the means `y_k/d_k` are inputs in memory. The event `¬ Fits` (too many events for the
reserved region) is not bounded here: `proc_law`'s lower bound is stated on `Fits`.
-/

namespace ExactMinCut.Section09.ProcessProgram

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.StepProgram ExactMinCut.Section08.RunProgram
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Probability ExactMinCut.Section05
open scoped ENNReal NNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-! ### Loading constants into registers -/

/-- `r₁ := c₁; r₂ := c₂; …`. -/
def setL : List (ℕ × ℕ) → Stmt
  | [] => .nop
  | (r, c) :: l => .seq (.assign r (.const c)) (setL l)

/-- Registers after `setL l`. -/
def setRegs (R : ℕ → ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ :=
  l.foldl (fun R x => Function.update R x.1 x.2) R

theorem setL_triple {ω : ℕ → Bool} :
    ∀ (l : List (ℕ × ℕ)) (st : State), (∀ x ∈ l, x.2 < 2 ^ w) →
      Triple w p ω (· = st) (setL l)
        (fun o st' => o = .normal ∧ st'.mem = st.mem ∧ st'.regs = setRegs st.regs l)
        (3 * l.length + 1)
  | [], st, _ => by
    refine triple_conseq (CCLin.T_nop (st := st)) (fun _ h => h) ?_ le_rfl
    rintro o x ⟨ho, rfl⟩; exact ⟨ho, rfl, rfl⟩
  | (r, c) :: l, st, hl => by
    have hc : c < 2 ^ w := hl (r, c) (by simp)
    have t1 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := st) (r := r) (e := .const c) (v := c)
      (by simp [Expr.eval, hc])
    let st1 : State := { st with regs := Function.update st.regs r c }
    have t2 := setL_triple (ω := ω) l st1 (fun x hx => hl x (by simp [hx]))
    refine triple_cost_mono (triple_conseq (CCLin.T_seq t1 t2) (fun _ h => h) ?_ le_rfl) ?_
    · rintro o x ⟨ho, hm, hr⟩
      refine ⟨ho, hm, ?_⟩
      rw [hr]; rfl
    · simp [Expr.size]; omega

/-- The parameter registers of generation and the event loop. -/
def procRegs (n m K B A T Ev L H TO TL OR : ℕ) : List (ℕ × ℕ) :=
  [(0, n), (1, m), (10, B), (11, K), (12, A), (13, T), (21, Ev), (30, L), (31, H), (32, TO),
    (33, TL), (34, OR)]

/-- **The slot process on the machine:** sample the counts, load the parameters, generate the
events, initialise, run. -/
def procProg (n m K B A T Ev L H TO TL OR : ℕ) : Stmt :=
  .seq slotsProg (.seq (setL (procRegs n m K B A T Ev L H TO TL OR))
    (.seq genProg (.seq initProg runProg)))

/-- The constant part of the cost bound. -/
def procConst (n m K L : ℕ) : ℕ := 127 * L + 12 * m + 12 * (K * m) + 16 * (K * n) + 107

/-! ### The tables below `H` -/

variable {n m : ℕ}

/-- The fixed tables, all below the count region `[H, H + L)`, and the edge array. -/
structure TabIn [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m)) (S : Schedule (Fin m))
    (L Ev H TO TL OR : ℕ) (M : ℕ → ℕ) : Prop where
  edges : EdgesIn G M
  edgeLay : 2 * m ≤ H
  cntLay : H + L ≤ Ev
  ord : ∀ j < m, M (OR + j) = (slotEdge (E := Fin m) j : ℕ)
  ordLay : OR + m ≤ H
  toLay : ∀ k < L, k % m = 0 → TO + k / m + 1 < H
  trLen : ∀ k < L, k % m = 0 →
    M (TO + k / m + 1) = M (TO + k / m) + (S.trees (k / m)).length
  trLay : ∀ k < L, k % m = 0 → TL + M (TO + k / m + 1) ≤ H
  trDat : ∀ k < L, k % m = 0 → ∀ t (ht : t < (S.trees (k / m)).length),
    M (TL + (M (TO + k / m) + t)) = ((S.trees (k / m))[t] : ℕ)

/-- After the counts are written at `[H, H + L)`, the generator's input is in place. -/
lemma genIn_of [Nonempty (Fin m)] {G : Multigraph (Fin n) (Fin m)} {S : Schedule (Fin m)}
    {L Ev H TO TL OR : ℕ} {M M' : ℕ → ℕ} (hT : TabIn G S L Ev H TO TL OR M) {hs : List ℕ}
    (hlen : hs.length = L) (hbel : ∀ a, a < H → M' a = M a)
    (hcnt : ∀ j < L, M' (H + j) = hs.getD j 0) :
    GenIn S hs Ev H TO TL OR M' ∧ EdgesIn G M' := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k hk
    rw [hcnt k (hlen ▸ hk), List.getD_eq_getElem _ _ hk]
  · have := hT.cntLay; omega
  · intro j hj
    rw [hbel _ (by have := hT.ordLay; omega)]; exact hT.ord j hj
  · have := hT.ordLay; have := hT.cntLay; omega
  · intro k hk h0
    have := hT.toLay k (hlen ▸ hk) h0; have := hT.cntLay; omega
  · intro k hk h0
    have h1 := hT.toLay k (hlen ▸ hk) h0
    rw [hbel _ h1, hbel _ (by omega)]; exact hT.trLen k (hlen ▸ hk) h0
  · intro k hk h0
    have h1 := hT.toLay k (hlen ▸ hk) h0
    rw [hbel _ h1]
    have := hT.trLay k (hlen ▸ hk) h0; have := hT.cntLay; omega
  · intro k hk h0 t ht
    have h1 := hT.toLay k (hlen ▸ hk) h0
    rw [hbel (TO + k / m) (by omega)]
    have hlen' := hT.trLen k (hlen ▸ hk) h0
    have hlay := hT.trLay k (hlen ▸ hk) h0
    rw [hbel _ (by omega)]; exact hT.trDat k (hlen ▸ hk) h0 t ht
  · intro j
    have hj := j.isLt
    have := hT.edgeLay
    rw [hbel _ (by omega), hbel _ (by omega)]
    exact hT.edges j

/-! ### The deterministic run -/

/-- The event list of the sampled history fits below the flag regions. -/
def Fits [Nonempty (Fin m)] (S : Schedule (Fin m)) (Ev T : ℕ) (hs : List ℕ) : Prop :=
  Ev + 2 * (evsOf S hs).length ≤ T

/-- **The process program, one bit stream.** If the slot reader stops with counts `hs` after `nb`
bits (`nb + 2 < 2^w`) and the events fit, `procProg` halts normally with a memory encoding the
slot model's state `stOf G K S hs`, at cost `≤ 190 nb + (evCost n K + 60) |evsOf S hs| + procConst`.
-/
theorem proc_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K B A T Ev L H TO TL OR Y : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : Layout w n m K B A T)
    (hsmall : ∀ x ∈ procRegs n m K B A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) {ω : ℕ → Bool} {hs : List ℕ}
    {nb : ℕ} (h : slotsReader y d L (shift st0.pos ω) = some (hs, nb)) (hn : nb + 2 < 2 ^ w)
    (hfit : Fits S Ev T hs) :
    ∃ st' c, Run w p (procProg n m K B A T Ev L H TO TL OR) st0 ω st' c ∧
      Enc G K B A T (stOf G K S hs) st'.mem ∧
      c ≤ 190 * nb + (evsOf S hs).length * (evCost n K + 60) + procConst n m K L := by
  have hw1 : 1 ≤ w := by omega
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  obtain ⟨st1, c1, hr1, hm1, hlen, -, -, hoth, hc1⟩ :=
    slots_run (p := p) hw1 hy hd hin h15 hHL hYL h hn
  -- the memory after sampling
  have hbel : ∀ a, a < H → st1.mem a = st0.mem a := fun a ha =>
    hoth a (fun j _ => by omega)
  obtain ⟨hgen, hE⟩ := genIn_of hT hlen hbel hm1
  -- the rest of the program, as a triple from `st1`
  set q := (evsOf S hs).length with hq
  have tS := setL_triple (p := p) (ω := ω) (procRegs n m K B A T Ev L H TO TL OR) st1 hsmall
  have hLay' := hLay
  obtain ⟨hTm, hTA, hAB, hBw⟩ := hLay'
  have hrest : Triple w p ω (· = st1)
      (.seq (setL (procRegs n m K B A T Ev L H TO TL OR)) (.seq genProg (.seq initProg runProg)))
      (fun o st => o = .normal ∧ Enc G K B A T (stOf G K S hs) st.mem)
      (3 * 12 + 1 + (54 * hs.length + 34 * q + 10 +
        (m * 12 + K * m * 12 + K * n * 16 + q * (evCost n K + 26) + 53) + 1) + 1) := by
    refine triple_seq (M := fun st => st.mem = st1.mem ∧
        st.regs = setRegs st1.regs (procRegs n m K B A T Ev L H TO TL OR)) ?_ ?_
    · exact triple_conseq tS (fun _ h => h) (fun o st ⟨ho, hm, hr⟩ => ⟨ho, hm, hr⟩) le_rfl
    · rintro st2 ⟨hm2, hr2⟩
      have hreg : st2.regs 0 = n ∧ st2.regs 10 = B ∧ st2.regs 11 = K ∧ st2.regs 12 = A ∧
          st2.regs 13 = T := by
        rw [hr2]; simp [setRegs, procRegs]
      have hR : GenRegs m Ev hs.length H TO TL OR st2.regs := by
        rw [hr2, hlen]; simp [GenRegs, setRegs, procRegs]
      have hRL : RunLayout w n m K B A T q Ev :=
        ⟨hLay, by have := hT.edgeLay; have := hT.cntLay; omega, hfit⟩
      have t := genRun_triple (p := p) (ω := ω) G S hs st2 (by omega) hRL hreg hR
        (hm2 ▸ hE) (hm2 ▸ hgen)
      exact t st2 rfl
  obtain ⟨k2, o2, st2, c2, he2, ⟨rfl, henc⟩, hc2⟩ := hrest st1 rfl
  refine ⟨st2, c1 + c2 + 1, Run.seq hr1 ⟨k2, he2⟩, henc, ?_⟩
  rw [hlen] at hc2
  have e1 : K * m * 12 = 12 * (K * m) := by ring
  have e2 : K * n * 16 = 16 * (K * n) := by ring
  have e3 : q * (evCost n K + 60) = q * (evCost n K + 26) + 34 * q := by ring
  rw [e1, e2] at hc2
  simp only [procConst]
  rw [e3]
  omega

/-! ### Laws of reader events -/

/-- The probability that a reader with law `μ` stops with an output satisfying `P`. -/
lemma coins_outSet {α : Type} [Countable α] {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ)
    (pos : ℕ) (P : α → Prop) :
    coins {ω | ∃ a n, r (shift pos ω) = some (a, n) ∧ P a} =
      Probability.Ex μ (fun a => ({a | P a} : Set α).indicator 1 a) := by
  classical
  have hset : {ω | ∃ a n, r (shift pos ω) = some (a, n) ∧ P a} =
      shift pos ⁻¹' ⋃ a, {ω | P a ∧ ω ∈ r.Out a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, Out]
    constructor
    · rintro ⟨a, n, h, hP⟩; exact ⟨a, hP, n, h⟩
    · rintro ⟨a, hP, n, h⟩; exact ⟨a, n, h, hP⟩
  have hmeas : ∀ a, MeasurableSet {ω | P a ∧ ω ∈ r.Out a} := fun a => by
    by_cases h : P a
    · simpa [h] using measurableSet_Out hr.1 a
    · simp [h]
  have hdisj : Pairwise (Function.onFun Disjoint fun a => {ω | P a ∧ ω ∈ r.Out a}) := by
    intro a a' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, n, h1⟩ ⟨-, n', h2⟩
    rw [h1] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    exact hne h2.1
  rw [hset, coins_shift pos (MeasurableSet.iUnion hmeas), measure_iUnion hdisj hmeas]
  unfold Probability.Ex
  refine tsum_congr fun a => ?_
  by_cases h : P a
  · simp [h, hr.2 a]
  · simp [h]

/-- The function `ω ↦ f (output of r)` (zero if `r` does not stop), as a sum of indicators. -/
def outFun {α : Type} (r : Reader α) (pos : ℕ) (f : α → ℝ≥0∞) (ω : ℕ → Bool) : ℝ≥0∞ :=
  ∑' a, (shift pos ⁻¹' r.Out a).indicator (fun _ => f a) ω

lemma outFun_eq {α : Type} {r : Reader α} {pos : ℕ} {f : α → ℝ≥0∞} {ω : ℕ → Bool} {a : α}
    {n : ℕ} (h : r (shift pos ω) = some (a, n)) : outFun r pos f ω = f a := by
  classical
  unfold outFun
  rw [tsum_eq_single a]
  · rw [Set.indicator_of_mem (show ω ∈ shift pos ⁻¹' r.Out a from ⟨n, h⟩)]
  · intro b hb
    rw [Set.indicator_of_notMem]
    rintro ⟨n', h'⟩
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    exact hb h'.1.symm

lemma measurable_outFun {α : Type} [Countable α] {r : Reader α} (hr : r.Det) (pos : ℕ)
    (f : α → ℝ≥0∞) : Measurable (outFun r pos f) :=
  Measurable.tsum fun a =>
    measurable_const.indicator ((measurable_shift pos) (measurableSet_Out hr a))

/-- The expectation of `f (output)` is `Probability.Ex μ f`. -/
lemma lintegral_outFun {α : Type} [Countable α] {r : Reader α} {μ : PMF α} (hr : r.HasLaw μ)
    (pos : ℕ) (f : α → ℝ≥0∞) : ∫⁻ ω, outFun r pos f ω ∂coins = Probability.Ex μ f := by
  unfold outFun Probability.Ex
  rw [lintegral_tsum fun a => (measurable_const.indicator
    ((measurable_shift pos) (measurableSet_Out hr.1 a))).aemeasurable]
  refine tsum_congr fun a => ?_
  rw [lintegral_indicator_const ((measurable_shift pos) (measurableSet_Out hr.1 a)),
    coins_shift pos (measurableSet_Out hr.1 a), hr.2 a, mul_comm]

/-! ### Law and cost of the process program -/

section Main

variable [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m)) (S : Schedule (Fin m))
  {K B A T Ev L H TO TL OR Y : ℕ} {y d : ℕ → ℝ}

/-- **Law of the process program.** For every property `P` of slot histories, let `E_P` be the
event that `procProg` halts with a memory encoding `stOf G K S hs` for the history `hs` it sampled,
and `P hs`. Then `E_slot[P ∧ Fits] ≤ P[E_P] + P[Bad]`, `P[E_P] ≤ E_slot[P]`, and
`P[Bad] ≤ ∑_{k<L} (9 y_k/d_k + 11)/(2^w − 2)`, where `E_slot` is the slot law of §9. -/
theorem proc_law (hw : 2 ≤ w) (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k) {st0 : State}
    (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : Layout w n m K B A T)
    (hsmall : ∀ x ∈ procRegs n m K B A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) (P : List ℕ → Prop) :
    let E : Set (ℕ → Bool) := {ω | ∃ st' c, Run w p (procProg n m K B A T Ev L H TO TL OR) st0 ω
      st' c ∧ ∃ hs nb, slotsReader y d L (shift st0.pos ω) = some (hs, nb) ∧ P hs ∧
        Enc G K B A T (stOf G K S hs) st'.mem}
    let bad := Bad (slotsReader y d L) st0.pos (2 ^ w - 2)
    Probability.Ex (hist (slotLawS S) L) (fun hs => ({hs | P hs ∧ Fits S Ev T hs} : Set _).indicator 1 hs) ≤
        coins E + coins bad ∧
      coins E ≤ Probability.Ex (hist (slotLawS S) L) (fun hs => ({hs | P hs} : Set _).indicator 1 hs) ∧
      coins bad ≤ (∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) /
        ((2 ^ w - 2 : ℕ) : ℝ≥0∞) := by
  intro E bad
  have hlaw : (slotsReader y d L).HasLaw (hist (slotLawS S) L) := slots_slotLawS S hy hd hm L
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  refine ⟨?_, ?_, (slotsProg_law (p := p) S hw hy hd hm hin h15 hHL hYL []).2.2⟩
  · rw [← coins_outSet hlaw st0.pos (fun hs => P hs ∧ Fits S Ev T hs)]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le E bad)
    obtain ⟨hs, nb, h, hP, hfit⟩ := hω
    by_cases hlt : nb < 2 ^ w - 2
    · left
      obtain ⟨st', c, hr, henc, -⟩ := proc_run (p := p) hw G S hy hd hin h15 hT hLay hsmall
        hHL hYL h (by omega) hfit
      exact ⟨st', c, hr, hs, nb, h, hP, henc⟩
    · right
      show ((2 ^ w - 2 : ℕ) : ℝ≥0∞) ≤ (slotsReader y d L).bits (shift st0.pos ω)
      rw [bits_of_some h]
      exact_mod_cast (not_lt.1 hlt)
  · rw [← coins_outSet hlaw st0.pos P]
    refine measure_mono fun ω hω => ?_
    obtain ⟨st', c, -, hs, nb, h, hP, -⟩ := hω
    exact ⟨hs, nb, h, hP⟩

/-- **Expected operation count of the process program.** On the event that the sampler reads
fewer than `2^w − 2` bits and the events fit, the expected cost is at most
`190 ∑_{k<L} (9 y_k/d_k + 11) + (evCost n K + 60) E_slot[|evsOf S h|] + procConst`. -/
theorem proc_cost (hw : 2 ≤ w) (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k) {st0 : State}
    (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : Layout w n m K B A T)
    (hsmall : ∀ x ∈ procRegs n m K B A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) :
    let good : Set (ℕ → Bool) := {ω | ∃ hs nb, slotsReader y d L (shift st0.pos ω) =
      some (hs, nb) ∧ nb < 2 ^ w - 2 ∧ Fits S Ev T hs}
    ∫⁻ ω, good.indicator (haltCost w p (procProg n m K B A T Ev L H TO TL OR) st0) ω ∂coins ≤
      190 * (∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) +
        ((evCost n K + 60 : ℕ) : ℝ≥0∞) *
          Probability.Ex (hist (slotLawS S) L) (fun hs => ((evsOf S hs).length : ℝ≥0∞)) +
        ((procConst n m K L : ℕ) : ℝ≥0∞) := by
  intro good
  have hlaw : (slotsReader y d L).HasLaw (hist (slotLawS S) L) := slots_slotLawS S hy hd hm L
  set R := slotsReader y d L
  set C : ℝ≥0∞ := ((evCost n K + 60 : ℕ) : ℝ≥0∞)
  set D : ℝ≥0∞ := ((procConst n m K L : ℕ) : ℝ≥0∞)
  set g := outFun R st0.pos (fun hs => ((evsOf S hs).length : ℝ≥0∞))
  have hpt : ∀ ω, good.indicator (haltCost w p (procProg n m K B A T Ev L H TO TL OR) st0) ω ≤
      190 * R.bits (shift st0.pos ω) + C * g ω + D := by
    intro ω
    by_cases hg : ω ∈ good
    · rw [Set.indicator_of_mem hg]
      obtain ⟨hs, nb, h, hlt, hfit⟩ := hg
      have h4 : 4 ≤ 2 ^ w := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      obtain ⟨st', c, ⟨k, he⟩, -, hc⟩ := proc_run (p := p) hw G S hy hd hin h15 hT hLay hsmall
        hHL hYL h (by omega) hfit
      rw [haltCost_eq he, bits_of_some h, show g ω = _ from outFun_eq h]
      have : (c : ℝ≥0∞) ≤ ((190 * nb + (evsOf S hs).length * (evCost n K + 60) +
          procConst n m K L : ℕ) : ℝ≥0∞) := by exact_mod_cast hc
      refine this.trans (le_of_eq ?_)
      simp only [C, D]; push_cast; ring
    · rw [Set.indicator_of_notMem hg]; exact bot_le
  have hmb : Measurable fun ω => R.bits (shift st0.pos ω) :=
    (measurable_bits hlaw.1).comp (measurable_shift st0.pos)
  have hmg : Measurable g := measurable_outFun hlaw.1 st0.pos _
  calc ∫⁻ ω, good.indicator (haltCost w p (procProg n m K B A T Ev L H TO TL OR) st0) ω ∂coins
      ≤ ∫⁻ ω, (190 * R.bits (shift st0.pos ω) + C * g ω + D) ∂coins := lintegral_mono hpt
    _ = 190 * EBits R + C * Probability.Ex (hist (slotLawS S) L)
          (fun hs => ((evsOf S hs).length : ℝ≥0∞)) + D := by
      rw [lintegral_add_right _ measurable_const,
        lintegral_add_left (hmb.const_mul _) _, lintegral_const_mul _ hmb,
        lintegral_const_mul _ hmg, lintegral_shift st0.pos (measurable_bits hlaw.1),
        lintegral_outFun hlaw st0.pos]
      simp [EBits]
    _ ≤ _ := by
      gcongr
      exact EBits_slotsReader hy hd L

end Main

end

end ExactMinCut.Section09.ProcessProgram

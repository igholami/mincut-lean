import Mathlib
import ExactMinCut.Section09.ProcessProgram
import ExactMinCut.Section08.UnionFind
import ExactMinCut.Section09.SlotCoupling2

/-!
# The slot process on the machine with union–find partitions

Paper reference: §8.2–§8.3 and §9.2 (the slot process), with Lemma 4.3 (ratio-Poisson sampling).

`ProcessProgram.procProg` runs the slot process with quick-find partitions (`O(Kn)` per event).
This file re-targets it to the union-by-size partitions of `Section08.UnionFind`
(`O(K log n)` per event):

* `genRunUF_triple`: event generation, then `initProgUF; runProgUF`, ends in a memory encoding
  (`EncU`) the slot model's state `stOf G K S h`;
* `procProgUF` = sample the counts, load the parameters, generate, initialise, run;
* `procUF_run`, `procUF_law`, `procUF_cost`: the analogues of `proc_run`, `proc_law`, `proc_cost`,
  with per-event cost `evCostU n K + 60`, `evCostU n K = K (28 ⌊log₂ n⌋ + 82) + 74`.

**The event region.** The event list must fit below the flag regions (`Fits S Ev T hs`). This
file bounds the probability that it does not:
* `Ex_pois_id`: a Poisson count has mean `m`;
* `Ex_len_evsOf`: under the slot law, the expected number of events is
  `∑_{k<L} (trLen S k + mean_k)` (initial-tree insertions plus expected occurrences);
* `notFits_le`: if `Ev + 2·cap ≤ T` then `(cap + 1) · P_slot[¬ Fits] ≤ E_slot[|evsOf S h|]`
  (Markov);
* `procUF_law_full`: `E_slot[P] ≤ P[E_P] + P[Bad] + P_slot[¬Fits]`, all three error terms bounded.

**Not covered.** Path compression (inverse-Ackermann amortised cost); the tables and means are
inputs in memory.
-/

namespace ExactMinCut.Section09.ProcessProgramUF

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.StepProgram ExactMinCut.Section08.RunProgram
  ExactMinCut.Section08.UnionFind
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Probability ExactMinCut.Section05 Finset
open scoped ENNReal NNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-! ### Generation, then the union–find run -/

/-- **Generation, initialisation and run with union–find partitions.** -/
theorem genRunUF_triple {n m : ℕ} [Nonempty (Fin m)] {ω : ℕ → Bool}
    (G : Multigraph (Fin n) (Fin m)) (S : Schedule (Fin m)) (h : List ℕ)
    {K P Z A T Ev H TO TL OR : ℕ} (st0 : State)
    (hw : 2 < 2 ^ w) (hL : RunLayoutU w n m K P Z A T (evsOf S h).length Ev)
    (hreg : st0.regs 0 = n ∧ st0.regs 9 = Z ∧ st0.regs 10 = P ∧ st0.regs 11 = K ∧
      st0.regs 12 = A ∧ st0.regs 13 = T)
    (hR : GenRegs m Ev h.length H TO TL OR st0.regs) (hE : EdgesIn G st0.mem)
    (hin : GenIn S h Ev H TO TL OR st0.mem) :
    Triple w p ω (· = st0) (.seq genProg (.seq initProgUF runProgUF))
      (fun o st => o = .normal ∧ EncU G K P Z A T (stOf G K S h) st.mem)
      (54 * h.length + 34 * (evsOf S h).length + 10 +
        (m * 12 + K * m * 12 + K * n * 28 + (evsOf S h).length * (evCostU n K + 26) + 71) +
          1) := by
  have hL' := hL
  obtain ⟨⟨hTm, hTA, hAP, hPZ, hZw, hKw⟩, hmEv, hEvT⟩ := hL'
  have hW : Ev + 2 * (evsOf S h).length < 2 ^ w := by omega
  have t1 := genProg_triple (p := p) (ω := ω) st0 hw hW hR hin
  refine triple_seq t1 ?_
  intro st hB
  obtain ⟨h0, h9, h10, h11, h12, h13⟩ := hreg
  obtain ⟨r1, r21, -⟩ := hR
  have hreg' : RunRegsU n m K P Z A T (evsOf S h).length Ev st.regs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hB.2.1, ?_⟩ <;>
      rw [hB.1 _ (by simp [Scr])] <;> assumption
  have hE' : EdgesIn G st.mem := by
    intro j
    have hj := j.isLt
    rw [hB.2.2.1 _ (by omega), hB.2.2.1 _ (by omega)]
    exact hE j
  have := runAllUF_triple (p := p) (ω := ω) G (evsOf S h) st hw hL hreg' hE' hB.2.2.2
  rw [stOf_eq_run]
  exact this st rfl

/-! ### The process program -/

/-- The parameter registers of generation and the union–find event loop. -/
def procRegsU (n m K P Z A T Ev L H TO TL OR : ℕ) : List (ℕ × ℕ) :=
  [(0, n), (1, m), (9, Z), (10, P), (11, K), (12, A), (13, T), (21, Ev), (30, L), (31, H),
    (32, TO), (33, TL), (34, OR)]

/-- **The slot process on the machine, union–find partitions.** -/
def procProgUF (n m K P Z A T Ev L H TO TL OR : ℕ) : Stmt :=
  .seq slotsProg (.seq (setL (procRegsU n m K P Z A T Ev L H TO TL OR))
    (.seq genProg (.seq initProgUF runProgUF)))

/-- The constant part of the cost bound. -/
def procConstU (n m K L : ℕ) : ℕ := 127 * L + 12 * m + 12 * (K * m) + 28 * (K * n) + 130

variable {n m : ℕ}

/-- **The union–find process program, one bit stream.** If the slot reader stops with counts `hs`
after `nb` bits (`nb + 2 < 2^w`) and the events fit, `procProgUF` halts normally with a memory
encoding `stOf G K S hs`, at cost `≤ 190 nb + (evCostU n K + 60) |evsOf S hs| + procConstU`. -/
theorem procUF_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P Z A T Ev L H TO TL OR Y : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) {ω : ℕ → Bool} {hs : List ℕ}
    {nb : ℕ} (h : slotsReader y d L (shift st0.pos ω) = some (hs, nb)) (hn : nb + 2 < 2 ^ w)
    (hfit : Fits S Ev T hs) :
    ∃ st' c, Run w p (procProgUF n m K P Z A T Ev L H TO TL OR) st0 ω st' c ∧
      EncU G K P Z A T (stOf G K S hs) st'.mem ∧
      c ≤ 190 * nb + (evsOf S hs).length * (evCostU n K + 60) + procConstU n m K L := by
  have hw1 : 1 ≤ w := by omega
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  obtain ⟨st1, c1, hr1, hm1, hlen, -, -, hoth, hc1⟩ :=
    slots_run (p := p) hw1 hy hd hin h15 hHL hYL h hn
  have hbel : ∀ a, a < H → st1.mem a = st0.mem a := fun a ha =>
    hoth a (fun j _ => by omega)
  obtain ⟨hgen, hE⟩ := genIn_of hT hlen hbel hm1
  set q := (evsOf S hs).length with hq
  have tS := setL_triple (p := p) (ω := ω) (procRegsU n m K P Z A T Ev L H TO TL OR) st1 hsmall
  have hrest : Triple w p ω (· = st1)
      (.seq (setL (procRegsU n m K P Z A T Ev L H TO TL OR))
        (.seq genProg (.seq initProgUF runProgUF)))
      (fun o st => o = .normal ∧ EncU G K P Z A T (stOf G K S hs) st.mem)
      (3 * 13 + 1 + (54 * hs.length + 34 * q + 10 +
        (m * 12 + K * m * 12 + K * n * 28 + q * (evCostU n K + 26) + 71) + 1) + 1) := by
    refine triple_seq (M := fun st => st.mem = st1.mem ∧
        st.regs = setRegs st1.regs (procRegsU n m K P Z A T Ev L H TO TL OR)) ?_ ?_
    · exact triple_conseq tS (fun _ h => h) (fun o st ⟨ho, hm, hr⟩ => ⟨ho, hm, hr⟩) le_rfl
    · rintro st2 ⟨hm2, hr2⟩
      have hreg : st2.regs 0 = n ∧ st2.regs 9 = Z ∧ st2.regs 10 = P ∧ st2.regs 11 = K ∧
          st2.regs 12 = A ∧ st2.regs 13 = T := by
        rw [hr2]; simp [setRegs, procRegsU]
      have hR : GenRegs m Ev hs.length H TO TL OR st2.regs := by
        rw [hr2, hlen]; simp [GenRegs, setRegs, procRegsU]
      have hRL : RunLayoutU w n m K P Z A T q Ev :=
        ⟨hLay, by have := hT.edgeLay; have := hT.cntLay; omega, hfit⟩
      have t := genRunUF_triple (p := p) (ω := ω) G S hs st2 (by omega) hRL hreg hR
        (hm2 ▸ hE) (hm2 ▸ hgen)
      exact t st2 rfl
  obtain ⟨k2, o2, st2, c2, he2, ⟨rfl, henc⟩, hc2⟩ := hrest st1 rfl
  refine ⟨st2, c1 + c2 + 1, Run.seq hr1 ⟨k2, he2⟩, henc, ?_⟩
  rw [hlen] at hc2
  have e1 : K * m * 12 = 12 * (K * m) := by ring
  have e2 : K * n * 28 = 28 * (K * n) := by ring
  have e3 : q * (evCostU n K + 60) = q * (evCostU n K + 26) + 34 * q := by ring
  rw [e1, e2] at hc2
  simp only [procConstU]
  rw [e3]
  omega

section Main

variable [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m)) (S : Schedule (Fin m))
  {K P Z A T Ev L H TO TL OR Y : ℕ} {y d : ℕ → ℝ}

/-- **Law of the union–find process program.** As `proc_law`: for every property `P` of slot
histories, `E_slot[P ∧ Fits] ≤ P[E_P] + P[Bad]`, `P[E_P] ≤ E_slot[P]`, and
`P[Bad] ≤ ∑_{k<L} (9 y_k/d_k + 11)/(2^w − 2)`. -/
theorem procUF_law (hw : 2 ≤ w) (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k) {st0 : State}
    (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) (Q : List ℕ → Prop) :
    let E : Set (ℕ → Bool) := {ω | ∃ st' c,
      Run w p (procProgUF n m K P Z A T Ev L H TO TL OR) st0 ω st' c ∧
        ∃ hs nb, slotsReader y d L (shift st0.pos ω) = some (hs, nb) ∧ Q hs ∧
          EncU G K P Z A T (stOf G K S hs) st'.mem}
    let bad := CountSamplerProgram.Bad (slotsReader y d L) st0.pos (2 ^ w - 2)
    Probability.Ex (hist (slotLawS S) L)
        (fun hs => ({hs | Q hs ∧ Fits S Ev T hs} : Set _).indicator 1 hs) ≤
        coins E + coins bad ∧
      coins E ≤ Probability.Ex (hist (slotLawS S) L)
        (fun hs => ({hs | Q hs} : Set _).indicator 1 hs) ∧
      coins bad ≤ (∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) /
        ((2 ^ w - 2 : ℕ) : ℝ≥0∞) := by
  intro E bad
  have hlaw : (slotsReader y d L).HasLaw (hist (slotLawS S) L) := slots_slotLawS S hy hd hm L
  refine ⟨?_, ?_, (slotsProg_law (p := p) S hw hy hd hm hin h15 hHL hYL []).2.2⟩
  · rw [← coins_outSet hlaw st0.pos (fun hs => Q hs ∧ Fits S Ev T hs)]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le E bad)
    obtain ⟨hs, nb, h, hP, hfit⟩ := hω
    by_cases hlt : nb < 2 ^ w - 2
    · left
      obtain ⟨st', c, hr, henc, -⟩ := procUF_run (p := p) hw G S hy hd hin h15 hT hLay hsmall
        hHL hYL h (by omega) hfit
      exact ⟨st', c, hr, hs, nb, h, hP, henc⟩
    · right
      show ((2 ^ w - 2 : ℕ) : ℝ≥0∞) ≤ (slotsReader y d L).bits (shift st0.pos ω)
      rw [bits_of_some h]
      exact_mod_cast (not_lt.1 hlt)
  · rw [← coins_outSet hlaw st0.pos Q]
    refine measure_mono fun ω hω => ?_
    obtain ⟨st', c, -, hs, nb, h, hP, -⟩ := hω
    exact ⟨hs, nb, h, hP⟩

/-- **Expected operation count of the union–find process program**, on the event that the sampler
reads fewer than `2^w − 2` bits and the events fit. -/
theorem procUF_cost (hw : 2 ≤ w) (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k) {st0 : State}
    (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) :
    let good : Set (ℕ → Bool) := {ω | ∃ hs nb, slotsReader y d L (shift st0.pos ω) =
      some (hs, nb) ∧ nb < 2 ^ w - 2 ∧ Fits S Ev T hs}
    ∫⁻ ω, good.indicator (haltCost w p (procProgUF n m K P Z A T Ev L H TO TL OR) st0) ω ∂coins ≤
      190 * (∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) +
        ((evCostU n K + 60 : ℕ) : ℝ≥0∞) *
          Probability.Ex (hist (slotLawS S) L) (fun hs => ((evsOf S hs).length : ℝ≥0∞)) +
        ((procConstU n m K L : ℕ) : ℝ≥0∞) := by
  intro good
  have hlaw : (slotsReader y d L).HasLaw (hist (slotLawS S) L) := slots_slotLawS S hy hd hm L
  set R := slotsReader y d L
  set C : ℝ≥0∞ := ((evCostU n K + 60 : ℕ) : ℝ≥0∞)
  set D : ℝ≥0∞ := ((procConstU n m K L : ℕ) : ℝ≥0∞)
  set g := outFun R st0.pos (fun hs => ((evsOf S hs).length : ℝ≥0∞))
  have hpt : ∀ ω, good.indicator (haltCost w p (procProgUF n m K P Z A T Ev L H TO TL OR) st0) ω ≤
      190 * R.bits (shift st0.pos ω) + C * g ω + D := by
    intro ω
    by_cases hg : ω ∈ good
    · rw [Set.indicator_of_mem hg]
      obtain ⟨hs, nb, h, hlt, hfit⟩ := hg
      have h4 : 4 ≤ 2 ^ w := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      obtain ⟨st', c, ⟨k, he⟩, -, hc⟩ := procUF_run (p := p) hw G S hy hd hin h15 hT hLay hsmall
        hHL hYL h (by omega) hfit
      rw [haltCost_eq he, bits_of_some h, show g ω = _ from outFun_eq h]
      have : (c : ℝ≥0∞) ≤ ((190 * nb + (evsOf S hs).length * (evCostU n K + 60) +
          procConstU n m K L : ℕ) : ℝ≥0∞) := by exact_mod_cast hc
      refine this.trans (le_of_eq ?_)
      simp only [C, D]; push_cast; ring
    · rw [Set.indicator_of_notMem hg]; exact bot_le
  have hmb : Measurable fun ω => R.bits (shift st0.pos ω) :=
    (measurable_bits hlaw.1).comp (measurable_shift st0.pos)
  have hmg : Measurable g := measurable_outFun hlaw.1 st0.pos _
  calc ∫⁻ ω, good.indicator (haltCost w p (procProgUF n m K P Z A T Ev L H TO TL OR) st0) ω ∂coins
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

/-! ### The expected number of events -/

/-- A Poisson count has mean `m`. -/
theorem Ex_pois_id (μ : ℝ≥0) : Probability.Ex (poisPMF μ) (fun x => (x : ℝ≥0∞)) = ENNReal.ofReal μ := by
  unfold Probability.Ex
  rw [tsum_eq_zero_add' (f := fun x => poisPMF μ x * (x : ℝ≥0∞)) ENNReal.summable]
  have hterm : ∀ x : ℕ, poisPMF μ (x + 1) * ((x + 1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal μ * poisPMF μ x := by
    intro x
    rw [poisPMF_apply, poisPMF_apply, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (pp_nonneg μ.coe_nonneg _), mul_comm (pp μ (x + 1)), ← pp_succ,
      ENNReal.ofReal_mul μ.coe_nonneg]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- The number of initial-tree insertions in slot `k`. -/
def trLen [Nonempty (Fin m)] (S : Schedule (Fin m)) (k : ℕ) : ℕ :=
  if k % m = 0 then (S.trees (slotBatch (E := Fin m) k)).length else 0

lemma slotEvents_length [Nonempty (Fin m)] (S : Schedule (Fin m)) (k x : ℕ) :
    (slotEvents S k x).length = trLen S k + x := by
  unfold slotEvents trLen
  rw [Fintype.card_fin]
  split_ifs <;> simp

lemma Ex_finsum {α : Type*} (μ : PMF α) (s : Finset ℕ) (f : ℕ → α → ℝ≥0∞) :
    Probability.Ex μ (fun a => ∑ k ∈ s, f k a) = ∑ k ∈ s, Probability.Ex μ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Ex_const μ 0
  | insert k s hk ih =>
    simp only [sum_insert hk]
    rw [Ex_add, ih]

/-- **The expected number of events** under the slot law: initial-tree insertions plus the
expected occurrences `∑_k mean_k`. -/
theorem Ex_len_evsOf [Nonempty (Fin m)] (S : Schedule (Fin m)) (L : ℕ) :
    Probability.Ex (hist (slotLawS S) L) (fun h => ((evsOf S h).length : ℝ≥0∞)) =
      ∑ k ∈ range L, (((trLen S k : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal (S.mean (slotBatch (E := Fin m) k) (slotEdge k))) := by
  set Qk : ℕ → PMF ℕ := fun k => poisPMF (S.mean (slotBatch (E := Fin m) k) (slotEdge k))
  have hS : slotLawS S = fun h => Qk h.length := rfl
  rw [Ex_congr_supp (g := fun h => ∑ k ∈ range L,
    (((trLen S k : ℕ) : ℝ≥0∞) + ((h.getD k 0 : ℕ) : ℝ≥0∞)))]
  · rw [Ex_finsum]
    refine sum_congr rfl fun k hk => ?_
    rw [Ex_add, Ex_const, hS, Ex_hist_coord Qk (fun x => (x : ℝ≥0∞)) L k (mem_range.1 hk)]
    simp only [Qk]
    rw [Ex_pois_id]
  · intro h hh
    have hlen := hist_length _ L h hh
    rw [length_evsOf, hlen]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    rw [slotEvents_length]
    push_cast; rfl

/-- **The event region is large enough with high probability** (Markov): if `Ev + 2·cap ≤ T`,
then `(cap + 1) · P_slot[¬ Fits] ≤ E_slot[|evsOf S h|]`. -/
theorem notFits_le [Nonempty (Fin m)] (S : Schedule (Fin m)) (L : ℕ) {Ev T cap : ℕ}
    (hcap : Ev + 2 * cap ≤ T) :
    ((cap + 1 : ℕ) : ℝ≥0∞) *
        Probability.Ex (hist (slotLawS S) L)
          (fun hs => ({hs | ¬ Fits S Ev T hs} : Set _).indicator 1 hs) ≤
      Probability.Ex (hist (slotLawS S) L) (fun h => ((evsOf S h).length : ℝ≥0∞)) := by
  unfold Probability.Ex
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun hs => ?_
  rw [mul_left_comm]
  gcongr
  by_cases hf : Fits S Ev T hs
  · simp [hf]
  · simp only [Set.indicator_of_mem (show hs ∈ {hs | ¬ Fits S Ev T hs} from hf), Pi.one_apply,
      mul_one]
    have : cap + 1 ≤ (evsOf S hs).length := by unfold Fits at hf; omega
    exact_mod_cast this

/-- **Law of the union–find process program, with every error term bounded.** For every property
`Q` of slot histories:
`E_slot[Q] ≤ P[E_Q] + P[Bad] + P_slot[¬ Fits]`, where `P[Bad] ≤ ∑_{k<L}(9 y_k/d_k + 11)/(2^w−2)`
(`procUF_law`) and, if `Ev + 2·cap ≤ T`,
`(cap+1) · P_slot[¬ Fits] ≤ ∑_{k<L} (trLen S k + mean_k)` (`notFits_le`, `Ex_len_evsOf`). -/
theorem procUF_law_full [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m)) (S : Schedule (Fin m))
    {K P Z A T Ev L H TO TL OR Y cap : ℕ} {y d : ℕ → ℝ}
    (hw : 2 ≤ w) (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k) {st0 : State}
    (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutU w n m K P Z A T)
    (hsmall : ∀ x ∈ procRegsU n m K P Z A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) (hcap : Ev + 2 * cap ≤ T)
    (Q : List ℕ → Prop) :
    let E : Set (ℕ → Bool) := {ω | ∃ st' c,
      Run w p (procProgUF n m K P Z A T Ev L H TO TL OR) st0 ω st' c ∧
        ∃ hs nb, slotsReader y d L (shift st0.pos ω) = some (hs, nb) ∧ Q hs ∧
          EncU G K P Z A T (stOf G K S hs) st'.mem}
    let bad := CountSamplerProgram.Bad (slotsReader y d L) st0.pos (2 ^ w - 2)
    let nf := Probability.Ex (hist (slotLawS S) L)
      (fun hs => ({hs | ¬ Fits S Ev T hs} : Set _).indicator 1 hs)
    Probability.Ex (hist (slotLawS S) L) (fun hs => ({hs | Q hs} : Set _).indicator 1 hs) ≤
        coins E + coins bad + nf ∧
      coins bad ≤ (∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) /
        ((2 ^ w - 2 : ℕ) : ℝ≥0∞) ∧
      ((cap + 1 : ℕ) : ℝ≥0∞) * nf ≤
        ∑ k ∈ range L, (((trLen S k : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (S.mean (slotBatch (E := Fin m) k) (slotEdge k))) := by
  intro E bad nf
  obtain ⟨h1, -, h3⟩ := procUF_law (p := p) G S hw hy hd hm hin h15 hT hLay hsmall hHL hYL Q
  refine ⟨?_, h3, ?_⟩
  · calc Probability.Ex (hist (slotLawS S) L) (fun hs => ({hs | Q hs} : Set _).indicator 1 hs)
        ≤ Probability.Ex (hist (slotLawS S) L) (fun hs =>
            ({hs | Q hs ∧ Fits S Ev T hs} : Set _).indicator 1 hs +
              ({hs | ¬ Fits S Ev T hs} : Set _).indicator 1 hs) := by
          refine Ex_mono _ fun hs => ?_
          by_cases hq : Q hs
          · by_cases hf : Fits S Ev T hs
            · simp [Set.indicator, hq, hf]
            · simp [Set.indicator, hq, hf]
          · simp [Set.indicator, hq]
      _ = _ := Ex_add _ _ _
      _ ≤ coins E + coins bad + nf := by gcongr
  · rw [← Ex_len_evsOf S L]
    exact notFits_le S L hcap

end

end ExactMinCut.Section09.ProcessProgramUF

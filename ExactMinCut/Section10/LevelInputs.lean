import Mathlib
import ExactMinCut.Section09.CountSamplerProgram
import ExactMinCut.Section09.GridProgram
import ExactMinCut.Section07.Lemma_7_1

/-!
# A level's inputs on the machine: initial-tree priorities and slot means

Paper reference: §8.2, Algorithm 2 step 1 ("Generate geometric priorities …"), step 2 ("Generate
independent Poisson counts … Assign rounded keys … construct the integer-multiple comparison
tables"); Lemma 8.3 (cell means are capacity times cell length).

The §10 level program (`Section10/LevelFull.lean`) reads its schedule inputs from memory. This file
computes two of them on the machine and proves their correctness:

**(1) The priorities `R_f` of the initial-tree edges** (geometric, `P[R = j] = 2^{-(j+1)}`).
* `priR m` reads `m` geometric counts with the verified reader `geomR`; `hasLaw_priR`: its law is
  `priLaw m`, and `priLaw_apply` evaluates it in closed form.
* `priFLaw m` is the induced law on priority vectors `Fin m → ℕ`; `priFLaw_apply`: it is the
  product of the geometric laws, and **`priFLaw_toMeasure`: it is exactly `priorityLaw`**, the
  priority law of `jointLaw` (`Section07`), i.e. the law the faithful step uses.
* `priProg` (loop over `f < m`: `geomProg`, store at `PR + f`) **refines** `priR m`
  (`pri_run`, `priProg_refines`); `priProg_law`: the stored priorities have the law `priLaw m` up
  to the bad event of reading too many bits, whose probability is at most `2m/N`
  (`EBits_priR`, `bad_le`).

**(2) The slot means as word-multiple ratios** (`mean_run`): for slots `k < L`, the program
`meanW` reads the slot's edge `a_k` (word table `OR`), its capacity `c_{a_k}` (real memory) and a
shift `s_k` (word table), and writes `y_k = 2^{s_k} · c_{a_k}` at `Y + 2k` and
`d_k = Den · 1` at `Y + 2k + 1` — exactly the layout `CountSamplerProgram.SlotIn` reads. By
`GridProgram.cell_mean_ratio`, `y_k/d_k = c_{a_k} · (1/(2^{r_k}·2D))`, the mean of a grid cell at
level `r_k = E0 − s_k`, when `Den = 2^{E0}·2D` (`meanW_ratio`).

**Not done (honest scope).**
* **Batch enumeration and tree batch indices.** The analysis schedule `gridSchedule` orders batches
  by `SlotCoupling.batchT`, defined by `Classical.choose`; the machine cannot reproduce that
  sequence, and identifying a machine-generated word sequence with `batchT` is not proved here. The
  per-slot shifts `s_k` and the slot-edge table are therefore inputs of `meanW`. (`GridProgram`
  shows grid points compare as words and verifies the tree-time test `treeCmp`.)
* **Slot-edge table.** `slotEdge` is defined through `Fintype.equivFin`, i.e. `Trunc.out`
  (`Classical.choice`); it is not provably the identity even on `Fin m`, so the table `OR` stays an
  input.
* **Initial trees themselves** (a sample of the predecessor law) come from an inner recursive run.
-/

namespace ExactMinCut.Section10.LevelInputs

open MeasureTheory ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section05
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Probability
open scoped ENNReal

noncomputable section

/-! ### (1) Priorities: the reader and its exact law -/

/-- Read `k` geometric counts, the first one first. -/
def priR : ℕ → Reader (List ℕ)
  | 0 => pure []
  | k + 1 => bind geomR fun c => map (fun l => c :: l) (priR k)

/-- The law of `priR`. -/
def priLaw : ℕ → PMF (List ℕ)
  | 0 => PMF.pure []
  | k + 1 => geomPMF.bind fun c => (priLaw k).map fun l => c :: l

theorem hasLaw_priR : ∀ k, (priR k).HasLaw (priLaw k)
  | 0 => hasLaw_pure []
  | k + 1 => hasLaw_bind hasLaw_geomR fun _ => hasLaw_map _ (hasLaw_priR k)

lemma map_cons_apply (μ : PMF (List ℕ)) (c : ℕ) (l : List ℕ) :
    (μ.map fun t => c :: t) l = if l.head? = some c then μ l.tail else 0 := by
  rw [PMF.map_apply]
  cases l with
  | nil => simp
  | cons a t =>
    by_cases h : a = c
    · subst h
      rw [tsum_eq_single t (fun b hb => by simp [Ne.symm hb])]
      simp
    · simp [h]

/-- **Closed form of the priority law.** -/
theorem priLaw_apply : ∀ (k : ℕ) (l : List ℕ),
    priLaw k l = if l.length = k then (l.map geomPMF).prod else 0
  | 0, l => by cases l <;> simp [priLaw, PMF.pure_apply]
  | k + 1, l => by
    rw [priLaw, PMF.bind_apply]
    simp_rw [map_cons_apply]
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq, List.tail_cons]
      rw [tsum_eq_single a (fun c hc => by simp [Ne.symm hc])]
      simp only [ite_true]
      rw [priLaw_apply k t]
      by_cases ht : t.length = k
      · simp [ht]
      · rw [ite_eq_right ht, ite_eq_right (by simpa using ht)]; simp

/-- The priority vector read off a list. -/
def toF (m : ℕ) (l : List ℕ) : Fin m → ℕ := fun i => l.getD i 0

lemma toF_ofFn {m : ℕ} (f : Fin m → ℕ) : toF m (List.ofFn f) = f := by
  funext i
  simp only [toF]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- The law of the priority vector. -/
def priFLaw (m : ℕ) : PMF (Fin m → ℕ) := (priLaw m).map (toF m)

/-- **The priority vector has the product geometric law.** -/
theorem priFLaw_apply {m : ℕ} (f : Fin m → ℕ) : priFLaw m f = ∏ i, geomPMF (f i) := by
  rw [priFLaw, PMF.map_apply, tsum_eq_single (List.ofFn f)]
  · rw [ite_eq_left (toF_ofFn f).symm, priLaw_apply, ite_eq_left (by simp), List.map_ofFn,
      List.prod_ofFn]
    rfl
  · intro l hl
    rw [priLaw_apply]
    by_cases hf : f = toF m l
    · by_cases hlen : l.length = m
      · exfalso
        apply hl
        refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
        have hi : i < m := by simpa [hlen] using h1
        have := congrFun hf ⟨i, hi⟩
        simp only [toF] at this
        rw [List.getD_eq_getElem _ _ h1] at this
        simp [this]
      · simp [hlen]
    · simp [hf]

lemma geomHalf_singleton (j : ℕ) :
    ExactMinCut.Section07.geomHalf {j} = (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
  rw [ExactMinCut.Section07.geomHalf, Measure.sum_apply _ (measurableSet_singleton j)]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [tsum_eq_single j (fun k hk => by
    rw [Measure.dirac_apply' _ (measurableSet_singleton j)]
    simp [hk])]
  rw [Measure.dirac_apply' _ (measurableSet_singleton j)]
  simp

/-- **The machine's priority law is the faithful priority law** `priorityLaw` (independent
geometric priorities, the first factor of `jointLaw`). -/
theorem priFLaw_toMeasure (m : ℕ) :
    (priFLaw m).toMeasure = ExactMinCut.Section07.priorityLaw (E := Fin m) := by
  refine Measure.ext_iff_singleton.2 fun f => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f), priFLaw_apply,
    ExactMinCut.Section07.priorityLaw, ← Set.univ_pi_singleton, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [geomHalf_singleton, geomPMF_apply]

lemma priR_length : ∀ (k : ℕ) (ω : ℕ → Bool) (l : List ℕ) (n : ℕ),
    priR k ω = some (l, n) → l.length = k
  | 0, ω, l, n, h => by
    simp only [priR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | k + 1, ω, l, n, h => by
    obtain ⟨c, n1, m, -, h2, -⟩ := bind_eq_some.1 h
    obtain ⟨t, ht, rfl⟩ := map_eq_some.1 h2
    simp [priR_length k _ t m ht]

/-- **Expected bits**: `2` per priority. -/
theorem EBits_priR : ∀ k, EBits (priR k) = 2 * k
  | 0 => by simp [priR, EBits_pure]
  | k + 1 => by
    rw [priR, EBits_bind hasLaw_geomR (fun _ => (hasLaw_map _ (hasLaw_priR k)).1), EBits_geomR]
    simp_rw [EBits_map _ (hasLaw_priR k), EBits_priR k]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    push_cast; ring

/-! ### (1) Priorities: the machine loop -/

variable {w : ℕ} {p : Program}

/-- One priority: `geomProg`, store the count at `PR + f`, `f := f + 1` (registers `50 = f`,
`51 = m`, `52 = PR`). -/
def priBody : Stmt :=
  .seq geomProg (.seq (.store (.bin .add (.reg 52) (.reg 50)) (.reg 5))
    (.assign 50 (.bin .add (.reg 50) (.const 1))))

/-- The guard `f < m`. -/
def priGuard : Expr := .bin .lt (.reg 50) (.reg 51)

/-- **The priority sampler.** -/
def priProg : Stmt := .loop priGuard priBody

/-- **`priProg` refines `priR`**, from any position in the edge list. -/
theorem pri_run (hw : 1 ≤ w) {PR : ℕ} :
    ∀ (k j : ℕ) (st : State) (ω : ℕ → Bool) (l : List ℕ) (n : ℕ),
      st.regs 50 = j → st.regs 51 = j + k → st.regs 52 = PR →
      priR k (shift st.pos ω) = some (l, n) → n + 1 < 2 ^ w → PR + j + k < 2 ^ w →
      ∃ st' c, Run w p priProg st ω st' c ∧ (∀ i < k, st'.mem (PR + j + i) = l.getD i 0) ∧
        (∀ a, (∀ i < k, a ≠ PR + j + i) → st'.mem a = st.mem a) ∧
        st'.pos = st.pos + n ∧ st'.rmem = st.rmem ∧ st'.regs 50 = j + k ∧
        (∀ r, 50 < r → st'.regs r = st.regs r) ∧ c ≤ 9 * n + 30 * k + 10 := by
  have h1 := pow_pos_one hw
  intro k
  induction k with
  | zero =>
    intro j st ω l n h50 h51 h52 h _ _
    simp only [priR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hg : priGuard.eval w st = some 0 := by
      simp [priGuard, Expr.eval, BinOp.eval, h50, h51]
    refine ⟨st, _, Run.loop_exit hg, fun i hi => absurd hi (by omega), fun _ _ => rfl,
      by simp, rfl, by simp [h50], fun _ _ => rfl, ?_⟩
    simp only [priGuard, Expr.size]; omega
  | succ k ih =>
    intro j st ω l n h50 h51 h52 h hn hPR
    obtain ⟨c0, n1, m, hg, h2, rfl⟩ := bind_eq_some.1 h
    obtain ⟨t, ht, rfl⟩ := map_eq_some.1 h2
    obtain ⟨s1, c1, r1, h5, hp1, hn1, hc1, hf1⟩ := geom_run (p := p) hw hg (by omega)
    have h50' : s1.regs 50 = j := by rw [hf1.regs 50 (by simp)]; exact h50
    have h51' : s1.regs 51 = j + (k + 1) := by rw [hf1.regs 51 (by simp)]; exact h51
    have h52' : s1.regs 52 = PR := by rw [hf1.regs 52 (by simp)]; exact h52
    have hPj : PR + j < 2 ^ w := by omega
    set s2 : State := { s1 with mem := Function.update s1.mem (PR + j) c0
                                touched := s1.touch (PR + j) } with hs2
    set s3 : State := { s2 with regs := Function.update s2.regs 50 (j + 1) } with hs3
    have r2 : Run w p (.store (.bin .add (.reg 52) (.reg 50)) (.reg 5)) s1 ω s2 5 := by
      have := Run.store (w := w) (p := p) (ω := ω) (st := s1) (a := .bin .add (.reg 52) (.reg 50))
        (e := .reg 5) (x := PR + j) (v := c0)
        (by simp [Expr.eval, BinOp.eval, h50', h52', hPj]) (by simp [Expr.eval, h5])
      simpa [Expr.size] using this
    have r3 : Run w p (.assign 50 (.bin .add (.reg 50) (.const 1))) s2 ω s3 4 := by
      have hv : j + 1 < 2 ^ w := by omega
      have := Run.assign (w := w) (p := p) (r := 50) (ω := ω) (st := s2)
        (e := .bin .add (.reg 50) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, s2, h50', h1, hv])
      simpa [Expr.size] using this
    have rb : Run w p priBody st ω s3 (c1 + (5 + 4 + 1) + 1) := r1.seq (r2.seq r3)
    have hgo : priGuard.eval w st = some 1 := by
      have hlt : j < j + (k + 1) := by omega
      simp [priGuard, Expr.eval, BinOp.eval, h50, h51, hlt, h1]
    have hs3pos : s3.pos = st.pos + n1 := by simp [s3, s2, hp1]
    rw [shift_shift, ← hs3pos] at ht
    obtain ⟨st', c', hr', hmem', hoth', hpos', hrmem', h50'', hreg', hc'⟩ :=
      ih (j + 1) s3 ω t m (by simp [s3]) (by simp [s3, s2, h51']; omega)
        (by simp [s3, s2, h52']) ht (by omega) (by omega)
    refine ⟨st', _, Run.loop_iter hgo one_ne_zero rb hr', fun i hi => ?_, fun a ha => ?_,
      by rw [hpos', hs3pos, add_assoc], ?_, by rw [h50'']; omega, fun r hr => ?_, ?_⟩
    · rcases i with _ | i
      · rw [hoth' (PR + j + 0) (fun i' _ => by omega)]
        simp [s3, s2]
      · rw [show PR + j + (i + 1) = PR + (j + 1) + i by ring, hmem' i (by omega)]
        simp
    · rw [hoth' a (fun i hi => by have := ha (i + 1) (by omega); omega)]
      have hne : a ≠ PR + j := by have := ha 0 (by omega); simpa using this
      simp only [s3, s2, Function.update_of_ne hne]
      rw [hf1.mem]
    · rw [hrmem']; simp only [s3, s2]; rw [hf1.rmem]
    · rw [hreg' r hr]
      simp only [s3, s2, Function.update_of_ne (show r ≠ 50 by omega)]
      rw [hf1.regs r (by simp; omega)]
    · simp only [priGuard, Expr.size] at hc' ⊢; omega

/-- The stored priorities, read back as a list. -/
def priOut (m PR : ℕ) (st : State) : List ℕ := (List.range m).map fun i => st.mem (PR + i)

/-- **Refinement**, in the form of `CountSamplerProgram.Refines`. -/
theorem priProg_refines (hw : 1 ≤ w) {m PR N : ℕ} (hN : N < 2 ^ w) (hPR : PR + m < 2 ^ w)
    {st : State} (h50 : st.regs 50 = 0) (h51 : st.regs 51 = m) (h52 : st.regs 52 = PR) :
    Refines w p priProg st (priR m) (priOut m PR) N 9 (30 * m + 10) := by
  intro ω l n h hn
  obtain ⟨st', c, hr, hmem, -, -, -, -, -, hc⟩ :=
    pri_run (p := p) hw m 0 st ω l n h50 (by simp [h51]) h52 h (by omega) (by simpa using hPR)
  refine ⟨st', c, hr, ?_, by omega⟩
  have hlen := priR_length m _ l n h
  refine List.ext_getElem (by simp [priOut, hlen]) fun i h1 h2 => ?_
  have hi : i < m := by simpa [priOut] using h1
  simp only [priOut, List.getElem_map, List.getElem_range]
  rw [show PR + i = PR + 0 + i by ring, hmem i hi, List.getD_eq_getElem _ _ (by omega)]

/-- **Law of the stored priorities.** For every list `l` of priorities, the probability that the
program halts having stored `l` is within the bad-event probability of `priLaw m l`, and the bad
event (reading at least `N` bits) has probability at most `2m/N`. With `priFLaw_toMeasure`, the
stored priority vector therefore has the faithful law `priorityLaw` up to `2m/N`. -/
theorem priProg_law (hw : 1 ≤ w) {m PR N : ℕ} (hN : N < 2 ^ w) (hN0 : N ≠ 0)
    (hPR : PR + m < 2 ^ w) {st : State} (h50 : st.regs 50 = 0) (h51 : st.regs 51 = m)
    (h52 : st.regs 52 = PR) (l : List ℕ) :
    (priLaw m l ≤ coins (ProgOut w p priProg st (priOut m PR) l) +
        coins (Bad (priR m) st.pos N) ∧
      coins (ProgOut w p priProg st (priOut m PR) l) ≤
        priLaw m l + coins (Bad (priR m) st.pos N)) ∧
      coins (Bad (priR m) st.pos N) ≤ 2 * m / N := by
  refine ⟨refines_law (hasLaw_priR m) (priProg_refines hw hN hPR h50 h51 h52) l, ?_⟩
  have := bad_le (hasLaw_priR m).1 st.pos hN0
  rwa [EBits_priR] at this

/-! ### (2) Slot means as word-multiple ratios -/

lemma run_rstore {a : Expr} {e : RExpr} {st : State} {ω : ℕ → Bool} {x : ℕ} {v : ℝ}
    (ha : a.eval w st = some x) (he : e.eval w st = some v) :
    Run w p (.rstore a e) st ω
      { st with rmem := Function.update st.rmem x v, touched := st.touch x }
      (a.size + e.size + 1) :=
  ⟨1, by simp [exec, ha, he]⟩

/-- One slot: `s := SX[k]`, `y := cap[OR[k]]`, `y := 2^s · y`, write `y` at `Y + 2k` and the
denominator (real register `21`) at `Y + 2k + 1`, `k := k + 1`. Word registers: `60 = k`,
`61 = L`, `62 = OR`, `63 = SX`, `64 = CG`, `65 = Y`, `66 = s`, `67` (doubling counter); real
registers `20 = y`, `21 = d`. -/
def meanBody : Stmt :=
  .seq (.assign 66 (.load (.bin .add (.reg 63) (.reg 60)))) <|
  .seq (.rassign 20 (.load (.bin .add (.reg 64) (.load (.bin .add (.reg 62) (.reg 60)))))) <|
  .seq (ExactMinCut.Section09.GridProgram.dblP 20 67 66) <|
  .seq (.rstore (.bin .add (.reg 65) (.bin .add (.reg 60) (.reg 60))) (.reg 20)) <|
  .seq (.rstore (.bin .add (.bin .add (.reg 65) (.bin .add (.reg 60) (.reg 60))) (.const 1))
    (.reg 21)) <|
  .assign 60 (.bin .add (.reg 60) (.const 1))

/-- The guard `k < L`. -/
def meanGuard : Expr := .bin .lt (.reg 60) (.reg 61)

/-- **The slot-mean writer.** -/
def meanW : Stmt := .loop meanGuard meanBody

/-- **The slot-mean writer, run.** For slots `j ≤ i < j + k` it writes `2^{s_i} · cap (a_i)` at
`Y + 2i` and `d` at `Y + 2i + 1`; nothing else in real memory changes, word memory and the stream
position are unchanged. -/
theorem mean_run (hw : 1 ≤ w) {ω : ℕ → Bool} {L OR SX CG Y Smax : ℕ} {a s : ℕ → ℕ}
    {cap : ℕ → ℝ} {d : ℝ} (hS : Smax < 2 ^ w) (hs : ∀ i, s i ≤ Smax)
    (hCY : ∀ i, i < L → CG + a i < Y) (hY : Y + (L + L) + 1 < 2 ^ w)
    (hOR : OR + L < 2 ^ w) (hSX : SX + L < 2 ^ w) :
    ∀ (k j : ℕ) (st : State), j + k = L → st.regs 60 = j → st.regs 61 = L →
      st.regs 62 = OR → st.regs 63 = SX → st.regs 64 = CG → st.regs 65 = Y →
      st.rregs 21 = d →
      (∀ i, j ≤ i → i < L → st.mem (OR + i) = a i ∧ st.mem (SX + i) = s i ∧
        st.rmem (CG + a i) = cap i) →
      ∃ st' c, Run w p meanW st ω st' c ∧
        (∀ i, j ≤ i → i < L → st'.rmem (Y + (i + i)) = 2 ^ s i * cap i ∧
          st'.rmem (Y + (i + i) + 1) = d) ∧
        (∀ x, (∀ i, j ≤ i → i < L → x ≠ Y + (i + i) ∧ x ≠ Y + (i + i) + 1) →
          st'.rmem x = st.rmem x) ∧
        st'.mem = st.mem ∧ st'.pos = st.pos ∧ c ≤ (13 * Smax + 80) * k + 10 := by
  have h1 := pow_pos_one hw
  intro k
  induction k with
  | zero =>
    intro j st hjk h60 h61 _ _ _ _ _ _
    have hg : meanGuard.eval w st = some 0 := by
      have hnl : ¬ j < L := by omega
      have h0 : (0 : ℕ) < 2 ^ w := by omega
      simp [meanGuard, Expr.eval, BinOp.eval, h60, h61, hnl, h0]
    refine ⟨st, _, Run.loop_exit hg, fun i hi hiL => absurd hiL (by omega), fun _ _ => rfl,
      rfl, rfl, ?_⟩
    simp only [meanGuard, Expr.size]; omega
  | succ k ih =>
    intro j st hjk h60 h61 h62 h63 h64 h65 h21 hin
    obtain ⟨hma, hms, hcap⟩ := hin j le_rfl (by omega)
    have hjL : j < L := by omega
    have hORj : OR + j < 2 ^ w := by omega
    have hSXj : SX + j < 2 ^ w := by omega
    have hCj : CG + a j < 2 ^ w := by have := hCY j hjL; omega
    have hjj : j + j < 2 ^ w := by omega
    have hYj : Y + (j + j) < 2 ^ w := by omega
    have hYj1 : Y + (j + j) + 1 < 2 ^ w := by omega
    have hsj : s j < 2 ^ w := lt_of_le_of_lt (hs j) hS
    -- 1. s := SX[k]
    set u1 : State := { st with regs := Function.update st.regs 66 (s j) } with hu1
    have q1 : Run w p (.assign 66 (.load (.bin .add (.reg 63) (.reg 60)))) st ω u1 5 := by
      have := Run.assign (w := w) (p := p) (r := 66) (ω := ω) (st := st)
        (e := .load (.bin .add (.reg 63) (.reg 60))) (v := s j)
        (by simp [Expr.eval, BinOp.eval, h63, h60, hSXj, hms])
      simpa [Expr.size] using this
    -- 2. y := cap[OR[k]]
    set u2 : State := { u1 with rregs := Function.update u1.rregs 20 (cap j) } with hu2
    have q2 : Run w p (.rassign 20 (.load (.bin .add (.reg 64) (.load (.bin .add (.reg 62)
        (.reg 60)))))) u1 ω u2 8 := by
      have := Run.rassign (w := w) (p := p) (r := 20) (ω := ω) (st := u1)
        (e := .load (.bin .add (.reg 64) (.load (.bin .add (.reg 62) (.reg 60))))) (v := cap j)
        (by simp [RExpr.eval, Expr.eval, BinOp.eval, u1, h64, h62, h60, hORj, hma, hCj, hcap])
      simpa [RExpr.size, Expr.size] using this
    -- 3. y := 2^s · y
    obtain ⟨u3, c3, q3, h20, hp3, hm3, hr3, hreg3, hrreg3, hc3⟩ :=
      ExactMinCut.Section09.GridProgram.dblP_run (p := p) (ω := ω) (ra := 20) (rc := 67)
        (rt := 66) (S := s j) (x := cap j) hw (by norm_num) hsj u2 (by simp [u2, u1])
        (by simp [u2])
    have r60 : u3.regs 60 = j := by
      rw [hreg3 60 (by norm_num)]; simp [u2, u1, h60]
    have r65 : u3.regs 65 = Y := by
      rw [hreg3 65 (by norm_num)]; simp [u2, u1, h65]
    have r21 : u3.rregs 21 = d := by
      rw [hrreg3 21 (by norm_num)]; simp [u2, u1, h21]
    -- 4. write y
    set u4 : State := { u3 with rmem := Function.update u3.rmem (Y + (j + j)) (2 ^ s j * cap j)
                                touched := u3.touch (Y + (j + j)) } with hu4
    have q4 : Run w p (.rstore (.bin .add (.reg 65) (.bin .add (.reg 60) (.reg 60))) (.reg 20))
        u3 ω u4 7 := by
      have := run_rstore (w := w) (p := p) (ω := ω) (st := u3)
        (a := .bin .add (.reg 65) (.bin .add (.reg 60) (.reg 60))) (e := .reg 20)
        (x := Y + (j + j)) (v := 2 ^ s j * cap j)
        (by simp [Expr.eval, BinOp.eval, r60, r65, hjj, hYj]) (by simp [RExpr.eval, h20])
      simpa [Expr.size, RExpr.size] using this
    -- 5. write d
    set u5 : State := { u4 with rmem := Function.update u4.rmem (Y + (j + j) + 1) d
                                touched := u4.touch (Y + (j + j) + 1) } with hu5
    have q5 : Run w p (.rstore (.bin .add (.bin .add (.reg 65) (.bin .add (.reg 60) (.reg 60)))
        (.const 1)) (.reg 21)) u4 ω u5 9 := by
      have := run_rstore (w := w) (p := p) (ω := ω) (st := u4)
        (a := .bin .add (.bin .add (.reg 65) (.bin .add (.reg 60) (.reg 60))) (.const 1))
        (e := .reg 21) (x := Y + (j + j) + 1) (v := d)
        (by simp [Expr.eval, BinOp.eval, u4, r60, r65, hjj, hYj, hYj1, h1])
        (by simp [RExpr.eval, u4, r21])
      simpa [Expr.size, RExpr.size] using this
    -- 6. k := k + 1
    set u6 : State := { u5 with regs := Function.update u5.regs 60 (j + 1) } with hu6
    have q6 : Run w p (.assign 60 (.bin .add (.reg 60) (.const 1))) u5 ω u6 4 := by
      have hv : j + 1 < 2 ^ w := by omega
      have := Run.assign (w := w) (p := p) (r := 60) (ω := ω) (st := u5)
        (e := .bin .add (.reg 60) (.const 1)) (v := j + 1)
        (by simp [Expr.eval, BinOp.eval, u5, u4, r60, h1, hv])
      simpa [Expr.size] using this
    have rb : Run w p meanBody st ω u6 (5 + (8 + (c3 + (7 + (9 + 4 + 1) + 1) + 1) + 1) + 1) :=
      q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q6))))
    have hgo : meanGuard.eval w st = some 1 := by
      simp [meanGuard, Expr.eval, BinOp.eval, h60, h61, hjL, h1]
    -- register facts at `u6`
    have g : ∀ r, r ≠ 60 → r ≠ 66 → r ≠ 67 → u6.regs r = st.regs r := by
      intro r hr60 hr66 hr67
      simp only [u6, u5, u4, Function.update_of_ne hr60]
      rw [hreg3 r hr67]; simp [u2, u1, Function.update_of_ne hr66]
    have hu6mem : u6.mem = st.mem := by simp [u6, u5, u4, hm3, u2, u1]
    have hu6pos : u6.pos = st.pos := by simp [u6, u5, u4, hp3, u2, u1]
    have hu6r : ∀ x, x ≠ Y + (j + j) → x ≠ Y + (j + j) + 1 → u6.rmem x = st.rmem x := by
      intro x hx1 hx2
      simp only [u6, u5, u4, Function.update_of_ne hx1, Function.update_of_ne hx2]
      rw [hr3]
    obtain ⟨st', c', hr', hout', hoth', hmem', hpos', hc'⟩ :=
      ih (j + 1) u6 (by omega) (by simp [u6]) (by rw [g 61 (by norm_num) (by norm_num)
        (by norm_num), h61]) (by rw [g 62 (by norm_num) (by norm_num) (by norm_num), h62])
        (by rw [g 63 (by norm_num) (by norm_num) (by norm_num), h63])
        (by rw [g 64 (by norm_num) (by norm_num) (by norm_num), h64])
        (by rw [g 65 (by norm_num) (by norm_num) (by norm_num), h65])
        (by
          have : u6.rregs 21 = u3.rregs 21 := by simp [u6, u5, u4]
          rw [this, r21])
        (fun i hi hiL => by
          obtain ⟨e1, e2, e3⟩ := hin i (by omega) hiL
          have hCi := hCY i hiL
          refine ⟨by rw [hu6mem, e1], by rw [hu6mem, e2], ?_⟩
          rw [hu6r _ (by omega) (by omega), e3])
    refine ⟨st', _, Run.loop_iter hgo one_ne_zero rb hr', fun i hi hiL => ?_, fun x hx => ?_,
      by rw [hmem', hu6mem], by rw [hpos', hu6pos], ?_⟩
    · rcases Nat.eq_or_lt_of_le hi with hij | hi'
      · subst hij
        have e1 := hoth' (Y + (j + j)) (fun i' hi' _ => ⟨by omega, by omega⟩)
        have e2 := hoth' (Y + (j + j) + 1) (fun i' hi' _ => ⟨by omega, by omega⟩)
        refine ⟨?_, ?_⟩
        · rw [e1]; simp [u6, u5, u4]
        · rw [e2]; simp [u6, u5]
      · exact hout' i (by omega) hiL
    · obtain ⟨hx1, hx2⟩ := hx j le_rfl hjL
      rw [hoth' x (fun i hi hiL => hx i (by omega) hiL), hu6r x hx1 hx2]
    · have := hs j
      have hSm : 13 * s j ≤ 13 * Smax := by omega
      simp only [meanGuard, Expr.size] at hc' ⊢
      nlinarith [hc', hc3, hSm]

/-- **The written ratio is the cell mean.** With `d = 2^{E0}·2D · 1` and `r + s = E0`, the ratio
`(2^s · c) / d` equals `c` times the length `1/(2^r · 2D)` of a grid cell at level `r`
(`GridProgram.cell_mean_ratio`). -/
theorem meanW_ratio {D : ℕ} (hD : 0 < D) (c : ℝ) (r : ℤ) (s E0 : ℕ) (h : r + s = E0) :
    (2 ^ s * c) / (((2 ^ E0 * (2 * D) : ℕ) : ℝ) * 1) = c * (1 / (2 ^ r * (2 * D))) := by
  rw [ExactMinCut.Section09.GridProgram.cell_mean_ratio hD c r s E0 h, mul_comm (2 ^ s : ℝ) c]

end

end ExactMinCut.Section10.LevelInputs

import Mathlib
import ExactMinCut.Section09.CountSampler

/-!
# The slot-count sampler as a machine program (refinement of the bit readers)

Paper reference: §4.2, Lemma 4.3 (ratio-Poisson sampling), used to draw the slot counts of §8–9.

`Section09/CountSampler.lean` gives the sampler as *bit readers* (what is read, what is returned,
the exact law, the expected number of fair bits). This file gives machine programs of the model
(`Model/Machine.lean`) and proves that they **refine** those readers.

**Programs** (word registers `0–3` and real registers `0, 1` belong to the ratio-coin loop
`ratioLoop` of `Section04/RatioCoinProgram.lean`):
* `coinProg` — the ratio coin `x/D` (`x, D` in real registers `0, 1`); reader `coinR`.
* `geomProg` — heads before the first tail, count in register `5`; reader `geomR`.
* `accProg` — the acceptance test of proposal `k` (register `5`): the coin `1/2` if `k = 0`, else
  the ratio coins `2/j`, `j = 2, …, k`, stopping at the first failure; verdict in register `8`;
  reader `allR (accList k)`. The real constant `1` is read from real memory at the address in
  register `19` (the model has no real constants other than `0`).
* `roundProg = geomProg; accProg`; reader `roundR`.
* `pois1Prog` — rounds until one accepts; output in register `5`; reader `pois1R = untilSome roundR`.
* `ratioPoisProg` — `y, d` in real registers `5, 6`: subtract `d` from `y` while `d ≤ y`, drawing a
  mean-one count each time (sum in register `11`); then a mean-one count `j` thinned by `j` coins
  `(y − u d)/d` (count in register `13`); result in register `14`; reader `ratioPoisR y d`.
* `slotsProg` — for `k = 0, …, L−1` (register `15`, `L` in register `16`): load `y_k, d_k` from
  real memory at `Y + 2k, Y + 2k + 1` (`Y` in register `18`), run `ratioPoisProg`, store the count
  at word address `H + k` (`H` in register `17`); reader `slotsR`.

**Refinement** (`*_run`): for every bit stream `ω`, if the reader, run on the stream from the
current position, stops with output `a` after `n` bits, and the run's values fit in a word
(`n + 2 < 2^w`, plus the address bounds), then the program halts normally, its output register
(or memory, for `slotsProg`) holds `a`, the stream position advanced by **exactly `n`**, the
operation count is `≤ A n + B` (explicit constants), and the registers outside its working set,
both memories (except the output cells) and the space mark are unchanged. By determinism
(`exec_unique`) this is the *only* halting run.

**Law and cost transfer** (`Refines`, `refines_law`, `refines_cost`, generic). If a program refines
a reader with law `μ` under the word bound `N`, then for every output `a`
`μ a ≤ P[program outputs a] + P[bits ≥ N]` and `P[program outputs a] ≤ μ a + P[bits ≥ N]`, with
`P[bits ≥ N] ≤ EBits / N` (Markov); and the expected operation count on the event that the reader
reads `< N` bits is `≤ A · EBits + B`.

**Main results.**
* `slotsProg_law`: the counts written by `slotsProg` have, up to `P[bits ≥ N] ≤ EBits/N`, exactly
  the slot law `hist (slotLawS S) L` of the §9 analysis.
* `slotsProg_cost`: expected operation count `≤ A ∑_{k<L} (9 y_k/d_k + 11) + B L + C`, i.e.
  `O(L + ∑ means)` (on the event that fewer than `N` bits are read).

**What is not exact.** Counts are words: a run that would read `≥ 2^w − 2` bits may overflow a
word and then stops with no answer. This is the only gap between the program and the reader, and
its probability is at most `EBits/(2^w − 2)`. For the same reason the expected cost is stated on the
event that fewer than `2^w − 2` bits are read (`∫ 1_good · haltCost`), not as an unconditional
`ExpCost` (an overflowing run never halts, so its `haltCost` is `⊤`). The converse direction of the refinement ("the
program halts only if the reader stops") is not proved; it is not needed for the law and cost
statements above, which only use that the reader stops with probability one.
-/

namespace ExactMinCut.Section09.CountSamplerProgram

open MeasureTheory ExactMinCut.Model ExactMinCut.Section04 ExactMinCut.Section05
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader ExactMinCut.Probability
open scoped ENNReal NNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-! ### Runs -/

variable (w p) in
/-- A halting run with normal outcome, final state `st'` and cost `c`. -/
def Run (s : Stmt) (st : State) (ω : ℕ → Bool) (st' : State) (c : ℕ) : Prop :=
  ∃ n, exec w p ω n s st = some (.normal, st', c)

lemma Run.seq {s t : Stmt} {st st1 st2 : State} {ω : ℕ → Bool} {c1 c2 : ℕ}
    (h1 : Run w p s st ω st1 c1) (h2 : Run w p t st1 ω st2 c2) :
    Run w p (.seq s t) st ω st2 (c1 + c2 + 1) := by
  obtain ⟨n1, e1⟩ := h1; obtain ⟨n2, e2⟩ := h2
  exact ⟨max n1 n2 + 1, exec_seq_normal (exec_mono (le_max_left _ _) e1)
    (exec_mono (le_max_right _ _) e2)⟩

lemma Run.loop_exit {e : Expr} {b : Stmt} {st : State} {ω : ℕ → Bool}
    (he : e.eval w st = some 0) : Run w p (.loop e b) st ω st (e.size + 1) :=
  ⟨1, exec_loop_exit (n := 0) he⟩

lemma Run.loop_iter {e : Expr} {b : Stmt} {st st1 st2 : State} {ω : ℕ → Bool} {v c1 c2 : ℕ}
    (he : e.eval w st = some v) (hv : v ≠ 0) (h1 : Run w p b st ω st1 c1)
    (h2 : Run w p (.loop e b) st1 ω st2 c2) :
    Run w p (.loop e b) st ω st2 (e.size + c1 + c2 + 1) := by
  obtain ⟨n1, e1⟩ := h1; obtain ⟨n2, e2⟩ := h2
  exact ⟨max n1 n2 + 1, exec_loop_iter he hv (exec_mono (le_max_left _ _) e1)
    (exec_mono (le_max_right _ _) e2)⟩

lemma Run.cond {e : Expr} {s t : Stmt} {st st' : State} {ω : ℕ → Bool} {v c : ℕ}
    (he : e.eval w st = some v) (h : Run w p (if v = 0 then t else s) st ω st' c) :
    Run w p (.cond e s t) st ω st' (e.size + c + 1) := by
  obtain ⟨n, e1⟩ := h; exact ⟨n + 1, exec_cond he e1⟩

lemma Run.assign {r : ℕ} {e : Expr} {st : State} {ω : ℕ → Bool} {v : ℕ}
    (he : e.eval w st = some v) :
    Run w p (.assign r e) st ω { st with regs := Function.update st.regs r v } (e.size + 1) :=
  ⟨1, by simp [exec, he]⟩

lemma Run.rassign {r : ℕ} {e : RExpr} {st : State} {ω : ℕ → Bool} {v : ℝ}
    (he : e.eval w st = some v) :
    Run w p (.rassign r e) st ω { st with rregs := Function.update st.rregs r v } (e.size + 1) :=
  ⟨1, by simp [exec, he]⟩

/-- The state after `flip r`. -/
def flipSt (r : ℕ) (ω : ℕ → Bool) (st : State) : State :=
  { st with regs := Function.update st.regs r (if ω st.pos then 1 else 0)
            pos := st.pos + 1 }

lemma Run.flip {r : ℕ} {st : State} {ω : ℕ → Bool} (hw : 0 < w) :
    Run w p (.flip r) st ω (flipSt r ω st) 1 :=
  ⟨1, by simp [exec, hw, flipSt]⟩

lemma Run.store {a e : Expr} {st : State} {ω : ℕ → Bool} {x v : ℕ}
    (ha : a.eval w st = some x) (he : e.eval w st = some v) :
    Run w p (.store a e) st ω
      { st with mem := Function.update st.mem x v, touched := st.touch x } (a.size + e.size + 1) :=
  ⟨1, by simp [exec, ha, he]⟩

lemma Run.unique {s : Stmt} {st st1 st2 : State} {ω : ℕ → Bool} {c1 c2 : ℕ}
    (h1 : Run w p s st ω st1 c1) (h2 : Run w p s st ω st2 c2) : st1 = st2 ∧ c1 = c2 := by
  obtain ⟨n1, e1⟩ := h1; obtain ⟨n2, e2⟩ := h2
  have := exec_unique e1 e2
  simp only [Prod.mk.injEq] at this
  exact ⟨this.2.1, this.2.2⟩

/-! ### A syntactic frame -/

/-- The statement has no store, real store or call, writes word registers only in `W` and real
registers only in `RW`. -/
def OK (W RW : ℕ → Prop) : Stmt → Prop
  | .nop => True
  | .assign r _ => W r
  | .rassign r _ => RW r
  | .flip r => W r
  | .seq s t => OK W RW s ∧ OK W RW t
  | .cond _ s t => OK W RW s ∧ OK W RW t
  | .loop _ b => OK W RW b
  | .ret _ => True
  | .store _ _ => False
  | .rstore _ _ => False
  | .call _ _ _ => False

/-- The final state agrees with the initial one outside the working registers. -/
structure Fr (W RW : ℕ → Prop) (st st' : State) : Prop where
  mem : st'.mem = st.mem
  rmem : st'.rmem = st.rmem
  touched : st'.touched = st.touched
  regs : ∀ r, ¬ W r → st'.regs r = st.regs r
  rregs : ∀ r, ¬ RW r → st'.rregs r = st.rregs r

lemma Fr.refl {W RW : ℕ → Prop} (st : State) : Fr W RW st st :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma Fr.trans {W RW : ℕ → Prop} {a b c : State} (h1 : Fr W RW a b) (h2 : Fr W RW b c) :
    Fr W RW a c :=
  ⟨h2.mem.trans h1.mem, h2.rmem.trans h1.rmem, h2.touched.trans h1.touched,
    fun r hr => (h2.regs r hr).trans (h1.regs r hr),
    fun r hr => (h2.rregs r hr).trans (h1.rregs r hr)⟩

lemma Fr.mono {W RW W' RW' : ℕ → Prop} {a b : State} (h : Fr W RW a b)
    (hW : ∀ r, W r → W' r) (hRW : ∀ r, RW r → RW' r) : Fr W' RW' a b :=
  ⟨h.mem, h.rmem, h.touched, fun r hr => h.regs r (fun h' => hr (hW r h')),
    fun r hr => h.rregs r (fun h' => hr (hRW r h'))⟩

/-- **Syntactic frame.** -/
theorem ok_frame {W RW : ℕ → Prop} {ω : ℕ → Bool} : ∀ (n : ℕ) (s : Stmt) (st : State)
    (o : Outcome) (st' : State) (c : ℕ), exec w p ω n s st = some (o, st', c) → OK W RW s →
    Fr W RW st st' := by
  intro n
  induction n with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ n ih =>
    intro s st o st' c h hok
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; exact Fr.refl _
    | assign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, rfl, rfl, fun r' hr' => by
          simp only [OK] at hok
          exact Function.update_of_ne (by rintro rfl; exact hr' hok) _ _, fun _ _ => rfl⟩
    | rassign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun r' hr' => by
          simp only [OK] at hok
          exact Function.update_of_ne (by rintro rfl; exact hr' hok) _ _⟩
    | store a e => exact absurd hok (by simp [OK])
    | rstore a e => exact absurd hok (by simp [OK])
    | call r f args => exact absurd hok (by simp [OK])
    | flip r =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, rfl, rfl, fun r' hr' => by
          simp only [OK] at hok
          show Function.update st.regs r _ r' = st.regs r'
          rw [Function.update_of_ne (by rintro rfl; exact hr' hok)], fun _ _ => rfl⟩
      · simp at h
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact Fr.refl _
    | seq s t =>
      simp only [OK] at hok
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hok.1
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          exact (ih s st _ _ _ h1 hok.1).trans (ih t st1 _ _ _ h2 hok.2)
    | cond e s t =>
      simp only [OK] at hok
      rw [exec_cond_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split at h
        · simp at h
        · rename_i o1 st1 c1 h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hok.2
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hok.1
    | loop e b =>
      have hokb : OK W RW b := hok
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; exact Fr.refl _
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ h1 hokb
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              exact (ih b st _ _ _ h1 hokb).trans (ih (.loop e b) st1 _ _ _ h2 hok)

lemma Run.frame {W RW : ℕ → Prop} {s : Stmt} {st st' : State} {ω : ℕ → Bool} {c : ℕ}
    (h : Run w p s st ω st' c) (hok : OK W RW s) : Fr W RW st st' := by
  obtain ⟨n, e⟩ := h; exact ok_frame n s st _ _ _ e hok

/-! ### The ratio coin -/

/-- The ratio coin `x/D` (`x, D` in real registers `0, 1`); output bit in register `0`. -/
def coinProg : Stmt := .seq (.assign 1 (.const 1)) ratioLoop

lemma ok_coinProg : OK (· ≤ 3) (· = 0) coinProg := by
  simp [OK, coinProg, ratioLoop, ratioBody]

/-- **The ratio coin refines `coinR`.** -/
lemma coin_run (hw : 1 ≤ w) {x D : ℝ} {st : State} {ω : ℕ → Bool} {b : Bool} {n : ℕ}
    (hx : st.rregs 0 = x) (hD : st.rregs 1 = D)
    (h : coinR x D (shift st.pos ω) = some (b, n)) :
    ∃ st' c, Run w p coinProg st ω st' c ∧ st'.regs 0 = bitNat b ∧ st'.pos = st.pos + n ∧
      1 ≤ n ∧ c ≤ 33 * n + 5 ∧ Fr (· ≤ 3) (· = 0) st st' := by
  obtain ⟨N, rfl, rfl, hN, hlt⟩ := coinR_eq_some.1 h
  have h1 := pow_pos_one hw
  set st1 : State := { st with regs := Function.update st.regs 1 1 } with hst1
  have hr1 : Run w p (.assign 1 (.const 1)) st ω st1 2 := by
    have := Run.assign (w := w) (p := p) (r := 1) (ω := ω) (st := st) (e := .const 1) (v := 1)
      (by simp [Expr.eval, h1])
    simpa [Expr.size] using this
  have hinv : OffInv x D st.pos st1 0 st1 :=
    ⟨by simp [st1, hx, ratioNum], by simp [st1, hD], by simp [st1], by simp [st1], rfl, rfl, rfl,
      rfl, rfl⟩
  obtain ⟨st2, c2, he, h0, hp, -, hc⟩ := off_loop_spec (p := p) (ω := ω) hw N 0 st1 hinv
    (fun j _ hj => by simpa [shift] using hlt j (by omega)) (by simpa [shift] using hN)
  have hrun : Run w p coinProg st ω st2 (2 + c2 + 1) := hr1.seq ⟨_, he⟩
  refine ⟨st2, _, hrun, by simpa using h0, ?_, by omega, by omega, hrun.frame ok_coinProg⟩
  rw [hp]; simp; omega

/-! ### Heads before the first tail -/

/-- The loop: while the last bit was a head, count it and flip again. -/
def geomLoop : Stmt := .loop (.reg 6) (.seq (.assign 5 (.bin .add (.reg 5) (.const 1))) (.flip 6))

/-- Heads before the first tail; the count ends in register `5`. -/
def geomProg : Stmt := .seq (.assign 5 (.const 0)) (.seq (.flip 6) geomLoop)

lemma ok_geomProg : OK (fun r => r = 5 ∨ r = 6) (fun _ => False) geomProg := by
  simp [OK, geomProg, geomLoop]

lemma geomLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} {a k : ℕ} (hk : k + 1 < 2 ^ w)
    (hfalse : ω (a + k) = false) (htrue : ∀ j < k, ω (a + j) = true) :
    ∀ m i (st : State), i + m = k → st.regs 5 = i →
      st.regs 6 = (if ω (a + i) then 1 else 0) → st.pos = a + i + 1 →
      ∃ st' c, Run w p geomLoop st ω st' c ∧ st'.regs 5 = k ∧ st'.pos = a + k + 1 ∧
        c ≤ 8 * m + 2 := by
  intro m
  induction m with
  | zero =>
    intro i st hik h5 h6 hp
    obtain rfl : i = k := by omega
    exact ⟨st, _, Run.loop_exit (by simp [Expr.eval, h6, hfalse]), h5, hp, by simp [Expr.size]⟩
  | succ m ih =>
    intro i st hik h5 h6 hp
    have hti : ω (a + i) = true := htrue i (by omega)
    have h1 : i + 1 < 2 ^ w := by omega
    have h1' : 1 < 2 ^ w := by omega
    have hw0 : 0 < w := by omega
    set st1 : State := { st with regs := Function.update st.regs 5 (i + 1) } with hst1
    have r1 : Run w p (.assign 5 (.bin .add (.reg 5) (.const 1))) st ω st1 4 := by
      have := Run.assign (w := w) (p := p) (r := 5) (ω := ω) (st := st)
        (e := .bin .add (.reg 5) (.const 1)) (v := i + 1)
        (by simp [Expr.eval, BinOp.eval, h5, h1, h1'])
      simpa [Expr.size] using this
    have r2 := Run.flip (w := w) (p := p) (r := 6) (st := st1) (ω := ω) hw0
    obtain ⟨st', c, hr, h5', hp', hc⟩ := ih (i + 1) (flipSt 6 ω st1) (by omega)
      (by simp [flipSt, st1]) (by simp [flipSt, st1, hp, add_assoc])
      (by simp [flipSt, st1, hp]; omega)
    refine ⟨st', _, Run.loop_iter (v := 1) (by simp [Expr.eval, h6, hti]) one_ne_zero
      (r1.seq r2) hr, h5', hp', ?_⟩
    simp only [Expr.size]; omega

/-- **`geomProg` refines `geomR`.** -/
lemma geom_run (hw : 1 ≤ w) {st : State} {ω : ℕ → Bool} {k n : ℕ}
    (h : geomR (shift st.pos ω) = some (k, n)) (hn : n + 1 < 2 ^ w) :
    ∃ st' c, Run w p geomProg st ω st' c ∧ st'.regs 5 = k ∧ st'.pos = st.pos + n ∧
      n = k + 1 ∧ c ≤ 8 * n ∧ Fr (fun r => r = 5 ∨ r = 6) (fun _ => False) st st' := by
  obtain ⟨rfl, hf, ht⟩ := geomR_eq_some.1 h
  have h1' : 1 < 2 ^ w := by omega
  have hw0 : 0 < w := by omega
  set st1 : State := { st with regs := Function.update st.regs 5 0 } with hst1
  have r1 : Run w p (.assign 5 (.const 0)) st ω st1 2 := by
    have := Run.assign (w := w) (p := p) (r := 5) (ω := ω) (st := st) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  have r2 := Run.flip (w := w) (p := p) (r := 6) (st := st1) (ω := ω) hw0
  obtain ⟨st', c, hr, h5', hp', hc⟩ := geomLoop_run (p := p) (ω := ω) (a := st.pos) (k := k) hw
    (by omega) (by simpa [shift] using hf) (fun j hj => by simpa [shift] using ht j hj) k 0
    (flipSt 6 ω st1) (by omega) (by simp [flipSt, st1]) (by simp [flipSt, st1])
    (by simp [flipSt, st1])
  have hrun : Run w p geomProg st ω st' (2 + (1 + c + 1) + 1) := r1.seq (r2.seq hr)
  exact ⟨st', _, hrun, h5', by rw [hp']; omega, rfl, by omega, hrun.frame ok_geomProg⟩

lemma shift_shift (a n : ℕ) (ω : ℕ → Bool) : shift n (shift a ω) = shift (a + n) ω := by
  funext k; simp [shift, add_assoc]

/-! ### The acceptance test -/

/-- One coin `2/J` of the acceptance test, then `J := J + 1`. -/
def accBody : Stmt :=
  .seq (.rassign 0 (.reg 4)) (.seq (.rassign 1 (.reg 3)) (.seq coinProg
  (.seq (.assign 8 (.reg 0)) (.seq (.assign 7 (.bin .add (.reg 7) (.const 1)))
  (.rassign 3 (.add (.reg 3) (.reg 2)))))))

/-- Continue while all coins succeeded and `J ≤ k`. -/
def accGuard : Expr := .bin .mul (.reg 8) (.bin .lt (.reg 7) (.bin .add (.reg 5) (.const 1)))

/-- The loop over the coins `2/J`, `J = 2, …, k`. -/
def accLoop : Stmt := .loop accGuard accBody

/-- The acceptance test of the proposal `k` (register `5`): verdict in register `8`. The real `1`
is read from real memory at the address in register `19`. -/
def accProg : Stmt :=
  .seq (.rassign 2 (.load (.reg 19)))
  (.seq (.rassign 4 (.add (.reg 2) (.reg 2)))
  (.cond (.reg 5)
    (.seq (.assign 8 (.const 1)) (.seq (.assign 7 (.const 2)) (.seq (.rassign 3 (.reg 4)) accLoop)))
    (.seq (.rassign 0 (.reg 2)) (.seq (.rassign 1 (.reg 4)) (.seq coinProg (.assign 8 (.reg 0)))))))

/-- The word registers written by the acceptance test. -/
def accW (r : ℕ) : Prop := r ≤ 3 ∨ r = 7 ∨ r = 8

lemma ok_accProg : OK accW (· ≤ 4) accProg := by
  simp [OK, accProg, accLoop, accBody, coinProg, ratioLoop, ratioBody, accW]

/-- The coins `2/J, …, 2/k`. -/
def sfx (J k : ℕ) : List (ℝ × ℝ) :=
  (List.range (k + 1 - J)).map fun i => ((2 : ℝ), ((J + i : ℕ) : ℝ))

lemma sfx_nil {J k : ℕ} (h : k + 1 ≤ J) : sfx J k = [] := by
  simp [sfx, Nat.sub_eq_zero_of_le h]

lemma sfx_cons {J k : ℕ} (h : J ≤ k) : sfx J k = ((2 : ℝ), (J : ℝ)) :: sfx (J + 1) k := by
  have e : k + 1 - J = (k + 1 - (J + 1)) + 1 := by omega
  rw [sfx, e, List.range_succ_eq_map, List.map_cons, List.map_map, sfx]
  simp only [add_zero, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  exact Prod.ext rfl (by push_cast; ring)

lemma accList_eq {k : ℕ} (hk : k ≠ 0) : accList k = sfx 2 k := by
  unfold accList sfx
  simp only [hk, ↓reduceIte]
  rw [show k + 1 - 2 = k - 1 by omega]
  refine List.map_congr_left fun i _ => ?_
  exact Prod.ext rfl (by push_cast; ring)

/-- The state of the acceptance loop at the coin `2/J`. -/
structure AccSt (k J : ℕ) (st : State) : Prop where
  r5 : st.regs 5 = k
  r7 : st.regs 7 = J
  r8 : st.regs 8 = 1
  q2 : st.rregs 2 = 1
  q3 : st.rregs 3 = (J : ℝ)
  q4 : st.rregs 4 = 2

/-- One coin of the acceptance loop. -/
lemma accBody_run (hw : 1 ≤ w) {ω : ℕ → Bool} {k J : ℕ} {st : State} (hst : AccSt k J st)
    (hJ : J + 1 < 2 ^ w) {b1 : Bool} {n1 : ℕ}
    (hc : coinR 2 (J : ℝ) (shift st.pos ω) = some (b1, n1)) :
    ∃ st' c, Run w p accBody st ω st' c ∧ st'.pos = st.pos + n1 ∧ st'.regs 8 = bitNat b1 ∧
      st'.regs 5 = k ∧ st'.regs 7 = J + 1 ∧ st'.rregs 2 = 1 ∧ st'.rregs 3 = ((J + 1 : ℕ) : ℝ) ∧
      st'.rregs 4 = 2 ∧ 1 ≤ n1 ∧ c ≤ 33 * n1 + 24 := by
  have h1 := pow_pos_one hw
  set s1 : State := { st with rregs := Function.update st.rregs 0 2 } with hs1
  set s2 : State := { s1 with rregs := Function.update s1.rregs 1 (J : ℝ) } with hs2
  have r1 : Run w p (.rassign 0 (.reg 4)) st ω s1 2 := by
    have := Run.rassign (w := w) (p := p) (r := 0) (ω := ω) (st := st) (e := .reg 4) (v := 2)
      (by simp [RExpr.eval, hst.q4])
    simpa [RExpr.size] using this
  have r2 : Run w p (.rassign 1 (.reg 3)) s1 ω s2 2 := by
    have := Run.rassign (w := w) (p := p) (r := 1) (ω := ω) (st := s1) (e := .reg 3) (v := J)
      (by simp [RExpr.eval, s1, hst.q3])
    simpa [RExpr.size] using this
  obtain ⟨s3, c3, r3, h30, h3p, hn1, hc3, hf3⟩ :=
    coin_run (p := p) hw (st := s2) (x := 2) (D := J) (by simp [s2, s1]) (by simp [s2])
      (by simpa [s2, s1] using hc)
  have f5 : s3.regs 5 = k := by rw [hf3.regs 5 (by norm_num)]; simp [s2, s1, hst.r5]
  have f7 : s3.regs 7 = J := by rw [hf3.regs 7 (by norm_num)]; simp [s2, s1, hst.r7]
  have g2 : s3.rregs 2 = 1 := by rw [hf3.rregs 2 (by norm_num)]; simp [s2, s1, hst.q2]
  have g3 : s3.rregs 3 = J := by rw [hf3.rregs 3 (by norm_num)]; simp [s2, s1, hst.q3]
  have g4 : s3.rregs 4 = 2 := by rw [hf3.rregs 4 (by norm_num)]; simp [s2, s1, hst.q4]
  set s4 : State := { s3 with regs := Function.update s3.regs 8 (bitNat b1) } with hs4
  set s5 : State := { s4 with regs := Function.update s4.regs 7 (J + 1) } with hs5
  set s6 : State := { s5 with rregs := Function.update s5.rregs 3 ((J : ℝ) + 1) } with hs6
  have r4 : Run w p (.assign 8 (.reg 0)) s3 ω s4 2 := by
    have := Run.assign (w := w) (p := p) (r := 8) (ω := ω) (st := s3) (e := .reg 0)
      (v := bitNat b1) (by simp [Expr.eval, h30])
    simpa [Expr.size] using this
  have r5 : Run w p (.assign 7 (.bin .add (.reg 7) (.const 1))) s4 ω s5 4 := by
    have := Run.assign (w := w) (p := p) (r := 7) (ω := ω) (st := s4)
      (e := .bin .add (.reg 7) (.const 1)) (v := J + 1)
      (by simp [Expr.eval, BinOp.eval, s4, f7, h1, hJ])
    simpa [Expr.size] using this
  have r6 : Run w p (.rassign 3 (.add (.reg 3) (.reg 2))) s5 ω s6 4 := by
    have := Run.rassign (w := w) (p := p) (r := 3) (ω := ω) (st := s5)
      (e := .add (.reg 3) (.reg 2)) (v := (J : ℝ) + 1)
      (by simp [RExpr.eval, s5, s4, g3, g2])
    simpa [RExpr.size] using this
  have hrun := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))
  refine ⟨s6, _, hrun, by simp [s6, s5, s4, h3p, s2, s1], by simp [s6, s5, s4],
    by simp [s6, s5, s4, f5], by simp [s6, s5, s4], by simp [s6, s5, s4, g2], by simp [s6],
    by simp [s6, s5, s4, g4], hn1, by omega⟩

/-- **The acceptance loop refines `allR (sfx J k)`.** -/
lemma accLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} {k : ℕ} (hk : k + 2 < 2 ^ w) :
    ∀ m J (st : State) (b : Bool) (n : ℕ), J + m = k + 1 → AccSt k J st →
      allR (sfx J k) (shift st.pos ω) = some (b, n) →
      ∃ st' c, Run w p accLoop st ω st' c ∧ st'.regs 8 = bitNat b ∧ st'.pos = st.pos + n ∧
        c ≤ 65 * n + 8 := by
  have h1 := pow_pos_one hw
  have hk1 : k + 1 < 2 ^ w := by omega
  intro m
  induction m with
  | zero =>
    intro J st b n hJ hst h
    rw [sfx_nil (by omega)] at h
    simp only [allR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain rfl : J = k + 1 := by omega
    refine ⟨st, _, Run.loop_exit ?_, by simp [hst.r8, bitNat], by simp,
      by simp [accGuard, Expr.size]⟩
    simp [accGuard, Expr.eval, BinOp.eval, hst.r5, hst.r7, hst.r8, h1, hk1]
  | succ m ih =>
    intro J st b n hJ hst h
    have hJk : J ≤ k := by omega
    rw [sfx_cons hJk] at h
    obtain ⟨b1, n1, m2, hc1, hrest, rfl⟩ := bind_eq_some.1 h
    obtain ⟨st1, c1, hr1, hp1, h8, h5, h7, q2, q3, q4, hn1, hc⟩ :=
      accBody_run (p := p) hw hst (by omega) hc1
    have hgo : accGuard.eval w st = some 1 := by
      have hJ' : J < k + 1 := by omega
      simp [accGuard, Expr.eval, BinOp.eval, hst.r5, hst.r7, hst.r8, h1, hk1, hJ']
    cases b1 with
    | true =>
      have hst1 : AccSt k (J + 1) st1 := ⟨h5, h7, by simp [h8, bitNat], q2, q3, q4⟩
      rw [shift_shift] at hrest
      obtain ⟨st', c', hr', h8', hp', hc'⟩ := ih (J + 1) st1 b m2 (by omega) hst1
        (by rw [hp1]; exact hrest)
      refine ⟨st', _, Run.loop_iter hgo one_ne_zero hr1 hr', h8', by rw [hp', hp1]; ring, ?_⟩
      simp only [accGuard, Expr.size]
      nlinarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Reader.pure, Option.some.injEq,
        Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      have hstop : accGuard.eval w st1 = some 0 := by
        simp [accGuard, Expr.eval, BinOp.eval, h5, h7, h8, bitNat, h1, hk1]
        by_cases hJk' : J < k <;> simp [hJk', h1]
      refine ⟨st1, _, Run.loop_iter hgo one_ne_zero hr1 (Run.loop_exit hstop),
        by simp [h8, bitNat], by rw [hp1]; ring, ?_⟩
      simp only [accGuard, Expr.size]
      nlinarith

lemma Run.cost_eq {s : Stmt} {st st' : State} {ω : ℕ → Bool} {c c' : ℕ}
    (h : Run w p s st ω st' c) (e : c = c') : Run w p s st ω st' c' := e ▸ h

/-- **The acceptance test refines `allR (accList k)`.** -/
lemma acc_run (hw : 1 ≤ w) {st : State} {ω : ℕ → Bool} {k : ℕ} {b : Bool} {n : ℕ}
    (h5 : st.regs 5 = k) (hone : st.rmem (st.regs 19) = 1) (hk : k + 2 < 2 ^ w)
    (h : allR (accList k) (shift st.pos ω) = some (b, n)) :
    ∃ st' c, Run w p accProg st ω st' c ∧ st'.regs 8 = bitNat b ∧ st'.pos = st.pos + n ∧
      c ≤ 65 * n + 32 ∧ Fr accW (· ≤ 4) st st' := by
  have h1 := pow_pos_one hw
  set s1 : State := { st with rregs := Function.update st.rregs 2 1 } with hs1
  set s2 : State := { s1 with rregs := Function.update s1.rregs 4 2 } with hs2
  have r1 : Run w p (.rassign 2 (.load (.reg 19))) st ω s1 3 := by
    have := Run.rassign (w := w) (p := p) (r := 2) (ω := ω) (st := st) (e := .load (.reg 19))
      (v := 1) (by simp [RExpr.eval, Expr.eval, hone])
    simpa [RExpr.size, Expr.size] using this
  have r2 : Run w p (.rassign 4 (.add (.reg 2) (.reg 2))) s1 ω s2 4 := by
    have := Run.rassign (w := w) (p := p) (r := 4) (ω := ω) (st := s1)
      (e := .add (.reg 2) (.reg 2)) (v := 2) (by simp [RExpr.eval, s1]; norm_num)
    simpa [RExpr.size] using this
  have he5 : (Expr.reg 5).eval w s2 = some k := by simp [Expr.eval, s2, s1, h5]
  suffices H : ∃ st' c, Run w p (if k = 0 then
      (.seq (.rassign 0 (.reg 2)) (.seq (.rassign 1 (.reg 4)) (.seq coinProg (.assign 8 (.reg 0)))))
      else (.seq (.assign 8 (.const 1)) (.seq (.assign 7 (.const 2))
        (.seq (.rassign 3 (.reg 4)) accLoop)))) s2 ω st' c ∧
      st'.regs 8 = bitNat b ∧ st'.pos = st.pos + n ∧ c ≤ 65 * n + 21 by
    obtain ⟨st', c, hr, h8, hp, hc⟩ := H
    have hrun := r1.seq (r2.seq (Run.cond he5 hr))
    exact ⟨st', _, hrun, h8, hp, by simp only [Expr.size]; omega, hrun.frame ok_accProg⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    -- `accList 0 = [(1, 2)]`
    have h' : allR [((1 : ℝ), (2 : ℝ))] (shift st.pos ω) = some (b, n) := by
      simpa [accList] using h
    obtain ⟨b1, n1, m2, hc1, hrest, rfl⟩ := bind_eq_some.1 h'
    have hbm : b = b1 ∧ m2 = 0 := by
      cases b1 <;> simp [allR, Reader.pure] at hrest <;> simp_all
    obtain ⟨rfl, rfl⟩ := hbm
    set s3 : State := { s2 with rregs := Function.update s2.rregs 0 1 } with hs3
    set s4 : State := { s3 with rregs := Function.update s3.rregs 1 2 } with hs4
    have r3 : Run w p (.rassign 0 (.reg 2)) s2 ω s3 2 := by
      have := Run.rassign (w := w) (p := p) (r := 0) (ω := ω) (st := s2) (e := .reg 2) (v := 1)
        (by simp [RExpr.eval, s2, s1])
      simpa [RExpr.size] using this
    have r4 : Run w p (.rassign 1 (.reg 4)) s3 ω s4 2 := by
      have := Run.rassign (w := w) (p := p) (r := 1) (ω := ω) (st := s3) (e := .reg 4) (v := 2)
        (by simp [RExpr.eval, s3, s2])
      simpa [RExpr.size] using this
    obtain ⟨s5, c5, r5, h50, h5p, hn1, hc5, -⟩ :=
      coin_run (p := p) hw (st := s4) (x := 1) (D := 2) (by simp [s4, s3]) (by simp [s4])
        (by simpa [s4, s3, s2, s1] using hc1)
    set s6 : State := { s5 with regs := Function.update s5.regs 8 (bitNat b) } with hs6
    have r6 : Run w p (.assign 8 (.reg 0)) s5 ω s6 2 := by
      have := Run.assign (w := w) (p := p) (r := 8) (ω := ω) (st := s5) (e := .reg 0)
        (v := bitNat b) (by simp [Expr.eval, h50])
      simpa [Expr.size] using this
    refine ⟨s6, _, r3.seq (r4.seq (r5.seq r6)), by simp [s6], ?_, by omega⟩
    simp [s6, h5p, s4, s3, s2, s1]
  · simp only [hk0, ↓reduceIte]
    rw [accList_eq hk0] at h
    have h2 : 2 < 2 ^ w := by omega
    set s3 : State := { s2 with regs := Function.update s2.regs 8 1 } with hs3
    set s4 : State := { s3 with regs := Function.update s3.regs 7 2 } with hs4
    set s5 : State := { s4 with rregs := Function.update s4.rregs 3 2 } with hs5
    have r3 : Run w p (.assign 8 (.const 1)) s2 ω s3 2 := by
      have := Run.assign (w := w) (p := p) (r := 8) (ω := ω) (st := s2) (e := .const 1) (v := 1)
        (by simp [Expr.eval, h1])
      simpa [Expr.size] using this
    have r4 : Run w p (.assign 7 (.const 2)) s3 ω s4 2 := by
      have := Run.assign (w := w) (p := p) (r := 7) (ω := ω) (st := s3) (e := .const 2) (v := 2)
        (by simp [Expr.eval, h2])
      simpa [Expr.size] using this
    have r5 : Run w p (.rassign 3 (.reg 4)) s4 ω s5 2 := by
      have := Run.rassign (w := w) (p := p) (r := 3) (ω := ω) (st := s4) (e := .reg 4) (v := 2)
        (by simp [RExpr.eval, s4, s3, s2])
      simpa [RExpr.size] using this
    have hst : AccSt k 2 s5 :=
      ⟨by simp [s5, s4, s3, s2, s1, h5], by simp [s5, s4], by simp [s5, s4, s3],
        by simp [s5, s4, s3, s2, s1], by simp [s5], by simp [s5, s4, s3, s2]⟩
    obtain ⟨st', c', hr', h8', hp', hc'⟩ := accLoop_run (p := p) hw hk (k - 1) 2 s5 b n
      (by omega) hst (by simpa [s5, s4, s3, s2, s1] using h)
    refine ⟨st', _, r3.seq (r4.seq (r5.seq hr')), h8', by rw [hp'],
      by omega⟩

/-! ### One round and the mean-one sampler -/

/-- One round: propose, then test. -/
def roundProg : Stmt := .seq geomProg accProg

/-- The word registers written by a round. -/
def roundW (r : ℕ) : Prop := r ≤ 3 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8

lemma ok_roundProg : OK roundW (· ≤ 4) roundProg := by
  simp [OK, roundProg, geomProg, geomLoop, accProg, accLoop, accBody, coinProg, ratioLoop,
    ratioBody, roundW]

/-- **A round refines `roundR`.** -/
lemma round_run (hw : 1 ≤ w) {st : State} {ω : ℕ → Bool} {o : Option ℕ} {n : ℕ}
    (hone : st.rmem (st.regs 19) = 1) (h : roundR (shift st.pos ω) = some (o, n))
    (hn : n + 2 < 2 ^ w) :
    ∃ st' c k b, Run w p roundProg st ω st' c ∧ o = (if b then some k else none) ∧
      st'.regs 5 = k ∧ st'.regs 8 = bitNat b ∧ st'.pos = st.pos + n ∧ k < n ∧
      c ≤ 73 * n + 33 ∧ Fr roundW (· ≤ 4) st st' := by
  obtain ⟨k, n1, m2, hg, ha, rfl⟩ := bind_eq_some.1 h
  obtain ⟨b, ha', rfl⟩ := map_eq_some.1 ha
  obtain ⟨s1, c1, r1, h15, hp1, hn1, hc1, hf1⟩ := geom_run (p := p) hw hg (by omega)
  have hone1 : s1.rmem (s1.regs 19) = 1 := by
    rw [hf1.rmem, hf1.regs 19 (by norm_num), hone]
  rw [shift_shift, ← hp1] at ha'
  obtain ⟨s2, c2, r2, h28, hp2, hc2, hf2⟩ := acc_run (p := p) hw h15 hone1 (by omega) ha'
  have hrun := r1.seq r2
  refine ⟨s2, _, k, b, hrun, rfl, by rw [hf2.regs 5 (by simp [accW])]; exact h15, h28,
    by rw [hp2, hp1]; ring, by omega, by omega, hrun.frame ok_roundProg⟩

/-- The rejection loop: rounds until one accepts. -/
def pois1Loop : Stmt := .loop (.bin .eq (.reg 9) (.const 0)) (.seq roundProg (.assign 9 (.reg 8)))

/-- The mean-one Poisson sampler; output in register `5`. -/
def pois1Prog : Stmt := .seq (.assign 9 (.const 0)) pois1Loop

/-- The word registers written by the mean-one sampler. -/
def pois1W (r : ℕ) : Prop := r ≤ 3 ∨ (5 ≤ r ∧ r ≤ 9)

lemma ok_pois1Prog : OK pois1W (· ≤ 4) pois1Prog := by
  simp [OK, pois1Prog, pois1Loop, roundProg, geomProg, geomLoop, accProg, accLoop, accBody,
    coinProg, ratioLoop, ratioBody, pois1W]

lemma pois1Loop_run (hw : 1 ≤ w) {ω : ℕ → Bool} :
    ∀ t (st : State) (k n : ℕ), st.regs 9 = 0 → st.rmem (st.regs 19) = 1 →
      tryN roundR t (shift st.pos ω) = some (some k, n) → n + 2 < 2 ^ w →
      ∃ st' c, Run w p pois1Loop st ω st' c ∧ st'.regs 5 = k ∧ st'.pos = st.pos + n ∧ k < n ∧
        c ≤ 113 * n + 4 := by
  have h1 := pow_pos_one hw
  have hgo : ∀ st : State, st.regs 9 = 0 →
      (Expr.bin .eq (.reg 9) (.const 0)).eval w st = some 1 := by
    intro st h9; simp [Expr.eval, BinOp.eval, h9, h1]
  have hstop : ∀ st : State, st.regs 9 = 1 →
      (Expr.bin .eq (.reg 9) (.const 0)).eval w st = some 0 := by
    intro st h9; simp [Expr.eval, BinOp.eval, h9]
  -- one round followed by `done := acc`
  have hbody : ∀ (st : State) (o : Option ℕ) (n : ℕ), st.rmem (st.regs 19) = 1 →
      roundR (shift st.pos ω) = some (o, n) → n + 2 < 2 ^ w →
      ∃ st' c k b, Run w p (.seq roundProg (.assign 9 (.reg 8))) st ω st' c ∧
        o = (if b then some k else none) ∧ st'.regs 5 = k ∧ st'.regs 9 = bitNat b ∧
        st'.pos = st.pos + n ∧ k < n ∧ c ≤ 73 * n + 36 ∧ st'.rmem (st'.regs 19) = 1 := by
    intro st o n hone h hn
    obtain ⟨s1, c1, k, b, r1, ho, h5, h8, hp, hkn, hc, hf⟩ := round_run (p := p) hw hone h hn
    set s2 : State := { s1 with regs := Function.update s1.regs 9 (bitNat b) } with hs2
    have r2 : Run w p (.assign 9 (.reg 8)) s1 ω s2 2 := by
      have := Run.assign (w := w) (p := p) (r := 9) (ω := ω) (st := s1) (e := .reg 8)
        (v := bitNat b) (by simp [Expr.eval, h8])
      simpa [Expr.size] using this
    refine ⟨s2, _, k, b, r1.seq r2, ho, by simp [s2, h5], by simp [s2], by simp [s2, hp], hkn,
      by omega, ?_⟩
    simp only [s2]
    rw [Function.update_of_ne (by norm_num), hf.rmem, hf.regs 19 (by simp [roundW]), hone]
  intro t
  induction t with
  | zero =>
    intro st k n h9 hone h hn
    obtain ⟨s1, c1, k', b, r1, ho, h5, h9', hp, hkn, hc, -⟩ := hbody st (some k) n hone h hn
    obtain ⟨rfl, rfl⟩ : b = true ∧ k' = k := by
      cases b
      · simp at ho
      · simp only [↓reduceIte, Option.some.injEq] at ho; exact ⟨rfl, ho.symm⟩
    refine ⟨s1, _, Run.loop_iter (hgo st h9) one_ne_zero r1
      (Run.loop_exit (hstop s1 (by simp [h9', bitNat]))), h5, hp, hkn, ?_⟩
    simp only [Expr.size]; omega
  | succ t ih =>
    intro st k n h9 hone h hn
    obtain ⟨o, n1, m2, hr, hc, rfl⟩ := bind_eq_some.1 h
    obtain ⟨s1, c1, k', b, r1, ho, h5, h9', hp, hkn, hc1, hone1⟩ :=
      hbody st o n1 hone hr (by omega)
    cases o with
    | some k'' =>
      simp only [cont, Reader.pure, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨⟨rfl⟩, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ : b = true ∧ k' = k := by
        cases b
        · simp at ho
        · simp only [↓reduceIte, Option.some.injEq] at ho; exact ⟨rfl, ho.symm⟩
      refine ⟨s1, _, Run.loop_iter (hgo st h9) one_ne_zero r1
        (Run.loop_exit (hstop s1 (by simp [h9', bitNat]))), h5, by rw [hp]; ring, by omega, ?_⟩
      simp only [Expr.size]; omega
    | none =>
      obtain rfl : b = false := by
        cases b
        · rfl
        · simp at ho
      simp only [cont] at hc
      rw [shift_shift, ← hp] at hc
      obtain ⟨s2, c2, r2, h52, hp2, hkn2, hc2⟩ := ih s1 k m2 (by simp [h9', bitNat]) hone1 hc
        (by omega)
      refine ⟨s2, _, Run.loop_iter (hgo st h9) one_ne_zero r1 r2, h52, by rw [hp2, hp]; ring,
        by omega, ?_⟩
      simp only [Expr.size]; nlinarith

/-- **The mean-one sampler refines `pois1R`.** -/
lemma pois1_run (hw : 1 ≤ w) {st : State} {ω : ℕ → Bool} {k n : ℕ}
    (hone : st.rmem (st.regs 19) = 1) (h : pois1R (shift st.pos ω) = some (k, n))
    (hn : n + 2 < 2 ^ w) :
    ∃ st' c, Run w p pois1Prog st ω st' c ∧ st'.regs 5 = k ∧ st'.pos = st.pos + n ∧ k < n ∧
      c ≤ 113 * n + 7 ∧ Fr pois1W (· ≤ 4) st st' := by
  obtain ⟨t, ht⟩ := untilSome_eq_some.1 h
  set s1 : State := { st with regs := Function.update st.regs 9 0 } with hs1
  have r1 : Run w p (.assign 9 (.const 0)) st ω s1 2 := by
    have := Run.assign (w := w) (p := p) (r := 9) (ω := ω) (st := st) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  obtain ⟨s2, c2, r2, h5, hp, hkn, hc⟩ := pois1Loop_run (p := p) hw t s1 k n (by simp [s1])
    (by simpa [s1] using hone) (by simpa [s1] using ht) hn
  have hrun := r1.seq r2
  exact ⟨s2, _, hrun, h5, by rw [hp], hkn, by omega, hrun.frame ok_pois1Prog⟩

/-! ### The ratio-Poisson sampler -/

/-- One whole unit: `y := y − d`, draw a mean-one count, add it to the sum. -/
def unitsBody : Stmt :=
  .seq (.rassign 5 (.sub (.reg 5) (.reg 6)))
  (.seq pois1Prog (.assign 11 (.bin .add (.reg 11) (.reg 5))))

/-- The whole units: while `d ≤ y`. -/
def unitsLoop : Stmt := .loop (.rle (.reg 6) (.reg 5)) unitsBody

/-- One thinning coin `(y − u d)/d`, added to the count; `j := j − 1`. -/
def thinBody : Stmt :=
  .seq (.rassign 0 (.reg 5)) (.seq (.rassign 1 (.reg 6)) (.seq coinProg
  (.seq (.assign 13 (.bin .add (.reg 13) (.reg 0))) (.assign 12 (.bin .sub (.reg 12) (.const 1))))))

/-- The thinning loop over the `j` units of the last mean-one count. -/
def thinLoop : Stmt := .loop (.reg 12) thinBody

/-- **The ratio-Poisson sampler** (`y, d` in real registers `5, 6`); result in register `14`. -/
def ratioPoisProg : Stmt :=
  .seq (.assign 11 (.const 0)) (.seq unitsLoop (.seq pois1Prog (.seq (.assign 12 (.reg 5))
  (.seq (.assign 13 (.const 0)) (.seq thinLoop (.assign 14 (.bin .add (.reg 11) (.reg 13))))))))

/-- The word registers written by the ratio-Poisson sampler. -/
def poisW (r : ℕ) : Prop := r ≤ 14

lemma ok_ratioPoisProg : OK poisW (· ≤ 5) ratioPoisProg := by
  simp [OK, ratioPoisProg, unitsLoop, unitsBody, thinLoop, thinBody, pois1Prog, pois1Loop,
    roundProg, geomProg, geomLoop, accProg, accLoop, accBody, coinProg, ratioLoop, ratioBody, poisW]

/-- The word registers written by the thinning loop. -/
def thinW (r : ℕ) : Prop := r ≤ 3 ∨ r = 12 ∨ r = 13

lemma ok_thinLoop : OK thinW (· ≤ 1) thinLoop := by
  simp [OK, thinLoop, thinBody, coinProg, ratioLoop, ratioBody, thinW]

lemma ok_unitsBody : OK poisW (· ≤ 5) unitsBody := by
  simp [OK, unitsBody, pois1Prog, pois1Loop, roundProg, geomProg, geomLoop, accProg, accLoop,
    accBody, coinProg, ratioLoop, ratioBody, poisW]

variable (w p) in
/-- Every run of `s` from `X` extends to a run from `st`, with extra cost `c`. -/
def Reach (s : Stmt) (st X : State) (ω : ℕ → Bool) (c : ℕ) : Prop :=
  ∀ st' c', Run w p s X ω st' c' → Run w p s st ω st' (c + c')

/-- The whole-unit loop, after `i` units. -/
lemma unitsLoop_reach (hw : 1 ≤ w) {ω : ℕ → Bool} {y d : ℝ} (hd : 0 < d) {st0 : State}
    (h5 : st0.rregs 5 = y) (h6 : st0.rregs 6 = d) (h11 : st0.regs 11 = 0)
    (hone : st0.rmem (st0.regs 19) = 1) {N : ℕ} (hN : N + 2 < 2 ^ w) :
    ∀ (i s n : ℕ), (i : ℝ) * d ≤ y → sumR i (shift st0.pos ω) = some (s, n) → n ≤ N →
      ∃ X c, Reach w p unitsLoop st0 X ω c ∧ X.rregs 5 = y - i * d ∧ X.regs 11 = s ∧
        X.pos = st0.pos + n ∧ i ≤ n ∧ s ≤ n ∧ c ≤ 134 * n ∧ Fr poisW (· ≤ 5) st0 X := by
  have hw0 : 0 < w := by omega
  intro i
  induction i with
  | zero =>
    intro s n _ h _
    simp only [sumR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨st0, 0, fun st' c' hr => hr.cost_eq (by ring), by simp [h5], h11, by simp,
      le_rfl, le_rfl, le_rfl, Fr.refl _⟩
  | succ i ih =>
    intro s n hid h hn
    obtain ⟨s', n', m, hs', hm, rfl⟩ := bind_eq_some.1 h
    obtain ⟨k, hk, rfl⟩ := map_eq_some.1 hm
    have hid' : (i : ℝ) * d ≤ y := by push_cast at hid; nlinarith
    obtain ⟨X, c, hreach, hX5, hX11, hXp, hin, hsn, hc, hXf⟩ := ih s' n' hid' hs' (by omega)
    have hX6 : X.rregs 6 = d := by rw [hXf.rregs 6 (by norm_num), h6]
    have hXone : X.rmem (X.regs 19) = 1 := by
      rw [hXf.rmem, hXf.regs 19 (by simp [poisW]), hone]
    set s1 : State := { X with rregs := Function.update X.rregs 5 (y - i * d - d) } with hs1
    have r1 : Run w p (.rassign 5 (.sub (.reg 5) (.reg 6))) X ω s1 4 := by
      have := Run.rassign (w := w) (p := p) (r := 5) (ω := ω) (st := X)
        (e := .sub (.reg 5) (.reg 6)) (v := y - i * d - d) (by simp [RExpr.eval, hX5, hX6])
      simpa [RExpr.size] using this
    rw [shift_shift, ← hXp] at hk
    obtain ⟨s2, c2, r2, h25, hp2, hkm, hc2, hf2⟩ := pois1_run (p := p) hw (st := s1)
      (by simpa [s1] using hXone) (by simpa [s1] using hk) (by omega)
    have h211 : s2.regs 11 = s' := by rw [hf2.regs 11 (by simp [pois1W])]; simpa [s1] using hX11
    set s3 : State := { s2 with regs := Function.update s2.regs 11 (s' + k) } with hs3
    have r3 : Run w p (.assign 11 (.bin .add (.reg 11) (.reg 5))) s2 ω s3 4 := by
      have := Run.assign (w := w) (p := p) (r := 11) (ω := ω) (st := s2)
        (e := .bin .add (.reg 11) (.reg 5)) (v := s' + k)
        (by have hv : s' + k < 2 ^ w := by omega
            simp [Expr.eval, BinOp.eval, h211, h25, hv])
      simpa [Expr.size] using this
    have rb : Run w p unitsBody X ω s3 (4 + (c2 + 4 + 1) + 1) := r1.seq (r2.seq r3)
    have hgo : (Expr.rle (.reg 6) (.reg 5)).eval w X = some 1 := by
      have : d ≤ y - i * d := by push_cast at hid; linarith
      simp [Expr.eval, RExpr.eval, hX5, hX6, hw0, this]
    refine ⟨s3, c + (3 + (4 + (c2 + 4 + 1) + 1) + 1), fun st' c' hr => ?_, ?_, by simp [s3],
      ?_, by omega, by omega, by omega, hXf.trans (rb.frame ok_unitsBody)⟩
    · have := hreach _ _ (Run.loop_iter hgo one_ne_zero rb hr)
      exact this.cost_eq (by simp only [Expr.size, RExpr.size]; ring)
    · rw [show s3.rregs 5 = s2.rregs 5 from rfl, hf2.rregs 5 (by norm_num)]
      simp [s1]; ring
    · rw [show s3.pos = s2.pos from rfl, hp2]; simp [s1, hXp]; ring

/-- The thinning loop refines `countR x d j`. -/
lemma thinLoop_run (hw : 1 ≤ w) {ω : ℕ → Bool} {x d : ℝ} {N : ℕ} (hN : N + 2 < 2 ^ w) :
    ∀ j (st : State) (c0 c n : ℕ), st.regs 12 = j → st.regs 13 = c0 → st.rregs 5 = x →
      st.rregs 6 = d → countR x d j (shift st.pos ω) = some (c, n) → c0 + j ≤ N →
      ∃ st' cost, Run w p thinLoop st ω st' cost ∧ st'.regs 13 = c0 + c ∧
        st'.pos = st.pos + n ∧ c ≤ j ∧ j ≤ n ∧ cost ≤ 56 * n + 2 := by
  have h1 := pow_pos_one hw
  intro j
  induction j with
  | zero =>
    intro st c0 c n h12 h13 h5 h6 h _
    simp only [countR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨st, _, Run.loop_exit (by simp [Expr.eval, h12]), by simp [h13], by simp, le_rfl,
      le_rfl, by simp [Expr.size]⟩
  | succ j ih =>
    intro st c0 c n h12 h13 h5 h6 h hj
    obtain ⟨b, n1, m2, hb, hm, rfl⟩ := bind_eq_some.1 h
    obtain ⟨c', hc', rfl⟩ := map_eq_some.1 hm
    set s1 : State := { st with rregs := Function.update st.rregs 0 x } with hs1
    set s2 : State := { s1 with rregs := Function.update s1.rregs 1 d } with hs2
    have r1 : Run w p (.rassign 0 (.reg 5)) st ω s1 2 := by
      have := Run.rassign (w := w) (p := p) (r := 0) (ω := ω) (st := st) (e := .reg 5) (v := x)
        (by simp [RExpr.eval, h5])
      simpa [RExpr.size] using this
    have r2 : Run w p (.rassign 1 (.reg 6)) s1 ω s2 2 := by
      have := Run.rassign (w := w) (p := p) (r := 1) (ω := ω) (st := s1) (e := .reg 6) (v := d)
        (by simp [RExpr.eval, s1, h6])
      simpa [RExpr.size] using this
    obtain ⟨s3, c3, r3, h30, h3p, hn1, hc3, hf3⟩ :=
      coin_run (p := p) hw (st := s2) (x := x) (D := d) (by simp [s2, s1]) (by simp [s2])
        (by simpa [s2, s1] using hb)
    have f12 : s3.regs 12 = j + 1 := by rw [hf3.regs 12 (by norm_num)]; simp [s2, s1, h12]
    have f13 : s3.regs 13 = c0 := by rw [hf3.regs 13 (by norm_num)]; simp [s2, s1, h13]
    have g5 : s3.rregs 5 = x := by rw [hf3.rregs 5 (by norm_num)]; simp [s2, s1, h5]
    have g6 : s3.rregs 6 = d := by rw [hf3.rregs 6 (by norm_num)]; simp [s2, s1, h6]
    have hbit : bitNat b ≤ 1 := by cases b <;> simp [bitNat]
    set s4 : State := { s3 with regs := Function.update s3.regs 13 (c0 + bitNat b) } with hs4
    set s5 : State := { s4 with regs := Function.update s4.regs 12 j } with hs5
    have r4 : Run w p (.assign 13 (.bin .add (.reg 13) (.reg 0))) s3 ω s4 4 := by
      have := Run.assign (w := w) (p := p) (r := 13) (ω := ω) (st := s3)
        (e := .bin .add (.reg 13) (.reg 0)) (v := c0 + bitNat b)
        (by have hv : c0 + bitNat b < 2 ^ w := by omega
            simp [Expr.eval, BinOp.eval, f13, h30, hv])
      simpa [Expr.size] using this
    have r5 : Run w p (.assign 12 (.bin .sub (.reg 12) (.const 1))) s4 ω s5 4 := by
      have := Run.assign (w := w) (p := p) (r := 12) (ω := ω) (st := s4)
        (e := .bin .sub (.reg 12) (.const 1)) (v := j)
        (by have hv' : j < 2 ^ w := by omega
            simp [Expr.eval, BinOp.eval, s4, f12, h1, hv'])
      simpa [Expr.size] using this
    rw [shift_shift] at hc'
    obtain ⟨st', cost, hr, h13', hp', hcj, hjn, hcost⟩ := ih s5 (c0 + bitNat b) c' m2
      (by simp [s5]) (by simp [s5, s4]) (by simp [s5, s4, g5]) (by simp [s5, s4, g6])
      (by simpa [s5, s4, h3p, s2, s1] using hc') (by omega)
    have rb : Run w p thinBody st ω s5 (2 + (2 + (c3 + (4 + 4 + 1) + 1) + 1) + 1) :=
      r1.seq (r2.seq (r3.seq (r4.seq r5)))
    refine ⟨st', _, Run.loop_iter (v := j + 1) (by simp [Expr.eval, h12]) (by omega) rb hr, ?_,
      ?_, ?_, by omega, ?_⟩
    · rw [h13']; cases b <;> simp [bitNat]; omega
    · rw [hp']; simp [s5, s4, h3p, s2, s1]; ring
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      · simpa using hcj
    · simp only [Expr.size]; omega

/-- **The ratio-Poisson sampler refines `ratioPoisR y d`.** -/
lemma ratioPois_run (hw : 1 ≤ w) {st : State} {ω : ℕ → Bool} {y d : ℝ} (hy : 0 ≤ y)
    (hd : 0 < d) (h5 : st.rregs 5 = y) (h6 : st.rregs 6 = d) (hone : st.rmem (st.regs 19) = 1)
    {r n : ℕ} (h : ratioPoisR y d (shift st.pos ω) = some (r, n)) (hn : n + 2 < 2 ^ w) :
    ∃ st' c, Run w p ratioPoisProg st ω st' c ∧ st'.regs 14 = r ∧ st'.pos = st.pos + n ∧
      1 ≤ n ∧ c ≤ 190 * n + 40 ∧ Fr poisW (· ≤ 5) st st' := by
  have h1 := pow_pos_one hw
  have hw0 : 0 < w := by omega
  obtain ⟨s, n1, mrest, hsum, hrest, rfl⟩ := bind_eq_some.1 h
  obtain ⟨j, n2, n3, hj, hthin, rfl⟩ := bind_eq_some.1 hrest
  obtain ⟨c, hc, rfl⟩ := map_eq_some.1 hthin
  -- `regs 11 := 0`
  set s0 : State := { st with regs := Function.update st.regs 11 0 } with hs0
  have r0 : Run w p (.assign 11 (.const 0)) st ω s0 2 := by
    have := Run.assign (w := w) (p := p) (r := 11) (ω := ω) (st := st) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  -- the whole units
  have hu : ((units y d : ℕ) : ℝ) * d ≤ y := by
    have := Nat.floor_le (div_nonneg hy hd.le)
    rw [le_div_iff₀ hd] at this; exact this
  obtain ⟨X, cX, hreach, hX5, hX11, hXp, -, hsn, hcX, hXf⟩ :=
    unitsLoop_reach (p := p) (ω := ω) hw hd (st0 := s0) (by simpa [s0] using h5)
      (by simpa [s0] using h6) (by simp [s0]) (by simpa [s0] using hone) (N := n1 + n2 + n3)
      (by omega) (units y d) s n1 hu (by simpa [s0] using hsum) (by omega)
  have hX6 : X.rregs 6 = d := by rw [hXf.rregs 6 (by norm_num)]; simpa [s0] using h6
  have hstop : (Expr.rle (.reg 6) (.reg 5)).eval w X = some 0 := by
    have : ¬ d ≤ y - (units y d : ℝ) * d := by
      have h2 := Nat.lt_floor_add_one (y / d)
      rw [div_lt_iff₀ hd] at h2
      unfold units; linarith
    simp [Expr.eval, RExpr.eval, hX5, hX6, hw0, this]
  have rU : Run w p unitsLoop s0 ω X (cX + ((Expr.rle (.reg 6) (.reg 5)).size + 1)) :=
    hreach _ _ (Run.loop_exit hstop)
  -- the last mean-one count
  have hXone : X.rmem (X.regs 19) = 1 := by
    rw [hXf.rmem, hXf.regs 19 (by simp [poisW])]; simpa [s0] using hone
  rw [shift_shift, ← show X.pos = st.pos + n1 by simpa [s0] using hXp] at hj
  obtain ⟨s2, c2, r2, h25, hp2, hjn, hc2, hf2⟩ := pois1_run (p := p) hw hXone hj (by omega)
  set s3 : State := { s2 with regs := Function.update s2.regs 12 j } with hs3
  set s4 : State := { s3 with regs := Function.update s3.regs 13 0 } with hs4
  have r3 : Run w p (.assign 12 (.reg 5)) s2 ω s3 2 := by
    have := Run.assign (w := w) (p := p) (r := 12) (ω := ω) (st := s2) (e := .reg 5) (v := j)
      (by simp [Expr.eval, h25])
    simpa [Expr.size] using this
  have r4 : Run w p (.assign 13 (.const 0)) s3 ω s4 2 := by
    have := Run.assign (w := w) (p := p) (r := 13) (ω := ω) (st := s3) (e := .const 0) (v := 0)
      (by simp [Expr.eval])
    simpa [Expr.size] using this
  -- the thinning
  have g5 : s4.rregs 5 = remainder y d := by
    simp only [s4, s3]; rw [hf2.rregs 5 (by norm_num), hX5]; rfl
  have g6 : s4.rregs 6 = d := by simp only [s4, s3]; rw [hf2.rregs 6 (by norm_num), hX6]
  rw [shift_shift, shift_shift, ← add_assoc,
    ← show s4.pos = st.pos + n1 + n2 by simp [s4, s3, hp2, hXp, s0]] at hc
  obtain ⟨s5, c5, r5, h513, hp5, hcj, -, hc5⟩ := thinLoop_run (p := p) (ω := ω) hw
    (N := n1 + n2 + n3) (by omega) j s4 0 c n3 (by simp [s4, s3]) (by simp [s4]) g5 g6 hc
    (by omega)
  have h511 : s5.regs 11 = s := by
    rw [(r5.frame ok_thinLoop).regs 11 (by simp [thinW])]
    simp only [s4, s3]
    rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
      hf2.regs 11 (by simp [pois1W]), hX11]
  set s6 : State := { s5 with regs := Function.update s5.regs 14 (s + c) } with hs6
  have r6 : Run w p (.assign 14 (.bin .add (.reg 11) (.reg 13))) s5 ω s6 4 := by
    have := Run.assign (w := w) (p := p) (r := 14) (ω := ω) (st := s5)
      (e := .bin .add (.reg 11) (.reg 13)) (v := s + c)
      (by have hv : s + c < 2 ^ w := by omega
          simp [Expr.eval, BinOp.eval, h511, h513, hv])
    simpa [Expr.size] using this
  have hrun := r0.seq (rU.seq (r2.seq (r3.seq (r4.seq (r5.seq r6)))))
  refine ⟨s6, _, hrun, by simp [s6], ?_, by omega, ?_, hrun.frame ok_ratioPoisProg⟩
  · simp only [s6]; rw [hp5]; simp [s4, s3, hp2, hXp, s0]; ring
  · simp only [Expr.size, RExpr.size]; omega

/-! ### The slot loop -/

/-- Slot `k`: load `y_k, d_k`, draw the count, store it at `H + k`, advance `k`. -/
def slotBody : Stmt :=
  .seq (.rassign 5 (.load (.bin .add (.reg 18) (.bin .add (.reg 15) (.reg 15)))))
  (.seq (.rassign 6 (.load (.bin .add (.bin .add (.reg 18) (.bin .add (.reg 15) (.reg 15)))
    (.const 1))))
  (.seq ratioPoisProg
  (.seq (.store (.bin .add (.reg 17) (.reg 15)) (.reg 14))
  (.assign 15 (.bin .add (.reg 15) (.const 1))))))

/-- The guard `k < L`. -/
def slotsGuard : Expr := .bin .lt (.reg 15) (.reg 16)

/-- **The slot-count sampler.** -/
def slotsProg : Stmt := .loop slotsGuard slotBody

/-- The input of the slot sampler: `L, H, Y` in registers `16, 17, 18`, the real `1` at the address
in register `19`, and the means `y_k / d_k` of the slots `k < L` in real memory at `Y + 2k`,
`Y + 2k + 1`. -/
structure SlotIn (L H Y : ℕ) (y d : ℕ → ℝ) (st : State) : Prop where
  r16 : st.regs 16 = L
  r17 : st.regs 17 = H
  r18 : st.regs 18 = Y
  one : st.rmem (st.regs 19) = 1
  ys : ∀ k < L, st.rmem (Y + (k + k)) = y k
  ds : ∀ k < L, st.rmem (Y + (k + k) + 1) = d k

/-- The reader of the slot sampler. -/
def slotsReader (y d : ℕ → ℝ) (L : ℕ) : Reader (List ℕ) :=
  slotsR (fun h => y h.length) (fun h => d h.length) L

lemma getD_snoc_lt {l : List ℕ} {r j : ℕ} (hj : j < l.length) : (l ++ [r]).getD j 0 = l.getD j 0 :=
  List.getD_append _ _ _ _ hj

lemma getD_snoc_eq {l : List ℕ} {r : ℕ} : (l ++ [r]).getD l.length 0 = r := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

/-- The slot loop, after `i` slots. -/
lemma slots_reach (hw : 1 ≤ w) {ω : ℕ → Bool} {L H Y : ℕ} {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k)
    (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) {N : ℕ} (hN : N + 2 < 2 ^ w) :
    ∀ i hs n, i ≤ L → slotsReader y d i (shift st0.pos ω) = some (hs, n) → n ≤ N →
      ∃ X c, Reach w p slotsProg st0 X ω c ∧ X.regs 15 = i ∧ X.pos = st0.pos + n ∧
        X.rmem = st0.rmem ∧ (∀ r, 15 < r → X.regs r = st0.regs r) ∧
        (∀ j < i, X.mem (H + j) = hs.getD j 0) ∧
        (∀ a, (∀ j < i, a ≠ H + j) → X.mem a = st0.mem a) ∧ i ≤ n ∧ c ≤ 190 * n + 73 * i := by
  have h1 := pow_pos_one hw
  intro i
  induction i with
  | zero =>
    intro hs n _ h _
    simp only [slotsReader, slotsR, Reader.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨st0, 0, fun st' c' hr => hr.cost_eq (by ring), h15, by simp, rfl, fun _ _ => rfl,
      fun j hj => absurd hj (by omega), fun _ _ => rfl, le_rfl, by simp⟩
  | succ i ih =>
    intro hs n hiL h hn
    obtain ⟨hs', n', m, hs'h, hm, rfl⟩ := bind_eq_some.1 h
    obtain ⟨r, hr, rfl⟩ := map_eq_some.1 hm
    have hlen : hs'.length = i := slotsR_length i _ hs' n' hs'h
    replace hr : ratioPoisR (y i) (d i) (shift n' (shift st0.pos ω)) = some (r, m) := by
      simpa [hlen] using hr
    obtain ⟨X, c, hreach, hX15, hXp, hXr, hXreg, hXmem, hXoth, hin', hc⟩ :=
      ih hs' n' (by omega) hs'h (by omega)
    have hX16 : X.regs 16 = L := by rw [hXreg 16 (by norm_num), hin.r16]
    have hX17 : X.regs 17 = H := by rw [hXreg 17 (by norm_num), hin.r17]
    have hX18 : X.regs 18 = Y := by rw [hXreg 18 (by norm_num), hin.r18]
    have hXone : X.rmem (X.regs 19) = 1 := by rw [hXr, hXreg 19 (by norm_num), hin.one]
    have hii : i + i < 2 ^ w := by omega
    have hYi : Y + (i + i) < 2 ^ w := by omega
    have hYi1 : Y + (i + i) + 1 < 2 ^ w := by omega
    set s1 : State := { X with rregs := Function.update X.rregs 5 (y i) } with hs1
    set s2 : State := { s1 with rregs := Function.update s1.rregs 6 (d i) } with hs2
    have r1 : Run w p (.rassign 5 (.load (.bin .add (.reg 18) (.bin .add (.reg 15) (.reg 15)))))
        X ω s1 7 := by
      have := Run.rassign (w := w) (p := p) (r := 5) (ω := ω) (st := X)
        (e := .load (.bin .add (.reg 18) (.bin .add (.reg 15) (.reg 15)))) (v := y i)
        (by simp [RExpr.eval, Expr.eval, BinOp.eval, hX15, hX18, hii, hYi, hXr,
          hin.ys i (by omega)])
      simpa [RExpr.size, Expr.size] using this
    have r2 : Run w p (.rassign 6 (.load (.bin .add (.bin .add (.reg 18)
        (.bin .add (.reg 15) (.reg 15))) (.const 1)))) s1 ω s2 9 := by
      have := Run.rassign (w := w) (p := p) (r := 6) (ω := ω) (st := s1)
        (e := .load (.bin .add (.bin .add (.reg 18) (.bin .add (.reg 15) (.reg 15))) (.const 1)))
        (v := d i)
        (by simp [RExpr.eval, Expr.eval, BinOp.eval, s1, hX15, hX18, hii, hYi, hYi1, h1, hXr,
          hin.ds i (by omega)])
      simpa [RExpr.size, Expr.size] using this
    rw [shift_shift, ← show s2.pos = st0.pos + n' by simp [s2, s1, hXp]] at hr
    obtain ⟨s3, c3, r3, h314, hp3, hm1, hc3, hf3⟩ := ratioPois_run (p := p) hw (st := s2)
      (hy i) (hd i) (by simp [s2, s1]) (by simp [s2]) (by simpa [s2, s1] using hXone) hr
      (by omega)
    have h315 : s3.regs 15 = i := by rw [hf3.regs 15 (by simp [poisW])]; simpa [s2, s1] using hX15
    have h317 : s3.regs 17 = H := by rw [hf3.regs 17 (by simp [poisW])]; simpa [s2, s1] using hX17
    have hHi : H + i < 2 ^ w := by omega
    set s4 : State := { s3 with mem := Function.update s3.mem (H + i) r
                                touched := s3.touch (H + i) } with hs4
    set s5 : State := { s4 with regs := Function.update s4.regs 15 (i + 1) } with hs5
    have r4 : Run w p (.store (.bin .add (.reg 17) (.reg 15)) (.reg 14)) s3 ω s4 5 := by
      have := Run.store (w := w) (p := p) (ω := ω) (st := s3) (a := .bin .add (.reg 17) (.reg 15))
        (e := .reg 14) (x := H + i) (v := r)
        (by simp [Expr.eval, BinOp.eval, h317, h315, hHi]) (by simp [Expr.eval, h314])
      simpa [Expr.size] using this
    have r5 : Run w p (.assign 15 (.bin .add (.reg 15) (.const 1))) s4 ω s5 4 := by
      have hv : i + 1 < 2 ^ w := by omega
      have := Run.assign (w := w) (p := p) (r := 15) (ω := ω) (st := s4)
        (e := .bin .add (.reg 15) (.const 1)) (v := i + 1)
        (by simp [Expr.eval, BinOp.eval, s4, h315, h1, hv])
      simpa [Expr.size] using this
    have rb : Run w p slotBody X ω s5 (7 + (9 + (c3 + (5 + 4 + 1) + 1) + 1) + 1) :=
      r1.seq (r2.seq (r3.seq (r4.seq r5)))
    have hgo : slotsGuard.eval w X = some 1 := by
      have hlt : i < L := by omega
      simp [slotsGuard, Expr.eval, BinOp.eval, hX15, hX16, hlt, h1]
    have hs3mem : s3.mem = X.mem := by rw [hf3.mem]
    refine ⟨s5, c + (3 + (7 + (9 + (c3 + (5 + 4 + 1) + 1) + 1) + 1) + 1), fun st' c' hr' => ?_,
      by simp [s5], ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
    · have := hreach _ _ (Run.loop_iter hgo one_ne_zero rb hr')
      exact this.cost_eq (by simp only [slotsGuard, Expr.size]; ring)
    · simp only [s5, s4]; rw [hp3]; simp [s2, s1, hXp]; ring
    · simp only [s5, s4]; rw [hf3.rmem]; simpa [s2, s1] using hXr
    · intro r' hr'
      simp only [s5, s4]
      rw [Function.update_of_ne (by omega), hf3.regs r' (by simp [poisW]; omega)]
      simpa [s2, s1] using hXreg r' hr'
    · intro j hj
      simp only [s5, s4]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega), hs3mem, hXmem j hj, getD_snoc_lt (by omega)]
      · rw [Function.update_self, ← hlen, getD_snoc_eq]
    · intro a ha
      simp only [s5, s4]
      rw [Function.update_of_ne (ha i (by omega)), hs3mem]
      exact hXoth a fun j hj => ha j (by omega)

/-- **The slot sampler refines `slotsReader`.** If the reader stops after `n` bits with the counts
`hs`, and `n + 2 < 2^w`, the program halts with `hs` at `H, …, H + L − 1`, having read exactly
these `n` bits, at cost `≤ 190 n + 73 L + 4`; no other word cell and no real cell changes. -/
theorem slots_run (hw : 1 ≤ w) {ω : ℕ → Bool} {L H Y : ℕ} {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k)
    (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) {hs : List ℕ} {n : ℕ}
    (h : slotsReader y d L (shift st0.pos ω) = some (hs, n)) (hn : n + 2 < 2 ^ w) :
    ∃ st' c, Run w p slotsProg st0 ω st' c ∧ (∀ j < L, st'.mem (H + j) = hs.getD j 0) ∧
      hs.length = L ∧ st'.pos = st0.pos + n ∧ st'.rmem = st0.rmem ∧
      (∀ a, (∀ j < L, a ≠ H + j) → st'.mem a = st0.mem a) ∧ c ≤ 190 * n + 73 * L + 4 := by
  have h1 := pow_pos_one hw
  obtain ⟨X, c, hreach, hX15, hXp, hXr, hXreg, hXmem, hXoth, -, hc⟩ :=
    slots_reach (p := p) hw hy hd hin h15 hHL hYL (N := n) (by omega) L hs n le_rfl h le_rfl
  have hstop : slotsGuard.eval w X = some 0 := by
    have hX16 : X.regs 16 = L := by rw [hXreg 16 (by norm_num), hin.r16]
    simp [slotsGuard, Expr.eval, BinOp.eval, hX15, hX16]
  refine ⟨X, _, hreach _ _ (Run.loop_exit hstop), hXmem, slotsR_length L _ hs n h, hXp, hXr,
    hXoth, ?_⟩
  simp only [slotsGuard, Expr.size]; omega

/-! ### Law and cost transfer (generic) -/

variable (w p) in
/-- The program `s` from `st` refines the reader `r` below `N` bits, with outputs read off by
`out` and cost `≤ A n + B`. -/
def Refines {α : Type} (s : Stmt) (st : State) (r : Reader α) (out : State → α) (N A B : ℕ) :
    Prop :=
  ∀ ω a n, r (shift st.pos ω) = some (a, n) → n < N →
    ∃ st' c, Run w p s st ω st' c ∧ out st' = a ∧ c ≤ A * n + B

variable (w p) in
/-- The event that the program halts with output `a`. -/
def ProgOut {α : Type} (s : Stmt) (st : State) (out : State → α) (a : α) : Set (ℕ → Bool) :=
  {ω | ∃ st' c, Run w p s st ω st' c ∧ out st' = a}

/-- The event that the reader reads at least `N` bits (or never stops). -/
def Bad {α : Type} (r : Reader α) (pos N : ℕ) : Set (ℕ → Bool) :=
  {ω | (N : ℝ≥0∞) ≤ r.bits (shift pos ω)}

lemma bits_of_some {α : Type} {r : Reader α} {ω : ℕ → Bool} {a : α} {n : ℕ}
    (h : r ω = some (a, n)) : r.bits ω = n := by simp [bits, h]

lemma bits_of_none {α : Type} {r : Reader α} {ω : ℕ → Bool} (h : r ω = none) : r.bits ω = ⊤ := by
  simp [bits, h]

lemma not_bad {α : Type} {r : Reader α} {pos N : ℕ} {ω : ℕ → Bool} :
    ω ∉ Bad r pos N ↔ ∃ a n, r (shift pos ω) = some (a, n) ∧ n < N := by
  constructor
  · intro h
    rcases hω : r (shift pos ω) with _ | ⟨a, n⟩
    · simp [Bad, bits_of_none hω] at h
    · refine ⟨a, n, rfl, ?_⟩
      simp only [Bad, Set.mem_ofPred_eq, not_le, bits_of_some hω] at h
      exact_mod_cast h
  · rintro ⟨a, n, h, hn⟩
    simp only [Bad, Set.mem_ofPred_eq, not_le, bits_of_some h]
    exact_mod_cast hn

/-- **Law transfer.** -/
theorem refines_law {α : Type} [Countable α] {s : Stmt} {st : State} {r : Reader α}
    {out : State → α} {N A B : ℕ} {μ : PMF α} (hr : r.HasLaw μ)
    (hR : Refines w p s st r out N A B) (a : α) :
    μ a ≤ coins (ProgOut w p s st out a) + coins (Bad r st.pos N) ∧
      coins (ProgOut w p s st out a) ≤ μ a + coins (Bad r st.pos N) := by
  have hpre : coins (shift st.pos ⁻¹' r.Out a) = μ a := by
    rw [coins_shift st.pos (measurableSet_Out hr.1 a), hr.2]
  constructor
  · rw [← hpre]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    obtain ⟨n, hn⟩ := hω
    by_cases hlt : n < N
    · obtain ⟨st', c, hrun, hout, -⟩ := hR ω a n hn hlt
      exact Or.inl ⟨st', c, hrun, hout⟩
    · refine Or.inr ?_
      by_contra hb
      obtain ⟨a', n', h', hn'⟩ := not_bad.1 hb
      rw [hn] at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'
      omega
  · rw [← hpre]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases hb : ω ∈ Bad r st.pos N
    · exact Or.inr hb
    · left
      obtain ⟨a', n, h', hn⟩ := not_bad.1 hb
      obtain ⟨st', c, hrun, hout, -⟩ := hR ω a' n h' hn
      obtain ⟨st'', c'', hrun', hout'⟩ := hω
      obtain ⟨rfl, -⟩ := hrun.unique hrun'
      rw [hout'] at hout
      exact ⟨n, hout ▸ h'⟩

/-- **Markov bound on the bad event.** -/
theorem bad_le {α : Type} [Countable α] {r : Reader α} (hr : r.Det) (pos : ℕ) {N : ℕ}
    (hN : N ≠ 0) : coins (Bad r pos N) ≤ EBits r / N := by
  have hm : Measurable fun ω => r.bits (shift pos ω) :=
    (measurable_bits hr).comp (measurable_shift pos)
  have := meas_ge_le_lintegral_div (μ := coins) hm.aemeasurable (ε := (N : ℝ≥0∞)) (by exact_mod_cast hN)
    (ENNReal.natCast_ne_top N)
  rwa [lintegral_shift pos (measurable_bits hr)] at this

/-- **Cost transfer.** On the event that fewer than `N` bits are read, the expected operation
count is at most `A · EBits + B`. -/
theorem refines_cost {α : Type} [Countable α] {s : Stmt} {st : State} {r : Reader α}
    {out : State → α} {N A B : ℕ} (hr : r.Det) (hR : Refines w p s st r out N A B) :
    ∫⁻ ω, (Bad r st.pos N)ᶜ.indicator (haltCost w p s st) ω ∂coins ≤
      A * EBits r + B := by
  have hpt : ∀ ω, (Bad r st.pos N)ᶜ.indicator (haltCost w p s st) ω ≤
      A * r.bits (shift st.pos ω) + B := by
    intro ω
    by_cases hb : ω ∈ Bad r st.pos N
    · rw [Set.indicator_of_notMem (by simpa using hb)]; exact bot_le
    · rw [Set.indicator_of_mem hb]
      obtain ⟨a, n, h', hn⟩ := not_bad.1 hb
      obtain ⟨st', c, ⟨k, he⟩, -, hc⟩ := hR ω a n h' hn
      rw [haltCost_eq he, bits_of_some h']
      exact_mod_cast hc
  have hm : Measurable fun ω => r.bits (shift st.pos ω) :=
    (measurable_bits hr).comp (measurable_shift st.pos)
  calc ∫⁻ ω, (Bad r st.pos N)ᶜ.indicator (haltCost w p s st) ω ∂coins
      ≤ ∫⁻ ω, (A * r.bits (shift st.pos ω) + B) ∂coins := lintegral_mono hpt
    _ = A * EBits r + B := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm,
        lintegral_shift st.pos (measurable_bits hr)]
      simp [EBits]

/-! ### Main results -/

/-- The counts written at `H, …, H + L − 1`. -/
def outL (H L : ℕ) (st : State) : List ℕ := (List.range L).map fun j => st.mem (H + j)

lemma outL_eq {H L : ℕ} {st : State} {hs : List ℕ} (hlen : hs.length = L)
    (hm : ∀ j < L, st.mem (H + j) = hs.getD j 0) : outL H L st = hs := by
  apply List.ext_getElem (by simp [outL, hlen])
  intro j h1 h2
  simp only [outL, List.getElem_map, List.getElem_range]
  rw [hm j (by simpa [outL] using h1)]
  simp [List.getD_eq_getElem?_getD, h2]

/-- **The slot sampler refines the slot reader** below `2^w − 2` bits, at cost
`≤ 190 n + 73 L + 4`. -/
theorem slotsProg_refines (hw : 1 ≤ w) {L H Y : ℕ} {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k)
    (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) :
    Refines w p slotsProg st0 (slotsReader y d L) (outL H L) (2 ^ w - 2) 190 (73 * L + 4) := by
  intro ω hs n h hn
  obtain ⟨st', c, hr, hm, hlen, -, -, -, hc⟩ :=
    slots_run (p := p) hw hy hd hin h15 hHL hYL h (by omega)
  exact ⟨st', c, hr, outL_eq hlen hm, hc⟩

/-- The expected number of bits of the slot reader. -/
lemma EBits_slotsReader {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) (L : ℕ) :
    EBits (slotsReader y d L) ≤ ∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11) :=
  EBits_slotsR (fun h => (y h.length / d h.length).toNNReal) hy hd
    (fun _ => Real.coe_toNNReal _ (div_nonneg (hy _) (hd _).le)) L

/-- **The law of the counts written by `slotsProg`.** For a schedule `S` whose slot means are the
ratios `y_k / d_k` stored in real memory, for every list of counts `hs`:
`P[program writes hs]` and the slot law `hist (slotLawS S) L hs` of the §9 analysis differ by at
most the probability that `≥ 2^w − 2` bits are needed, which is `≤ ∑_k (9 y_k/d_k + 11)/(2^w − 2)`.
-/
theorem slotsProg_law {E : Type} [Fintype E] [Nonempty E] (S : Schedule E) (hw : 2 ≤ w)
    {L H Y : ℕ} {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := E) k) (slotEdge k) : ℝ) = y k / d k) {st0 : State}
    (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0) (hHL : H + L < 2 ^ w)
    (hYL : Y + (L + L) + 1 < 2 ^ w) (hs : List ℕ) :
    hist (slotLawS S) L hs ≤ coins (ProgOut w p slotsProg st0 (outL H L) hs) +
        coins (Bad (slotsReader y d L) st0.pos (2 ^ w - 2)) ∧
      coins (ProgOut w p slotsProg st0 (outL H L) hs) ≤ hist (slotLawS S) L hs +
        coins (Bad (slotsReader y d L) st0.pos (2 ^ w - 2)) ∧
      coins (Bad (slotsReader y d L) st0.pos (2 ^ w - 2)) ≤
        (∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) / ((2 ^ w - 2 : ℕ) : ℝ≥0∞) := by
  have hlaw : (slotsReader y d L).HasLaw (hist (slotLawS S) L) := slots_slotLawS S hy hd hm L
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  obtain ⟨h1, h2⟩ := refines_law hlaw
    (slotsProg_refines (w := w) (p := p) (by omega) hy hd hin h15 hHL hYL) hs
  refine ⟨h1, h2, (bad_le hlaw.1 st0.pos (by omega)).trans ?_⟩
  exact ENNReal.div_le_div_right (EBits_slotsReader hy hd L) _

/-- **Expected operation count of `slotsProg`:** on the event that fewer than `2^w − 2` bits are
read, at most `190 ∑_{k<L} (9 y_k/d_k + 11) + 73 L + 4`, i.e. `O(L + ∑ means)`. -/
theorem slotsProg_cost (hw : 1 ≤ w) {L H Y : ℕ} {y d : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k)
    (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) :
    ∫⁻ ω, (Bad (slotsReader y d L) st0.pos (2 ^ w - 2))ᶜ.indicator
        (haltCost w p slotsProg st0) ω ∂coins ≤
      190 * (∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) +
        ((73 * L + 4 : ℕ) : ℝ≥0∞) := by
  have hdet : (slotsReader y d L).Det :=
    (hasLaw_slotsR (fun h => (y h.length / d h.length).toNNReal) (fun _ => hy _) (fun _ => hd _)
      (fun h => Real.coe_toNNReal _ (div_nonneg (hy _) (hd _).le)) L).1
  refine (refines_cost hdet (slotsProg_refines (p := p) hw hy hd hin h15 hHL hYL)).trans ?_
  gcongr
  · norm_num
  · exact EBits_slotsReader hy hd L

/-- **Lemma 4.3 for the machine program, one count:** `ratioPoisProg` refines `ratioPoisR y d`. -/
theorem ratioPoisProg_refines (hw : 1 ≤ w) {st : State} {y d : ℝ} (hy : 0 ≤ y) (hd : 0 < d)
    (h5 : st.rregs 5 = y) (h6 : st.rregs 6 = d) (hone : st.rmem (st.regs 19) = 1) :
    Refines w p ratioPoisProg st (ratioPoisR y d) (fun st' => st'.regs 14) (2 ^ w - 2) 190 40 := by
  intro ω r n h hn
  obtain ⟨st', c, hr, h14, -, -, hc, -⟩ := ratioPois_run (p := p) hw hy hd h5 h6 hone h (by omega)
  exact ⟨st', c, hr, h14, hc⟩

/-- **Lemma 4.3 for the machine program: law and cost of one count.** The count in register `14`
is `Po(y/d)` up to the probability `≤ (9 y/d + 11)/(2^w − 2)` of needing `≥ 2^w − 2` bits; on
the complementary event the expected operation count is `≤ 190 (9 y/d + 11) + 40`. -/
theorem ratioPoisProg_law (hw : 2 ≤ w) {st : State} {y d : ℝ} (hy : 0 ≤ y) (hd : 0 < d)
    (m : ℝ≥0) (hm : (m : ℝ) = y / d) (h5 : st.rregs 5 = y) (h6 : st.rregs 6 = d)
    (hone : st.rmem (st.regs 19) = 1) (k : ℕ) :
    poisPMF m k ≤ coins (ProgOut w p ratioPoisProg st (fun st' => st'.regs 14) k) +
        coins (Bad (ratioPoisR y d) st.pos (2 ^ w - 2)) ∧
      coins (ProgOut w p ratioPoisProg st (fun st' => st'.regs 14) k) ≤ poisPMF m k +
        coins (Bad (ratioPoisR y d) st.pos (2 ^ w - 2)) ∧
      coins (Bad (ratioPoisR y d) st.pos (2 ^ w - 2)) ≤
        (9 * ENNReal.ofReal (y / d) + 11) / ((2 ^ w - 2 : ℕ) : ℝ≥0∞) ∧
      ∫⁻ ω, (Bad (ratioPoisR y d) st.pos (2 ^ w - 2))ᶜ.indicator
          (haltCost w p ratioPoisProg st) ω ∂coins ≤
        190 * (9 * ENNReal.ofReal (y / d) + 11) + ((40 : ℕ) : ℝ≥0∞) := by
  have hlaw := hasLaw_ratioPoisR hy hd m hm
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hR := ratioPoisProg_refines (w := w) (p := p) (by omega) hy hd h5 h6 hone
  obtain ⟨h1, h2⟩ := refines_law hlaw hR k
  refine ⟨h1, h2, (bad_le hlaw.1 st.pos (by omega)).trans
    (ENNReal.div_le_div_right (EBits_ratioPoisR hy hd) _), (refines_cost hlaw.1 hR).trans ?_⟩
  gcongr
  · norm_num
  · exact EBits_ratioPoisR hy hd

end

end ExactMinCut.Section09.CountSamplerProgram

import Mathlib
import ExactMinCut.Model.Logic
import ExactMinCut.Probability.Coins

/-!
# Procedure calls and expected cost over the fair bits

Extends `Model/Logic.lean`.

**Calls.** `triple_call`: a triple for the callee body, started from the caller's state with the
argument values in registers `0, 1, …` and cleared real registers, gives a triple for
`call r f args` at cost `argsSize args + B + 1`; the returned word (or `0`) lands in register `r`
and the caller's registers are restored, as in `exec`.

**Expected cost.** `haltCost w p s st ω` is the cost of the (fuel-independent) halting run of `s`
from `st` with bits `ω`, or `⊤` if it never halts (`haltCost_eq`: any halting `exec` gives it).
`ExpCost w p P s B`: from every state in `P`, `∫⁻ ω, haltCost ∂coins ≤ B`.

* `expCost_of_triple`: a worst-case triple holding for every `ω` bounds the expected cost.
* `expCost_seq_det_left`: a first part whose run is the same for every `ω` (no fair bits, or
  bits not affecting it) composes with an expected-cost bound for the second part:
  `B₁ + B₂ + 1`.
* `expCost_seq_det_right`: an expected-cost bound for a first part with a partial-correctness
  postcondition `M`, followed by a part with a worst-case bound `B₂` from `M` for every `ω`:
  `B₁ + B₂ + 1`.
* `prob_post_of_triple`: a postcondition guaranteed by a triple for every `ω` holds with
  probability one under `coins`.
* Example: `flip_nop_expCost` (a fair bit followed by `nop` has expected cost `≤ 3`).

Random sequencing is in `Model/ProbLogic2.lean`; the randomized loop rule is in
`Model/ProbLoop.lean`; the ratio coin's bound is re-derived through these rules in
`Section04/RatioCoinExpCost.lean`.
-/

namespace ExactMinCut.Model

open MeasureTheory
open scoped ENNReal

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-! ### Procedure calls -/

/-- The word a callee hands back: its returned value, or `0` on normal completion. -/
def retVal : Outcome → ℕ
  | .returned u => u
  | .normal => 0

/-- **Call rule.** -/
theorem triple_call {P : State → Prop} {r f : ℕ} {args : List Expr} {body : Stmt}
    (hbody : p.procs[f]? = some body) {Q : Outcome → State → Prop} {B : ℕ}
    (h : ∀ st, P st → ∃ vs, evalArgs w st args = some vs ∧
      Triple w p ω (fun st' => st' = { st with regs := fun i => vs.getD i 0, rregs := fun _ => 0 })
        body (fun o st' => Q .normal
          { st' with regs := Function.update st.regs r (retVal o), rregs := st.rregs }) B) :
    Triple w p ω P (.call r f args) Q (argsSize args + B + 1) := by
  intro st hP
  obtain ⟨vs, hvs, ht⟩ := h st hP
  obtain ⟨n, o, st', c, he, hQ, hc⟩ := ht _ rfl
  set st₂ : State := { st' with regs := Function.update st.regs r (retVal o), rregs := st.rregs }
  refine ⟨n + 1, .normal, st₂, argsSize args + c + 1, ?_, hQ, by omega⟩
  rw [exec_call_eq, hvs, hbody]
  simp only [he]
  cases o <;> rfl

/-! ### Halting cost -/

/-- Two halting runs (for different fuel) agree. -/
lemma exec_unique {n m : ℕ} {s : Stmt} {st : State} {r r' : Outcome × State × ℕ}
    (h : exec w p ω n s st = some r) (h' : exec w p ω m s st = some r') : r = r' := by
  have h1 := exec_mono (le_max_left n m) h
  have h2 := exec_mono (le_max_right n m) h'
  rw [h1] at h2
  exact Option.some.inj h2

open Classical in
/-- The cost of the halting run, or `⊤` if there is none. -/
noncomputable def haltCost (w : ℕ) (p : Program) (s : Stmt) (st : State) (ω : ℕ → Bool) :
    ℝ≥0∞ :=
  if h : ∃ n, (exec w p ω n s st).isSome then
    (((exec w p ω (Nat.find h) s st).get (Nat.find_spec h)).2.2 : ℝ≥0∞)
  else ⊤

/-- Any halting run gives the halting cost. -/
theorem haltCost_eq {n : ℕ} {s : Stmt} {st st' : State} {o : Outcome} {c : ℕ}
    (he : exec w p ω n s st = some (o, st', c)) : haltCost w p s st ω = c := by
  have hex : ∃ n, (exec w p ω n s st).isSome := ⟨n, by rw [he]; rfl⟩
  unfold haltCost
  rw [dite_eq_left hex]
  have hsome := Nat.find_spec hex
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hsome
  have := exec_unique hr he
  simp only [hr, Option.get_some, this]

variable (w p) in
/-- Expected-cost bound over the fair bits. -/
def ExpCost (P : State → Prop) (s : Stmt) (B : ℝ≥0∞) : Prop :=
  ∀ st, P st → ∫⁻ ω, haltCost w p s st ω ∂coins ≤ B

/-- **Worst case bounds expected cost.** -/
theorem expCost_of_triple {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : ∀ ω, Triple w p ω P s Q B) : ExpCost w p P s B := by
  intro st hP
  have hpt : ∀ ω, haltCost w p s st ω ≤ B := by
    intro ω
    obtain ⟨n, o, st', c, he, -, hc⟩ := h ω st hP
    rw [haltCost_eq he]; exact_mod_cast hc
  calc ∫⁻ ω, haltCost w p s st ω ∂coins ≤ ∫⁻ _, (B : ℝ≥0∞) ∂coins := lintegral_mono hpt
    _ = B := by simp

/-- **Deterministic first part.** If the first part's run from each state in `P` is the same for
every `ω` (final state `σ st`, cost `≤ B₁`), then expected costs add. -/
theorem expCost_seq_det_left {P M : State → Prop} {s t : Stmt} {B₁ : ℕ} {B₂ : ℝ≥0∞}
    (σ : State → State)
    (h₁ : ∀ st, P st → ∃ c, c ≤ B₁ ∧ ∀ ω, ∃ n, exec w p ω n s st = some (.normal, σ st, c))
    (hM : ∀ st, P st → M (σ st)) (h₂ : ExpCost w p M t B₂) :
    ExpCost w p P (.seq s t) (B₁ + B₂ + 1) := by
  intro st hP
  obtain ⟨c, hc, hrun⟩ := h₁ st hP
  have hpt : ∀ ω, haltCost w p (.seq s t) st ω ≤ (c : ℝ≥0∞) + haltCost w p t (σ st) ω + 1 := by
    intro ω
    obtain ⟨n, hn⟩ := hrun ω
    by_cases ht : ∃ m, (exec w p ω m t (σ st)).isSome
    · obtain ⟨m, hm⟩ := ht
      obtain ⟨⟨o, st'', c'⟩, hr⟩ := Option.isSome_iff_exists.1 hm
      rw [haltCost_eq (exec_seq_normal (exec_mono (le_max_left n m) hn)
        (exec_mono (le_max_right n m) hr)), haltCost_eq hr]
      push_cast; exact le_rfl
    · have : haltCost w p t (σ st) ω = ⊤ := by unfold haltCost; rw [dite_eq_right ht]
      rw [this]; simp
  calc ∫⁻ ω, haltCost w p (.seq s t) st ω ∂coins
      ≤ ∫⁻ ω, ((c : ℝ≥0∞) + 1) + haltCost w p t (σ st) ω ∂coins :=
        lintegral_mono fun ω => (hpt ω).trans (le_of_eq (by ring))
    _ = ((c : ℝ≥0∞) + 1) + ∫⁻ ω, haltCost w p t (σ st) ω ∂coins := by
        rw [lintegral_add_left (f := fun _ => (c : ℝ≥0∞) + 1) measurable_const]; simp
    _ ≤ ((B₁ : ℝ≥0∞) + 1) + B₂ := by
        have hc' : (c : ℝ≥0∞) ≤ B₁ := by exact_mod_cast hc
        exact add_le_add (add_le_add hc' le_rfl) (h₂ _ (hM st hP))
    _ = B₁ + B₂ + 1 := by ring

/-- **Worst-case second part.** An expected-cost bound for the first part, whose every halting run
ends normally in `M`, followed by a part costing at most `B₂` from `M` for every `ω`. -/
theorem expCost_seq_det_right {P M : State → Prop} {s t : Stmt} {B₁ : ℝ≥0∞} {B₂ : ℕ}
    (h₁ : ExpCost w p P s B₁)
    (hpost : ∀ st, P st → ∀ ω n o st' c, exec w p ω n s st = some (o, st', c) →
      o = .normal ∧ M st')
    (h₂ : ∀ ω, Triple w p ω M t (fun _ _ => True) B₂) :
    ExpCost w p P (.seq s t) (B₁ + B₂ + 1) := by
  intro st hP
  have hpt : ∀ ω, haltCost w p (.seq s t) st ω ≤ haltCost w p s st ω + ((B₂ : ℝ≥0∞) + 1) := by
    intro ω
    by_cases hs : ∃ n, (exec w p ω n s st).isSome
    · obtain ⟨n, hn⟩ := hs
      obtain ⟨⟨o, st', c⟩, hr⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨rfl, hMst⟩ := hpost st hP ω n o st' c hr
      obtain ⟨m, o₂, st₂, c₂, he₂, -, hc₂⟩ := h₂ ω st' hMst
      rw [haltCost_eq (exec_seq_normal (exec_mono (le_max_left n m) hr)
        (exec_mono (le_max_right n m) he₂)), haltCost_eq hr]
      push_cast
      have : (c₂ : ℝ≥0∞) ≤ B₂ := by exact_mod_cast hc₂
      calc (c : ℝ≥0∞) + c₂ + 1 = c + (c₂ + 1) := by ring
        _ ≤ c + (B₂ + 1) := by gcongr
    · have : haltCost w p s st ω = ⊤ := by unfold haltCost; rw [dite_eq_right hs]
      rw [this]; simp
  calc ∫⁻ ω, haltCost w p (.seq s t) st ω ∂coins
      ≤ ∫⁻ ω, haltCost w p s st ω + ((B₂ : ℝ≥0∞) + 1) ∂coins := lintegral_mono hpt
    _ = ∫⁻ ω, haltCost w p s st ω ∂coins + ((B₂ : ℝ≥0∞) + 1) := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ B₁ + ((B₂ : ℝ≥0∞) + 1) := by gcongr; exact h₁ st hP
    _ = B₁ + B₂ + 1 := by ring

/-! ### Probability of a postcondition -/

variable (w p) in
/-- The event that `s` halts from `st` with a final outcome/state satisfying `Q`. -/
def postEvent (s : Stmt) (st : State) (Q : Outcome → State → Prop) : Set (ℕ → Bool) :=
  {ω | ∃ n o st' c, exec w p ω n s st = some (o, st', c) ∧ Q o st'}

/-- A postcondition guaranteed by a triple for every `ω` holds with probability one. -/
theorem prob_post_of_triple {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : ∀ ω, Triple w p ω P s Q B) {st : State} (hP : P st) :
    coins (postEvent w p s st Q)ᶜ = 0 := by
  have : (postEvent w p s st Q)ᶜ = ∅ := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    obtain ⟨n, o, st', c, he, hQ, -⟩ := h ω st hP
    exact ⟨n, o, st', c, he, hQ⟩
  rw [this, measure_empty]

/-! ### Example -/

/-- A fair bit followed by `nop` costs at most `3` in expectation. -/
theorem flip_nop_expCost (hw : 0 < w) (r : ℕ) :
    ExpCost w p (fun _ => True) (.seq (.flip r) .nop) 3 := by
  have h₁ : ExpCost w p (fun _ => True) (.flip r) 1 := by
    have := expCost_of_triple (w := w) (p := p) (P := fun _ => True) (s := .flip r)
      (Q := fun _ _ => True) (B := 1) (fun ω st _ => triple_flip r hw (fun _ _ => True) st trivial)
    simpa using this
  have hpost : ∀ st, (fun _ : State => True) st → ∀ ω n o st' c,
      exec w p ω n (.flip r) st = some (o, st', c) → o = .normal ∧ (fun _ : State => True) st' := by
    intro st _ ω n o st' c he
    refine ⟨?_, trivial⟩
    have h1 : exec w p ω 1 (.flip r) st = some (.normal,
        { st with regs := Function.update st.regs r (if ω st.pos then 1 else 0),
                  pos := st.pos + 1 }, 1) := by simp [exec, hw]
    have := exec_unique he h1
    simp only [Prod.mk.injEq] at this
    exact this.1
  have h₂ : ∀ ω, Triple w p ω (fun _ => True) .nop (fun _ _ => True) 1 :=
    fun ω st _ => triple_nop (w := w) (p := p) (ω := ω) (fun _ _ => True) st trivial
  have := expCost_seq_det_right h₁ hpost h₂
  intro st hst
  refine (this st hst).trans (le_of_eq ?_)
  norm_num

end ExactMinCut.Model

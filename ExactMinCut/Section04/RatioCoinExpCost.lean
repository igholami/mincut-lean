import Mathlib
import ExactMinCut.Model.ProbLoop
import ExactMinCut.Section04.RatioCoinProgram

/-!
# Lemma 4.1 — the ratio coin's expected cost through the program logic

Paper reference: §4.1, Lemma 4.1 ("expected constant time").

`RatioCoinProgram.lean` bounds the expected operation count of `ratioCoinProg` by `88` through a
direct computation with the iteration count of `Lemma_4_1.lean`. Here the bound is re-derived
compositionally with the rules of the program logic:

* `ratioLoop_expCost`: from any state satisfying the loop invariant, `ratioLoop` has expected
  cost `≤ 68`, by the randomized loop rule `expCost_loop` (`Model/ProbLoop.lean`): body cost
  `≤ 31` in every run, exit probability `1/2` per iteration (the fresh bit differs from the
  digit), guard size `1`: `(31 + 2) / (1/2) + 2 = 68`.
* `ratioMain_expCost`: the procedure body, from its start state, has expected cost `≤ 86`
  (three straight-line statements by `expCost_seq_det_left`, the final store and return by
  `expCost_seq_det_right`).
* `ratioCoin_expCost_call`: the call made by `run` has expected cost `≤ 88`, matching
  `ratioCoin_expected_cost`.
-/

namespace ExactMinCut.Section04

open ExactMinCut.Model MeasureTheory ExactMinCut.Probability
open scoped ENNReal

variable {w : ℕ} {x D : ℝ}

/-- The loop invariant: an iteration start, or the stopped state. -/
def RatioInv (x D : ℝ) (st₀ : State) (st : State) : Prop :=
  (∃ k, LoopInv x D st₀ k st) ∨ st.regs 1 = 0

lemma reg1_eval (st : State) : (Expr.reg 1).eval w st = some (st.regs 1) := rfl

lemma ratioInv_go {st₀ st : State} (hI : RatioInv x D st₀ st)
    (hg : (Expr.reg 1).eval w st ≠ some 0) : ∃ k, LoopInv x D st₀ k st := by
  rcases hI with h | h
  · exact h
  · exact absurd (by rw [reg1_eval, h]) hg

/-- One body run from an iteration start: normal, invariant, cost `≤ 31`. -/
lemma ratioBody_run (hw : 1 ≤ w) {st₀ st : State} {k : ℕ} (hinv : LoopInv x D st₀ k st)
    (ω : ℕ → Bool) : ∃ st' c, exec w ratioCoinProg ω 8 ratioBody st = some (.normal, st', c) ∧
      RatioInv x D st₀ st' ∧ c ≤ 31 ∧ (ω k ≠ ratioDigit x D k → st'.regs 1 = 0) := by
  by_cases hb : ω k = ratioDigit x D k
  · obtain ⟨st', c, he, hinv', hc⟩ := body_continue hw hinv hb
    exact ⟨st', c, he, Or.inl ⟨k + 1, hinv'⟩, hc, fun h => absurd hb h⟩
  · obtain ⟨st', c, he, -, h1, -, -, -, -, hc⟩ := body_stop hw hinv hb
    exact ⟨st', c, he, Or.inr h1, hc, fun _ => h1⟩

lemma coins_bit_ne (k : ℕ) (d : Bool) : coins {ω : ℕ → Bool | ω k ≠ d} = 2⁻¹ := by
  have : {ω : ℕ → Bool | ω k ≠ d} = {ω | ∀ i < 1, ω (k + i) = (fun _ => !d) i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Nat.lt_one_iff, forall_eq, add_zero]
    cases d <;> simp
  rw [this, coins_prefix_cylinder]
  simp

/-- Body runs from the invariant with nonzero guard end normally in the invariant. -/
lemma ratioPost (hw : 1 ≤ w) {st₀ : State} : ∀ st, RatioInv x D st₀ st →
    (Expr.reg 1).eval w st ≠ some 0 → ∀ ω n o st' c,
      exec w ratioCoinProg ω n ratioBody st = some (o, st', c) →
        o = .normal ∧ RatioInv x D st₀ st' := by
  intro st hI hg ω n o st' c he
  obtain ⟨k, hinv⟩ := ratioInv_go hI hg
  obtain ⟨st1, c1, he1, hI1, -, -⟩ := ratioBody_run hw hinv ω
  have := exec_unique he he1
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl, -⟩ := this
  exact ⟨rfl, hI1⟩

/-- **The ratio-coin loop through the randomized loop rule.** -/
theorem ratioLoop_expCost (hw : 1 ≤ w) (st₀ : State) :
    ExpCost w ratioCoinProg (RatioInv x D st₀) ratioLoop 68 := by
  have hrule := expCost_loop (w := w) (p := ratioCoinProg) (e := .reg 1) (body := ratioBody)
    (I := RatioInv x D st₀) (b := 31) (q := 2⁻¹)
    (fun st _ => ⟨_, reg1_eval st⟩) (ratioPost hw)
    (by
      rintro st ⟨hI, hg⟩
      obtain ⟨k, hinv⟩ := ratioInv_go hI hg
      have := expCost_of_triple (w := w) (p := ratioCoinProg)
        (P := fun s => s = st) (s := ratioBody) (Q := fun _ _ => True) (B := 31)
        (fun ω s hs => by
          subst hs
          obtain ⟨st1, c1, he1, -, hc, -⟩ := ratioBody_run hw hinv ω
          exact ⟨8, _, st1, c1, he1, trivial, hc⟩) st rfl
      simpa using this)
    (by
      intro st hI hg
      obtain ⟨k, hinv⟩ := ratioInv_go hI hg
      rw [← coins_bit_ne k (ratioDigit x D k)]
      refine measure_mono fun ω hω => ?_
      obtain ⟨st1, c1, he1, -, -, hstop⟩ := ratioBody_run hw hinv ω
      have hω' : ω k ≠ ratioDigit x D k := by
        have := hinv.pos; simpa [this] using hω
      exact ⟨8, st1, c1, he1, by rw [reg1_eval, hstop hω']⟩)
    (by simp)
  intro st hI
  refine (hrule st hI).trans (le_of_eq ?_)
  simp only [Expr.size]
  rw [ENNReal.div_eq_inv_mul, inv_inv]
  norm_num

/-- The states between the straight-line statements before the loop. -/
noncomputable def stA (x D : ℝ) : State :=
  { bodyStart x D with rregs := Function.update (bodyStart x D).rregs 0 x }

noncomputable def stB (x D : ℝ) : State :=
  { stA x D with rregs := Function.update (stA x D).rregs 1 D }

/-- **The procedure body.** Expected cost `≤ 86`. -/
theorem ratioMain_expCost (hw : 1 ≤ w) :
    ExpCost w ratioCoinProg (fun st => st = bodyStart x D) ratioMain 86 := by
  have h1 := pow_pos_one hw
  -- loop followed by the store and return
  have hLS : ExpCost w ratioCoinProg (fun st => st = preLoop x D)
      (.seq ratioLoop (.seq (.store (.const 0) (.reg 0)) (.ret (.const 1)))) (68 + 6 + 1) := by
    have hL : ExpCost w ratioCoinProg (fun st => st = preLoop x D) ratioLoop 68 := by
      rintro st rfl
      exact ratioLoop_expCost hw (preLoop x D) _ (Or.inl ⟨0, preLoop_inv⟩)
    have := expCost_seq_det_right (M := fun _ => True) (B₂ := 6) hL
      (fun _ _ _ _ _ _ _ _ => ⟨?_, trivial⟩)
      (fun ω st _ => ⟨2, _, _, 6, exec_suffix hw 0 st, trivial, le_rfl⟩)
    · simpa using this
    · rename_i st hst ω n o st' c he
      subst hst
      exact (loop_post (I := RatioInv x D (preLoop x D)) (fun st _ => ⟨_, reg1_eval st⟩)
        (ratioPost hw) n _ o st' c (Or.inl ⟨0, preLoop_inv⟩) he).1
  have hC := expCost_seq_det_left (w := w) (p := ratioCoinProg)
    (P := fun st => st = stB x D) (M := fun st => st = preLoop x D) (B₁ := 2)
    (s := .assign 1 (.const 1)) (fun _ => preLoop x D)
    (fun st hst => ⟨2, le_rfl, fun ω => ⟨1, by
      subst hst; simp [exec, Expr.eval, h1, Expr.size]; rfl⟩⟩)
    (fun _ _ => rfl) hLS
  have hB := expCost_seq_det_left (w := w) (p := ratioCoinProg)
    (P := fun st => st = stA x D) (M := fun st => st = stB x D) (B₁ := 3)
    (s := .rassign 1 (.load (.const 1))) (fun _ => stB x D)
    (fun st hst => ⟨3, le_rfl, fun ω => ⟨1, by
      subst hst; simp [exec, RExpr.eval, Expr.eval, h1, RExpr.size, Expr.size, stB, stA,
        bodyStart, ratioInput, Input.init]⟩⟩)
    (fun _ _ => rfl) hC
  have hA := expCost_seq_det_left (w := w) (p := ratioCoinProg)
    (P := fun st => st = bodyStart x D) (M := fun st => st = stA x D) (B₁ := 3)
    (s := .rassign 0 (.load (.const 0))) (fun _ => stA x D)
    (fun st hst => ⟨3, le_rfl, fun ω => ⟨1, by
      subst hst; simp [exec, RExpr.eval, Expr.eval, RExpr.size, Expr.size, stA,
        bodyStart, ratioInput, Input.init]⟩⟩)
    (fun _ _ => rfl) hB
  intro st hst
  refine (hA st hst).trans (le_of_eq ?_)
  norm_num

/-- **The call made by `run`.** Expected cost `≤ 88`. -/
theorem ratioCoin_expCost_call (hw : 1 ≤ w) :
    ∫⁻ ω, haltCost w ratioCoinProg (.call 0 0 [.const 0]) (ratioInput x D).init ω ∂coins ≤ 88 := by
  have h0' : 0 < 2 ^ w := by positivity
  have hpt : ∀ ω, haltCost w ratioCoinProg (.call 0 0 [.const 0]) (ratioInput x D).init ω ≤
      haltCost w ratioCoinProg ratioMain (bodyStart x D) ω + 2 := by
    intro ω
    by_cases hs : ∃ n, (exec w ratioCoinProg ω n ratioMain (bodyStart x D)).isSome
    · obtain ⟨n, hn⟩ := hs
      obtain ⟨⟨o, st', c⟩, hr⟩ := Option.isSome_iff_exists.1 hn
      have hcall : ∃ st'', exec w ratioCoinProg ω (n + 1) (.call 0 0 [.const 0])
          (ratioInput x D).init = some (.normal, st'', 1 + c + 1) := by
        rw [exec_call_eq]
        simp only [evalArgs, Expr.eval, h0', ite_true, ratioCoinProg, List.getElem?_cons_zero]
        erw [hr]
        simp [argsSize, Expr.size]
      obtain ⟨st'', hcall⟩ := hcall
      rw [haltCost_eq hcall, haltCost_eq hr]
      push_cast
      exact le_of_eq (by ring)
    · have : haltCost w ratioCoinProg ratioMain (bodyStart x D) ω = ⊤ := by
        unfold haltCost; rw [dite_eq_right hs]
      rw [this]; simp
  calc ∫⁻ ω, haltCost w ratioCoinProg (.call 0 0 [.const 0]) (ratioInput x D).init ω ∂coins
      ≤ ∫⁻ ω, haltCost w ratioCoinProg ratioMain (bodyStart x D) ω + 2 ∂coins :=
        lintegral_mono hpt
    _ = ∫⁻ ω, haltCost w ratioCoinProg ratioMain (bodyStart x D) ω ∂coins + 2 := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ 86 + 2 := by gcongr; exact ratioMain_expCost hw _ rfl
    _ = 88 := by norm_num

end ExactMinCut.Section04

import Mathlib
import ExactMinCut.Section09.CountSamplerProgram

/-!
# Syntactic frames for the §8.3 recovery programs: stream position and real memory

Two syntactic facts about the machine (`Model/Machine.lean`), used by `RecoverProgram.lean`:

* `exec_pos`: a statement with no `flip` and no `call` leaves the stream position unchanged;
* `exec_rmem`: a statement with no `rstore` and no `call` leaves the real memory unchanged.

`Run.pos_eq`, `Run.rmem_eq` state them for normal runs, and `run_of_triple` turns a cost-annotated
triple from an exact pre-state into a run.
-/

namespace ExactMinCut.Section08.RecoverFrame

open ExactMinCut.Model ExactMinCut.Section09.CountSamplerProgram

variable {w : ℕ} {p : Program}

/-- No `flip`, no `call`. -/
def NoFl : Stmt → Prop
  | .flip _ => False
  | .call _ _ _ => False
  | .seq s t => NoFl s ∧ NoFl t
  | .cond _ s t => NoFl s ∧ NoFl t
  | .loop _ b => NoFl b
  | _ => True

/-- No `rstore`, no `call`. -/
def NoRs : Stmt → Prop
  | .rstore _ _ => False
  | .call _ _ _ => False
  | .seq s t => NoRs s ∧ NoRs t
  | .cond _ s t => NoRs s ∧ NoRs t
  | .loop _ b => NoRs b
  | _ => True

/-- **No flip, no call: the stream position is unchanged.** -/
theorem exec_pos {ω : ℕ → Bool} : ∀ (n : ℕ) (s : Stmt) (st : State)
    (o : Outcome) (st' : State) (c : ℕ), exec w p ω n s st = some (o, st', c) → NoFl s →
    st'.pos = st.pos := by
  intro n
  induction n with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ n ih =>
    intro s st o st' c h hok
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | assign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
    | rassign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | call r f args => exact absurd hok (by simp [NoFl])
    | flip r => exact absurd hok (by simp [NoFl])
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
    | seq s t =>
      simp only [NoFl] at hok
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
          exact (ih t st1 _ _ _ h2 hok.2).trans (ih s st _ _ _ h1 hok.1)
    | cond e s t =>
      simp only [NoFl] at hok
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
      have hokb : NoFl b := hok
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; rfl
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
              exact (ih (.loop e b) st1 _ _ _ h2 hok).trans (ih b st _ _ _ h1 hokb)

/-- **No rstore, no call: the real memory is unchanged.** -/
theorem exec_rmem {ω : ℕ → Bool} : ∀ (n : ℕ) (s : Stmt) (st : State)
    (o : Outcome) (st' : State) (c : ℕ), exec w p ω n s st = some (o, st', c) → NoRs s →
    st'.rmem = st.rmem := by
  intro n
  induction n with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ n ih =>
    intro s st o st' c h hok
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | assign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
    | rassign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | rstore a e => exact absurd hok (by simp [NoRs])
    | call r f args => exact absurd hok (by simp [NoRs])
    | flip r =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
    | seq s t =>
      simp only [NoRs] at hok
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
          exact (ih t st1 _ _ _ h2 hok.2).trans (ih s st _ _ _ h1 hok.1)
    | cond e s t =>
      simp only [NoRs] at hok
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
      have hokb : NoRs b := hok
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; rfl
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
              exact (ih (.loop e b) st1 _ _ _ h2 hok).trans (ih b st _ _ _ h1 hokb)

lemma Run.pos_eq {s : Stmt} {st st' : State} {ω : ℕ → Bool} {c : ℕ}
    (h : Run w p s st ω st' c) (hs : NoFl s) : st'.pos = st.pos := by
  obtain ⟨n, e⟩ := h; exact exec_pos n s st _ _ _ e hs

lemma Run.rmem_eq {s : Stmt} {st st' : State} {ω : ℕ → Bool} {c : ℕ}
    (h : Run w p s st ω st' c) (hs : NoRs s) : st'.rmem = st.rmem := by
  obtain ⟨n, e⟩ := h; exact exec_rmem n s st _ _ _ e hs

/-- A triple with normal outcome, from an exact pre-state, gives a run. -/
lemma run_of_triple {ω : ℕ → Bool} {P : State → Prop} {s : Stmt} {R : State → Prop} {B : ℕ}
    {st : State} (h : Triple w p ω P s (fun o st' => o = .normal ∧ R st') B) (hP : P st) :
    ∃ st' c, Run w p s st ω st' c ∧ R st' ∧ c ≤ B := by
  obtain ⟨n, o, st', c, he, ⟨rfl, hR⟩, hc⟩ := h st hP
  exact ⟨st', c, ⟨n, he⟩, hR, hc⟩

end ExactMinCut.Section08.RecoverFrame

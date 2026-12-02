import Mathlib
import ExactMinCut.Section10.DepthInterface
import ExactMinCut.Section10.LevelFull

/-!
# A precondition-relative memory frame for `levelAll` and the depth program

`DepthRun.Preserves` quantifies over *all* start states, but the store addresses of the level
programs are relative to registers loaded from the input state (for example the slot sampler
stores at `r17 + k` with `r17 = H` given by `SlotIn`). This file gives a frame that only needs a
lower bound on some registers at the start, and checks it by a small flow-sensitive static
analysis.

* **The analysis `flow`.** An abstract state is a list `K` of pairs `(r, k)` meaning "register `r`
  holds at least `k`". Assignments `r := e` record a bound when `e` leads with a known register
  (`r' + …`) or with a constant (`k + …`); every store address must lead with a known register or
  a constant, and the lead's bound is recorded in a list of *needs*. Conditionals and loops keep
  only the entries of registers that the branches/body change by self-increments (`selfOnly`).
  `flow` is a computable function on the program syntax.
* **Soundness (`flow_sound`).** If `flow K s = some (ns, K')`, every need is `≥ L`, and the start
  state satisfies `K`, then a halting run changes no word memory below `L`, and a normal end
  satisfies `K'`.
* **`PreservesFrom`.** Halting runs from states satisfying `P` relate by `R`; it composes along
  `seq` when the first stage establishes the second's precondition (`preservesFrom_seq`).
* **`levelAll` (`levelAll_needs`, `levelAll_frame`).** The needs are computed on a tagged
  numeral instance by kernel evaluation and transferred by parametricity (`flow_mapS`). From any state with `H ≤ regs 17`, every
  halting run of `levelAll` leaves memory below `L` unchanged, for every `L` below the layout
  constants `H, Ev, REC, P, A, T, Z, Lab, Mp, Nl, Q`.
* **Closed stages and the depth program.** A stage is *closed* at `L` if `flow [] s` succeeds with
  all needs `≥ L`; then it satisfies the unconditional `Preserves` below `L` (`preserves_of_closed`).
  `levelC = (r17 := H); levelAll`, `copyStage` and `liftStage` are closed
  (`levelC_closed`, `copyStage_closed`, `liftStage_closed`); hence the depth program with closed
  stages preserves memory below `L` (`depth_preserves`), which instantiates
  `DepthInterface.lift_run_of_frame` (`lift_run_closed`).

Not covered: the base program is a parameter and must itself be closed (a hypothesis), and
`levelC` adds the assignment `r17 := H` in front of `levelAll` (it re-establishes `SlotIn`'s
`r17 = H`; `levelAll_run` is not restated for `levelC`).
-/

namespace ExactMinCut.Section10.LevelFrame

open ExactMinCut.Model ExactMinCut.Section10.DepthRun

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-! ### Leads -/

/-- The leading constant of an expression: `k`, `k + _` or `(k + _) + _`. -/
def cLead : Expr → Option ℕ
  | .const k => some k
  | .bin .add (.const k) _ => some k
  | .bin .add (.bin .add (.const k) _) _ => some k
  | _ => none

lemma const_eval {k x : ℕ} {st : State} (h : (Expr.const k).eval w st = some x) : x = k := by
  simp only [Expr.eval] at h
  split_ifs at h
  · simp only [Option.some.injEq] at h; omega

lemma cLead_le (st : State) {e : Expr} {k x : ℕ} (h : cLead e = some k)
    (he : e.eval w st = some x) : k ≤ x := by
  match e, h, he with
  | .const k', h, he =>
    simp only [cLead, Option.some.injEq] at h; subst h
    exact (const_eval he).ge
  | .bin .add (.const k') b, h, he =>
    simp only [cLead, Option.some.injEq] at h; subst h
    obtain ⟨y, hy, hyx⟩ := Section08.RunProgram.eval_add_le st he
    exact (const_eval hy).ge.trans hyx
  | .bin .add (.bin .add (.const k') b) c, h, he =>
    simp only [cLead, Option.some.injEq] at h; subst h
    obtain ⟨y, hy, hyx⟩ := Section08.RunProgram.eval_add_le st he
    obtain ⟨z, hz, hzy⟩ := Section08.RunProgram.eval_add_le st hy
    exact (const_eval hz).ge.trans (hzy.trans hyx)

/-! ### Abstract states -/

/-- The abstract state: for every entry `(r, ks)`, register `r` holds at least one of the bounds
`ks`. -/
def Sat (K : List (ℕ × List ℕ)) (st : State) : Prop :=
  ∀ q ∈ K, ∃ k ∈ q.2, k ≤ st.regs q.1

lemma mem_of_lookup {K : List (ℕ × List ℕ)} {r : ℕ} {ks : List ℕ}
    (h : K.lookup r = some ks) : (r, ks) ∈ K := by
  induction K with
  | nil => simp at h
  | cons a K ih =>
    obtain ⟨a1, a2⟩ := a
    by_cases hr : r = a1
    · subst hr
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; simp
    · have : (r == a1) = false := by simpa using hr
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Forget register `r`. -/
def kill (r : ℕ) (K : List (ℕ × List ℕ)) : List (ℕ × List ℕ) := K.filter fun q => q.1 != r

lemma sat_update_kill {K : List (ℕ × List ℕ)} {st : State} (hK : Sat K st) (r v : ℕ) :
    Sat (kill r K) { st with regs := Function.update st.regs r v } := by
  intro q hq
  simp only [kill, List.mem_filter, bne_iff_ne, ne_eq] at hq
  obtain ⟨hq, hne⟩ := hq
  simp only [Function.update_of_ne hne]
  exact hK q hq

/-- The bounds of an expression's lead: a known register or a constant. -/
def newEntry (K : List (ℕ × List ℕ)) (e : Expr) : Option (List ℕ) :=
  match Section08.RunProgram.lead e with
  | some r' => K.lookup r'
  | none => (cLead e).map fun k => [k]

lemma newEntry_le {K : List (ℕ × List ℕ)} {st : State} (hK : Sat K st) {e : Expr} {ks : List ℕ}
    {x : ℕ} (h : newEntry K e = some ks) (he : e.eval w st = some x) : ∃ k ∈ ks, k ≤ x := by
  unfold newEntry at h
  split at h
  · rename_i r' hl
    obtain ⟨k, hk, hkr⟩ := hK _ (mem_of_lookup h)
    exact ⟨k, hk, hkr.trans (Section08.RunProgram.lead_le st hl he)⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    exact ⟨k, by simp, cLead_le st hk he⟩

/-- The abstract assignment. -/
def assignK (K : List (ℕ × List ℕ)) (r : ℕ) (e : Expr) : List (ℕ × List ℕ) :=
  match newEntry K e with
  | some ks => (r, ks) :: kill r K
  | none => kill r K

lemma sat_assign {K : List (ℕ × List ℕ)} {st : State} (hK : Sat K st) {r : ℕ} {e : Expr} {v : ℕ}
    (he : e.eval w st = some v) :
    Sat (assignK K r e) { st with regs := Function.update st.regs r v } := by
  unfold assignK
  split
  · rename_i ks hks
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · simp only [Function.update_self]
      exact newEntry_le hK hks he
    · exact sat_update_kill hK r v q hq
  · exact sat_update_kill hK r v

/-! ### Monotone registers -/

/-- Every change of register `r` in `s` is a self-increment `r := r + …`. -/
def selfOnly (r : ℕ) : Stmt → Bool
  | .assign r' e => (r' != r) || (Section08.RunProgram.lead e == some r)
  | .flip r' => r' != r
  | .seq s t => selfOnly r s && selfOnly r t
  | .cond _ s t => selfOnly r s && selfOnly r t
  | .loop _ b => selfOnly r b
  | .call _ _ _ => false
  | _ => true

theorem selfOnly_mono (r : ℕ) : ∀ (N : ℕ) (s : Stmt) (st : State) (o : Outcome) (st' : State)
    (c : ℕ), exec w p ω N s st = some (o, st', c) → selfOnly r s = true →
    st.regs r ≤ st'.regs r := by
  intro N
  induction N with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ N ih =>
    intro s st o st' c h hs
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; exact le_rfl
    | assign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · rename_i v hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        by_cases hr : r = r'
        · subst hr
          simp only [selfOnly, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hs
          simp only [Function.update_self]
          exact Section08.RunProgram.lead_le st hs hv
        · simp [Function.update_of_ne hr]
    | rassign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact le_rfl
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact le_rfl
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact le_rfl
      · simp at h
    | flip r' =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        have : r ≠ r' := by
          intro hh; subst hh; simp [selfOnly] at hs
        simp [Function.update_of_ne this]
      · simp at h
    | seq s t =>
      simp only [selfOnly, Bool.and_eq_true] at hs
      rw [ExactMinCut.Model.exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hs.1
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          exact (ih s st _ _ _ h1 hs.1).trans (ih t st1 _ _ _ h2 hs.2)
    | cond e s t =>
      simp only [selfOnly, Bool.and_eq_true] at hs
      rw [ExactMinCut.Model.exec_cond_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split at h
        · simp at h
        · rename_i o1 st1 c1 h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hs.2
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hs.1
    | loop e b =>
      have hsb : selfOnly r b = true := hs
      rw [ExactMinCut.Model.exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; exact le_rfl
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ h1 hsb
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              exact (ih b st _ _ _ h1 hsb).trans (ih (.loop e b) st1 _ _ _ h2 hs)
    | call r' f args => simp [selfOnly] at hs
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact le_rfl

/-! ### Lead registers of assignments -/

/-- The registers that lead the assignments to `r` in `s` (self-leads omitted), or `none` if
some change of `r` has no register lead. -/
def leadsOf (r : ℕ) : Stmt → Option (List ℕ)
  | .assign r' e =>
    if r' = r then
      match Section08.RunProgram.lead e with
      | some x => if x = r then some [] else some [x]
      | none => none
    else some []
  | .flip r' => if r' = r then none else some []
  | .seq s t =>
    match leadsOf r s, leadsOf r t with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | .cond _ s t =>
    match leadsOf r s, leadsOf r t with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | .loop _ b => leadsOf r b
  | .call _ _ _ => none
  | _ => some []

lemma leadsOf_seq {r : ℕ} {s t : Stmt} {S : List ℕ} (h : leadsOf r (.seq s t) = some S) :
    ∃ a b, leadsOf r s = some a ∧ leadsOf r t = some b ∧ S = a ++ b := by
  simp only [leadsOf] at h
  split at h
  · rename_i a b ha hb
    simp only [Option.some.injEq] at h
    exact ⟨a, b, ha, hb, h.symm⟩
  · simp at h

lemma leadsOf_cond {r : ℕ} {e : Expr} {s t : Stmt} {S : List ℕ}
    (h : leadsOf r (.cond e s t) = some S) :
    ∃ a b, leadsOf r s = some a ∧ leadsOf r t = some b ∧ S = a ++ b := by
  simp only [leadsOf] at h
  split at h
  · rename_i a b ha hb
    simp only [Option.some.injEq] at h
    exact ⟨a, b, ha, hb, h.symm⟩
  · simp at h

/-- **Lead monotonicity.** If the changes of `r` lead with `r` itself or with registers of `S`,
and those only grow, then at the end `r` is at least its start value or at least the start
value of some register of `S`. -/
theorem leads_mono (r : ℕ) : ∀ (N : ℕ) (s : Stmt) (st : State) (o : Outcome) (st' : State)
    (c : ℕ) (S : List ℕ), exec w p ω N s st = some (o, st', c) → leadsOf r s = some S →
    (∀ x ∈ S, selfOnly x s = true) →
    st.regs r ≤ st'.regs r ∨ ∃ x ∈ S, st.regs x ≤ st'.regs r := by
  intro N
  induction N with
  | zero => intro s st o st' c S h; simp [exec] at h
  | succ N ih =>
    intro s st o st' c S h hS hself
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; exact Or.inl le_rfl
    | assign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · rename_i v hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        by_cases hr : r' = r
        · subst hr
          simp only [leadsOf, ↓reduceIte] at hS
          split at hS
          · rename_i x hx
            simp only [Function.update_self]
            by_cases hxr : x = r'
            · subst hxr
              exact Or.inl (Section08.RunProgram.lead_le st hx hv)
            · simp only [hxr, ↓reduceIte, Option.some.injEq] at hS
              subst hS
              exact Or.inr ⟨x, by simp, Section08.RunProgram.lead_le st hx hv⟩
          · simp at hS
        · left; simp [Function.update_of_ne (Ne.symm hr)]
    | rassign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact Or.inl le_rfl
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact Or.inl le_rfl
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact Or.inl le_rfl
      · simp at h
    | flip r' =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        by_cases hr : r' = r
        · subst hr; simp [leadsOf] at hS
        · left; simp [Function.update_of_ne (Ne.symm hr)]
      · simp at h
    | seq s t =>
      obtain ⟨a, b, ha, hb, rfl⟩ := leadsOf_seq hS
      have hsa : ∀ x ∈ a ++ b, selfOnly x s = true ∧ selfOnly x t = true := fun x hx => by
        simpa [selfOnly] using hself x hx
      rw [ExactMinCut.Model.exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        rcases ih s st _ _ _ a h1 ha (fun x hx => (hsa x (List.mem_append_left _ hx)).1) with
          h | ⟨x, hx, hle⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_append_left _ hx, hle⟩
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          have h2' := ih t st1 _ _ _ b h2 hb (fun x hx => (hsa x (List.mem_append_right _ hx)).2)
          have hgrowS : ∀ y ∈ b, st.regs y ≤ st1.regs y := fun y hy =>
            selfOnly_mono y N s st _ _ _ h1 (hsa y (List.mem_append_right _ hy)).1
          rcases ih s st _ _ _ a h1 ha (fun x hx => (hsa x (List.mem_append_left _ hx)).1) with
            h1' | ⟨x, hx, hle⟩
          · rcases h2' with h2' | ⟨y, hy, hle'⟩
            · exact Or.inl (h1'.trans h2')
            · exact Or.inr ⟨y, List.mem_append_right _ hy, (hgrowS y hy).trans hle'⟩
          · rcases h2' with h2' | ⟨y, hy, hle'⟩
            · exact Or.inr ⟨x, List.mem_append_left _ hx, hle.trans h2'⟩
            · exact Or.inr ⟨y, List.mem_append_right _ hy, (hgrowS y hy).trans hle'⟩
    | cond e s t =>
      obtain ⟨a, b, ha, hb, rfl⟩ := leadsOf_cond hS
      have hsa : ∀ x ∈ a ++ b, selfOnly x s = true ∧ selfOnly x t = true := fun x hx => by
        simpa [selfOnly] using hself x hx
      rw [ExactMinCut.Model.exec_cond_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split at h
        · simp at h
        · rename_i o1 st1 c1 h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at h1
            rcases ih t st _ _ _ b h1 hb (fun x hx => (hsa x (List.mem_append_right _ hx)).2) with
              h | ⟨x, hx, hle⟩
            · exact Or.inl h
            · exact Or.inr ⟨x, List.mem_append_right _ hx, hle⟩
          · simp only [hv, ↓reduceIte] at h1
            rcases ih s st _ _ _ a h1 ha (fun x hx => (hsa x (List.mem_append_left _ hx)).1) with
              h | ⟨x, hx, hle⟩
            · exact Or.inl h
            · exact Or.inr ⟨x, List.mem_append_left _ hx, hle⟩
    | loop e b =>
      have hSb : leadsOf r b = some S := hS
      have hselfb : ∀ x ∈ S, selfOnly x b = true := hself
      rw [ExactMinCut.Model.exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; exact Or.inl le_rfl
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ S h1 hSb hselfb
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              have hgrowS : ∀ y ∈ S, st.regs y ≤ st1.regs y := fun y hy =>
                selfOnly_mono y N b st _ _ _ h1 (hselfb y hy)
              rcases ih b st _ _ _ S h1 hSb hselfb with h1' | ⟨x, hx, hle⟩
              · rcases ih (.loop e b) st1 _ _ _ S h2 hS hself with h2' | ⟨y, hy, hle'⟩
                · exact Or.inl (h1'.trans h2')
                · exact Or.inr ⟨y, hy, (hgrowS y hy).trans hle'⟩
              · rcases ih (.loop e b) st1 _ _ _ S h2 hS hself with h2' | ⟨y, hy, hle'⟩
                · exact Or.inr ⟨x, hx, hle.trans h2'⟩
                · exact Or.inr ⟨y, hy, (hgrowS y hy).trans hle'⟩
    | call r' f args => simp [leadsOf] at hS
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact Or.inl le_rfl

lemma leadsOf_of_selfOnly (x : ℕ) : ∀ s : Stmt, selfOnly x s = true → leadsOf x s = some []
  | .nop, _ => rfl
  | .assign r' e, h => by
    simp only [selfOnly, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    simp only [leadsOf]
    by_cases hr : r' = x
    · simp only [hr, ↓reduceIte]
      rcases h with h | h
      · exact absurd hr h
      · simp [h]
    · simp [hr]
  | .rassign _ _, _ => rfl
  | .store _ _, _ => rfl
  | .rstore _ _, _ => rfl
  | .flip r', h => by
    simp only [selfOnly, bne_iff_ne, ne_eq] at h
    simp [leadsOf, h]
  | .seq s t, h => by
    simp only [selfOnly, Bool.and_eq_true] at h
    simp [leadsOf, leadsOf_of_selfOnly x s h.1, leadsOf_of_selfOnly x t h.2]
  | .cond _ s t, h => by
    simp only [selfOnly, Bool.and_eq_true] at h
    simp [leadsOf, leadsOf_of_selfOnly x s h.1, leadsOf_of_selfOnly x t h.2]
  | .loop _ b, h => leadsOf_of_selfOnly x b h
  | .call _ _ _, h => by simp [selfOnly] at h
  | .ret _, _ => rfl

/-! ### Joins -/

/-- Look up the bounds of every register of a list and concatenate them. -/
def lookAll (K : List (ℕ × List ℕ)) : List ℕ → Option (List ℕ)
  | [] => some []
  | x :: xs =>
    match K.lookup x, lookAll K xs with
    | some v, some u => some (v ++ u)
    | _, _ => none

lemma lookAll_mem {K : List (ℕ × List ℕ)} : ∀ {S : List ℕ} {ks : List ℕ}, lookAll K S = some ks →
    ∀ x ∈ S, ∃ v, K.lookup x = some v ∧ ∀ k ∈ v, k ∈ ks
  | [], _, _, x, hx => by simp at hx
  | y :: ys, ks, h, x, hx => by
    simp only [lookAll] at h
    split at h
    · rename_i v u hv hu
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨v, hv, fun k hk => List.mem_append_left _ hk⟩
      · obtain ⟨v', hv', hsub⟩ := lookAll_mem hu x hx
        exact ⟨v', hv', fun k hk => List.mem_append_right _ (hsub k hk)⟩
    · simp at h

/-- The abstract state after a statement that may change registers: an entry `(r, ks)` survives,
extended by the bounds of its lead registers, if every change of `r` leads with `r` or with
registers that only grow. -/
def joinPost (K : List (ℕ × List ℕ)) (s : Stmt) : List (ℕ × List ℕ) :=
  K.filterMap fun q =>
    match leadsOf q.1 s with
    | some S =>
      if S.all (fun x => selfOnly x s) then
        match lookAll K S with
        | some ks => some (q.1, q.2 ++ ks)
        | none => none
      else none
    | none => none

lemma mem_joinPost {K : List (ℕ × List ℕ)} {s : Stmt} {q : ℕ × List ℕ} (hq : q ∈ joinPost K s) :
    ∃ ks0 S ks, (q.1, ks0) ∈ K ∧ leadsOf q.1 s = some S ∧ (∀ x ∈ S, selfOnly x s = true) ∧
      lookAll K S = some ks ∧ q.2 = ks0 ++ ks := by
  simp only [joinPost, List.mem_filterMap] at hq
  obtain ⟨⟨r, ks0⟩, hmem, hf⟩ := hq
  simp only at hf
  split at hf
  · rename_i S hS
    split_ifs at hf with hall
    split at hf
    · rename_i ks hks
      simp only [Option.some.injEq] at hf
      subst hf
      refine ⟨ks0, S, ks, hmem, hS, fun x hx => ?_, hks, rfl⟩
      simpa using (List.all_eq_true.1 hall) x hx
    · simp at hf
  · simp at hf

lemma joinPost_self_mem {K : List (ℕ × List ℕ)} {s : Stmt} {x : ℕ} {v : List ℕ}
    (hx : (x, v) ∈ K) (hs : selfOnly x s = true) : (x, v) ∈ joinPost K s := by
  simp only [joinPost, List.mem_filterMap]
  refine ⟨(x, v), hx, ?_⟩
  simp [leadsOf_of_selfOnly x s hs, lookAll]

lemma sat_joinPost_start {K : List (ℕ × List ℕ)} {s : Stmt} {st : State} (hK : Sat K st) :
    Sat (joinPost K s) st := by
  intro q hq
  obtain ⟨ks0, S, ks, hmem, -, -, -, hq2⟩ := mem_joinPost hq
  obtain ⟨k, hk, hle⟩ := hK _ hmem
  exact ⟨k, by rw [hq2]; exact List.mem_append_left _ hk, hle⟩

/-- After a statement `t` whose changes are covered by those of `s`, the join holds. -/
lemma sat_joinPost_step {K : List (ℕ × List ℕ)} {s : Stmt} {st st' : State}
    (hK : Sat (joinPost K s) st)
    (hgrow : ∀ r S, leadsOf r s = some S → (∀ x ∈ S, selfOnly x s = true) →
      st.regs r ≤ st'.regs r ∨ ∃ x ∈ S, st.regs x ≤ st'.regs r) :
    Sat (joinPost K s) st' := by
  intro q hq
  obtain ⟨ks0, S, ks, hmem, hS, hself, hks, hq2⟩ := mem_joinPost hq
  rcases hgrow q.1 S hS hself with hle | ⟨x, hx, hle⟩
  · obtain ⟨k, hk, hk'⟩ := hK q hq
    exact ⟨k, hk, hk'.trans hle⟩
  · obtain ⟨v, hv, hsub⟩ := lookAll_mem hks x hx
    have hxv := joinPost_self_mem (mem_of_lookup hv) (hself x hx)
    obtain ⟨k, hk, hk'⟩ := hK _ hxv
    exact ⟨k, by rw [hq2]; exact List.mem_append_right _ (hsub k hk), hk'.trans hle⟩

/-! ### The analysis -/

/-- **The flow analysis.** Returns the needs (bounds that must be `≥ L`) and the abstract state
after a normal end, or `none` if some store address has no known lead. -/
def flow (K : List (ℕ × List ℕ)) : Stmt → Option (List ℕ × List (ℕ × List ℕ))
  | .nop => some ([], K)
  | .assign r e => some ([], assignK K r e)
  | .rassign _ _ => some ([], K)
  | .store a _ => (newEntry K a).map fun ks => (ks, K)
  | .rstore _ _ => some ([], K)
  | .flip r => some ([], kill r K)
  | .seq s t =>
    match flow K s with
    | none => none
    | some (n1, K1) =>
      match flow K1 t with
      | none => none
      | some (n2, K2) => some (n1 ++ n2, K2)
  | .cond _ s t =>
    match flow K s, flow K t with
    | some (n1, _), some (n2, _) => some (n1 ++ n2, joinPost K (.seq s t))
    | _, _ => none
  | .loop _ b =>
    match flow (joinPost K b) b with
    | some (n, _) => some (n, joinPost K b)
    | none => none
  | .call _ _ _ => none
  | .ret _ => some ([], K)

/-- **Soundness of the flow analysis.** -/
theorem flow_sound (L : ℕ) : ∀ (N : ℕ) (s : Stmt) (st : State) (o : Outcome) (st' : State)
    (c : ℕ) (K : List (ℕ × List ℕ)) (ns : List ℕ) (K' : List (ℕ × List ℕ)),
    exec w p ω N s st = some (o, st', c) → flow K s = some (ns, K') → (∀ k ∈ ns, L ≤ k) →
    Sat K st → (o = .normal → Sat K' st') ∧ ∀ x, x < L → st'.mem x = st.mem x := by
  intro N
  induction N with
  | zero => intro s st o st' c K ns K' h; simp [exec] at h
  | succ N ih =>
    intro s st o st' c K ns K' h hf hns hK
    cases s with
    | nop =>
      simp only [flow, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl⟩ := hf
      simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨fun _ => hK, fun _ _ => rfl⟩
    | assign r e =>
      simp only [flow, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl⟩ := hf
      simp only [exec] at h
      split at h
      · simp at h
      · rename_i v hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨fun _ => sat_assign hK hv, fun _ _ => rfl⟩
    | rassign r e =>
      simp only [flow, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl⟩ := hf
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨fun _ q hq => hK q hq, fun _ _ => rfl⟩
    | store a e =>
      simp only [flow, Option.map_eq_some_iff, Prod.mk.injEq] at hf
      obtain ⟨ks, hks, rfl, rfl⟩ := hf
      simp only [exec] at h
      split at h
      · rename_i x v ha hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        obtain ⟨k, hk, hkx⟩ := newEntry_le hK hks ha
        have hLk := hns k hk
        refine ⟨fun _ q hq => hK q hq, fun y hy => ?_⟩
        have : y ≠ x := by omega
        simp [Function.update_of_ne this]
      · simp at h
    | rstore a e =>
      simp only [flow, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl⟩ := hf
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨fun _ q hq => hK q hq, fun _ _ => rfl⟩
      · simp at h
    | flip r =>
      simp only [flow, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl⟩ := hf
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        refine ⟨fun _ => ?_, fun _ _ => rfl⟩
        have := sat_update_kill hK r (if ω st.pos then 1 else 0)
        intro q hq
        exact this q hq
      · simp at h
    | seq s t =>
      simp only [flow] at hf
      split at hf
      · simp at hf
      · rename_i n1 K1 hf1
        split at hf
        · simp at hf
        · rename_i n2 K2 hf2
          simp only [Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          have hns1 : ∀ k ∈ n1, L ≤ k := fun k hk => hns k (List.mem_append_left _ hk)
          have hns2 : ∀ k ∈ n2, L ≤ k := fun k hk => hns k (List.mem_append_right _ hk)
          rw [ExactMinCut.Model.exec_seq_eq] at h
          split at h
          · simp at h
          · rename_i v st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            exact ⟨(fun h => by cases h), (ih s st _ _ _ K n1 K1 h1 hf1 hns1 hK).2⟩
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              obtain ⟨hK1, hm1⟩ := ih s st _ _ _ K n1 K1 h1 hf1 hns1 hK
              obtain ⟨hK2, hm2⟩ := ih t st1 _ _ _ K1 n2 K2 h2 hf2 hns2 (hK1 rfl)
              exact ⟨hK2, fun x hx => (hm2 x hx).trans (hm1 x hx)⟩
    | cond e s t =>
      simp only [flow] at hf
      split at hf
      · rename_i n1 K1 n2 K2 hf1 hf2
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        have hns1 : ∀ k ∈ n1, L ≤ k := fun k hk => hns k (List.mem_append_left _ hk)
        have hns2 : ∀ k ∈ n2, L ≤ k := fun k hk => hns k (List.mem_append_right _ hk)
        rw [ExactMinCut.Model.exec_cond_eq] at h
        split at h
        · simp at h
        · rename_i v _
          split at h
          · simp at h
          · rename_i o1 st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            have hJ := sat_joinPost_start (s := .seq s t) hK
            by_cases hv : v = 0
            · simp only [hv, ↓reduceIte] at h1
              refine ⟨fun _ => sat_joinPost_step hJ fun r S hS hself => ?_,
                (ih t st _ _ _ K n2 K2 h1 hf2 hns2 hK).2⟩
              obtain ⟨a, b, -, hb, rfl⟩ := leadsOf_seq hS
              rcases leads_mono r N t st _ _ _ b h1 hb (fun x hx => by
                  have h' := hself x (List.mem_append_right _ hx)
                  simp only [selfOnly, Bool.and_eq_true] at h'; exact h'.2) with
                h | ⟨x, hx, hle⟩
              · exact Or.inl h
              · exact Or.inr ⟨x, List.mem_append_right _ hx, hle⟩
            · simp only [hv, ↓reduceIte] at h1
              refine ⟨fun _ => sat_joinPost_step hJ fun r S hS hself => ?_,
                (ih s st _ _ _ K n1 K1 h1 hf1 hns1 hK).2⟩
              obtain ⟨a, b, ha, -, rfl⟩ := leadsOf_seq hS
              rcases leads_mono r N s st _ _ _ a h1 ha (fun x hx => by
                  have h' := hself x (List.mem_append_left _ hx)
                  simp only [selfOnly, Bool.and_eq_true] at h'; exact h'.1) with
                h | ⟨x, hx, hle⟩
              · exact Or.inl h
              · exact Or.inr ⟨x, List.mem_append_left _ hx, hle⟩
      · simp at hf
    | loop e b =>
      simp only [flow] at hf
      split at hf
      · rename_i n Kb hfb
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        have hKI := sat_joinPost_start (s := b) hK
        -- loop invariant: `Sat (joinPost K b)` at every iteration start
        have key : ∀ (M : ℕ) (st0 : State) (o' : Outcome) (st2 : State) (c' : ℕ), M ≤ N + 1 →
            exec w p ω M (.loop e b) st0 = some (o', st2, c') → Sat (joinPost K b) st0 →
            (o' = .normal → Sat (joinPost K b) st2) ∧ ∀ x, x < L → st2.mem x = st0.mem x := by
          intro M
          induction M with
          | zero => intro st0 o' st2 c' _ h; simp [exec] at h
          | succ M ihM =>
            intro st0 o' st2 c' hM h hI
            rw [ExactMinCut.Model.exec_loop_eq] at h
            split at h
            · simp at h
            · rename_i v _
              split_ifs at h with hv
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl, -⟩ := h
                exact ⟨fun _ => hI, fun _ _ => rfl⟩
              · split at h
                · simp at h
                · rename_i u st1 c1 h1
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, -⟩ := h
                  have h1' : exec w p ω N b st0 = some (.returned u, st1, c1) :=
                    ExactMinCut.Model.exec_mono (by omega) h1
                  exact ⟨(fun h => by cases h), (ih b st0 _ _ _ _ n Kb h1' hfb hns hI).2⟩
                · rename_i st1 c1 h1
                  split at h
                  · simp at h
                  · rename_i o2 st3 c2 h2
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl, -⟩ := h
                    have h1' : exec w p ω N b st0 = some (.normal, st1, c1) :=
                      ExactMinCut.Model.exec_mono (by omega) h1
                    have hm1 := (ih b st0 _ _ _ _ n Kb h1' hfb hns hI).2
                    have hI1 : Sat (joinPost K b) st1 :=
                      sat_joinPost_step hI fun r S hS hself =>
                        leads_mono r N b st0 _ _ _ S h1' hS hself
                    obtain ⟨hI2, hm2⟩ := ihM st1 _ _ _ (by omega) h2 hI1
                    exact ⟨hI2, fun x hx => (hm2 x hx).trans (hm1 x hx)⟩
        exact key (N + 1) st o st' c le_rfl h hKI |>.imp id id
      · simp at hf
    | call r f args => simp [flow] at hf
    | ret e =>
      simp only [flow, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl⟩ := hf
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨fun _ => hK, fun _ _ => rfl⟩



/-! ### Parametricity: the analysis never inspects constant values -/

mutual
/-- Rename the constants of a word expression. -/
def mapE (f : ℕ → ℕ) : Expr → Expr
  | .const k => .const (f k)
  | .reg r => .reg r
  | .load a => .load (mapE f a)
  | .bin op a b => .bin op (mapE f a) (mapE f b)
  | .rlt a b => .rlt (mapR f a) (mapR f b)
  | .rle a b => .rle (mapR f a) (mapR f b)
/-- Rename the constants of a real expression. -/
def mapR (f : ℕ → ℕ) : RExpr → RExpr
  | .zero => .zero
  | .reg r => .reg r
  | .load a => .load (mapE f a)
  | .add a b => .add (mapR f a) (mapR f b)
  | .sub a b => .sub (mapR f a) (mapR f b)
end

/-- Rename the constants of a statement. -/
def mapS (f : ℕ → ℕ) : Stmt → Stmt
  | .nop => .nop
  | .assign r e => .assign r (mapE f e)
  | .rassign r e => .rassign r (mapR f e)
  | .store a v => .store (mapE f a) (mapE f v)
  | .rstore a v => .rstore (mapE f a) (mapR f v)
  | .flip r => .flip r
  | .seq s t => .seq (mapS f s) (mapS f t)
  | .cond e s t => .cond (mapE f e) (mapS f s) (mapS f t)
  | .loop e b => .loop (mapE f e) (mapS f b)
  | .call r g args => .call r g (args.map (mapE f))
  | .ret e => .ret (mapE f e)

lemma lead_mapE (f : ℕ → ℕ) (e : Expr) :
    Section08.RunProgram.lead (mapE f e) = Section08.RunProgram.lead e := by
  rcases e with k | r | a | ⟨op, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  all_goals try (simp [mapE, Section08.RunProgram.lead]; done)
  cases op
  all_goals try (simp [mapE, Section08.RunProgram.lead]; done)
  rcases a with k | r | a | ⟨op', a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩
  all_goals try (simp [mapE, Section08.RunProgram.lead]; done)
  cases op'
  all_goals try (simp [mapE, Section08.RunProgram.lead]; done)
  rcases a' with k | r | a | ⟨op'', a'', b''⟩ | _ | _
  all_goals simp [mapE, Section08.RunProgram.lead]

lemma cLead_mapE (f : ℕ → ℕ) (e : Expr) : cLead (mapE f e) = (cLead e).map f := by
  rcases e with k | r | a | ⟨op, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  all_goals try (simp [mapE, cLead]; done)
  cases op
  all_goals try (simp [mapE, cLead]; done)
  rcases a with k | r | a | ⟨op', a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩
  all_goals try (simp [mapE, cLead]; done)
  cases op'
  all_goals try (simp [mapE, cLead]; done)
  rcases a' with k | r | a | ⟨op'', a'', b''⟩ | _ | _
  all_goals simp [mapE, cLead]

lemma selfOnly_mapS (f : ℕ → ℕ) (r : ℕ) (s : Stmt) : selfOnly r (mapS f s) = selfOnly r s := by
  induction s with
  | assign r' e => simp [selfOnly, mapS, lead_mapE]
  | seq s t ihs iht => simp [selfOnly, mapS, ihs, iht]
  | cond e s t ihs iht => simp [selfOnly, mapS, ihs, iht]
  | loop e b ih => simp [selfOnly, mapS, ih]
  | _ => rfl

lemma leadsOf_mapS (f : ℕ → ℕ) (r : ℕ) (s : Stmt) : leadsOf r (mapS f s) = leadsOf r s := by
  induction s with
  | assign r' e => simp only [leadsOf, mapS, lead_mapE]
  | seq s t ihs iht => simp only [leadsOf, mapS, ihs, iht]
  | cond e s t ihs iht => simp only [leadsOf, mapS, ihs, iht]
  | loop e b ih => simp only [leadsOf, mapS, ih]
  | _ => rfl

/-- Rename the bounds of an abstract state. -/
def mapK (f : ℕ → ℕ) (K : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  K.map fun q => (q.1, q.2.map f)

lemma lookup_mapK (f : ℕ → ℕ) (K : List (ℕ × List ℕ)) (r : ℕ) :
    (mapK f K).lookup r = (K.lookup r).map (List.map f) := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    obtain ⟨a1, a2⟩ := a
    by_cases hr : r = a1
    · subst hr; simp [mapK, List.lookup]
    · have : (r == a1) = false := by simpa using hr
      simp only [mapK, List.map_cons, List.lookup, this] at ih ⊢
      exact ih

lemma kill_mapK (f : ℕ → ℕ) (r : ℕ) (K : List (ℕ × List ℕ)) :
    kill r (mapK f K) = mapK f (kill r K) := by
  simp [kill, mapK, List.filter_map, Function.comp_def]

lemma newEntry_mapK (f : ℕ → ℕ) (K : List (ℕ × List ℕ)) (e : Expr) :
    newEntry (mapK f K) (mapE f e) = (newEntry K e).map (List.map f) := by
  unfold newEntry
  rw [lead_mapE]
  split
  · exact lookup_mapK f K _
  · rw [cLead_mapE]; cases cLead e <;> simp

lemma assignK_mapK (f : ℕ → ℕ) (K : List (ℕ × List ℕ)) (r : ℕ) (e : Expr) :
    assignK (mapK f K) r (mapE f e) = mapK f (assignK K r e) := by
  unfold assignK
  rw [newEntry_mapK]
  cases newEntry K e with
  | none => exact kill_mapK f r K
  | some ks => simp only [Option.map_some]; rw [kill_mapK]; rfl

lemma lookAll_mapK (f : ℕ → ℕ) (K : List (ℕ × List ℕ)) (S : List ℕ) :
    lookAll (mapK f K) S = (lookAll K S).map (List.map f) := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp only [lookAll, lookup_mapK, ih]
    cases K.lookup x <;> cases lookAll K xs <;> simp

lemma joinPost_mapK (f : ℕ → ℕ) (K : List (ℕ × List ℕ)) (s : Stmt) :
    joinPost (mapK f K) (mapS f s) = mapK f (joinPost K s) := by
  have hl := lookAll_mapK f K
  unfold joinPost
  simp only [leadsOf_mapS, selfOnly_mapS, hl]
  conv_lhs => rw [show mapK f K = K.map (fun q => (q.1, q.2.map f)) from rfl]
  rw [show ∀ L : List (ℕ × List ℕ), mapK f L = L.map (fun q => (q.1, q.2.map f)) from fun _ => rfl]
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext q
  obtain ⟨r, ks⟩ := q
  simp only [Function.comp_apply]
  cases leadsOf r s with
  | none => simp
  | some S =>
    simp only
    split_ifs
    · cases lookAll K S <;> simp
    · simp

/-- **Parametricity.** -/
theorem flow_mapS (f : ℕ → ℕ) (s : Stmt) : ∀ K : List (ℕ × List ℕ),
    flow (mapK f K) (mapS f s) = (flow K s).map fun q => (q.1.map f, mapK f q.2) := by
  induction s with
  | nop => intro K; rfl
  | assign r e => intro K; simp [flow, mapS, assignK_mapK]
  | rassign r e => intro K; rfl
  | store a v =>
    intro K
    simp only [flow, mapS, newEntry_mapK, Option.map_map]
    rfl
  | rstore a v => intro K; rfl
  | flip r => intro K; simp [flow, mapS, kill_mapK]
  | seq s t ihs iht =>
    intro K
    simp only [flow, mapS, ihs]
    cases flow K s with
    | none => rfl
    | some q =>
      obtain ⟨n1, K1⟩ := q
      simp only [Option.map_some, iht]
      cases flow K1 t with
      | none => rfl
      | some q' => obtain ⟨n2, K2⟩ := q'; simp
  | cond e s t ihs iht =>
    intro K
    have hj := joinPost_mapK f K (.seq s t)
    simp only [mapS] at hj
    simp only [flow, mapS, ihs, iht, hj]
    cases flow K s <;> cases flow K t <;> simp
  | loop e b ih =>
    intro K
    simp only [flow, mapS, joinPost_mapK, ih]
    cases flow (joinPost K b) b <;> simp
  | call r g args => intro K; rfl
  | ret e => intro K; rfl

/-! ### Precondition-relative frames -/

/-- Halting runs from states satisfying `P` relate by `R`. -/
def PreservesFrom (w : ℕ) (p : Program) (P : State → Prop) (R : State → State → Prop)
    (s : Stmt) : Prop :=
  ∀ ω n st o st' c, P st → exec w p ω n s st = some (o, st', c) → R st st'

/-- Normal ends from `P`-states satisfy `Q`. -/
def Establishes (w : ℕ) (p : Program) (P Q : State → Prop) (s : Stmt) : Prop :=
  ∀ ω n st st' c, P st → exec w p ω n s st = some (.normal, st', c) → Q st'

/-- **Composition along `seq`.** -/
theorem preservesFrom_seq {P Q : State → Prop} {R : State → State → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) {s t : Stmt}
    (hs : PreservesFrom w p P R s) (hest : Establishes w p P Q s)
    (ht : PreservesFrom w p Q R t) : PreservesFrom w p P R (.seq s t) := by
  intro ω n st o st' c hP h
  cases n with
  | zero => simp [exec] at h
  | succ n =>
    rw [ExactMinCut.Model.exec_seq_eq] at h
    cases h1 : exec w p ω n s st with
    | none => simp [h1] at h
    | some r1 =>
      obtain ⟨o1, st1, c1⟩ := r1
      cases o1 with
      | returned v =>
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact hs ω n st _ st1 c1 hP h1
      | normal =>
        simp only [h1] at h
        cases h2 : exec w p ω n t st1 with
        | none => simp [h2] at h
        | some r2 =>
          obtain ⟨o2, st2, c2⟩ := r2
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          exact htrans _ _ _ (hs ω n st _ st1 c1 hP h1)
            (ht ω n st1 _ st2 c2 (hest ω n st st1 c1 hP h1) h2)

/-- **The frame from the analysis.** -/
theorem flow_frame {K : List (ℕ × List ℕ)} {s : Stmt} {ns : List ℕ} {K' : List (ℕ × List ℕ)}
    {L : ℕ} (hf : flow K s = some (ns, K')) (hns : ∀ k ∈ ns, L ≤ k) :
    PreservesFrom w p (Sat K) (AgreeOn {x | x < L}) s ∧ Establishes w p (Sat K) (Sat K') s :=
  ⟨fun _ n st _ _ _ hK h => fun x hx => (flow_sound L n s st _ _ _ K ns K' h hf hns hK).2 x hx,
    fun _ n st _ _ hK h => (flow_sound L n s st _ _ _ K ns K' h hf hns hK).1 rfl⟩

/-- A stage is **closed** at `L` if the analysis from the empty abstract state succeeds with all
needs `≥ L`: it sets up its own base registers. -/
def Closed (L : ℕ) (s : Stmt) : Prop :=
  ∃ ns K', flow [] s = some (ns, K') ∧ ∀ k ∈ ns, L ≤ k

/-- A closed stage preserves memory below `L` from every start state. -/
theorem preserves_of_closed {L : ℕ} {s : Stmt} (h : Closed L s) :
    Preserves w p (AgreeOn {x | x < L}) s := by
  obtain ⟨ns, K', hf, hns⟩ := h
  intro ω n st o st' c he
  exact (flow_frame (w := w) (p := p) hf hns).1 ω n st o st' c (fun q hq => by simp at hq) he

lemma closed_of_map {L : ℕ} {s : Stmt} {ns : List ℕ} (h : (flow [] s).map Prod.fst = some ns)
    (hns : ∀ k ∈ ns, L ≤ k) : Closed L s := by
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ns', K'⟩, hf, rfl⟩ := h
  exact ⟨ns', K', hf, hns⟩

/-! ### `levelAll` -/

/-- The renaming from tags to the parameters of a level. -/
def tagF (n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q : ℕ) (k : ℕ) : ℕ :=
  ([(1000001, n), (1000002, m), (1000003, K), (1000004, P), (1000005, Z), (1000006, A), (1000007, T), (1000008, Ev), (1000009, L), (1000010, H), (1000011, TO), (1000012, TL), (1000013, OR), (1000014, REC), (1000015, Lab), (1000016, Mp), (1000017, Nl), (1000018, Q)].lookup k).getD k

open ExactMinCut.Section10.LevelFull in
lemma levelAll_tags (n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q : ℕ) :
    levelAll n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q = mapS (tagF n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q)
      (levelAll 1000001 1000002 1000003 1000004 1000005 1000006 1000007 1000008 1000009 1000010 1000011 1000012 1000013 1000014 1000015 1000016 1000017 1000018) := by
  rfl

open ExactMinCut.Section10.LevelFull in
/-- The needs of the tagged level, by kernel evaluation on numerals. -/
lemma levelAll_needs_tags :
    (flow [(17, [1000010])] (levelAll 1000001 1000002 1000003 1000004 1000005 1000006 1000007 1000008 1000009 1000010 1000011 1000012 1000013 1000014 1000015 1000016 1000017 1000018)).map Prod.fst =
      some [1000010, 1000008, 1000008, 1000008, 1000008, 1000014, 1000007, 1000006, 1000004, 1000005, 1000014, 1000006, 1000007, 1000004, 1000004, 1000004, 1000004, 1000004, 1000007, 1000005, 1000005, 1000005, 1000005, 1000005, 1000007, 1000004, 1000004, 1000004, 1000004, 1000004, 1000007, 1000005, 1000005, 1000005, 1000005, 1000005, 1000007, 1000004, 1000005, 1000004, 1000005, 1000014, 1000015, 1000016, 1000016, 1000017, 1000018, 1000018] := by
  decide +kernel

open ExactMinCut.Section10.LevelFull in
/-- The needs of `levelAll` from `r17 ≥ H`: all are layout constants. -/
theorem levelAll_needs (n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q : ℕ) :
    (flow [(17, [H])] (levelAll n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q)).map Prod.fst =
      some [H, Ev, Ev, Ev, Ev, REC, T, A, P, Z, REC, A, T, P, P, P, P, P, T,
        Z, Z, Z, Z, Z, T, P, P, P, P, P, T, Z, Z, Z, Z, Z, T, P,
        Z, P, Z, REC, Lab, Mp, Mp, Nl, Q, Q] := by
  rw [levelAll_tags n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q]
  have hK : ([(17, [H])] : List (ℕ × List ℕ)) =
      mapK (tagF n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q) [(17, [1000010])] := rfl
  rw [hK, flow_mapS, Option.map_map]
  rw [show (Prod.fst ∘ fun q : List ℕ × List (ℕ × List ℕ) =>
      (q.1.map (tagF n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q), mapK (tagF n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q) q.2)) =
      (List.map (tagF n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q)) ∘ Prod.fst from rfl, ← Option.map_map, levelAll_needs_tags]
  rfl

/-- The layout constants of a level are all at least `L0`. -/
structure LevelAbove (L0 H Ev REC T A P Z Lab Mp Nl Q : ℕ) : Prop where
  hH : L0 ≤ H
  hEv : L0 ≤ Ev
  hREC : L0 ≤ REC
  hT : L0 ≤ T
  hA : L0 ≤ A
  hP : L0 ≤ P
  hZ : L0 ≤ Z
  hLab : L0 ≤ Lab
  hMp : L0 ≤ Mp
  hNl : L0 ≤ Nl
  hQ : L0 ≤ Q

lemma levelAll_needs_le {L0 H Ev REC T A P Z Lab Mp Nl Q : ℕ}
    (hl : LevelAbove L0 H Ev REC T A P Z Lab Mp Nl Q) :
    ∀ k ∈ [H, Ev, Ev, Ev, Ev, REC, T, A, P, Z, REC, A, T, P, P, P, P, P, T,
        Z, Z, Z, Z, Z, T, P, P, P, P, P, T, Z, Z, Z, Z, Z, T, P,
        Z, P, Z, REC, Lab, Mp, Mp, Nl, Q, Q], L0 ≤ k := by
  intro k hk
  obtain ⟨hH, hEv, hREC, hT, hA, hP, hZ, hLab, hMp, hNl, hQ⟩ := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> assumption

open ExactMinCut.Section10.LevelFull in
/-- **The frame for `levelAll` (goal 2).** From every state with `H ≤ regs 17` (which `SlotIn`
gives, with equality), every halting run of `levelAll` leaves word memory below `L0` unchanged,
whenever all layout constants are `≥ L0`. -/
theorem levelAll_frame {n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q L0 : ℕ}
    (hl : LevelAbove L0 H Ev REC T A P Z Lab Mp Nl Q) :
    PreservesFrom w p (fun st => H ≤ st.regs 17) (AgreeOn {x | x < L0})
      (levelAll n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q) := by
  have hm := levelAll_needs n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q
  simp only [Option.map_eq_some_iff] at hm
  obtain ⟨⟨ns, K'⟩, hf, hns⟩ := hm
  simp only at hns
  subst hns
  intro ω N st o st' c hP h
  refine (flow_frame (w := w) (p := p) hf (levelAll_needs_le hl)).1 ω N st o st' c ?_ h
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨H, by simp, hP⟩

/-! ### Closed stages and the depth program -/

open ExactMinCut.Section10.LevelFull in
/-- The level with its sampler base register set first: `r17 := H; levelAll`. -/
def levelC (n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q : ℕ) : Stmt :=
  .seq (.assign 17 (.const H)) (levelAll n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q)

theorem levelC_needs (n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q : ℕ) :
    (flow [] (levelC n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q)).map Prod.fst =
      some [H, Ev, Ev, Ev, Ev, REC, T, A, P, Z, REC, A, T, P, P, P, P, P, T,
        Z, Z, Z, Z, Z, T, P, P, P, P, P, T, Z, Z, Z, Z, Z, T, P,
        Z, P, Z, REC, Lab, Mp, Mp, Nl, Q, Q] := by
  have h := levelAll_needs n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q
  have ha : assignK [] 17 (.const H) = [(17, [H])] := rfl
  simp only [Option.map_eq_some_iff] at h ⊢
  obtain ⟨⟨ns, K'⟩, hf, hns⟩ := h
  refine ⟨(ns, K'), ?_, hns⟩
  simp only [levelC, flow, ha, hf, List.nil_append]

theorem levelC_closed {n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q L0 : ℕ}
    (hl : LevelAbove L0 H Ev REC T A P Z Lab Mp Nl Q) :
    Closed L0 (levelC n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q) :=
  closed_of_map (levelC_needs n m K P Z A T Ev L H TO TL OR REC Lab Mp Nl Q)
    (levelAll_needs_le hl)

theorem copyStage_closed {N Q D L0 : ℕ} (hD : L0 ≤ D) :
    Closed L0 (DepthInterface.copyStage N Q D) :=
  closed_of_map (ns := [D]) rfl (by simpa using hD)

theorem liftStage_closed {m REC TF OUT L0 : ℕ} (hO : L0 ≤ OUT) :
    Closed L0 (DepthInterface.liftStage m REC TF OUT) :=
  closed_of_map (ns := [OUT]) rfl (by simpa using hO)

/-- **The depth program with closed stages preserves memory below `L0`.** -/
theorem depth_preserves {L0 : ℕ} {base : Stmt} {level copy lift : ℕ → Stmt} (s : ℕ)
    (hb : Closed L0 base)
    (hl : ∀ r < s, Closed L0 (level r) ∧ Closed L0 (copy r) ∧ Closed L0 (lift r)) :
    Preserves w p (AgreeOn {x | x < L0}) (DepthProgram.depthProg base level copy lift s) :=
  preserves_depthProg (agreeOn_trans _) (preserves_of_closed hb) s fun r hr =>
    ⟨preserves_of_closed (hl r hr).1, preserves_of_closed (hl r hr).2.1,
      preserves_of_closed (hl r hr).2.2⟩

/-- **The lift field from closed stages (goal 3).** `DepthInterface.lift_run_of_frame` with the
frame discharged: depth `r`'s inner program preserves memory below `Lr r` when its base and all
its stages are closed at `Lr r`. -/
theorem lift_run_closed {ι β γ : Type} {base : Stmt} {level copy lift : ℕ → Stmt}
    {In : ℕ → ι → State → Prop} {dec : ℕ → ι → State → β} {absL : ℕ → ι → State → γ}
    {q : ι → γ → ι} {liftF : ι → γ → β → β}
    (hnf : ∀ r, Section06.ScaleChain.NoFlip (lift r)) {ω₀ : ℕ → Bool} {Lr B : ℕ → ℕ}
    (hcl : ∀ r, Closed (Lr r) base ∧
      ∀ r' < r, Closed (Lr r) (level r') ∧ Closed (Lr r) (copy r') ∧ Closed (Lr r) (lift r'))
    (hT : ∀ r g st ω st1 c st2 c2, In (r + 1) g st →
      runS w p (level r) st ω = some (.normal, st1, c) →
      (∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2)) →
      ∀ st3, AgreeOn {x | x < Lr r} st2 st3 →
        Triple w p ω₀ (· = st3) (lift r)
          (fun o st4 => o = .normal ∧
            dec (r + 1) g st4 = liftF g (absL r g st1) (dec r (q g (absL r g st1)) st3)) (B r)) :
    ∀ r g st ω st1 c st2 c2, In (r + 1) g st →
      runS w p (level r) st ω = some (.normal, st1, c) →
      (∀ ω', runS w p (copy r) st1 ω' = some (.normal, st2, c2)) →
      ∀ ω' st3 c3, runS w p (DepthProgram.depthProg base level copy lift r) st2 ω' =
        some (.normal, st3, c3) →
        ∃ st4 c4, (∀ ω'', runS w p (lift r) st3 ω'' = some (.normal, st4, c4)) ∧
          dec (r + 1) g st4 = liftF g (absL r g st1) (dec r (q g (absL r g st1)) st3) :=
  DepthInterface.lift_run_of_frame hnf (D := fun r => {x | x < Lr r})
    (fun r => depth_preserves r (hcl r).1 (hcl r).2) hT

end

end ExactMinCut.Section10.LevelFrame

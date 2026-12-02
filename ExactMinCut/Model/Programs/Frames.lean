import Mathlib
import ExactMinCut.Model.Programs.BoruvkaStep
import ExactMinCut.Graph.KKT

/-!
# Frames for chaining verified programs, and two Borůvka rounds

**Real-memory frame.** `Stmt.RStores s` holds when `s` syntactically contains a real-memory store
(`rstore`) or a procedure call (whose body is not visible syntactically). `rmem_frame`: a halting
run of a statement without real stores leaves the whole real memory unchanged; `triple_rmem_frame`
adds this to any triple. `boruvkaStep_no_rstore`: the Borůvka step (including the linear
component labelling it calls inline) has no real stores, so the edge weights survive it.

**Two Borůvka rounds.** `boruvka2` runs `boruvkaStep`, resets the parameter registers so that the
contracted edge array written by the first round (at `Co`) is the input of the second round (no
copying is needed: edges keep their ids, so the weights stay at the same real addresses), and runs
`boruvkaStep` again on the contracted graph (vertex count `c₁`, read from register `5`).

* `boruvka2_triple`: from the first round's input layout, the program halts; there are labellings
  `π₁ : Fin n → Fin c₁` (first round) and `π₂ : Fin c₁ → Fin c` (second round) with the first
  round's guarantees and the second round's `Final` on `G.quotient π₁`. Cost
  `≤ 732 n + 2184 m + 225` (linear).
* `boruvka2_compose`: hence `π = π₂ ∘ π₁` is onto `Fin c`, its fibres are the components of
  `sel₁ ∪ sel₂` (both selections, as edge sets of `G`), and the output array at `Co'` is the edge
  array of `G.quotient π`.
* `boruvka2_halving`: if `G` is connected with `n ≥ 2`, then `c ≤ 1` or `4 c ≤ n`
  (`two_boruvka_steps`), via `compCount_eq_of_fibres` (`c` is the number of components).

No address-region variant of the real frame is needed here: the Borůvka step writes no real memory
at all.
-/

namespace ExactMinCut.Model

/-- `s` contains a real-memory store or a call. -/
def Stmt.RStores : Stmt → Prop
  | .rstore _ _ => True
  | .call _ _ _ => True
  | .seq s t => s.RStores ∨ t.RStores
  | .cond _ s t => s.RStores ∨ t.RStores
  | .loop _ b => b.RStores
  | _ => False

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Real-memory frame.** A statement without real stores or calls leaves real memory unchanged. -/
theorem rmem_frame : ∀ (n : ℕ) (s : Stmt) (st : State) (o : Outcome) (st' : State)
    (c : ℕ), exec w p ω n s st = some (o, st', c) → ¬ s.RStores → st'.rmem = st.rmem := by
  intro n
  induction n with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ n ih =>
    intro s st o st' c h hw
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | assign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
    | rassign r' e =>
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
    | rstore a e => exact absurd trivial hw
    | flip r' =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | seq s t =>
      simp only [Stmt.RStores, not_or] at hw
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hw.1
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          rw [ih t st1 _ _ _ h2 hw.2, ih s st _ _ _ h1 hw.1]
    | cond e s t =>
      simp only [Stmt.RStores, not_or] at hw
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
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hw.2
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hw.1
    | loop e b =>
      have hwb : ¬ b.RStores := hw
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
            exact ih b st _ _ _ h1 hwb
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              rw [ih (.loop e b) st1 _ _ _ h2 hw, ih b st _ _ _ h1 hwb]
    | call r' f args => exact absurd trivial hw
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; rfl

/-- Add the real-memory frame to a triple. -/
theorem triple_rmem_frame {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω P s Q B) (hs : ¬ s.RStores) (M : ℕ → ℝ) :
    Triple w p ω (fun st => P st ∧ st.rmem = M) s (fun o st => Q o st ∧ st.rmem = M) B := by
  rintro st ⟨hP, hM⟩
  obtain ⟨n, o, st', c, he, hQ, hc⟩ := h st hP
  exact ⟨n, o, st', c, he, ⟨hQ, (rmem_frame n s st o st' c he hs).trans hM⟩, hc⟩

end ExactMinCut.Model

namespace ExactMinCut.Model.Programs.Frames

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs.Boruvka Finset

/-- The linear component labelling has no real stores. -/
theorem componentsLin_no_rstore : ¬ CCLin.componentsLin.RStores := by
  simp only [CCLin.componentsLin, CCLin.setup, CCLin.initLoopL, CCLin.initBody, CCLin.buildLoop,
    CCLin.buildBody, CCLin.dfsLoop, CCLin.dfsBody, CCLin.busyS, CCLin.idleS, CCLin.scanS,
    CCLin.popS, CCLin.pushS, CCLin.openS, Stmt.RStores]
  simp

/-- The Borůvka step has no real stores. -/
theorem boruvkaStep_no_rstore : ¬ boruvkaStep.RStores := by
  have hc := componentsLin_no_rstore
  simp only [boruvkaStep, zeroJ, Boruvka.initLoop, Boruvka.initBody, incJ, selLoop, selBody, updS, hLoop, hBody,
    callCC, cLoop, cBody, Stmt.RStores] at hc ⊢
  simp [hc]

/-! ### Graph lemmas -/

section GraphLemmas

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Multigraph V E}

/-- A path from inside `S` to outside `S` uses an edge crossing `S`. -/
theorem exists_crosses_of_joined {F : Finset E} {S : Finset V} {a b : V}
    (h : G.Joined F a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ e ∈ F, G.Crosses S e := by
  induction h with
  | refl => exact absurd ha hb
  | @tail y z _ hst ih =>
    by_cases hy : y ∈ S
    · obtain ⟨e, he, hends⟩ := hst
      refine ⟨e, he, ?_⟩
      rcases hends with h | h <;> simp [Multigraph.Crosses, h, hy, hb]
    · exact ih hy

/-- Two maps with the same fibres have images of the same size. -/
theorem card_image_eq_of_fibres {β γ : Type*} [DecidableEq β] [DecidableEq γ] (f : V → β)
    (g : V → γ) (h : ∀ u v, f u = f v ↔ g u = g v) :
    (univ.image f).card = (univ.image g).card := by
  apply Finset.card_bij (fun b hb => g (Classical.choose (mem_image.1 hb)))
  · intro b hb; exact mem_image_of_mem _ (mem_univ _)
  · intro a ha b hb heq
    have ha' := Classical.choose_spec (mem_image.1 ha)
    have hb' := Classical.choose_spec (mem_image.1 hb)
    rw [← ha'.2, ← hb'.2]; exact (h _ _).2 heq
  · intro c hc
    obtain ⟨v, -, rfl⟩ := mem_image.1 hc
    have hv : f v ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨f v, hv, (h _ _).1 (Classical.choose_spec (mem_image.1 hv)).2⟩

/-- A labelling onto `Fin c` whose fibres are the components of `B` counts them. -/
theorem compCount_eq_of_fibres {B : Finset E} {c : ℕ} {π : V → Fin c}
    (hs : Function.Surjective π) (hπ : ∀ u v, π u = π v ↔ G.Joined B u v) :
    compCount G B = c := by
  unfold compCount comps
  rw [card_image_eq_of_fibres (comp G B) π (fun u v => by rw [comp_eq_iff, hπ])]
  have : univ.image π = univ := by
    ext y; simp only [mem_image, mem_univ, true_and, iff_true]; exact hs y
  rw [this, card_univ, Fintype.card_fin]

end GraphLemmas

/-! ### The two-round program -/

/-- Reset the parameter registers for the second round: vertex count from register `5`, input at
`Co`, fresh work areas. -/
def setup2 (m Bc' Bb' Co' Co : ℕ) : Stmt :=
  .seq (.assign 20 (.reg 5)) (.seq (.assign 21 (.const m)) (.seq (.assign 22 (.const Bc'))
    (.seq (.assign 23 (.const Bb')) (.seq (.assign 24 (.const Co')) (.assign 25 (.const Co))))))

/-- Two Borůvka rounds. -/
def boruvka2 (m Bc' Bb' Co' Co : ℕ) : Stmt :=
  .seq boruvkaStep (.seq (setup2 m Bc' Bb' Co' Co) boruvkaStep)

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- What `setup2` establishes. -/
def SetPost (m Bc' Bb' Co' Co : ℕ) (st x : State) : Prop :=
  x.mem = st.mem ∧ x.rmem = st.rmem ∧ x.regs 20 = st.regs 5 ∧ x.regs 21 = m ∧ x.regs 22 = Bc' ∧
    x.regs 23 = Bb' ∧ x.regs 24 = Co' ∧ x.regs 25 = Co

theorem setup2_triple {m Bc' Bb' Co' Co : ℕ} (st : State) (h1 : m < 2 ^ w) (h2 : Bc' < 2 ^ w)
    (h3 : Bb' < 2 ^ w) (h4 : Co' < 2 ^ w) (h5 : Co < 2 ^ w) :
    Triple w p ω (· = st) (setup2 m Bc' Bb' Co' Co)
      (fun o x => o = .normal ∧ SetPost m Bc' Bb' Co' Co st x) 17 := by
  have ec : ∀ (st : State) (k : ℕ), k < 2 ^ w → (Expr.const k).eval w st = some k :=
    fun st k hk => by simp [Expr.eval, hk]
  unfold setup2
  refine triple_conseq (CCLin.T_seq (CCLin.T_assign (v := st.regs 5) rfl)
    (CCLin.T_seq (CCLin.T_assign (ec _ _ h1)) (CCLin.T_seq (CCLin.T_assign (ec _ _ h2))
      (CCLin.T_seq (CCLin.T_assign (ec _ _ h3)) (CCLin.T_seq (CCLin.T_assign (ec _ _ h4))
        (CCLin.T_assign (r := 25) (ec _ _ h5))))))) (fun _ h => h) ?_ (by simp [Expr.size])
  rintro o x ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  simp [SetPost, Function.update]

/-- The layout for two rounds: the first round's layout, the second round's work areas after the
first round's output, and room in a word. -/
structure Lay2 (w n m Bc Bb Co A : ℕ) : Prop where
  l1 : Lay w n m Bc Bb Co A
  hW2 : Co + 4 * n + 8 * m + 2 < 2 ^ w

/-- The second round's work areas. -/
def bb2 (m Co : ℕ) : ℕ := Co + 2 * m
def co2 (n m Co : ℕ) : ℕ := Co + 2 * m + n
def bc2 (n m Co : ℕ) : ℕ := Co + 4 * m + n

/-- The postcondition of the two rounds. -/
def Final2 (n m Co : ℕ) (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (st : State) : Prop :=
  ∃ c₁ : ℕ, ∃ π₁ : Fin n → Fin c₁, Function.Surjective π₁ ∧
    (∀ x y, π₁ x = π₁ y ↔ G.Joined (sel G R) x y) ∧
    Final c₁ m (bc2 n m Co) (co2 n m Co) (G.quotient π₁) R st

variable {n m Bc Bb Co A : ℕ} {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ}

/-- **Two Borůvka rounds.** -/
theorem boruvka2_triple (hL : Lay2 w n m Bc Bb Co A) :
    Triple w p ω (fun st => Base n m Bc Bb Co A st ∧
        (∀ j : Fin m, st.mem (A + 2 * j) = (G.ends j).1 ∧ st.mem (A + 2 * j + 1) = (G.ends j).2) ∧
        ∀ j : Fin m, st.rmem j = R j)
      (boruvka2 m (bc2 n m Co) (bb2 m Co) (co2 n m Co) Co)
      (fun o st => o = .normal ∧ Final2 n m Co G R st) (732 * n + 2184 * m + 225) := by
  have L := hL.l1
  have := L.hA; have := L.hBb; have := L.hCo; have := L.hBc; have := L.hW; have := hL.hW2
  -- round 1, with the real memory framed
  have r1 : Triple w p ω (fun st => (Base n m Bc Bb Co A st ∧
        (∀ j : Fin m, st.mem (A + 2 * j) = (G.ends j).1 ∧ st.mem (A + 2 * j + 1) = (G.ends j).2) ∧
        ∀ j : Fin m, st.rmem j = R j) ∧ ∃ M, st.rmem = M) boruvkaStep
      (fun o st => o = .normal ∧ Final n m Bc Co G R st ∧ ∀ j : Fin m, st.rmem j = R j)
      (366 * n + 1092 * m + 103) := by
    rintro st ⟨hP, M, hM⟩
    obtain ⟨k, o, st', c, he, ⟨⟨ho, hF⟩, hM'⟩, hc⟩ :=
      triple_rmem_frame (boruvkaStep_triple (p := p) (ω := ω) (G := G) (R := R) L)
        boruvkaStep_no_rstore M st ⟨hP, hM⟩
    refine ⟨k, o, st', c, he, ⟨ho, hF, fun j => ?_⟩, hc⟩
    rw [hM', ← hM]; exact hP.2.2 j
  -- round 2, from any state after round 1
  have r2 : Triple w p ω (fun st => Final n m Bc Co G R st ∧ ∀ j : Fin m, st.rmem j = R j)
      (.seq (setup2 m (bc2 n m Co) (bb2 m Co) (co2 n m Co) Co) boruvkaStep)
      (fun o st => o = .normal ∧ Final2 n m Co G R st) (366 * n + 1092 * m + 121) := by
    refine lift fun st ⟨hF, hR⟩ => ?_
    obtain ⟨c₁, π₁, h5, -, hs, hπ, hout⟩ := hF
    have hc₁ : c₁ ≤ n := by
      simpa using Fintype.card_le_of_surjective π₁ hs
    have L2 : Lay w c₁ m (bc2 n m Co) (bb2 m Co) (co2 n m Co) Co :=
      ⟨by omega, by unfold bb2; omega, by unfold bb2 co2; omega, by unfold co2 bc2; omega,
        by unfold bc2; omega⟩
    have hs2 := setup2_triple (w := w) (p := p) (ω := ω) (m := m) (Bc' := bc2 n m Co) (Bb' := bb2 m Co)
      (Co' := co2 n m Co) (Co := Co) st (by omega) (by unfold bc2; omega) (by unfold bb2; omega)
      (by unfold co2; omega) (by omega)
    have hb := boruvkaStep_triple (p := p) (ω := ω) (G := G.quotient π₁) (R := R) L2
    have hb' : Triple w p ω (SetPost m (bc2 n m Co) (bb2 m Co) (co2 n m Co) Co st) boruvkaStep
        (fun o st => o = .normal ∧ Final2 n m Co G R st) (366 * c₁ + 1092 * m + 103) := by
      refine triple_conseq hb (fun x hx => ?_) (fun o x ⟨ho, hx⟩ => ⟨ho, c₁, π₁, hs, hπ, hx⟩)
        le_rfl
      obtain ⟨hm, hrm, r20, r21, r22, r23, r24, r25⟩ := hx
      refine ⟨⟨r20.trans h5, r21, r22, r23, r24, r25⟩, fun j => ?_, fun j => ?_⟩
      · rw [hm]; exact hout j
      · rw [hrm]; exact hR j
    have hm366 := Nat.mul_le_mul_left 366 hc₁
    exact triple_cost_mono (triple_seq hs2 hb') (by omega)
  exact triple_cost_mono (triple_seq
    (triple_conseq r1 (fun st hst => ⟨hst, _, rfl⟩) (fun o st ⟨ho, h⟩ => ⟨ho, h⟩) le_rfl) r2)
    (by omega)

/-- **What two rounds compute.** The composed labelling is onto, its fibres are the components of
both selections, and the output is the edge array of the quotient. -/
theorem boruvka2_compose {st : State} (hF : Final2 n m Co G R st) :
    ∃ c₁ : ℕ, ∃ π₁ : Fin n → Fin c₁, ∃ c : ℕ, ∃ π : Fin n → Fin c,
      st.regs 5 = c ∧ Function.Surjective π ∧
      (∀ x y, π x = π y ↔ G.Joined (sel G R ∪ sel (G.quotient π₁) R) x y) ∧
      ∀ j : Fin m, st.mem (co2 n m Co + 2 * j) = ((G.quotient π).ends j).1 ∧
        st.mem (co2 n m Co + 2 * j + 1) = ((G.quotient π).ends j).2 := by
  obtain ⟨c₁, π₁, hs₁, hπ₁, c, π₂, h5, -, hs₂, hπ₂, hout⟩ := hF
  refine ⟨c₁, π₁, c, π₂ ∘ π₁, h5, hs₂.comp hs₁, fun x y => ?_, fun j => hout j⟩
  rw [Function.comp_apply, Function.comp_apply, hπ₂,
    ← joined_quotient_iff (G := G) (B := sel G R) hπ₁, union_comm]

/-- **Halving.** If `G` is connected with at least two vertices, two rounds leave at most a quarter
of the vertices (or a single one). -/
theorem boruvka2_halving (hconn : G.Spans univ) (hn : 2 ≤ n) {st : State}
    (hF : Final2 n m Co G R st) : st.regs 5 ≤ 1 ∨ 4 * st.regs 5 ≤ n := by
  obtain ⟨c₁, π₁, hs₁, hπ₁, c, π₂, h5, -, hs₂, hπ₂, -⟩ := hF
  rw [h5]
  have hcc : c ≤ c₁ := by simpa using Fintype.card_le_of_surjective π₂ hs₂
  by_cases h1 : c₁ ≤ 1
  · left; omega
  right
  set Q := G.quotient π₁
  -- every vertex of `G` has a crossing edge
  have hx : ∀ v : Fin n, ∃ f : Fin m, G.Crosses {v} f := by
    intro v
    obtain ⟨u, hu⟩ : ∃ u : Fin n, u ≠ v := by
      by_cases h : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
      · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    obtain ⟨e, -, he⟩ := exists_crosses_of_joined (hconn v u) (mem_singleton_self v)
      (by simpa using hu)
    exact ⟨e, he⟩
  -- the quotient is connected
  have hQ : ∀ a b : Fin c₁, Q.Joined univ a b := by
    intro a b
    obtain ⟨x, rfl⟩ := hs₁ a; obtain ⟨y, rfl⟩ := hs₁ b
    have := (joined_quotient_iff (G := G) (B := sel G R) (F := univ) hπ₁ x y).1
      (by rw [Finset.union_eq_left.2 (subset_univ _)]; exact hconn x y)
    exact this
  have hxQ : ∀ y : Fin c₁, ∃ f : Fin m, Q.Crosses {y} f := by
    intro y
    obtain ⟨u, hu⟩ : ∃ u : Fin c₁, u ≠ y := by
      by_cases h : y.val = 0
      · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
      · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    obtain ⟨e, -, he⟩ := exists_crosses_of_joined (hQ y u) (mem_singleton_self y)
      (by simpa using hu)
    exact ⟨e, he⟩
  have hB₁ : ∀ v, ∃ e ∈ sel G R, G.Crosses {v} e := fun v => sel_covers v (hx v)
  have hB₂ : ∀ v, ∃ e ∈ sel Q R, G.Crosses (comp G (sel G R) v) e := by
    intro v
    obtain ⟨e, he, hc⟩ := sel_covers (G := Q) (R := R) (π₁ v) (hxQ (π₁ v))
    refine ⟨e, he, ?_⟩
    simp only [Multigraph.Crosses, mem_comp, ← hπ₁, Q, Multigraph.quotient,
      mem_singleton] at hc ⊢
    simpa [eq_comm] using hc
  have h4 := two_boruvka_steps (G := G) hB₁ hB₂
  have hcount : compCount G (sel G R ∪ sel Q R) = c := by
    refine compCount_eq_of_fibres (π := π₂ ∘ π₁) (hs₂.comp hs₁) fun x y => ?_
    rw [Function.comp_apply, Function.comp_apply, hπ₂,
      ← joined_quotient_iff (G := G) (B := sel G R) hπ₁, union_comm]
  rw [hcount, Fintype.card_fin] at h4
  exact h4

end ExactMinCut.Model.Programs.Frames

import Mathlib
import ExactMinCut.Model.Programs.MAOrder
import ExactMinCut.Model.Programs.BoruvkaStep
import ExactMinCut.Section08.RunProgram
import ExactMinCut.Graph.MatulaRec

/-!
# A verified machine program: one level of Matula's three-approximation

Paper reference: §6.2 (the scale tests run Matula's 3-approximation [9, §3.5]: compute the
minimum degree `δ` and an MA ordering, contract the pairs with `h_e > δ/3`, recurse);
mathematics in `Graph/Matula.lean` (`matula_step_MA`) and `Graph/MatulaRec.lean`.

**The program `matulaStep`** runs on a simple loopless multigraph `G` on `Fin n` with edges
`Fin m` (the form `matAgg` produces), edge `j`'s ends at word addresses `2j, 2j+1`, its capacity at
real address `j`:

1. `MAOrd.maProg` — the verified MA ordering (positions, keys, and the certificate values
   `ℓ_e` at real addresses `LB + e`);
2. `MAOrd.degProg` — the verified minimum weighted degree `δ` (real register `0`);
3. a copy of the edge array to `A, …, A + 2m − 1`;
4. one pass writing the auxiliary graph `HM` (`2m` edges at `0, …, 4m − 1`, as in the Borůvka
   step): edge `2j` is `(u_j, v_j)` when `δ < 3 (ℓ_j + c_j)` — i.e. `δ/3 < h_j` — and the loop
   `(u_j, u_j)` otherwise; edge `2j + 1` is the loop `(v_j, v_j)`. The test is one opaque real
   comparison `rlt δ (h + h + h)` with `h = ℓ_j + c_j`;
5. the verified linear component labelling `CCLin.componentsLin` on `HM`;
6. the contraction pass writing `(π u_j, π v_j)` at `Co + 2j, Co + 2j + 1` (`Boruvka.cLoop`).

**Frames.** The MA and degree programs state no frames, so they are derived syntactically:
`RunProgram.above_frame` (word stores lead with registers `10, 11`, resp. there are none),
`rabove_frame` (new here: real stores lead with base registers, so real memory below the lowest
base is unchanged), `regs_frame` (registers not written), and `rregs_frame` (new: real registers
not assigned).

**Results.**
* `matulaStep_triple`: the program halts; there are an injective MA order `ord`
  (`Section06.MAOrder G ord`), `δ` (real register `0`, the minimum weighted degree:
  `IsMinDeg G δ`), `c` (register `5`) and labels `π : Fin n → Fin c` onto, with
  `π x = π y ↔ G.Joined {e | δ/3 < h_e} x y` (`h_e = Section06.hi G ord e`), and the output array
  is the edge array of `G.quotient π`. Cost `≤ n (44n + 94m + 52) + 450 n + 1100 m + 200`,
  i.e. `O(n² + nm)`.
* `matulaStep_level`: from the final state, Matula's step guarantee (`matula_step_MA`) holds for the
  machine's contraction: for `δ > 0`, `n ≥ 2`, and any value `aQ` satisfying the guarantee on the
  output graph (when `c ≥ 2`), the value `if 1 < c then min δ aQ else δ` satisfies
  `λ ≤ a ≤ 3λ`; and the contraction removes a vertex (`c < n`).

**Relation to `MatulaRun`.** `MatulaRun` (in `Graph/MatulaRec.lean`) contracts *all* aggregated
pairs with `h_p > δ/3`, including pairs carrying no edge (capacity `0`). The machine contracts only
the edges with `h_e > δ/3` (the paper's step). Both satisfy `matula_step_MA`'s hypotheses, so the
guarantee and the strict decrease in vertices hold for the machine's step as proved here; the
machine's step is not literally the `step` constructor of `MatulaRun`.

**Not covered.** Running further levels (re-aggregating the contracted multigraph on the machine);
the MA ordering is the naive `O(n² + nm)` scan.
-/

namespace ExactMinCut.Model.Programs.MatulaStep

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Section06 Finset
open ExactMinCut.Section08.RunProgram (lead lead_le Above above_frame)

noncomputable section

/-! ### Frames -/

section Frames

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Every real store address leads with a register of `Rs`, every assignment to a register of
`Rs` leads with a register of `Rs`, no flip writes `Rs`, and there are no calls. -/
def RAbove (Rs : ℕ → Prop) : Stmt → Prop
  | .nop => True
  | .assign r e => Rs r → ∃ r', lead e = some r' ∧ Rs r'
  | .rassign _ _ => True
  | .store _ _ => True
  | .rstore a _ => ∃ r', lead a = some r' ∧ Rs r'
  | .flip r => ¬ Rs r
  | .seq s t => RAbove Rs s ∧ RAbove Rs t
  | .cond _ s t => RAbove Rs s ∧ RAbove Rs t
  | .loop _ b => RAbove Rs b
  | .call _ _ _ => False
  | .ret _ => True

/-- **Real-memory frame below `L`.** -/
theorem rabove_frame (Rs : ℕ → Prop) (L : ℕ) : ∀ (N : ℕ) (s : Stmt) (st : State) (o : Outcome)
    (st' : State) (c : ℕ), exec w p ω N s st = some (o, st', c) → RAbove Rs s →
    (∀ r, Rs r → L ≤ st.regs r) →
    (∀ r, Rs r → L ≤ st'.regs r) ∧ ∀ x, x < L → st'.rmem x = st.rmem x := by
  intro N
  induction N with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ N ih =>
    intro s st o st' c h hs hR
    cases s with
    | nop =>
      simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩
    | assign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · rename_i v hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        refine ⟨fun r' hr' => ?_, fun _ _ => rfl⟩
        by_cases hrr : r' = r
        · subst hrr
          obtain ⟨r'', hl, hr''⟩ := hs hr'
          have := lead_le st hl hv
          simp only [Function.update_self]
          exact (hR r'' hr'').trans this
        · simp only [Function.update_of_ne hrr]; exact hR r' hr'
    | rassign r e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · rename_i x v ha hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        obtain ⟨r', hl, hr'⟩ := hs
        have hx := (hR r' hr').trans (lead_le st hl ha)
        refine ⟨hR, fun y hy => ?_⟩
        have : y ≠ x := by omega
        simp [Function.update_of_ne this]
      · simp at h
    | flip r =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        refine ⟨fun r' hr' => ?_, fun _ _ => rfl⟩
        have : r' ≠ r := fun h => hs (h ▸ hr')
        simp only [Function.update_of_ne this]; exact hR r' hr'
      · simp at h
    | seq s t =>
      obtain ⟨hs1, hs2⟩ := hs
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hs1 hR
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          obtain ⟨hR1, hm1⟩ := ih s st _ _ _ h1 hs1 hR
          obtain ⟨hR2, hm2⟩ := ih t st1 _ _ _ h2 hs2 hR1
          exact ⟨hR2, fun x hx => (hm2 x hx).trans (hm1 x hx)⟩
    | cond e s t =>
      obtain ⟨hs1, hs2⟩ := hs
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
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hs2 hR
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hs1 hR
    | loop e b =>
      have hsb : RAbove Rs b := hs
      rw [exec_loop_eq] at h
      split at h
      · simp at h
      · rename_i v _
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩
        · split at h
          · simp at h
          · rename_i u st1 c1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih b st _ _ _ h1 hsb hR
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              obtain ⟨hR1, hm1⟩ := ih b st _ _ _ h1 hsb hR
              obtain ⟨hR2, hm2⟩ := ih (.loop e b) st1 _ _ _ h2 hs hR1
              exact ⟨hR2, fun x hx => (hm2 x hx).trans (hm1 x hx)⟩
    | call r f args => exact absurd hs (by simp [RAbove])
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; exact ⟨hR, fun _ _ => rfl⟩

/-- `s` assigns real register `r` (or calls a procedure). -/
def RAssigns (r : ℕ) : Stmt → Prop
  | .rassign r' _ => r' = r
  | .seq s t => RAssigns r s ∨ RAssigns r t
  | .cond _ s t => RAssigns r s ∨ RAssigns r t
  | .loop _ b => RAssigns r b
  | .call _ _ _ => True
  | _ => False

/-- **Real-register frame.** -/
theorem rregs_frame (r : ℕ) : ∀ (N : ℕ) (s : Stmt) (st : State) (o : Outcome) (st' : State)
    (c : ℕ), exec w p ω N s st = some (o, st', c) → ¬ RAssigns r s → st'.rregs r = st.rregs r := by
  intro N
  induction N with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ N ih =>
    intro s st o st' c h hs
    cases s with
    | nop => simp [exec] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | assign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | rassign r' e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        have : r ≠ r' := fun h' => hs (by simp [RAssigns, h'])
        simp [Function.update_of_ne this]
    | store a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | rstore a e =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | flip r' =>
      simp only [exec] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl
      · simp at h
    | seq s t =>
      have hs1 : ¬ RAssigns r s := fun h' => hs (Or.inl h')
      have hs2 : ¬ RAssigns r t := fun h' => hs (Or.inr h')
      rw [exec_seq_eq] at h
      split at h
      · simp at h
      · rename_i v st1 c1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ih s st _ _ _ h1 hs1
      · rename_i st1 c1 h1
        split at h
        · simp at h
        · rename_i o2 st2 c2 h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          exact (ih t st1 _ _ _ h2 hs2).trans (ih s st _ _ _ h1 hs1)
    | cond e s t =>
      have hs1 : ¬ RAssigns r s := fun h' => hs (Or.inl h')
      have hs2 : ¬ RAssigns r t := fun h' => hs (Or.inr h')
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
          · simp only [hv, ↓reduceIte] at h1; exact ih t st _ _ _ h1 hs2
          · simp only [hv, ↓reduceIte] at h1; exact ih s st _ _ _ h1 hs1
    | loop e b =>
      have hsb : ¬ RAssigns r b := hs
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
            exact ih b st _ _ _ h1 hsb
          · rename_i st1 c1 h1
            split at h
            · simp at h
            · rename_i o2 st2 c2 h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              exact (ih (.loop e b) st1 _ _ _ h2 hs).trans (ih b st _ _ _ h1 hsb)
    | call r' f args => exact absurd trivial hs
    | ret e =>
      simp only [exec] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl

/-- Add an execution-level frame to a triple from a fixed start state. -/
theorem triple_frame {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ} (st0 : State)
    (h : Triple w p ω (· = st0) s Q B) (F : State → Prop)
    (hF : ∀ N o st' c, exec w p ω N s st0 = some (o, st', c) → F st') :
    Triple w p ω (· = st0) s (fun o st' => Q o st' ∧ F st') B := by
  rintro st rfl
  obtain ⟨N, o, st', c, he, hQ, hc⟩ := h st rfl
  exact ⟨N, o, st', c, he, ⟨hQ, hF N o st' c he⟩, hc⟩

end Frames

/-! ### Syntactic facts about the MA and degree programs -/

section Syntax


lemma maProg_writes {r : ℕ} (h : MAOrd.maProg.Writes r) : 2 ≤ r ∧ r ≤ 9 := by
  simp only [MAOrd.maProg, MAOrd.initLoop, MAOrd.initBody, MAOrd.roundLoop, MAOrd.roundBody,
      MAOrd.scanInit, MAOrd.scanLoop, MAOrd.scanBody,
    MAOrd.scanTest, MAOrd.setB, MAOrd.mark, MAOrd.edgeLoop, MAOrd.edgeBody, MAOrd.updEnd,
    MAOrd.incr, Stmt.Writes] at h
  simp only [false_or, or_false] at h
  omega

lemma degProg_writes {r : ℕ} (h : MAOrd.degProg.Writes r) : 3 ≤ r ∧ r ≤ 8 := by
  simp only [MAOrd.degProg, MAOrd.dInit, MAOrd.dInitBody, MAOrd.dEdge, MAOrd.dEdgeBody, MAOrd.dMin,
      MAOrd.dMinBody, MAOrd.incr,
    Stmt.Writes] at h
  simp only [false_or, or_false] at h
  omega

lemma above_maProg : Above (fun r => r = 10 ∨ r = 11) MAOrd.maProg := by
  simp [Above, MAOrd.maProg, MAOrd.initLoop, MAOrd.initBody, MAOrd.roundLoop, MAOrd.roundBody,
      MAOrd.scanInit, MAOrd.scanLoop, MAOrd.scanBody,
    MAOrd.scanTest, MAOrd.setB, MAOrd.mark, MAOrd.edgeLoop, MAOrd.edgeBody, MAOrd.updEnd,
    MAOrd.incr, MAOrd.at_, lead]

lemma rabove_maProg : RAbove (fun r => r = 12 ∨ r = 13 ∨ r = 14) MAOrd.maProg := by
  simp [RAbove, MAOrd.maProg, MAOrd.initLoop, MAOrd.initBody, MAOrd.roundLoop, MAOrd.roundBody,
      MAOrd.scanInit, MAOrd.scanLoop, MAOrd.scanBody,
    MAOrd.scanTest, MAOrd.setB, MAOrd.mark, MAOrd.edgeLoop, MAOrd.edgeBody, MAOrd.updEnd,
    MAOrd.incr, MAOrd.at_, lead]

lemma above_degProg : Above (fun _ => False) MAOrd.degProg := by
  simp [Above, MAOrd.degProg, MAOrd.dInit, MAOrd.dInitBody, MAOrd.dEdge, MAOrd.dEdgeBody,
      MAOrd.dMin, MAOrd.dMinBody, MAOrd.incr, MAOrd.at_, lead]

lemma rabove_degProg : RAbove (fun r => r = 15) MAOrd.degProg := by
  simp [RAbove, MAOrd.degProg, MAOrd.dInit, MAOrd.dInitBody, MAOrd.dEdge, MAOrd.dEdgeBody,
      MAOrd.dMin, MAOrd.dMinBody, MAOrd.incr, MAOrd.at_, lead]

end Syntax

/-! ### Phase A: MA ordering, then the minimum degree -/

section Front

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- What the MA ordering and the degree program leave behind. -/
def FrontPost (LB : ℕ) (g : ℕ → ℕ) (st : State) : Prop :=
  ∃ ord : Fin n → ℕ, Function.Injective ord ∧ MAOrder G ord ∧
    EdgesIn G st.mem ∧ (∀ j : Fin m, st.rmem j = G.cap j) ∧
    (∀ e : Fin m, st.rmem (LB + e) = lo G ord e) ∧
    (∃ v, st.rregs 0 = G.cutCap {v}) ∧ (∀ v, st.rregs 0 ≤ G.cutCap {v}) ∧
    ∀ r, 16 ≤ r → st.regs r = g r

/-- The frame of the MA-ordering program. -/
def F1 (L : MAOrd.Lay) (st0 st : State) : Prop :=
  (∀ x, x < L.VB → st.mem x = st0.mem x) ∧ (∀ x, x < L.KB → st.rmem x = st0.rmem x) ∧
    ∀ r, ¬(2 ≤ r ∧ r ≤ 9) → st.regs r = st0.regs r

/-- **Phase A.** `maProg; degProg` gives an injective MA order, the certificate values `ℓ_e`
(for a simple loopless graph), the minimum degree in real register `0`, and keeps the input and
the registers `≥ 16`. -/
theorem front_T (L : MAOrd.Lay) {DB : ℕ} (hok : L.ok n m w) (hD : MAOrd.DOk n m DB w)
    (hLD : L.LB + m ≤ DB) (hs : Simple G) (hloop : ∀ e : Fin m, (G.ends e).1 ≠ (G.ends e).2)
    (st0 : State) (hR : MAOrd.Regs (n := n) (m := m) L st0) (h15 : st0.regs 15 = DB)
    (hd : MAOrd.Data G st0) :
    Triple w p ω (· = st0) (.seq MAOrd.maProg MAOrd.degProg)
      (fun o st => o = .normal ∧ FrontPost G L.LB st0.regs st)
      (n * (n * 44 + m * 94 + 52) + n * 20 + 15 + (n * 14 + m * 54 + n * 24 + 40) + 1) := by
  obtain ⟨hV2, hVO, hO, hmK, hKA, hAL, hL, hn0⟩ := hok
  have hok0 : L.ok n m w := ⟨hV2, hVO, hO, hmK, hKA, hAL, hL, hn0⟩
  obtain ⟨r0, r1, r10, r11, r12, r13, r14⟩ := hR
  obtain ⟨hE0, hc0⟩ := hd
  have t1 := triple_conseq (MAOrd.maProg_correct (p := p) (ω := ω) G L hok0)
    (fun st (h : st = st0) => h ▸ ⟨⟨r0, r1, r10, r11, r12, r13, r14⟩, hE0, hc0⟩)
    (fun _ _ h => h) le_rfl
  have t1' := triple_frame st0 t1 (F1 L st0) (fun N o st' c he => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun r hr => ?_⟩
    · exact (above_frame (w := w) (p := p) (ω := ω) (fun r => r = 10 ∨ r = 11) L.VB N _ st0 o st' c
        he above_maProg (by rintro r (rfl | rfl) <;> omega)).2 x hx
    · exact (rabove_frame (w := w) (p := p) (ω := ω) (fun r => r = 12 ∨ r = 13 ∨ r = 14) L.KB N _
        st0 o st' c he rabove_maProg (by rintro r (rfl | rfl | rfl) <;> omega)).2 x hx
    · exact regs_frame r N _ st0 o st' c he (fun hw => hr (maProg_writes hw)))
  have t1'' : Triple w p ω (· = st0) MAOrd.maProg (fun o st => o = .normal ∧
      ((Function.Injective (MAOrd.ordOf (n := n) L st) ∧ (∀ v, MAOrd.ordOf (n := n) L st v < n) ∧
        MAOrder G (MAOrd.ordOf L st) ∧
        (∀ v : Fin n, st.rmem (L.AB + v) =
          Section06.key G (MAOrd.ordOf L st) (MAOrd.ordOf L st v) v) ∧
        (Simple G → ∀ e : Fin m, (G.ends e).1 ≠ (G.ends e).2 →
          st.rmem (L.LB + e) = Section06.lo G (MAOrd.ordOf L st) e)) ∧ F1 L st0 st))
      (n * (n * 44 + m * 94 + 52) + n * 20 + 15) :=
    triple_conseq t1' (fun st h => h) (fun o st ⟨⟨ho, hpost⟩, hF⟩ => ⟨ho, hpost, hF⟩) le_rfl
  refine triple_seq t1'' ?_
  rintro st1 ⟨⟨hinj, hlt, hMA, hatt, hlo⟩, hmem1, hrmem1, hreg1⟩
  have s0 : st1.regs 0 = n := (hreg1 0 (by omega)).trans r0
  have s1 : st1.regs 1 = m := (hreg1 1 (by omega)).trans r1
  have s15 : st1.regs 15 = DB := (hreg1 15 (by omega)).trans h15
  have hE1 : EdgesIn G st1.mem := fun j => by
    have := j.2
    rw [hmem1 _ (by omega), hmem1 _ (by omega)]; exact hE0 j
  have hc1 : ∀ j : Fin m, st1.rmem j = G.cap j := fun j => by
    have := j.2
    rw [hrmem1 _ (by omega)]; exact hc0 j
  have t2 := triple_conseq (MAOrd.degProg_triple (p := p) (ω := ω) G hD)
    (fun st (h : st = st1) => h ▸ ⟨s0, s1, s15, hE1, hc1⟩) (fun _ _ h => h) le_rfl
  have t2' := triple_frame st1 t2 (fun st => st.mem = st1.mem ∧
      (∀ x, x < DB → st.rmem x = st1.rmem x) ∧ ∀ r, ¬(3 ≤ r ∧ r ≤ 8) → st.regs r = st1.regs r)
    (fun N o st' c he => by
      refine ⟨funext fun x => ?_, fun x hx => ?_, fun r hr => ?_⟩
      · exact (above_frame (w := w) (p := p) (ω := ω) (fun _ => False) (x + 1) N _ st1 o st' c he
          above_degProg (fun _ h => h.elim)).2 x (by omega)
      · exact (rabove_frame (w := w) (p := p) (ω := ω) (fun r => r = 15) DB N _ st1 o st' c he
          rabove_degProg (by rintro r rfl; omega)).2 x hx
      · exact regs_frame r N _ st1 o st' c he (fun hw => hr (degProg_writes hw)))
  refine (triple_conseq t2' (fun st h => h) ?_ le_rfl) st1 rfl
  rintro o st2 ⟨⟨ho, -, ⟨v0, hv0⟩, hmin⟩, hm2, hr2, hg2⟩
  refine ⟨ho, MAOrd.ordOf L st1, hinj, hMA, by rw [hm2]; exact hE1, fun j => ?_, fun e => ?_,
    ⟨v0, hv0⟩, hmin, fun r hr => ?_⟩
  · have := j.2; rw [hr2 _ (by omega)]; exact hc1 j
  · have := e.2; rw [hr2 _ (by omega)]; exact hlo hs e (hloop e)
  · rw [hg2 r (by omega), hreg1 r (by omega)]

end Front

/-! ### The selection, mathematically -/

section Select

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (Hv : ℕ → ℝ) (δ : ℝ)

/-- Edge `k` is contracted: `δ < 3 h_k` (`Hv k` stands for `h_k`). -/
def spP (k : ℕ) : Prop := δ < Hv k + Hv k + Hv k

instance (k : ℕ) : Decidable (spP Hv δ k) := by unfold spP; infer_instance

/-- The contracted edges. -/
def selSet : Finset (Fin m) := univ.filter fun j => spP Hv δ j

/-- The auxiliary graph with `2m` edges: edge `2j` is `(u_j, v_j)` if `j` is contracted and the
loop `(u_j, u_j)` otherwise; edge `2j + 1` is the loop `(v_j, v_j)`. -/
def HM : Multigraph (Fin n) (Fin (2 * m)) where
  ends e :=
    let k : Fin m := ⟨e / 2, by omega⟩
    if (e : ℕ) % 2 = 0 then ((G.ends k).1, if spP Hv δ k then (G.ends k).2 else (G.ends k).1)
    else ((G.ends k).2, (G.ends k).2)
  cap _ := 0
  cap_nonneg _ := le_rfl

lemma HM_step (e : Fin (2 * m)) :
    G.Joined (selSet Hv δ) ((HM G Hv δ).ends e).1 ((HM G Hv δ).ends e).2 := by
  simp only [HM]
  split_ifs with h1 h2
  · exact Section08.joined_of_mem G (mem_filter.2 ⟨mem_univ _, h2⟩)
  · exact Section08.joined_refl G _ _
  · exact Section08.joined_refl G _ _

/-- **Connectivity in `HM` is connectivity by the contracted edges.** -/
theorem joinedHM_iff (x y : Fin n) :
    (HM G Hv δ).Joined univ x y ↔ G.Joined (selSet Hv δ) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Section08.joined_refl G _ _
    | tail _ hab ih =>
      obtain ⟨e, -, h1 | h1⟩ := hab
      · have := HM_step G Hv δ e; rw [h1] at this
        exact Section08.joined_trans G ih this
      · have := HM_step G Hv δ e; rw [h1] at this
        exact Section08.joined_trans G ih (Section08.joined_symm G this)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      obtain ⟨j, hj, h1⟩ := hab
      have hs : spP Hv δ j := (mem_filter.1 hj).2
      let e : Fin (2 * m) := ⟨2 * j, by omega⟩
      have he : (HM G Hv δ).ends e = G.ends j := by
        have h2 : (2 * (j : ℕ)) / 2 = j := by omega
        simp only [HM, e, h2, Nat.mul_mod_right, ite_true, hs, ite_true]
      refine Relation.ReflTransGen.tail ih ⟨e, mem_univ _, ?_⟩
      rw [he]; exact h1

end Select

/-! ### The program (after phase A) -/

section Prog

/-- The address `2j + off` (`j` in register `26`). -/
def e2 (off : ℕ) : Expr := .bin .add (.bin .mul (.const 2) (.reg 26)) (.const off)

/-- One edge of the copy pass: `A + 2j + off := mem(2j + off)`. -/
def cpBody : Stmt :=
  .seq (.store (Boruvka.eA 0) (.load (e2 0)))
    (.seq (.store (Boruvka.eA 1) (.load (e2 1))) Boruvka.incJ)

/-- Phase B: copy the edge array to `A`. -/
def cpLoop : Stmt := .loop (.bin .lt (.reg 26) (.reg 21)) cpBody

/-- `h_j = ℓ_j + c_j` (`ℓ_j` at real address `LB + j`, `LB` in register `23`). -/
def hh : RExpr := .add (.load (.bin .add (.reg 23) (.reg 26))) (.load (.reg 26))

/-- `[δ < 3 h_j]` (`δ` in real register `0`). -/
def selM : Expr := .rlt (.reg 0) (.add (.add hh hh) hh)

/-- `s v + (1 − s) u` with `s = selM`. -/
def midM : Expr :=
  .bin .add (.bin .mul selM (.reg 28)) (.bin .mul (.bin .sub (.const 1) selM) (.reg 27))

/-- One edge of the pass writing `HM`. -/
def hBodyM : Stmt :=
  .seq (.assign 27 (.load (Boruvka.eA 0)))
    (.seq (.assign 28 (.load (Boruvka.eA 1)))
      (.seq (.store (Boruvka.e4 1) midM)
        (.seq (.store (Boruvka.e4 0) (.reg 27))
          (.seq (.store (Boruvka.e4 2) (.reg 28))
            (.seq (.store (Boruvka.e4 3) (.reg 28)) Boruvka.incJ)))))

/-- Phase C: write `HM`. -/
def hLoopM : Stmt := .loop (.bin .lt (.reg 26) (.reg 21)) hBodyM

/-- The part after the MA ordering and the minimum degree. -/
def restProg : Stmt :=
  .seq Boruvka.zeroJ (.seq cpLoop (.seq Boruvka.zeroJ (.seq hLoopM
    (.seq Boruvka.callCC (.seq Boruvka.zeroJ Boruvka.cLoop)))))

/-- **One level of Matula's algorithm on the machine.** -/
def matulaStep : Stmt := .seq (.seq MAOrd.maProg MAOrd.degProg) restProg

end Prog

/-! ### Expression values -/

section Eval

variable {w : ℕ}

lemma hh_eval (st : State) (ha : st.regs 23 + st.regs 26 < 2 ^ w) :
    hh.eval w st = some (st.rmem (st.regs 23 + st.regs 26) + st.rmem (st.regs 26)) := by
  simp [hh, RExpr.eval, Expr.eval, BinOp.eval, ha]

lemma selM_eval (st : State) (hw : 0 < w) (ha : st.regs 23 + st.regs 26 < 2 ^ w) :
    selM.eval w st = some (if st.rregs 0 <
      (st.rmem (st.regs 23 + st.regs 26) + st.rmem (st.regs 26)) +
        (st.rmem (st.regs 23 + st.regs 26) + st.rmem (st.regs 26)) +
          (st.rmem (st.regs 23 + st.regs 26) + st.rmem (st.regs 26)) then 1 else 0) := by
  simp [selM, Expr.eval, RExpr.eval, hh_eval st ha, hw]

lemma midM_eval (st : State) (hw : 2 < 2 ^ w) (ha : st.regs 23 + st.regs 26 < 2 ^ w)
    (u1 : st.regs 27 < 2 ^ w) (u2 : st.regs 28 < 2 ^ w) :
    midM.eval w st = some (if st.rregs 0 <
      (st.rmem (st.regs 23 + st.regs 26) + st.rmem (st.regs 26)) +
        (st.rmem (st.regs 23 + st.regs 26) + st.rmem (st.regs 26)) +
          (st.rmem (st.regs 23 + st.regs 26) + st.rmem (st.regs 26))
      then st.regs 28 else st.regs 27) := by
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; norm_num at hw
    · exact h
  have h1 : 1 < 2 ^ w := by omega
  have hs := selM_eval st hw0 ha
  split_ifs at hs ⊢ with hc
  · simp [midM, Expr.eval, BinOp.eval, hs, u2, h1]
  · simp [midM, Expr.eval, BinOp.eval, hs, u1, h1]

end Eval

/-! ### Invariants -/

section Inv

variable (n m Bc LB Co A : ℕ) (EU EV : ℕ → ℕ) (Hv : ℕ → ℝ) (δ : ℝ)

/-- The real data: `δ` in real register `0`, and `ℓ_k + c_k = h_k` in real memory. -/
def RD (st : State) : Prop := st.rregs 0 = δ ∧ ∀ k < m, st.rmem (LB + k) + st.rmem k = Hv k

/-- Copy-pass invariant. -/
def JC (j : ℕ) (st : State) : Prop :=
  Boruvka.Base n m Bc LB Co A st ∧ st.regs 26 = j ∧ j ≤ m ∧
    (∀ k < m, st.mem (2 * k) = EU k ∧ st.mem (2 * k + 1) = EV k) ∧
    (∀ k < j, st.mem (A + 2 * k) = EU k ∧ st.mem (A + 2 * k + 1) = EV k) ∧ RD m LB Hv δ st

/-- The second slot of edge `2k` of `HM`. -/
def midVM (k : ℕ) : ℕ := if spP Hv δ k then EV k else EU k

/-- `HM`-pass invariant. -/
def JH (j : ℕ) (st : State) : Prop :=
  Boruvka.Base n m Bc LB Co A st ∧ st.regs 26 = j ∧ j ≤ m ∧ Boruvka.Inp m A EU EV st ∧
    RD m LB Hv δ st ∧
    ∀ k < j, st.mem (4 * k) = EU k ∧ st.mem (4 * k + 1) = midVM EU EV Hv δ k ∧
      st.mem (4 * k + 2) = EV k ∧ st.mem (4 * k + 3) = EV k

end Inv

/-! ### The loop bodies -/

section Bodies

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc LB Co A : ℕ} {EU EV : ℕ → ℕ}
  {Hv : ℕ → ℝ} {δ : ℝ}

theorem cpBody_T (hL : Boruvka.Lay w n m Bc LB Co A) (j : ℕ) (hj : j < m) :
    Triple w p ω (JC n m Bc LB Co A EU EV Hv δ j) cpBody
      (fun o st => o = .normal ∧ JC n m Bc LB Co A EU EV Hv δ (j + 1) st) 40 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, h26, -, hin, hcp, hrd⟩ := hst
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  have hw2 : 2 < 2 ^ w := by omega
  obtain ⟨mu, mv⟩ := hin j hj
  have b1 : A + 2 * j + 1 < 2 ^ w := by omega
  have b2 : 2 * j + 1 < 2 ^ w := by omega
  have hbw : j + 1 < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := A + 2 * j + 0) (v := EU j) ?_ ?_)
    (CCLin.T_seq (CCLin.T_store (x := A + 2 * j + 1) (v := EV j) ?_ ?_)
      (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_))) ?_
  · have : A + 2 * j < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    simp [Boruvka.eA, Expr.eval, BinOp.eval, *]
  · have : 2 * j < 2 ^ w := by omega
    simp [e2, Expr.eval, BinOp.eval, *]
  · have : A + 2 * j < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    simp [Boruvka.eA, Expr.eval, BinOp.eval, *]
  · have : 2 * j < 2 ^ w := by omega
    have hne : 2 * j + 1 ≠ A + 2 * j := by omega
    simp [e2, Expr.eval, BinOp.eval, h26, hw2, this, b2, hw0, Function.update_of_ne hne, mv]
  · simp [Expr.eval, BinOp.eval, h26, hbw, hw0]
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, fun k hk => ?_, fun k hk => ?_,
      hrd⟩
    all_goals first
      | (simp [Function.update_apply, h20, h21, h22, h23, h24, h25]; done)
      | skip
    · dsimp only
      refine ⟨?_, ?_⟩
      · repeat rw [Function.update_of_ne (by omega)]
        exact (hin k hk).1
      · repeat rw [Function.update_of_ne (by omega)]
        exact (hin k hk).2
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨a1, a2⟩ := hcp k hk
        refine ⟨?_, ?_⟩ <;> (repeat rw [Function.update_of_ne (by omega)]) <;> assumption
      · refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; simp
        · simp
  · simp [Boruvka.eA, e2, Expr.size]

theorem hBodyM_T (hL : Boruvka.Lay w n m Bc LB Co A) (hE : ∀ k < m, EU k < n ∧ EV k < n)
    (j : ℕ) (hj : j < m) :
    Triple w p ω (JH n m Bc LB Co A EU EV Hv δ j) hBodyM
      (fun o st => o = .normal ∧ JH n m Bc LB Co A EU EV Hv δ (j + 1) st) 120 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, h26, -, hin, hrd, hH⟩ := hst
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  have hw2 : 2 < 2 ^ w := by omega
  have hw4 : 4 < 2 ^ w := by omega
  obtain ⟨hu, hv⟩ := hE j hj
  obtain ⟨mu, mv⟩ := hin j hj
  set u := EU j
  set v := EV j
  set st1 : State := { st with regs := Function.update st.regs 27 u } with hst1
  set st2 : State := { st1 with regs := Function.update st1.regs 28 v } with hst2
  have s23 : st2.regs 23 = LB := by simp [st2, st1, h23]
  have s26 : st2.regs 26 = j := by simp [st2, st1, h26]
  have s27 : st2.regs 27 = u := by simp [st2, st1]
  have s28 : st2.regs 28 = v := by simp [st2, st1]
  have srm : st2.rmem = st.rmem := rfl
  have srr : st2.rregs = st.rregs := rfl
  have hmid := midM_eval st2 hw2 (by rw [s23, s26]; omega) (by rw [s27]; omega)
    (by rw [s28]; omega)
  rw [s23, s26, s27, s28, srm, srr, hrd.1, hrd.2 j hj] at hmid
  have hmv : (if δ < Hv j + Hv j + Hv j then v else u) = midVM EU EV Hv δ j := rfl
  rw [hmv] at hmid
  have e4v : ∀ off, off < 4 → (Boruvka.e4 off).eval w st2 = some (4 * j + off) := by
    intro off ho
    have : 4 * j + off < 2 ^ w := by omega
    have : 4 * j < 2 ^ w := by omega
    have : off < 2 ^ w := by omega
    simp [Boruvka.e4, Expr.eval, BinOp.eval, *]
  have hbw : j + 1 < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := u) ?_)
    (CCLin.T_seq (CCLin.T_assign (v := v) ?_)
      (CCLin.T_seq (CCLin.T_store (x := 4 * j + 1) (v := midVM EU EV Hv δ j)
          (e4v 1 (by norm_num)) hmid)
        (CCLin.T_seq (CCLin.T_store (x := 4 * j + 0) (v := u) ?_ ?_)
          (CCLin.T_seq (CCLin.T_store (x := 4 * j + 2) (v := v) ?_ ?_)
            (CCLin.T_seq (CCLin.T_store (x := 4 * j + 3) (v := v) ?_ ?_)
              (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_))))))) ?_
  · have : A + 2 * j < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    simp [Boruvka.eA, Expr.eval, BinOp.eval, *]
  · have : A + 2 * j + 1 < 2 ^ w := by omega
    have : A + 2 * j < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    simp [Boruvka.eA, Expr.eval, BinOp.eval, *]
  · exact e4v 0 (by norm_num)
  · simp [Expr.eval]
  · exact e4v 2 (by norm_num)
  · simp [Expr.eval]
  · exact e4v 3 (by norm_num)
  · simp [Expr.eval]
  · simp [Expr.eval, BinOp.eval, h26, hbw, hw0]
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, fun k hk => ?_, hrd,
      fun k hk => ?_⟩
    all_goals first
      | (simp [Function.update_apply, h20, h21, h22, h23, h24, h25]; done)
      | skip
    · dsimp only
      refine ⟨?_, ?_⟩
      · repeat rw [Function.update_of_ne (by omega)]
        exact (hin k hk).1
      · repeat rw [Function.update_of_ne (by omega)]
        exact (hin k hk).2
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨a1, a2, a3, a4⟩ := hH k hk
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat rw [Function.update_of_ne (by omega)]) <;> assumption
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          simp only [Nat.add_zero, Function.update_self]; rfl
        · repeat rw [Function.update_of_ne (by omega)]
          simp
        · rw [Function.update_of_ne (by omega)]; simp only [Function.update_self]; rfl
        · simp only [Function.update_self]; rfl
  · simp [Boruvka.eA, Boruvka.e4, midM, selM, hh, Expr.size, RExpr.size]

end Bodies

/-! ### Assembly of phases B–F -/

section Assembly

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc LB Co A : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {Hv : ℕ → ℝ} {δ : ℝ}

/-- The array written by the `HM` pass is the edge array of `HM`. -/
lemma edgesHM {mem : ℕ → ℕ}
    (hH : ∀ k < m, mem (4 * k) = Boruvka.EU G k ∧
      mem (4 * k + 1) = midVM (Boruvka.EU G) (Boruvka.EV G) Hv δ k ∧
      mem (4 * k + 2) = Boruvka.EV G k ∧ mem (4 * k + 3) = Boruvka.EV G k) :
    EdgesIn (HM G Hv δ) mem := by
  intro e
  have he : (e : ℕ) / 2 < m := by omega
  obtain ⟨a1, a2, a3, a4⟩ := hH _ he
  have hk : Boruvka.EU G ((e : ℕ) / 2) = ((G.ends ⟨(e : ℕ) / 2, he⟩).1 : ℕ) := by
    simp [Boruvka.EU, he]
  have hk' : Boruvka.EV G ((e : ℕ) / 2) = ((G.ends ⟨(e : ℕ) / 2, he⟩).2 : ℕ) := by
    simp [Boruvka.EV, he]
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  · have h2 : 2 * (e : ℕ) = 4 * ((e : ℕ) / 2) := by omega
    simp only [HM, h, ↓reduceIte]
    rw [h2]
    refine ⟨by rw [a1, hk], ?_⟩
    rw [a2]
    unfold midVM
    split_ifs <;> simp [hk, hk']
  · have h2 : 2 * (e : ℕ) = 4 * ((e : ℕ) / 2) + 2 := by omega
    simp only [HM, h, one_ne_zero, ↓reduceIte]
    rw [h2]
    exact ⟨by rw [a3, hk'], by rw [show 4 * ((e : ℕ) / 2) + 2 + 1 = 4 * ((e : ℕ) / 2) + 3 by ring,
      a4, hk']⟩

/-- The state after the labelling. -/
def MidM (n m Bc LB Co A : ℕ) (G : Multigraph (Fin n) (Fin m)) (Hv : ℕ → ℝ) (δ : ℝ)
    (st : State) : Prop :=
  Boruvka.Base n m Bc LB Co A st ∧ EdgesIn (HM G Hv δ) st.mem ∧
    (∀ x : Fin n, st.mem (Bc + x) < st.regs 5) ∧
    (∀ x y : Fin n, st.mem (Bc + x) = st.mem (Bc + y) ↔ (HM G Hv δ).Joined univ x y) ∧
    (∀ l < st.regs 5, ∃ x : Fin n, st.mem (Bc + x) = l)

theorem callCC_TM (hL : Boruvka.Lay w n m Bc LB Co A) :
    Triple w p ω (JH n m Bc LB Co A (Boruvka.EU G) (Boruvka.EV G) Hv δ m) Boruvka.callCC
      (fun o st => o = .normal ∧ MidM n m Bc LB Co A G Hv δ st) (352 * n + 780 * m + 71) := by
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hcc := CCLin.componentsLin_triple (w := w) (p := p) (ω := ω) (G := HM G Hv δ) (B := Bc)
    (by omega) (by omega)
  have core : Triple w p ω (fun st => st.regs 20 = n ∧ st.regs 21 = m ∧ st.regs 22 = Bc ∧
      EdgesIn (HM G Hv δ) st.mem) Boruvka.callCC
      (fun o st => o = .normal ∧ EdgesIn (HM G Hv δ) st.mem ∧
        (∀ x : Fin n, st.mem (Bc + x) < st.regs 5) ∧
        (∀ x y : Fin n, st.mem (Bc + x) = st.mem (Bc + y) ↔ (HM G Hv δ).Joined univ x y) ∧
        (∀ l < st.regs 5, ∃ x : Fin n, st.mem (Bc + x) = l)) (352 * n + 780 * m + 71) := by
    refine Boruvka.lift fun st ⟨h20, h21, h22, hE⟩ => ?_
    have hmm : m + m < 2 ^ w := by omega
    refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := n) ?_)
      (CCLin.T_seq (CCLin.T_assign (v := 2 * m) ?_)
        (CCLin.T_seq (CCLin.T_assign (v := Bc) ?_)
          (triple_conseq hcc (fun x hx => ?_) (fun _ _ h => h) le_rfl)))) ?_
    · simp [Expr.eval, h20]
    · simp [Expr.eval, BinOp.eval, h21, hmm, two_mul]
    · simp [Expr.eval, h22]
    · subst hx; simp; exact hE
    · simp [Expr.size]; omega
  have hf := Boruvka.triple_frame_high core (fun r hr => by
    simp only [Boruvka.callCC, Stmt.Writes, not_or]
    exact ⟨by omega, by omega, by omega, Boruvka.componentsLin_not_writes r hr⟩)
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, -, -, -, -, hH⟩ := hst
  refine triple_conseq (hf st.regs) (fun x hx => ?_) (fun o x ⟨⟨ho, hE, h1, h2, h3⟩, hg⟩ => ?_)
    le_rfl
  · subst hx; exact ⟨⟨h20, h21, h22, edgesHM hH⟩, fun _ _ => rfl⟩
  · refine ⟨ho, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hE, h1, h2, h3⟩
    · rw [hg 20 (by norm_num)]; exact h20
    · rw [hg 21 (by norm_num)]; exact h21
    · rw [hg 22 (by norm_num)]; exact h22
    · rw [hg 23 (by norm_num)]; exact h23
    · rw [hg 24 (by norm_num)]; exact h24
    · rw [hg 25 (by norm_num)]; exact h25

lemma hM_ofM {M0 : ℕ → ℕ} (hE : EdgesIn (HM G Hv δ) M0) :
    ∀ k < m, M0 (4 * k) = Boruvka.EU G k ∧ M0 (4 * k + 2) = Boruvka.EV G k := by
  intro k hk
  have e1 := (hE ⟨2 * k, by omega⟩).1
  have e2 := (hE ⟨2 * k + 1, by omega⟩).1
  have d1 : (2 * k) / 2 = k := by omega
  have d2 : (2 * k + 1) / 2 = k := by omega
  have m2 : (2 * k + 1) % 2 = 1 := by omega
  simp only [HM, d1, d2, m2, Nat.mul_mod_right, one_ne_zero, ↓reduceIte] at e1 e2
  refine ⟨?_, ?_⟩
  · rw [show 4 * k = 2 * (2 * k) by ring, e1]; simp [Boruvka.EU, hk]
  · rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, e2]; simp [Boruvka.EV, hk]

/-- The postcondition of the contraction, in terms of the selection `selSet`. -/
def FinalS (n m Bc Co : ℕ) (G : Multigraph (Fin n) (Fin m)) (Hv : ℕ → ℝ) (δ : ℝ)
    (st : State) : Prop :=
  ∃ c : ℕ, ∃ π : Fin n → Fin c, st.regs 5 = c ∧ (∀ x : Fin n, st.mem (Bc + x) = π x) ∧
    Function.Surjective π ∧ (∀ x y, π x = π y ↔ G.Joined (selSet Hv δ) x y) ∧
    ∀ j : Fin m, st.mem (Co + 2 * j) = ((G.quotient π).ends j).1 ∧
      st.mem (Co + 2 * j + 1) = ((G.quotient π).ends j).2

theorem tail_TM (hL : Boruvka.Lay w n m Bc LB Co A) :
    Triple w p ω (MidM n m Bc LB Co A G Hv δ) (.seq Boruvka.zeroJ Boruvka.cLoop)
      (fun o st => o = .normal ∧ FinalS n m Bc Co G Hv δ st) (m * 64 + 7) := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, hEd, hlt, hjn, hsur⟩ := hst
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw1 : 1 < 2 ^ w := by omega
  have hEn : ∀ k < m, Boruvka.EU G k < n ∧ Boruvka.EV G k < n := fun k hk =>
    ⟨Boruvka.EU_lt hk, Boruvka.EV_lt hk⟩
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := Boruvka.I4 n m Bc LB Co A (Boruvka.EU G) (Boruvka.EV G) (st.regs 5) st.mem) (r := 26)
    (rb := 21) (N := m) (body := Boruvka.cBody) (b := 60) hw1 (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩)
    (fun j hj => Boruvka.cBody_T hL hEn (hM_ofM hEd) j hj)
  refine triple_cost_mono (triple_seq (CCLin.T_fin (CCLin.T_assign (v := 0)
    (by simp [Expr.eval])) ?_) (triple_conseq hloop (fun x hx => hx)
      (fun o x ⟨ho, hI⟩ => ⟨ho, ?_⟩) le_rfl)) ?_
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, by simp, fun a _ => rfl,
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩ <;> simp [*]
  · obtain ⟨-, -, -, h5, hfr, hout⟩ := hI
    refine ⟨st.regs 5, fun x => ⟨st.mem (Bc + x), hlt x⟩, h5, fun x => ?_, fun l => ?_,
      fun x y => ?_, fun j => ?_⟩
    · exact hfr _ (Or.inr ⟨by omega, by have := x.2; omega⟩)
    · obtain ⟨x, hx⟩ := hsur l l.2
      exact ⟨x, Fin.ext hx⟩
    · rw [← joinedHM_iff, ← hjn x y, Fin.ext_iff]
    · obtain ⟨o1, o2⟩ := hout j j.2
      refine ⟨?_, ?_⟩
      · rw [o1]; simp [Multigraph.quotient, Boruvka.EU_fin]
      · rw [o2]; simp [Multigraph.quotient, Boruvka.EV_fin]
  · simp [Expr.size]; omega

/-- Frame for real register `0`. -/
theorem triple_rregs0 {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω P s Q B) (hs : ¬ RAssigns 0 s) (d : ℝ) :
    Triple w p ω (fun st => P st ∧ st.rregs 0 = d) s (fun o st => Q o st ∧ st.rregs 0 = d) B := by
  rintro st ⟨hP, hd⟩
  obtain ⟨N, o, st', c, he, hQ, hc⟩ := h st hP
  exact ⟨N, o, st', c, he, ⟨hQ, (rregs_frame 0 N s st o st' c he hs).trans hd⟩, hc⟩

lemma callCC_noR : ¬ RAssigns 0 Boruvka.callCC := by
  simp [RAssigns, Boruvka.callCC, CCLin.componentsLin, CCLin.setup, CCLin.initLoopL,
    CCLin.initBody, CCLin.buildLoop, CCLin.buildBody, CCLin.dfsLoop, CCLin.dfsBody, CCLin.busyS,
    CCLin.idleS, CCLin.scanS, CCLin.popS, CCLin.pushS, CCLin.openS]

lemma tail_noR : ¬ RAssigns 0 (.seq Boruvka.zeroJ Boruvka.cLoop) := by
  simp [RAssigns, Boruvka.zeroJ, Boruvka.cLoop, Boruvka.cBody, Boruvka.incJ]

/-- **Phases B–F.** From the state after phase A (edge array at `0`, `δ` and `ℓ_k + c_k = h_k`
in real memory), the rest of the program writes the contraction by `selSet Hv δ`. -/
theorem rest_T (hL : Boruvka.Lay w n m Bc LB Co A) :
    Triple w p ω (fun st => Boruvka.Base n m Bc LB Co A st ∧ EdgesIn G st.mem ∧
        RD m LB Hv δ st) restProg
      (fun o st => o = .normal ∧ FinalS n m Bc Co G Hv δ st ∧ st.rregs 0 = δ)
      (352 * n + 1012 * m + 100) := by
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw1 : 1 < 2 ^ w := by omega
  have hEn : ∀ k < m, Boruvka.EU G k < n ∧ Boruvka.EV G k < n := fun k hk =>
    ⟨Boruvka.EU_lt hk, Boruvka.EV_lt hk⟩
  have z : ∀ (P Q : State → Prop),
      (∀ st, P st → Q { st with regs := Function.update st.regs 26 0 }) →
      Triple w p ω P Boruvka.zeroJ (fun o st => o = .normal ∧ Q st) 2 := fun P Q h =>
    Boruvka.lift fun st hst =>
      CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval])) ⟨rfl, h st hst⟩
  have baseZ : ∀ st : State, Boruvka.Base n m Bc LB Co A st →
      Boruvka.Base n m Bc LB Co A { st with regs := Function.update st.regs 26 0 } := by
    rintro st ⟨h20, h21, h22, h23, h24, h25⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
  have t1 := z (fun st => Boruvka.Base n m Bc LB Co A st ∧ EdgesIn G st.mem ∧ RD m LB Hv δ st)
    (JC n m Bc LB Co A (Boruvka.EU G) (Boruvka.EV G) Hv δ 0) (fun st ⟨hb, hin, hrd⟩ =>
    ⟨baseZ st hb, by simp, by omega,
      fun k hk => by
        obtain ⟨a, b⟩ := hin ⟨k, hk⟩
        exact ⟨by rw [a]; simp [Boruvka.EU, hk], by rw [b]; simp [Boruvka.EV, hk]⟩,
      fun k hk => absurd hk (Nat.not_lt_zero _), hrd⟩)
  have t2 := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := JC n m Bc LB Co A (Boruvka.EU G) (Boruvka.EV G) Hv δ)
    (r := 26) (rb := 21) (N := m) (body := cpBody) (b := 40) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩) (fun j hj => cpBody_T hL j hj)
  have t3 := z (JC n m Bc LB Co A (Boruvka.EU G) (Boruvka.EV G) Hv δ m)
    (JH n m Bc LB Co A (Boruvka.EU G) (Boruvka.EV G) Hv δ 0)
    (fun st ⟨hb, _, _, _, hcp, hrd⟩ => ⟨baseZ st hb, by simp, by omega, fun k hk => hcp k hk,
      hrd, fun k hk => absurd hk (Nat.not_lt_zero _)⟩)
  have t4 := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := JH n m Bc LB Co A (Boruvka.EU G) (Boruvka.EV G) Hv δ)
    (r := 26) (rb := 21) (N := m) (body := hBodyM) (b := 120) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩) (fun j hj => hBodyM_T hL hEn j hj)
  have t5 : Triple w p ω (JH n m Bc LB Co A (Boruvka.EU G) (Boruvka.EV G) Hv δ m) Boruvka.callCC
      (fun o st => o = .normal ∧ (MidM n m Bc LB Co A G Hv δ st ∧ st.rregs 0 = δ))
      (352 * n + 780 * m + 71) :=
    triple_conseq (triple_rregs0 (callCC_TM (p := p) (ω := ω) (G := G) (Hv := Hv)
    (δ := δ) hL) callCC_noR δ)
    (fun st (h : JH n m Bc LB Co A (Boruvka.EU G) (Boruvka.EV G) Hv δ m st) => ⟨h, h.2.2.2.2.1.1⟩)
    (fun o st ⟨⟨ho, hM⟩, hd⟩ => ⟨ho, hM, hd⟩) le_rfl
  have t6 := triple_rregs0 (tail_TM (p := p) (ω := ω) (G := G) (Hv := Hv) (δ := δ) hL) tail_noR δ
  have t6' : Triple w p ω (fun st => MidM n m Bc LB Co A G Hv δ st ∧ st.rregs 0 = δ)
      (.seq Boruvka.zeroJ Boruvka.cLoop)
      (fun o st => o = .normal ∧ FinalS n m Bc Co G Hv δ st ∧ st.rregs 0 = δ) (m * 64 + 7) :=
    triple_conseq t6 (fun st h => h) (fun o st ⟨⟨ho, hF⟩, hd⟩ => ⟨ho, hF, hd⟩) le_rfl
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4 (triple_seq t5 t6'))))
  exact triple_cost_mono hall (by ring_nf; omega)

end Assembly

/-! ### The whole program and what it means -/

section Main

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ} (G : Multigraph (Fin n) (Fin m))

/-- The final postcondition: labels `π` onto `0, …, c − 1` (`c` in register `5`) whose fibres are
the components of the edges with `h_e > δ/3`, and the contracted edge array at `Co`. -/
def FinalM (n m Bc Co : ℕ) (G : Multigraph (Fin n) (Fin m)) (δ : ℝ) (ord : Fin n → ℕ)
    (st : State) : Prop :=
  ∃ c : ℕ, ∃ π : Fin n → Fin c, st.regs 5 = c ∧ (∀ x : Fin n, st.mem (Bc + x) = π x) ∧
    Function.Surjective π ∧
    (∀ x y, π x = π y ↔ G.Joined (univ.filter fun e => δ / 3 < hi G ord e) x y) ∧
    ∀ j : Fin m, st.mem (Co + 2 * j) = ((G.quotient π).ends j).1 ∧
      st.mem (Co + 2 * j + 1) = ((G.quotient π).ends j).2

/-- `h_k` as a function of `k : ℕ` (`0` beyond `m`). -/
def hvOf (ord : Fin n → ℕ) : ℕ → ℝ := fun k => if h : k < m then hi G ord ⟨k, h⟩ else 0

lemma hvOf_fin (ord : Fin n → ℕ) (e : Fin m) : hvOf G ord e = hi G ord e := by
  simp [hvOf, e.2]

/-- **Matula's step on the machine.** On a simple loopless multigraph (edge ends at `2j, 2j+1`,
capacities at real addresses `j`; registers `0, 1, 10–15` for the MA and degree programs and
`20–25 = n, m, Bc, LB, Co, A`), `matulaStep` halts with an injective MA order `ord`, the minimum
degree `δ` in real register `0`, and the labels and contracted edge array of the contraction of
the edges with `h_e > δ/3`. Cost `O(n² + nm)`. -/
theorem matulaStep_triple (L : MAOrd.Lay) {DB Bc Co A : ℕ} (hok : L.ok n m w)
    (hD : MAOrd.DOk n m DB w) (hLD : L.LB + m ≤ DB) (hBL : Boruvka.Lay w n m Bc L.LB Co A)
    (hs : Simple G) (hloop : ∀ e : Fin m, (G.ends e).1 ≠ (G.ends e).2) :
    Triple w p ω (fun st => MAOrd.Regs (n := n) (m := m) L st ∧ st.regs 15 = DB ∧
        Boruvka.Base n m Bc L.LB Co A st ∧ MAOrd.Data G st) matulaStep
      (fun o st => o = .normal ∧ ∃ (ord : Fin n → ℕ) (δ : ℝ), Function.Injective ord ∧
        MAOrder G ord ∧ IsMinDeg G δ ∧ st.rregs 0 = δ ∧ FinalM n m Bc Co G δ ord st)
      (n * (n * 44 + m * 94 + 52) + 450 * n + 1100 * m + 200) := by
  refine Boruvka.lift fun st0 ⟨hR, h15, hB, hd⟩ => ?_
  have tF := front_T (p := p) (ω := ω) G L hok hD hLD hs hloop st0 hR h15 hd
  refine triple_cost_mono (triple_seq (B₂ := 352 * n + 1012 * m + 100) tF ?_) ?_
  · refine Boruvka.lift fun st1 hF => ?_
    obtain ⟨ord, hinj, hMA, hE, hcap, hlo, ⟨v0, hv0⟩, hmin, hg⟩ := hF
    set δ := st1.rregs 0 with hδdef
    have hB1 : Boruvka.Base n m Bc L.LB Co A st1 := by
      obtain ⟨h20, h21, h22, h23, h24, h25⟩ := hB
      exact ⟨(hg 20 (by norm_num)).trans h20, (hg 21 (by norm_num)).trans h21,
        (hg 22 (by norm_num)).trans h22, (hg 23 (by norm_num)).trans h23,
        (hg 24 (by norm_num)).trans h24, (hg 25 (by norm_num)).trans h25⟩
    have hRD : RD m L.LB (hvOf G ord) δ st1 := by
      refine ⟨rfl, fun k hk => ?_⟩
      rw [show st1.rmem (L.LB + k) = lo G ord ⟨k, hk⟩ from hlo ⟨k, hk⟩,
        show st1.rmem k = G.cap ⟨k, hk⟩ from hcap ⟨k, hk⟩]
      simp [hvOf, hk, Section06.hi]
    have tR := rest_T (p := p) (ω := ω) (G := G) (Hv := hvOf G ord) (δ := δ) hBL
    refine triple_conseq tR (fun st h => h ▸ ⟨hB1, hE, hRD⟩) ?_ le_rfl
    rintro o st ⟨ho, ⟨c, π, h5, hl, hsur, hfib, hout⟩, hd⟩
    have hsel : selSet (hvOf G ord) δ = univ.filter fun e => δ / 3 < hi G ord e := by
      ext e
      simp only [selSet, spP, Finset.mem_filter, Finset.mem_univ, true_and, hvOf_fin]
      constructor <;> intro h <;> linarith
    refine ⟨ho, ord, δ, hinj, hMA, ⟨⟨v0, hv0.symm⟩, hmin⟩, hd, c, π, h5, hl, hsur,
      fun x y => ?_, hout⟩
    rw [hfib, hsel]
  · ring_nf; linarith

/-- **Handshake** for a loopless multigraph. -/
theorem sum_degree_loopless (hloop : ∀ e : Fin m, (G.ends e).1 ≠ (G.ends e).2) :
    ∑ v, G.cutCap {v} = 2 * ∑ e, G.cap e := by
  unfold Multigraph.cutCap Multigraph.capOf Multigraph.boundary
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have hne := hloop e
  have hcr : ∀ v, G.Crosses {v} e ↔ v = (G.ends e).1 ∨ v = (G.ends e).2 := by
    intro v
    simp only [Multigraph.Crosses, mem_singleton]
    constructor
    · intro h; by_contra hc; push Not at hc
      exact h (by rw [eq_iff_iff]; exact ⟨fun h1 => absurd h1.symm hc.1,
        fun h2 => absurd h2.symm hc.2⟩)
    · rintro (rfl | rfl)
      · intro h; exact hne (((eq_iff_iff.1 h).1 rfl).symm)
      · intro h; exact hne ((eq_iff_iff.1 h).2 rfl)
  rw [← sum_filter, show univ.filter (fun v => G.Crosses {v} e) = {(G.ends e).1, (G.ends e).2} by
    ext v; simp [hcr]]
  rw [sum_pair hne]; ring

/-- **What one machine level gives.** From the output of `matulaStep` (an injective MA order, the
minimum degree `δ > 0`, surjective labels whose fibres are the components of `{e | h_e > δ/3}`):
the contraction removes at least one vertex (`c < n`), and Matula's guarantee holds: for any value
`aQ` within the guarantee on the contracted graph (when `c ≥ 2`), the level's value
`if 1 < c then min δ aQ else δ` lies in `[λ, 3λ]` (`matula_step_MA`). -/
theorem matulaStep_level {ord : Fin n → ℕ} {δ : ℝ} {c : ℕ} {π : Fin n → Fin c}
    (hinj : Function.Injective ord) (hMA : MAOrder G ord) (hδ : IsMinDeg G δ) (hs : Simple G)
    (hloop : ∀ e : Fin m, (G.ends e).1 ≠ (G.ends e).2) (hπ : Function.Surjective π)
    (hfib : ∀ x y, π x = π y ↔ G.Joined (univ.filter fun e => δ / 3 < hi G ord e) x y)
    (hpos : 0 < δ) (hn : 1 < n) :
    c < n ∧ ∀ aQ : ℝ, (1 < c → (G.quotient π).minCut ≤ aQ ∧ aQ ≤ 3 * (G.quotient π).minCut) →
      G.minCut ≤ (if 1 < c then min δ aQ else δ) ∧
        (if 1 < c then min δ aQ else δ) ≤ 3 * G.minCut := by
  have hn' : 1 < Fintype.card (Fin n) := by simpa using hn
  refine ⟨?_, fun aQ haQ => ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨e, he⟩ : ∃ e : Fin m, δ / 3 < hi G ord e := by
      by_contra hno
      push Not at hno
      have hlight := contracted_light (G := G) hinj hloop hs (k := δ / 3) (by positivity)
      have hall : univ.filter (fun e => ¬δ / 3 < hi G ord e) = univ :=
        filter_true_of_mem fun e _ => not_lt.2 (hno e)
      rw [hall] at hlight
      have hdeg := sum_degree_loopless G hloop
      have hlow : (n : ℝ) * δ ≤ ∑ v, G.cutCap {v} := by
        calc (n : ℝ) * δ = ∑ _v : Fin n, δ := by simp
          _ ≤ ∑ v, G.cutCap {v} := sum_le_sum fun v _ => hδ.2 v
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [Fintype.card_fin] at hlight
      nlinarith [mul_pos (by linarith : (0 : ℝ) < n + 2) hpos]
    have hne := hloop e
    have hc : Fintype.card (Fin c) < Fintype.card (Fin n) :=
      Fintype.card_lt_of_surjective_not_injective π hπ fun hi' => hne (hi' ((hfib _ _).2
        (Section08.joined_of_mem G (mem_filter.2 ⟨mem_univ _, he⟩))))
    simpa using hc
  · have h := (matula_step_MA (G := G) hinj hloop hs hMA hpos hδ.1 hπ
      (fun u v huv => (hfib u v).1 huv) hn' (aQ := aQ) (fun h => haQ (by simpa using h))).1
    simpa only [Fintype.card_fin] using h

end Main

end

end ExactMinCut.Model.Programs.MatulaStep

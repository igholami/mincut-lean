import Mathlib
import ExactMinCut.Model.Programs.KKTVerify
import ExactMinCut.Model.Programs.Frames
import ExactMinCut.Graph.KKT

/-!
# A verified maximum spanning forest program (deterministic substitute for the KKT recursion)

Paper reference: the linear-time maximum spanning forest of Karger, Klein and Tarjan used in §7–§8
(mathematics in `Graph/KKT.lean`).

**What this file provides.** A machine program `msfProg` that marks, for every edge `f` of a
multigraph `G` on `Fin n` with edges `Fin m` and real weights `R`, whether `f` belongs to the
maximum spanning forest, using the cycle/cut characterization (`mem_maxST_iff`): `f` is a forest
edge iff its endpoints are **not** joined by the edges strictly heavier than `f`.

For each edge `f` the program
1. writes an auxiliary edge array `H_f` at word addresses `0, …, 2m − 1`: edge `g` keeps its ends
   if `R f < R g` (one opaque real comparison) and becomes the loop `(u_g, u_g)` otherwise;
2. runs the verified linear-time component labelling `CCLin.componentsLin` on `H_f`;
3. stores `1 − [label(u_f) = label(v_f)]` at `Z + 2m + f`.

**Frames.** `componentsLin` is verified at a smaller word size `w₀`; its execution is lifted to the
machine's word size `w ≥ w₀` (`exec_widen`), and at word size `w₀` all of its stores stay below
`2^{w₀}` (`below_frame`), so the original edge array and the output flags, placed at
`Z ≥ 2^{w₀}`, survive. Its registers `≥ 14` survive by `regs_frame`, and the real memory (the
weights) by `rmem_frame`.

**Main results.**
* `heavier_joined_iff`: connectivity in `H_f` is connectivity in `G` by the edges heavier than `f`.
* `msfProg_triple`: the program halts and writes, for every edge `f`,
  `mem (Z + 2m + f) = 1` iff the ends of `f` are not joined by heavier edges, and `0` otherwise.
  Cost `≤ m (352 n + 450 m + 250) + 30`, i.e. `O(m (n + m))`.
* `msfProg_maxST`: with distinct weights and `T` the maximum spanning tree (`IsMaxSTOn univ`), the
  flag of `f` is `1` iff `f ∈ T`; when `G` spans, `T` exists and is unique (`maxST_eq_kruskal`), so
  the program computes it.

**Not covered (honest scope).** This is *not* the randomized KKT recursion and does not reach its
expected linear time, nor the `O((m + n) log n)` bound: the cost is `O(m (n + m))`. The KKT
recursion (random sampling, recursive calls on the sample and on the light edges, two Borůvka rounds
per level) is not implemented on the machine; its verified ingredients are `Frames.boruvka2`,
`PathMin`'s fast light filter and the mathematics in `Graph/KKT.lean`.
-/

namespace ExactMinCut.Model.Programs.KKTFull

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.Boruvka (EU EV EU_fin EV_fin EU_lt EV_lt W)

noncomputable section

/-! ### The auxiliary graph `H_f` -/

section Graph

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ)

/-- The second end of edge `k` in `H_f`: its own second end if `k` is heavier than `f`, else its
first end (a loop). -/
def hv (f k : ℕ) : ℕ := if R f < R k then EV G k else EU G k

/-- The auxiliary graph `H_f`: the edges heavier than `f`, every other edge turned into a loop. -/
def Hf (f : Fin m) : Multigraph (Fin n) (Fin m) where
  ends k := if R f < R k then G.ends k else ((G.ends k).1, (G.ends k).1)
  cap := G.cap
  cap_nonneg := G.cap_nonneg

/-- The heavier edges. -/
def heavier (f : Fin m) : Finset (Fin m) := univ.filter fun g => W R f < W R g

variable {G R}

/-- **Connectivity in `H_f`** is connectivity in `G` by the edges heavier than `f`. -/
theorem heavier_joined_iff (f : Fin m) (x y : Fin n) :
    (Hf G R f).Joined univ x y ↔ G.Joined (heavier R f) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hst ih =>
      obtain ⟨e, -, hends⟩ := hst
      by_cases hl : R f < R e
      · have he : (Hf G R f).ends e = G.ends e := by simp [Hf, hl]
        rw [he] at hends
        exact Relation.ReflTransGen.tail ih ⟨e, mem_filter.2 ⟨mem_univ _, hl⟩, hends⟩
      · have he : (Hf G R f).ends e = ((G.ends e).1, (G.ends e).1) := by simp [Hf, hl]
        rw [he] at hends
        have hbc : b = c := by
          rcases hends with h | h <;> simp only [Prod.mk.injEq] at h <;> rw [← h.1, ← h.2]
        rw [← hbc]; exact ih
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hst ih =>
      obtain ⟨e, he, hends⟩ := hst
      have hl : R f < R e := (mem_filter.1 he).2
      have he' : (Hf G R f).ends e = G.ends e := by simp [Hf, hl]
      exact Relation.ReflTransGen.tail ih ⟨e, mem_univ _, he' ▸ hends⟩

open Classical in
/-- The flag of edge `j`: `1` iff its ends are not joined by heavier edges. -/
def flagv (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (j : Fin m) : ℕ :=
  if G.Joined (heavier R j) (G.ends j).1 (G.ends j).2 then 0 else 1

lemma hf_edges (f : Fin m) {mem : ℕ → ℕ}
    (h : ∀ k < m, mem (2 * k) = EU G k ∧ mem (2 * k + 1) = hv G R f k) :
    EdgesIn (Hf G R f) mem := by
  intro j
  obtain ⟨a, b⟩ := h j j.2
  refine ⟨?_, ?_⟩
  · rw [a, EU_fin]; by_cases hl : R f < R j <;> simp [Hf, hl]
  · rw [b]; unfold hv
    by_cases hl : R f < R j
    · simp [Hf, hl, EV_fin]
    · simp [Hf, hl, EU_fin]

end Graph

/-! ### The program -/

/-- `2 · reg 31 + off` (an address in `H_f`). -/
def e2 (off : ℕ) : Expr := .bin .add (.bin .mul (.const 2) (.reg 31)) (.const off)

/-- `reg 34 + 2 · reg r + off` (an address in the original edge array). -/
def eZ (r off : ℕ) : Expr := .bin .add (.reg 34) (.bin .add (.bin .mul (.const 2) (.reg r)) (.const off))

/-- One step of building `H_f`. -/
def buildBody : Stmt :=
  .seq (.store (e2 0) (.load (eZ 31 0)))
    (.seq (.cond (.rlt (.load (.reg 30)) (.load (.reg 31)))
        (.store (e2 1) (.load (eZ 31 1))) (.store (e2 1) (.load (eZ 31 0))))
      (.assign 31 (.bin .add (.reg 31) (.const 1))))

/-- Build `H_f`. -/
def buildLoop : Stmt := .loop (.bin .lt (.reg 31) (.reg 33)) buildBody

/-- Set up and call the component labelling. -/
def callCC (n m B : ℕ) : Stmt :=
  .seq (.assign 0 (.const n)) (.seq (.assign 1 (.const m)) (.seq (.assign 2 (.const B))
    (.seq (.assign 9 (.const 0)) CCLin.componentsLin)))

/-- Store the flag of edge `f`. -/
def flagS (B : ℕ) : Stmt :=
  .store (.bin .add (.reg 35) (.reg 30))
    (.bin .sub (.const 1) (.bin .eq (.load (.bin .add (.const B) (.load (eZ 30 0))))
      (.load (.bin .add (.const B) (.load (eZ 30 1))))))

/-- One outer iteration. -/
def outerBody (n m B : ℕ) : Stmt :=
  .seq (.assign 31 (.const 0)) (.seq buildLoop (.seq (callCC n m B)
    (.seq (flagS B) (.assign 30 (.bin .add (.reg 30) (.const 1))))))

/-- **The maximum spanning forest program.** -/
def msfProg (n m B Z : ℕ) : Stmt :=
  .seq (.assign 30 (.const 0)) (.seq (.assign 33 (.const m)) (.seq (.assign 34 (.const Z))
    (.seq (.assign 35 (.const (Z + 2 * m))) (.loop (.bin .lt (.reg 30) (.reg 33)) (outerBody n m B)))))

/-! ### Frames for the component labelling -/

section Frames

open CCLin

lemma componentsLin_below : Below (· = 9) CCLin.componentsLin := by
  simp [Below, SafeA, CCLin.componentsLin, CCLin.setup, CCLin.initLoopL, CCLin.initBody,
    CCLin.buildLoop, CCLin.buildBody, CCLin.dfsLoop, CCLin.dfsBody, CCLin.busyS, CCLin.idleS,
    CCLin.scanS, CCLin.popS, CCLin.pushS, CCLin.openS]

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **Component labelling with frames.** -/
theorem cc_frame (hle : w₀ ≤ w) {n m B : ℕ} {H : Multigraph (Fin n) (Fin m)} (hBm : 2 * m ≤ B)
    (hW : B + 3 * n + 2 * m + 2 < 2 ^ w₀) (S : State) :
    Triple w p ω (fun st => st = S ∧ S.regs 0 = n ∧ S.regs 1 = m ∧ S.regs 2 = B ∧
        EdgesIn H S.mem ∧ S.regs 9 < 2 ^ w₀) CCLin.componentsLin
      (fun o st => o = .normal ∧
        (∀ x y : Fin n, st.mem (B + x) = st.mem (B + y) ↔ H.Joined univ x y) ∧
        (∀ x, 2 ^ w₀ ≤ x → st.mem x = S.mem x) ∧ st.rmem = S.rmem ∧
        ∀ r, 14 ≤ r → st.regs r = S.regs r)
      (352 * n + 390 * m + 60) := by
  rintro st ⟨rfl, h0, h1, h2, hE, h9⟩
  obtain ⟨N, o, st', c, he, ⟨ho, -, -, hlab, -⟩, hc⟩ :=
    CCLin.componentsLin_triple (w := w₀) (p := p) (ω := ω) (G := H) hBm hW st ⟨h0, h1, h2, hE⟩
  refine ⟨N, o, st', c, exec_widen hle N _ _ _ he, ⟨ho, hlab, ?_, ?_, ?_⟩, hc⟩
  · exact (below_frame (· = 9) N _ _ _ _ _ he componentsLin_below (by rintro r rfl; exact h9)).2
  · exact rmem_frame N _ _ _ _ _ he Frames.componentsLin_no_rstore
  · intro r hr; exact regs_frame r N _ _ _ _ _ he (Boruvka.componentsLin_not_writes r hr)

end Frames

/-! ### Invariants -/

/-- The layout. -/
structure KLay (w₀ w n m B Z : ℕ) : Prop where
  hle : w₀ ≤ w
  hBm : 2 * m ≤ B
  hW0 : B + 3 * n + 2 * m + 2 < 2 ^ w₀
  hZ : 2 ^ w₀ ≤ Z
  hW : Z + 3 * m + 2 < 2 ^ w

section Inv

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (Z : ℕ)

/-- The persistent facts: original edges, weights and the flags of the first `f` edges. -/
def Keep (f : ℕ) (st : State) : Prop :=
  st.regs 30 = f ∧ st.regs 33 = m ∧ st.regs 34 = Z ∧ st.regs 35 = Z + 2 * m ∧ f ≤ m ∧
    (∀ k < m, st.mem (Z + 2 * k) = EU G k ∧ st.mem (Z + 2 * k + 1) = EV G k) ∧
    (∀ k < m, st.rmem k = R k) ∧
    ∀ j : Fin m, (j : ℕ) < f → st.mem (Z + 2 * m + j) = flagv G R j

/-- The inner invariant: `H_f` written for the first `g` edges. -/
def Inner (f g : ℕ) (st : State) : Prop :=
  Keep G R Z f st ∧ st.regs 31 = g ∧ g ≤ m ∧
    ∀ k < g, st.mem (2 * k) = EU G k ∧ st.mem (2 * k + 1) = hv G R f k

/-- After the labelling: the persistent facts and labels for `H_f`. -/
def Mid (B : ℕ) (f : Fin m) (st : State) : Prop :=
  Keep G R Z f st ∧ ∀ x y : Fin n, st.mem (B + x) = st.mem (B + y) ↔ (Hf G R f).Joined univ x y

end Inv

/-! ### Body proofs -/

section Bodies

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m B Z : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ}

lemma e2_eval (hL : KLay w₀ w n m B Z) (st : State) {g off : ℕ} (hg : g < m) (ho : off < 2)
    (h31 : st.regs 31 = g) : (e2 off).eval w st = some (2 * g + off) := by
  have W := hL.hW; have := hL.hZ
  have : 2 * g + off < 2 ^ w := by omega
  have : 2 * g < 2 ^ w := by omega
  have : off < 2 ^ w := by omega
  have : 2 < 2 ^ w := by omega
  simp [e2, Expr.eval, BinOp.eval, *]

lemma eZ_eval (hL : KLay w₀ w n m B Z) (st : State) {r g off : ℕ} (hg : g < m) (ho : off < 2)
    (hr : st.regs r = g) (h34 : st.regs 34 = Z) :
    (eZ r off).eval w st = some (Z + 2 * g + off) := by
  have W := hL.hW
  have : Z + (2 * g + off) < 2 ^ w := by omega
  have : 2 * g + off < 2 ^ w := by omega
  have : 2 * g < 2 ^ w := by omega
  have : off < 2 ^ w := by omega
  have : 2 < 2 ^ w := by omega
  simp [eZ, Expr.eval, BinOp.eval, *]
  omega

lemma keep_upd_mem {f : ℕ} {st : State} (hL : KLay w₀ w n m B Z) (hK : Keep G R Z f st) {a v : ℕ}
    (ha : a < 2 ^ w₀) :
    Keep G R Z f { st with mem := Function.update st.mem a v, touched := st.touch a } := by
  have := hL.hZ
  obtain ⟨h30, h33, h34, h35, hf, hO, hR, hF⟩ := hK
  refine ⟨h30, h33, h34, h35, hf, fun k hk => ?_, hR, fun j hj => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hO k hk
  · dsimp only
    rw [Function.update_of_ne (by omega)]; exact hF j hj

lemma keep_upd_reg {f : ℕ} {st : State} (hK : Keep G R Z f st) {r v : ℕ} (hr : r ≠ 30)
    (h33 : r ≠ 33) (h34 : r ≠ 34) (h35 : r ≠ 35) :
    Keep G R Z f { st with regs := Function.update st.regs r v } := by
  obtain ⟨a30, a33, a34, a35, hf, hO, hR, hF⟩ := hK
  refine ⟨?_, ?_, ?_, ?_, hf, hO, hR, hF⟩ <;> dsimp only <;>
    rw [Function.update_of_ne (by omega)] <;> assumption

/-- One step of the build loop. -/
theorem buildBody_T (hL : KLay w₀ w n m B Z) (f : Fin m) (g : ℕ) (hg : g < m) :
    Triple w p ω (Inner G R Z f g) buildBody
      (fun o st => o = .normal ∧ Inner G R Z f (g + 1) st) 45 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨hK, h31, -, hH⟩ := hst
  have hK' := hK
  obtain ⟨h30, h33, h34, h35, hfm, hO, hR, hF⟩ := hK'
  have W := hL.hW; have W0 := hL.hW0; have hZ := hL.hZ; have hBm := hL.hBm
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  have hw0' : 0 < w := Nat.pos_of_ne_zero hw0
  obtain ⟨o1, o2⟩ := hO g hg
  have lt0 : 2 * g + 0 < 2 ^ w₀ := by omega
  have lt1 : 2 * g + 1 < 2 ^ w₀ := by omega
  -- state after the first store
  set st1 : State :=
    { st with mem := Function.update st.mem (2 * g + 0) (EU G g), touched := st.touch (2 * g + 0) }
    with hst1
  have hK1 : Keep G R Z f st1 := keep_upd_mem hL hK lt0
  have m1a : st1.mem (Z + 2 * g + 0) = EU G g := by
    simp only [hst1]; rw [Function.update_of_ne (by omega)]; simpa using o1
  have m1b : st1.mem (Z + 2 * g + 1) = EV G g := by
    simp only [hst1]; rw [Function.update_of_ne (by omega)]; exact o2
  have r30 : st1.regs 30 = f := by rw [hst1]; exact h30
  have r31 : st1.regs 31 = g := by rw [hst1]; exact h31
  have r34 : st1.regs 34 = Z := by rw [hst1]; exact h34
  have rr : st1.rmem = st.rmem := by rw [hst1]
  have mem1 : st1.mem = Function.update st.mem (2 * g + 0) (EU G g) := by rw [hst1]
  have hcomp : (Expr.rlt (.load (.reg 30)) (.load (.reg 31))).eval w st1 =
      some (if R f < R g then 1 else 0) := by
    simp [Expr.eval, RExpr.eval, hw0', r30, r31, rr, hR f f.2, hR g hg]
  -- the conditional store, then the increment
  have post : ∀ v, v = hv G R f g →
      Triple w p ω
        (· = { st1 with mem := Function.update st1.mem (2 * g + 1) v, touched := st1.touch (2 * g + 1) })
        (.assign 31 (.bin .add (.reg 31) (.const 1)))
        (fun o st' => o = .normal ∧ Inner G R Z f (g + 1) st') 4 := by
    intro v hv'
    refine CCLin.T_fin (CCLin.T_assign (v := g + 1) ?_) ?_
    · have : g + 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, r31, this, hw0]
    · refine ⟨rfl, keep_upd_reg (keep_upd_mem hL hK1 lt1) (by omega) (by omega) (by omega)
        (by omega), by simp, by omega, fun k hk => ?_⟩
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨a, b⟩ := hH k hk
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega), mem1, Function.update_of_ne (by omega)]; exact a
        · rw [Function.update_of_ne (by omega), mem1, Function.update_of_ne (by omega)]; exact b
      · refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega), mem1]; simp
        · simp [hv']
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := 2 * g + 0) (v := EU G g)
      (e2_eval hL st hg (by norm_num) h31) ?_) (CCLin.T_seq (B₁ := 20)
        (st₁ := { st1 with mem := Function.update st1.mem (2 * g + 1) (hv G R f g), touched := st1.touch (2 * g + 1) })
        ?_ (post _ rfl))) ?_
  · simp [Expr.eval, eZ_eval hL st hg (by norm_num : 0 < 2) h31 h34, o1]
  · by_cases hl : R f < R g
    · have hval : hv G R f g = EV G g := by simp [hv, hl]
      rw [hval]
      refine triple_conseq (CCLin.T_condT (v := 1) (by rw [hcomp]; simp [hl]) one_ne_zero
        (CCLin.T_store (x := 2 * g + 1) (v := EV G g)
          (e2_eval hL st1 hg (by norm_num) r31) ?_))
        (fun _ h => h) (fun _ _ h => h) (by simp [e2, eZ, Expr.size, RExpr.size])
      simp [Expr.eval, eZ_eval hL st1 hg (by norm_num : 1 < 2) r31
        r34, m1b]
    · have hval : hv G R f g = EU G g := by simp [hv, hl]
      rw [hval]
      refine triple_cost_mono (CCLin.T_condF (by rw [hcomp]; simp [hl])
        (CCLin.T_store (x := 2 * g + 1) (v := EU G g)
          (e2_eval hL st1 hg (by norm_num) r31) ?_)) (by simp [e2, eZ, Expr.size, RExpr.size])
      simp only [Expr.eval]
      rw [eZ_eval hL st1 hg (by norm_num : 0 < 2) r31 r34]
      exact congrArg some m1a
  · simp [e2, eZ, Expr.size]

/-- The build loop writes `H_f`. -/
theorem buildLoop_T (hL : KLay w₀ w n m B Z) (f : Fin m) :
    Triple w p ω (Inner G R Z f 0) buildLoop
      (fun o st => o = .normal ∧ Inner G R Z f m st) (m * 49 + 4) := by
  have W := hL.hW
  have hw1 : 1 < 2 ^ w := by omega
  exact Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := Inner G R Z f) (r := 31) (rb := 33) (N := m)
    (body := buildBody) (b := 45) hw1 (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩)
    (fun j hj => buildBody_T hL f j hj)



lemma pow_le_of_lay (hL : KLay w₀ w n m B Z) : 2 ^ w₀ ≤ 2 ^ w :=
  Nat.pow_le_pow_right (by norm_num) hL.hle

/-- Setting up and calling the labelling. -/
theorem callCC_T (hL : KLay w₀ w n m B Z) (f : Fin m) :
    Triple w p ω (Inner G R Z f m) (callCC n m B)
      (fun o st => o = .normal ∧ Mid G R Z B f st) (352 * n + 390 * m + 72) := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨hK, -, -, hH⟩ := hst
  have W := hL.hW; have W0 := hL.hW0; have hZ := hL.hZ; have hBm := hL.hBm
  have hp := pow_le_of_lay hL
  have cn : n < 2 ^ w := by omega
  have cm : m < 2 ^ w := by omega
  have cB : B < 2 ^ w := by omega
  have c0 : 0 < 2 ^ w := by omega
  have hEd : EdgesIn (Hf G R f) st.mem := hf_edges f hH
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := n) (by simp [Expr.eval, cn]))
    (CCLin.T_seq (CCLin.T_assign (v := m) (by simp [Expr.eval, cm]))
      (CCLin.T_seq (CCLin.T_assign (v := B) (by simp [Expr.eval, cB]))
        (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
          (triple_conseq (cc_frame (p := p) (ω := ω) (H := Hf G R f) hL.hle hL.hBm hL.hW0 _)
            (fun x hx => ⟨hx, by simp, by simp, by simp, hEd, by simp⟩) ?_ le_rfl))))) ?_
  · rintro o x ⟨ho, hlab, hmem, hrm, hregs⟩
    refine ⟨ho, ?_, hlab⟩
    obtain ⟨h30, h33, h34, h35, hfm, hO, hR, hF⟩ := hK
    have rg : ∀ r, 14 ≤ r → x.regs r = st.regs r := by
      intro r hr; rw [hregs r hr]; dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    refine ⟨(rg 30 (by norm_num)).trans h30, (rg 33 (by norm_num)).trans h33,
      (rg 34 (by norm_num)).trans h34, (rg 35 (by norm_num)).trans h35, hfm, fun k hk => ?_,
      fun k hk => by rw [hrm]; exact hR k hk, fun j hj => ?_⟩
    · rw [hmem _ (by omega), hmem _ (by omega)]; exact hO k hk
    · rw [hmem _ (by omega)]; exact hF j hj
  · simp [Expr.size]; omega

lemma eval_bin {w : ℕ} (op : BinOp) {a b : Expr} (st : State) {x y : ℕ} (ha : a.eval w st = some x)
    (hb : b.eval w st = some y) (h : op.eval x y < 2 ^ w) :
    (Expr.bin op a b).eval w st = some (op.eval x y) := by
  simp [Expr.eval, ha, hb, h]

lemma eval_load {w : ℕ} {a : Expr} (st : State) {x : ℕ} (ha : a.eval w st = some x) :
    (Expr.load a).eval w st = some (st.mem x) := by
  simp [Expr.eval, ha]

lemma eq_le_one (x y : ℕ) : BinOp.eval .eq x y ≤ 1 := by
  simp only [BinOp.eval]; split_ifs <;> omega

lemma eval_const {w : ℕ} (st : State) {k : ℕ} (h : k < 2 ^ w) :
    (Expr.const k).eval w st = some k := by
  simp [Expr.eval, h]

/-- Storing the flag and advancing. -/
theorem flag_T (hL : KLay w₀ w n m B Z) (f : Fin m) :
    Triple w p ω (Mid G R Z B f) (.seq (flagS B) (.assign 30 (.bin .add (.reg 30) (.const 1))))
      (fun o st => o = .normal ∧ Keep G R Z ((f : ℕ) + 1) st) 40 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨⟨h30, h33, h34, h35, hfm, hO, hR, hF⟩, hlab⟩ := hst
  have W := hL.hW; have W0 := hL.hW0; have hZ := hL.hZ; have hBm := hL.hBm
  have hp := pow_le_of_lay hL
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  obtain ⟨o1, o2⟩ := hO f f.2
  set u : Fin n := (G.ends f).1
  set v : Fin n := (G.ends f).2
  have hu : EU G f = u := EU_fin f
  have hv' : EV G f = v := EV_fin f
  have cB : B < 2 ^ w := by omega
  have bu : B + (u : ℕ) < 2 ^ w := by have := u.2; omega
  have bv : B + (v : ℕ) < 2 ^ w := by have := v.2; omega
  have adr : Z + 2 * m + f < 2 ^ w := by have := f.2; omega
  have ev0 := eZ_eval (r := 30) hL st f.2 (by norm_num : 0 < 2) h30 h34
  have ev1 := eZ_eval (r := 30) hL st f.2 (by norm_num : 1 < 2) h30 h34
  have hval : (if st.mem (B + u) = st.mem (B + v) then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hfl : 1 - (if st.mem (B + u) = st.mem (B + v) then 1 else 0) = flagv G R f := by
    unfold flagv
    have key : st.mem (B + u) = st.mem (B + v) ↔
        G.Joined (heavier R f) (G.ends f).1 (G.ends f).2 := by
      rw [hlab u v, heavier_joined_iff]
    by_cases h : st.mem (B + u) = st.mem (B + v)
    · have h' := key.1 h; simp [h, h']
    · have h' : ¬G.Joined (heavier R f) (G.ends f).1 (G.ends f).2 := fun h' => h (key.2 h')
      simp [h, h']
  have hfb : flagv G R f < 2 ^ w := by
    have : flagv G R f ≤ 1 := by unfold flagv; split_ifs <;> omega
    omega
  have f1 : (f : ℕ) + 1 < 2 ^ w := by have := f.2; omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := Z + 2 * m + f) (v := flagv G R f)
      ?_ ?_) (CCLin.T_fin (CCLin.T_assign (v := (f : ℕ) + 1) ?_) ?_)) ?_
  · simp [Expr.eval, BinOp.eval, h35, h30, adr]
  · have one : (1 : ℕ) < 2 ^ w := by omega
    have o1' : st.mem (Z + 2 * (f : ℕ) + 0) = u := by rw [← hu]; simpa using o1
    have o2' : st.mem (Z + 2 * (f : ℕ) + 1) = v := by rw [← hv']; exact o2
    have a1 := eval_bin .add st (eval_const st cB) (eval_load st ev0)
      (by show B + st.mem (Z + 2 * (f : ℕ) + 0) < 2 ^ w; rw [o1']; exact bu)
    have a2 := eval_bin .add st (eval_const st cB) (eval_load st ev1)
      (by show B + st.mem (Z + 2 * (f : ℕ) + 1) < 2 ^ w; rw [o2']; exact bv)
    have a3 := eval_bin .eq st (eval_load st a1) (eval_load st a2)
      (lt_of_le_of_lt (eq_le_one _ _) one)
    have a4 := eval_bin .sub st (eval_const st one) a3
      (lt_of_le_of_lt (by simp only [BinOp.eval]; omega) one)
    rw [a4]
    simp only [BinOp.eval, o1', o2']
    rw [hfl]
  · simp [Expr.eval, BinOp.eval, h30, f1, hw0]
  · refine ⟨rfl, ?_, ?_, ?_, ?_, by have := f.2; omega, fun k hk => ?_, hR, fun j hj => ?_⟩
    · simp
    · simp [h33]
    · simp [h34]
    · simp [h35]
    · dsimp only
      obtain ⟨a, b⟩ := hO k hk
      exact ⟨by rw [Function.update_of_ne (by omega)]; exact a,
        by rw [Function.update_of_ne (by omega)]; exact b⟩
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · rw [Function.update_of_ne (by omega)]; exact hF j hj
      · have : j = f := Fin.ext hj
        subst this; simp
  · simp [eZ, Expr.size]

/-- One outer iteration: flag edge `f`. -/
theorem outerBody_T (hL : KLay w₀ w n m B Z) (f : Fin m) :
    Triple w p ω (Keep G R Z f) (outerBody n m B)
      (fun o st => o = .normal ∧ Keep G R Z ((f : ℕ) + 1) st) (352 * n + 450 * m + 200) := by
  have W := hL.hW
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  have t1 : Triple w p ω (Keep G R Z f) (.assign 31 (.const 0))
      (fun o st => o = .normal ∧ Inner G R Z f 0 st) 2 :=
    Boruvka.lift fun st hst => CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
      ⟨rfl, keep_upd_reg hst (by norm_num) (by norm_num) (by norm_num) (by norm_num), by simp,
        Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  have hall := triple_seq t1 (triple_seq (buildLoop_T (p := p) (ω := ω) (G := G) (R := R) hL f)
    (triple_seq (callCC_T (p := p) (ω := ω) hL f) (flag_T (p := p) (ω := ω) hL f)))
  exact triple_cost_mono hall (by ring_nf; omega)

/-- The main loop. -/
theorem mainLoop_T (hL : KLay w₀ w n m B Z) :
    Triple w p ω (Keep G R Z 0) (.loop (.bin .lt (.reg 30) (.reg 33)) (outerBody n m B))
      (fun o st => o = .normal ∧ Keep G R Z m st) (m * (352 * n + 450 * m + 204) + 4) := by
  have W := hL.hW
  have hw1 : 1 < 2 ^ w := by omega
  exact Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := Keep G R Z) (r := 30) (rb := 33) (N := m)
    (body := outerBody n m B) (b := 352 * n + 450 * m + 200) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => outerBody_T hL ⟨j, hj⟩)

end Bodies

/-! ### Main results -/

section Main

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m B Z : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ}

/-- **The maximum spanning forest program.** From the original edge array at `Z` and the weights at
real addresses `0, …, m − 1`, the program halts and writes at `Z + 2m + f` the flag of every edge
`f`: `1` iff the ends of `f` are not joined by the edges heavier than `f`. Cost
`≤ m (352 n + 450 m + 250) + 30`. -/
theorem msfProg_triple (hL : KLay w₀ w n m B Z) :
    Triple w p ω (fun st =>
        (∀ k < m, st.mem (Z + 2 * k) = EU G k ∧ st.mem (Z + 2 * k + 1) = EV G k) ∧
        ∀ k < m, st.rmem k = R k)
      (msfProg n m B Z)
      (fun o st => o = .normal ∧ ∀ j : Fin m, st.mem (Z + 2 * m + j) = flagv G R j)
      (m * (352 * n + 450 * m + 250) + 30) := by
  have W := hL.hW
  have cm : m < 2 ^ w := by omega
  have cZ : Z < 2 ^ w := by omega
  have cZ2 : Z + 2 * m < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  refine Boruvka.lift fun st ⟨hO, hR⟩ => ?_
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := m) (by simp [Expr.eval, cm]))
      (CCLin.T_seq (CCLin.T_assign (v := Z) (by simp [Expr.eval, cZ]))
        (CCLin.T_seq (CCLin.T_assign (v := Z + 2 * m) (by simp [Expr.eval, cZ2]))
          (triple_conseq (mainLoop_T (p := p) (ω := ω) (G := G) (R := R) hL)
            (fun x hx => ?_) (fun o x ⟨ho, hK⟩ => ⟨ho, fun j => hK.2.2.2.2.2.2.2 j j.2⟩)
            le_rfl))))) ?_
  · subst hx
    refine ⟨by simp, by simp, by simp, by simp, Nat.zero_le _, fun k hk => hO k hk,
      fun k hk => hR k hk, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · simp [Expr.size]; ring_nf; omega

/-- **It computes the maximum spanning forest.** With distinct weights and `T` the maximum spanning
tree of `G` (which exists and is unique when `G` spans, `maxST_eq_kruskal`), the flag of every edge
`f` is `1` iff `f ∈ T`. -/
theorem flagv_eq_maxST {T : Finset (Fin m)} (hT : G.IsMaxSTOn univ (W R) T)
    (hw : Set.InjOn (W R) ((univ : Finset (Fin m)) : Set (Fin m))) (f : Fin m) :
    flagv G R f = if f ∈ T then 1 else 0 := by
  have h := mem_maxST_iff hT hw (mem_univ f)
  unfold flagv
  by_cases hf : f ∈ T
  · have hn : ¬G.Joined (heavier R f) (G.ends f).1 (G.ends f).2 := (h.1 hf)
    simp [hf, hn]
  · have hj : G.Joined (heavier R f) (G.ends f).1 (G.ends f).2 := by
      by_contra hn; exact hf (h.2 hn)
    simp [hf, hj]

/-- **The program computes the maximum spanning tree.** -/
theorem msfProg_maxST (hL : KLay w₀ w n m B Z) {T : Finset (Fin m)}
    (hT : G.IsMaxSTOn univ (W R) T)
    (hw : Set.InjOn (W R) ((univ : Finset (Fin m)) : Set (Fin m))) :
    Triple w p ω (fun st =>
        (∀ k < m, st.mem (Z + 2 * k) = EU G k ∧ st.mem (Z + 2 * k + 1) = EV G k) ∧
        ∀ k < m, st.rmem k = R k)
      (msfProg n m B Z)
      (fun o st => o = .normal ∧ ∀ j : Fin m, st.mem (Z + 2 * m + j) = if j ∈ T then 1 else 0)
      (m * (352 * n + 450 * m + 250) + 30) :=
  triple_conseq (msfProg_triple (p := p) (ω := ω) hL) (fun _ h => h)
    (fun _ _ ⟨ho, h⟩ => ⟨ho, fun j => (h j).trans (flagv_eq_maxST hT hw j)⟩) le_rfl

/-- When `G` spans and weights are distinct, the maximum spanning tree exists, so the program's
flags are exactly its indicator. -/
theorem msfProg_spans [Nonempty (Fin n)] (hL : KLay w₀ w n m B Z) (hspan : G.Spans univ)
    (hw : Set.InjOn (W R) ((univ : Finset (Fin m)) : Set (Fin m))) :
    ∃ T, G.IsMaxSTOn univ (W R) T ∧ (∀ T', G.IsMaxSTOn univ (W R) T' → T' = T) ∧
      Triple w p ω (fun st =>
          (∀ k < m, st.mem (Z + 2 * k) = EU G k ∧ st.mem (Z + 2 * k + 1) = EV G k) ∧
          ∀ k < m, st.rmem k = R k)
        (msfProg n m B Z)
        (fun o st => o = .normal ∧ ∀ j : Fin m, st.mem (Z + 2 * m + j) = if j ∈ T then 1 else 0)
        (m * (352 * n + 450 * m + 250) + 30) := by
  obtain ⟨l, -, -, hK, huniq⟩ := maxST_eq_kruskal G hw hspan
  exact ⟨_, hK, huniq, msfProg_maxST hL hK hw⟩

end Main

end

end ExactMinCut.Model.Programs.KKTFull

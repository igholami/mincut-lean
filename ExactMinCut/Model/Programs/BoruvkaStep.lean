import Mathlib
import ExactMinCut.Model.Programs.ComponentsLinear
import ExactMinCut.Section05.CappedSampling
import ExactMinCut.Graph.Boruvka

/-!
# A verified Borůvka step

Paper reference: §3 (Karger–Klein–Tarjan maximum spanning forests), Borůvka step; mathematics in
`Graph/Boruvka.lean`.

A machine program (`Model/Machine.lean`), verified with the cost-annotated program logic
(`Model/Logic.lean`), performing one Borůvka step on a multigraph `G` on `Fin n` with edges
`Fin m` and real weights:

1. `best[x] := 0` for every vertex (`0` = none, `j + 1` = edge `j`);
2. one pass over the edges: for every non-loop edge `j = (u, v)` and each endpoint `x ∈ {u, v}`,
   `best[x] := j + 1` if `best[x]` is empty or lighter than `j` (one opaque real comparison);
3. one pass writing an auxiliary edge array `H` of `2m` edges at word addresses `0, …, 4m − 1`:
   edge `2j` is `(u_j, v_j)` if `j` is selected (it is `best` at one of its endpoints) and the loop
   `(u_j, u_j)` otherwise; edge `2j + 1` is the loop `(v_j, v_j)`. Loops do not affect
   connectivity, and `H` keeps every original endpoint at a fixed address;
4. the verified linear-time component labelling `CCLin.componentsLin` on `H`, giving labels
   `0, …, c − 1` that are equal exactly for vertices joined by selected edges;
5. one pass writing the contracted edge array: edge `j` becomes `(π u_j, π v_j)` at
   `Co + 2j`, `Co + 2j + 1`, where `π` is the labelling.

**Input layout.** Registers `20 = n`, `21 = m`, `22 = Bc` (work area of the component labelling),
`23 = Bb` (the `best` array), `24 = Co` (output), `25 = A` (input edge array). Edge `j` has its
endpoints at word addresses `A + 2j`, `A + 2j + 1` and its weight at real address `j`. The regions
are ordered `4m ≤ A`, `A + 2m ≤ Bb`, `Bb + n ≤ Co`, `Co + 2m ≤ Bc`, and
`Bc + 3n + 4m + 2 < 2^w`. Registers `≥ 14` are not touched by `componentsLin`
(`componentsLin_not_writes`), which is how the layout survives the call (`regs_frame`).

**Main results.**
* `bestP_spec`: the pass of step 2 computes, at every vertex, a heaviest incident non-loop edge.
* `sel_subset`: with weights injective, every selected edge lies in every maximum spanning tree
  (`boruvka_mem`); `sel_covers`: every vertex with an incident non-loop edge has a selected one
  (so, without isolated vertices, `two_mul_compCount_le` halves the number of components).
* `joinedH_iff`: connectivity in `H` is connectivity by the selected edges.
* `boruvkaStep_triple`: the whole program halts, its labels `π` satisfy
  `π x = π y ↔ G.Joined sel x y`, are onto `0, …, c − 1`, the output array is the edge array of
  `G.quotient π`, and the cost is at most `366 n + 1092 m + 103` (linear).
* `boruvkaStep_correct`: consequently `sel ⊆ T` for every maximum spanning tree `T`, and an edge
  `f ∉ sel` is in `T` iff its contracted ends are not joined in the quotient by heavier edges
  (`mem_maxST_iff_quotient`).
-/

namespace ExactMinCut.Model.Programs.Boruvka

open ExactMinCut.Model ExactMinCut.Graph Finset

noncomputable section

/-! ### The selection pass, mathematically -/

section Select

variable (EU EV : ℕ → ℕ) (R : ℕ → ℝ)

/-- Edge `k` is a non-loop edge at vertex `x`. -/
def AtV (k x : ℕ) : Prop := EU k ≠ EV k ∧ (EU k = x ∨ EV k = x)

instance (k x : ℕ) : Decidable (AtV EU EV k x) := by unfold AtV; infer_instance

/-- The update of `best[x]` by edge `k`. -/
def upd (b k : ℕ) : ℕ := if b = 0 then k + 1 else if R (b - 1) < R k then k + 1 else b

/-- `best[x]` after the first `k` edges. -/
def bestP : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if AtV EU EV k x then upd R (bestP k x) k else bestP k x

variable {EU EV R}

/-- **The selection pass is correct.** After `k` edges, `best[x]` is empty exactly when no
earlier non-loop edge is at `x`, and otherwise names a heaviest such edge. -/
theorem bestP_spec (k x : ℕ) :
    (bestP EU EV R k x = 0 ∧ ∀ j < k, ¬ AtV EU EV j x) ∨
      ∃ j < k, bestP EU EV R k x = j + 1 ∧ AtV EU EV j x ∧
        ∀ j' < k, AtV EU EV j' x → R j' ≤ R j := by
  induction k with
  | zero => left; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    by_cases hk : AtV EU EV k x
    · have he : bestP EU EV R (k + 1) x = upd R (bestP EU EV R k x) k := by
        simp [bestP, hk]
      rcases ih with ⟨h0, hno⟩ | ⟨j, hjk, hb, hj, hmax⟩
      · right
        refine ⟨k, by omega, by rw [he, h0]; simp [upd], hk, fun j' hj' hat => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
        · exact absurd hat (hno j' h)
        · exact le_rfl
      · by_cases hlt : R j < R k
        · right
          refine ⟨k, by omega, by rw [he, hb]; simp [upd, hlt], hk, fun j' hj' hat => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
          · exact (hmax j' h hat).trans hlt.le
          · exact le_rfl
        · right
          refine ⟨j, by omega, by rw [he, hb]; simp [upd, hlt], hj, fun j' hj' hat => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
          · exact hmax j' h hat
          · exact not_lt.1 hlt
    · have he : bestP EU EV R (k + 1) x = bestP EU EV R k x := by simp [bestP, hk]
      rw [he]
      rcases ih with ⟨h0, hno⟩ | ⟨j, hjk, hb, hj, hmax⟩
      · left
        refine ⟨h0, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · exact hno j h
        · exact hk
      · right
        refine ⟨j, by omega, hb, hj, fun j' hj' hat => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
        · exact hmax j' h hat
        · exact absurd hat hk

lemma bestP_le (k x : ℕ) : bestP EU EV R k x ≤ k := by
  rcases bestP_spec (EU := EU) (EV := EV) (R := R) k x with ⟨h, -⟩ | ⟨j, hj, h, -⟩ <;> omega

end Select

/-! ### The graph-level statements -/

section GraphLevel

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ)

/-- First endpoint of edge `k` as a number (`0` beyond `m`). -/
def EU (k : ℕ) : ℕ := if h : k < m then ((G.ends ⟨k, h⟩).1 : ℕ) else 0

/-- Second endpoint of edge `k` as a number. -/
def EV (k : ℕ) : ℕ := if h : k < m then ((G.ends ⟨k, h⟩).2 : ℕ) else 0

/-- The weight of an edge. -/
def W (j : Fin m) : ℝ := R j

/-- Edge `k` is selected: it is a non-loop edge that is `best` at one of its endpoints. -/
def selP (k : ℕ) : Prop :=
  EU G k ≠ EV G k ∧
    (bestP (EU G) (EV G) R m (EU G k) = k + 1 ∨ bestP (EU G) (EV G) R m (EV G k) = k + 1)

instance (k : ℕ) : Decidable (selP G R k) := by unfold selP; infer_instance

/-- The selected edges. -/
def sel : Finset (Fin m) := univ.filter fun j => selP G R j

variable {G R}

lemma EU_fin (j : Fin m) : EU G j = (G.ends j).1 := by simp [EU, j.2]

lemma EV_fin (j : Fin m) : EV G j = (G.ends j).2 := by simp [EV, j.2]

lemma EU_lt {k : ℕ} (hk : k < m) : EU G k < n := by simp [EU, hk]

lemma EV_lt {k : ℕ} (hk : k < m) : EV G k < n := by simp [EV, hk]

/-- `f` crosses `{x}` iff it is a non-loop edge at `x`. -/
lemma crosses_iff (x : Fin n) (f : Fin m) : G.Crosses {x} f ↔ AtV (EU G) (EV G) f x := by
  rw [Multigraph.Crosses, AtV, EU_fin, EV_fin]
  simp only [Finset.mem_singleton, Fin.ext_iff, ne_eq]
  by_cases h1 : ((G.ends f).1 : ℕ) = x <;> by_cases h2 : ((G.ends f).2 : ℕ) = x
  all_goals simp [h1, h2]
  all_goals omega

/-- A selected edge is a heaviest non-loop edge at one of its endpoints. -/
lemma sel_best {j : Fin m} (hj : j ∈ sel G R) :
    ∃ x : Fin n, G.Crosses {x} j ∧ ∀ f : Fin m, G.Crosses {x} f → W R f ≤ W R j := by
  obtain ⟨hne, hb⟩ := (mem_filter.1 hj).2
  have key : ∀ x : Fin n, bestP (EU G) (EV G) R m x = (j : ℕ) + 1 → AtV (EU G) (EV G) j x →
      ∃ x : Fin n, G.Crosses {x} j ∧ ∀ f : Fin m, G.Crosses {x} f → W R f ≤ W R j := by
    intro x hx hat
    refine ⟨x, (crosses_iff x j).2 hat, fun f hf => ?_⟩
    rcases bestP_spec (EU := EU G) (EV := EV G) (R := R) m x with ⟨h0, -⟩ | ⟨j0, -, hb0, -, hmax⟩
    · omega
    · have : j0 = j := by omega
      subst this
      exact hmax f f.2 ((crosses_iff x f).1 hf)
  rcases hb with h | h
  · exact key (G.ends j).1 (by rw [← EU_fin]; exact h) ⟨hne, Or.inl (EU_fin j)⟩
  · exact key (G.ends j).2 (by rw [← EV_fin]; exact h) ⟨hne, Or.inr (EV_fin j)⟩

/-- **Selected edges are maximum-spanning-tree edges** (`boruvka_mem`). -/
theorem sel_subset {T : Finset (Fin m)} (hT : G.IsMaxSTOn univ (W R) T)
    (hw : Set.InjOn (W R) ((univ : Finset (Fin m)) : Set (Fin m))) : sel G R ⊆ T := by
  intro j hj
  obtain ⟨x, hc, hmax⟩ := sel_best hj
  exact boruvka_mem hT hw (mem_univ j) hc (fun f _ hf => hmax f hf)

/-- **Every non-isolated vertex has a selected edge.** -/
theorem sel_covers (x : Fin n) (hx : ∃ f : Fin m, G.Crosses {x} f) :
    ∃ j ∈ sel G R, G.Crosses {x} j := by
  obtain ⟨f, hf⟩ := hx
  have hat := (crosses_iff x f).1 hf
  rcases bestP_spec (EU := EU G) (EV := EV G) (R := R) m x with ⟨-, hno⟩ | ⟨j, hjm, hb, hj, -⟩
  · exact absurd hat (hno f f.2)
  · refine ⟨⟨j, hjm⟩, mem_filter.2 ⟨mem_univ _, hj.1, ?_⟩, (crosses_iff x _).2 hj⟩
    rcases hj.2 with h | h
    · left; simp only at h ⊢; rw [h]; exact hb
    · right; simp only at h ⊢; rw [h]; exact hb

/-- **Halving.** Without isolated vertices, the selected edges have at most `n/2` components. -/
theorem sel_halves (hx : ∀ x : Fin n, ∃ f : Fin m, G.Crosses {x} f) :
    2 * compCount G (sel G R) ≤ n := by
  have := two_mul_compCount_le (G := G) (B := sel G R) (fun v => sel_covers v (hx v))
  simpa using this

/-! #### The auxiliary graph `H` -/

variable (G R) in
/-- The auxiliary graph with `2m` edges: edge `2j` is `(u_j, v_j)` if `j` is selected and the
loop `(u_j, u_j)` otherwise; edge `2j + 1` is the loop `(v_j, v_j)`. -/
def H : Multigraph (Fin n) (Fin (2 * m)) where
  ends e :=
    let k : Fin m := ⟨e / 2, by omega⟩
    if (e : ℕ) % 2 = 0 then ((G.ends k).1, if selP G R k then (G.ends k).2 else (G.ends k).1)
    else ((G.ends k).2, (G.ends k).2)
  cap _ := 0
  cap_nonneg _ := le_rfl

lemma H_step (e : Fin (2 * m)) :
    G.Joined (sel G R) ((H G R).ends e).1 ((H G R).ends e).2 := by
  simp only [H]
  split_ifs with h1 h2
  · exact Section08.joined_of_mem G (mem_filter.2 ⟨mem_univ _, h2⟩)
  · exact Section08.joined_refl G _ _
  · exact Section08.joined_refl G _ _

/-- **Connectivity in `H` is connectivity by the selected edges.** -/
theorem joinedH_iff (x y : Fin n) : (H G R).Joined univ x y ↔ G.Joined (sel G R) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Section08.joined_refl G _ _
    | tail _ hab ih =>
      obtain ⟨e, -, h1 | h1⟩ := hab
      · have := H_step (G := G) (R := R) e; rw [h1] at this
        exact Section08.joined_trans G ih this
      · have := H_step (G := G) (R := R) e; rw [h1] at this
        exact Section08.joined_trans G ih (Section08.joined_symm G this)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      obtain ⟨j, hj, h1⟩ := hab
      have hs : selP G R j := (mem_filter.1 hj).2
      let e : Fin (2 * m) := ⟨2 * j, by omega⟩
      have he : (H G R).ends e = G.ends j := by
        have h2 : (2 * (j : ℕ)) / 2 = j := by omega
        simp only [H, e, h2, Nat.mul_mod_right, ite_true, hs, ite_true]
      refine Relation.ReflTransGen.tail ih ⟨e, mem_univ _, ?_⟩
      rw [he]; exact h1

/-- The final correctness statement for the quotient, from the fibre property of the labels. -/
theorem quotient_correct {c : ℕ} {π : Fin n → Fin c}
    (hπ : ∀ x y, π x = π y ↔ G.Joined (sel G R) x y) {T : Finset (Fin m)}
    (hT : G.IsMaxSTOn univ (W R) T) (hw : Set.InjOn (W R) ((univ : Finset (Fin m)) : Set (Fin m))) :
    sel G R ⊆ T ∧ ∀ f ∉ sel G R, (f ∈ T ↔ ¬(G.quotient π).Joined
      (univ.filter fun g => W R f < W R g) (π (G.ends f).1) (π (G.ends f).2)) :=
  ⟨sel_subset hT hw, fun f hf => mem_maxST_iff_quotient hT hw (sel_subset hT hw) hπ (mem_univ f) hf⟩

end GraphLevel

/-! ### The program -/

section Prog

/-- `j := j + 1` (register `26`). -/
def incJ : Stmt := .assign 26 (.bin .add (.reg 26) (.const 1))

/-- `j := 0`. -/
def zeroJ : Stmt := .assign 26 (.const 0)

/-- `best[j] := 0; j := j + 1`. -/
def initBody : Stmt := .seq (.store (.bin .add (.reg 23) (.reg 26)) (.const 0)) incJ

/-- Phase 1: `best[x] := 0` for `x < n`. -/
def initLoop : Stmt := .loop (.bin .lt (.reg 26) (.reg 20)) initBody

/-- The address `A + 2j + off`. -/
def eA (off : ℕ) : Expr :=
  .bin .add (.bin .add (.reg 25) (.bin .mul (.const 2) (.reg 26))) (.const off)

/-- `[u ≠ v ∧ (b = 0 ∨ R(b − 1) < R(j))]` with `u, v, b, j` in registers `27, 28, 29, 26`. -/
def condE : Expr :=
  .bin .lt (.const 0)
    (.bin .mul (.bin .sub (.const 1) (.bin .eq (.reg 27) (.reg 28)))
      (.bin .add (.bin .eq (.reg 29) (.const 0))
        (.rlt (.load (.bin .sub (.reg 29) (.const 1))) (.load (.reg 26)))))

/-- `b := best[x]; best[x] := b + c (j + 1 − b)` with `c = condE` (`x` in register `rx`). -/
def updS (rx : ℕ) : Stmt :=
  .seq (.assign 29 (.load (.bin .add (.reg 23) (.reg rx))))
    (.store (.bin .add (.reg 23) (.reg rx))
      (.bin .add (.reg 29) (.bin .mul condE (.bin .sub (.bin .add (.reg 26) (.const 1)) (.reg 29)))))

/-- One edge of the selection pass. -/
def selBody : Stmt :=
  .seq (.assign 27 (.load (eA 0)))
    (.seq (.assign 28 (.load (eA 1))) (.seq (updS 27) (.seq (updS 28) incJ)))

/-- Phase 2: the selection pass. -/
def selLoop : Stmt := .loop (.bin .lt (.reg 26) (.reg 21)) selBody

/-- The address `4j + off`. -/
def e4 (off : ℕ) : Expr := .bin .add (.bin .mul (.const 4) (.reg 26)) (.const off)

/-- `[best[x] = j + 1]` (`x` in register `rx`). -/
def eqBest (rx : ℕ) : Expr :=
  .bin .eq (.load (.bin .add (.reg 23) (.reg rx))) (.bin .add (.reg 26) (.const 1))

/-- `[u ≠ v ∧ (best[u] = j + 1 ∨ best[v] = j + 1)]`: edge `j` is selected. -/
def selE : Expr :=
  .bin .mul (.bin .sub (.const 1) (.bin .eq (.reg 27) (.reg 28)))
    (.bin .lt (.const 0) (.bin .add (eqBest 27) (eqBest 28)))

/-- `s v + (1 − s) u` with `s = selE`. -/
def midE : Expr :=
  .bin .add (.bin .mul selE (.reg 28)) (.bin .mul (.bin .sub (.const 1) selE) (.reg 27))

/-- One edge of the pass writing `H`. -/
def hBody : Stmt :=
  .seq (.assign 27 (.load (eA 0)))
    (.seq (.assign 28 (.load (eA 1)))
      (.seq (.store (e4 1) midE)
        (.seq (.store (e4 0) (.reg 27))
          (.seq (.store (e4 2) (.reg 28))
            (.seq (.store (e4 3) (.reg 28)) incJ)))))

/-- Phase 3: write `H`. -/
def hLoop : Stmt := .loop (.bin .lt (.reg 26) (.reg 21)) hBody

/-- Phase 4: label the components of `H`. -/
def callCC : Stmt :=
  .seq (.assign 0 (.reg 20))
    (.seq (.assign 1 (.bin .add (.reg 21) (.reg 21)))
      (.seq (.assign 2 (.reg 22)) CCLin.componentsLin))

/-- The address `Co + 2j + off`. -/
def eC (off : ℕ) : Expr :=
  .bin .add (.bin .add (.reg 24) (.bin .mul (.const 2) (.reg 26))) (.const off)

/-- One edge of the contraction pass. -/
def cBody : Stmt :=
  .seq (.assign 27 (.load (e4 0)))
    (.seq (.assign 28 (.load (e4 2)))
      (.seq (.store (eC 0) (.load (.bin .add (.reg 22) (.reg 27))))
        (.seq (.store (eC 1) (.load (.bin .add (.reg 22) (.reg 28)))) incJ)))

/-- Phase 5: write the contracted edge array. -/
def cLoop : Stmt := .loop (.bin .lt (.reg 26) (.reg 21)) cBody

/-- **The Borůvka step.** -/
def boruvkaStep : Stmt :=
  .seq zeroJ (.seq initLoop (.seq zeroJ (.seq selLoop (.seq zeroJ (.seq hLoop
    (.seq callCC (.seq zeroJ cLoop)))))))

end Prog

/-! ### Rules -/

section Rules

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem lift {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : ∀ st, P st → Triple w p ω (· = st) s Q B) : Triple w p ω P s Q B :=
  fun st hst => h st hst st rfl

/-- **Counting loop.** `while r < rb: body`, with an invariant indexed by the number of
iterations done. -/
theorem for_triple {J : ℕ → State → Prop} {r rb N b : ℕ} {body : Stmt} (hw1 : 1 < 2 ^ w)
    (hJ : ∀ j st, J j st → st.regs r = j ∧ st.regs rb = N)
    (hbody : ∀ j < N, Triple w p ω (J j) body (fun o st => o = .normal ∧ J (j + 1) st) b) :
    Triple w p ω (J 0) (.loop (.bin .lt (.reg r) (.reg rb)) body)
      (fun o st => o = .normal ∧ J N st) (N * (b + 4) + 4) := by
  have h := triple_loop (w := w) (p := p) (ω := ω) (I := fun k st => k ≤ N ∧ J (N - k) st)
    (e := .bin .lt (.reg r) (.reg rb)) (body := body) (b := b)
    (fun k st ⟨hk, hJk⟩ => ⟨1, by
      obtain ⟨h1, h2⟩ := hJ _ _ hJk
      have : N - (k + 1) < N := by omega
      simp [Expr.eval, BinOp.eval, h1, h2, this, hw1], one_ne_zero⟩)
    (fun st ⟨_, hJ0⟩ => by
      obtain ⟨h1, h2⟩ := hJ _ _ hJ0
      simp [Expr.eval, BinOp.eval, h1, h2])
    (fun k => by
      refine lift (s := body) fun st ⟨hk, hJk⟩ => ?_
      have := hbody (N - (k + 1)) (by omega)
      have e : N - (k + 1) + 1 = N - k := by omega
      rw [e] at this
      exact triple_conseq this (fun x hx => hx ▸ hJk) (fun o x ⟨ho, hx⟩ => ⟨ho, by omega, hx⟩)
        le_rfl) N
  refine triple_conseq h (fun st hst => ⟨le_rfl, by simpa using hst⟩)
    (fun o st ⟨ho, _, hx⟩ => ⟨ho, by simpa using hx⟩) ?_
  simp [Expr.size]

/-- Frame for the registers `≥ 14`. -/
theorem triple_frame_high {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω P s Q B) (hs : ∀ r, 14 ≤ r → ¬ s.Writes r) (g : ℕ → ℕ) :
    Triple w p ω (fun st => P st ∧ ∀ r, 14 ≤ r → st.regs r = g r) s
      (fun o st => Q o st ∧ ∀ r, 14 ≤ r → st.regs r = g r) B := by
  rintro st ⟨hP, hg⟩
  obtain ⟨n, o, st', c, he, hQ, hc⟩ := h st hP
  exact ⟨n, o, st', c, he,
    ⟨hQ, fun r hr => (regs_frame r n s st o st' c he (hs r hr)).trans (hg r hr)⟩, hc⟩

/-- The component labelling writes only registers `< 14`. -/
theorem componentsLin_not_writes (r : ℕ) (hr : 14 ≤ r) : ¬ CCLin.componentsLin.Writes r := by
  simp only [CCLin.componentsLin, CCLin.setup, CCLin.initLoopL, CCLin.initBody, CCLin.buildLoop,
    CCLin.buildBody, CCLin.dfsLoop, CCLin.dfsBody, CCLin.busyS, CCLin.idleS, CCLin.scanS,
    CCLin.popS, CCLin.pushS, CCLin.openS, Stmt.Writes]
  simp only [false_or, or_false]
  omega

end Rules

/-! ### Expression values -/

section Eval

variable {w : ℕ}

lemma condE_eval (st : State) (hw : 2 < 2 ^ w) (hb : st.regs 29 < 2 ^ w) :
    condE.eval w st = some (if st.regs 27 ≠ st.regs 28 ∧ (st.regs 29 = 0 ∨
      st.rmem (st.regs 29 - 1) < st.rmem (st.regs 26)) then 1 else 0) := by
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; norm_num at hw
    · exact h
  have h1 : 1 < 2 ^ w := by omega
  rcases Nat.eq_zero_or_pos (st.regs 29) with e2 | e2
  · by_cases e1 : st.regs 27 = st.regs 28 <;>
      by_cases e3 : st.rmem 0 < st.rmem (st.regs 26) <;>
      simp [condE, Expr.eval, RExpr.eval, BinOp.eval, e1, e2, e3, hw0, h1, hw]
  · have e2' : st.regs 29 ≠ 0 := by omega
    have hb1 : st.regs 29 - 1 < 2 ^ w := by omega
    by_cases e1 : st.regs 27 = st.regs 28 <;>
      by_cases e3 : st.rmem (st.regs 29 - 1) < st.rmem (st.regs 26) <;>
      simp [condE, Expr.eval, RExpr.eval, BinOp.eval, e1, e2', e3, hw0, hb1, h1]

lemma selE_eval (st : State) (hw : 2 < 2 ^ w)
    (h27 : st.regs 23 + st.regs 27 < 2 ^ w) (h28 : st.regs 23 + st.regs 28 < 2 ^ w)
    (h26 : st.regs 26 + 1 < 2 ^ w) :
    selE.eval w st = some (if st.regs 27 ≠ st.regs 28 ∧
      (st.mem (st.regs 23 + st.regs 27) = st.regs 26 + 1 ∨
        st.mem (st.regs 23 + st.regs 28) = st.regs 26 + 1) then 1 else 0) := by
  have h1 : 1 < 2 ^ w := by omega
  by_cases e1 : st.regs 27 = st.regs 28 <;>
    by_cases e2 : st.mem (st.regs 23 + st.regs 27) = st.regs 26 + 1 <;>
    by_cases e3 : st.mem (st.regs 23 + st.regs 28) = st.regs 26 + 1 <;>
    simp [selE, eqBest, Expr.eval, BinOp.eval, e1, e2, e3, h1, hw, h27, h28, h26]

lemma midE_eval (st : State) (hw : 2 < 2 ^ w)
    (h27 : st.regs 23 + st.regs 27 < 2 ^ w) (h28 : st.regs 23 + st.regs 28 < 2 ^ w)
    (h26 : st.regs 26 + 1 < 2 ^ w) :
    midE.eval w st = some (if st.regs 27 ≠ st.regs 28 ∧
      (st.mem (st.regs 23 + st.regs 27) = st.regs 26 + 1 ∨
        st.mem (st.regs 23 + st.regs 28) = st.regs 26 + 1) then st.regs 28 else st.regs 27) := by
  have h1 : 1 < 2 ^ w := by omega
  have u1 : st.regs 27 < 2 ^ w := by omega
  have u2 : st.regs 28 < 2 ^ w := by omega
  have hs := selE_eval st hw h27 h28 h26
  split_ifs at hs ⊢ with hc
  · simp [midE, Expr.eval, BinOp.eval, hs, u2, h1]
  · simp [midE, Expr.eval, BinOp.eval, hs, u1, h1]

end Eval

/-! ### Layout and invariants -/

/-- The layout hypotheses. -/
structure Lay (w n m Bc Bb Co A : ℕ) : Prop where
  hA : 4 * m ≤ A
  hBb : A + 2 * m ≤ Bb
  hCo : Bb + n ≤ Co
  hBc : Co + 2 * m ≤ Bc
  hW : Bc + 3 * n + 4 * m + 2 < 2 ^ w

section Inv

variable (n m Bc Bb Co A : ℕ) (EU EV : ℕ → ℕ) (R : ℕ → ℝ)

/-- The parameter registers. -/
def Base (st : State) : Prop :=
  st.regs 20 = n ∧ st.regs 21 = m ∧ st.regs 22 = Bc ∧ st.regs 23 = Bb ∧ st.regs 24 = Co ∧
    st.regs 25 = A

/-- The input edge array. -/
def Inp (st : State) : Prop :=
  ∀ k < m, st.mem (A + 2 * k) = EU k ∧ st.mem (A + 2 * k + 1) = EV k

/-- The weights. -/
def Wts (st : State) : Prop := ∀ k < m, st.rmem k = R k

/-- Phase 1 invariant. -/
def I0 (j : ℕ) (st : State) : Prop :=
  Base n m Bc Bb Co A st ∧ st.regs 26 = j ∧ j ≤ n ∧ Inp m A EU EV st ∧ Wts m R st ∧
    ∀ x < j, st.mem (Bb + x) = 0

/-- Phase 2 invariant. -/
def I1 (j : ℕ) (st : State) : Prop :=
  Base n m Bc Bb Co A st ∧ st.regs 26 = j ∧ j ≤ m ∧ Inp m A EU EV st ∧ Wts m R st ∧
    ∀ x < n, st.mem (Bb + x) = bestP EU EV R j x

/-- The second slot of edge `2k` of `H`. -/
def midV (k : ℕ) : ℕ :=
  if EU k ≠ EV k ∧ (bestP EU EV R m (EU k) = k + 1 ∨ bestP EU EV R m (EV k) = k + 1) then EV k
  else EU k

/-- Phase 3 invariant. -/
def I2 (j : ℕ) (st : State) : Prop :=
  Base n m Bc Bb Co A st ∧ st.regs 26 = j ∧ j ≤ m ∧ Inp m A EU EV st ∧
    (∀ x < n, st.mem (Bb + x) = bestP EU EV R m x) ∧
    ∀ k < j, st.mem (4 * k) = EU k ∧ st.mem (4 * k + 1) = midV m EU EV R k ∧
      st.mem (4 * k + 2) = EV k ∧ st.mem (4 * k + 3) = EV k

/-- Phase 5 invariant (`M0` is the memory after the labelling). -/
def I4 (c : ℕ) (M0 : ℕ → ℕ) (j : ℕ) (st : State) : Prop :=
  Base n m Bc Bb Co A st ∧ st.regs 26 = j ∧ j ≤ m ∧ st.regs 5 = c ∧
    (∀ a, (a < 4 * m ∨ (Bc ≤ a ∧ a < Bc + n)) → st.mem a = M0 a) ∧
    ∀ k < j, st.mem (Co + 2 * k) = M0 (Bc + EU k) ∧ st.mem (Co + 2 * k + 1) = M0 (Bc + EV k)

end Inv

/-! ### The loop bodies -/

section Bodies

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Bb Co A : ℕ} {EU EV : ℕ → ℕ} {R : ℕ → ℝ}

theorem initBody_T (hL : Lay w n m Bc Bb Co A) (j : ℕ) (hj : j < n) :
    Triple w p ω (I0 n m Bc Bb Co A EU EV R j) initBody
      (fun o st => o = .normal ∧ I0 n m Bc Bb Co A EU EV R (j + 1) st) 10 := by
  refine lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, h26, -, hin, hwt, hz⟩ := hst
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have b1 : Bb + j < 2 ^ w := by omega
  have b2 : j + 1 < 2 ^ w := by omega
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := Bb + j) (v := 0) ?_ ?_)
    (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_)) ?_
  · simp [Expr.eval, BinOp.eval, h23, h26, b1]
  · simp [Expr.eval]
  · simp [Expr.eval, BinOp.eval, h26, b2, hw0]
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, fun k hk => ?_, hwt, fun x hx => ?_⟩
    all_goals first
      | (simp [Function.update_apply, h20, h21, h22, h23, h24, h25]; done)
      | skip
    · dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hin k hk
    · dsimp only
      by_cases hxj : x = j
      · subst hxj; simp
      · rw [Function.update_of_ne (by omega)]; exact hz x (by omega)
  · simp [Expr.size]

/-- The state after `updS rx`. -/
def updSt (rx : ℕ) (st : State) : State :=
  let a := st.regs 23 + st.regs rx
  let b := st.mem a
  let c := if st.regs 27 ≠ st.regs 28 ∧ (b = 0 ∨ st.rmem (b - 1) < st.rmem (st.regs 26)) then 1
    else 0
  let st1 : State := { st with regs := Function.update st.regs 29 b }
  { st1 with mem := Function.update st1.mem a (b + c * (st.regs 26 + 1 - b)),
             touched := st1.touch a }

theorem updS_T (rx : ℕ) (hrx : rx ≠ 29) (st : State) (hw2 : 2 < 2 ^ w)
    (ha : st.regs 23 + st.regs rx < 2 ^ w) (hb : st.mem (st.regs 23 + st.regs rx) ≤ st.regs 26)
    (hj : st.regs 26 + 1 < 2 ^ w) :
    Triple w p ω (· = st) (updS rx) (fun o x => o = .normal ∧ x = updSt rx st) 40 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw2
  have h1 : 1 < 2 ^ w := by omega
  set b := st.mem (st.regs 23 + st.regs rx) with hbdef
  have hbw : b < 2 ^ w := by omega
  have hc := condE_eval ({ st with regs := Function.update st.regs 29 b } : State) hw2
    (by simp; exact hbw)
  simp only [Function.update_self, Function.update_of_ne (show (26 : ℕ) ≠ 29 by norm_num),
    Function.update_of_ne (show (27 : ℕ) ≠ 29 by norm_num),
    Function.update_of_ne (show (28 : ℕ) ≠ 29 by norm_num)] at hc
  set c := if st.regs 27 ≠ st.regs 28 ∧ (b = 0 ∨ st.rmem (b - 1) < st.rmem (st.regs 26)) then 1
    else 0 with hcdef
  have hc1 : c ≤ 1 := by rw [hcdef]; split_ifs <;> omega
  have hv1 : c * (st.regs 26 + 1 - b) ≤ st.regs 26 + 1 - b := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc1 with h | h <;> rw [h] <;> simp
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := b) ?_)
    (CCLin.T_fin (CCLin.T_store (x := st.regs 23 + st.regs rx)
      (v := b + c * (st.regs 26 + 1 - b)) ?_ ?_) ⟨rfl, rfl⟩)) ?_
  · simp [Expr.eval, BinOp.eval, ha, b]
  · simp [Expr.eval, BinOp.eval, Function.update_of_ne hrx, ha]
  · have e1 : st.regs 26 + 1 - b < 2 ^ w := by omega
    have e2 : c * (st.regs 26 + 1 - b) < 2 ^ w := by omega
    have e3 : b + c * (st.regs 26 + 1 - b) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hc, hj, e1, e2, e3, hw0]
  · simp [condE, Expr.size, RExpr.size]

/-- The update rule computed by `updS`. -/
lemma newVal_eq {b j : ℕ} {R' : ℕ → ℝ} (P : Prop) [Decidable P] (hb : b ≤ j) :
    b + (if P ∧ (b = 0 ∨ R' (b - 1) < R' j) then 1 else 0) * (j + 1 - b) =
      if P then upd R' b j else b := by
  by_cases hP : P
  · simp only [hP, true_and, ite_true, upd]
    by_cases h0 : b = 0
    · simp [h0]
    · by_cases hl : R' (b - 1) < R' j
      · simp [h0, hl]; omega
      · simp [h0, hl]
  · simp [hP]

lemma updSt_mem (rx : ℕ) (st : State) : (updSt rx st).mem =
    Function.update st.mem (st.regs 23 + st.regs rx)
      (st.mem (st.regs 23 + st.regs rx) +
        (if st.regs 27 ≠ st.regs 28 ∧ (st.mem (st.regs 23 + st.regs rx) = 0 ∨
          st.rmem (st.mem (st.regs 23 + st.regs rx) - 1) < st.rmem (st.regs 26)) then 1 else 0) *
        (st.regs 26 + 1 - st.mem (st.regs 23 + st.regs rx))) := rfl

lemma updSt_regs (rx : ℕ) (st : State) : (updSt rx st).regs =
    Function.update st.regs 29 (st.mem (st.regs 23 + st.regs rx)) := rfl

lemma updSt_rmem (rx : ℕ) (st : State) : (updSt rx st).rmem = st.rmem := rfl

lemma upd_congr {R R' : ℕ → ℝ} {m b j : ℕ} (hb : b ≤ j) (hj : j < m)
    (h : ∀ k < m, R' k = R k) : upd R' b j = upd R b j := by
  unfold upd
  by_cases h0 : b = 0
  · simp [h0]
  · rw [h (b - 1) (by omega), h j hj]

theorem selBody_T (hL : Lay w n m Bc Bb Co A) (hE : ∀ k < m, EU k < n ∧ EV k < n) (j : ℕ)
    (hj : j < m) :
    Triple w p ω (I1 n m Bc Bb Co A EU EV R j) selBody
      (fun o st => o = .normal ∧ I1 n m Bc Bb Co A EU EV R (j + 1) st) 120 := by
  refine lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, h26, -, hin, hwt, hbest⟩ := hst
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  have hw2 : 2 < 2 ^ w := by omega
  obtain ⟨hu, hv⟩ := hE j hj
  obtain ⟨mu, mv⟩ := hin j hj
  set u := EU j
  set v := EV j
  have bu : bestP EU EV R j u ≤ j := bestP_le j u
  have bv : bestP EU EV R j v ≤ j := bestP_le j v
  set st1 : State := { st with regs := Function.update st.regs 27 u } with hst1
  set st2 : State := { st1 with regs := Function.update st1.regs 28 v } with hst2
  have s23 : st2.regs 23 = Bb := by simp [st2, st1, h23]
  have s26 : st2.regs 26 = j := by simp [st2, st1, h26]
  have s27 : st2.regs 27 = u := by simp [st2, st1]
  have s28 : st2.regs 28 = v := by simp [st2, st1]
  have sm : st2.mem = st.mem := rfl
  set st3 := updSt 27 st2 with hst3
  have t23 : st3.regs 23 = Bb := by rw [hst3, updSt_regs]; simp [s23]
  have t26 : st3.regs 26 = j := by rw [hst3, updSt_regs]; simp [s26]
  have t27 : st3.regs 27 = u := by rw [hst3, updSt_regs]; simp [s27]
  have t28 : st3.regs 28 = v := by rw [hst3, updSt_regs]; simp [s28]
  -- the first update
  have nu : st3.mem = Function.update st.mem (Bb + u)
      (if u ≠ v then upd R (bestP EU EV R j u) j else bestP EU EV R j u) := by
    rw [hst3, updSt_mem, s23, s27, s28, s26, sm, hbest u hu, newVal_eq _ bu,
      upd_congr bu hj hwt]
  have m3v : st3.mem (Bb + v) = bestP EU EV R j v := by
    rw [nu]
    by_cases huv : u = v
    · rw [huv]; simp
    · rw [Function.update_of_ne (by omega), hbest v hv]
  have nv : (updSt 28 st3).mem = Function.update st3.mem (Bb + v)
      (if u ≠ v then upd R (bestP EU EV R j v) j else bestP EU EV R j v) := by
    rw [updSt_mem, t23, t27, t28, t26, m3v, newVal_eq _ bv, updSt_rmem,
      upd_congr bv hj hwt]
  have u4 : (updSt 28 st3).regs = Function.update st3.regs 29 (st3.mem (Bb + v)) := by
    rw [updSt_regs, t23, t28]
  have hreg : ∀ r, 20 ≤ r → r ≤ 26 → (updSt 28 st3).regs r = st.regs r := by
    intro r hr1 hr2
    rw [u4, hst3, updSt_regs]
    simp [st2, st1, show r ≠ 29 by omega, show r ≠ 28 by omega,
      show r ≠ 27 by omega]
  have hbw : j + 1 < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := u) ?_)
    (CCLin.T_seq (CCLin.T_assign (v := v) ?_)
      (CCLin.T_seq (updS_T 27 (by norm_num) st2 hw2 ?_ ?_ ?_)
        (CCLin.T_seq (updS_T 28 (by norm_num) st3 hw2 ?_ ?_ ?_)
          (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_))))) ?_
  · have : A + 2 * j < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    simp [eA, Expr.eval, BinOp.eval, *]
  · have : A + 2 * j + 1 < 2 ^ w := by omega
    have : A + 2 * j < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    simp [eA, Expr.eval, BinOp.eval, *]
  · rw [s23, s27]; omega
  · rw [s23, s27, sm, hbest u hu, s26]; exact bu
  · rw [s26]; omega
  · rw [t23, t28]; omega
  · rw [t23, t28, m3v, t26]; exact bv
  · rw [t26]; omega
  · simp [Expr.eval, BinOp.eval, hreg 26 (by norm_num) le_rfl, h26, hbw, hw0]
  · have g : ∀ r, 20 ≤ r → r ≤ 25 →
        (Function.update (updSt 28 st3).regs 26 (j + 1)) r = st.regs r := fun r h1 h2 => by
      rw [Function.update_of_ne (by omega), hreg r h1 (by omega)]
    refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, fun k hk => ?_, fun k hk => ?_,
      fun x hx => ?_⟩
    · exact (g 20 (by norm_num) (by norm_num)).trans h20
    · exact (g 21 (by norm_num) (by norm_num)).trans h21
    · exact (g 22 (by norm_num) (by norm_num)).trans h22
    · exact (g 23 (by norm_num) (by norm_num)).trans h23
    · exact (g 24 (by norm_num) (by norm_num)).trans h24
    · exact (g 25 (by norm_num) (by norm_num)).trans h25
    · dsimp only
      rw [nv, nu]
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact (hin k hk).1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact (hin k hk).2
    · dsimp only
      rw [updSt_rmem, hst3, updSt_rmem]; exact hwt k hk
    · dsimp only
      rw [nv, nu]
      have e1 : bestP EU EV R (j + 1) x =
          if AtV EU EV j x then upd R (bestP EU EV R j x) j else bestP EU EV R j x := rfl
      rw [e1]
      by_cases huv : u = v
      · have hn : ¬ AtV EU EV j x := fun h => h.1 huv
        simp only [hn, ↓reduceIte, huv, ne_eq, not_true_eq_false]
        by_cases hxv : x = v
        · rw [hxv]; simp
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hbest x hx
      · simp only [ne_eq, huv, not_false_eq_true, ite_true]
        by_cases hxu : x = u
        · have ha : AtV EU EV j x := ⟨huv, Or.inl hxu.symm⟩
          simp only [ha, ↓reduceIte]
          rw [Function.update_of_ne (by omega), hxu]; simp
        · by_cases hxv : x = v
          · have ha : AtV EU EV j x := ⟨huv, Or.inr hxv.symm⟩
            simp only [ha, ↓reduceIte]
            rw [hxv]; simp
          · have hn : ¬ AtV EU EV j x := by
              rintro ⟨-, h | h⟩
              · exact hxu h.symm
              · exact hxv h.symm
            simp only [hn, ↓reduceIte]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hbest x hx
  · simp [eA, Expr.size]

theorem hBody_T (hL : Lay w n m Bc Bb Co A) (hE : ∀ k < m, EU k < n ∧ EV k < n) (j : ℕ)
    (hj : j < m) :
    Triple w p ω (I2 n m Bc Bb Co A EU EV R j) hBody
      (fun o st => o = .normal ∧ I2 n m Bc Bb Co A EU EV R (j + 1) st) 120 := by
  refine lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, h26, -, hin, hbest, hH⟩ := hst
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
  have s23 : st2.regs 23 = Bb := by simp [st2, st1, h23]
  have s26 : st2.regs 26 = j := by simp [st2, st1, h26]
  have s27 : st2.regs 27 = u := by simp [st2, st1]
  have s28 : st2.regs 28 = v := by simp [st2, st1]
  have sm : st2.mem = st.mem := rfl
  have hmid := midE_eval st2 hw2 (by rw [s23, s27]; omega) (by rw [s23, s28]; omega)
    (by rw [s26]; omega)
  rw [s23, s26, s27, s28, sm, hbest u hu, hbest v hv] at hmid
  have hmv : (if u ≠ v ∧ (bestP EU EV R m u = j + 1 ∨ bestP EU EV R m v = j + 1) then v else u) =
      midV m EU EV R j := rfl
  rw [hmv] at hmid
  have e4v : ∀ off, off < 4 → (e4 off).eval w st2 = some (4 * j + off) := by
    intro off ho
    have : 4 * j + off < 2 ^ w := by omega
    have : 4 * j < 2 ^ w := by omega
    have : off < 2 ^ w := by omega
    simp [e4, Expr.eval, BinOp.eval, *]
  have hbw : j + 1 < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := u) ?_)
    (CCLin.T_seq (CCLin.T_assign (v := v) ?_)
      (CCLin.T_seq (CCLin.T_store (x := 4 * j + 1) (v := midV m EU EV R j) (e4v 1 (by norm_num)) hmid)
        (CCLin.T_seq (CCLin.T_store (x := 4 * j + 0) (v := u) ?_ ?_)
          (CCLin.T_seq (CCLin.T_store (x := 4 * j + 2) (v := v) ?_ ?_)
            (CCLin.T_seq (CCLin.T_store (x := 4 * j + 3) (v := v) ?_ ?_)
              (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_))))))) ?_
  · have : A + 2 * j < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    simp [eA, Expr.eval, BinOp.eval, *]
  · have : A + 2 * j + 1 < 2 ^ w := by omega
    have : A + 2 * j < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    simp [eA, Expr.eval, BinOp.eval, *]
  · exact e4v 0 (by norm_num)
  · simp [Expr.eval]
  · exact e4v 2 (by norm_num)
  · simp [Expr.eval]
  · exact e4v 3 (by norm_num)
  · simp [Expr.eval]
  · simp [Expr.eval, BinOp.eval, h26, hbw, hw0]
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, fun k hk => ?_, fun x hx => ?_,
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
      repeat rw [Function.update_of_ne (by omega)]
      exact hbest x hx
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
  · simp [eA, e4, midE, selE, eqBest, Expr.size]

theorem cBody_T (hL : Lay w n m Bc Bb Co A) (hE : ∀ k < m, EU k < n ∧ EV k < n) {c : ℕ}
    {M0 : ℕ → ℕ} (hM : ∀ k < m, M0 (4 * k) = EU k ∧ M0 (4 * k + 2) = EV k) (j : ℕ)
    (hj : j < m) :
    Triple w p ω (I4 n m Bc Bb Co A EU EV c M0 j) cBody
      (fun o st => o = .normal ∧ I4 n m Bc Bb Co A EU EV c M0 (j + 1) st) 60 := by
  refine lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, h26, -, h5, hfr, hout⟩ := hst
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  have hw4 : 4 < 2 ^ w := by omega
  obtain ⟨hu, hv⟩ := hE j hj
  obtain ⟨mu, mv⟩ := hM j hj
  have f0 : st.mem (4 * j) = EU j := by rw [hfr _ (Or.inl (by omega))]; exact mu
  have f2 : st.mem (4 * j + 2) = EV j := by rw [hfr _ (Or.inl (by omega))]; exact mv
  have lu : st.mem (Bc + EU j) = M0 (Bc + EU j) := hfr _ (Or.inr ⟨by omega, by omega⟩)
  have lv : st.mem (Bc + EV j) = M0 (Bc + EV j) := hfr _ (Or.inr ⟨by omega, by omega⟩)
  have hbw : j + 1 < 2 ^ w := by omega
  have e4v : ∀ (st' : State) off, st'.regs 26 = j → off < 4 →
      (e4 off).eval w st' = some (4 * j + off) := by
    intro st' off h ho
    have : 4 * j + off < 2 ^ w := by omega
    have : 4 * j < 2 ^ w := by omega
    have : off < 2 ^ w := by omega
    simp [e4, Expr.eval, BinOp.eval, *]
  have eCv : ∀ (st' : State) off, st'.regs 26 = j → st'.regs 24 = Co → off < 2 →
      (eC off).eval w st' = some (Co + 2 * j + off) := by
    intro st' off h h' ho
    have : Co + 2 * j + off < 2 ^ w := by omega
    have : Co + 2 * j < 2 ^ w := by omega
    have : 2 * j < 2 ^ w := by omega
    have : off < 2 ^ w := by omega
    have : 2 < 2 ^ w := by omega
    simp [eC, Expr.eval, BinOp.eval, *]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := EU j) ?_)
    (CCLin.T_seq (CCLin.T_assign (v := EV j) ?_)
      (CCLin.T_seq (CCLin.T_store (x := Co + 2 * j + 0) (v := M0 (Bc + EU j)) ?_ ?_)
        (CCLin.T_seq (CCLin.T_store (x := Co + 2 * j + 1) (v := M0 (Bc + EV j)) ?_ ?_)
          (CCLin.T_fin (CCLin.T_assign (v := j + 1) ?_) ?_))))) ?_
  · simp [Expr.eval, e4v st 0 h26 (by norm_num), f0]
  · have := e4v ({ st with regs := Function.update st.regs 27 (EU j) } : State) 2
      (by simp [h26]) (by norm_num)
    simp [Expr.eval, this, f2]
  · exact eCv _ 0 (by simp [h26]) (by simp [h24]) (by norm_num)
  · have : Bc + EU j < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h22, this, lu]
  · exact eCv _ 1 (by simp [h26]) (by simp [h24]) (by norm_num)
  · have : Bc + EV j < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h22, this]
    rw [Function.update_of_ne (by omega)]; exact lv
  · simp [Expr.eval, BinOp.eval, h26, hbw, hw0]
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, ?_, fun a ha => ?_, fun k hk => ?_⟩
    all_goals first
      | (simp [Function.update_apply, h20, h21, h22, h23, h24, h25, h5]; done)
      | skip
    · dsimp only
      repeat rw [Function.update_of_ne (by omega)]
      exact hfr a ha
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨a1, a2⟩ := hout k hk
        refine ⟨?_, ?_⟩ <;> (repeat rw [Function.update_of_ne (by omega)]) <;> assumption
      · refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; simp
        · simp
  · simp [e4, eC, Expr.size]

end Bodies

/-! ### Assembly -/

section Assembly

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Bb Co A : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ}

lemma midV_eq (k : ℕ) :
    midV m (EU G) (EV G) R k = if selP G R k then EV G k else EU G k := by
  unfold midV selP; exact if_congr Iff.rfl rfl rfl

/-- The array written by phase 3 is the edge array of `H`. -/
lemma edgesH {mem : ℕ → ℕ}
    (hH : ∀ k < m, mem (4 * k) = EU G k ∧ mem (4 * k + 1) = midV m (EU G) (EV G) R k ∧
      mem (4 * k + 2) = EV G k ∧ mem (4 * k + 3) = EV G k) :
    EdgesIn (H G R) mem := by
  intro e
  have he : (e : ℕ) / 2 < m := by omega
  obtain ⟨a1, a2, a3, a4⟩ := hH _ he
  rw [midV_eq] at a2
  have hk : EU G ((e : ℕ) / 2) = ((G.ends ⟨(e : ℕ) / 2, he⟩).1 : ℕ) := by simp [EU, he]
  have hk' : EV G ((e : ℕ) / 2) = ((G.ends ⟨(e : ℕ) / 2, he⟩).2 : ℕ) := by simp [EV, he]
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  · have h2 : 2 * (e : ℕ) = 4 * ((e : ℕ) / 2) := by omega
    simp only [H, h, ↓reduceIte]
    rw [h2]
    refine ⟨by rw [a1, hk], ?_⟩
    rw [a2]
    split_ifs <;> simp [hk, hk']
  · have h2 : 2 * (e : ℕ) = 4 * ((e : ℕ) / 2) + 2 := by omega
    simp only [H, h, one_ne_zero, ↓reduceIte]
    rw [h2]
    exact ⟨by rw [a3, hk'], by rw [show 4 * ((e : ℕ) / 2) + 2 + 1 = 4 * ((e : ℕ) / 2) + 3 by ring,
      a4, hk']⟩

/-- The state after the labelling. -/
def Mid (n m Bc Bb Co A : ℕ) (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (st : State) : Prop :=
  Base n m Bc Bb Co A st ∧ EdgesIn (H G R) st.mem ∧ (∀ x : Fin n, st.mem (Bc + x) < st.regs 5) ∧
    (∀ x y : Fin n, st.mem (Bc + x) = st.mem (Bc + y) ↔ (H G R).Joined univ x y) ∧
    (∀ l < st.regs 5, ∃ x : Fin n, st.mem (Bc + x) = l)

theorem callCC_T (hL : Lay w n m Bc Bb Co A) :
    Triple w p ω (I2 n m Bc Bb Co A (EU G) (EV G) R m) callCC
      (fun o st => o = .normal ∧ Mid n m Bc Bb Co A G R st) (352 * n + 780 * m + 71) := by
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  have hcc := CCLin.componentsLin_triple (w := w) (p := p) (ω := ω) (G := H G R) (B := Bc)
    (by omega) (by omega)
  have core : Triple w p ω (fun st => st.regs 20 = n ∧ st.regs 21 = m ∧ st.regs 22 = Bc ∧
      EdgesIn (H G R) st.mem) callCC
      (fun o st => o = .normal ∧ EdgesIn (H G R) st.mem ∧ (∀ x : Fin n, st.mem (Bc + x) < st.regs 5) ∧
        (∀ x y : Fin n, st.mem (Bc + x) = st.mem (Bc + y) ↔ (H G R).Joined univ x y) ∧
        (∀ l < st.regs 5, ∃ x : Fin n, st.mem (Bc + x) = l)) (352 * n + 780 * m + 71) := by
    refine lift fun st ⟨h20, h21, h22, hE⟩ => ?_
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
  have hf := triple_frame_high core (fun r hr => by
    simp only [callCC, Stmt.Writes, not_or]
    exact ⟨by omega, by omega, by omega, componentsLin_not_writes r hr⟩)
  refine lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, -, -, -, -, hH⟩ := hst
  refine triple_conseq (hf st.regs) (fun x hx => ?_) (fun o x ⟨⟨ho, hE, h1, h2, h3⟩, hg⟩ => ?_)
    le_rfl
  · subst hx; exact ⟨⟨h20, h21, h22, edgesH hH⟩, fun _ _ => rfl⟩
  · refine ⟨ho, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hE, h1, h2, h3⟩
    · rw [hg 20 (by norm_num)]; exact h20
    · rw [hg 21 (by norm_num)]; exact h21
    · rw [hg 22 (by norm_num)]; exact h22
    · rw [hg 23 (by norm_num)]; exact h23
    · rw [hg 24 (by norm_num)]; exact h24
    · rw [hg 25 (by norm_num)]; exact h25

lemma hM_of {M0 : ℕ → ℕ} (hE : EdgesIn (H G R) M0) :
    ∀ k < m, M0 (4 * k) = EU G k ∧ M0 (4 * k + 2) = EV G k := by
  intro k hk
  have e1 := (hE ⟨2 * k, by omega⟩).1
  have e2 := (hE ⟨2 * k + 1, by omega⟩).1
  have d1 : (2 * k) / 2 = k := by omega
  have d2 : (2 * k + 1) / 2 = k := by omega
  have m2 : (2 * k + 1) % 2 = 1 := by omega
  simp only [H, d1, d2, m2, Nat.mul_mod_right, one_ne_zero, ↓reduceIte] at e1 e2
  refine ⟨?_, ?_⟩
  · rw [show 4 * k = 2 * (2 * k) by ring, e1]; simp [EU, hk]
  · rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, e2]; simp [EV, hk]

/-- The final postcondition: labels `π` onto `0, …, c − 1` with fibres the components of the
selected edges, and the output array is the edge array of `G.quotient π`. -/
def Final (n m Bc Co : ℕ) (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (st : State) : Prop :=
  ∃ c : ℕ, ∃ π : Fin n → Fin c, st.regs 5 = c ∧ (∀ x : Fin n, st.mem (Bc + x) = π x) ∧
    Function.Surjective π ∧ (∀ x y, π x = π y ↔ G.Joined (sel G R) x y) ∧
    ∀ j : Fin m, st.mem (Co + 2 * j) = ((G.quotient π).ends j).1 ∧
      st.mem (Co + 2 * j + 1) = ((G.quotient π).ends j).2

theorem tail_T (hL : Lay w n m Bc Bb Co A) :
    Triple w p ω (Mid n m Bc Bb Co A G R) (.seq zeroJ cLoop)
      (fun o st => o = .normal ∧ Final n m Bc Co G R st) (m * 64 + 7) := by
  refine lift fun st hst => ?_
  obtain ⟨⟨h20, h21, h22, h23, h24, h25⟩, hEd, hlt, hjn, hsur⟩ := hst
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw1 : 1 < 2 ^ w := by omega
  have hEn : ∀ k < m, EU G k < n ∧ EV G k < n := fun k hk => ⟨EU_lt hk, EV_lt hk⟩
  have hloop := for_triple (w := w) (p := p) (ω := ω)
    (J := I4 n m Bc Bb Co A (EU G) (EV G) (st.regs 5) st.mem) (r := 26) (rb := 21) (N := m)
    (body := cBody) (b := 60) hw1 (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩)
    (fun j hj => cBody_T hL hEn (hM_of hEd) j hj)
  refine triple_cost_mono (triple_seq (CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval]))
    ?_) (triple_conseq hloop (fun x hx => hx) (fun o x ⟨ho, hI⟩ => ⟨ho, ?_⟩) le_rfl)) ?_
  · refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by omega, by simp, fun a _ => rfl,
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩ <;> simp [*]
  · obtain ⟨-, -, -, h5, hfr, hout⟩ := hI
    refine ⟨st.regs 5, fun x => ⟨st.mem (Bc + x), hlt x⟩, h5, fun x => ?_, fun l => ?_,
      fun x y => ?_, fun j => ?_⟩
    · exact hfr _ (Or.inr ⟨by omega, by have := x.2; omega⟩)
    · obtain ⟨x, hx⟩ := hsur l l.2
      exact ⟨x, Fin.ext hx⟩
    · rw [← joinedH_iff, ← hjn x y, Fin.ext_iff]
    · obtain ⟨o1, o2⟩ := hout j j.2
      refine ⟨?_, ?_⟩
      · rw [o1]; simp [Multigraph.quotient, EU_fin]
      · rw [o2]; simp [Multigraph.quotient, EV_fin]
  · simp [Expr.size]; omega

/-- **The Borůvka step.** From the input layout (`Lay`), the program halts; its labels `π` are onto
`0, …, c − 1` (`c` in register `5`), `π x = π y` iff `x` and `y` are joined by the selected edges
`sel G R`, and the output array at `Co` is the edge array of `G.quotient π`. Cost
`≤ 366 n + 1092 m + 103` unit operations. -/
theorem boruvkaStep_triple (hL : Lay w n m Bc Bb Co A) :
    Triple w p ω (fun st => Base n m Bc Bb Co A st ∧
        (∀ j : Fin m, st.mem (A + 2 * j) = (G.ends j).1 ∧ st.mem (A + 2 * j + 1) = (G.ends j).2) ∧
        ∀ j : Fin m, st.rmem j = R j)
      boruvkaStep (fun o st => o = .normal ∧ Final n m Bc Co G R st) (366 * n + 1092 * m + 103) := by
  have W := hL.hW; have := hL.hA; have := hL.hBb; have := hL.hCo; have := hL.hBc
  have hw1 : 1 < 2 ^ w := by omega
  have hEn : ∀ k < m, EU G k < n ∧ EV G k < n := fun k hk => ⟨EU_lt hk, EV_lt hk⟩
  have z : ∀ (P Q : State → Prop), (∀ st, P st → Q { st with regs := Function.update st.regs 26 0 })
      → Triple w p ω P zeroJ (fun o st => o = .normal ∧ Q st) 2 := fun P Q h =>
    lift fun st hst => CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval])) ⟨rfl, h st hst⟩
  have upd20 : ∀ (st : State) r, 20 ≤ r → r ≤ 25 →
      Function.update st.regs 26 0 r = st.regs r := fun st r h1 h2 =>
    Function.update_of_ne (by omega) _ _
  have baseZ : ∀ st : State, Base n m Bc Bb Co A st →
      Base n m Bc Bb Co A { st with regs := Function.update st.regs 26 0 } := by
    rintro st ⟨h20, h21, h22, h23, h24, h25⟩
    exact ⟨(upd20 st 20 le_rfl (by norm_num)).trans h20, (upd20 st 21 (by norm_num) (by norm_num)).trans h21,
      (upd20 st 22 (by norm_num) (by norm_num)).trans h22, (upd20 st 23 (by norm_num) (by norm_num)).trans h23,
      (upd20 st 24 (by norm_num) (by norm_num)).trans h24, (upd20 st 25 (by norm_num) le_rfl).trans h25⟩
  have t1 := z (fun st => Base n m Bc Bb Co A st ∧
        (∀ j : Fin m, st.mem (A + 2 * j) = (G.ends j).1 ∧ st.mem (A + 2 * j + 1) = (G.ends j).2) ∧
        ∀ j : Fin m, st.rmem j = R j) (I0 n m Bc Bb Co A (EU G) (EV G) R 0) (fun st ⟨hb, hin, hwt⟩ =>
    ⟨baseZ st hb, by simp, by omega,
      fun k hk => by
        obtain ⟨a, b⟩ := hin ⟨k, hk⟩
        exact ⟨by rw [a]; simp [EU, hk], by rw [b]; simp [EV, hk]⟩,
      fun k hk => hwt ⟨k, hk⟩, fun x hx => absurd hx (Nat.not_lt_zero _)⟩)
  have t2 := for_triple (w := w) (p := p) (ω := ω) (J := I0 n m Bc Bb Co A (EU G) (EV G) R)
    (r := 26) (rb := 20) (N := n) (body := initBody) (b := 10) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.1⟩) (fun j hj => initBody_T hL j hj)
  have t3 := z (I0 n m Bc Bb Co A (EU G) (EV G) R n) (I1 n m Bc Bb Co A (EU G) (EV G) R 0)
    (fun st ⟨hb, _, _, hin, hwt, hz⟩ => ⟨baseZ st hb, by simp, by omega, hin, hwt,
      fun x hx => by simpa [bestP] using hz x hx⟩)
  have t4 := for_triple (w := w) (p := p) (ω := ω) (J := I1 n m Bc Bb Co A (EU G) (EV G) R)
    (r := 26) (rb := 21) (N := m) (body := selBody) (b := 120) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩) (fun j hj => selBody_T hL hEn j hj)
  have t5 := z (I1 n m Bc Bb Co A (EU G) (EV G) R m) (I2 n m Bc Bb Co A (EU G) (EV G) R 0)
    (fun st ⟨hb, _, _, hin, _, hbest⟩ => ⟨baseZ st hb, by simp, by omega, hin, hbest,
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩)
  have t6 := for_triple (w := w) (p := p) (ω := ω) (J := I2 n m Bc Bb Co A (EU G) (EV G) R)
    (r := 26) (rb := 21) (N := m) (body := hBody) (b := 120) hw1
    (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩) (fun j hj => hBody_T hL hEn j hj)
  have t7 := callCC_T (p := p) (ω := ω) (G := G) (R := R) hL
  have t8 := tail_T (p := p) (ω := ω) (G := G) (R := R) hL
  have hall := triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4 (triple_seq t5
    (triple_seq t6 (triple_seq t7 t8))))))
  exact triple_cost_mono hall (by ring_nf; omega)

/-- **What the output means.** At the end of the Borůvka step, with distinct weights and any
maximum spanning tree `T`: every selected edge is in `T`, and an unselected edge `f` is in `T` iff
its contracted ends are not joined in the output (quotient) graph by edges heavier than `f`. -/
theorem boruvkaStep_correct {st : State} (hF : Final n m Bc Co G R st) {T : Finset (Fin m)}
    (hT : G.IsMaxSTOn univ (W R) T)
    (hw : Set.InjOn (W R) ((univ : Finset (Fin m)) : Set (Fin m))) :
    ∃ c : ℕ, ∃ π : Fin n → Fin c, (∀ x : Fin n, st.mem (Bc + x) = π x) ∧
      (∀ j : Fin m, st.mem (Co + 2 * j) = ((G.quotient π).ends j).1 ∧
        st.mem (Co + 2 * j + 1) = ((G.quotient π).ends j).2) ∧
      sel G R ⊆ T ∧ ∀ f ∉ sel G R, (f ∈ T ↔ ¬(G.quotient π).Joined
        (univ.filter fun g => W R f < W R g) (π (G.ends f).1) (π (G.ends f).2)) := by
  obtain ⟨c, π, -, hl, -, hπ, hout⟩ := hF
  exact ⟨c, π, hl, hout, quotient_correct hπ hT hw⟩

end Assembly

end

end ExactMinCut.Model.Programs.Boruvka

import Mathlib
import ExactMinCut.Section08.RecoverSort
import ExactMinCut.Section08.UnionFind

/-!
# §8.3 forest recovery on the machine, part 2: the `K` ordered MST passes

Paper reference: §8.3, proof of Lemma 8.4: "Compute an MST of the event graph under its distinct
total keys and call it `B₁` … Delete only the selected ordinary occurrences, retaining every
initial-tree edge, and compute the next ordered MST `B₂`. Repeat through all indices. The ordinary
input to each pass consists exactly of the occurrences rejected at earlier indices."

Each pass is Kruskal's scan over the events in sorted order (`OA + r` holds the record of sorted
position `r`), with union by size (`UnionFind.prep`, `UnionFind.unionP`; `O(log n)` per find).
An alive flag per position (`AL + r`) implements the deletion: a selected ordinary occurrence is
cleared, initial-tree events stay. The selection flags of pass `i` are written at
`AC + iN + r`.

* `pBody_run`: one position of one pass refines the mathematics of `RecoverMath`: the selection
  flag becomes `[accP G i evS r]`, the alive flag becomes `[Surv G (i+1) …]` (`surv_succ_iff`), and
  the union–find block represents the connectivity of `forest G i (pre evS (r+1))`
  (`forest_pre_succ`).
* `passProg_run`: from the records, the sorted order and the edge array, the `K` passes halt with
  **`AC + iN + r = [accP G i evS r]` for all `i < K`, `r < N`**, word memory below `AL` and from
  `Z + n` on unchanged, cost `≤ N + KN + 4 + K ((N (28 ⌊log₂ n⌋ + 150) + 4) + 24 n + 40) + …`
  (`passCost`), i.e. `O(K (N + n) log n)`.
-/

namespace ExactMinCut.Section08.RecoverPass

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section08 ExactMinCut.Section08.Recover
  ExactMinCut.Section08.RecoverFrame ExactMinCut.Section08.RecoverSort
  ExactMinCut.Section08.UnionFind ExactMinCut.Section08.RunProgram Classical

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {n m : ℕ}

/-- Word code of an event kind: `0` initial-tree, `1` ordinary. -/
def kindN {E : Type*} : Event E → ℕ
  | .tree _ => 0
  | .occ _ => 1

lemma isTree_iff {E : Type*} (ev : Event E) : IsTree ev ↔ kindN ev = 0 := by
  cases ev <;> simp [IsTree, kindN]

/-! ## One position of one pass -/

/-- The selected case. -/
def pUnion : Stmt :=
  .seq unionP <|
  .seq (.store (.bin .add (.reg 108) (.bin .add (.bin .mul (.reg 150) (.reg 100)) (.reg 140)))
    (.const 1)) <|
  .cond (.load (.bin .add (.reg 103) (.bin .mul (.const 4) (.reg 141))))
    (.store (.bin .add (.reg 107) (.reg 140)) (.const 0)) .nop

/-- `e := edge of the record at sorted position r`; ends in `15`, `16`; roots in `5`, `6`. -/
def pAct : Stmt :=
  .seq (.assign 141 (.load (.bin .add (.reg 106) (.reg 140)))) <|
  .seq (.assign 142 (.load (.bin .add (.reg 103)
    (.bin .add (.bin .mul (.const 4) (.reg 141)) (.const 1))))) <|
  .seq (.assign 15 (.load (.bin .mul (.const 2) (.reg 142)))) <|
  .seq (.assign 16 (.load (.bin .add (.bin .mul (.const 2) (.reg 142)) (.const 1)))) <|
  .seq prep (.cond (.bin .eq (.reg 5) (.reg 6)) .nop pUnion)

/-- One position: act if alive, then advance. -/
def pBody : Stmt :=
  .seq (.cond (.load (.bin .add (.reg 107) (.reg 140))) pAct .nop)
    (.assign 140 (.bin .add (.reg 140) (.const 1)))

/-- The passes' parameter registers. -/
structure PRegs (st : State) (n N K R OA AL AC P Z i : ℕ) : Prop where
  r0 : st.regs 0 = n
  r9 : st.regs 9 = Z
  r10 : st.regs 10 = P
  r100 : st.regs 100 = N
  r101 : st.regs 101 = K
  r103 : st.regs 103 = R
  r106 : st.regs 106 = OA
  r107 : st.regs 107 = AL
  r108 : st.regs 108 = AC
  r150 : st.regs 150 = i

/-- The registers the parameter set does not use. -/
def NotP (r : ℕ) : Prop :=
  r ≠ 0 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 100 ∧ r ≠ 101 ∧ r ≠ 103 ∧ r ≠ 106 ∧ r ≠ 107 ∧ r ≠ 108 ∧ r ≠ 150

lemma pRegs_of {st st' : State} {n N K R OA AL AC P Z i : ℕ} (h : PRegs st n N K R OA AL AC P Z i)
    (W : ℕ → Prop) (hW : ∀ r, W r → NotP r) (hr : ∀ r, ¬ W r → st'.regs r = st.regs r) :
    PRegs st' n N K R OA AL AC P Z i := by
  have k : ∀ r, ¬ NotP r → st'.regs r = st.regs r := fun r hn => hr r (fun hw => hn (hW r hw))
  exact ⟨by rw [k 0 (by simp [NotP]), h.r0], by rw [k 9 (by simp [NotP]), h.r9],
    by rw [k 10 (by simp [NotP]), h.r10], by rw [k 100 (by simp [NotP]), h.r100],
    by rw [k 101 (by simp [NotP]), h.r101], by rw [k 103 (by simp [NotP]), h.r103],
    by rw [k 106 (by simp [NotP]), h.r106], by rw [k 107 (by simp [NotP]), h.r107],
    by rw [k 108 (by simp [NotP]), h.r108], by rw [k 150 (by simp [NotP]), h.r150]⟩

/-- The memory layout of the passes. -/
structure PLayout (w n m N K R OA AL AC P Z : ℕ) : Prop where
  hE : 2 * m ≤ R
  hR : R + 4 * N ≤ OA
  hO : OA + N ≤ AL
  hA : AL + N ≤ AC
  hC : AC + K * N ≤ P
  hP : P + n ≤ Z
  hZ : Z + n < 2 ^ w
  hK : K < 2 ^ w
  hw : 4 < 2 ^ w

/-- The input data below `AL`: edge array, record kinds and edges, sorted order. -/
structure BaseIn (G : Multigraph (Fin n) (Fin m)) (ev : ℕ → Event (Fin m)) (ps : ℕ → ℕ)
    (N R OA : ℕ) (M : ℕ → ℕ) : Prop where
  edges : EdgesIn G M
  kind : ∀ j < N, M (R + 4 * j) = kindN (ev j)
  edge : ∀ j < N, M (R + (4 * j + 1)) = ((ev j).edge : ℕ)
  ord : ∀ r < N, M (OA + r) = ps r
  ps_lt : ∀ r < N, ps r < N

/-- The events in sorted order. -/
def evS (ev : ℕ → Event (Fin m)) (ps : ℕ → ℕ) (r : ℕ) : Event (Fin m) := ev (ps r)

/-- **The pass invariant** at pass `i`, position `r`. -/
structure PInv (G : Multigraph (Fin n) (Fin m)) (ev : ℕ → Event (Fin m)) (ps : ℕ → ℕ)
    (N K AL AC P Z i r : ℕ) (M0 M : ℕ → ℕ) : Prop where
  low : ∀ a < AL, M a = M0 a
  high : ∀ a, Z + n ≤ a → M a = M0 a
  alD : ∀ r' < r, M (AL + r') = ind (Surv G (i + 1) (pre (evS ev ps) r') (evS ev ps r'))
  alT : ∀ r', r ≤ r' → r' < N → M (AL + r') = ind (Surv G i (pre (evS ev ps) r') (evS ev ps r'))
  acP : ∀ i' < i, ∀ r' < N, M (AC + (i' * N + r')) = ind (accP G i' (evS ev ps) r')
  acD : ∀ r' < r, M (AC + (i * N + r')) = ind (accP G i (evS ev ps) r')
  acZ : ∀ i' < K, ∀ r' < N, (i < i' ∨ (i' = i ∧ r ≤ r')) → M (AC + (i' * N + r')) = 0
  uf : ∃ d, Inv n (pf M P) (pf M Z) d ∧ ∀ x y : Fin n,
    (rt (pf M P) d x = rt (pf M P) d y ↔ G.Joined (forest G i (pre (evS ev ps) r)) x y)

lemma ac_ne {N i r i' r' : ℕ} (hr : r < N) (hr' : r' < N) (h : i * N + r = i' * N + r') :
    i = i' ∧ r = r' := by
  rcases lt_trichotomy i i' with hi | hi | hi
  · have : (i + 1) * N ≤ i' * N := Nat.mul_le_mul_right N hi
    have : (i + 1) * N = i * N + N := by ring
    omega
  · subst hi; omega
  · have : (i' + 1) * N ≤ i * N := Nat.mul_le_mul_right N hi
    have : (i' + 1) * N = i' * N + N := by ring
    omega

lemma ac_lt {N K i r : ℕ} (hi : i < K) (hr : r < N) : i * N + r < K * N := by
  have : (i + 1) * N ≤ K * N := Nat.mul_le_mul_right N hi
  have : (i + 1) * N = i * N + N := by ring
  omega

/-- Union–find blocks are unaffected by writes outside `[P, Z + n)`. -/
lemma uf_congr {M M' : ℕ → ℕ} {P Z : ℕ} {d : ℕ → ℕ} (hPZ : P + n ≤ Z)
    (hI : Inv n (pf M P) (pf M Z) d) (hM : ∀ a, P ≤ a → a < Z + n → M' a = M a)
    {J : Fin n → Fin n → Prop} (hJ : ∀ x y : Fin n, rt (pf M P) d x = rt (pf M P) d y ↔ J x y) :
    Inv n (pf M' P) (pf M' Z) d ∧ ∀ x y : Fin n, rt (pf M' P) d x = rt (pf M' P) d y ↔ J x y := by
  have hP : ∀ y < n, pf M P y = pf M' P y := fun y hy => by
    simp only [pf]; rw [hM _ (by omega) (by omega)]
  have hZ : ∀ y < n, pf M Z y = pf M' Z y := fun y hy => by
    simp only [pf]; rw [hM _ (by omega) (by omega)]
  refine ⟨inv_congr hI hP hZ, fun x y => ?_⟩
  rw [← rt_congr hI.toShape hP x.2, ← rt_congr hI.toShape hP y.2]; exact hJ x y

lemma nop_run {st : State} : Run w p .nop st ω st 1 := ⟨1, rfl⟩

lemma ind_eq_zero {P : Prop} [Decidable P] (h : ¬ P) : ind P = 0 := by simp [ind, h]

lemma ind_eq_one {P : Prop} [Decidable P] (h : P) : ind P = 1 := by simp [ind, h]

/-- The cost of one position. -/
def posCost (n : ℕ) : ℕ := 28 * Nat.log 2 n + 150

set_option maxHeartbeats 1600000 in
/-- **One position of pass `i`.** -/
theorem pBody_run (G : Multigraph (Fin n) (Fin m)) {ev : ℕ → Event (Fin m)} {ps : ℕ → ℕ}
    {N K R OA AL AC P Z i r : ℕ} {M0 : ℕ → ℕ} (hL : PLayout w n m N K R OA AL AC P Z)
    (hB : BaseIn G ev ps N R OA M0) (hi : i < K) (hr : r < N) (st : State)
    (hR : PRegs st n N K R OA AL AC P Z i) (h17 : st.regs 17 = 0) (h140 : st.regs 140 = r)
    (hI : PInv G ev ps N K AL AC P Z i r M0 st.mem) :
    ∃ st' c, Run w p pBody st ω st' c ∧ c ≤ posCost n ∧
      PInv G ev ps N K AL AC P Z i (r + 1) M0 st'.mem ∧ st'.regs 140 = r + 1 ∧
      (∀ x, x ≠ 2 → x ≠ 3 → x ≠ 5 → x ≠ 6 → x ≠ 15 → x ≠ 16 → x ≠ 140 → x ≠ 141 → x ≠ 142 →
        st'.regs x = st.regs x) := by
  obtain ⟨hE, hRO, hOA, hAA, hCP, hPZ, hZw, hKw, hw4⟩ := hL
  have hw1 : 1 < 2 ^ w := by omega
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  set E := evS ev ps
  set M := st.mem with hMdef
  have hiN : i * N + r < K * N := ac_lt hi hr
  have hacw : AC + (i * N + r) < 2 ^ w := by omega
  -- the alive flag
  have hal : M (AL + r) = ind (Surv G i (pre E r) (E r)) := hI.alT r le_rfl hr
  have hge : (Expr.load (.bin .add (.reg 107) (.reg 140))).eval w st = some (M (AL + r)) := by
    simp [Expr.eval, BinOp.eval, hR.r107, h140, show AL + r < 2 ^ w by omega, M]
  -- the final assignment, from any state with register `140 = r`
  have fin : ∀ s : State, s.regs 140 = r →
      Run w p (.assign 140 (.bin .add (.reg 140) (.const 1))) s ω (setR s 140 (r + 1)) 4 := by
    intro s hs
    have := run_assign (w := w) (p := p) (ω := ω) (r := 140) (st := s)
      (e := .bin .add (.reg 140) (.const 1)) (v := r + 1)
      (by simp [Expr.eval, BinOp.eval, hs, hw1, show r + 1 < 2 ^ w by omega])
    simpa [Expr.size] using this
  obtain ⟨d, hInv, hrt⟩ := hI.uf
  by_cases hs : Surv G i (pre E r) (E r)
  swap
  · -- not alive: nothing happens
    have hv : M (AL + r) = 0 := by rw [hal, ind_eq_zero hs]
    have hna : ¬ accP G i E r := fun h => hs h.1
    have q1 : Run w p (.cond (.load (.bin .add (.reg 107) (.reg 140))) pAct .nop) st ω st _ :=
      Run.cond hge (by rw [hv]; exact nop_run)
    have q2 := fin st h140
    refine ⟨_, _, q1.seq q2, ?_, ?_, by simp [setR], fun x _ _ _ _ _ _ hx _ _ => by
      simp [setR, Function.update_of_ne hx]⟩
    · simp [posCost, Expr.size]
    · have hm : (setR st 140 (r + 1)).mem = M := rfl
      rw [hm]
      refine ⟨hI.low, hI.high, fun r' hr' => ?_, fun r' hr' hr'N => hI.alT r' (by omega) hr'N,
        hI.acP, fun r' hr' => ?_, fun i' hi' r' hr' h => hI.acZ i' hi' r' hr' (by omega), ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | rfl
        · exact hI.alD r' h
        · rw [hv, ind_eq_zero (fun h => hs ((surv_succ_iff G i E r').1 h).1)]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | rfl
        · exact hI.acD r' h
        · rw [ind_eq_zero hna]; exact hI.acZ i hi r' hr (Or.inr ⟨rfl, le_rfl⟩)
      · refine ⟨d, hInv, fun x y => ?_⟩
        rw [forest_pre_succ, ite_eq_right hna]; exact hrt x y
  -- alive
  have hv : M (AL + r) = 1 := by rw [hal, ind_eq_one hs]
  obtain ⟨j, hj⟩ : ∃ j, ps r = j := ⟨_, rfl⟩
  have hjN : j < N := hj ▸ hB.ps_lt r hr
  set e := (E r).edge with he
  have hEr : E r = ev j := by simp [E, evS, hj]
  have hem : (e : ℕ) < m := e.2
  set u := (G.ends e).1 with hu
  set v := (G.ends e).2 with hv'
  have hMlow : ∀ a < AL, M a = M0 a := hI.low
  -- 1: the record
  have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 141) (st := st)
    (e := .load (.bin .add (.reg 106) (.reg 140))) (v := j)
    (by simp [Expr.eval, BinOp.eval, hR.r106, h140, show OA + r < 2 ^ w by omega,
      hMlow _ (show OA + r < AL by omega), hB.ord r hr, M, hj])
  set s1 := setR st 141 j
  -- 2: its edge
  have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 142) (st := s1)
    (e := .load (.bin .add (.reg 103) (.bin .add (.bin .mul (.const 4) (.reg 141)) (.const 1))))
    (v := (e : ℕ))
    (by
      have h1 := hMlow (R + (4 * j + 1)) (by omega)
      rw [hB.edge j hjN] at h1
      simp [s1, setR, Expr.eval, BinOp.eval, hR.r103, hw4, show 4 * j < 2 ^ w by omega,
        show 4 * j + 1 < 2 ^ w by omega, show R + (4 * j + 1) < 2 ^ w by omega, h1, M, he, hEr,
        hw1])
  set s2 := setR s1 142 (e : ℕ)
  -- 3, 4: the ends
  obtain ⟨hu0, hv0⟩ := hB.edges e
  have q3 := run_assign (w := w) (p := p) (ω := ω) (r := 15) (st := s2)
    (e := .load (.bin .mul (.const 2) (.reg 142))) (v := (u : ℕ))
    (by
      have h1 := hMlow (2 * e) (by omega)
      rw [hu0] at h1
      simp [s2, s1, setR, Expr.eval, BinOp.eval, show (2 : ℕ) < 2 ^ w by omega,
        show 2 * (e : ℕ) < 2 ^ w by omega, h1, M, hu])
  set s3 := setR s2 15 (u : ℕ)
  have q4 := run_assign (w := w) (p := p) (ω := ω) (r := 16) (st := s3)
    (e := .load (.bin .add (.bin .mul (.const 2) (.reg 142)) (.const 1))) (v := (v : ℕ))
    (by
      have h1 := hMlow (2 * e + 1) (by omega)
      rw [hv0] at h1
      simp [s3, s2, s1, setR, Expr.eval, BinOp.eval, show (2 : ℕ) < 2 ^ w by omega,
        show 2 * (e : ℕ) < 2 ^ w by omega, show 2 * (e : ℕ) + 1 < 2 ^ w by omega, h1, M, hv',
        hw1])
  set s4 := setR s3 16 (v : ℕ)
  have hr4 : ∀ x, x ≠ 15 → x ≠ 16 → x ≠ 141 → x ≠ 142 → s4.regs x = st.regs x := by
    intro x a b c d'
    simp [s4, s3, s2, s1, setR, Function.update_of_ne a, Function.update_of_ne b,
      Function.update_of_ne c, Function.update_of_ne d']
  -- 5: prep
  have hInv0 : Inv n (pf s4.mem (P + 0 * n)) (pf s4.mem (Z + 0 * n)) d := by
    simp only [zero_mul, add_zero]; exact hInv
  obtain ⟨s5, c5, q5, ⟨hm5, h2, h3, h5, h6, hr5⟩, hc5'⟩ := run_of_triple (ω := ω) (p := p)
    (prep_triple (w := w) (p := p) (ω := ω) s4 (j := 0) (d := d) hw1
      (by rw [hr4 0 (by omega) (by omega) (by omega) (by omega), hR.r0])
      (by rw [hr4 9 (by omega) (by omega) (by omega) (by omega), hR.r9])
      (by rw [hr4 10 (by omega) (by omega) (by omega) (by omega), hR.r10])
      (by rw [hr4 17 (by omega) (by omega) (by omega) (by omega), h17])
      (by simp [s4, s3, setR]) (by simp [s4, setR]) u.2 v.2 (by simpa using hPZ)
      (by simpa using hZw) hInv0) rfl
  have hc5 : c5 ≤ 28 * Nat.log 2 n + 39 := by
    have := d_le_log hInv u.2; have := d_le_log hInv v.2; omega
  clear hc5'
  simp only [zero_mul, add_zero] at h2 h3 h5 h6
  have hm5' : s5.mem = M := by rw [hm5]; rfl
  have hm4 : s4.mem = M := rfl
  rw [hm4] at h5 h6
  set ra := rt (pf M P) d u
  set rb := rt (pf M P) d v
  have hr5' : ∀ x, x ≠ 2 → x ≠ 3 → x ≠ 5 → x ≠ 6 → x ≠ 15 → x ≠ 16 → x ≠ 141 → x ≠ 142 →
      s5.regs x = st.regs x := fun x a b c d' e1 f g h => by rw [hr5 x a b c d', hr4 x e1 f g h]
  have hjoin : ra = rb ↔ G.Joined (forest G i (pre E r)) u v := hrt u v
  have hg6 : (Expr.bin .eq (.reg 5) (.reg 6)).eval w s5 = some (ind (ra = rb)) := by
    by_cases h : ra = rb <;> simp [Expr.eval, BinOp.eval, h5, h6, h, hw1, ind, hw0]
  by_cases hrr : ra = rb
  · -- joined: rejected
    have hJ : G.Joined (forest G i (pre E r)) u v := hjoin.1 hrr
    have hna : ¬ accP G i E r := fun h => h.2 hJ
    have q6 : Run w p (.cond (.bin .eq (.reg 5) (.reg 6)) .nop pUnion) s5 ω s5 _ :=
      Run.cond hg6 (by rw [ind_eq_one hrr]; exact nop_run)
    have qa : Run w p pAct st ω s5 _ := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q6))))
    have q0 : Run w p (.cond (.load (.bin .add (.reg 107) (.reg 140))) pAct .nop) st ω s5 _ :=
      Run.cond hge (by rw [hv]; exact qa)
    have h140' : s5.regs 140 = r := by
      rw [hr5' 140 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), h140]
    refine ⟨_, _, q0.seq (fin s5 h140'), ?_, ?_, by simp [setR], fun x a b c d' e1 f g h k => ?_⟩
    · simp only [posCost, Expr.size] at hc5 ⊢; omega
    · have hm : (setR s5 140 (r + 1)).mem = M := hm5'
      rw [hm]
      refine ⟨hI.low, hI.high, fun r' hr' => ?_, fun r' hr' hr'N => hI.alT r' (by omega) hr'N,
        hI.acP, fun r' hr' => ?_, fun i' hi' r' hr' h => hI.acZ i' hi' r' hr' (by omega), ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | rfl
        · exact hI.alD r' h
        · rw [hv, ind_eq_one ((surv_succ_iff G i E r').2 ⟨hs, Or.inr hna⟩)]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | rfl
        · exact hI.acD r' h
        · rw [ind_eq_zero hna]; exact hI.acZ i hi r' hr (Or.inr ⟨rfl, le_rfl⟩)
      · refine ⟨d, hInv, fun x y => ?_⟩
        rw [forest_pre_succ, ite_eq_right hna]; exact hrt x y
    · simp only [setR]; rw [Function.update_of_ne g, hr5' x a b c d' e1 f h k]
  -- separated: selected
  have hnJ : ¬ G.Joined (forest G i (pre E r)) u v := fun h => hrr (hjoin.2 h)
  have hacc : accP G i E r := ⟨hs, hnJ⟩
  -- 6: union
  obtain ⟨s6, c6, q6u, ⟨hr6, hm6⟩, hc6⟩ := run_of_triple (ω := ω) (p := p)
    (unionP_triple (w := w) (p := p) (ω := ω) s5 (n := n) h2 h3 h5 h6
      (rt_lt hInv.toShape u.2) (rt_lt hInv.toShape v.2) hPZ (by omega)
      (fun h => by rw [hm5']; exact union_size_le hInv u.2 v.2 h)) rfl
  rw [hm5'] at hm6
  set M6 := unionMem M P Z ra rb
  obtain ⟨d', hInv', hrt'⟩ := union_rep (Bp := P) (Bz := Z) hInv u.2 v.2 hPZ
  have hM6 : ∀ a, (a < P ∨ Z + n ≤ a) → M6 a = M a := fun a ha => by
    have := rt_lt hInv.toShape u.2; have := rt_lt hInv.toShape v.2
    exact unionMem_frame (by omega) (by omega) (by omega) (by omega)
  -- 7: the selection flag
  have hr6' : ∀ x, x ≠ 2 → x ≠ 3 → x ≠ 5 → x ≠ 6 → x ≠ 15 → x ≠ 16 → x ≠ 141 → x ≠ 142 →
      s6.regs x = st.regs x := fun x a b c d' e1 f g h => by
    rw [hr6]; exact hr5' x a b c d' e1 f g h
  have q7 : Run w p (.store (.bin .add (.reg 108) (.bin .add (.bin .mul (.reg 150) (.reg 100))
      (.reg 140))) (.const 1)) s6 ω
      { s6 with mem := Function.update s6.mem (AC + (i * N + r)) 1,
                touched := s6.touch (AC + (i * N + r)) } 9 := by
    have hiN' : i * N < 2 ^ w := by omega
    have := Run.store (w := w) (p := p) (ω := ω) (st := s6)
      (a := .bin .add (.reg 108) (.bin .add (.bin .mul (.reg 150) (.reg 100)) (.reg 140)))
      (e := .const 1) (x := AC + (i * N + r)) (v := 1)
      (by
        simp [Expr.eval, BinOp.eval, hr6' 108 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega), hR.r108,
          hr6' 150 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), hR.r150,
          hr6' 100 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), hR.r100,
          hr6' 140 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), h140, hiN', show i * N + r < 2 ^ w by omega, hacw])
      (by simp [Expr.eval, hw1])
    simpa [Expr.size] using this
  set s7 : State :=
    { s6 with mem := Function.update s6.mem (AC + (i * N + r)) 1,
              touched := s6.touch (AC + (i * N + r)) }
  -- 8: clear the alive flag of an ordinary occurrence
  have hkind : s7.mem (R + 4 * j) = kindN (E r) := by
    simp only [s7]
    rw [Function.update_of_ne (by omega), hm6, hM6 _ (Or.inl (by omega)),
      hMlow _ (by omega), hB.kind j hjN, hEr]
  have hk8 : (Expr.load (.bin .add (.reg 103) (.bin .mul (.const 4) (.reg 141)))).eval w s7 =
      some (kindN (E r)) := by
    have r141 : s7.regs 141 = j := by
      simp only [s7]; rw [hr6, hr5 141 (by omega) (by omega) (by omega) (by omega)]
      simp [s4, s3, s2, s1, setR]
    have r103 : s7.regs 103 = R := by
      simp only [s7]
      rw [hr6' 103 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), hR.r103]
    simp [Expr.eval, BinOp.eval, r141, r103, hw4, show 4 * j < 2 ^ w by omega,
      show R + 4 * j < 2 ^ w by omega, hkind]
  have r140 : s7.regs 140 = r := by
    simp only [s7]
    rw [hr6' 140 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), h140]
  have r107 : s7.regs 107 = AL := by
    simp only [s7]
    rw [hr6' 107 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), hR.r107]
  -- the final memory, by cases on the kind
  set M8 : ℕ → ℕ := if kindN (E r) = 0 then s7.mem else Function.update s7.mem (AL + r) 0
  have q8 : ∃ (s8 : State) (c8 : ℕ), Run w p (.cond (.load (.bin .add (.reg 103) (.bin .mul
      (.const 4) (.reg 141)))) (.store (.bin .add (.reg 107) (.reg 140)) (.const 0)) .nop) s7 ω s8
      c8 ∧ c8 ≤ 12 ∧ s8.mem = M8 ∧ s8.regs = s7.regs := by
    by_cases hk : kindN (E r) = 0
    · refine ⟨s7, 8, ?_, by norm_num, by simp [M8, hk], rfl⟩
      have := Run.cond (p := p) (ω := ω) (s := .store (.bin .add (.reg 107) (.reg 140)) (.const 0))
        (t := .nop) hk8 (by rw [hk]; exact nop_run)
      simpa [Expr.size] using this
    · refine ⟨{ s7 with mem := Function.update s7.mem (AL + r) 0, touched := s7.touch (AL + r) },
        12, ?_, le_rfl, by simp [M8, hk], rfl⟩
      have hst := Run.store (w := w) (p := p) (ω := ω) (st := s7)
        (a := .bin .add (.reg 107) (.reg 140)) (e := .const 0) (x := AL + r) (v := 0)
        (by simp [Expr.eval, BinOp.eval, r107, r140, show AL + r < 2 ^ w by omega])
        (by simp [Expr.eval, hw0])
      have := Run.cond (p := p) (ω := ω) (s := .store (.bin .add (.reg 107) (.reg 140)) (.const 0))
        (t := .nop) hk8 (by rw [ite_eq_right hk]; exact hst)
      simpa [Expr.size] using this
  obtain ⟨s8, c8, q8, hc8, hm8, hr8⟩ := q8
  have hg6' : (Expr.bin .eq (.reg 5) (.reg 6)).eval w s5 = some 0 := by
    rw [hg6, ind_eq_zero hrr]
  have q6 : Run w p (.cond (.bin .eq (.reg 5) (.reg 6)) .nop pUnion) s5 ω s8 _ :=
    Run.cond hg6' (by simp only [ite_true]; exact q6u.seq (q7.seq q8))
  have qa : Run w p pAct st ω s8 _ := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q6))))
  have q0 : Run w p (.cond (.load (.bin .add (.reg 107) (.reg 140))) pAct .nop) st ω s8 _ :=
    Run.cond hge (by rw [hv]; exact qa)
  have h140' : s8.regs 140 = r := by rw [hr8]; exact r140
  refine ⟨_, _, q0.seq (fin s8 h140'), ?_, ?_, by simp [setR], fun x a b c d' e1 f g h k => ?_⟩
  · simp only [posCost, Expr.size] at hc5 hc6 hc8 ⊢; omega
  · -- the invariant
    have hm : (setR s8 140 (r + 1)).mem = M8 := hm8
    rw [hm]
    have hM7 : s7.mem = Function.update M6 (AC + (i * N + r)) 1 := by simp only [s7]; rw [hm6]
    -- frame of the whole step
    have hfr : ∀ a, a ≠ AC + (i * N + r) → a ≠ AL + r → (a < P ∨ Z + n ≤ a) → M8 a = M a := by
      intro a h1 h2 h3
      have : s7.mem a = M a := by rw [hM7, Function.update_of_ne h1, hM6 a h3]
      by_cases hk : kindN (E r) = 0
      · simp only [M8, hk, ite_true]; exact this
      · simp only [M8, hk, ite_false]; rw [Function.update_of_ne h2]; exact this
    have hM8AL : M8 (AL + r) = ind (Surv G (i + 1) (pre E r) (E r)) := by
      by_cases hk : kindN (E r) = 0
      · simp only [M8, hk, ite_true]
        rw [hM7, Function.update_of_ne (by omega), hM6 _ (Or.inl (by omega)), hv,
          ind_eq_one ((surv_succ_iff G i E r).2 ⟨hs, Or.inl ((isTree_iff _).2 hk)⟩)]
      · simp only [M8, hk, ite_false, Function.update_self]
        rw [ind_eq_zero (fun h => by
          rcases ((surv_succ_iff G i E r).1 h).2 with h' | h'
          · exact hk ((isTree_iff _).1 h')
          · exact h' hacc)]
    have hM8AC : M8 (AC + (i * N + r)) = 1 := by
      by_cases hk : kindN (E r) = 0
      · simp only [M8, hk, ite_true]; rw [hM7, Function.update_self]
      · simp only [M8, hk, ite_false]; rw [Function.update_of_ne (by omega), hM7,
          Function.update_self]
    have hM8blk : ∀ a, P ≤ a → a < Z + n → M8 a = M6 a := by
      intro a h1 h2
      have : s7.mem a = M6 a := by rw [hM7, Function.update_of_ne (by omega)]
      by_cases hk : kindN (E r) = 0
      · simp only [M8, hk, ite_true]; exact this
      · simp only [M8, hk, ite_false]; rw [Function.update_of_ne (by omega)]; exact this
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun r' hr' => ?_, fun r' hr' hr'N => ?_,
      fun i' hi' r' hr' => ?_, fun r' hr' => ?_, fun i' hi' r' hr' h => ?_, ?_⟩
    · rw [hfr a (by omega) (by omega) (Or.inl (by omega))]; exact hI.low a ha
    · rw [hfr a (by omega) (by omega) (Or.inr ha)]; exact hI.high a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | rfl
      · rw [hfr _ (by omega) (by omega) (Or.inl (by omega))]; exact hI.alD r' h
      · exact hM8AL
    · rw [hfr _ (by omega) (by omega) (Or.inl (by omega))]; exact hI.alT r' (by omega) hr'N
    · have hne : AC + (i' * N + r') ≠ AC + (i * N + r) := fun h =>
        by have := ac_ne hr' hr (by omega : i' * N + r' = i * N + r); omega
      have := ac_lt (by omega : i' < K) hr'
      rw [hfr _ hne (by omega) (Or.inl (by omega))]; exact hI.acP i' hi' r' hr'
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | rfl
      · have hne : AC + (i * N + r') ≠ AC + (i * N + r) := by omega
        rw [hfr _ hne (by omega) (Or.inl (by omega))]; exact hI.acD r' h
      · rw [hM8AC, ind_eq_one hacc]
    · have hne : AC + (i' * N + r') ≠ AC + (i * N + r) := fun h' => by
        have := ac_ne hr' hr (by omega : i' * N + r' = i * N + r); omega
      have := ac_lt hi' hr'
      rw [hfr _ hne (by omega) (Or.inl (by omega))]
      exact hI.acZ i' hi' r' hr' (by omega)
    · obtain ⟨hI8, hrt8⟩ := uf_congr hPZ hInv' (fun a h1 h2 => hM8blk a h1 h2)
        (J := fun x y => G.Joined (forest G i (pre E (r + 1))) x y) (fun x y => by
          rw [hrt' x x.2 y y.2, forest_pre_succ, ite_eq_left hacc, joined_insert_iff,
            ← hrt, ← hrt, ← hrt, ← hrt, ← hrt])
      exact ⟨d', hI8, hrt8⟩
  · simp only [setR]; rw [Function.update_of_ne g, hr8]; simp only [s7]
    exact hr6' x a b c d' e1 f h k

/-! ## One pass -/

/-- The scan over all positions. -/
def rLoop : Stmt := .loop (.bin .lt (.reg 140) (.reg 100)) pBody

/-- The scratch registers of a pass. -/
def ScrP (x : ℕ) : Prop :=
  x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 140 ∨ x = 141 ∨ x = 142

lemma notP_of_scrP {x : ℕ} (h : ScrP x) : NotP x := by
  unfold ScrP at h; unfold NotP; omega

theorem rLoop_run (G : Multigraph (Fin n) (Fin m)) {ev : ℕ → Event (Fin m)} {ps : ℕ → ℕ}
    {N K R OA AL AC P Z i : ℕ} {M0 : ℕ → ℕ} (hL : PLayout w n m N K R OA AL AC P Z)
    (hB : BaseIn G ev ps N R OA M0) (hi : i < K) :
    ∀ (k r : ℕ) (st : State), r + k = N → PRegs st n N K R OA AL AC P Z i →
      st.regs 17 = 0 → st.regs 140 = r → PInv G ev ps N K AL AC P Z i r M0 st.mem →
      ∃ st' c, Run w p rLoop st ω st' c ∧ c ≤ k * (posCost n + 4) + 4 ∧
        PInv G ev ps N K AL AC P Z i N M0 st'.mem ∧
        (∀ x, ¬ ScrP x → st'.regs x = st.regs x) := by
  have hw1 : 1 < 2 ^ w := by have := hL.hw; omega
  have hNw : N < 2 ^ w := by have := hL.hA; have := hL.hC; have := hL.hP; have := hL.hZ; omega
  intro k
  induction k with
  | zero =>
    intro r st hrk hR _ h140 hI
    refine ⟨st, _, Run.loop_exit (by simp [Expr.eval, BinOp.eval, h140, hR.r100,
      show ¬ r < N by omega, show (0 : ℕ) < 2 ^ w by omega]), by simp [Expr.size], ?_,
      fun _ _ => rfl⟩
    obtain rfl : r = N := by omega
    exact hI
  | succ k ih =>
    intro r st hrk hR h17 h140 hI
    have hr : r < N := by omega
    obtain ⟨s1, c1, q1, hc1, hI1, h140', hr1⟩ :=
      pBody_run (p := p) (ω := ω) G hL hB hi hr st hR h17 h140 hI
    have hr1' : ∀ x, ¬ ScrP x → s1.regs x = st.regs x := fun x hx => by
      unfold ScrP at hx
      exact hr1 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    obtain ⟨st', c', hr', hc', hI', hrg'⟩ := ih (r + 1) s1 (by omega)
      (pRegs_of hR (fun x => x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 15 ∨ x = 16 ∨ x = 140 ∨
        x = 141 ∨ x = 142) (fun x hx => by unfold NotP; omega)
        (fun x hx => hr1 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)))
      (by rw [hr1 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega), h17]) h140' hI1
    have hg : (Expr.bin .lt (.reg 140) (.reg 100)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, h140, hR.r100, hr, hw1]
    refine ⟨st', _, Run.loop_iter hg one_ne_zero q1 hr', ?_, hI', fun x hx => by
      rw [hrg' x hx, hr1' x hx]⟩
    simp only [Expr.size] at hc' ⊢
    have : (k + 1) * (posCost n + 4) = k * (posCost n + 4) + (posCost n + 4) := by ring
    omega

/-- The invariant between passes: before pass `i`. -/
structure OInv (G : Multigraph (Fin n) (Fin m)) (ev : ℕ → Event (Fin m)) (ps : ℕ → ℕ)
    (N K AL AC Z i : ℕ) (M0 M : ℕ → ℕ) : Prop where
  low : ∀ a < AL, M a = M0 a
  high : ∀ a, Z + n ≤ a → M a = M0 a
  al : ∀ r' < N, M (AL + r') = ind (Surv G i (pre (evS ev ps) r') (evS ev ps r'))
  acP : ∀ i' < i, ∀ r' < N, M (AC + (i' * N + r')) = ind (accP G i' (evS ev ps) r')
  acZ : ∀ i', i ≤ i' → i' < K → ∀ r' < N, M (AC + (i' * N + r')) = 0

/-- One pass: reset the union–find block (identity parents, sizes `1`), scan, next index. -/
def pPass : Stmt :=
  .seq (.assign 17 (.reg 10)) <| .seq (.assign 18 (.bin .add (.reg 10) (.reg 0))) <|
  .seq (fill (.bin .sub (.reg 17) (.reg 10))) <|
  .seq (.assign 17 (.reg 9)) <| .seq (.assign 18 (.bin .add (.reg 9) (.reg 0))) <|
  .seq (fill (.const 1)) <|
  .seq (.assign 17 (.const 0)) <| .seq (.assign 140 (.const 0)) <|
  .seq rLoop (.assign 150 (.bin .add (.reg 150) (.const 1)))

/-- The cost of one pass. -/
def pPassCost (n N : ℕ) : ℕ := N * (posCost n + 4) + 26 * n + 45

lemma fill_run {val : Expr} {a b : ℕ} {f : ℕ → ℕ} (hw : 1 < 2 ^ w) (hb : b < 2 ^ w) (hab : a ≤ b)
    (st : State) (h18 : st.regs 18 = b) (h17 : st.regs 17 = a)
    (hval : ∀ (s : State) (j : ℕ), (∀ r, r ≠ 17 → r ≠ 18 → s.regs r = st.regs r) →
      s.regs 17 = j → a ≤ j → j < b → val.eval w s = some (f j)) :
    ∃ st' c, Run w p (fill val) st ω st' c ∧ c ≤ (b - a) * (val.size + 11) + 4 ∧
      (∀ r, r ≠ 17 → r ≠ 18 → st'.regs r = st.regs r) ∧ st'.mem = fillMem st.mem a b f := by
  obtain ⟨st', c, hr, ⟨hR, -, -, hM⟩, hc⟩ := run_of_triple (ω := ω) (p := p)
    (fill_triple (w := w) (p := p) (ω := ω) (R := st.regs) (M := st.mem) hw hb hab hval)
    (st := st) ⟨fun _ _ _ => rfl, h18, h17, rfl⟩
  exact ⟨st', c, hr, hc, hR, hM⟩

lemma inv_id_blk {M : ℕ → ℕ} {P Z : ℕ} (hP : ∀ y < n, M (P + y) = y) (hZ : ∀ y < n, M (Z + y) = 1) :
    Inv n (pf M P) (pf M Z) (fun _ => 0) ∧ ∀ x y : Fin n,
      (rt (pf M P) (fun _ => 0) x = rt (pf M P) (fun _ => 0) y ↔ x = y) := by
  have hP' : ∀ y < n, id y = pf M P y := fun y hy => by simp [pf, hP y hy]
  have hZ' : ∀ y < n, (fun _ => 1) y = pf M Z y := fun y hy => by simp [pf, hZ y hy]
  refine ⟨inv_congr (inv_id n) hP' hZ', fun x y => ?_⟩
  rw [← rt_congr (inv_id n).toShape hP' x.2, ← rt_congr (inv_id n).toShape hP' y.2]
  simp [rt, Fin.val_inj]

set_option maxHeartbeats 800000 in
theorem pPass_run (G : Multigraph (Fin n) (Fin m)) {ev : ℕ → Event (Fin m)} {ps : ℕ → ℕ}
    {N K R OA AL AC P Z i : ℕ} {M0 : ℕ → ℕ} (hL : PLayout w n m N K R OA AL AC P Z)
    (hB : BaseIn G ev ps N R OA M0) (hi : i < K) (st : State)
    (hR : PRegs st n N K R OA AL AC P Z i) (hI : OInv G ev ps N K AL AC Z i M0 st.mem) :
    ∃ st' c, Run w p pPass st ω st' c ∧ c ≤ pPassCost n N ∧
      OInv G ev ps N K AL AC Z (i + 1) M0 st'.mem ∧ st'.regs 150 = i + 1 ∧
      (∀ x, ¬ ScrP x → x ≠ 150 → st'.regs x = st.regs x) := by
  have hw1 : 1 < 2 ^ w := by have := hL.hw; omega
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  have hPZ := hL.hP; have hZw := hL.hZ
  -- reset the parents
  have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 17) (st := st) (e := .reg 10) (v := P)
    (by simp [Expr.eval, hR.r10])
  set s1 := setR st 17 P
  have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 18) (st := s1)
    (e := .bin .add (.reg 10) (.reg 0)) (v := P + n)
    (by simp [s1, setR, Expr.eval, BinOp.eval, hR.r10, hR.r0, show P + n < 2 ^ w by omega])
  set s2 := setR s1 18 (P + n)
  obtain ⟨s3, c3, q3, hc3, hr3, hm3⟩ := fill_run (p := p) (ω := ω)
    (val := .bin .sub (.reg 17) (.reg 10)) (a := P) (b := P + n) (f := fun j => j - P) hw1
    (by omega) (by omega) s2 (by simp [s2, setR]) (by simp [s2, s1, setR])
    (fun s j hs h17 _ _ => by
      have : s.regs 10 = P := by rw [hs 10 (by omega) (by omega)]; simp [s2, s1, setR, hR.r10]
      simp [Expr.eval, BinOp.eval, h17, this, show j - P < 2 ^ w by omega])
  -- reset the sizes
  have r3 : ∀ x, x ≠ 17 → x ≠ 18 → s3.regs x = st.regs x := fun x a b => by
    rw [hr3 x a b]; simp [s2, s1, setR, Function.update_of_ne a, Function.update_of_ne b]
  have q4 := run_assign (w := w) (p := p) (ω := ω) (r := 17) (st := s3) (e := .reg 9) (v := Z)
    (by simp [Expr.eval, r3 9 (by omega) (by omega), hR.r9])
  set s4 := setR s3 17 Z
  have q5 := run_assign (w := w) (p := p) (ω := ω) (r := 18) (st := s4)
    (e := .bin .add (.reg 9) (.reg 0)) (v := Z + n)
    (by simp [s4, setR, Expr.eval, BinOp.eval, r3 9 (by omega) (by omega), hR.r9,
      r3 0 (by omega) (by omega), hR.r0, hZw])
  set s5 := setR s4 18 (Z + n)
  obtain ⟨s6, c6, q6, hc6, hr6, hm6⟩ := fill_run (p := p) (ω := ω)
    (val := .const 1) (a := Z) (b := Z + n) (f := fun _ => 1) hw1
    hZw (by omega) s5 (by simp [s5, setR]) (by simp [s5, s4, setR])
    (fun s j _ _ _ _ => by simp [Expr.eval, hw1])
  have r6 : ∀ x, x ≠ 17 → x ≠ 18 → s6.regs x = st.regs x := fun x a b => by
    rw [hr6 x a b]; simp only [s5, s4, setR, Function.update_of_ne a, Function.update_of_ne b]
    exact r3 x a b
  have q7 := run_assign (w := w) (p := p) (ω := ω) (r := 17) (st := s6) (e := .const 0) (v := 0)
    (by simp [Expr.eval, hw0])
  set s7 := setR s6 17 0
  have q8 := run_assign (w := w) (p := p) (ω := ω) (r := 140) (st := s7) (e := .const 0) (v := 0)
    (by simp [Expr.eval, hw0])
  set s8 := setR s7 140 0
  have r8 : ∀ x, x ≠ 17 → x ≠ 18 → x ≠ 140 → s8.regs x = st.regs x := fun x a b c => by
    simp only [s8, s7, setR, Function.update_of_ne a, Function.update_of_ne c]; exact r6 x a b
  -- the memory after the resets
  set M2 := fillMem (fillMem st.mem P (P + n) (fun j => j - P)) Z (Z + n) (fun _ => 1)
  have hm8 : s8.mem = M2 := by
    simp only [s8, s7, setR]; rw [hm6]; simp only [s5, s4, setR]; rw [hm3]; rfl
  have hM2 : ∀ a, (a < P ∨ Z + n ≤ a) → M2 a = st.mem a := fun a ha => by
    simp only [M2, fillMem]; split_ifs <;> first | rfl | omega
  have hI0 : PInv G ev ps N K AL AC P Z i 0 M0 s8.mem := by
    rw [hm8]
    have hC := hL.hC; have hA := hL.hA
    obtain ⟨hInv, hrt⟩ := inv_id_blk (n := n) (M := M2) (P := P) (Z := Z)
      (fun y hy => by simp only [M2, fillMem]; split_ifs <;> omega)
      (fun y hy => by simp only [M2, fillMem]; split_ifs <;> first | rfl | omega)
    refine ⟨fun a ha => by rw [hM2 a (Or.inl (by omega))]; exact hI.low a ha,
      fun a ha => by rw [hM2 a (Or.inr ha)]; exact hI.high a ha, fun r' hr' => absurd hr' (by omega),
      fun r' _ hr' => by rw [hM2 _ (Or.inl (by omega))]; exact hI.al r' hr',
      fun i' hi' r' hr' => by
        have := ac_lt (by omega : i' < K) hr'
        rw [hM2 _ (Or.inl (by omega))]; exact hI.acP i' hi' r' hr',
      fun r' hr' => absurd hr' (by omega), fun i' hi' r' hr' h => by
        have := ac_lt hi' hr'
        rw [hM2 _ (Or.inl (by omega))]; exact hI.acZ i' (by omega) hi' r' hr',
      ⟨fun _ => 0, hInv, fun x y => by
        rw [hrt, Recover.pre_zero, forest_nil', joined_empty_iff]⟩⟩
  have hR8 : PRegs s8 n N K R OA AL AC P Z i := pRegs_of hR (fun x => x = 17 ∨ x = 18 ∨ x = 140)
    (fun x hx => by unfold NotP; omega) (fun x hx => r8 x (by omega) (by omega) (by omega))
  obtain ⟨s9, c9, q9, hc9, hI9, hr9⟩ := rLoop_run (p := p) (ω := ω) G hL hB hi N 0 s8
    (by omega) hR8 (by simp [s8, s7, setR]) (by simp [s8, setR]) hI0
  have h150 : s9.regs 150 = i := by
    rw [hr9 150 (by unfold ScrP; omega), r8 150 (by omega) (by omega) (by omega), hR.r150]
  have q10 := run_assign (w := w) (p := p) (ω := ω) (r := 150) (st := s9)
    (e := .bin .add (.reg 150) (.const 1)) (v := i + 1)
    (by simp [Expr.eval, BinOp.eval, h150, hw1, show i + 1 < 2 ^ w by have := hL.hK; omega])
  have hrun := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq (q8.seq (q9.seq q10))))))))
  refine ⟨_, _, hrun, ?_, ?_, by simp [setR], fun x hx h150' => ?_⟩
  · simp only [pPassCost, Expr.size, Nat.add_sub_cancel_left] at hc3 hc6 hc9 ⊢
    omega
  · have hm : (setR s9 150 (i + 1)).mem = s9.mem := rfl
    rw [hm]
    refine ⟨hI9.low, hI9.high, fun r' hr' => hI9.alD r' hr', fun i' hi' r' hr' => ?_,
      fun i' hi' hi'K r' hr' => hI9.acZ i' hi'K r' hr' (Or.inl (by omega))⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
    · exact hI9.acP i' h r' hr'
    · exact hI9.acD r' hr'
  · simp only [setR]; rw [Function.update_of_ne h150', hr9 x hx]
    unfold ScrP at hx
    exact r8 x (by omega) (by omega) (by omega)

/-! ## All passes -/

/-- The loop over the pass index (register `150`). -/
def passLoop : Stmt := .loop (.bin .lt (.reg 150) (.reg 101)) pPass

theorem passLoop_run (G : Multigraph (Fin n) (Fin m)) {ev : ℕ → Event (Fin m)} {ps : ℕ → ℕ}
    {N K R OA AL AC P Z : ℕ} {M0 : ℕ → ℕ} (hL : PLayout w n m N K R OA AL AC P Z)
    (hB : BaseIn G ev ps N R OA M0) :
    ∀ (k i : ℕ) (st : State), i + k = K → PRegs st n N K R OA AL AC P Z i →
      OInv G ev ps N K AL AC Z i M0 st.mem →
      ∃ st' c, Run w p passLoop st ω st' c ∧ c ≤ k * (pPassCost n N + 4) + 4 ∧
        OInv G ev ps N K AL AC Z K M0 st'.mem ∧
        (∀ x, ¬ ScrP x → x ≠ 150 → st'.regs x = st.regs x) := by
  have hw1 : 1 < 2 ^ w := by have := hL.hw; omega
  intro k
  induction k with
  | zero =>
    intro i st hik hR hI
    refine ⟨st, _, Run.loop_exit (by simp [Expr.eval, BinOp.eval, hR.r150, hR.r101,
      show ¬ i < K by omega, show (0 : ℕ) < 2 ^ w by omega]), by simp [Expr.size], ?_,
      fun _ _ _ => rfl⟩
    obtain rfl : i = K := by omega
    exact hI
  | succ k ih =>
    intro i st hik hR hI
    have hi : i < K := by omega
    obtain ⟨s1, c1, q1, hc1, hI1, h150, hr1⟩ := pPass_run (p := p) (ω := ω) G hL hB hi st hR hI
    have kk : ∀ x, ¬ ScrP x → x ≠ 150 → s1.regs x = st.regs x := hr1
    have hR1 : PRegs s1 n N K R OA AL AC P Z (i + 1) :=
      ⟨by rw [kk 0 (by unfold ScrP; omega) (by omega), hR.r0],
       by rw [kk 9 (by unfold ScrP; omega) (by omega), hR.r9],
       by rw [kk 10 (by unfold ScrP; omega) (by omega), hR.r10],
       by rw [kk 100 (by unfold ScrP; omega) (by omega), hR.r100],
       by rw [kk 101 (by unfold ScrP; omega) (by omega), hR.r101],
       by rw [kk 103 (by unfold ScrP; omega) (by omega), hR.r103],
       by rw [kk 106 (by unfold ScrP; omega) (by omega), hR.r106],
       by rw [kk 107 (by unfold ScrP; omega) (by omega), hR.r107],
       by rw [kk 108 (by unfold ScrP; omega) (by omega), hR.r108], h150⟩
    obtain ⟨st', c', hr', hc', hI', hrg'⟩ := ih (i + 1) s1 (by omega) hR1 hI1
    have hg : (Expr.bin .lt (.reg 150) (.reg 101)).eval w st = some 1 := by
      simp [Expr.eval, BinOp.eval, hR.r150, hR.r101, hi, hw1]
    refine ⟨st', _, Run.loop_iter hg one_ne_zero q1 hr', ?_, hI', fun x hx h => by
      rw [hrg' x hx h, hr1 x hx h]⟩
    simp only [Expr.size] at hc' ⊢
    have : (k + 1) * (pPassCost n N + 4) = k * (pPassCost n N + 4) + (pPassCost n N + 4) := by
      ring
    omega

/-- Initialisation: alive flags `1`, selection flags `0`, pass index `0`. -/
def passInit : Stmt :=
  .seq (.assign 17 (.reg 107)) <| .seq (.assign 18 (.bin .add (.reg 107) (.reg 100))) <|
  .seq (fill (.const 1)) <|
  .seq (.assign 17 (.reg 108)) <|
  .seq (.assign 18 (.bin .add (.reg 108) (.bin .mul (.reg 101) (.reg 100)))) <|
  .seq (fill (.const 0)) (.assign 150 (.const 0))

/-- **The `K` passes.** -/
def passProg : Stmt := .seq passInit passLoop

/-- The cost of all passes. -/
def passCost (n N K : ℕ) : ℕ := N * 12 + K * N * 12 + 40 + (K * (pPassCost n N + 4) + 4)

/-- **The passes, run.** From the parameter registers (pass index register arbitrary) and
the input data below `AL` (edge array, records, sorted order), `passProg` halts with the selection
flags of every pass: `AC + iN + r` holds `[accP G i evS r]` for `i < K`, `r < N`. -/
theorem passProg_run (G : Multigraph (Fin n) (Fin m)) {ev : ℕ → Event (Fin m)} {ps : ℕ → ℕ}
    {N K R OA AL AC P Z : ℕ} (hL : PLayout w n m N K R OA AL AC P Z) (st : State)
    (hB : BaseIn G ev ps N R OA st.mem) (hR : ∀ i, PRegs (setR st 150 i) n N K R OA AL AC P Z i) :
    ∃ st' c, Run w p passProg st ω st' c ∧ c ≤ passCost n N K ∧
      (∀ i < K, ∀ r < N, st'.mem (AC + (i * N + r)) = ind (accP G i (evS ev ps) r)) ∧
      (∀ a, (a < AL ∨ Z + n ≤ a) → st'.mem a = st.mem a) ∧
      (∀ x, ¬ ScrP x → x ≠ 150 → st'.regs x = st.regs x) := by
  have hw1 : 1 < 2 ^ w := by have := hL.hw; omega
  have hw0 : (0 : ℕ) < 2 ^ w := by omega
  have hR0 := hR 0
  have g : ∀ x, x ≠ 150 → (setR st 150 0).regs x = st.regs x := fun x hx => by
    simp [setR, Function.update_of_ne hx]
  have r107 : st.regs 107 = AL := by rw [← g 107 (by omega)]; exact hR0.r107
  have r108 : st.regs 108 = AC := by rw [← g 108 (by omega)]; exact hR0.r108
  have r100 : st.regs 100 = N := by rw [← g 100 (by omega)]; exact hR0.r100
  have r101 : st.regs 101 = K := by rw [← g 101 (by omega)]; exact hR0.r101
  have hA := hL.hA; have hC := hL.hC; have hP := hL.hP; have hZ := hL.hZ
  have hKN : K * N < 2 ^ w := by omega
  have q1 := run_assign (w := w) (p := p) (ω := ω) (r := 17) (st := st) (e := .reg 107) (v := AL)
    (by simp [Expr.eval, r107])
  set s1 := setR st 17 AL
  have q2 := run_assign (w := w) (p := p) (ω := ω) (r := 18) (st := s1)
    (e := .bin .add (.reg 107) (.reg 100)) (v := AL + N)
    (by simp [s1, setR, Expr.eval, BinOp.eval, r107, r100, show AL + N < 2 ^ w by omega])
  set s2 := setR s1 18 (AL + N)
  obtain ⟨s3, c3, q3, hc3, hr3, hm3⟩ := fill_run (p := p) (ω := ω)
    (val := .const 1) (a := AL) (b := AL + N) (f := fun _ => 1) hw1
    (by omega) (by omega) s2 (by simp [s2, setR]) (by simp [s2, s1, setR])
    (fun s j _ _ _ _ => by simp [Expr.eval, hw1])
  have r3 : ∀ x, x ≠ 17 → x ≠ 18 → s3.regs x = st.regs x := fun x a b => by
    rw [hr3 x a b]; simp [s2, s1, setR, Function.update_of_ne a, Function.update_of_ne b]
  have q4 := run_assign (w := w) (p := p) (ω := ω) (r := 17) (st := s3) (e := .reg 108) (v := AC)
    (by simp [Expr.eval, r3 108 (by omega) (by omega), r108])
  set s4 := setR s3 17 AC
  have q5 := run_assign (w := w) (p := p) (ω := ω) (r := 18) (st := s4)
    (e := .bin .add (.reg 108) (.bin .mul (.reg 101) (.reg 100))) (v := AC + K * N)
    (by simp [s4, setR, Expr.eval, BinOp.eval, r3 108 (by omega) (by omega), r108,
      r3 101 (by omega) (by omega), r101, r3 100 (by omega) (by omega), r100, hKN,
      show AC + K * N < 2 ^ w by omega])
  set s5 := setR s4 18 (AC + K * N)
  obtain ⟨s6, c6, q6, hc6, hr6, hm6⟩ := fill_run (p := p) (ω := ω)
    (val := .const 0) (a := AC) (b := AC + K * N) (f := fun _ => 0) hw1
    (by omega) (by omega) s5 (by simp [s5, setR]) (by simp [s5, s4, setR])
    (fun s j _ _ _ _ => by simp [Expr.eval, hw0])
  have r6 : ∀ x, x ≠ 17 → x ≠ 18 → s6.regs x = st.regs x := fun x a b => by
    rw [hr6 x a b]; simp only [s5, s4, setR, Function.update_of_ne a, Function.update_of_ne b]
    exact r3 x a b
  have q7 := run_assign (w := w) (p := p) (ω := ω) (r := 150) (st := s6) (e := .const 0) (v := 0)
    (by simp [Expr.eval, hw0])
  set s7 := setR s6 150 0
  set M2 := fillMem (fillMem st.mem AL (AL + N) (fun _ => 1)) AC (AC + K * N) (fun _ => 0)
  have hm7 : s7.mem = M2 := by
    simp only [s7, setR]; rw [hm6]; simp only [s5, s4, setR]; rw [hm3]; rfl
  have hM2 : ∀ a, (a < AL ∨ AC + K * N ≤ a) → M2 a = st.mem a := fun a ha => by
    simp only [M2, fillMem]; split_ifs <;> first | rfl | omega
  have hR7 : PRegs s7 n N K R OA AL AC P Z 0 := by
    have h := pRegs_of hR0 (fun x => x = 17 ∨ x = 18) (fun x hx => by unfold NotP; omega)
      (fun x hx => by
        show s7.regs x = (setR st 150 0).regs x
        by_cases h150 : x = 150
        · subst h150; simp [s7, setR]
        · simp only [s7, setR, Function.update_of_ne h150]
          rw [r6 x (by omega) (by omega)])
    exact h
  have hI0 : OInv G ev ps N K AL AC Z 0 st.mem s7.mem := by
    rw [hm7]
    refine ⟨fun a ha => hM2 a (Or.inl ha), fun a ha => hM2 a (Or.inr (by omega)),
      fun r' hr' => ?_, fun i' hi' => absurd hi' (by omega), fun i' _ hi' r' hr' => ?_⟩
    · rw [ind_eq_one (surv_zero G _ r')]
      simp only [M2, fillMem]; split_ifs <;> first | rfl | omega
    · have := ac_lt hi' hr'
      simp only [M2, fillMem]; split_ifs <;> first | rfl | omega
  obtain ⟨s8, c8, q8, hc8, hI8, hr8⟩ := passLoop_run (p := p) (ω := ω) G hL
    (M0 := st.mem) (by exact hB) K 0 s7 (by omega) hR7 hI0
  have hrun := q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq q7)))))
  refine ⟨s8, _, hrun.seq q8, ?_, fun i hi r hr => hI8.acP i hi r hr,
    fun a ha => ?_, fun x hx h150 => ?_⟩
  · simp only [passCost, Expr.size, Nat.add_sub_cancel_left] at hc3 hc6 hc8 ⊢
    nlinarith
  · rcases ha with ha | ha
    · exact hI8.low a ha
    · exact hI8.high a ha
  · rw [hr8 x hx h150]; simp only [s7, setR, Function.update_of_ne h150]
    unfold ScrP at hx
    exact r6 x (by omega) (by omega)

end

end ExactMinCut.Section08.RecoverPass

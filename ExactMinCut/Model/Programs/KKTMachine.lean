import Mathlib
import ExactMinCut.Model.Programs.KKTFull
import ExactMinCut.Model.Programs.KKTRec

/-!
# The KKT recursion on the machine, part 1: the step lemma and the light-edge primitive

Paper reference: the expected-linear maximum spanning forest of Karger, Klein and Tarjan used in
§8 (mathematics: `Model/Programs/KKTRec.lean`, `Graph/KKTCost.lean`).

**Contents.**
* `kkt_step`: the identity behind one level of the recursion, for an *arbitrary* sample: if
  `B' ⊆ msfOf B Y` and `S ⊆ Y \ B'`, then
  `B' ∪ msfOf (B ∪ B') (lightB (B ∪ B') (msfOf (B ∪ B') S) (Y \ B')) = msfOf B Y`.
  The machine's correctness therefore does not depend on which bits it reads.
* `jtProg`: a verified machine program computing, for flag arrays `B`, `P`, `Y` (sets of edges),
  the flags of `lightB G (W R) B P Y`, i.e. the edges of `Y` whose ends are not joined by `B`
  together with the edges of `P` heavier than them. With `P = Y` this is `msfOf B Y` (the base case
  of the recursion); with `P` a forest it is the light-edge filter. It generalises
  `KKTFull.msfProg` (per edge `f`: build the auxiliary graph keeping `B` and the heavier edges of
  `P`, label components with `CCLin.componentsLin`, compare the labels of the ends of `f`), now with
  a **full memory frame**: every word address `≥ 2^{w₀}` outside the output array is unchanged, and
  so is all real memory (`jtProg_triple`). Cost `≤ m (352 n + 460 m + 300) + 60`.

The light filter here is the brute-force `O(m (n + m))` one, not `PathMin.kktVerifyFast`.
-/

namespace ExactMinCut.Model.Programs.KKTMachine

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.Boruvka (EU EV EU_fin EV_fin EU_lt EV_lt W)
open ExactMinCut.Model.Programs.KKTFull (e2 eZ cc_frame eval_bin eval_load eval_const eq_le_one)

noncomputable section

/-! ### The step lemma -/

section Step

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Multigraph V E} {w : E → ℝ}

omit [Fintype E] in
/-- Disjointness is kept by one level. -/
lemma disj_step {B Y B' : Finset E} (hd : Disjoint B Y) : Disjoint (B ∪ B') (Y \ B') :=
  disjoint_union_left.2 ⟨disjoint_of_subset_right sdiff_subset hd, disjoint_sdiff⟩

/-- **One level of KKT, for any sample.** -/
theorem kkt_step (hw : Function.Injective w) {B Y B' S : Finset E} (hd : Disjoint B Y)
    (hB' : B' ⊆ KKTRec.msfOf G w B Y) (hS : S ⊆ Y \ B') :
    B' ∪ KKTRec.msfOf G w (B ∪ B')
        (KKTRec.lightB G w (B ∪ B') (KKTRec.msfOf G w (B ∪ B') S) (Y \ B')) =
      KKTRec.msfOf G w B Y := by
  rw [← KKTRec.msfOf_light hS]
  exact (KKTRec.msfOf_contract hw hd hB').symm

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The base case: `lightB B Y Y = msfOf B Y`. -/
lemma lightB_self (B Y : Finset E) : KKTRec.lightB G w B Y Y = KKTRec.msfOf G w B Y := rfl

end Step

/-! ### Flag arrays -/

/-- The flags of a set of edges `X ⊆ Fin m` at word addresses `F, …, F + m − 1`. -/
def FlagsAt {m : ℕ} (F : ℕ) (X : Finset (Fin m)) (mem : ℕ → ℕ) : Prop :=
  ∀ k : Fin m, mem (F + k) = if k ∈ X then 1 else 0

/-- The frame relative to the initial state: every word address `≥ 2^{w₀}` outside the output
array `[OF, OF + m)` and all real memory are those of `S0`. -/
def Fr (m w₀ OF : ℕ) (S0 st : State) : Prop :=
  (∀ x, 2 ^ w₀ ≤ x → (x < OF ∨ OF + m ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem

/-- Two address intervals are disjoint. -/
def Disj (a la b lb : ℕ) : Prop := a + la ≤ b ∨ b + lb ≤ a

/-! ### The light-edge primitive -/

section Graph

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (B P : Finset (Fin m))

/-- Edge `k` is kept in the auxiliary graph for `f`. -/
def keepP (f k : Fin m) : Prop := k ∈ B ∨ (k ∈ P ∧ R f < R k)

open Classical in
/-- The auxiliary graph for `f`: the edges of `B` and the edges of `P` heavier than `f`; every
other edge becomes a loop. -/
def Hj (f : Fin m) : Multigraph (Fin n) (Fin m) where
  ends k := if keepP R B P f k then G.ends k else ((G.ends k).1, (G.ends k).1)
  cap := G.cap
  cap_nonneg := G.cap_nonneg

/-- The set computed by the primitive. -/
def jset (Y : Finset (Fin m)) : Finset (Fin m) := KKTRec.lightB G (W R) B P Y

variable {G R B P}

lemma keepP_iff (f k : Fin m) :
    keepP R B P f k ↔ k ∈ B ∪ KKTRec.heavier (W R) P f := by
  unfold keepP KKTRec.heavier W
  rw [mem_union, mem_filter]

/-- **Connectivity in the auxiliary graph.** -/
theorem hj_joined (f : Fin m) (x y : Fin n) :
    (Hj G R B P f).Joined univ x y ↔ G.Joined (B ∪ KKTRec.heavier (W R) P f) x y := by
  classical
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hst ih =>
      obtain ⟨e, -, hends⟩ := hst
      by_cases hl : keepP R B P f e
      · have he : (Hj G R B P f).ends e = G.ends e := by simp [Hj, hl]
        rw [he] at hends
        exact Relation.ReflTransGen.tail ih ⟨e, (keepP_iff f e).1 hl, hends⟩
      · have he : (Hj G R B P f).ends e = ((G.ends e).1, (G.ends e).1) := by simp [Hj, hl]
        rw [he] at hends
        have hbc : b = c := by
          rcases hends with h | h <;> simp only [Prod.mk.injEq] at h <;> rw [← h.1, ← h.2]
        rw [← hbc]; exact ih
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hst ih =>
      obtain ⟨e, he, hends⟩ := hst
      have hl : keepP R B P f e := (keepP_iff f e).2 he
      have he' : (Hj G R B P f).ends e = G.ends e := by simp [Hj, hl]
      exact Relation.ReflTransGen.tail ih ⟨e, mem_univ _, he' ▸ hends⟩

variable (G R B P) in
open Classical in
/-- The second end written for edge `k` of the auxiliary graph. -/
def hvj (f : Fin m) (k : ℕ) : ℕ :=
  if h : k < m then (if keepP R B P f ⟨k, h⟩ then EV G k else EU G k) else EU G k

lemma hj_edges (f : Fin m) {mem : ℕ → ℕ}
    (h : ∀ k < m, mem (2 * k) = EU G k ∧ mem (2 * k + 1) = hvj G R B P f k) :
    EdgesIn (Hj G R B P f) mem := by
  classical
  intro j
  obtain ⟨a, b⟩ := h j j.2
  refine ⟨?_, ?_⟩
  · rw [a, EU_fin]; by_cases hl : keepP R B P f j <;> simp [Hj, hl]
  · rw [b]; unfold hvj
    have hj : (⟨(j : ℕ), j.2⟩ : Fin m) = j := rfl
    by_cases hl : keepP R B P f j
    · simp [Hj, hl, EV_fin]
    · simp [Hj, hl, EU_fin]

variable (G R B P) in
open Classical in
/-- The flag of edge `j`. -/
def jflag (Y : Finset (Fin m)) (j : Fin m) : ℕ := if j ∈ jset G R B P Y then 1 else 0

end Graph

/-! ### The program -/

/-- `reg r + reg i`. -/
def aR (r i : ℕ) : Expr := .bin .add (.reg r) (.reg i)

/-- Keep edge `g` (register 31) for `f` (register 30): `[g ∈ B] + [g ∈ P]·[R f < R g]`. -/
def keepE : Expr :=
  .bin .add (.load (aR 36 31))
    (.bin .mul (.load (aR 37 31)) (.rlt (.load (.reg 30)) (.load (.reg 31))))

/-- One step of building the auxiliary graph. -/
def jbuildBody : Stmt :=
  .seq (.store (e2 0) (.load (eZ 31 0)))
    (.seq (.cond keepE (.store (e2 1) (.load (eZ 31 1))) (.store (e2 1) (.load (eZ 31 0))))
      (.assign 31 (.bin .add (.reg 31) (.const 1))))

/-- Build the auxiliary graph. -/
def jbuildLoop : Stmt := .loop (.bin .lt (.reg 31) (.reg 33)) jbuildBody

/-- Store the flag of `f`: `[f ∈ Y]·(1 − [labels of the ends agree])`. -/
def jflagS (Bc : ℕ) : Stmt :=
  .store (aR 35 30)
    (.bin .mul (.load (aR 38 30))
      (.bin .sub (.const 1) (.bin .eq (.load (.bin .add (.const Bc) (.load (eZ 30 0))))
        (.load (.bin .add (.const Bc) (.load (eZ 30 1)))))))

/-- One outer iteration. -/
def jouterBody (n m Bc : ℕ) : Stmt :=
  .seq (.assign 31 (.const 0)) (.seq jbuildLoop (.seq (KKTFull.callCC n m Bc)
    (.seq (jflagS Bc) (.assign 30 (.bin .add (.reg 30) (.const 1))))))

/-- **The light-edge primitive.** -/
def jtProg (n m Bc Z OF BF PF YF : ℕ) : Stmt :=
  .seq (.assign 30 (.const 0)) (.seq (.assign 33 (.const m)) (.seq (.assign 34 (.const Z))
    (.seq (.assign 35 (.const OF)) (.seq (.assign 36 (.const BF)) (.seq (.assign 37 (.const PF))
      (.seq (.assign 38 (.const YF))
        (.loop (.bin .lt (.reg 30) (.reg 33)) (jouterBody n m Bc))))))))

/-! ### Layout and invariants -/

/-- The layout of the primitive. -/
structure JLay (w₀ w n m Bc Z OF BF PF YF : ℕ) : Prop where
  hle : w₀ ≤ w
  hBm : 2 * m ≤ Bc
  hW0 : Bc + 3 * n + 2 * m + 2 < 2 ^ w₀
  hZ : 2 ^ w₀ ≤ Z
  hOF : 2 ^ w₀ ≤ OF
  hBF : 2 ^ w₀ ≤ BF
  hPF : 2 ^ w₀ ≤ PF
  hYF : 2 ^ w₀ ≤ YF
  hWZ : Z + 2 * m + 2 < 2 ^ w
  hWO : OF + m + 2 < 2 ^ w
  hWB : BF + m < 2 ^ w
  hWP : PF + m < 2 ^ w
  hWY : YF + m < 2 ^ w
  dZ : Disj Z (2 * m) OF m
  dB : Disj BF m OF m
  dP : Disj PF m OF m
  dY : Disj YF m OF m

/-- The inputs of the primitive in a state. -/
structure JIn {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (B P Y : Finset (Fin m))
    (Z BF PF YF : ℕ) (S0 : State) : Prop where
  edges : ∀ k < m, S0.mem (Z + 2 * k) = EU G k ∧ S0.mem (Z + 2 * k + 1) = EV G k
  wts : ∀ k < m, S0.rmem k = R k
  fB : FlagsAt BF B S0.mem
  fP : FlagsAt PF P S0.mem
  fY : FlagsAt YF Y S0.mem

section Inv

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (R : ℕ → ℝ) (B P Y : Finset (Fin m))
  (w₀ Z OF BF PF YF : ℕ) (S0 : State)

/-- The persistent facts after `f` outer iterations. -/
def JKeep (f : ℕ) (st : State) : Prop :=
  st.regs 30 = f ∧ st.regs 33 = m ∧ st.regs 34 = Z ∧ st.regs 35 = OF ∧ st.regs 36 = BF ∧
    st.regs 37 = PF ∧ st.regs 38 = YF ∧ f ≤ m ∧ Fr m w₀ OF S0 st ∧
    ∀ j : Fin m, (j : ℕ) < f → st.mem (OF + j) = jflag G R B P Y j

/-- The auxiliary graph written for the first `g` edges. -/
def JInner (f : Fin m) (g : ℕ) (st : State) : Prop :=
  JKeep G R B P Y w₀ Z OF BF PF YF S0 f st ∧ st.regs 31 = g ∧ g ≤ m ∧
    ∀ k < g, st.mem (2 * k) = EU G k ∧ st.mem (2 * k + 1) = hvj G R B P f k

/-- After the labelling. -/
def JMid (Bc : ℕ) (f : Fin m) (st : State) : Prop :=
  JKeep G R B P Y w₀ Z OF BF PF YF S0 f st ∧
    ∀ x y : Fin n, st.mem (Bc + x) = st.mem (Bc + y) ↔ (Hj G R B P f).Joined univ x y

end Inv

/-! ### Body proofs -/

section Bodies

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Z OF BF PF YF : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ} {B P Y : Finset (Fin m)} {S0 : State}

lemma pow_le (hL : JLay w₀ w n m Bc Z OF BF PF YF) : 2 ^ w₀ ≤ 2 ^ w :=
  Nat.pow_le_pow_right (by norm_num) hL.hle

lemma e2_ev (hL : JLay w₀ w n m Bc Z OF BF PF YF) (st : State) {g off : ℕ} (hg : g < m)
    (ho : off < 2) (h31 : st.regs 31 = g) : (e2 off).eval w st = some (2 * g + off) := by
  have W0 := hL.hW0; have hp := pow_le hL
  have : 2 * g + off < 2 ^ w := by omega
  have : 2 * g < 2 ^ w := by omega
  have : off < 2 ^ w := by omega
  have : 2 < 2 ^ w := by omega
  simp [e2, Expr.eval, BinOp.eval, *]

lemma eZ_ev (hL : JLay w₀ w n m Bc Z OF BF PF YF) (st : State) {r g off : ℕ} (hg : g < m)
    (ho : off < 2) (hr : st.regs r = g) (h34 : st.regs 34 = Z) :
    (eZ r off).eval w st = some (Z + 2 * g + off) := by
  have W := hL.hWZ
  have : Z + (2 * g + off) < 2 ^ w := by omega
  have : 2 * g + off < 2 ^ w := by omega
  have : 2 * g < 2 ^ w := by omega
  have : off < 2 ^ w := by omega
  have : 2 < 2 ^ w := by omega
  simp [eZ, Expr.eval, BinOp.eval, *]
  omega

lemma aR_ev (st : State) {r i a k : ℕ} (hr : st.regs r = a) (hi : st.regs i = k)
    (h : a + k < 2 ^ w) : (aR r i).eval w st = some (a + k) := by
  simp [aR, Expr.eval, BinOp.eval, hr, hi, h]

/-- Reading the inputs through the frame. -/
lemma rd_edges (hL : JLay w₀ w n m Bc Z OF BF PF YF) (hI : JIn G R B P Y Z BF PF YF S0)
    {st : State} (hF : Fr m w₀ OF S0 st) {k : ℕ} (hk : k < m) :
    st.mem (Z + 2 * k) = EU G k ∧ st.mem (Z + 2 * k + 1) = EV G k := by
  have hZ := hL.hZ; have hd := hL.dZ
  obtain ⟨a, b⟩ := hI.edges k hk
  refine ⟨?_, ?_⟩
  · rw [hF.1 _ (by omega) (by unfold Disj at hd; omega)]; exact a
  · rw [hF.1 _ (by omega) (by unfold Disj at hd; omega)]; exact b

lemma rd_flag {F : ℕ} {X : Finset (Fin m)} (hF0 : 2 ^ w₀ ≤ F) (hd : Disj F m OF m)
    (hX : FlagsAt F X S0.mem) {st : State} (hF : Fr m w₀ OF S0 st) (k : Fin m) :
    st.mem (F + k) = if k ∈ X then 1 else 0 := by
  have := k.2
  rw [hF.1 _ (by omega) (by unfold Disj at hd; omega)]; exact hX k

lemma fr_upd_low {st : State} (hF : Fr m w₀ OF S0 st) {a v : ℕ} (ha : a < 2 ^ w₀) :
    Fr m w₀ OF S0 { st with mem := Function.update st.mem a v, touched := st.touch a } := by
  refine ⟨fun x hx hx' => ?_, hF.2⟩
  dsimp only; rw [Function.update_of_ne (by omega)]; exact hF.1 x hx hx'

lemma keep_upd_low {f : ℕ} {st : State} (hK : JKeep G R B P Y w₀ Z OF BF PF YF S0 f st)
    (hL : JLay w₀ w n m Bc Z OF BF PF YF) {a v : ℕ} (ha : a < 2 ^ w₀) :
    JKeep G R B P Y w₀ Z OF BF PF YF S0 f
      { st with mem := Function.update st.mem a v, touched := st.touch a } := by
  have := hL.hOF
  obtain ⟨h30, h33, h34, h35, h36, h37, h38, hf, hF, hO⟩ := hK
  refine ⟨h30, h33, h34, h35, h36, h37, h38, hf, fr_upd_low hF ha, fun j hj => ?_⟩
  dsimp only; rw [Function.update_of_ne (by omega)]; exact hO j hj

lemma keep_upd_reg {f : ℕ} {st : State} (hK : JKeep G R B P Y w₀ Z OF BF PF YF S0 f st)
    {r v : ℕ} (hr : r < 30 ∨ 38 < r ∨ r = 31 ∨ r = 32) :
    JKeep G R B P Y w₀ Z OF BF PF YF S0 f { st with regs := Function.update st.regs r v } := by
  obtain ⟨a30, a33, a34, a35, a36, a37, a38, hf, hF, hO⟩ := hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hf, hF, hO⟩ <;> dsimp only <;>
    rw [Function.update_of_ne (by omega)] <;> assumption

/-- One step of the build loop. -/
theorem jbuildBody_T (hL : JLay w₀ w n m Bc Z OF BF PF YF) (hI : JIn G R B P Y Z BF PF YF S0)
    (f : Fin m) (g : ℕ) (hg : g < m) :
    Triple w p ω (JInner G R B P Y w₀ Z OF BF PF YF S0 f g) jbuildBody
      (fun o st => o = .normal ∧ JInner G R B P Y w₀ Z OF BF PF YF S0 f (g + 1) st) 60 := by
  classical
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨hK, h31, -, hH⟩ := hst
  have hK' := hK
  obtain ⟨h30, h33, h34, h35, h36, h37, h38, hfm, hF, hO⟩ := hK'
  have W := hL.hWZ; have W0 := hL.hW0; have hZ := hL.hZ; have hBm := hL.hBm
  have hp := pow_le hL
  have hw0 : w ≠ 0 := by rintro rfl; simp at W
  have hw0' : 0 < w := Nat.pos_of_ne_zero hw0
  obtain ⟨o1, o2⟩ := rd_edges hL hI hF hg
  have lt0 : 2 * g + 0 < 2 ^ w₀ := by omega
  have lt1 : 2 * g + 1 < 2 ^ w₀ := by omega
  set st1 : State :=
    { st with mem := Function.update st.mem (2 * g + 0) (EU G g), touched := st.touch (2 * g + 0) }
    with hst1
  have hK1 : JKeep G R B P Y w₀ Z OF BF PF YF S0 f st1 := keep_upd_low hK hL lt0
  have hF1 : Fr m w₀ OF S0 st1 := hK1.2.2.2.2.2.2.2.2.1
  obtain ⟨m1a, m1b⟩ := rd_edges hL hI hF1 hg
  have r30 : st1.regs 30 = f := by rw [hst1]; exact h30
  have r31 : st1.regs 31 = g := by rw [hst1]; exact h31
  have r34 : st1.regs 34 = Z := by rw [hst1]; exact h34
  have r36 : st1.regs 36 = BF := by rw [hst1]; exact h36
  have r37 : st1.regs 37 = PF := by rw [hst1]; exact h37
  have rr : st1.rmem = S0.rmem := hF1.2
  have mem1 : st1.mem = Function.update st.mem (2 * g + 0) (EU G g) := by rw [hst1]
  set gf : Fin m := ⟨g, hg⟩ with hgf
  have fb := rd_flag hL.hBF hL.dB hI.fB hF1 gf
  have fp := rd_flag hL.hPF hL.dP hI.fP hF1 gf
  have bB : BF + g < 2 ^ w := by have := hL.hWB; omega
  have bP : PF + g < 2 ^ w := by have := hL.hWP; omega
  have hcomp : (Expr.rlt (.load (.reg 30)) (.load (.reg 31))).eval w st1 =
      some (if R f < R g then 1 else 0) := by
    simp [Expr.eval, RExpr.eval, hw0', r30, r31, rr, hI.wts f f.2, hI.wts g hg]
  set kv : ℕ := (if gf ∈ B then 1 else 0) + (if gf ∈ P then 1 else 0) * (if R f < R g then 1 else 0)
    with hkv
  have kvle : kv ≤ 2 := by
    simp only [hkv]; split_ifs <;> simp
  have hkeep : keepE.eval w st1 = some kv := by
    have e1 := eval_load st1 (aR_ev (w := w) st1 r36 r31 bB)
    have e2' := eval_load st1 (aR_ev (w := w) st1 r37 r31 bP)
    have hm : (if gf ∈ P then 1 else 0) * (if R f < R g then 1 else 0) ≤ 1 := by
      split_ifs <;> simp
    have e3 := eval_bin (w := w) .mul st1 e2' hcomp
      (by simp only [BinOp.eval]; rw [show st1.mem (PF + g) = if gf ∈ P then 1 else 0 from fp]
          omega)
    have e4 := eval_bin (w := w) .add st1 e1 e3
      (by simp only [BinOp.eval]; rw [show st1.mem (BF + g) = if gf ∈ B then 1 else 0 from fb,
            show st1.mem (PF + g) = if gf ∈ P then 1 else 0 from fp]; omega)
    rw [keepE, e4]; simp only [BinOp.eval]
    rw [show st1.mem (BF + g) = if gf ∈ B then 1 else 0 from fb,
      show st1.mem (PF + g) = if gf ∈ P then 1 else 0 from fp]
  have hkp : kv ≠ 0 ↔ keepP R B P f gf := by
    simp only [hkv, keepP]; split_ifs <;> simp_all
  have post : ∀ v, v = hvj G R B P f g →
      Triple w p ω
        (· = { st1 with mem := Function.update st1.mem (2 * g + 1) v, touched := st1.touch (2 * g + 1) })
        (.assign 31 (.bin .add (.reg 31) (.const 1)))
        (fun o st' => o = .normal ∧ JInner G R B P Y w₀ Z OF BF PF YF S0 f (g + 1) st') 4 := by
    intro v hv'
    refine CCLin.T_fin (CCLin.T_assign (v := g + 1) ?_) ?_
    · have : g + 1 < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, r31, this, hw0]
    · refine ⟨rfl, keep_upd_reg (keep_upd_low hK1 hL lt1) (by omega), by simp, by omega,
        fun k hk => ?_⟩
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
      (e2_ev hL st hg (by norm_num) h31) ?_) (CCLin.T_seq (B₁ := 40)
        (st₁ := { st1 with mem := Function.update st1.mem (2 * g + 1) (hvj G R B P f g),
                            touched := st1.touch (2 * g + 1) })
        ?_ (post _ rfl))) ?_
  · simp [Expr.eval, eZ_ev hL st hg (by norm_num : 0 < 2) h31 h34, (rd_edges hL hI hF hg).1]
  · by_cases hl : keepP R B P f gf
    · have hval : hvj G R B P f g = EV G g := by simp [hvj, hg, ← hgf, hl]
      rw [hval]
      refine triple_conseq (CCLin.T_condT (v := kv) hkeep (hkp.2 hl)
        (CCLin.T_store (x := 2 * g + 1) (v := EV G g)
          (e2_ev hL st1 hg (by norm_num) r31) ?_))
        (fun _ h => h) (fun _ _ h => h) (by simp [keepE, aR, e2, eZ, Expr.size, RExpr.size])
      simp [Expr.eval, eZ_ev hL st1 hg (by norm_num : 1 < 2) r31 r34, m1b]
    · have hval : hvj G R B P f g = EU G g := by simp [hvj, hg, ← hgf, hl]
      have hk0 : kv = 0 := by by_contra h; exact hl (hkp.1 h)
      rw [hval]
      refine triple_cost_mono (CCLin.T_condF (by rw [hkeep, hk0])
        (CCLin.T_store (x := 2 * g + 1) (v := EU G g)
          (e2_ev hL st1 hg (by norm_num) r31) ?_))
        (by simp [keepE, aR, e2, eZ, Expr.size, RExpr.size])
      have m1a' : st1.mem (Z + 2 * g + 0) = EU G g := by simpa using m1a
      simp only [Expr.eval]
      rw [eZ_ev hL st1 hg (by norm_num : 0 < 2) r31 r34]
      exact congrArg some m1a'
  · simp [e2, eZ, Expr.size]

/-- The build loop. -/
theorem jbuildLoop_T (hL : JLay w₀ w n m Bc Z OF BF PF YF) (hI : JIn G R B P Y Z BF PF YF S0)
    (f : Fin m) :
    Triple w p ω (JInner G R B P Y w₀ Z OF BF PF YF S0 f 0) jbuildLoop
      (fun o st => o = .normal ∧ JInner G R B P Y w₀ Z OF BF PF YF S0 f m st) (m * 64 + 4) := by
  have W := hL.hWZ
  have hw1 : 1 < 2 ^ w := by omega
  exact Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := JInner G R B P Y w₀ Z OF BF PF YF S0 f) (r := 31) (rb := 33) (N := m)
    (body := jbuildBody) (b := 60) hw1 (fun j x hx => ⟨hx.2.1, hx.1.2.1⟩)
    (fun j hj => jbuildBody_T hL hI f j hj)

/-- Setting up and calling the labelling. -/
theorem jcallCC_T (hL : JLay w₀ w n m Bc Z OF BF PF YF) (f : Fin m) :
    Triple w p ω (JInner G R B P Y w₀ Z OF BF PF YF S0 f m) (KKTFull.callCC n m Bc)
      (fun o st => o = .normal ∧ JMid G R B P Y w₀ Z OF BF PF YF S0 Bc f st)
      (352 * n + 390 * m + 72) := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨hK, -, -, hH⟩ := hst
  have W := hL.hWZ; have W0 := hL.hW0; have hZ := hL.hZ; have hBm := hL.hBm
  have hp := pow_le hL
  have cn : n < 2 ^ w := by omega
  have cm : m < 2 ^ w := by omega
  have cB : Bc < 2 ^ w := by omega
  have c0 : 0 < 2 ^ w := by omega
  have hEd : EdgesIn (Hj G R B P f) st.mem := hj_edges f hH
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := n) (by simp [Expr.eval, cn]))
    (CCLin.T_seq (CCLin.T_assign (v := m) (by simp [Expr.eval, cm]))
      (CCLin.T_seq (CCLin.T_assign (v := Bc) (by simp [Expr.eval, cB]))
        (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
          (triple_conseq (cc_frame (p := p) (ω := ω) (H := Hj G R B P f) hL.hle hL.hBm hL.hW0 _)
            (fun x hx => ⟨hx, by simp, by simp, by simp, hEd, by simp⟩) ?_ le_rfl))))) ?_
  · rintro o x ⟨ho, hlab, hmem, hrm, hregs⟩
    refine ⟨ho, ?_, hlab⟩
    obtain ⟨h30, h33, h34, h35, h36, h37, h38, hfm, hF, hO⟩ := hK
    have hOF := hL.hOF
    have rg : ∀ r, 14 ≤ r → x.regs r = st.regs r := by
      intro r hr; rw [hregs r hr]; dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    refine ⟨(rg 30 (by norm_num)).trans h30, (rg 33 (by norm_num)).trans h33,
      (rg 34 (by norm_num)).trans h34, (rg 35 (by norm_num)).trans h35,
      (rg 36 (by norm_num)).trans h36, (rg 37 (by norm_num)).trans h37,
      (rg 38 (by norm_num)).trans h38, hfm, ⟨fun y hy hy' => ?_, by rw [hrm]; exact hF.2⟩,
      fun j hj => ?_⟩
    · rw [hmem _ hy]; exact hF.1 y hy hy'
    · rw [hmem _ (by omega)]; exact hO j hj
  · simp [Expr.size]; omega

/-- Storing the flag and advancing. -/
theorem jflag_T (hL : JLay w₀ w n m Bc Z OF BF PF YF) (hI : JIn G R B P Y Z BF PF YF S0)
    (f : Fin m) :
    Triple w p ω (JMid G R B P Y w₀ Z OF BF PF YF S0 Bc f)
      (.seq (jflagS Bc) (.assign 30 (.bin .add (.reg 30) (.const 1))))
      (fun o st => o = .normal ∧ JKeep G R B P Y w₀ Z OF BF PF YF S0 ((f : ℕ) + 1) st) 50 := by
  classical
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨⟨h30, h33, h34, h35, h36, h37, h38, hfm, hF, hO⟩, hlab⟩ := hst
  have WZ := hL.hWZ; have W0 := hL.hW0; have hZ := hL.hZ; have hBm := hL.hBm
  have WO := hL.hWO; have hOF := hL.hOF
  have hp := pow_le hL
  have hw0 : w ≠ 0 := by rintro rfl; simp at WZ
  obtain ⟨o1, o2⟩ := rd_edges hL hI hF f.2
  set u : Fin n := (G.ends f).1
  set v : Fin n := (G.ends f).2
  have hu : EU G f = u := EU_fin f
  have hv' : EV G f = v := EV_fin f
  have cB : Bc < 2 ^ w := by omega
  have bu : Bc + (u : ℕ) < 2 ^ w := by have := u.2; omega
  have bv : Bc + (v : ℕ) < 2 ^ w := by have := v.2; omega
  have adr : OF + f < 2 ^ w := by have := f.2; omega
  have bY : YF + f < 2 ^ w := by have := hL.hWY; have := f.2; omega
  have ev0 := eZ_ev (r := 30) hL st f.2 (by norm_num : 0 < 2) h30 h34
  have ev1 := eZ_ev (r := 30) hL st f.2 (by norm_num : 1 < 2) h30 h34
  have fy := rd_flag hL.hYF hL.dY hI.fY hF f
  have key : st.mem (Bc + u) = st.mem (Bc + v) ↔
      G.Joined (B ∪ KKTRec.heavier (W R) P f) (G.ends f).1 (G.ends f).2 := by
    rw [hlab u v, hj_joined]
  have hfl : (if f ∈ Y then 1 else 0) * (1 - (if st.mem (Bc + u) = st.mem (Bc + v) then 1 else 0))
      = jflag G R B P Y f := by
    unfold jflag jset KKTRec.lightB
    by_cases h : st.mem (Bc + u) = st.mem (Bc + v)
    · have h' := key.1 h; simp [h, h']
    · have h' : ¬G.Joined (B ∪ KKTRec.heavier (W R) P f) (G.ends f).1 (G.ends f).2 :=
        fun h' => h (key.2 h')
      by_cases hy : f ∈ Y <;> simp [h, h', hy]
  have hfb : jflag G R B P Y f < 2 ^ w := by
    have : jflag G R B P Y f ≤ 1 := by unfold jflag; split_ifs <;> omega
    omega
  have f1 : (f : ℕ) + 1 < 2 ^ w := by have := f.2; omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store (x := OF + f) (v := jflag G R B P Y f)
      (aR_ev st h35 h30 adr) ?_) (CCLin.T_fin (CCLin.T_assign (v := (f : ℕ) + 1) ?_) ?_)) ?_
  · have one : (1 : ℕ) < 2 ^ w := by omega
    have o1' : st.mem (Z + 2 * (f : ℕ) + 0) = u := by rw [← hu]; simpa using o1
    have o2' : st.mem (Z + 2 * (f : ℕ) + 1) = v := by rw [← hv']; exact o2
    have a1 := eval_bin .add st (eval_const st cB) (eval_load st ev0)
      (by show Bc + st.mem (Z + 2 * (f : ℕ) + 0) < 2 ^ w; rw [o1']; exact bu)
    have a2 := eval_bin .add st (eval_const st cB) (eval_load st ev1)
      (by show Bc + st.mem (Z + 2 * (f : ℕ) + 1) < 2 ^ w; rw [o2']; exact bv)
    have a3 := eval_bin .eq st (eval_load st a1) (eval_load st a2)
      (lt_of_le_of_lt (eq_le_one _ _) one)
    have a4 := eval_bin .sub st (eval_const st one) a3
      (lt_of_le_of_lt (by simp only [BinOp.eval]; omega) one)
    have a5 := eval_load st (aR_ev (w := w) st h38 h30 bY)
    have a6 := eval_bin .mul st a5 a4 (by
      simp only [BinOp.eval]; rw [fy]
      have h1 : (if f ∈ Y then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have h2 := Nat.sub_le 1 (BinOp.eval BinOp.eq (st.mem (Bc + st.mem (Z + 2 * ↑f + 0)))
        (st.mem (Bc + st.mem (Z + 2 * ↑f + 1))))
      calc _ ≤ 1 * 1 := Nat.mul_le_mul h1 h2
        _ < 2 ^ w := by omega)
    rw [a6]
    simp only [BinOp.eval, o1', o2']
    rw [fy, hfl]
  · simp [Expr.eval, BinOp.eval, h30, f1, hw0]
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by have := f.2; omega,
      ⟨fun y hy hy' => ?_, hF.2⟩, fun j hj => ?_⟩
    · simp
    · simp [h33]
    · simp [h34]
    · simp [h35]
    · simp [h36]
    · simp [h37]
    · simp [h38]
    · dsimp only
      rw [Function.update_of_ne (by have := f.2; omega)]; exact hF.1 y hy hy'
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · rw [Function.update_of_ne (by omega)]; exact hO j hj
      · have : j = f := Fin.ext hj
        subst this; simp
  · simp [eZ, aR, Expr.size]

/-- One outer iteration. -/
theorem jouterBody_T (hL : JLay w₀ w n m Bc Z OF BF PF YF) (hI : JIn G R B P Y Z BF PF YF S0)
    (f : Fin m) :
    Triple w p ω (JKeep G R B P Y w₀ Z OF BF PF YF S0 f) (jouterBody n m Bc)
      (fun o st => o = .normal ∧ JKeep G R B P Y w₀ Z OF BF PF YF S0 ((f : ℕ) + 1) st)
      (352 * n + 460 * m + 250) := by
  have W := hL.hWZ
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  have t1 : Triple w p ω (JKeep G R B P Y w₀ Z OF BF PF YF S0 f) (.assign 31 (.const 0))
      (fun o st => o = .normal ∧ JInner G R B P Y w₀ Z OF BF PF YF S0 f 0 st) 2 :=
    Boruvka.lift fun st hst => CCLin.T_fin (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
      ⟨rfl, keep_upd_reg hst (by omega), by simp, Nat.zero_le _,
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  have hall := triple_seq t1 (triple_seq (jbuildLoop_T (p := p) (ω := ω) hL hI f)
    (triple_seq (jcallCC_T (p := p) (ω := ω) hL f) (jflag_T (p := p) (ω := ω) hL hI f)))
  exact triple_cost_mono hall (by ring_nf; omega)

/-- The main loop. -/
theorem jmainLoop_T (hL : JLay w₀ w n m Bc Z OF BF PF YF) (hI : JIn G R B P Y Z BF PF YF S0) :
    Triple w p ω (JKeep G R B P Y w₀ Z OF BF PF YF S0 0)
      (.loop (.bin .lt (.reg 30) (.reg 33)) (jouterBody n m Bc))
      (fun o st => o = .normal ∧ JKeep G R B P Y w₀ Z OF BF PF YF S0 m st)
      (m * (352 * n + 460 * m + 254) + 4) := by
  have W := hL.hWZ
  have hw1 : 1 < 2 ^ w := by omega
  exact Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := JKeep G R B P Y w₀ Z OF BF PF YF S0) (r := 30) (rb := 33) (N := m)
    (body := jouterBody n m Bc) (b := 352 * n + 460 * m + 250) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => jouterBody_T hL hI ⟨j, hj⟩)

end Bodies

/-! ### Main result -/

section Main

variable {w₀ w : ℕ} {p : Program} {ω : ℕ → Bool} {n m Bc Z OF BF PF YF : ℕ}
  {G : Multigraph (Fin n) (Fin m)} {R : ℕ → ℝ} {B P Y : Finset (Fin m)}

/-- The cost bound of the primitive. -/
def jCost (n m : ℕ) : ℕ := m * (352 * n + 460 * m + 300) + 60

/-- **The light-edge primitive.** From a state holding the edge array at `Z`, the weights at real
addresses `0, …, m − 1` and the flags of `B`, `P`, `Y` at `BF`, `PF`, `YF`, the program halts with
the flags of `lightB G (W R) B P Y` at `OF`; every word address `≥ 2^{w₀}` outside
`[OF, OF + m)` and all of real memory are unchanged. -/
theorem jtProg_triple (hL : JLay w₀ w n m Bc Z OF BF PF YF) (S0 : State)
    (hI : JIn G R B P Y Z BF PF YF S0) :
    Triple w p ω (· = S0) (jtProg n m Bc Z OF BF PF YF)
      (fun o st => o = .normal ∧ FlagsAt OF (jset G R B P Y) st.mem ∧
        (∀ x, 2 ^ w₀ ≤ x → (x < OF ∨ OF + m ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem)
      (jCost n m) := by
  classical
  have W := hL.hWZ; have WO := hL.hWO
  have cm : m < 2 ^ w := by omega
  have cZ : Z < 2 ^ w := by omega
  have cO : OF < 2 ^ w := by omega
  have cB : BF < 2 ^ w := by have := hL.hWB; omega
  have cP : PF < 2 ^ w := by have := hL.hWP; omega
  have cY : YF < 2 ^ w := by have := hL.hWY; omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := m) (by simp [Expr.eval, cm]))
      (CCLin.T_seq (CCLin.T_assign (v := Z) (by simp [Expr.eval, cZ]))
        (CCLin.T_seq (CCLin.T_assign (v := OF) (by simp [Expr.eval, cO]))
          (CCLin.T_seq (CCLin.T_assign (v := BF) (by simp [Expr.eval, cB]))
            (CCLin.T_seq (CCLin.T_assign (v := PF) (by simp [Expr.eval, cP]))
              (CCLin.T_seq (CCLin.T_assign (v := YF) (by simp [Expr.eval, cY]))
                (triple_conseq (jmainLoop_T (p := p) (ω := ω) (S0 := st) hL hI)
                  (fun x hx => ?_) (fun o x ⟨ho, hK⟩ => ⟨ho, fun j => ?_, hK.2.2.2.2.2.2.2.2.1⟩)
                  le_rfl)))))))) ?_
  · subst hx
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, Nat.zero_le _,
      ⟨fun y _ _ => rfl, rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · rw [hK.2.2.2.2.2.2.2.2.2 j j.2]; rfl
  · simp [Expr.size, jCost]; ring_nf; omega

/-- With `P = Y` the primitive computes the maximum spanning forest after contracting `B`. -/
lemma jset_self (Y : Finset (Fin m)) : jset G R B Y Y = KKTRec.msfOf G (W R) B Y := rfl

end Main

end

end ExactMinCut.Model.Programs.KKTMachine

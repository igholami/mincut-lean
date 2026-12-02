import Mathlib
import ExactMinCut.Model.Programs.LinPM.KomlosTree
import ExactMinCut.Model.Programs.LinPM.KomlosWP

/-!
# Komlós's scheme on the machine, part 1: depths, the power-of-two table and the query masks

Paper reference: §4 (linear-time tree path minima, [DRT1992, BuchsbaumEtAl2008]). The first
stages of the machine implementation of Komlós's scheme (`LinPM/Komlos.lean`,
`LinPM/KomlosTree.lean`) on a tree numbered with parents first (`IsTree n P0`, parent array at
`PA`), with `q` leaf-to-ancestor queries (lower ends at `QL`, upper ends at `QA`):

* `depProg` (`depProg_run`): the depths `dep P0 x` at `DA + x`; cost `≤ 32 n + 16`.
* `lgProg` (`lgProg_run`): the table `LG + 2^k ↦ k` for `k ≤ D`, used to turn an isolated lowest
  bit into its position; cost `≤ 21 (D + 1) + 9`.
* `zProg` (`zProg_run`): the mask array `MA + x` cleared; cost `≤ 12 n + 6`.
* `ownProg` (`ownProg_run`): `MA + y` becomes the mask of the depths of the proper queries
  starting at `y` (`own`); cost `≤ 50 q + 6`.
* `upProg` (`upProg_run`): bottom-up (`x = n−1, …, 1`), `MA + P0 x |= MA + x` without the bit
  `depth (P0 x)`; by `A_rec` the result is **`MA + y = msk (A y)`** for every `y < n`
  (the bit masks of Komlós's query-depth sets); cost `≤ 47 n + 12`.

**Word size.** The masks have `D + 1` bits (`D` bounds the depths), so the layout (`KL`) asks
`LG + 2^(D+1) < 2^w`; all addresses are below `2^w`.

Registers: `1 = n`, `2 = PA`, `3 = DA`, `4 = MA`, `5 = LG`, `7 = q`, `8 = QL`, `9 = QA`,
`12 = D + 1`; the stages write only registers `≥ 20`.
-/

namespace ExactMinCut.Model.Programs.LinPM

open ExactMinCut.Model ExactMinCut.Model.Programs.LinLCA Finset

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-! ### Counting loops with a variable cost per iteration -/

/-- **Counting loop** `while j < N: body`, register `20 = j`, register `R = N`, iteration `j`
costing `≤ b j`. -/
theorem for_run {J : ℕ → State → Prop} {N R : ℕ} {body : Stmt} {b : ℕ → ℕ} (hw1 : 1 < 2 ^ w)
    (hJ : ∀ j st, J j st → st.regs 20 = j ∧ st.regs R = N)
    (hbody : ∀ j < N, ∀ st, J j st → ∃ st' c, Run w p ω body st st' c ∧ J (j + 1) st' ∧ c ≤ b j) :
    ∀ st, J 0 st → ∃ st' c, Run w p ω (.loop (.bin .lt (.reg 20) (.reg R)) body) st st' c ∧
      J N st' ∧ c ≤ ∑ j ∈ range N, (b j + 4) + 4 := by
  intro st0 h0
  have key := loop_pot (w := w) (p := p) (ω := ω)
    (I := fun st => ∃ j ≤ N, J j st) (Φ := fun st => ∑ i ∈ Ico (st.regs 20) N, (b i + 4))
    (e := .bin .lt (.reg 20) (.reg R)) (body := body) (fun st ⟨j, hjN, hJj⟩ => by
      obtain ⟨h20, hR⟩ := hJ j st hJj
      have hv1 : (if j < N then 1 else 0) < 2 ^ w := by split_ifs <;> omega
      refine ⟨if j < N then 1 else 0, by simp [Expr.eval, BinOp.eval, h20, hR, hv1], ?_⟩
      intro hv
      have hjN' : j < N := by by_contra h; simp [h] at hv
      obtain ⟨st', c, hr, hJ', hc⟩ := hbody j hjN' st hJj
      refine ⟨st', c, hr, ⟨j + 1, hjN', hJ'⟩, ?_⟩
      rw [(hJ _ _ hJ').1, h20, sum_eq_sum_Ico_succ_bot hjN']
      simp only [Expr.size]
      omega) st0 ⟨0, Nat.zero_le _, h0⟩
  obtain ⟨st', c, hr, ⟨j, hjN, hJj⟩, he, hc⟩ := key
  obtain ⟨h20, hR⟩ := hJ j st' hJj
  have hjeq : j = N := by
    by_contra hne
    have : j < N := lt_of_le_of_ne hjN hne
    simp [Expr.eval, BinOp.eval, h20, hR, hw1, this] at he
  subst hjeq
  refine ⟨st', c, hr, hJj, ?_⟩
  rw [(hJ 0 st0 h0).1, ← range_eq_Ico] at hc
  simpa [Expr.size] using hc

/-- The uniform special case. -/
theorem for_run_const {J : ℕ → State → Prop} {N R : ℕ} {body : Stmt} {B : ℕ} (hw1 : 1 < 2 ^ w)
    (hJ : ∀ j st, J j st → st.regs 20 = j ∧ st.regs R = N)
    (hbody : ∀ j < N, ∀ st, J j st → ∃ st' c, Run w p ω body st st' c ∧ J (j + 1) st' ∧ c ≤ B) :
    ∀ st, J 0 st → ∃ st' c, Run w p ω (.loop (.bin .lt (.reg 20) (.reg R)) body) st st' c ∧
      J N st' ∧ c ≤ N * (B + 4) + 4 := by
  intro st h0
  obtain ⟨st', c, hr, hJ', hc⟩ := for_run (b := fun _ => B) hw1 hJ hbody st h0
  exact ⟨st', c, hr, hJ', by simpa using hc⟩

/-! ### Layout -/

/-- The memory layout and word-size conditions. Word memory: the inputs (parents at `PA`,
queries at `QL`, `QA`) below `DA`; then the depths `[DA, DA + n)`, the masks `[MA, MA + n)` and
the table `[LG, LG + 2^D]`. Real memory: the weights `[WA, WA + n)`, the answer rows
`[AN, AN + n (D + 1))`, the outputs `[OUT, OUT + q)`. -/
structure KL (w n D q PA DA MA LG QL QA WA AN OUT : ℕ) : Prop where
  hn : 0 < n
  hPA : PA + n ≤ DA
  hQL : QL + q ≤ DA
  hQA : QA + q ≤ DA
  hDA : DA + n ≤ MA
  hMA : MA + n ≤ LG
  hLG : LG + 2 ^ (D + 1) < 2 ^ w
  hWA : WA + n ≤ AN
  hAN : AN + n * (D + 1) ≤ OUT
  hOUT : OUT + q < 2 ^ w

namespace KL

variable {n D q PA DA MA LG QL QA WA AN OUT : ℕ}

lemma hw1 (h : KL w n D q PA DA MA LG QL QA WA AN OUT) : 1 < 2 ^ w := by
  have := h.hLG; have : 1 < 2 ^ (D + 1) := Nat.one_lt_two_pow (by omega); omega

lemma hw0 (h : KL w n D q PA DA MA LG QL QA WA AN OUT) : 0 < w := by
  have := h.hw1; rcases Nat.eq_zero_or_pos w with rfl | h; · simp at this
  · exact h

lemma hD (h : KL w n D q PA DA MA LG QL QA WA AN OUT) : D + 1 < 2 ^ (D + 1) :=
  Nat.lt_two_pow_self

lemma hLGw (h : KL w n D q PA DA MA LG QL QA WA AN OUT) : LG < 2 ^ w :=
  lt_of_le_of_lt (Nat.le_add_right _ _) h.hLG

lemma pow_le (h : KL w n D q PA DA MA LG QL QA WA AN OUT) {k : ℕ} (hk : k ≤ D + 1) :
    2 ^ k ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by norm_num) hk

end KL

/-! ### Closed forms of memory -/

/-- The array `[B, B + j)` overwritten with `f`. -/
def arr (B j : ℕ) (f : ℕ → ℕ) (M : ℕ → ℕ) (a : ℕ) : ℕ := if B ≤ a ∧ a < B + j then f (a - B) else M a

lemma arr_in {B j : ℕ} {f M : ℕ → ℕ} {x : ℕ} (hx : x < j) : arr B j f M (B + x) = f x := by
  unfold arr; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

lemma arr_out {B j : ℕ} {f M : ℕ → ℕ} {a : ℕ} (ha : a < B ∨ B + j ≤ a) : arr B j f M a = M a := by
  unfold arr; rw [ite_eq_right (by omega)]

lemma arr_succ (B j : ℕ) (f M : ℕ → ℕ) :
    Function.update (arr B j f M) (B + j) (f j) = arr B (j + 1) f M := by
  funext a
  unfold arr
  by_cases ha : a = B + j
  · subst ha; rw [Function.update_self, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [Function.update_of_ne ha]
    by_cases hin : B ≤ a ∧ a < B + j
    · rw [ite_eq_left hin, ite_eq_left (by omega)]
    · rw [ite_eq_right hin, ite_eq_right (by omega)]

lemma arr_congr {B j : ℕ} {f g M : ℕ → ℕ} (h : ∀ x < j, f x = g x) : arr B j f M = arr B j g M := by
  funext a; unfold arr; split_ifs with h1
  · exact h _ (by omega)
  · rfl

lemma arr_upd (B j : ℕ) (f M : ℕ → ℕ) {y : ℕ} (hy : y < j) (v : ℕ) :
    Function.update (arr B j f M) (B + y) v = arr B j (Function.update f y v) M := by
  funext a
  unfold arr
  by_cases ha : a = B + y
  · subst ha; rw [Function.update_self, ite_eq_left (by omega), Nat.add_sub_cancel_left,
      Function.update_self]
  · rw [Function.update_of_ne ha]
    split_ifs with hin
    · rw [Function.update_of_ne (by omega)]
    · rfl

/-! ### Parameter registers -/

/-- The parameter registers. -/
structure PR (G : ℕ → ℕ) (n D q PA DA MA LG QL QA WA AN OUT : ℕ) : Prop where
  r1 : G 1 = n
  r2 : G 2 = PA
  r3 : G 3 = DA
  r4 : G 4 = MA
  r5 : G 5 = LG
  r7 : G 7 = q
  r8 : G 8 = QL
  r9 : G 9 = QA
  r10 : G 10 = WA
  r11 : G 11 = AN
  r12 : G 12 = D + 1
  r13 : G 13 = OUT

/-- The state facts kept by the word stages: parameter registers and real memory. -/
structure KPar (G : ℕ → ℕ) (R0 : ℕ → ℝ) (st : State) : Prop where
  regs : ∀ r < 20, st.regs r = G r
  rmem : st.rmem = R0

lemma par_upd {G : ℕ → ℕ} {R0 : ℕ → ℝ} {st : State} (h : KPar G R0 st) {r : ℕ} (hr : 20 ≤ r)
    (v : ℕ) : KPar G R0 { st with regs := Function.update st.regs r v } :=
  ⟨fun r' hr' => by simp only []; rw [Function.update_of_ne (by omega)]; exact h.1 r' hr', h.2⟩

lemma par_mem {G : ℕ → ℕ} {R0 : ℕ → ℝ} {st : State} (h : KPar G R0 st) (M : ℕ → ℕ) (t : ℕ) :
    KPar G R0 { st with mem := M, touched := t } := ⟨h.1, h.2⟩

section Stages

variable {n D q PA DA MA LG QL QA WA AN OUT : ℕ} {P0 : ℕ → ℕ} {G : ℕ → ℕ}

variable (hL : KL w n D q PA DA MA LG QL QA WA AN OUT) (hG : PR G n D q PA DA MA LG QL QA WA AN OUT)
  (hT : IsTree n P0) (hDep : ∀ x < n, dep P0 x ≤ D)

include hT in
lemma P0_lt {x : ℕ} (hx : x < n) : P0 x < n := by
  rcases Nat.eq_zero_or_pos x with rfl | h0
  · rw [hT.root]; exact hT.pos
  · have := hT.lt x hx h0; omega

/-! ### Stage 0: depths -/

/-- `DA + j + 1 ↦ mem[DA + mem[PA + j + 1]] + 1`. -/
def depBody : Stmt :=
  .seq (.store (.bin .add (.bin .add (.reg 3) (.reg 20)) (.const 1))
      (.bin .add (.load (.bin .add (.reg 3) (.load (.bin .add (.bin .add (.reg 2) (.reg 20))
        (.const 1))))) (.const 1)))
    (.assign 20 (.bin .add (.reg 20) (.const 1)))

def depLoop : Stmt := .loop (.bin .lt (.reg 20) (.reg 29)) depBody

def depPre : Stmt :=
  .seq (.store (.reg 3) (.const 0))
    (.seq (.assign 20 (.const 0)) (.assign 29 (.bin .sub (.reg 1) (.const 1))))

/-- **The depths.** -/
def depProg : Stmt := .seq depPre depLoop

/-- Depth-pass invariant. -/
structure JD (n DA : ℕ) (P0 : ℕ → ℕ) (G : ℕ → ℕ) (M0 : ℕ → ℕ) (R0 : ℕ → ℝ) (j : ℕ) (st : State) :
    Prop where
  r20 : st.regs 20 = j
  r29 : st.regs 29 = n - 1
  hj : j ≤ n - 1
  par : KPar G R0 st
  mem : st.mem = arr DA (j + 1) (dep P0) M0

include hL hG hT hDep in
theorem depProg_run {M0 : ℕ → ℕ} {R0 : ℕ → ℝ} (hP : ∀ x < n, M0 (PA + x) = P0 x) {st : State}
    (hpar : KPar G R0 st) (hm : st.mem = M0) :
    ∃ st' c, Run w p ω depProg st st' c ∧ KPar G R0 st' ∧ st'.mem = arr DA n (dep P0) M0 ∧
      c ≤ 32 * n + 16 := by
  have hn := hL.hn; have := hL.hPA; have := hL.hDA; have := hL.hMA; have hLG := hL.hLGw
  have hw1 := hL.hw1
  have g : ∀ r < 20, st.regs r = G r := hpar.1
  obtain ⟨st1, c1, r1, h1, hc1⟩ := wpx_run (w := w) (p := p) (ω := ω) depPre
    (JD n DA P0 G M0 R0 0) st (by
    simp only [depPre, wpx, ok_reg, ok_const, ok_bin, dn_reg, dn_const, dn_bin, BinOp.eval,
      g 3 (by norm_num), g 1 (by norm_num), hG.r3, hG.r1]
    and_intros
    all_goals first | trivial | omega | skip
    refine ⟨by simp, by simp [Function.update_apply, g 1 (by norm_num), hG.r1], by omega,
      par_upd (par_upd (par_mem hpar _ _) (by norm_num) _) (by norm_num) _, ?_⟩
    simp only []
    rw [hm]
    funext a
    unfold arr
    by_cases ha : a = DA
    · subst ha; rw [Function.update_self, ite_eq_left (by omega), Nat.sub_self,
        dep_zero P0 hT.root]
    · rw [Function.update_of_ne ha, ite_eq_right (by omega)])
  have hbody : ∀ j < n - 1, ∀ st, JD n DA P0 G M0 R0 j st →
      ∃ st' c, Run w p ω depBody st st' c ∧ JD n DA P0 G M0 R0 (j + 1) st' ∧ c ≤ 28 := by
    rintro j hj st ⟨h20, h29, -, hpar, hm⟩
    have g : ∀ r < 20, st.regs r = G r := hpar.1
    have hx : j + 1 < n := by omega
    have hpx : P0 (j + 1) < j + 1 := hT.lt _ hx (by omega)
    have mP : st.mem (PA + j + 1) = P0 (j + 1) := by
      rw [hm, arr_out (by omega), hP _ hx]
    have mD : st.mem (DA + P0 (j + 1)) = dep P0 (P0 (j + 1)) := by
      rw [hm, arr_in (by omega)]
    have hdx : dep P0 (P0 (j + 1)) + 1 = dep P0 (j + 1) := (dep_succ hT hx (by omega)).symm
    have hdD := hDep (j + 1) hx
    have hDw : D + 1 < 2 ^ (D + 1) := hL.hD
    obtain ⟨st', c, r, h, hc⟩ := wpx_run (w := w) (p := p) (ω := ω) depBody
      (JD n DA P0 G M0 R0 (j + 1)) st (by
      simp only [depBody, wpx, ok_reg, ok_const, ok_bin, ok_load, dn_reg, dn_const, dn_bin,
        dn_load, BinOp.eval, g 2 (by norm_num), g 3 (by norm_num), hG.r2, hG.r3, h20, mP, mD,
        hdx]
      and_intros
      all_goals first | trivial | omega | skip
      refine ⟨by simp, by simp [h29], by omega, par_upd (par_mem hpar _ _) (by norm_num) _, ?_⟩
      simp only []
      rw [hm, add_assoc, arr_succ])
    exact ⟨st', c, r, h, hc.trans (by simp [scx, depBody, Expr.size])⟩
  obtain ⟨st2, c2, r2, h2, hc2⟩ := for_run_const (J := JD n DA P0 G M0 R0) (R := 29) hw1
    (fun j st h => ⟨h.1, h.2⟩) hbody st1 h1
  refine ⟨st2, _, r1.seq (r2 : Run w p ω depLoop st1 st2 c2), h2.par, ?_, ?_⟩
  · rw [h2.mem, show n - 1 + 1 = n by omega]
  · have : c1 ≤ 14 := hc1.trans (by simp [scx, depPre, Expr.size])
    have : (n - 1) * (28 + 4) ≤ 32 * n := by
      have := Nat.sub_le n 1; nlinarith
    omega

/-! ### Stage 1: the table of powers of two -/

/-- `LG + r23 ↦ j`, `r23 := 2 r23`. -/
def lgBody : Stmt :=
  .seq (.store (.bin .add (.reg 5) (.reg 23)) (.reg 20))
    (.seq (.assign 23 (.bin .add (.reg 23) (.reg 23)))
      (.assign 20 (.bin .add (.reg 20) (.const 1))))

def lgLoop : Stmt := .loop (.bin .lt (.reg 20) (.reg 12)) lgBody

def lgPre : Stmt := .seq (.assign 20 (.const 0)) (.assign 23 (.const 1))

/-- **The table** `LG + 2^k ↦ k`, `k ≤ D`. -/
def lgProg : Stmt := .seq lgPre lgLoop

/-- The table after `j` entries. -/
def lgM (LG j : ℕ) (M : ℕ → ℕ) (a : ℕ) : ℕ :=
  if LG ≤ a ∧ a - LG ∈ (range j).image (2 ^ ·) then Nat.log 2 (a - LG) else M a

lemma lgM_pow {LG j k : ℕ} {M : ℕ → ℕ} (hk : k < j) : lgM LG j M (LG + 2 ^ k) = k := by
  unfold lgM
  rw [ite_eq_left ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact mem_image.2 ⟨k, mem_range.2 hk,
    rfl⟩⟩, Nat.add_sub_cancel_left, Nat.log_pow (by norm_num)]

lemma lgM_out {LG j a : ℕ} {M : ℕ → ℕ} (ha : a < LG) : lgM LG j M a = M a := by
  unfold lgM; rw [ite_eq_right (by omega)]

lemma lgM_succ (LG j : ℕ) (M : ℕ → ℕ) :
    Function.update (lgM LG j M) (LG + 2 ^ j) j = lgM LG (j + 1) M := by
  funext a
  by_cases ha : a = LG + 2 ^ j
  · subst ha; rw [Function.update_self, lgM_pow (Nat.lt_succ_self j)]
  · rw [Function.update_of_ne ha]
    unfold lgM
    have hiff : (LG ≤ a ∧ a - LG ∈ (range j).image (2 ^ ·)) ↔
        (LG ≤ a ∧ a - LG ∈ (range (j + 1)).image (2 ^ ·)) := by
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨h1, k, hk, hk'⟩; exact ⟨h1, k, by omega, hk'⟩
      · rintro ⟨h1, k, hk, hk'⟩
        refine ⟨h1, k, ?_, hk'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
        · exact h
        · exact absurd (by omega) ha
    by_cases h : LG ≤ a ∧ a - LG ∈ (range j).image (2 ^ ·)
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]

/-- Table-pass invariant. -/
structure JL (LG D : ℕ) (G : ℕ → ℕ) (M1 : ℕ → ℕ) (R0 : ℕ → ℝ) (j : ℕ) (st : State) : Prop where
  r20 : st.regs 20 = j
  r23 : st.regs 23 = 2 ^ j
  hj : j ≤ D + 1
  par : KPar G R0 st
  mem : st.mem = lgM LG j M1

include hL hG in
theorem lgProg_run {M1 : ℕ → ℕ} {R0 : ℕ → ℝ} {st : State} (hpar : KPar G R0 st)
    (hm : st.mem = M1) :
    ∃ st' c, Run w p ω lgProg st st' c ∧ KPar G R0 st' ∧ st'.mem = lgM LG (D + 1) M1 ∧
      c ≤ 21 * (D + 1) + 9 := by
  have hLG := hL.hLG; have hw1 := hL.hw1
  obtain ⟨st1, c1, r1, h1, hc1⟩ := wpx_run (w := w) (p := p) (ω := ω) lgPre
    (JL LG D G M1 R0 0) st (by
    simp only [lgPre, wpx, ok_const, dn_const]
    and_intros
    all_goals first | trivial | omega | skip
    refine ⟨by simp, by simp, by omega,
      par_upd (par_upd hpar (by norm_num) _) (by norm_num) _, ?_⟩
    simp only []
    rw [hm]; funext a; unfold lgM; simp)
  have hbody : ∀ j < D + 1, ∀ st, JL LG D G M1 R0 j st →
      ∃ st' c, Run w p ω lgBody st st' c ∧ JL LG D G M1 R0 (j + 1) st' ∧ c ≤ 17 := by
    rintro j hj st ⟨h20, h23, -, hpar, hm⟩
    have g : ∀ r < 20, st.regs r = G r := hpar.1
    have hp1 : 2 ^ (j + 1) ≤ 2 ^ (D + 1) := hL.pow_le (by omega)
    have hp : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
    have hpj : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hjD : j + 1 < 2 ^ (D + 1) := by have := hL.hD; omega
    obtain ⟨st', c, r, h, hc⟩ := wpx_run (w := w) (p := p) (ω := ω) lgBody
      (JL LG D G M1 R0 (j + 1)) st (by
      simp only [lgBody, wpx, ok_reg, ok_const, ok_bin, dn_reg, dn_const, dn_bin, BinOp.eval,
        g 5 (by norm_num), hG.r5, h20, h23]
      and_intros
      all_goals first | trivial | omega | skip
      refine ⟨by simp, by simp [hp], by omega,
        par_upd (par_upd (par_mem hpar _ _) (by norm_num) _) (by norm_num) _, ?_⟩
      simp only []
      rw [hm, lgM_succ])
    exact ⟨st', c, r, h, hc.trans (by simp [scx, lgBody, Expr.size])⟩
  obtain ⟨st2, c2, r2, h2, hc2⟩ := for_run_const (J := JL LG D G M1 R0) (R := 12) hw1
    (fun j st h => ⟨h.1, by rw [h.par.1 12 (by norm_num), hG.r12]⟩) hbody st1 h1
  refine ⟨st2, _, r1.seq (r2 : Run w p ω lgLoop st1 st2 c2), h2.par, h2.mem, ?_⟩
  have : c1 ≤ 5 := hc1.trans (by simp [scx, lgPre, Expr.size])
  have : (D + 1) * (17 + 4) = 21 * (D + 1) := by ring
  omega

/-! ### Stage 2: clearing the masks -/

def zBody : Stmt :=
  .seq (.store (.bin .add (.reg 4) (.reg 20)) (.const 0)) (.assign 20 (.bin .add (.reg 20) (.const 1)))

def zLoop : Stmt := .loop (.bin .lt (.reg 20) (.reg 1)) zBody

/-- **Clearing** `MA + x`, `x < n`. -/
def zProg : Stmt := .seq (.assign 20 (.const 0)) zLoop

/-- Clearing invariant. -/
structure JZ (n MA : ℕ) (G : ℕ → ℕ) (M2 : ℕ → ℕ) (R0 : ℕ → ℝ) (j : ℕ) (st : State) : Prop where
  r20 : st.regs 20 = j
  hj : j ≤ n
  par : KPar G R0 st
  mem : st.mem = arr MA j (fun _ => 0) M2

include hL hG in
theorem zProg_run {M2 : ℕ → ℕ} {R0 : ℕ → ℝ} {st : State} (hpar : KPar G R0 st)
    (hm : st.mem = M2) :
    ∃ st' c, Run w p ω zProg st st' c ∧ KPar G R0 st' ∧ st'.mem = arr MA n (fun _ => 0) M2 ∧
      c ≤ 12 * n + 6 := by
  have := hL.hMA; have hLG := hL.hLGw; have hw1 := hL.hw1
  obtain ⟨st1, c1, r1, h1, hc1⟩ := wpx_run (w := w) (p := p) (ω := ω)
    (.assign 20 (.const 0)) (JZ n MA G M2 R0 0) st (by
    simp only [wpx, ok_const, dn_const]
    refine ⟨by omega, by simp, by omega, par_upd hpar (by norm_num) _, ?_⟩
    simp only []
    rw [hm]; funext a; unfold arr; rw [ite_eq_right (by omega)])
  have hbody : ∀ j < n, ∀ st, JZ n MA G M2 R0 j st →
      ∃ st' c, Run w p ω zBody st st' c ∧ JZ n MA G M2 R0 (j + 1) st' ∧ c ≤ 8 := by
    rintro j hj st ⟨h20, -, hpar, hm⟩
    have g : ∀ r < 20, st.regs r = G r := hpar.1
    obtain ⟨st', c, r, h, hc⟩ := wpx_run (w := w) (p := p) (ω := ω) zBody
      (JZ n MA G M2 R0 (j + 1)) st (by
      simp only [zBody, wpx, ok_reg, ok_const, ok_bin, dn_reg, dn_const, dn_bin, BinOp.eval,
        g 4 (by norm_num), hG.r4, h20]
      and_intros
      all_goals first | trivial | omega | skip
      refine ⟨by simp, by omega, par_upd (par_mem hpar _ _) (by norm_num) _, ?_⟩
      simp only []
      rw [hm, arr_succ])
    exact ⟨st', c, r, h, hc.trans (by simp [scx, zBody, Expr.size])⟩
  obtain ⟨st2, c2, r2, h2, hc2⟩ := for_run_const (J := JZ n MA G M2 R0) (R := 1) hw1
    (fun j st h => ⟨h.1, by rw [h.par.1 1 (by norm_num), hG.r1]⟩) hbody st1 h1
  refine ⟨st2, _, r1.seq (r2 : Run w p ω zLoop st1 st2 c2), h2.par, h2.mem, ?_⟩
  have : c1 ≤ 2 := hc1.trans (by simp [scx, Expr.size])
  omega

end Stages

end

end ExactMinCut.Model.Programs.LinPM

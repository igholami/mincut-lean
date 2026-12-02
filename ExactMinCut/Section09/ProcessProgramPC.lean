import Mathlib
import ExactMinCut.Model.Programs.UFPathCompressMachine
import ExactMinCut.Model.Programs.UFPCAgree
import ExactMinCut.Section09.ProcessPC
import ExactMinCut.Section09.ProcessProgramUF

/-!
# The slot process on the machine with compressed union–find partitions

Paper reference: §8.2–§8.3 and §9.2 (the slot process), as `Section09/ProcessProgramUF.lean`, with
the union-by-size partitions replaced by the union-by-rank / path-compression forests of
`Model/Programs/UFPathCompressMachine.lean` (pure model `Section09/ProcessPC.lean`).

**Layout.** Edge array, tree flags at `T`, accepted flags at `A` (as before); partition `i < K` is
the interleaved forest at `P + i·2n` (parent of `z` at `P + i·2n + 2z`, rank at `+1`).
Registers: `0 = n`, `1 = m`, `10 = P`, `11 = K`, `12 = A`, `13 = T`, `14` the event's edge,
`17` the partition index, `18` the scan flag, `24`, `25` the ends of the edge.

**Programs.**
* `punion`: the `union u v` operation of the structure in partition `reg 17`;
* `treePC` (initial-tree edge): `union` in every partition;
* `occPC` (occurrence): `union` in partitions `0, 1, …` until one links, then the accepted flag.

## Main results

* `unionProg_triple'`: `unionProg` with the two roots exposed in registers `9` and `5`.
* `punion_triple`, `punion_effect`: one partition; exact effect on its block, the other blocks
  unchanged below `n` (`blk_frame`), cost that of the pure operation (`UFPCAgree`).
* `treePC_triple`, `occPC_triple`: one event turns an encoding of `(S, F)` into one of
  `(step G K S ev, fstep F ev)` at cost `≤ 42·evCost F ev + 165K + 40`.
* `runProgPC_triple`: an event list, cost `42·costFs + q(165K + 66) + 8`.
* `initPC_triple`, `encPC_init`: cleared flags and singleton forests.
* `ProcessProgramPCMain.procPC_run`: the whole slot process (`slotsProg; setL; genProg; initPC;
  runProgPC`) on one bit stream: the memory encodes `stOf G K S hs` with forests representing its
  connectivity (`Rep`, so roots in memory agree iff `joinedAt`), at cost
  `≤ 190·nb + |events|·evCostPC n K + procConstPC n m K L`, where
  `evCostPC n K = 84K(G n + 1) + 165K + 100` (amortised: `ProcessPC.runFs_cost`).
* `procPC_law`: the same output law as `procUF_law`.
* `procPC_cost`: expected cost `190·E[bits] + evCostPC·∑_{k<L}(trLen_k + mean_k) + procConstPC`,
  i.e. `O(K log* n)` per expected event instead of `O(K log n)` (`procUF_cost`).
-/

namespace ExactMinCut.Section09.ProcessProgramPC

open ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph ExactMinCut.Section08
  ExactMinCut.Section08.StepProgram ExactMinCut.Section08.RunProgram Finset
open ExactMinCut.Section09.ProcessPC
open ExactMinCut.Model.Programs.UFPC (PF RF pAddr rAddr findProg linkProg unionProg Agree
  X_of' X_assign' X_store' X_condT' X_condF' X_nop' OpPost)

noncomputable section

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-! ### `unionProg` with the roots exposed -/

section UnionRoots

variable {n B : ℕ} {D : ℕ → Finset ℕ}

theorem unionProg_triple' {st0 : State} {x y : ℕ}
    (I : UFPC.Inv n (PF st0.mem B) (RF st0.mem B) D)
    (hx : x < n) (hy : y < n) (h2 : st0.regs 2 = B) (h4 : st0.regs 4 = x) (h8 : st0.regs 8 = y)
    (hW : B + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = st0) unionProg
      (fun o st => o = .normal ∧
        (∀ q, q ≠ 4 → q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 9 → st.regs q = st0.regs q) ∧
        st.regs 9 = UFPC.rt n (PF st0.mem B) x ∧ st.regs 5 = UFPC.rt n (PF st0.mem B) y ∧
        (∀ c < B, st.mem c = st0.mem c) ∧
        PF st.mem B = (UFPC.step n (PF st0.mem B, RF st0.mem B) (.union x y)).1 ∧
        RF st.mem B = (UFPC.step n (PF st0.mem B, RF st0.mem B) (.union x y)).2)
      (42 * UFPC.opCost n (PF st0.mem B, RF st0.mem B) (.union x y) + 130) := by
  obtain ⟨P, hP⟩ : ∃ P, PF st0.mem B = P := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, RF st0.mem B = R := ⟨_, rfl⟩
  have V := I.toValid
  rw [hP, hR] at V
  have I1 := UFPC.inv_find I hx
  rw [hP, hR] at I1
  have V1 := I1.toValid
  have I2 := UFPC.inv_find I1 hy
  have V2 := I2.toValid
  have f1 := UFPC.findProg_triple (p := p) (ω := ω) I hx h2 h4 hW
  rw [hP, hR] at f1
  simp only [hP, hR, UFPC.opCost]
  refine triple_cost_mono (triple_seq
    (B₂ := 2 + 2 + (42 * (UFPC.path n (UFPC.comp n P x) y).length + 24) + 66 + 3) f1
    (X_of' fun st1 ⟨hk1, h51, hlo1, hR1, hP1⟩ => ?_)) (by omega)
  have e9 : (Expr.reg 5).eval w st1 = some (UFPC.rt n P x) := by simp [Expr.eval, h51]
  obtain ⟨s2, hs2⟩ : ∃ s : State,
      s = { st1 with regs := Function.update st1.regs 9 (UFPC.rt n P x) } := ⟨_, rfl⟩
  have e4 : (Expr.reg 8).eval w s2 = some y := by
    rw [hs2]; simp [Expr.eval, hk1 8 (by decide) (by decide) (by decide), h8]
  obtain ⟨s3, hs3⟩ : ∃ s : State, s = { s2 with regs := Function.update s2.regs 4 y } := ⟨_, rfl⟩
  have t9 := X_assign' (p := p) (ω := ω) (r := 9) e9
  rw [← hs2] at t9
  have t4 := X_assign' (p := p) (ω := ω) (r := 4) e4
  rw [← hs3] at t4
  have hreg3 : ∀ q, q ≠ 4 → q ≠ 9 → s3.regs q = st1.regs q := by
    intro q h4' h9'; rw [hs3, hs2]; simp [Function.update_of_ne h4', Function.update_of_ne h9']
  have hm3 : s3.mem = st1.mem := by rw [hs3, hs2]
  have h23 : s3.regs 2 = B := by
    rw [hreg3 2 (by decide) (by decide), hk1 2 (by decide) (by decide) (by decide), h2]
  have h43 : s3.regs 4 = y := by rw [hs3]; simp
  have h93 : s3.regs 9 = UFPC.rt n P x := by rw [hs3, hs2]; simp
  have I3 : UFPC.Inv n (PF s3.mem B) (RF s3.mem B) D := by rw [hm3, hP1, hR1]; exact I1
  have f2 := UFPC.findProg_triple (p := p) (ω := ω) I3 hy h23 h43 hW
  rw [hm3, hP1, hR1] at f2
  refine triple_cost_mono (triple_seq t9 (triple_seq t4 (triple_seq (B₂ := 66) f2
    (X_of' fun st4 ⟨hk4, h54, hlo4, hR4, hP4⟩ => ?_)))) (by simp [Expr.size]; omega)
  rw [UFPC.rt_comp V hx y hy] at h54
  have h94 : st4.regs 9 = UFPC.rt n P x := by
    rw [hk4 9 (by decide) (by decide) (by decide), h93]
  have hab_iff : (Expr.bin .eq (.reg 9) (.reg 5)).eval w st4 =
      some (if UFPC.rt n P x = UFPC.rt n P y then 1 else 0) := by
    have b1 : (1 : ℕ) < 2 ^ w := by omega
    have b0 : (0 : ℕ) < 2 ^ w := by omega
    by_cases h : UFPC.rt n P x = UFPC.rt n P y <;> simp [Expr.eval, BinOp.eval, h94, h54, h, b1, b0]
  have hfr : ∀ q, q ≠ 4 → q ≠ 5 → q ≠ 6 → q ≠ 7 → q ≠ 9 → st4.regs q = st0.regs q := by
    intro q a4 a5 a6 a7 a9
    rw [hk4 q a5 a6 a7, hreg3 q a4 a9, hk1 q a5 a6 a7]
  have hlo : ∀ c < B, st4.mem c = st0.mem c := by
    intro c hc; rw [hlo4 c hc, hlo1 c hc]
  by_cases hab : UFPC.rt n P x = UFPC.rt n P y
  · simp only [hab, ↓reduceIte] at hab_iff
    refine triple_cost_mono (triple_conseq (X_condT' hab_iff one_ne_zero X_nop') (fun _ h => h) ?_
      le_rfl) (by simp [Expr.size])
    rintro o st ⟨ho, rfl⟩
    refine ⟨ho, hfr, h94, h54, hlo, ?_, ?_⟩
    · rw [hP4]; simp [UFPC.step, hab]
    · rw [hR4]; simp [UFPC.step, hab]
  · simp only [hab, ↓reduceIte] at hab_iff
    have hl := UFPC.linkProg_triple (p := p) (ω := ω) (st0 := st4) (by rw [hP4, hR4]; exact V2)
      (UFPC.rt_lt V hx) (UFPC.rt_lt V hy) (by rw [hfr 2 (by decide) (by decide) (by decide)
        (by decide) (by decide), h2]) h94 h54 hW
    refine triple_cost_mono (triple_conseq (X_condF' hab_iff hl) (fun _ h => h) ?_ le_rfl)
      (by simp [Expr.size])
    rintro o st ⟨ho, hreg, hlo', hPl, hRl⟩
    refine ⟨ho, fun q a4 a5 a6 a7 a9 => by rw [hreg, hfr q a4 a5 a6 a7 a9], by rw [hreg, h94],
      by rw [hreg, h54], fun c hc => by rw [hlo' c hc, hlo c hc], ?_, ?_⟩
    · rw [hPl, hP4, hR4]; simp [UFPC.step, hab]
    · rw [hRl, hP4, hR4]; simp [UFPC.step, hab]

end UnionRoots

/-! ### Blocks and their frame -/

/-- Base address of partition `i`. -/
def blk (P n i : ℕ) : ℕ := P + i * (n + n)

/-- The forests in memory agree, below `n`, with the pure forests `F`. -/
def MemF (n K P : ℕ) (F : Forests) (M : ℕ → ℕ) : Prop :=
  ∀ j < K, Agree n (PF M (blk P n j)) (F j).1 ∧ Agree n (RF M (blk P n j)) (F j).2

/-- A `union` changes a forest only below `n`. -/
lemma step_high {n : ℕ} {P R : ℕ → ℕ} (V : UFPC.Valid n P R) {u v : ℕ} (hu : u < n) (hv : v < n) :
    ∀ z, n ≤ z → (UFPC.step n (P, R) (.union u v)).1 z = P z ∧
      (UFPC.step n (P, R) (.union u v)).2 z = R z := by
  intro z hz
  have V1 := UFPC.valid_comp V hu
  have c1 : UFPC.comp n P u z = P z := by
    simp only [UFPC.comp]
    rw [ite_eq_right (fun h => by have := (UFPC.mem_path V u hu z h).1; omega)]
  have c2 : UFPC.comp n (UFPC.comp n P u) v z = P z := by
    simp only [UFPC.comp] at c1 ⊢
    rw [ite_eq_right (fun h => by have := (UFPC.mem_path V1 v hv z h).1; omega)]
    exact c1
  have ha := UFPC.rt_lt V hu
  have hb := UFPC.rt_lt V hv
  simp only [UFPC.step]
  split_ifs
  · exact ⟨c2, rfl⟩
  · unfold UFPC.link UFPC.link1
    have hra : UFPC.rt n P u ≠ z := by omega
    have hrb : UFPC.rt n P v ≠ z := by omega
    split_ifs <;> simp [Ne.symm hra, Ne.symm hrb, c2]

/-- **Frame of a block write.** If the memory changed only at block `i` and only below `n` there,
every other block reads the same forest below `n`. -/
lemma blk_frame {n K P i : ℕ} {M M' : ℕ → ℕ}
    (hlow : ∀ a < blk P n i, M' a = M a)
    (hhigh : ∀ z, n ≤ z → PF M' (blk P n i) z = PF M (blk P n i) z ∧
      RF M' (blk P n i) z = RF M (blk P n i) z) :
    ∀ j < K, j ≠ i → Agree n (PF M' (blk P n j)) (PF M (blk P n j)) ∧
      Agree n (RF M' (blk P n j)) (RF M (blk P n j)) := by
  intro j hj hji
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · have hb : blk P n j + (n + n) ≤ blk P n i := by
      simp only [blk]
      have := Nat.mul_le_mul_right (n + n) (show j + 1 ≤ i from hlt)
      rw [add_mul, one_mul] at this; omega
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · simp only [PF]; exact hlow _ (by omega)
    · simp only [RF]; exact hlow _ (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
    have ha : ∀ z, blk P n (i + 1 + d) + (z + z) =
        blk P n i + ((z + (1 + d) * n) + (z + (1 + d) * n)) := by
      intro z; simp only [blk]; ring
    have hn : ∀ z, n ≤ z + (1 + d) * n := fun z => by nlinarith
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have := (hhigh _ (hn z)).1
      simp only [PF] at this ⊢
      rw [ha z]; exact this
    · have := (hhigh _ (hn z)).2
      simp only [RF] at this ⊢
      rw [ha z]; exact this

/-! ### One partition -/

/-- Address of partition `reg 17`. -/
def baseE : Expr := .bin .add (.reg 10) (.bin .mul (.reg 17) (.bin .add (.reg 0) (.reg 0)))

/-- `union (reg 24) (reg 25)` in partition `reg 17`. -/
def punion : Stmt :=
  .seq (.assign 2 baseE) (.seq (.assign 4 (.reg 24)) (.seq (.assign 8 (.reg 25)) unionProg))

/-- Registers changed by `punion`. -/
def Scr (q : ℕ) : Prop := q = 2 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9

theorem punion_triple {n K P i u v : ℕ} {D : ℕ → Finset ℕ} {st0 : State}
    (I : UFPC.Inv n (PF st0.mem (blk P n i)) (RF st0.mem (blk P n i)) D)
    (hi : i < K) (hu : u < n) (hv : v < n) (h0 : st0.regs 0 = n) (h10 : st0.regs 10 = P)
    (h17 : st0.regs 17 = i) (h24 : st0.regs 24 = u) (h25 : st0.regs 25 = v)
    (hW : P + K * (n + n) + 2 * n + 2 < 2 ^ w) :
    Triple w p ω (· = st0) punion
      (fun o st => o = .normal ∧ (∀ q, ¬ Scr q → st.regs q = st0.regs q) ∧
        st.regs 9 = UFPC.rt n (PF st0.mem (blk P n i)) u ∧
        st.regs 5 = UFPC.rt n (PF st0.mem (blk P n i)) v ∧
        (∀ c < blk P n i, st.mem c = st0.mem c) ∧
        PF st.mem (blk P n i) =
          (UFPC.step n (PF st0.mem (blk P n i), RF st0.mem (blk P n i)) (.union u v)).1 ∧
        RF st.mem (blk P n i) =
          (UFPC.step n (PF st0.mem (blk P n i), RF st0.mem (blk P n i)) (.union u v)).2)
      (42 * UFPC.opCost n (PF st0.mem (blk P n i), RF st0.mem (blk P n i)) (.union u v) + 150) := by
  set B := blk P n i
  have hiK : i * (n + n) + (n + n) ≤ K * (n + n) := by
    have := Nat.mul_le_mul_right (n + n) (show i + 1 ≤ K from hi)
    rw [add_mul, one_mul] at this; exact this
  have hB : B + 2 * n + 2 < 2 ^ w := by simp only [B, blk]; omega
  have b1 : (1 : ℕ) < 2 ^ w := by omega
  have eb : baseE.eval w st0 = some B := by
    have e1 : n + n < 2 ^ w := by omega
    have e2 : i * (n + n) < 2 ^ w := by omega
    have e3 : P + i * (n + n) < 2 ^ w := by omega
    simp [baseE, Expr.eval, BinOp.eval, h0, h10, h17, e1, e2, e3, B, blk]
  obtain ⟨s1, hs1⟩ : ∃ s : State, s = { st0 with regs := Function.update st0.regs 2 B } := ⟨_, rfl⟩
  have t1 := X_assign' (p := p) (ω := ω) (r := 2) eb
  rw [← hs1] at t1
  have e2 : (Expr.reg 24).eval w s1 = some u := by rw [hs1]; simp [Expr.eval, h24]
  obtain ⟨s2, hs2⟩ : ∃ s : State, s = { s1 with regs := Function.update s1.regs 4 u } := ⟨_, rfl⟩
  have t2 := X_assign' (p := p) (ω := ω) (r := 4) e2
  rw [← hs2] at t2
  have e3 : (Expr.reg 25).eval w s2 = some v := by rw [hs2, hs1]; simp [Expr.eval, h25]
  obtain ⟨s3, hs3⟩ : ∃ s : State, s = { s2 with regs := Function.update s2.regs 8 v } := ⟨_, rfl⟩
  have t3 := X_assign' (p := p) (ω := ω) (r := 8) e3
  rw [← hs3] at t3
  have hm3 : s3.mem = st0.mem := by rw [hs3, hs2, hs1]
  have h23 : s3.regs 2 = B := by rw [hs3, hs2, hs1]; simp
  have h43 : s3.regs 4 = u := by rw [hs3, hs2]; simp
  have h83 : s3.regs 8 = v := by rw [hs3]; simp
  have hr3 : ∀ q, q ≠ 2 → q ≠ 4 → q ≠ 8 → s3.regs q = st0.regs q := by
    intro q a b c; rw [hs3, hs2, hs1]
    simp [Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c]
  have I3 : UFPC.Inv n (PF s3.mem B) (RF s3.mem B) D := by rw [hm3]; exact I
  have tu := unionProg_triple' (p := p) (ω := ω) I3 hu hv h23 h43 h83 hB
  rw [hm3] at tu
  refine triple_cost_mono (triple_seq t1 (triple_seq t2 (triple_seq t3
    (triple_conseq tu (fun _ h => h) ?_ le_rfl)))) (by simp [Expr.size, baseE]; omega)
  rintro o st ⟨ho, hk, h9, h5, hlo, hP, hR⟩
  refine ⟨ho, fun q hq => ?_, h9, h5, fun c hc => hlo c hc, hP, hR⟩
  simp only [Scr, not_or] at hq
  obtain ⟨a2, a4, a5, a6, a7, a8, a9⟩ := hq
  rw [hk q a4 a5 a6 a7 a9, hr3 q a2 a4 a8]

/-- **The pure effect of `punion`**: if the memory forests agree with `F` and `F` represents
`(S, ·)`, after `punion` on partition `i` they agree with `F` updated at `i` by `union u v`, and
the cost is that of the pure operation. -/
theorem punion_effect {n K P i u v : ℕ} {F : Forests} {M M' : ℕ → ℕ}
    (hF : MemF n K P F M) (hI : ∃ D, UFPC.Inv n (F i).1 (F i).2 D) (hi : i < K) (hu : u < n)
    (hv : v < n) (hlow : ∀ c < blk P n i, M' c = M c)
    (hP : PF M' (blk P n i) = (UFPC.step n (PF M (blk P n i), RF M (blk P n i)) (.union u v)).1)
    (hR : RF M' (blk P n i) = (UFPC.step n (PF M (blk P n i), RF M (blk P n i)) (.union u v)).2) :
    MemF n K P (Function.update F i (UFPC.step n (F i) (.union u v))) M' ∧
      UFPC.opCost n (PF M (blk P n i), RF M (blk P n i)) (.union u v) =
        UFPC.opCost n (F i) (.union u v) := by
  obtain ⟨D, I⟩ := hI
  obtain ⟨a1, a2⟩ := hF i hi
  have VM : UFPC.Valid n (PF M (blk P n i)) (RF M (blk P n i)) :=
    UFPC.valid_agree I.toValid a1.symm a2.symm
  have hhigh : ∀ z, n ≤ z → PF M' (blk P n i) z = PF M (blk P n i) z ∧
      RF M' (blk P n i) z = RF M (blk P n i) z := by
    intro z hz
    rw [hP, hR]; exact step_high VM hu hv z hz
  have hfr := blk_frame (K := K) hlow hhigh
  refine ⟨fun j hj => ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self, hP, hR]
      have := UFPC.step_agree VM a1 a2 (op := .union u v) ⟨hu, hv⟩
      exact this
    · rw [Function.update_of_ne hji]
      obtain ⟨b1, b2⟩ := hfr j hj hji
      obtain ⟨c1, c2⟩ := hF j hj
      exact ⟨fun z hz => (b1 z hz).trans (c1 z hz), fun z hz => (b2 z hz).trans (c2 z hz)⟩
  · exact UFPC.opCost_agree VM a1 ⟨hu, hv⟩

/-! ### Events -/

/-- The layout. -/
def LayoutPC (w n m K P A T : ℕ) : Prop :=
  2 * m ≤ T ∧ T + m ≤ A ∧ A + K * m ≤ P ∧ P + K * (n + n) + 2 * n + 2 < 2 ^ w ∧ K < 2 ^ w

/-- The parameter registers of an event. -/
def RegsPC (n m K P A T e : ℕ) (regs : ℕ → ℕ) : Prop :=
  regs 0 = n ∧ regs 1 = m ∧ regs 10 = P ∧ regs 11 = K ∧ regs 12 = A ∧ regs 13 = T ∧ regs 14 = e

/-- Registers kept by an event program. -/
def KeepPC (q : ℕ) : Prop := ¬ Scr q ∧ q ≠ 17 ∧ q ≠ 18 ∧ q ≠ 24 ∧ q ≠ 25

/-- The memory encodes the process state `S` and the forests `F`. -/
def EncPC {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (K P A T : ℕ) (S : PState (Fin m))
    (F : Forests) (M : ℕ → ℕ) : Prop :=
  EdgesIn G M ∧ AccRep K A S.acc M ∧ TreeRep T S.tree M ∧ MemF n K P F M

/-- `while i < K: punion; i++`. -/
def treeLoopPC : Stmt := .loop (.bin .lt (.reg 17) (.reg 11)) (.seq punion UnionFind.incr)

/-- **Initial-tree edge**: flag, ends, then `union` in every partition. -/
def treePC : Stmt :=
  .seq (.store (.bin .add (.reg 13) (.reg 14)) (.const 1))
    (.seq (.assign 24 loadU) (.seq (.assign 25 loadV) (.seq (.assign 17 (.const 0)) treeLoopPC)))

section Tree

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {K P A T : ℕ}

/-- Sum over partitions, reflected. -/
lemma sum_reflect_cost (K : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    ∑ k ∈ range K, (f (K - (k + 1)) + c) = ∑ i ∈ range K, f i + K * c := by
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  congr 1
  rw [← sum_range_reflect f K]
  exact sum_congr rfl fun k hk => by rw [mem_range] at hk; congr 1; omega

theorem treePC_triple {S : PState (Fin m)} {F : Forests} {e : Fin m} (st0 : State)
    (hL : LayoutPC w n m K P A T) (hreg : RegsPC n m K P A T e st0.regs) (hRep : Rep G K S F)
    (henc : EncPC G K P A T S F st0.mem) :
    Triple w p ω (· = st0) treePC
      (fun o st => o = .normal ∧ (∀ q, KeepPC q → st.regs q = st0.regs q) ∧
        (∀ c < T, st.mem c = st0.mem c) ∧
        EncPC G K P A T (step G K S (.tree e)) (fstep G K F (.tree e)) st.mem)
      (42 * evCost G K F (.tree e) + 159 * K + 40) := by
  obtain ⟨h0, h1, h10, h11, h12, h13, h14⟩ := hreg
  obtain ⟨hE, hA, hT, hM⟩ := henc
  obtain ⟨hTm, hTA, hAP, hPw, hKw⟩ := hL
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have b0 : 0 < 2 ^ w := by omega
  have he := e.2
  set u := ((G.ends e).1 : ℕ)
  set v := ((G.ends e).2 : ℕ)
  have hu : u < n := (G.ends e).1.2
  have hv : v < n := (G.ends e).2.2
  set F' := fstep G K F (.tree e)
  have hF' : ∀ i < K, F' i = UFPC.step n (F i) (uop G e) := by
    intro i hi; simp only [F', fstep, lastT, hi, ↓reduceIte, edgeOf]
  -- the straight-line prefix
  obtain ⟨s1, hs1⟩ : ∃ s : State,
      s = { st0 with mem := Function.update st0.mem (T + e) 1, touched := st0.touch (T + e) } :=
    ⟨_, rfl⟩
  have t1 := X_store' (w := w) (p := p) (ω := ω) (st := st0) (a := .bin .add (.reg 13) (.reg 14))
    (e := .const 1) (x := T + e) (v := 1) (by
      have : T + (e : ℕ) < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, h13, h14, this]) (by simp [Expr.eval, hw1])
  rw [← hs1] at t1
  have hM1 : ∀ x, x ≠ T + e → s1.mem x = st0.mem x := fun x hx => by
    rw [hs1]; exact Function.update_of_ne hx _ _
  have eu : loadU.eval w s1 = some u := by
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    have ea : (Expr.bin .mul (.const 2) (.reg 14)).eval w s1 = some (2 * (e : ℕ)) := by
      rw [hs1]; simp [Expr.eval, BinOp.eval, h14, this, hw2]
    rw [show loadU = Expr.load (.bin .mul (.const 2) (.reg 14)) from rfl, UFPC.load_eval ea,
      hM1 _ (by omega)]
    exact congrArg some (hE e).1
  obtain ⟨s2, hs2⟩ : ∃ s : State, s = { s1 with regs := Function.update s1.regs 24 u } :=
    ⟨_, rfl⟩
  have t2 := X_assign' (p := p) (ω := ω) (r := 24) eu
  rw [← hs2] at t2
  have ev' : loadV.eval w s2 = some v := by
    have e1 : 2 * (e : ℕ) + 1 < 2 ^ w := by omega
    have e2 : 2 * (e : ℕ) < 2 ^ w := by omega
    have ea : (Expr.bin .add (.bin .mul (.const 2) (.reg 14)) (.const 1)).eval w s2 =
        some (2 * (e : ℕ) + 1) := by
      rw [hs2, hs1]; simp [Expr.eval, BinOp.eval, h14, e1, e2, hw1, hw2]
    rw [show loadV = Expr.load (.bin .add (.bin .mul (.const 2) (.reg 14)) (.const 1)) from rfl,
      UFPC.load_eval ea]
    have : s2.mem = s1.mem := by rw [hs2]
    rw [this, hM1 _ (by omega)]
    exact congrArg some (hE e).2
  obtain ⟨s3, hs3⟩ : ∃ s : State, s = { s2 with regs := Function.update s2.regs 25 v } :=
    ⟨_, rfl⟩
  have t3 := X_assign' (p := p) (ω := ω) (r := 25) ev'
  rw [← hs3] at t3
  obtain ⟨s4, hs4⟩ : ∃ s : State, s = { s3 with regs := Function.update s3.regs 17 0 } :=
    ⟨_, rfl⟩
  have t4 := X_assign' (w := w) (p := p) (ω := ω) (st := s3) (r := 17) (e := .const 0) (v := 0)
    (by simp [Expr.eval, b0])
  rw [← hs4] at t4
  have hm4 : s4.mem = s1.mem := by rw [hs4, hs3, hs2]
  have hr4 : ∀ q, q ≠ 17 → q ≠ 24 → q ≠ 25 → s4.regs q = st0.regs q := by
    intro q a b c; rw [hs4, hs3, hs2, hs1]
    simp [Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c]
  have r24 : s4.regs 24 = u := by rw [hs4, hs3, hs2]; simp
  have r25 : s4.regs 25 = v := by rw [hs4, hs3]; simp
  have hMs1 : MemF n K P F s1.mem := by
    intro j hj
    have hjK : j * (n + n) + (n + n) ≤ K * (n + n) := by
      have := Nat.mul_le_mul_right (n + n) (show j + 1 ≤ K from hj)
      rw [add_mul, one_mul] at this; exact this
    obtain ⟨a1, a2⟩ := hM j hj
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [← a1 z hz]; simp only [PF, blk]; exact hM1 _ (by omega)
    · rw [← a2 z hz]; simp only [RF, blk]; exact hM1 _ (by omega)
  -- the loop
  let Fk : ℕ → Forests := fun k j => if j < K - k then F' j else F j
  let I : ℕ → State → Prop := fun k st => k ≤ K ∧ st.regs 17 = K - k ∧
    (∀ q, ¬ Scr q → q ≠ 17 → st.regs q = s4.regs q) ∧ (∀ c < P, st.mem c = s1.mem c) ∧
    MemF n K P (Fk k) st.mem
  have hloop := UFPC.triple_loop_var' (w := w) (p := p) (ω := ω) (I := I)
    (e := .bin .lt (.reg 17) (.reg 11)) (body := .seq punion UnionFind.incr)
    (b := fun k => 42 * UFPC.opCost n (F (K - (k + 1))) (uop G e) + 155)
    (fun k st ⟨hk, h17, hr, _⟩ => by
      have : st.regs 11 = K := by
        rw [hr 11 (by simp [Scr]) (by decide), hr4 11 (by decide) (by decide) (by decide), h11]
      have hlt : st.regs 17 < st.regs 11 := by omega
      exact ⟨1, by simp [Expr.eval, BinOp.eval, hlt, hw1], one_ne_zero⟩)
    (fun st ⟨hk, h17, hr, _⟩ => by
      have : st.regs 11 = K := by
        rw [hr 11 (by simp [Scr]) (by decide), hr4 11 (by decide) (by decide) (by decide), h11]
      have hlt : ¬ st.regs 17 < st.regs 11 := by omega
      simp [Expr.eval, BinOp.eval, hlt, b0])
    (fun k => X_of' fun st ⟨hk, h17, hr, hlo, hMk⟩ => by
      obtain ⟨i, hi⟩ : ∃ i, i = K - (k + 1) := ⟨_, rfl⟩
      rw [← hi]
      rw [← hi] at h17
      have hiK : i < K := by omega
      obtain ⟨⟨D, ID⟩, -⟩ := hRep i hiK
      obtain ⟨a1, a2⟩ := hMk i hiK
      have hFi : Fk (k + 1) i = F i := by simp only [Fk]; rw [ite_eq_right_iff.2 (fun h => by omega)]
      rw [hFi] at a1 a2
      have IM := UFPC.inv_agree ID a1.symm a2.symm
      have gr : ∀ q, q ≠ 17 → q ≠ 24 → q ≠ 25 → ¬ Scr q → st.regs q = st0.regs q := by
        intro q a b c d; rw [hr q d a, hr4 q a b c]
      have tp := punion_triple (p := p) (ω := ω) (K := K) IM hiK hu hv
        (by rw [gr 0 (by decide) (by decide) (by decide) (by simp [Scr]), h0])
        (by rw [gr 10 (by decide) (by decide) (by decide) (by simp [Scr]), h10]) h17
        (by rw [hr 24 (by simp [Scr]) (by decide), r24])
        (by rw [hr 25 (by simp [Scr]) (by decide), r25]) (by omega)
      refine triple_cost_mono (triple_seq (B₂ := 4) tp
        (X_of' fun st' ⟨hk', h9', h5', hlo', hP', hR'⟩ => ?_))
        (by
          have hc := UFPC.opCost_agree (R' := (F i).2) IM.toValid a1 (op := .union u v) ⟨hu, hv⟩
          simp only [Prod.mk.eta] at hc
          rw [hc, show uop G e = UFPC.Op.union u v from rfl])
      obtain ⟨hMe, -⟩ := punion_effect hMk ⟨D, by rw [hFi]; exact ID⟩ hiK hu hv hlo' hP' hR'
      have h17' : st'.regs 17 = i := by rw [hk' 17 (by simp [Scr]), h17]
      have einc : (Expr.bin .add (.reg 17) (.const 1)).eval w st' = some (i + 1) := by
        have : i + 1 < 2 ^ w := by omega
        simp [Expr.eval, BinOp.eval, h17', this, hw1]
      refine triple_conseq (X_assign' (r := 17) einc) (fun _ h => h) ?_ (by simp [Expr.size])
      rintro o st'' ⟨ho, rfl⟩
      refine ⟨ho, by omega, by simp; omega, fun q hq h17q => ?_, fun c hc => ?_, ?_⟩
      · simp only [Function.update_of_ne h17q]; rw [hk' q hq, hr q hq h17q]
      · simp only; rw [hlo' c (by simp only [blk]; omega), hlo c hc]
      · have hup : Function.update (Fk (k + 1)) i (UFPC.step n (Fk (k + 1) i) (.union u v)) =
            Fk k := by
          funext j
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self, hFi]
            simp only [Fk, show j < K - k by omega, ↓reduceIte]
            rw [hF' j hiK]; rfl
          · rw [Function.update_of_ne hji]
            simp only [Fk]
            by_cases hj : j < K - (k + 1)
            · simp only [hj, show j < K - k by omega, ↓reduceIte]
            · simp only [hj, show ¬ j < K - k by omega, ↓reduceIte]
        rw [hFi] at hMe
        rw [← hup, hFi]
        exact hMe)
    K
  have hI0 : I K s4 := by
    refine ⟨le_rfl, by rw [hs4]; simp, fun q _ _ => rfl, fun c hc => by rw [hm4], ?_⟩
    intro j hj
    have : Fk K j = F j := by simp only [Fk]; rw [ite_eq_right_iff.2 (fun h => by omega)]
    rw [this, hm4]; exact hMs1 j hj
  refine triple_cost_mono (triple_seq t1 (triple_seq t2 (triple_seq t3 (triple_seq t4
    (triple_conseq hloop (fun st h => h ▸ hI0) ?_ le_rfl))))) ?_
  · rintro o st ⟨ho, -, -, hr, hlo, hMk⟩
    have hlow : ∀ c < P, st.mem c = Function.update st0.mem (T + e) 1 c := by
      intro c hc; rw [hlo c hc, hs1]
    refine ⟨ho, fun q ⟨hq1, hq2, hq3, hq4, hq5⟩ => by rw [hr q hq1 hq2, hr4 q hq2 hq4 hq5],
      fun c hc => by rw [hlow c (by omega), Function.update_of_ne (by omega)], ?_⟩
    refine ⟨fun f => ?_, fun i hi f => ?_, fun f => ?_, fun j hj => ?_⟩
    · have hf := f.2
      rw [hlow _ (by omega), hlow _ (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hE f
    · have hf := f.2
      have := blk_lt (m := m) hi hf
      rw [hlow _ (by omega), Function.update_of_ne (by omega)]
      exact hA i hi f
    · simp only [step, Finset.mem_insert]
      have hf := f.2
      rw [hlow _ (by omega)]
      by_cases hfe : f = e
      · subst hfe; simp
      · have : T + (f : ℕ) ≠ T + e := fun h => hfe (Fin.ext (by omega))
        rw [Function.update_of_ne this, hT f]
        simp [hfe]
    · have := hMk j hj
      simp only [Fk, Nat.sub_zero, hj, ↓reduceIte] at this
      exact this
  · have hsum := sum_reflect_cost K (fun i => 42 * UFPC.opCost n (F i) (uop G e)) 159
    simp only [Expr.size, loadU, loadV] at *
    have hev : evCost G K F (.tree e) = ∑ i ∈ range K, UFPC.opCost n (F i) (uop G e) := rfl
    rw [hev, mul_sum]
    have h' : ∑ k ∈ range K, (42 * UFPC.opCost n (F (K - (k + 1))) (uop G e) + 155 + 3 + 1) =
        ∑ k ∈ range K, (42 * UFPC.opCost n (F (K - (k + 1))) (uop G e) + 159) :=
      sum_congr rfl fun _ _ => by ring
    rw [h', hsum]
    omega

end Tree

/-! ### Occurrences -/

/-- One partition of the scan: `union`; if the roots agreed advance, else stop. -/
def occBodyPC : Stmt :=
  .seq punion (.cond (.bin .eq (.reg 9) (.reg 5)) UnionFind.incr (.assign 18 (.const 0)))

/-- The scan. -/
def occLoopPC : Stmt := .loop (.bin .mul (.reg 18) (.bin .lt (.reg 17) (.reg 11))) occBodyPC

/-- The accepted flag. -/
def occFinalPC : Stmt := .cond (.bin .lt (.reg 17) (.reg 11)) (.store accAddr (.const 1)) .nop

/-- **Ordinary occurrence**: ends, then the scan, then the flag. -/
def occPC : Stmt :=
  .seq (.assign 24 loadU) (.seq (.assign 25 loadV) (.seq (.assign 17 (.const 0))
    (.seq (.assign 18 (.const 1)) (.seq occLoopPC occFinalPC))))

section Occ

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {K P A T : ℕ}

/-- The paper's accepting index is the scan index. -/
lemma step_occ_istar {S : PState (Fin m)} {F : Forests} (hR : Rep G K S F) (e : Fin m) :
    step G K S (.occ e) = if istar G K F e < K then
      { S with acc := Function.update S.acc (istar G K F e) (insert e (S.acc (istar G K F e))) }
      else S := by
  obtain ⟨i, hiK, hj, hn, hst⟩ := step_occ_spec G K S e
  have hsep := istar_eq hR e
  have hspec := istar_spec (G := G) (K := K) F e
  have hle := istar_le (G := G) (K := K) F e
  have : i = istar G K F e := by
    rcases lt_trichotomy i (istar G K F e) with h | h | h
    · exfalso
      have hi : i < K := by omega
      exact hspec.2 i h hi ((hsep i hi).2 (hn hi))
    · exact h
    · exfalso
      have hk : istar G K F e < K := by omega
      exact (hsep _ hk).1 (hspec.1 hk) (hj _ h)
  rw [hst, this]

theorem occPC_triple {S : PState (Fin m)} {F : Forests} {e : Fin m} (st0 : State)
    (hL : LayoutPC w n m K P A T) (hreg : RegsPC n m K P A T e st0.regs) (hRep : Rep G K S F)
    (henc : EncPC G K P A T S F st0.mem) :
    Triple w p ω (· = st0) occPC
      (fun o st => o = .normal ∧ (∀ q, KeepPC q → st.regs q = st0.regs q) ∧
        (∀ c < T, st.mem c = st0.mem c) ∧
        EncPC G K P A T (step G K S (.occ e)) (fstep G K F (.occ e)) st.mem)
      (42 * evCost G K F (.occ e) + 165 * K + 40) := by
  obtain ⟨h0, h1, h10, h11, h12, h13, h14⟩ := hreg
  obtain ⟨hE, hA, hT, hM⟩ := henc
  obtain ⟨hTm, hTA, hAP, hPw, hKw⟩ := hL
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have b0 : 0 < 2 ^ w := by omega
  have he := e.2
  set u := ((G.ends e).1 : ℕ)
  set v := ((G.ends e).2 : ℕ)
  have hu : u < n := (G.ends e).1.2
  have hv : v < n := (G.ends e).2.2
  set F' := fstep G K F (.occ e)
  set L := lastT G K F (.occ e)
  set k0 := istar G K F e
  have hk0K : k0 ≤ K := istar_le F e
  have hLdef : L = min (k0 + 1) K := rfl
  have hspec := istar_spec (G := G) (K := K) F e
  have hF' : ∀ i < L, F' i = UFPC.step n (F i) (uop G e) := by
    intro i hi
    have hi' : i < lastT G K F (.occ e) := hi
    simp only [F', fstep, hi', ↓reduceIte, edgeOf]
  -- prefix
  have eu : loadU.eval w st0 = some u := by
    have : 2 * (e : ℕ) < 2 ^ w := by omega
    have ea : (Expr.bin .mul (.const 2) (.reg 14)).eval w st0 = some (2 * (e : ℕ)) := by
      simp [Expr.eval, BinOp.eval, h14, this, hw2]
    rw [show loadU = Expr.load (.bin .mul (.const 2) (.reg 14)) from rfl, UFPC.load_eval ea]
    exact congrArg some (hE e).1
  obtain ⟨s2, hs2⟩ : ∃ s : State, s = { st0 with regs := Function.update st0.regs 24 u } :=
    ⟨_, rfl⟩
  have t2 := X_assign' (p := p) (ω := ω) (r := 24) eu
  rw [← hs2] at t2
  have ev' : loadV.eval w s2 = some v := by
    have e1 : 2 * (e : ℕ) + 1 < 2 ^ w := by omega
    have e2 : 2 * (e : ℕ) < 2 ^ w := by omega
    have ea : (Expr.bin .add (.bin .mul (.const 2) (.reg 14)) (.const 1)).eval w s2 =
        some (2 * (e : ℕ) + 1) := by
      rw [hs2]; simp [Expr.eval, BinOp.eval, h14, e1, e2, hw1, hw2]
    rw [show loadV = Expr.load (.bin .add (.bin .mul (.const 2) (.reg 14)) (.const 1)) from rfl,
      UFPC.load_eval ea]
    have : s2.mem = st0.mem := by rw [hs2]
    rw [this]
    exact congrArg some (hE e).2
  obtain ⟨s3, hs3⟩ : ∃ s : State, s = { s2 with regs := Function.update s2.regs 25 v } :=
    ⟨_, rfl⟩
  have t3 := X_assign' (p := p) (ω := ω) (r := 25) ev'
  rw [← hs3] at t3
  obtain ⟨s4, hs4⟩ : ∃ s : State, s = { s3 with regs := Function.update s3.regs 17 0 } :=
    ⟨_, rfl⟩
  have t4 := X_assign' (w := w) (p := p) (ω := ω) (st := s3) (r := 17) (e := .const 0) (v := 0)
    (by simp [Expr.eval, b0])
  rw [← hs4] at t4
  obtain ⟨s5, hs5⟩ : ∃ s : State, s = { s4 with regs := Function.update s4.regs 18 1 } :=
    ⟨_, rfl⟩
  have t5 := X_assign' (w := w) (p := p) (ω := ω) (st := s4) (r := 18) (e := .const 1) (v := 1)
    (by simp [Expr.eval, hw1])
  rw [← hs5] at t5
  have hm5 : s5.mem = st0.mem := by rw [hs5, hs4, hs3, hs2]
  have hr5 : ∀ q, q ≠ 17 → q ≠ 18 → q ≠ 24 → q ≠ 25 → s5.regs q = st0.regs q := by
    intro q a b c d; rw [hs5, hs4, hs3, hs2]
    simp [Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c,
      Function.update_of_ne d]
  have r24 : s5.regs 24 = u := by rw [hs5, hs4, hs3, hs2]; simp
  have r25 : s5.regs 25 = v := by rw [hs5, hs4, hs3]; simp
  -- the scan
  let Fk : ℕ → Forests := fun k j => if j < L - k then F' j else F j
  let I : ℕ → State → Prop := fun k st => k ≤ L ∧
    (∀ q, ¬ Scr q → q ≠ 17 → q ≠ 18 → st.regs q = s5.regs q) ∧
    (∀ c < P, st.mem c = st0.mem c) ∧ MemF n K P (Fk k) st.mem ∧
    (0 < k → st.regs 17 = L - k ∧ st.regs 18 = 1) ∧
    (k = 0 → (k0 < K ∧ st.regs 17 = k0 ∧ st.regs 18 = 0) ∨
      (k0 = K ∧ st.regs 17 = K ∧ st.regs 18 = 1))
  have hK11 : ∀ st, I 0 st ∨ (∃ k, I (k + 1) st) → st.regs 11 = K := by
    rintro st (⟨_, hr, _⟩ | ⟨k, _, hr, _⟩) <;>
      rw [hr 11 (by simp [Scr]) (by decide) (by decide),
        hr5 11 (by decide) (by decide) (by decide) (by decide), h11]
  have hloop := UFPC.triple_loop_var' (w := w) (p := p) (ω := ω) (I := I)
    (e := .bin .mul (.reg 18) (.bin .lt (.reg 17) (.reg 11))) (body := occBodyPC)
    (b := fun k => 42 * UFPC.opCost n (F (L - (k + 1))) (uop G e) + 159)
    (fun k st hI => by
      have h11' := hK11 st (Or.inr ⟨k, hI⟩)
      obtain ⟨hk, -, -, -, hpos, -⟩ := hI
      obtain ⟨h17, h18⟩ := hpos (by omega)
      have hlt : st.regs 17 < st.regs 11 := by omega
      exact ⟨1, by simp [Expr.eval, BinOp.eval, hlt, h18, hw1], one_ne_zero⟩)
    (fun st hI => by
      have h11' := hK11 st (Or.inl hI)
      obtain ⟨-, -, -, -, -, hz⟩ := hI
      rcases hz rfl with ⟨_, h17, h18⟩ | ⟨_, h17, h18⟩
      · have hw0 : w ≠ 0 := by rintro rfl; simp at hw1
        by_cases hlt : st.regs 17 < st.regs 11 <;> simp [Expr.eval, BinOp.eval, hlt, h18, b0, hw0]
      · have hlt : ¬ st.regs 17 < st.regs 11 := by omega
        simp [Expr.eval, BinOp.eval, hlt, h18, b0])
    (fun k => X_of' fun st ⟨hk, hr, hlo, hMk, hpos, _⟩ => by
      obtain ⟨h17, h18⟩ := hpos (by omega)
      obtain ⟨i, hi⟩ : ∃ i, i = L - (k + 1) := ⟨_, rfl⟩
      rw [← hi]
      rw [← hi] at h17
      have hiL : i < L := by omega
      have hiK : i < K := by omega
      have hik0 : i ≤ k0 := by omega
      obtain ⟨⟨D, ID⟩, -⟩ := hRep i hiK
      obtain ⟨a1, a2⟩ := hMk i hiK
      have hFi : Fk (k + 1) i = F i := by
        simp only [Fk]; rw [ite_eq_right_iff.2 (fun h => by omega)]
      rw [hFi] at a1 a2
      have IM := UFPC.inv_agree ID a1.symm a2.symm
      have gr : ∀ q, q ≠ 17 → q ≠ 18 → q ≠ 24 → q ≠ 25 → ¬ Scr q → st.regs q = st0.regs q := by
        intro q a b c d e'; rw [hr q e' a b, hr5 q a b c d]
      have tp := punion_triple (p := p) (ω := ω) (K := K) IM hiK hu hv
        (by rw [gr 0 (by decide) (by decide) (by decide) (by decide) (by simp [Scr]), h0])
        (by rw [gr 10 (by decide) (by decide) (by decide) (by decide) (by simp [Scr]), h10]) h17
        (by rw [hr 24 (by simp [Scr]) (by decide) (by decide), r24])
        (by rw [hr 25 (by simp [Scr]) (by decide) (by decide), r25]) (by omega)
      have hc := UFPC.opCost_agree (R' := (F i).2) IM.toValid a1 (op := .union u v) ⟨hu, hv⟩
      simp only [Prod.mk.eta] at hc
      refine triple_cost_mono (triple_seq (B₂ := 8) tp
        (X_of' fun st' ⟨hk', h9', h5', hlo', hP', hR'⟩ => ?_))
        (by rw [hc, show uop G e = UFPC.Op.union u v from rfl])
      obtain ⟨hMe, -⟩ := punion_effect hMk ⟨D, by rw [hFi]; exact ID⟩ hiK hu hv hlo' hP' hR'
      rw [hFi] at hMe
      have hup : Function.update (Fk (k + 1)) i (UFPC.step n (F i) (.union u v)) = Fk k := by
        funext j
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self]
          simp only [Fk, show j < L - k by omega, ↓reduceIte]
          rw [hF' j hiL]; rfl
        · rw [Function.update_of_ne hji]
          simp only [Fk]
          by_cases hj : j < L - (k + 1)
          · simp only [hj, show j < L - k by omega, ↓reduceIte]
          · simp only [hj, show ¬ j < L - k by omega, ↓reduceIte]
      rw [hup] at hMe
      rw [UFPC.rt_agree IM.toValid a1 hu] at h9'
      rw [UFPC.rt_agree IM.toValid a1 hv] at h5'
      have h17' : st'.regs 17 = i := by rw [hk' 17 (by simp [Scr]), h17]
      have h18' : st'.regs 18 = 1 := by rw [hk' 18 (by simp [Scr]), h18]
      have hfr : ∀ q, ¬ Scr q → q ≠ 17 → q ≠ 18 → st'.regs q = s5.regs q := by
        intro q a b c; rw [hk' q a, hr q a b c]
      have hlo2 : ∀ c < P, st'.mem c = st0.mem c := by
        intro c hc'; rw [hlo' c (by simp only [blk]; omega), hlo c hc']
      by_cases hsep : UFPC.rt n (F i).1 u = UFPC.rt n (F i).1 v
      · -- the roots agree: advance
        have hns : ¬ Sep G F e i := fun h => h hsep
        have hge : (Expr.bin .eq (.reg 9) (.reg 5)).eval w st' = some 1 := by
          simp [Expr.eval, BinOp.eval, h9', h5', hsep, hw1]
        have einc : (Expr.bin .add (.reg 17) (.const 1)).eval w st' = some (i + 1) := by
          have : i + 1 < 2 ^ w := by omega
          simp [Expr.eval, BinOp.eval, h17', this, hw1]
        refine triple_conseq (X_condT' hge one_ne_zero (X_assign' (r := 17) einc)) (fun _ h => h)
          ?_ (by simp [Expr.size])
        rintro o st'' ⟨ho, rfl⟩
        refine ⟨ho, by omega, fun q a b c => ?_, hlo2, hMe, fun hk' => ⟨by simp; omega, ?_⟩,
          fun hk0 => ?_⟩
        · simp only [Function.update_of_ne b]; exact hfr q a b c
        · simp [h18']
        · right
          have hk0K' : k0 = K := by
            by_contra hne
            have hk0lt : k0 < K := by omega
            have : i = k0 := by rw [hLdef] at hi; omega
            exact hns (this ▸ hspec.1 hk0lt)
          refine ⟨hk0K', by simp; rw [hLdef] at hi; omega, by simp [h18']⟩
      · -- separated: link (done in `punion`) and stop
        have hs : Sep G F e i := hsep
        have hik : i = k0 := by
          rcases lt_or_eq_of_le hik0 with h | h
          · exact absurd hs (hspec.2 i h hiK)
          · exact h
        have hge : (Expr.bin .eq (.reg 9) (.reg 5)).eval w st' = some 0 := by
          simp [Expr.eval, BinOp.eval, h9', h5', hsep, b0]
        refine triple_conseq (X_condF' hge (X_assign' (r := 18) (v := 0)
          (by simp [Expr.eval, b0]))) (fun _ h => h) ?_ (by simp [Expr.size])
        rintro o st'' ⟨ho, rfl⟩
        have hk0' : k = 0 := by rw [hLdef] at hi; omega
        refine ⟨ho, by omega, fun q a b c => ?_, hlo2, hMe, fun hk' => by omega, fun _ => ?_⟩
        · simp only [Function.update_of_ne c]; exact hfr q a b c
        · left
          exact ⟨by omega, by simp; omega, by simp⟩)
    L
  have hI0 : I L s5 := by
    refine ⟨le_rfl, fun q _ _ _ => rfl, fun c _ => by rw [hm5], ?_, fun hL0 => ?_, fun hL0 => ?_⟩
    · intro j hj
      have : Fk L j = F j := by simp only [Fk]; rw [ite_eq_right_iff.2 (fun h => by omega)]
      rw [this, hm5]; exact hM j hj
    · refine ⟨by rw [hs5, hs4]; simp, by rw [hs5]; simp⟩
    · right
      have hK0 : K = 0 := by rw [hLdef] at hL0; omega
      refine ⟨by omega, by rw [hs5, hs4]; simp; omega, by rw [hs5]; simp⟩
  -- the final flag
  have hfin : ∀ st, I 0 st → Triple w p ω (· = st) occFinalPC
      (fun o st' => o = .normal ∧ (∀ q, KeepPC q → st'.regs q = st0.regs q) ∧
        (∀ c < T, st'.mem c = st0.mem c) ∧
        EncPC G K P A T (step G K S (.occ e)) F' st'.mem) 13 := by
    intro st ⟨_, hr, hlo, hMk, _, hz⟩
    have hgr : ∀ q, KeepPC q → st.regs q = st0.regs q := by
      rintro q ⟨a, b, c, d, f⟩; rw [hr q a b c, hr5 q b c d f]
    have h11' : st.regs 11 = K := by rw [hgr 11 ⟨by simp [Scr], by decide, by decide, by decide,
      by decide⟩, h11]
    have hM0 : MemF n K P F' st.mem := by
      intro j hj
      have := hMk j hj
      have hFk : Fk 0 j = F' j := by
        simp only [Fk, Nat.sub_zero]
        by_cases hjL : j < L
        · simp only [hjL, ↓reduceIte]
        · have hjL' : ¬ j < lastT G K F (.occ e) := hjL
          simp only [hjL, ↓reduceIte, F', fstep, hjL']
      rwa [hFk] at this
    have hstep := step_occ_istar hRep e
    rcases hz rfl with ⟨hk0, h17, h18⟩ | ⟨hk0, h17, h18⟩
    · -- accepted at `k0`
      have hlt : (Expr.bin .lt (.reg 17) (.reg 11)).eval w st = some 1 := by
        simp [Expr.eval, BinOp.eval, h17, h11', hk0, hw1]
      have hblk := blk_lt (m := m) hk0 he
      have ea : accAddr.eval w st = some (A + k0 * m + e) := by
        have e1 : k0 * m < 2 ^ w := by omega
        have e2 : A + k0 * m < 2 ^ w := by omega
        have e3 : A + k0 * m + e < 2 ^ w := by omega
        simp [accAddr, Expr.eval, BinOp.eval, h17,
          hgr 12 ⟨by simp [Scr], by decide, by decide, by decide, by decide⟩, h12,
          hgr 1 ⟨by simp [Scr], by decide, by decide, by decide, by decide⟩, h1,
          hgr 14 ⟨by simp [Scr], by decide, by decide, by decide, by decide⟩, h14, e1, e2, e3]
      refine triple_cost_mono (X_condT' hlt one_ne_zero (triple_conseq
        (X_store' (v := 1) ea (by simp [Expr.eval, hw1])) (fun _ h => h) ?_ le_rfl))
        (by simp [Expr.size, accAddr])
      rintro o st' ⟨ho, hst'⟩
      have hmem : st'.mem = Function.update st.mem (A + k0 * m + e) 1 := by rw [hst']
      have hregs : st'.regs = st.regs := by rw [hst']
      refine ⟨ho, fun q hq => by rw [hregs]; exact hgr q hq, fun c hc => by
        rw [hmem, Function.update_of_ne (by omega), hlo c (by omega)], ?_⟩
      have hk0' : istar G K F e < K := hk0
      rw [hstep]
      simp only [hk0', ↓reduceIte]
      rw [hmem]
      have hlow : ∀ c, c ≠ A + k0 * m + e → c < P →
          Function.update st.mem (A + k0 * m + e) 1 c = st0.mem c := by
        intro c hc hcP; rw [Function.update_of_ne hc, hlo c hcP]
      refine ⟨fun f => ?_, fun i hi f => ?_, fun f => ?_, fun j hj => ?_⟩
      · have hf := f.2
        rw [hlow _ (by omega) (by omega), hlow _ (by omega) (by omega)]
        exact hE f
      · have hf := f.2
        have hb := blk_lt (m := m) hi hf
        by_cases hif : i = k0 ∧ f = e
        · obtain ⟨hik, hfe⟩ := hif
          rw [hik, hfe, show istar G K F e = k0 from rfl]
          simp
        · have hne : A + i * m + f ≠ A + k0 * m + e := by
            intro h
            have : i * m + (f : ℕ) = k0 * m + e := by omega
            exact hif (by
              obtain ⟨a, b⟩ := (blk_eq_iff hf he).1 this
              exact ⟨a, Fin.ext b⟩)
          rw [Function.update_of_ne hne, hlo _ (by omega), hA i hi f,
            show istar G K F e = k0 from rfl]
          by_cases hik : i = k0
          · rw [hik]
            have hfe : f ≠ e := fun h => hif ⟨hik, h⟩
            simp [hfe]
          · simp [Function.update_of_ne hik]
      · have hf := f.2
        rw [hlow _ (by omega) (by omega)]
        exact hT f
      · obtain ⟨a1, a2⟩ := hM0 j hj
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · rw [← a1 z hz]; simp only [PF, blk]
          exact Function.update_of_ne (by
            have := Nat.zero_le (j * (n + n)); omega) _ _
        · rw [← a2 z hz]; simp only [RF, blk]
          exact Function.update_of_ne (by
            have := Nat.zero_le (j * (n + n)); omega) _ _
    · -- discarded
      have hlt : (Expr.bin .lt (.reg 17) (.reg 11)).eval w st = some 0 := by
        simp [Expr.eval, BinOp.eval, h17, h11', b0]
      refine triple_cost_mono (X_condF' hlt (triple_conseq X_nop' (fun _ h => h) ?_ le_rfl))
        (by simp [Expr.size])
      rintro o st' ⟨ho, rfl⟩
      refine ⟨ho, hgr, fun c hc => hlo c (by omega), ?_⟩
      have hk0' : ¬ istar G K F e < K := by
        show ¬ k0 < K; omega
      rw [hstep]
      simp only [hk0', ↓reduceIte]
      refine ⟨fun f => ?_, fun i hi f => ?_, fun f => ?_, hM0⟩
      · have hf := f.2
        rw [hlo _ (by omega), hlo _ (by omega)]; exact hE f
      · have hf := f.2
        have hb := blk_lt (m := m) hi hf
        rw [hlo _ (by omega)]; exact hA i hi f
      · have hf := f.2
        rw [hlo _ (by omega)]; exact hT f
  have hLK : L ≤ K := by rw [hLdef]; exact min_le_right _ _
  refine triple_cost_mono (triple_seq t2 (triple_seq t3 (triple_seq t4 (triple_seq t5
    (triple_seq (triple_conseq hloop (fun st h => h ▸ hI0) (fun o st h => h) le_rfl)
      (X_of' fun st hI => hfin st hI)))))) ?_
  have hsum := sum_reflect_cost L (fun i => 42 * UFPC.opCost n (F i) (uop G e)) 165
  have hev : evCost G K F (.occ e) = ∑ i ∈ range L, UFPC.opCost n (F i) (uop G e) := rfl
  rw [hev, mul_sum]
  have h' : ∑ k ∈ range L, (42 * UFPC.opCost n (F (L - (k + 1))) (uop G e) + 159 +
      (Expr.bin .mul (.reg 18) (.bin .lt (.reg 17) (.reg 11))).size + 1) =
      ∑ k ∈ range L, (42 * UFPC.opCost n (F (L - (k + 1))) (uop G e) + 165) :=
    sum_congr rfl fun _ _ => by simp [Expr.size]
  rw [h', hsum]
  simp only [Expr.size, loadU, loadV]
  have := Nat.mul_le_mul_right 165 hLK
  omega

end Occ

/-! ### The event list -/

/-- One event: edge into register `14`, dispatch on the kind, advance. -/
def runBodyPC : Stmt :=
  .seq (.assign 14 (.load (.bin .add evAddr (.const 1))))
    (.seq (.cond (.load evAddr) occPC treePC) (.assign 19 (.bin .add (.reg 19) (.const 1))))

/-- The event loop (`19` the index, `20 = q`). -/
def runLoopPC : Stmt := .loop (.bin .lt (.reg 19) (.reg 20)) runBodyPC

/-- The event-list program. -/
def runProgPC : Stmt := .seq (.assign 19 (.const 0)) runLoopPC

/-- Cost of an optional event. -/
noncomputable def evC {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (K : ℕ) (F : Forests) :
    Option (Event (Fin m)) → ℕ
  | some ev => ProcessPC.evCost G K F ev
  | none => 0

lemma costFs_eq_sum {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (K : ℕ) :
    ∀ (F : Forests) (evs : List (Event (Fin m))),
      costFs G K F evs = ∑ i ∈ range evs.length, evC G K (runFs G K F (evs.take i)) evs[i]?
  | _, [] => by simp [costFs]
  | F, ev :: evs => by
    rw [costFs, costFs_eq_sum G K (fstep G K F ev) evs, List.length_cons, sum_range_succ']
    simp [runFs, evC, add_comm]

lemma runFs_take_succ {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (K : ℕ) (F : Forests)
    (evs : List (Event (Fin m))) (j : ℕ) (hj : j < evs.length) :
    runFs G K F (evs.take (j + 1)) = fstep G K (runFs G K F (evs.take j)) evs[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [runFs, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

section Run

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) {K P A T Ev : ℕ}

/-- The parameter registers of the event loop. -/
def RunRegsPC (n m K P A T q Ev : ℕ) (regs : ℕ → ℕ) : Prop :=
  regs 0 = n ∧ regs 1 = m ∧ regs 10 = P ∧ regs 11 = K ∧ regs 12 = A ∧ regs 13 = T ∧
    regs 20 = q ∧ regs 21 = Ev

/-- **The event loop.** From an encoding of the empty state and the singleton forests, the event
list at `Ev` is processed into an encoding of `runEvents` and `runFs`, at cost
`42·costFs + q(165K + 66) + 8`. -/
theorem runProgPC_triple (evs : List (Event (Fin m))) (st0 : State)
    (hL : LayoutPC w n m K P A T) (hEv : 2 * m ≤ Ev ∧ Ev + 2 * evs.length ≤ T)
    (hreg : RunRegsPC n m K P A T evs.length Ev st0.regs) (hin : EvIn Ev evs st0.mem)
    (henc : EncPC G K P A T PState.empty initFs st0.mem) :
    Triple w p ω (· = st0) runProgPC
      (fun o st => o = .normal ∧
        EncPC G K P A T (runEvents G K PState.empty evs) (runFs G K initFs evs) st.mem)
      (42 * costFs G K initFs evs + evs.length * (165 * K + 66) + 8) := by
  obtain ⟨h0, h1, h10, h11, h12, h13, h20, h21⟩ := hreg
  have hL' := hL
  obtain ⟨hTm, hTA, hAP, hPw, hKw⟩ := hL'
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have b0 : 0 < 2 ^ w := by omega
  set q := evs.length with hq
  obtain ⟨s1, hs1⟩ : ∃ s : State, s = { st0 with regs := Function.update st0.regs 19 0 } :=
    ⟨_, rfl⟩
  have t1 := X_assign' (w := w) (p := p) (ω := ω) (st := st0) (r := 19) (e := .const 0) (v := 0)
    (by simp [Expr.eval, b0])
  rw [← hs1] at t1
  have hr1 : ∀ r, r ≠ 19 → s1.regs r = st0.regs r := by
    intro r hr; rw [hs1]; simp [Function.update_of_ne hr]
  let I : ℕ → State → Prop := fun k st => k ≤ q ∧ st.regs 19 = q - k ∧
    (∀ r, KeepPC r → r ≠ 14 → r ≠ 19 → st.regs r = st0.regs r) ∧
    (∀ c < T, st.mem c = st0.mem c) ∧
    EncPC G K P A T (runEvents G K PState.empty (evs.take (q - k)))
      (runFs G K initFs (evs.take (q - k))) st.mem
  have kp : ∀ r, r = 0 ∨ r = 1 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 20 ∨ r = 21 →
      KeepPC r ∧ r ≠ 14 ∧ r ≠ 19 := by
    intro r hr
    refine ⟨⟨fun h => by simp only [Scr] at h; omega, by omega, by omega, by omega, by omega⟩,
      by omega, by omega⟩
  have hloop := UFPC.triple_loop_var' (w := w) (p := p) (ω := ω) (I := I)
    (e := .bin .lt (.reg 19) (.reg 20)) (body := runBodyPC)
    (b := fun k => 42 * evC G K (runFs G K initFs (evs.take (q - (k + 1)))) evs[q - (k + 1)]? +
      (165 * K + 62))
    (fun k st ⟨hk, h19, hr, _⟩ => by
      have : st.regs 20 = q := by
        obtain ⟨a, b, c⟩ := kp 20 (by omega); rw [hr 20 a b c, h20]
      have hlt : st.regs 19 < st.regs 20 := by omega
      exact ⟨1, by simp [Expr.eval, BinOp.eval, hlt, hw1], one_ne_zero⟩)
    (fun st ⟨hk, h19, hr, _⟩ => by
      have : st.regs 20 = q := by
        obtain ⟨a, b, c⟩ := kp 20 (by omega); rw [hr 20 a b c, h20]
      have hlt : ¬ st.regs 19 < st.regs 20 := by omega
      simp [Expr.eval, BinOp.eval, hlt, b0])
    (fun k => X_of' fun st ⟨hk, h19, hr, hlo, henc'⟩ => by
      obtain ⟨j, hj⟩ : ∃ j, j = q - (k + 1) := ⟨_, rfl⟩
      rw [← hj]
      rw [show q - (k + 1) = j from hj.symm] at henc'
      rw [← hj] at h19
      have hjq : j < q := by omega
      have hrr : ∀ r, r = 0 ∨ r = 1 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 20 ∨ r = 21 →
          st.regs r = st0.regs r := fun r h => by
        obtain ⟨a, b, c⟩ := kp r h; exact hr r a b c
      have r21 : st.regs 21 = Ev := by rw [hrr 21 (by omega), h21]
      obtain ⟨hk1, he1⟩ := hin j hjq
      have hA : Ev + 2 * j + 1 < T := by omega
      have eaddr : evAddr.eval w st = some (Ev + 2 * j) := by
        have e1 : 2 * j < 2 ^ w := by omega
        have e2 : Ev + 2 * j < 2 ^ w := by omega
        simp [evAddr, Expr.eval, BinOp.eval, r21, h19, e1, e2, hw2]
      have eedge : (Expr.load (.bin .add evAddr (.const 1))).eval w st =
          some ((edgeOf evs[j] : Fin m) : ℕ) := by
        have e3 : Ev + 2 * j + 1 < 2 ^ w := by omega
        have : (Expr.bin .add evAddr (.const 1)).eval w st = some (Ev + 2 * j + 1) := by
          simp [Expr.eval, BinOp.eval, eaddr, e3, hw1]
        rw [UFPC.load_eval this, hlo _ hA, he1]
      obtain ⟨s2, hs2⟩ : ∃ s : State,
          s = { st with regs := Function.update st.regs 14 ((edgeOf evs[j] : Fin m) : ℕ) } := ⟨_, rfl⟩
      have t2 := X_assign' (p := p) (ω := ω) (r := 14) eedge
      rw [← hs2] at t2
      have hm2 : s2.mem = st.mem := by rw [hs2]
      have hr2 : ∀ r, r ≠ 14 → s2.regs r = st.regs r := by
        intro r hr'; rw [hs2]; simp [Function.update_of_ne hr']
      have hreg2 : RegsPC n m K P A T ((edgeOf evs[j] : Fin m) : ℕ) s2.regs := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [hs2]; simp⟩ <;>
          rw [hr2 _ (by decide), hrr _ (by omega)] <;> assumption
      set S := runEvents G K PState.empty (evs.take j)
      set F := runFs G K initFs (evs.take j)
      have hRep : Rep G K S F := rep_runFs _ _ _ rep_init
      have henc2 : EncPC G K P A T S F s2.mem := by rw [hm2]; exact henc'
      have hkind : (Expr.load evAddr).eval w s2 = some (kindOf evs[j]) := by
        have : evAddr.eval w s2 = some (Ev + 2 * j) := by
          have e1 : 2 * j < 2 ^ w := by omega
          have e2 : Ev + 2 * j < 2 ^ w := by omega
          have h19' : s2.regs 19 = j := by rw [hr2 19 (by decide), h19]
          have h21' : s2.regs 21 = Ev := by rw [hr2 21 (by decide), r21]
          simp [evAddr, Expr.eval, BinOp.eval, h21', h19', e1, e2, hw2]
        rw [UFPC.load_eval this, hm2, hlo _ (by omega), hk1]
      -- after the event
      have fin : ∀ st3 : State, (∀ q', KeepPC q' → st3.regs q' = s2.regs q') →
          EncPC G K P A T (step G K S evs[j]) (fstep G K F evs[j]) st3.mem →
          (∀ c < T, st3.mem c = s2.mem c) →
          Triple w p ω (· = st3) (.assign 19 (.bin .add (.reg 19) (.const 1)))
            (fun o st => o = .normal ∧ I k st) 4 := by
        intro st3 hk3 he3 hlo3
        have h193 : st3.regs 19 = j := by
          rw [hk3 19 ⟨fun h => by simp only [Scr] at h; omega, by decide, by decide, by decide,
            by decide⟩, hr2 19 (by decide), h19]
        have einc : (Expr.bin .add (.reg 19) (.const 1)).eval w st3 = some (j + 1) := by
          have : j + 1 < 2 ^ w := by omega
          simp [Expr.eval, BinOp.eval, h193, this, hw1]
        refine triple_conseq (X_assign' einc) (fun _ h => h) ?_ (by simp [Expr.size])
        rintro o st' ⟨ho, rfl⟩
        refine ⟨ho, by omega, by simp; omega, fun r a b c => ?_, fun c hc => ?_, ?_⟩
        · simp only [Function.update_of_ne c]
          rw [hk3 r a, hr2 r b, hr r a b c]
        · simp only; rw [hlo3 c hc, hm2, hlo c hc]
        · simp only
          rw [show q - k = j + 1 by omega, runEvents_take_succ G K _ evs j hjq,
            runFs_take_succ G K _ evs j hjq]
          exact he3
      have hlowT : ∀ st3 : State, (∀ c < P, st3.mem c = s2.mem c ∨ T ≤ c) →
          ∀ c < T, st3.mem c = s2.mem c := fun st3 h c hc => by
        rcases h c (by omega) with h' | h'
        · exact h'
        · omega
      rw [List.getElem?_eq_getElem hjq]
      cases hev : evs[j] with
      | tree e =>
        rw [hev] at hkind hreg2
        have tt := treePC_triple (p := p) (ω := ω) s2 hL hreg2 hRep henc2
        refine triple_cost_mono (triple_seq t2 (triple_seq
          (X_condF' (by simpa [kindOf] using hkind) tt)
          (X_of' fun st3 ⟨hk3, hlo3, he3⟩ => fin st3 hk3 (hev ▸ he3) hlo3))) ?_
        simp only [evC, Expr.size, evAddr, edgeOf] at *
        have := Nat.zero_le K
        omega
      | occ e =>
        rw [hev] at hkind hreg2
        have tt := occPC_triple (p := p) (ω := ω) s2 hL hreg2 hRep henc2
        refine triple_cost_mono (triple_seq t2 (triple_seq
          (X_condT' (by simpa [kindOf] using hkind) one_ne_zero tt)
          (X_of' fun st3 ⟨hk3, hlo3, he3⟩ => fin st3 hk3 (hev ▸ he3) hlo3))) ?_
        simp only [evC, Expr.size, evAddr, edgeOf] at *
        have := Nat.zero_le K
        omega)
    q
  have hI0 : I q s1 := by
    refine ⟨le_rfl, by rw [hs1]; simp, fun r _ _ c => hr1 r c, fun c _ => by rw [hs1], ?_⟩
    rw [Nat.sub_self, List.take_zero]
    have : s1.mem = st0.mem := by rw [hs1]
    rw [this]; exact henc
  refine triple_cost_mono (triple_seq t1 (triple_conseq hloop (fun st h => h ▸ hI0) ?_ le_rfl)) ?_
  · rintro o st ⟨ho, -, -, -, -, he⟩
    rw [Nat.sub_zero, List.take_length] at he
    exact ⟨ho, he⟩
  · have hsum := sum_reflect_cost q
      (fun j => 42 * evC G K (runFs G K initFs (evs.take j)) evs[j]?) (165 * K + 66)
    have h' : ∑ k ∈ range q, (42 * evC G K (runFs G K initFs (evs.take (q - (k + 1))))
        evs[q - (k + 1)]? + (165 * K + 62) + (Expr.bin .lt (.reg 19) (.reg 20)).size + 1) =
        ∑ k ∈ range q, (42 * evC G K (runFs G K initFs (evs.take (q - (k + 1))))
        evs[q - (k + 1)]? + (165 * K + 66)) :=
      sum_congr rfl fun _ _ => by simp [Expr.size]; ring
    rw [h', hsum, costFs_eq_sum, mul_sum, ← hq]
    simp only [Expr.size]
    omega

end Run

/-! ### Initialisation -/

/-- Value written at address `x` of the forest region: the singleton forests. -/
def fv (P n x : ℕ) : ℕ := (if (x - P) % 2 = 0 then 1 else 0) * ((x - P) / 2 % n)

/-- Its expression (`17` the address). -/
def valPC : Expr :=
  .bin .mul (.bin .eq (.bin .mod (.bin .sub (.reg 17) (.reg 10)) (.const 2)) (.const 0))
    (.bin .mod (.bin .div (.bin .sub (.reg 17) (.reg 10)) (.const 2)) (.reg 0))

/-- Clear the flags and write the singleton forests. -/
def initPC : Stmt :=
  .seq (.seq (.assign 17 (.reg 13)) (.assign 18 (.bin .add (.reg 13) (.reg 1))))
    (.seq (fill (.const 0))
      (.seq (.seq (.assign 17 (.reg 12)) (.assign 18 (.bin .add (.reg 12)
          (.bin .mul (.reg 11) (.reg 1)))))
        (.seq (fill (.const 0))
          (.seq (.seq (.assign 17 (.reg 10)) (.assign 18 (.bin .add (.reg 10)
              (.bin .mul (.reg 11) (.bin .add (.reg 0) (.reg 0))))))
            (fill valPC)))))

/-- Memory after `initPC`. -/
def initMemPC (M : ℕ → ℕ) (n m K P A T : ℕ) : ℕ → ℕ :=
  fillMem (fillMem (fillMem M T (T + m) (fun _ => 0)) A (A + K * m) (fun _ => 0)) P
    (P + K * (n + n)) (fv P n)

section Init

variable {n m : ℕ} {K P A T : ℕ}

/-- The registers other than `17, 18` are those of `R`. -/
def Fr (R : ℕ → ℕ) (st : State) : Prop := ∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r

/-- Two assignments setting the fill bounds. -/
lemma boundsP {R M : ℕ → ℕ} {ea eb : Expr} {a b : ℕ}
    (ha : ∀ st : State, Fr R st → ea.eval w st = some a)
    (hb : ∀ st : State, Fr R st → eb.eval w st = some b) :
    Triple w p ω (fun st => Fr R st ∧ st.mem = M) (.seq (.assign 17 ea) (.assign 18 eb))
      (fun o st => o = .normal ∧ (Fr R st ∧ st.regs 18 = b ∧ st.regs 17 = a ∧ st.mem = M))
      (ea.size + eb.size + 3) := by
  refine X_of' fun st0 ⟨hF, hM⟩ => ?_
  obtain ⟨s1, hs1⟩ : ∃ s : State, s = { st0 with regs := Function.update st0.regs 17 a } :=
    ⟨_, rfl⟩
  have t1 := X_assign' (p := p) (ω := ω) (r := 17) (ha st0 hF)
  rw [← hs1] at t1
  have hF1 : Fr R s1 := fun r h17 h18 => by rw [hs1]; simp [Function.update_of_ne h17, hF r h17 h18]
  refine triple_conseq (triple_seq t1 (X_assign' (r := 18) (hb s1 hF1))) (fun _ h => h) ?_
    (by omega)
  rintro o st ⟨ho, rfl⟩
  refine ⟨ho, fun r h17 h18 => ?_, by simp, ?_, by rw [hs1]; exact hM⟩
  · simp only [Function.update_of_ne h18]; exact hF1 r h17 h18
  · simp only [Function.update_of_ne (show (17 : ℕ) ≠ 18 by decide)]; rw [hs1]; simp

/-- One fill phase. -/
lemma phaseP {R M : ℕ → ℕ} {val : Expr} {a b : ℕ} {f : ℕ → ℕ} (hw : 1 < 2 ^ w)
    (hb : b < 2 ^ w) (hab : a ≤ b)
    (hval : ∀ (st : State) (j : ℕ), Fr R st → st.regs 17 = j → a ≤ j → j < b →
      val.eval w st = some (f j)) :
    Triple w p ω (fun st => Fr R st ∧ st.regs 18 = b ∧ st.regs 17 = a ∧ st.mem = M) (fill val)
      (fun o st => o = .normal ∧ (Fr R st ∧ st.mem = fillMem M a b f))
      ((b - a) * (val.size + 11) + 4) :=
  triple_conseq (fill_triple (R := R) (M := M) hw hb hab hval) (fun _ h => h)
    (fun _ _ ⟨ho, hF, _, _, hm⟩ => ⟨ho, hF, hm⟩) le_rfl

theorem initPC_triple (st0 : State) (hL : LayoutPC w n m K P A T)
    (hreg : st0.regs 0 = n ∧ st0.regs 1 = m ∧ st0.regs 10 = P ∧ st0.regs 11 = K ∧
      st0.regs 12 = A ∧ st0.regs 13 = T) :
    Triple w p ω (· = st0) initPC
      (fun o st => o = .normal ∧ (∀ r, r ≠ 17 → r ≠ 18 → st.regs r = st0.regs r) ∧
        st.mem = initMemPC st0.mem n m K P A T)
      (12 * m + 12 * (K * m) + 26 * (K * (n + n)) + 60) := by
  obtain ⟨h0, h1, h10, h11, h12, h13⟩ := hreg
  obtain ⟨hTm, hTA, hAP, hPw, hKw⟩ := hL
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have b0 : 0 < 2 ^ w := by omega
  set R := st0.regs
  have gr : ∀ st : State, Fr R st → ∀ r, r ≠ 17 → r ≠ 18 → st.regs r = R r := fun st h => h
  have hKm : K * m < 2 ^ w := by omega
  have hKn : K * (n + n) < 2 ^ w := by omega
  set M1 := fillMem st0.mem T (T + m) (fun _ => 0)
  set M2 := fillMem M1 A (A + K * m) (fun _ => 0)
  have p1 := boundsP (w := w) (p := p) (ω := ω) (R := R) (M := st0.mem) (ea := .reg 13)
    (eb := .bin .add (.reg 13) (.reg 1)) (a := T) (b := T + m)
    (fun st h => by simp [Expr.eval, gr st h 13 (by decide) (by decide), h13])
    (fun st h => by
      have e : T + m < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, gr st h 13 (by decide) (by decide),
        gr st h 1 (by decide) (by decide), h13, h1, e])
  have f1 := phaseP (w := w) (p := p) (ω := ω) (R := R) (M := st0.mem) (val := .const 0)
    (a := T) (b := T + m) (f := fun _ => 0) hw1 (show T + m < 2 ^ w by omega) (by omega)
    (fun st j _ _ _ _ => by simp [Expr.eval, b0])
  have p2 := boundsP (w := w) (p := p) (ω := ω) (R := R) (M := M1) (ea := .reg 12)
    (eb := .bin .add (.reg 12) (.bin .mul (.reg 11) (.reg 1))) (a := A) (b := A + K * m)
    (fun st h => by simp [Expr.eval, gr st h 12 (by decide) (by decide), h12])
    (fun st h => by
      have e : A + K * m < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, gr st h 12 (by decide) (by decide),
        gr st h 11 (by decide) (by decide), gr st h 1 (by decide) (by decide), h12, h11, h1, e,
        hKm])
  have f2 := phaseP (w := w) (p := p) (ω := ω) (R := R) (M := M1) (val := .const 0)
    (a := A) (b := A + K * m) (f := fun _ => 0) hw1 (show A + K * m < 2 ^ w by omega) (by omega)
    (fun st j _ _ _ _ => by simp [Expr.eval, b0])
  have p3 := boundsP (w := w) (p := p) (ω := ω) (R := R) (M := M2) (ea := .reg 10)
    (eb := .bin .add (.reg 10) (.bin .mul (.reg 11) (.bin .add (.reg 0) (.reg 0))))
    (a := P) (b := P + K * (n + n))
    (fun st h => by simp [Expr.eval, gr st h 10 (by decide) (by decide), h10])
    (fun st h => by
      have e : P + K * (n + n) < 2 ^ w := by omega
      have e2 : n + n < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, gr st h 10 (by decide) (by decide),
        gr st h 11 (by decide) (by decide), gr st h 0 (by decide) (by decide), h10, h11, h0, e,
        e2, hKn])
  have f3 := phaseP (w := w) (p := p) (ω := ω) (R := R) (M := M2) (val := valPC)
    (a := P) (b := P + K * (n + n)) (f := fv P n) hw1 (show P + K * (n + n) < 2 ^ w by omega) (by omega)
    (fun st j h h17 hPj hj => by
      have r10 := gr st h 10 (by decide) (by decide)
      have r0 := gr st h 0 (by decide) (by decide)
      rw [h10] at r10
      rw [h0] at r0
      have e1 : j - P < 2 ^ w := by omega
      have e2 : (j - P) % 2 < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) e1
      have e3 : (j - P) / 2 < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) e1
      have e4 : (j - P) / 2 % n < 2 ^ w := lt_of_le_of_lt (Nat.mod_le _ _) e3
      by_cases hpar : (j - P) % 2 = 0
      · simp [valPC, fv, Expr.eval, BinOp.eval, h17, r10, r0, e1, e3, e4, hw2, hpar, b0, hw1]
      · simp [valPC, fv, Expr.eval, BinOp.eval, h17, r10, r0, e1, e2, e3, e4, hw2, hpar, b0])
  have hall := triple_seq p1 (triple_seq f1 (triple_seq p2 (triple_seq f2 (triple_seq p3 f3))))
  refine triple_cost_mono (triple_conseq hall (fun st h => ?_) ?_ le_rfl) ?_
  · subst h; exact ⟨fun r _ _ => rfl, rfl⟩
  · rintro o st ⟨ho, hF, hm⟩
    exact ⟨ho, hF, hm⟩
  · simp only [Expr.size, valPC]
    have : (T + m - T) = m := by omega
    have : (A + K * m - A) = K * m := by omega
    have : (P + K * (n + n) - P) = K * (n + n) := by omega
    simp only [*]
    omega

/-- The memory after `initPC` encodes the empty state and the singleton forests. -/
lemma encPC_init {G : Multigraph (Fin n) (Fin m)} {M : ℕ → ℕ} (hL : LayoutPC w n m K P A T)
    (hE : EdgesIn G M) :
    EncPC G K P A T PState.empty initFs (initMemPC M n m K P A T) := by
  obtain ⟨hTm, hTA, hAP, hPw, hKw⟩ := hL
  refine ⟨fun f => ?_, fun i hi f => ?_, fun f => ?_, fun j hj => ⟨fun z hz => ?_, fun z hz => ?_⟩⟩
  · have hf := f.2
    simp only [initMemPC, fillMem]
    split_ifs <;> first | omega | exact hE f
  · have hf := f.2
    have hb := blk_lt (m := m) hi hf
    simp only [initMemPC, fillMem, PState.empty, Finset.notMem_empty, iff_false]
    split_ifs <;> first | omega | simp
  · have hf := f.2
    simp only [initMemPC, fillMem, PState.empty, Finset.notMem_empty, iff_false]
    split_ifs <;> first | omega | simp
  · have hjK : j * (n + n) + (n + n) ≤ K * (n + n) := by
      have := Nat.mul_le_mul_right (n + n) (show j + 1 ≤ K from hj)
      rw [add_mul, one_mul] at this; exact this
    simp only [PF, blk, initMemPC, fillMem, initFs, UFPC.init, id]
    have hc1 : P ≤ P + j * (n + n) + (z + z) := by omega
    have hc2 : P + j * (n + n) + (z + z) < P + K * (n + n) := by omega
    simp only [hc1, hc2, and_self, ↓reduceIte]
    unfold fv
    have e1 : P + j * (n + n) + (z + z) - P = 2 * (j * n + z) := by ring_nf; omega
    rw [e1]
    simp [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), Nat.add_mod, Nat.mod_eq_of_lt hz]
  · have hjK : j * (n + n) + (n + n) ≤ K * (n + n) := by
      have := Nat.mul_le_mul_right (n + n) (show j + 1 ≤ K from hj)
      rw [add_mul, one_mul] at this; exact this
    simp only [RF, blk, initMemPC, fillMem, initFs, UFPC.init]
    have hc1 : P ≤ P + j * (n + n) + (z + z) + 1 := by omega
    have hc2 : P + j * (n + n) + (z + z) + 1 < P + K * (n + n) := by omega
    simp only [hc1, hc2, and_self, ↓reduceIte]
    unfold fv
    have e1 : P + j * (n + n) + (z + z) + 1 - P = 2 * (j * n + z) + 1 := by ring_nf; omega
    rw [e1]
    simp [Nat.add_mod]

end Init

end

end ExactMinCut.Section09.ProcessProgramPC

/-! ## The process program with compressed partitions -/

namespace ExactMinCut.Section09.ProcessProgramPCMain

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph
  ExactMinCut.Section08 ExactMinCut.Section08.StepProgram ExactMinCut.Section08.RunProgram
  ExactMinCut.Section09 ExactMinCut.Section09.EventGen ExactMinCut.Section09.CountSamplerProgram
  ExactMinCut.Section09.CountSampler ExactMinCut.Section09.CountSampler.Reader
  ExactMinCut.Section09.ProcessProgram ExactMinCut.Section09.ProcessProgramUF
  ExactMinCut.Probability ExactMinCut.Section05 Finset
open ExactMinCut.Section09.ProcessProgramPC (EncPC LayoutPC initPC runProgPC initMemPC
  initPC_triple runProgPC_triple encPC_init RunRegsPC)
open ExactMinCut.Section09.ProcessPC (Forests runFs initFs costFs Rep rep_runFs rep_init
  runFs_cost)
open scoped ENNReal NNReal

noncomputable section

variable {w : ℕ} {p : Program}

/-- The per-event cost constant: `84K(G n + 1) + 165K + 100`, i.e. `O(K log* n)`. -/
def evCostPC (n K : ℕ) : ℕ := 84 * K * (Model.Programs.UFPC.G n + 1) + 165 * K + 100

/-- The event-independent cost: `O(L + m + Km + Kn log* n)`. -/
def procConstPC (n m K L : ℕ) : ℕ :=
  127 * L + 12 * m + 12 * (K * m) + 52 * (K * n) + 84 * (K * n) * (Model.Programs.UFPC.G n + 1)
    + 200

/-- **Generation, initialisation and run with compressed partitions.** -/
theorem genRunPC_triple {n m : ℕ} [Nonempty (Fin m)] {ω : ℕ → Bool}
    (G : Multigraph (Fin n) (Fin m)) (S : Schedule (Fin m)) (h : List ℕ)
    {K P A T Ev H TO TL OR : ℕ} (st0 : State)
    (hw : 2 < 2 ^ w) (hL : LayoutPC w n m K P A T)
    (hEv : 2 * m ≤ Ev ∧ Ev + 2 * (evsOf S h).length ≤ T)
    (hreg : st0.regs 0 = n ∧ st0.regs 10 = P ∧ st0.regs 11 = K ∧ st0.regs 12 = A ∧
      st0.regs 13 = T)
    (hR : GenRegs m Ev h.length H TO TL OR st0.regs) (hE : EdgesIn G st0.mem)
    (hin : GenIn S h Ev H TO TL OR st0.mem) :
    Triple w p ω (· = st0) (.seq genProg (.seq initPC runProgPC))
      (fun o st => o = .normal ∧
        EncPC G K P A T (stOf G K S h) (runFs G K initFs (evsOf S h)) st.mem)
      (54 * h.length + 34 * (evsOf S h).length + 10 +
        (12 * m + 12 * (K * m) + 26 * (K * (n + n)) + 60 +
          (42 * costFs G K initFs (evsOf S h) + (evsOf S h).length * (165 * K + 66) + 8) + 1) +
        1) := by
  have hL' := hL
  obtain ⟨hTm, hTA, hAP, hPw, hKw⟩ := hL'
  obtain ⟨hmEv, hEvT⟩ := hEv
  have hW : Ev + 2 * (evsOf S h).length < 2 ^ w := by omega
  have t1 := genProg_triple (p := p) (ω := ω) st0 hw hW hR hin
  refine triple_seq t1 ?_
  intro st hB
  obtain ⟨h0, h10, h11, h12, h13⟩ := hreg
  obtain ⟨r1, r21, -⟩ := hR
  have hrB : ∀ r, ¬ EventGen.Scr r → st.regs r = st0.regs r := hB.1
  have ti := initPC_triple (p := p) (ω := ω) st hL
    ⟨by rw [hrB 0 (by simp [EventGen.Scr]), h0], by rw [hrB 1 (by simp [EventGen.Scr]), r1],
      by rw [hrB 10 (by simp [EventGen.Scr]), h10], by rw [hrB 11 (by simp [EventGen.Scr]), h11],
      by rw [hrB 12 (by simp [EventGen.Scr]), h12], by rw [hrB 13 (by simp [EventGen.Scr]), h13]⟩
  refine (triple_seq ti (Model.Programs.UFPC.X_of' fun st2 ⟨hr2, hm2⟩ => ?_)) st rfl
  have hE' : EdgesIn G st.mem := by
    intro j
    have hj := j.isLt
    rw [hB.2.2.1 _ (by omega), hB.2.2.1 _ (by omega)]
    exact hE j
  have hreg2 : RunRegsPC n m K P A T (evsOf S h).length Ev st2.regs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hr2 _ (by decide) (by decide)]
    · rw [hrB 0 (by simp [EventGen.Scr]), h0]
    · rw [hrB 1 (by simp [EventGen.Scr]), r1]
    · rw [hrB 10 (by simp [EventGen.Scr]), h10]
    · rw [hrB 11 (by simp [EventGen.Scr]), h11]
    · rw [hrB 12 (by simp [EventGen.Scr]), h12]
    · rw [hrB 13 (by simp [EventGen.Scr]), h13]
    · exact hB.2.1
    · rw [hrB 21 (by simp [EventGen.Scr]), r21]
  have hEv2 : EvIn Ev (evsOf S h) st2.mem := by
    intro i hi
    have e1 := hB.2.2.2 i hi
    rw [hm2]
    simp only [initMemPC, fillMem]
    split_ifs <;> omega
  have henc2 : EncPC G K P A T PState.empty initFs st2.mem := by
    rw [hm2]; exact encPC_init hL hE'
  have tr := runProgPC_triple (p := p) (ω := ω) G (evsOf S h) st2 hL ⟨hmEv, hEvT⟩ hreg2 hEv2
    henc2
  rw [stOf_eq_run]
  exact tr

/-- The registers set before generation (`Z` unused: `0`). -/
def procRegsPC (n m K P A T Ev L H TO TL OR : ℕ) : List (ℕ × ℕ) :=
  procRegsU n m K P 0 A T Ev L H TO TL OR

/-- **The slot process on the machine, compressed union–find partitions.** -/
def procProgPC (n m K P A T Ev L H TO TL OR : ℕ) : Stmt :=
  .seq slotsProg (.seq (setL (procRegsPC n m K P A T Ev L H TO TL OR))
    (.seq genProg (.seq initPC runProgPC)))

variable {n m : ℕ}

/-- **The compressed process program, one bit stream.** If the slot reader stops with counts `hs`
after `nb` bits and the events fit, `procProgPC` halts normally with a memory encoding the process
state `stOf G K S hs` and the forests after its events, at cost
`≤ 190 nb + evCostPC n K · |evsOf S hs| + procConstPC n m K L`. -/
theorem procPC_run [Nonempty (Fin m)] (hw : 2 ≤ w) (G : Multigraph (Fin n) (Fin m))
    (S : Schedule (Fin m)) {K P A T Ev L H TO TL OR Y : ℕ} {y d : ℕ → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k) {st0 : State} (hin : SlotIn L H Y y d st0)
    (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutPC w n m K P A T)
    (hsmall : ∀ x ∈ procRegsPC n m K P A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) {ω : ℕ → Bool} {hs : List ℕ}
    {nb : ℕ} (h : slotsReader y d L (shift st0.pos ω) = some (hs, nb)) (hn : nb + 2 < 2 ^ w)
    (hfit : Fits S Ev T hs) :
    ∃ st' c, Run w p (procProgPC n m K P A T Ev L H TO TL OR) st0 ω st' c ∧
      EncPC G K P A T (stOf G K S hs) (runFs G K initFs (evsOf S hs)) st'.mem ∧
      Rep G K (stOf G K S hs) (runFs G K initFs (evsOf S hs)) ∧
      c ≤ 190 * nb + (evsOf S hs).length * evCostPC n K + procConstPC n m K L := by
  have hw1 : 1 ≤ w := by omega
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  obtain ⟨st1, c1, hr1, hm1, hlen, -, -, hoth, hc1⟩ :=
    slots_run (p := p) hw1 hy hd hin h15 hHL hYL h hn
  have hbel : ∀ a, a < H → st1.mem a = st0.mem a := fun a ha =>
    hoth a (fun j _ => by omega)
  obtain ⟨hgen, hE⟩ := genIn_of hT hlen hbel hm1
  set q := (evsOf S hs).length with hq
  have tS := setL_triple (p := p) (ω := ω) (procRegsPC n m K P A T Ev L H TO TL OR) st1 hsmall
  have hrest : Triple w p ω (· = st1)
      (.seq (setL (procRegsPC n m K P A T Ev L H TO TL OR))
        (.seq genProg (.seq initPC runProgPC)))
      (fun o st => o = .normal ∧
        EncPC G K P A T (stOf G K S hs) (runFs G K initFs (evsOf S hs)) st.mem)
      (3 * 13 + 1 + (54 * hs.length + 34 * q + 10 +
        (12 * m + 12 * (K * m) + 26 * (K * (n + n)) + 60 +
          (42 * costFs G K initFs (evsOf S hs) + q * (165 * K + 66) + 8) + 1) + 1) + 1) := by
    refine triple_seq (M := fun st => st.mem = st1.mem ∧
        st.regs = setRegs st1.regs (procRegsPC n m K P A T Ev L H TO TL OR)) ?_ ?_
    · exact triple_conseq tS (fun _ h => h) (fun o st ⟨ho, hm, hr⟩ => ⟨ho, hm, hr⟩) le_rfl
    · rintro st2 ⟨hm2, hr2⟩
      have hreg : st2.regs 0 = n ∧ st2.regs 10 = P ∧ st2.regs 11 = K ∧
          st2.regs 12 = A ∧ st2.regs 13 = T := by
        rw [hr2]; simp [setRegs, procRegsPC, procRegsU]
      have hR : GenRegs m Ev hs.length H TO TL OR st2.regs := by
        rw [hr2, hlen]; simp [GenRegs, setRegs, procRegsPC, procRegsU]
      have t := genRunPC_triple (p := p) (ω := ω) G S hs st2 (by omega) hLay
        ⟨by have := hT.edgeLay; have := hT.cntLay; omega, hfit⟩ hreg hR
        (hm2 ▸ hE) (hm2 ▸ hgen)
      exact t st2 rfl
  obtain ⟨k2, o2, st2, c2, he2, ⟨rfl, henc⟩, hc2⟩ := hrest st1 rfl
  have hRep : Rep G K (stOf G K S hs) (runFs G K initFs (evsOf S hs)) := by
    rw [stOf_eq_run]; exact rep_runFs _ _ _ rep_init
  refine ⟨st2, c1 + c2 + 1, Run.seq hr1 ⟨k2, he2⟩, henc, hRep, ?_⟩
  have hcost := (runFs_cost (G := G) (K := K) (evsOf S hs)).2
  rw [hlen] at hc2
  simp only [evCostPC, procConstPC]
  set g := Model.Programs.UFPC.G n + 1
  have e1 : 2 * K * (q + n) * g = 2 * (K * g) * q + 2 * (K * n) * g := by ring
  rw [← hq, e1] at hcost
  have e2 : q * (84 * K * g + 165 * K + 100) = 84 * (K * g) * q + q * (165 * K + 66) + 34 * q := by
    ring
  have e3 : 84 * (K * n) * g = 42 * (2 * (K * n) * g) := by ring
  have e4 : 26 * (K * (n + n)) = 52 * (K * n) := by ring
  rw [e2, e3]
  rw [e4] at hc2
  nlinarith

section Main

variable [Nonempty (Fin m)] (G : Multigraph (Fin n) (Fin m)) (S : Schedule (Fin m))
  {K P A T Ev L H TO TL OR Y : ℕ} {y d : ℕ → ℝ}

/-- **Law of the compressed process program.** As `procUF_law`: for every property `Q` of slot
histories, `E_slot[Q ∧ Fits] ≤ P[E_Q] + P[Bad]`, `P[E_Q] ≤ E_slot[Q]`, and
`P[Bad] ≤ ∑_{k<L} (9 y_k/d_k + 11)/(2^w − 2)`; on `E_Q` the memory encodes the process state of the
slot history and forests representing its connectivity. -/
theorem procPC_law (hw : 2 ≤ w) (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k) {st0 : State}
    (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutPC w n m K P A T)
    (hsmall : ∀ x ∈ procRegsPC n m K P A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) (Q : List ℕ → Prop) :
    let E : Set (ℕ → Bool) := {ω | ∃ st' c,
      Run w p (procProgPC n m K P A T Ev L H TO TL OR) st0 ω st' c ∧
        ∃ hs nb, slotsReader y d L (shift st0.pos ω) = some (hs, nb) ∧ Q hs ∧
          EncPC G K P A T (stOf G K S hs) (runFs G K initFs (evsOf S hs)) st'.mem ∧
          Rep G K (stOf G K S hs) (runFs G K initFs (evsOf S hs))}
    let bad := CountSamplerProgram.Bad (slotsReader y d L) st0.pos (2 ^ w - 2)
    Probability.Ex (hist (slotLawS S) L)
        (fun hs => ({hs | Q hs ∧ Fits S Ev T hs} : Set _).indicator 1 hs) ≤
        coins E + coins bad ∧
      coins E ≤ Probability.Ex (hist (slotLawS S) L)
        (fun hs => ({hs | Q hs} : Set _).indicator 1 hs) ∧
      coins bad ≤ (∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) /
        ((2 ^ w - 2 : ℕ) : ℝ≥0∞) := by
  intro E bad
  have hlaw : (slotsReader y d L).HasLaw (hist (slotLawS S) L) := slots_slotLawS S hy hd hm L
  refine ⟨?_, ?_, (slotsProg_law (p := p) S hw hy hd hm hin h15 hHL hYL []).2.2⟩
  · rw [← coins_outSet hlaw st0.pos (fun hs => Q hs ∧ Fits S Ev T hs)]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le E bad)
    obtain ⟨hs, nb, h, hP, hfit⟩ := hω
    by_cases hlt : nb < 2 ^ w - 2
    · left
      obtain ⟨st', c, hr, henc, hrep, -⟩ := procPC_run (p := p) hw G S hy hd hin h15 hT hLay
        hsmall hHL hYL h (by omega) hfit
      exact ⟨st', c, hr, hs, nb, h, hP, henc, hrep⟩
    · right
      show ((2 ^ w - 2 : ℕ) : ℝ≥0∞) ≤ (slotsReader y d L).bits (shift st0.pos ω)
      rw [bits_of_some h]
      exact_mod_cast (not_lt.1 hlt)
  · rw [← coins_outSet hlaw st0.pos Q]
    refine measure_mono fun ω hω => ?_
    obtain ⟨st', c, -, hs, nb, h, hP, -⟩ := hω
    exact ⟨hs, nb, h, hP⟩

/-- **Expected operation count of the compressed process program**, on the event that the sampler
reads fewer than `2^w − 2` bits and the events fit: `190·E[bits] + evCostPC · E[#events] +
procConstPC`, with `E[#events] = ∑_{k<L}(trLen_k + mean_k)` (`Ex_len_evsOf`). The per-event
constant is `O(K log* n)` (`evCostPC`, `G n ≤ s(n)`), against `O(K log n)` for `procUF_cost`. -/
theorem procPC_cost (hw : 2 ≤ w) (hy : ∀ k, 0 ≤ y k) (hd : ∀ k, 0 < d k)
    (hm : ∀ k, (S.mean (slotBatch (E := Fin m) k) (slotEdge k) : ℝ) = y k / d k) {st0 : State}
    (hin : SlotIn L H Y y d st0) (h15 : st0.regs 15 = 0) (hT : TabIn G S L Ev H TO TL OR st0.mem)
    (hLay : LayoutPC w n m K P A T)
    (hsmall : ∀ x ∈ procRegsPC n m K P A T Ev L H TO TL OR, x.2 < 2 ^ w)
    (hHL : H + L < 2 ^ w) (hYL : Y + (L + L) + 1 < 2 ^ w) :
    let good : Set (ℕ → Bool) := {ω | ∃ hs nb, slotsReader y d L (shift st0.pos ω) =
      some (hs, nb) ∧ nb < 2 ^ w - 2 ∧ Fits S Ev T hs}
    ∫⁻ ω, good.indicator (haltCost w p (procProgPC n m K P A T Ev L H TO TL OR) st0) ω ∂coins ≤
      190 * (∑ k ∈ Finset.range L, (9 * ENNReal.ofReal (y k / d k) + 11)) +
        ((evCostPC n K : ℕ) : ℝ≥0∞) *
          ∑ k ∈ range L, (((trLen S k : ℕ) : ℝ≥0∞) +
            ENNReal.ofReal (S.mean (slotBatch (E := Fin m) k) (slotEdge k))) +
        ((procConstPC n m K L : ℕ) : ℝ≥0∞) := by
  intro good
  rw [← Ex_len_evsOf S L]
  have hlaw : (slotsReader y d L).HasLaw (hist (slotLawS S) L) := slots_slotLawS S hy hd hm L
  set R := slotsReader y d L
  set C : ℝ≥0∞ := ((evCostPC n K : ℕ) : ℝ≥0∞)
  set D : ℝ≥0∞ := ((procConstPC n m K L : ℕ) : ℝ≥0∞)
  set g := outFun R st0.pos (fun hs => ((evsOf S hs).length : ℝ≥0∞))
  have hpt : ∀ ω, good.indicator (haltCost w p (procProgPC n m K P A T Ev L H TO TL OR) st0) ω ≤
      190 * R.bits (shift st0.pos ω) + C * g ω + D := by
    intro ω
    by_cases hg : ω ∈ good
    · rw [Set.indicator_of_mem hg]
      obtain ⟨hs, nb, h, hlt, hfit⟩ := hg
      have h4 : 4 ≤ 2 ^ w := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      obtain ⟨st', c, ⟨k, he⟩, -, -, hc⟩ := procPC_run (p := p) hw G S hy hd hin h15 hT hLay
        hsmall hHL hYL h (by omega) hfit
      rw [haltCost_eq he, bits_of_some h, show g ω = _ from outFun_eq h]
      have : (c : ℝ≥0∞) ≤ ((190 * nb + (evsOf S hs).length * evCostPC n K +
          procConstPC n m K L : ℕ) : ℝ≥0∞) := by exact_mod_cast hc
      refine this.trans (le_of_eq ?_)
      simp only [C, D]; push_cast; ring
    · rw [Set.indicator_of_notMem hg]; exact bot_le
  have hmb : Measurable fun ω => R.bits (shift st0.pos ω) :=
    (measurable_bits hlaw.1).comp (measurable_shift st0.pos)
  have hmg : Measurable g := measurable_outFun hlaw.1 st0.pos _
  calc ∫⁻ ω, good.indicator (haltCost w p (procProgPC n m K P A T Ev L H TO TL OR) st0) ω ∂coins
      ≤ ∫⁻ ω, (190 * R.bits (shift st0.pos ω) + C * g ω + D) ∂coins := lintegral_mono hpt
    _ = 190 * EBits R + C * Probability.Ex (hist (slotLawS S) L)
          (fun hs => ((evsOf S hs).length : ℝ≥0∞)) + D := by
      rw [lintegral_add_right _ measurable_const,
        lintegral_add_left (hmb.const_mul _) _, lintegral_const_mul _ hmb,
        lintegral_const_mul _ hmg, lintegral_shift st0.pos (measurable_bits hlaw.1),
        lintegral_outFun hlaw st0.pos]
      simp [EBits]
    _ ≤ _ := by
      gcongr
      exact EBits_slotsReader hy hd L

end Main

end

end ExactMinCut.Section09.ProcessProgramPCMain

import Mathlib
import ExactMinCut.Model.Programs.KKTMachine

/-!
# The KKT recursion on the machine, part 2: flag loops and sampling

* `mapProg op m A Bb O`: `O[k] := op(A[k], Bb[k])` for `k < m`, with a frame for every address
  outside `[O, O + m)` (`mapProg_triple`). Instances: union (`.or`), difference (`.lt` with the
  removed set first), copy (`.or` of an array with itself) and the empty set (`.lt` of an array with
  itself).
* `sampProg m Y1 O`: one fair bit per edge, `O[k] := Y1[k] · bit_k` (`sampProg_triple`): the
  written set is exactly `Y1.filter (fun k => ω (pos + k))` and the stream position advances by `m`.
-/

namespace ExactMinCut.Model.Programs.KKTMachine

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset

noncomputable section

/-- `A + reg 50`. -/
def cA (A : ℕ) : Expr := .bin .add (.const A) (.reg 50)

/-- One step of a flag loop. -/
def mapBody (op : BinOp) (A Bb O : ℕ) : Stmt :=
  .seq (.store (cA O) (.bin op (.load (cA A)) (.load (cA Bb))))
    (.assign 50 (.bin .add (.reg 50) (.const 1)))

/-- **A flag loop.** -/
def mapProg (op : BinOp) (m A Bb O : ℕ) : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 51 (.const m))
    (.loop (.bin .lt (.reg 50) (.reg 51)) (mapBody op A Bb O)))

/-- One step of the sampling loop. -/
def sampBody (Y1 O : ℕ) : Stmt :=
  .seq (.flip 52) (.seq (.store (cA O) (.bin .mul (.load (cA Y1)) (.reg 52)))
    (.assign 50 (.bin .add (.reg 50) (.const 1))))

/-- **The sampling loop.** -/
def sampProg (m Y1 O : ℕ) : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 51 (.const m))
    (.loop (.bin .lt (.reg 50) (.reg 51)) (sampBody Y1 O)))

/-- The cost bound of a flag loop or the sampling loop. -/
def mapC (m : ℕ) : ℕ := m * 30 + 20

section Loops

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma cA_ev (st : State) {A k : ℕ} (h50 : st.regs 50 = k) (hA : A + k < 2 ^ w) :
    (cA A).eval w st = some (A + k) := by
  have : A < 2 ^ w := by omega
  simp [cA, Expr.eval, BinOp.eval, h50, hA, this]

/-- The invariant of a flag loop. -/
def MJ (op : BinOp) (m A Bb O : ℕ) (S0 : State) (k : ℕ) (st : State) : Prop :=
  st.regs 50 = k ∧ st.regs 51 = m ∧ k ≤ m ∧
    (∀ j < k, st.mem (O + j) = op.eval (S0.mem (A + j)) (S0.mem (Bb + j))) ∧
    (∀ x, (x < O ∨ O + m ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧ st.pos = S0.pos

theorem mapBody_T {op : BinOp} {m A Bb O : ℕ} {S0 : State} (hO : O + m + 2 < 2 ^ w)
    (hA : A + m < 2 ^ w) (hB : Bb + m < 2 ^ w) (dA : Disj A m O m) (dB : Disj Bb m O m)
    (hv : ∀ j < m, op.eval (S0.mem (A + j)) (S0.mem (Bb + j)) < 2 ^ w) (k : ℕ) (hk : k < m) :
    Triple w p ω (MJ op m A Bb O S0 k) (mapBody op A Bb O)
      (fun o st => o = .normal ∧ MJ op m A Bb O S0 (k + 1) st) 20 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h50, h51, hkm, hW, hF, hR, hP⟩ := hst
  have hw0 : w ≠ 0 := by rintro rfl; simp at hO
  unfold Disj at dA dB
  have ra : st.mem (A + k) = S0.mem (A + k) := hF _ (by omega)
  have rb : st.mem (Bb + k) = S0.mem (Bb + k) := hF _ (by omega)
  have ea := cA_ev (w := w) st h50 (show A + k < 2 ^ w by omega)
  have eb := cA_ev (w := w) st h50 (show Bb + k < 2 ^ w by omega)
  have eo := cA_ev (w := w) st h50 (show O + k < 2 ^ w by omega)
  have ev : (Expr.bin op (.load (cA A)) (.load (cA Bb))).eval w st =
      some (op.eval (S0.mem (A + k)) (S0.mem (Bb + k))) := by
    rw [KKTFull.eval_bin op st (KKTFull.eval_load st ea) (KKTFull.eval_load st eb)
      (by rw [ra, rb]; exact hv k hk), ra, rb]
  refine triple_cost_mono (CCLin.T_seq
    (st₁ := { st with mem := Function.update st.mem (O + k) (op.eval (S0.mem (A + k))
      (S0.mem (Bb + k))), touched := st.touch (O + k) }) (CCLin.T_store eo ev)
    (CCLin.T_fin (CCLin.T_assign (v := k + 1) ?_) ?_)) ?_
  · have : k + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, h50, this, hw0]
  · refine ⟨rfl, by simp, by simp [h51], by omega, fun j hj => ?_, fun x hx => ?_, hR, hP⟩
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega)]; exact hW j hj
      · simp
    · dsimp only
      rw [Function.update_of_ne (by omega)]; exact hF x hx
  · simp [cA, Expr.size]

/-- **A flag loop.** -/
theorem mapProg_triple {op : BinOp} {m A Bb O : ℕ} (S0 : State) (hO : O + m + 2 < 2 ^ w)
    (hA : A + m < 2 ^ w) (hB : Bb + m < 2 ^ w) (dA : Disj A m O m) (dB : Disj Bb m O m)
    (hv : ∀ j < m, op.eval (S0.mem (A + j)) (S0.mem (Bb + j)) < 2 ^ w) :
    Triple w p ω (· = S0) (mapProg op m A Bb O)
      (fun o st => o = .normal ∧
        (∀ j < m, st.mem (O + j) = op.eval (S0.mem (A + j)) (S0.mem (Bb + j))) ∧
        (∀ x, (x < O ∨ O + m ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos)
      (mapC m) := by
  have hw1 : 1 < 2 ^ w := by omega
  have cm : m < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := MJ op m A Bb O S0) (r := 50)
    (rb := 51) (N := m) (body := mapBody op A Bb O) (b := 20) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => mapBody_T hO hA hB dA dB hv j hj)
  refine Boruvka.lift fun st hst => ?_
  subst hst
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := m) (by simp [Expr.eval, cm]))
      (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ⟨ho, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩) le_rfl))) ?_
  · subst hx
    exact ⟨by simp, by simp, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl, rfl⟩
  · simp [Expr.size, mapC]; omega

/-- The invariant of the sampling loop. -/
def SJ (m Y1 O : ℕ) (S0 : State) (k : ℕ) (st : State) : Prop :=
  st.regs 50 = k ∧ st.regs 51 = m ∧ k ≤ m ∧ st.pos = S0.pos + k ∧
    (∀ j < k, st.mem (O + j) = S0.mem (Y1 + j) * (if ω (S0.pos + j) then 1 else 0)) ∧
    (∀ x, (x < O ∨ O + m ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem

theorem sampBody_T {m Y1 O : ℕ} {S0 : State} (hO : O + m + 2 < 2 ^ w)
    (hY : Y1 + m < 2 ^ w) (dY : Disj Y1 m O m) (hv : ∀ j < m, S0.mem (Y1 + j) ≤ 1) (k : ℕ)
    (hk : k < m) :
    Triple w p ω (SJ (ω := ω) m Y1 O S0 k) (sampBody Y1 O)
      (fun o st => o = .normal ∧ SJ (ω := ω) m Y1 O S0 (k + 1) st) 20 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h50, h51, hkm, hpos, hW, hF, hR⟩ := hst
  have hw0 : w ≠ 0 := by rintro rfl; simp at hO
  have hw0' : 0 < w := Nat.pos_of_ne_zero hw0
  unfold Disj at dY
  set bv : ℕ := if ω st.pos then 1 else 0 with hbv
  set st1 : State := { st with regs := Function.update st.regs 52 bv, pos := st.pos + 1 }
    with hst1
  have flipT : Triple w p ω (· = st) (.flip 52) (fun o x => o = .normal ∧ x = st1) 1 :=
    triple_conseq (triple_flip 52 hw0' _) (fun x hx => by subst hx; exact ⟨rfl, rfl⟩)
      (fun _ _ h => h) le_rfl
  have r50 : st1.regs 50 = k := by simp [hst1, h50]
  have r52 : st1.regs 52 = bv := by simp [hst1]
  have ry : st1.mem (Y1 + k) = S0.mem (Y1 + k) := hF _ (by omega)
  have ey := cA_ev (w := w) st1 r50 (show Y1 + k < 2 ^ w by omega)
  have eo := cA_ev (w := w) st1 r50 (show O + k < 2 ^ w by omega)
  have hb1 : bv ≤ 1 := by simp only [hbv]; split_ifs <;> omega
  have ev : (Expr.bin .mul (.load (cA Y1)) (.reg 52)).eval w st1 =
      some (S0.mem (Y1 + k) * bv) := by
    have h1 := hv k hk
    have : S0.mem (Y1 + k) * bv < 2 ^ w := by
      calc _ ≤ 1 * 1 := Nat.mul_le_mul h1 hb1
        _ < 2 ^ w := by omega
    rw [KKTFull.eval_bin .mul st1 (KKTFull.eval_load st1 ey)
      (show (Expr.reg 52).eval w st1 = some bv by simp [Expr.eval, r52])
      (by rw [ry]; exact this), ry]
    rfl
  refine triple_cost_mono (CCLin.T_seq flipT (CCLin.T_seq
    (st₁ := { st1 with mem := Function.update st1.mem (O + k) (S0.mem (Y1 + k) * bv),
                       touched := st1.touch (O + k) }) (CCLin.T_store eo ev)
    (CCLin.T_fin (CCLin.T_assign (v := k + 1) ?_) ?_))) ?_
  · have : k + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, r50, this, hw0]
  · refine ⟨rfl, by simp [hst1], by simp [hst1, h51], by omega, by simp [hst1, hpos]; omega,
      fun j hj => ?_, fun x hx => ?_, by simp [hst1, hR]⟩
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega)]; exact hW j hj
      · simp [hbv, hpos]
    · dsimp only
      rw [Function.update_of_ne (by omega)]; exact hF x hx
  · simp [cA, Expr.size]

/-- **The sampling loop.** -/
theorem sampProg_triple {m Y1 O : ℕ} (S0 : State) (hO : O + m + 2 < 2 ^ w)
    (hY : Y1 + m < 2 ^ w) (dY : Disj Y1 m O m) (hv : ∀ j < m, S0.mem (Y1 + j) ≤ 1) :
    Triple w p ω (· = S0) (sampProg m Y1 O)
      (fun o st => o = .normal ∧
        (∀ j < m, st.mem (O + j) = S0.mem (Y1 + j) * (if ω (S0.pos + j) then 1 else 0)) ∧
        (∀ x, (x < O ∨ O + m ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos + m)
      (mapC m) := by
  have hw1 : 1 < 2 ^ w := by omega
  have cm : m < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := SJ (ω := ω) m Y1 O S0)
    (r := 50) (rb := 51) (N := m) (body := sampBody Y1 O) (b := 20) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => sampBody_T hO hY dY hv j hj)
  refine Boruvka.lift fun st hst => ?_
  subst hst
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := m) (by simp [Expr.eval, cm]))
      (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ⟨ho, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2, h.2.2.2.1⟩) le_rfl))) ?_
  · subst hx
    exact ⟨by simp, by simp, Nat.zero_le _, by simp, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl⟩
  · simp [Expr.size, mapC]; omega

end Loops

/-! ### Flag-set instances -/

section Sets

variable {m : ℕ}

lemma ind_le (P : Prop) [Decidable P] : (if P then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega

lemma or_ind (P Q : Prop) [Decidable P] [Decidable Q] :
    BinOp.eval .or (if P then 1 else 0) (if Q then 1 else 0) = if P ∨ Q then 1 else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [BinOp.eval, hp, hq]

lemma lt_ind (P Q : Prop) [Decidable P] [Decidable Q] :
    BinOp.eval .lt (if P then 1 else 0) (if Q then 1 else 0) = if Q ∧ ¬P then 1 else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [BinOp.eval, hp, hq]

lemma flags_union {A Bb : ℕ} {X X' : Finset (Fin m)} {M M' : ℕ → ℕ} (hX : FlagsAt A X M)
    (hX' : FlagsAt Bb X' M) {O : ℕ}
    (h : ∀ j < m, M' (O + j) = BinOp.eval .or (M (A + j)) (M (Bb + j))) :
    FlagsAt O (X ∪ X') M' := by
  intro k; rw [h k k.2, hX k, hX' k, or_ind]; simp [mem_union]

lemma flags_diff {A Bb : ℕ} {X X' : Finset (Fin m)} {M M' : ℕ → ℕ} (hX : FlagsAt A X M)
    (hX' : FlagsAt Bb X' M) {O : ℕ}
    (h : ∀ j < m, M' (O + j) = BinOp.eval .lt (M (A + j)) (M (Bb + j))) :
    FlagsAt O (X' \ X) M' := by
  intro k; rw [h k k.2, hX k, hX' k, lt_ind]; simp [mem_sdiff]

lemma flags_sample {Y1 : ℕ} {X : Finset (Fin m)} {M M' : ℕ → ℕ} (hX : FlagsAt Y1 X M)
    {O : ℕ} (c : ℕ → Bool)
    (h : ∀ j < m, M' (O + j) = M (Y1 + j) * (if c j then 1 else 0)) :
    FlagsAt O (X.filter fun k => c k) M' := by
  intro k; rw [h k k.2, hX k]
  by_cases a : k ∈ X <;> by_cases b : c k <;> simp [a, b, mem_filter]

lemma flags_le {F : ℕ} {X : Finset (Fin m)} {M : ℕ → ℕ} (hX : FlagsAt F X M) :
    ∀ j < m, M (F + j) ≤ 1 := by
  intro j hj; rw [hX ⟨j, hj⟩]; exact ind_le _

lemma or_lt {F F' : ℕ} {X X' : Finset (Fin m)} {M : ℕ → ℕ} (hX : FlagsAt F X M)
    (hX' : FlagsAt F' X' M) {w : ℕ} (hw : 1 < 2 ^ w) :
    ∀ j < m, BinOp.eval .or (M (F + j)) (M (F' + j)) < 2 ^ w := by
  intro j hj; rw [hX ⟨j, hj⟩, hX' ⟨j, hj⟩, or_ind]; split_ifs <;> omega

lemma lt_lt {F F' : ℕ} {X X' : Finset (Fin m)} {M : ℕ → ℕ} (hX : FlagsAt F X M)
    (hX' : FlagsAt F' X' M) {w : ℕ} (hw : 1 < 2 ^ w) :
    ∀ j < m, BinOp.eval .lt (M (F + j)) (M (F' + j)) < 2 ^ w := by
  intro j hj; rw [hX ⟨j, hj⟩, hX' ⟨j, hj⟩, lt_ind]; split_ifs <;> omega

end Sets

end

end ExactMinCut.Model.Programs.KKTMachine

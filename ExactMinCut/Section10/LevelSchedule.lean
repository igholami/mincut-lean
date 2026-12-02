import Mathlib
import ExactMinCut.Section10.LevelMerge2
import ExactMinCut.Section10.LevelTables3

/-!
# Level schedule: from the tie groups to the merge loop's inputs

`LevelTables3.tie_groups` writes, for every group start `i` (sorted position where the denominator
changes), the position `i` at `SA + gc ds (i+1)` (groups numbered from `1`). The merge loop of
`LevelMerge2` reads group `g` (numbered from `0`) through `SA + g + 1 → OA + · → TD + ·`, and its
hypotheses `Hyp` ask that the `g`-th entry of the group-time list `L` be `1024K / dg g`.

* `gc_starts_get` (combinatorics of `starts = (range k).filter bnd`): the `g`-th start `i` has group
  number `gc ds (i+1) = g + 1`; `length_starts`: there are `gc ds k` groups.
* `Lgrp_get`: `(Lgrp ds k T)[g] = T / ds (starts[g])`.
* `tie_tables` (**tie tables = merge inputs**): from the memory `tie_groups` leaves, with
  `posf g = starts[g]`, `ef g = mem (OA + posf g)`, `dg g = ds (posf g)`, the five table fields of
  `LevelMerge2.Hyp` hold for `L = Lgrp ds k (1024K)`: `L.length = G`, `L[g] = 1024K / dg g`,
  `0 < dg g`, `mem (SA+g+1) = posf g`, `mem (OA + posf g) = ef g`, `rmem (TD + ef g) = dg g`.
* `tbProg`, `tb_run`: the constant `Tb D E0 K = 2^{E0}·((1024K·2D)·1)` of the merge loop, computed
  from the real `1` (real register `11`) with real additions only (`mulP`, then `dblP`), into real
  register `22`.

Not covered here: the per-batch tables (`TO`/`TL`, slot means) from the merge records, and the
proof that the full chain `priProg; tau; sort; tie; merge; tables` establishes `levelStop`'s input
conditions.
-/

namespace ExactMinCut.Section10.LevelSchedule

open ExactMinCut.Model ExactMinCut.Section09.CountSamplerProgram ExactMinCut.Section09.GridProgram
open ExactMinCut.Section10.LevelTables3 ExactMinCut.Section10.LevelMerge
  ExactMinCut.Section10.LevelMerge2

noncomputable section

/-! ## Combinatorics of the group starts -/

section Starts

/-- The length of a filtered range is the card of the filtered `Finset.range`. -/
lemma length_filter_range (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ((List.range k).filter (fun i => decide (P i))).length = ((Finset.range k).filter P).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases hk : P k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), Finset.card_insert_of_notMem (by simp)]; simp [hk]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]; simp [hk]

/-- For a filtered range, the `g`-th element `x` has exactly `g + 1` elements of the filter in
`[0, x]`. -/
lemma filter_range_get (P : ℕ → Prop) [DecidablePred P] :
    ∀ (k g : ℕ) (hg : g < ((List.range k).filter (fun i => decide (P i))).length),
      ((Finset.range (((List.range k).filter (fun i => decide (P i)))[g] + 1)).filter P).card
        = g + 1 ∧ P (((List.range k).filter (fun i => decide (P i)))[g]) := by
  intro k
  induction k with
  | zero => intro g hg; simp at hg
  | succ k ih =>
    intro g hg
    have hsplit : (List.range (k + 1)).filter (fun i => decide (P i)) =
        (List.range k).filter (fun i => decide (P i)) ++
          (if P k then [k] else []) := by
      rw [List.range_succ, List.filter_append]
      by_cases hk : P k <;> simp [hk]
    by_cases hlt : g < ((List.range k).filter (fun i => decide (P i))).length
    · have e : ((List.range (k + 1)).filter (fun i => decide (P i)))[g] =
          ((List.range k).filter (fun i => decide (P i)))[g] := by
        simp only [hsplit]
        exact List.getElem_append_left hlt
      rw [e]
      exact ih g hlt
    · have hk : P k := by
        by_contra hk
        simp [hsplit, hk] at hg
        exact hlt hg
      have hlen : ((List.range (k + 1)).filter (fun i => decide (P i))).length =
          ((List.range k).filter (fun i => decide (P i))).length + 1 := by
        simp [hsplit, hk]
      have hg' : g = ((List.range k).filter (fun i => decide (P i))).length := by omega
      have e : ((List.range (k + 1)).filter (fun i => decide (P i)))[g] = k := by
        simp only [hsplit, hk, ite_true]
        rw [List.getElem_append_right (by omega)]
        simp [hg']
      rw [e]
      refine ⟨?_, hk⟩
      rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left_of_eq_true _ _ (eq_true hk),
        Finset.card_insert_of_notMem (by simp), ← length_filter_range]
      omega


variable {ds : ℕ → ℝ} {k : ℕ}

/-- The number of group starts below `k` is `gc ds k`. -/
lemma length_starts : (starts ds k).length = gc ds k := by
  unfold starts gc
  classical
  convert length_filter_range (bnd ds) k

lemma starts_get_lt {g : ℕ} (hg : g < (starts ds k).length) : (starts ds k)[g] < k := by
  have := List.getElem_mem hg
  exact (mem_starts.1 this).1

/-- **The `g`-th start has group number `g + 1`.** -/
lemma gc_starts_get {g : ℕ} (hg : g < (starts ds k).length) :
    gc ds ((starts ds k)[g] + 1) = g + 1 ∧ bnd ds ((starts ds k)[g]) := by
  classical
  have h := filter_range_get (bnd ds) k g (by simpa only [starts] using hg)
  unfold starts gc
  constructor
  · convert h.1 using 2
  · convert h.2 using 2

/-- `(Lgrp ds k T)[g] = T / ds (starts[g])`. -/
lemma Lgrp_get {T : ℝ} {g : ℕ} (hg : g < (Lgrp ds k T).length) :
    (Lgrp ds k T)[g] = T / ds ((starts ds k)[g]'(by simpa [Lgrp] using hg)) := by
  simp [Lgrp]

lemma length_Lgrp {T : ℝ} : (Lgrp ds k T).length = gc ds k := by
  simp [Lgrp, length_starts]

end Starts

/-! ## The tie tables are the merge loop's group inputs -/

section Tables

/-- The merge loop's group functions read off the tie tables. -/
def posf (ds : ℕ → ℝ) (k : ℕ) (g : ℕ) : ℕ :=
  if h : g < (starts ds k).length then (starts ds k)[g] else 0

/-- **Tie tables = merge inputs.** From any memory with the tie pass's group-start table
(`hSA`, as `LevelTables3.tie_groups` leaves it) and the sorted denominators (`hds`), the group
functions `posf`, `ef g = mem (OA + posf g)`, `dg g = ds (posf g)` satisfy the five table fields of
`LevelMerge2.Hyp` for `L = Lgrp ds k (1024K)` with `G = gc ds k` groups. -/
theorem tie_tables {ds : ℕ → ℝ} {k OA TD SA K : ℕ} {mem : ℕ → ℕ} {rmem : ℕ → ℝ}
    (hSA : ∀ i, i < k → bnd ds i → mem (SA + gc ds (i + 1)) = i)
    (hds : ∀ r, r < k → rmem (TD + mem (OA + r)) = ds r)
    (hpos : ∀ r, r < k → 0 < ds r) :
    let L := Lgrp ds k (1024 * (K : ℝ))
    let ef := fun g => mem (OA + posf ds k g)
    let dg := fun g => ds (posf ds k g)
    L.length = gc ds k ∧
    (∀ g (h : g < L.length), L[g] = 1024 * (K : ℝ) / dg g) ∧
    (∀ g, g < gc ds k → 0 < dg g) ∧
    (∀ g, g < gc ds k → mem (SA + g + 1) = posf ds k g) ∧
    (∀ g, g < gc ds k → mem (OA + posf ds k g) = ef g) ∧
    (∀ g, g < gc ds k → rmem (TD + ef g) = dg g) ∧
    (∀ g, g < gc ds k → posf ds k g < k) := by
  intro L ef dg
  have hlenS : ∀ g, g < gc ds k → g < (starts ds k).length := fun g hg => by
    rwa [length_starts]
  have hposf : ∀ g (hg : g < gc ds k), posf ds k g = (starts ds k)[g]'(hlenS g hg) := by
    intro g hg; simp [posf, hlenS g hg]
  have hlt : ∀ g, g < gc ds k → posf ds k g < k := fun g hg => by
    rw [hposf g hg]; exact starts_get_lt _
  refine ⟨length_Lgrp, fun g h => ?_, fun g hg => hpos _ (hlt g hg), fun g hg => ?_,
    fun g _ => rfl, fun g hg => hds _ (hlt g hg), hlt⟩
  · have hg : g < gc ds k := by rwa [length_Lgrp] at h
    simp only [dg]
    rw [Lgrp_get h, hposf g hg]
  · have hgS := hlenS g hg
    obtain ⟨hgc, hb⟩ := gc_starts_get hgS
    have := hSA _ (starts_get_lt hgS) hb
    rw [hgc] at this
    rw [hposf g hg, ← this, Nat.add_assoc]

end Tables

/-! ## The constant `Tb` of the merge loop -/

section Tb

variable {w : ℕ} {p : Program}

/-- `rreg 22 := 2^{E0}·(N·rreg 11)`, with real additions only. -/
def tbProg (N E0 : ℕ) : Stmt :=
  .seq (.rassign 10 (.reg 11)) <| .seq (.assign 36 (.const N)) <| .seq mulP <|
  .seq (.rassign 22 (.reg 15)) <| .seq (.assign 41 (.const E0)) (dblP 22 40 41)

/-- **The constant `Tb`.** From the real `1` in real register `11`, `tbProg` leaves
`2^{E0}·N` in real register `22`; memory, real memory and the stream position are unchanged. -/
theorem tb_run (hw : 1 ≤ w) {ω : ℕ → Bool} {N E0 : ℕ} (hN : N < 2 ^ w) (hE : E0 < 2 ^ w)
    (st : State) (h11 : st.rregs 11 = 1) :
    ∃ st' c, Run w p (tbProg N E0) st ω st' c ∧ st'.rregs 22 = 2 ^ E0 * (N : ℝ) ∧
      st'.pos = st.pos ∧ st'.mem = st.mem ∧ st'.rmem = st.rmem ∧
      c ≤ 13 * N + 13 * E0 + 40 := by
  set a1 : State := { st with rregs := Function.update st.rregs 10 1 } with ha1
  have q1 : Run w p (.rassign 10 (.reg 11)) st ω a1 2 := by
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 10) (ω := ω) (st := st)
      (e := .reg 11) (v := 1) (by simp [RExpr.eval, h11])
  set a2 : State := { a1 with regs := Function.update a1.regs 36 N } with ha2
  have q2 : Run w p (.assign 36 (.const N)) a1 ω a2 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 36) (ω := ω) (st := a1)
      (e := .const N) (v := N) (by simp [Expr.eval, hN])
  obtain ⟨a3, c3, q3, h15, hp3, hm3, hrm3, -, hrr3, hc3⟩ :=
    mulP_run (p := p) (ω := ω) (K := N) (U := 1) hw hN a2 (by simp [a2]) (by simp [a2, a1])
  set a4 : State := { a3 with rregs := Function.update a3.rregs 22 (N : ℝ) } with ha4
  have q4 : Run w p (.rassign 22 (.reg 15)) a3 ω a4 2 := by
    simpa [RExpr.size] using Run.rassign (w := w) (p := p) (r := 22) (ω := ω) (st := a3)
      (e := .reg 15) (v := (N : ℝ)) (by simp [RExpr.eval, h15])
  set a5 : State := { a4 with regs := Function.update a4.regs 41 E0 } with ha5
  have q5 : Run w p (.assign 41 (.const E0)) a4 ω a5 2 := by
    simpa [Expr.size] using Run.assign (w := w) (p := p) (r := 41) (ω := ω) (st := a4)
      (e := .const E0) (v := E0) (by simp [Expr.eval, hE])
  obtain ⟨a6, c6, q6, h22, hp6, hm6, hrm6, -, -, hc6⟩ :=
    dblP_run (p := p) (ω := ω) (ra := 22) (rc := 40) (rt := 41) (S := E0) (x := (N : ℝ)) hw
      (by norm_num) hE a5 (by simp [a5]) (by simp [a5, a4])
  refine ⟨a6, _, q1.seq (q2.seq (q3.seq (q4.seq (q5.seq q6)))), h22,
    by rw [hp6]; simp [a5, a4, hp3, a2, a1], by rw [hm6]; simp [a5, a4, hm3, a2, a1],
    by rw [hrm6]; simp [a5, a4, hrm3, a2, a1], by omega⟩

/-- `tbProg` with `N = 1024K·2D` computes the merge loop's constant `Tb D E0 K`. -/
theorem tb_run_Tb (hw : 1 ≤ w) {ω : ℕ → Bool} {D E0 K : ℕ} (hN : 1024 * K * (2 * D) < 2 ^ w)
    (hE : E0 < 2 ^ w) (st : State) (h11 : st.rregs 11 = 1) :
    ∃ st' c, Run w p (tbProg (1024 * K * (2 * D)) E0) st ω st' c ∧
      st'.rregs 22 = Tb D E0 K ∧ st'.pos = st.pos ∧ st'.mem = st.mem ∧ st'.rmem = st.rmem ∧
      c ≤ 13 * (1024 * K * (2 * D)) + 13 * E0 + 40 := by
  obtain ⟨st', c, q, h22, h1, h2, h3, h4⟩ := tb_run (p := p) (ω := ω) hw hN hE st h11
  exact ⟨st', c, q, by rw [h22, Tb], h1, h2, h3, h4⟩

end Tb

end

end ExactMinCut.Section10.LevelSchedule

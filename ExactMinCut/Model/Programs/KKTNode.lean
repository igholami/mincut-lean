import Mathlib
import ExactMinCut.Model.Programs.KKTMachine2

/-!
# Compacted edge lists for the KKT node: list-filter passes on the machine

The compacted-list design of the KKT node (`KKTList.lean`) stores each node's edges as a list of
word triples `(u, v, id)` at `B + 3i, B + 3i + 1, B + 3i + 2`. This file verifies the two list
passes every node uses, each in time linear in the list length:

* `filtProg pre O M`: a generic **filter-append** loop. For `k < M` it runs a stage `pre` that puts
  a keep bit in register 53 and a triple in registers 54–56, then appends the triple at
  `O + 3·c` and advances the count `c` (register 57) by the keep bit. `filtProg_triple`: the first
  `c` triples at `O` are exactly `kept kb tr M`, the list of the kept triples in order, and nothing
  outside `[O, O + 3M)` changes.
* `sampList`: the stage flips one fair bit per listed edge and keeps the edge on heads
  (`sampList_triple`): the output list is `(List.range M).filterMap` of the edges whose bit is
  `ω (pos + j)`, and the stream position advances by `M`. This is the KKT sample of a node's list.
* `compList`: the stage relabels both ends by a label array and keeps the edge iff the new ends
  differ (`compList_triple`): the output is the contracted list with its loops removed, which is
  the child list after a Borůvka contraction.

Both passes cost `O(M)`.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Model.Programs
open ExactMinCut.Model.Programs.KKTFull (eval_bin eval_load eval_const)
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### Lists of triples in memory -/

/-- The address of component `t` of triple `i` of a list at `B`. -/
def ad (B i t : ℕ) : ℕ := B + (3 * i + t)

/-- Triple `i` of a list at `B`. -/
def entry (mem : ℕ → ℕ) (B i : ℕ) : ℕ × ℕ × ℕ :=
  (mem (ad B i 0), mem (ad B i 1), mem (ad B i 2))

/-- The first `c` triples of a list at `B`. -/
def listAt (mem : ℕ → ℕ) (B c : ℕ) : List (ℕ × ℕ × ℕ) :=
  List.ofFn (fun i : Fin c => entry mem B i)

/-- The kept triples after `k` steps of a filter pass. -/
def kept (kb : ℕ → ℕ) (tr : ℕ → ℕ × ℕ × ℕ) (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range k).filterMap (fun j => if kb j = 1 then some (tr j) else none)

lemma kept_zero (kb : ℕ → ℕ) (tr : ℕ → ℕ × ℕ × ℕ) : kept kb tr 0 = [] := by simp [kept]

lemma kept_succ (kb : ℕ → ℕ) (tr : ℕ → ℕ × ℕ × ℕ) (k : ℕ) :
    kept kb tr (k + 1) = kept kb tr k ++ (if kb k = 1 then [tr k] else []) := by
  simp only [kept, List.range_succ, List.filterMap_append]
  split_ifs with h <;> simp [h]

lemma kept_length_le (kb : ℕ → ℕ) (tr : ℕ → ℕ × ℕ × ℕ) (k : ℕ) :
    (kept kb tr k).length ≤ k := by
  simpa [kept] using List.length_filterMap_le
    (fun j => if kb j = 1 then some (tr j) else none) (List.range k)

lemma listAt_zero (mem : ℕ → ℕ) (B : ℕ) : listAt mem B 0 = [] := by simp [listAt]

lemma listAt_succ (mem : ℕ → ℕ) (B c : ℕ) :
    listAt mem B (c + 1) = listAt mem B c ++ [entry mem B c] := by
  unfold listAt
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

lemma listAt_congr {m1 m2 : ℕ → ℕ} {B c : ℕ}
    (h : ∀ i < c, ∀ t ≤ 2, m1 (ad B i t) = m2 (ad B i t)) : listAt m1 B c = listAt m2 B c := by
  unfold listAt
  congr 1
  funext i
  simp only [entry]
  rw [h i i.2 0 (by norm_num), h i i.2 1 (by norm_num), h i i.2 2 (by norm_num)]

/-! ### Address expressions -/

/-- `B + (3 · reg r + t)`. -/
def aT (B r t : ℕ) : Expr :=
  .bin .add (.const B) (.bin .add (.bin .mul (.const 3) (.reg r)) (.const t))

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma aT_ev (st : State) {B r t c : ℕ} (h : st.regs r = c) (ht : t ≤ 2)
    (hb : B + 3 * c + 3 < 2 ^ w) : (aT B r t).eval w st = some (ad B c t) := by
  have h3 := eval_const (w := w) st (show 3 < 2 ^ w by omega)
  have hr : (Expr.reg r).eval w st = some c := by simp [Expr.eval, h]
  have m := eval_bin .mul st h3 hr (show BinOp.eval .mul 3 c < 2 ^ w by
    simp only [BinOp.eval]; omega)
  have ht' := eval_const (w := w) st (show t < 2 ^ w by omega)
  have a := eval_bin .add st m ht' (show BinOp.eval .add (BinOp.eval .mul 3 c) t < 2 ^ w by
    simp only [BinOp.eval]; omega)
  have hB := eval_const (w := w) st (show B < 2 ^ w by omega)
  have r' := eval_bin .add st hB a (show BinOp.eval .add B (BinOp.eval .add
    (BinOp.eval .mul 3 c) t) < 2 ^ w by simp only [BinOp.eval]; omega)
  simpa [aT, ad, BinOp.eval] using r'

/-! ### The generic filter-append loop -/

/-- Append the triple in registers 54–56 at `O + 3·reg 57`, add the keep bit (register 53) to
the count, and advance the index (register 50). -/
def tailS (O : ℕ) : Stmt :=
  .seq (.store (aT O 57 0) (.reg 54)) (.seq (.store (aT O 57 1) (.reg 55))
    (.seq (.store (aT O 57 2) (.reg 56))
      (.seq (.assign 57 (.bin .add (.reg 57) (.reg 53)))
        (.assign 50 (.bin .add (.reg 50) (.const 1))))))

/-- **The filter-append loop.** -/
def filtProg (pre : Stmt) (O M : ℕ) : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 51 (.const M)) (.seq (.assign 57 (.const 0))
    (.loop (.bin .lt (.reg 50) (.reg 51)) (.seq pre (tailS O)))))

/-- The loop invariant after `k` steps. -/
def FJ (O M d : ℕ) (kb : ℕ → ℕ) (tr : ℕ → ℕ × ℕ × ℕ) (S0 : State) (k : ℕ) (st : State) :
    Prop :=
  st.regs 50 = k ∧ st.regs 51 = M ∧ k ≤ M ∧ st.pos = S0.pos + d * k ∧
    st.regs 57 = (kept kb tr k).length ∧
    listAt st.mem O (kept kb tr k).length = kept kb tr k ∧
    (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem

/-- The specification of a stage: from every invariant state at step `k` it reaches a definite
state carrying the keep bit `kb k` and the triple `tr k`, touching only registers other than 50,
51, 57, no memory, and advancing the stream by `d`. -/
def PreSpec (w : ℕ) (p : Program) (ω : ℕ → Bool) (pre : Stmt) (O M d Bp : ℕ) (kb : ℕ → ℕ)
    (tr : ℕ → ℕ × ℕ × ℕ) (S0 : State) : Prop :=
  ∀ k < M, ∀ st, FJ O M d kb tr S0 k st → ∃ st',
    Triple w p ω (· = st) pre (fun o x => o = .normal ∧ x = st') Bp ∧
    st'.regs 53 = kb k ∧ st'.regs 54 = (tr k).1 ∧ st'.regs 55 = (tr k).2.1 ∧
    st'.regs 56 = (tr k).2.2 ∧ st'.regs 50 = k ∧ st'.regs 51 = M ∧ st'.regs 57 = st.regs 57 ∧
    st'.mem = st.mem ∧ st'.rmem = st.rmem ∧ st'.pos = st.pos + d

theorem body_T {pre : Stmt} {O M d Bp : ℕ} {kb : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ} {S0 : State}
    (hO : O + 3 * M + 3 < 2 ^ w) (hkb : ∀ k, kb k ≤ 1)
    (hpre : PreSpec w p ω pre O M d Bp kb tr S0) (k : ℕ) (hk : k < M) :
    Triple w p ω (FJ O M d kb tr S0 k) (.seq pre (tailS O))
      (fun o st => o = .normal ∧ FJ O M d kb tr S0 (k + 1) st) (Bp + 60) := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨st', hT, h53, h54, h55, h56, h50, h51, h57, hm, hr, hp⟩ := hpre k hk st hst
  obtain ⟨g50, g51, gkM, gpos, g57, glist, gF, gR⟩ := hst
  have hw0 : w ≠ 0 := by rintro rfl; simp at hO
  set c := (kept kb tr k).length with hc
  have hck : c ≤ k := kept_length_le kb tr k
  have q57 : st'.regs 57 = c := h57.trans g57
  set t1 := (tr k).1
  set t2 := (tr k).2.1
  set t3 := (tr k).2.2
  -- the three stores
  set s1 : State := { st' with mem := Function.update st'.mem (ad O c 0) t1,
                               touched := st'.touch (ad O c 0) } with hs1
  set s2 : State := { s1 with mem := Function.update s1.mem (ad O c 1) t2,
                              touched := s1.touch (ad O c 1) } with hs2
  set s3 : State := { s2 with mem := Function.update s2.mem (ad O c 2) t3,
                              touched := s2.touch (ad O c 2) } with hs3
  set s4 : State := { s3 with regs := Function.update s3.regs 57 (c + kb k) } with hs4
  set s5 : State := { s4 with regs := Function.update s4.regs 50 (k + 1) } with hs5
  have hb : O + 3 * c + 3 < 2 ^ w := by omega
  have e1 : (aT O 57 0).eval w st' = some (ad O c 0) := aT_ev st' q57 (by norm_num) hb
  have e2 : (aT O 57 1).eval w s1 = some (ad O c 1) := aT_ev s1 (by simp [hs1, q57])
    (by norm_num) hb
  have e3 : (aT O 57 2).eval w s2 = some (ad O c 2) := aT_ev s2 (by simp [hs2, hs1, q57])
    (by norm_num) hb
  have v1 : (Expr.reg 54).eval w st' = some t1 := by simp [Expr.eval, h54, t1]
  have v2 : (Expr.reg 55).eval w s1 = some t2 := by simp [Expr.eval, hs1, h55, t2]
  have v3 : (Expr.reg 56).eval w s2 = some t3 := by simp [Expr.eval, hs2, hs1, h56, t3]
  have r57 : s3.regs 57 = c := by simp [hs3, hs2, hs1, q57]
  have r53 : s3.regs 53 = kb k := by simp [hs3, hs2, hs1, h53]
  have e4 : (Expr.bin .add (.reg 57) (.reg 53)).eval w s3 = some (c + kb k) := by
    have : c + kb k < 2 ^ w := by have := hkb k; omega
    simp [Expr.eval, BinOp.eval, r57, r53, this]
  have r50 : s4.regs 50 = k := by simp [hs4, hs3, hs2, hs1, h50]
  have e5 : (Expr.bin .add (.reg 50) (.const 1)).eval w s4 = some (k + 1) := by
    have : k + 1 < 2 ^ w := by omega
    have h1 : (1 : ℕ) < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, r50, this, h1]
  refine triple_cost_mono (CCLin.T_seq hT (CCLin.T_seq (CCLin.T_store e1 v1)
    (CCLin.T_seq (CCLin.T_store e2 v2) (CCLin.T_seq (CCLin.T_store e3 v3)
      (CCLin.T_seq (CCLin.T_assign e4) (CCLin.T_fin (CCLin.T_assign e5) ?_)))))) ?_
  · -- the invariant at `k + 1`
    have mem5 : s5.mem = Function.update (Function.update (Function.update st.mem
        (ad O c 0) t1) (ad O c 1) t2) (ad O c 2) t3 := by
      simp [hs5, hs4, hs3, hs2, hs1, hm]
    have far : ∀ x, (x < ad O c 0) → s5.mem x = st.mem x := by
      intro x hx
      rw [mem5, Function.update_of_ne (by simp [ad] at hx ⊢; omega),
        Function.update_of_ne (by simp [ad] at hx ⊢; omega),
        Function.update_of_ne (by simp [ad] at hx ⊢; omega)]
    have pre_eq : listAt s5.mem O c = listAt st.mem O c :=
      listAt_congr fun i hi t ht => far _ (by simp [ad]; omega)
    have ent : entry s5.mem O c = tr k := by
      simp only [entry, mem5]
      have d01 : ad O c 0 ≠ ad O c 1 := by simp [ad]
      have d02 : ad O c 0 ≠ ad O c 2 := by simp [ad]
      have d12 : ad O c 1 ≠ ad O c 2 := by simp [ad]
      rw [Function.update_of_ne d02, Function.update_of_ne d01, Function.update_self,
        Function.update_of_ne d12, Function.update_self, Function.update_self]
    have hkk : kept kb tr (k + 1) = kept kb tr k ++ (if kb k = 1 then [tr k] else []) :=
      kept_succ kb tr k
    refine ⟨rfl, by simp, by simp [h51], by omega, ?_, ?_, ?_, ?_,
      ?_⟩
    · show st'.pos = S0.pos + d * (k + 1)
      rw [hp, gpos]; ring
    · rw [show s5.regs 57 = c + kb k by simp [hs5, hs4], hkk]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hkb k) with h0 | h1
      · simp [h0, hc]
      · simp [h1, hc]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hkb k) with h0 | h1
      · have e : kept kb tr (k + 1) = kept kb tr k := by rw [hkk, h0]; simp
        rw [e, ← hc, pre_eq, glist]
      · have e : kept kb tr (k + 1) = kept kb tr k ++ [tr k] := by rw [hkk, h1]; simp
        rw [e, List.length_append, List.length_singleton, ← hc, listAt_succ, pre_eq, glist, ent]
    · intro x hx
      rw [mem5]
      have hx0 : x ≠ ad O c 0 := by simp [ad]; omega
      have hx1 : x ≠ ad O c 1 := by simp [ad]; omega
      have hx2 : x ≠ ad O c 2 := by simp [ad]; omega
      rw [Function.update_of_ne hx2, Function.update_of_ne hx1, Function.update_of_ne hx0]
      exact gF x hx
    · simp [hr, gR]
  · simp [Expr.size, aT]

/-- **The filter-append loop.** From a start state `S0`, if every step's stage meets its
specification, the loop halts with the first `c` triples at `O` equal to the kept list, the count
in register 57, the stream advanced by `d·M` and no memory changed outside `[O, O + 3M)`. -/
theorem filtProg_triple {pre : Stmt} {O M d Bp : ℕ} {kb : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ}
    (S0 : State) (hO : O + 3 * M + 3 < 2 ^ w) (hkb : ∀ k, kb k ≤ 1)
    (hpre : ∀ S, S.mem = S0.mem → S.rmem = S0.rmem → S.pos = S0.pos →
      PreSpec w p ω pre O M d Bp kb tr S) :
    Triple w p ω (· = S0) (filtProg pre O M)
      (fun o st => o = .normal ∧ st.regs 57 = (kept kb tr M).length ∧
        listAt st.mem O (kept kb tr M).length = kept kb tr M ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos + d * M)
      (M * (Bp + 64) + 20) := by
  have hw1 : 1 < 2 ^ w := by omega
  have cm : M < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  set S1 : State := { st with regs := Function.update st.regs 50 0 } with hS1
  set S2 : State := { S1 with regs := Function.update S1.regs 51 M } with hS2
  set S3 : State := { S2 with regs := Function.update S2.regs 57 0 } with hS3
  have hP := hpre S3 (by simp [hS3, hS2, hS1]) (by simp [hS3, hS2, hS1])
    (by simp [hS3, hS2, hS1])
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := FJ O M d kb tr S3) (r := 50) (rb := 51) (N := M) (body := .seq pre (tailS O))
    (b := Bp + 60) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => body_T hO hkb hP j hj)
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := M) (by simp [Expr.eval, cm]))
      (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
        (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ?_) le_rfl)))) ?_
  · subst hx
    refine ⟨?_, ?_, Nat.zero_le _, ?_, ?_, ?_, fun _ _ => rfl, rfl⟩
    all_goals simp [hS3, hS2, hS1, kept_zero, listAt_zero]
  · obtain ⟨_, _, _, hpos, h57, hlist, hF, hR⟩ := h
    refine ⟨ho, h57, hlist, fun x hx => by rw [hF x hx], by rw [hR], by rw [hpos]⟩
  · simp [Expr.size]; nlinarith

end

/-! ### The sampling stage -/

section Samp

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Flip the edge's bit into register 53 and load triple `reg 50` of the list at `L`. -/
def sampPre (L : ℕ) : Stmt :=
  .seq (.flip 53) (.seq (.assign 54 (.load (aT L 50 0)))
    (.seq (.assign 55 (.load (aT L 50 1))) (.assign 56 (.load (aT L 50 2)))))

/-- **The sampling pass.** -/
def sampList (L O M : ℕ) : Stmt := filtProg (sampPre L) O M

theorem sampPre_spec {L O M : ℕ} (S0 : State) (hO : O + 3 * M + 3 < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M)) :
    PreSpec w p ω (sampPre L) O M 1 40 (fun j => if ω (S0.pos + j) then 1 else 0)
      (fun j => entry S0.mem L j) S0 := by
  intro k hk st hst
  obtain ⟨g50, g51, gkM, gpos, g57, glist, gF, gR⟩ := hst
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hO
    · exact h
  unfold Disj at dLO
  have rd : ∀ t ≤ 2, st.mem (ad L k t) = S0.mem (ad L k t) := fun t ht =>
    gF _ (by simp [ad]; omega)
  set bit : ℕ := if ω st.pos then 1 else 0 with hbit
  set s1 : State := { st with regs := Function.update st.regs 53 bit, pos := st.pos + 1 }
    with hs1
  set s2 : State := { s1 with regs := Function.update s1.regs 54 (S0.mem (ad L k 0)) } with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 55 (S0.mem (ad L k 1)) } with hs3
  set s4 : State := { s3 with regs := Function.update s3.regs 56 (S0.mem (ad L k 2)) } with hs4
  have hb : L + 3 * k + 3 < 2 ^ w := by omega
  have flipT : Triple w p ω (· = st) (.flip 53) (fun o x => o = .normal ∧ x = s1) 1 :=
    triple_conseq (triple_flip 53 hw0 _) (fun x hx => by subst hx; exact ⟨rfl, rfl⟩)
      (fun _ _ h => h) le_rfl
  have l1 : (Expr.load (aT L 50 0)).eval w s1 = some (S0.mem (ad L k 0)) := by
    rw [eval_load s1 (aT_ev s1 (by simp [hs1, g50]) (by norm_num) hb)]
    simpa [hs1] using rd 0 (by norm_num)
  have l2 : (Expr.load (aT L 50 1)).eval w s2 = some (S0.mem (ad L k 1)) := by
    rw [eval_load s2 (aT_ev s2 (by simp [hs2, hs1, g50]) (by norm_num) hb)]
    simpa [hs2, hs1] using rd 1 (by norm_num)
  have l3 : (Expr.load (aT L 50 2)).eval w s3 = some (S0.mem (ad L k 2)) := by
    rw [eval_load s3 (aT_ev s3 (by simp [hs3, hs2, hs1, g50]) (by norm_num) hb)]
    simpa [hs3, hs2, hs1] using rd 2 (by norm_num)
  refine ⟨s4, triple_cost_mono (CCLin.T_seq flipT (CCLin.T_seq (CCLin.T_assign l1)
      (CCLin.T_seq (CCLin.T_assign l2) (CCLin.T_assign l3)))) ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
  · simp [Expr.size, aT]
  · simp [hs4, hs3, hs2, hs1, hbit, gpos]
  · simp [hs4, hs3, hs2, hs1, entry]
  · simp [hs4, hs3, hs2, hs1, entry]
  · simp [hs4, hs3, hs2, hs1, entry]
  · simp [hs4, hs3, hs2, hs1, g50]
  · simp [hs4, hs3, hs2, hs1, g51]
  · simp [hs4, hs3, hs2, hs1]
  · simp [hs4, hs3, hs2, hs1]
  · simp [hs4, hs3, hs2, hs1]
  · simp [hs4, hs3, hs2, hs1]

/-- **The sampling pass.** The output list at `O` (length in register 57) is the input list at `L`
restricted to the edges whose fair bit came up heads, in order; the stream advances by `M`. -/
theorem sampList_triple {L O M : ℕ} (S0 : State) (hO : O + 3 * M + 3 < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M)) :
    Triple w p ω (· = S0) (sampList L O M)
      (fun o st => o = .normal ∧
        st.regs 57 = ((List.range M).filterMap fun j =>
          if ω (S0.pos + j) then some (entry S0.mem L j) else none).length ∧
        listAt st.mem O (st.regs 57) = (List.range M).filterMap (fun j =>
          if ω (S0.pos + j) then some (entry S0.mem L j) else none) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos + M)
      (M * (40 + 64) + 20) := by
  have hk : ∀ j, (if ω (S0.pos + j) then 1 else 0) ≤ 1 := fun j => by split_ifs <;> omega
  have key : ∀ j, ((if (if ω (S0.pos + j) then 1 else 0) = 1 then some (entry S0.mem L j)
      else none) : Option _) = if ω (S0.pos + j) then some (entry S0.mem L j) else none := by
    intro j; split_ifs <;> simp_all
  have hk' : kept (fun j => if ω (S0.pos + j) then 1 else 0) (fun j => entry S0.mem L j) M =
      (List.range M).filterMap (fun j =>
        if ω (S0.pos + j) then some (entry S0.mem L j) else none) := by
    simp only [kept, key]
  have h := filtProg_triple (p := p) (ω := ω) (pre := sampPre L) (d := 1) (Bp := 40) S0 hO hk
    (fun S hm hr hp => by
      have := sampPre_spec (p := p) (ω := ω) (O := O) S hO hL dLO
      rw [hp, hm] at this
      exact this)
  refine triple_conseq h (fun _ h => h) (fun o st ⟨ho, h57, hl, hF, hR, hP⟩ => ?_) le_rfl
  rw [hk'] at h57 hl
  exact ⟨ho, h57, by rw [h57]; exact hl, hF, hR, by rw [hP]; ring⟩

end Samp

/-! ### The compaction stage -/

section Comp

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `P + reg 58`. -/
def aP (P : ℕ) : Expr := .bin .add (.const P) (.reg 58)

/-- Relabel both ends of triple `reg 50` of the list at `L` by the labels at `P`, keep the id, and
set the keep bit iff the new ends differ. -/
def compPre (L P : ℕ) : Stmt :=
  .seq (.assign 58 (.load (aT L 50 0))) (.seq (.assign 54 (.load (aP P)))
    (.seq (.assign 58 (.load (aT L 50 1))) (.seq (.assign 55 (.load (aP P)))
      (.seq (.assign 56 (.load (aT L 50 2)))
        (.assign 53 (.bin .sub (.const 1) (.bin .eq (.reg 54) (.reg 55))))))))

/-- **The compaction pass.** -/
def compList (L P O M : ℕ) : Stmt := filtProg (compPre L P) O M

/-- The relabelled triple. -/
def relab (mem : ℕ → ℕ) (L P j : ℕ) : ℕ × ℕ × ℕ :=
  (mem (P + mem (ad L j 0)), mem (P + mem (ad L j 1)), mem (ad L j 2))

/-- The keep bit: the relabelled ends differ. -/
def keepB (mem : ℕ → ℕ) (L P j : ℕ) : ℕ :=
  1 - (if mem (P + mem (ad L j 0)) = mem (P + mem (ad L j 1)) then 1 else 0)

theorem compPre_spec {L P O M n : ℕ} (S0 : State) (hO : O + 3 * M + 3 < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (hP : P + n < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M))
    (dPO : Disj P n O (3 * M))
    (hu : ∀ j < M, S0.mem (ad L j 0) < n ∧ S0.mem (ad L j 1) < n) :
    PreSpec w p ω (compPre L P) O M 0 60 (keepB S0.mem L P) (relab S0.mem L P) S0 := by
  intro k hk st hst
  obtain ⟨g50, g51, gkM, gpos, g57, glist, gF, gR⟩ := hst
  have hw0 : w ≠ 0 := by rintro rfl; simp at hO
  unfold Disj at dLO dPO
  have rd : ∀ t ≤ 2, st.mem (ad L k t) = S0.mem (ad L k t) := fun t ht =>
    gF _ (by simp [ad]; omega)
  obtain ⟨hu0, hu1⟩ := hu k hk
  set u := S0.mem (ad L k 0)
  set v := S0.mem (ad L k 1)
  have rdP : ∀ x < n, st.mem (P + x) = S0.mem (P + x) := fun x hx => gF _ (by omega)
  have hb : L + 3 * k + 3 < 2 ^ w := by omega
  set lu := S0.mem (P + u)
  set lv := S0.mem (P + v)
  set s1 : State := { st with regs := Function.update st.regs 58 u } with hs1
  set s2 : State := { s1 with regs := Function.update s1.regs 54 lu } with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 58 v } with hs3
  set s4 : State := { s3 with regs := Function.update s3.regs 55 lv } with hs4
  set s5 : State := { s4 with regs := Function.update s4.regs 56 (S0.mem (ad L k 2)) }
    with hs5
  set kv : ℕ := 1 - (if lu = lv then 1 else 0) with hkv
  set s6 : State := { s5 with regs := Function.update s5.regs 53 kv } with hs6
  have l1 : (Expr.load (aT L 50 0)).eval w st = some u := by
    rw [eval_load st (aT_ev st g50 (by norm_num) hb)]; simp [rd 0 (by norm_num), u]
  have l2 : (Expr.load (aP P)).eval w s1 = some lu := by
    have : (aP P).eval w s1 = some (P + u) := by
      have hc := eval_const (w := w) s1 (show P < 2 ^ w by omega)
      have hr : (Expr.reg 58).eval w s1 = some u := by simp [Expr.eval, hs1]
      simpa [aP, BinOp.eval] using eval_bin .add s1 hc hr (by simp only [BinOp.eval]; omega)
    rw [eval_load s1 this]; simp [hs1, rdP u hu0, lu]
  have l3 : (Expr.load (aT L 50 1)).eval w s2 = some v := by
    rw [eval_load s2 (aT_ev s2 (by simp [hs2, hs1, g50]) (by norm_num) hb)]
    simp [hs2, hs1, rd 1 (by norm_num), v]
  have l4 : (Expr.load (aP P)).eval w s3 = some lv := by
    have : (aP P).eval w s3 = some (P + v) := by
      have hc := eval_const (w := w) s3 (show P < 2 ^ w by omega)
      have hr : (Expr.reg 58).eval w s3 = some v := by simp [Expr.eval, hs3]
      simpa [aP, BinOp.eval] using eval_bin .add s3 hc hr (by simp only [BinOp.eval]; omega)
    rw [eval_load s3 this]; simp [hs3, hs2, hs1, rdP v hu1, lv]
  have l5 : (Expr.load (aT L 50 2)).eval w s4 = some (S0.mem (ad L k 2)) := by
    rw [eval_load s4 (aT_ev s4 (by simp [hs4, hs3, hs2, hs1, g50]) (by norm_num) hb)]
    simp [hs4, hs3, hs2, hs1, rd 2 (by norm_num)]
  have l6 : (Expr.bin .sub (.const 1) (.bin .eq (.reg 54) (.reg 55))).eval w s5 =
      some kv := by
    have h1 : (1 : ℕ) < 2 ^ w := by
      have : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hw0)
      omega
    have r54 : s5.regs 54 = lu := by simp [hs5, hs4, hs3, hs2]
    have r55 : s5.regs 55 = lv := by simp [hs5, hs4]
    by_cases h : lu = lv
    · simp [Expr.eval, BinOp.eval, r54, r55, h, h1, hkv]
    · simp [Expr.eval, BinOp.eval, r54, r55, h, h1, hkv]
  refine ⟨s6, triple_cost_mono (CCLin.T_seq (CCLin.T_assign l1) (CCLin.T_seq
      (CCLin.T_assign l2) (CCLin.T_seq (CCLin.T_assign l3) (CCLin.T_seq (CCLin.T_assign l4)
        (CCLin.T_seq (CCLin.T_assign l5) (CCLin.T_assign l6)))))) ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
  · simp [Expr.size, aT, aP]
  · simp [hs6, keepB, hkv, lu, lv, u, v]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1, relab, lu, u]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1, relab, lv, v]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1, relab]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1, g50]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1, g51]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1, gpos]

/-- **The compaction pass.** The output list at `O` (length in register 57) is the input list at
`L` with both ends relabelled by the labels at `P`, the edges whose new ends coincide dropped, in
order; the stream is untouched. -/
theorem compList_triple {L P O M n : ℕ} (S0 : State) (hO : O + 3 * M + 3 < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (hP : P + n < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M))
    (dPO : Disj P n O (3 * M))
    (hu : ∀ j < M, S0.mem (ad L j 0) < n ∧ S0.mem (ad L j 1) < n) :
    Triple w p ω (· = S0) (compList L P O M)
      (fun o st => o = .normal ∧
        st.regs 57 = ((List.range M).filterMap fun j =>
          if S0.mem (P + S0.mem (ad L j 0)) ≠ S0.mem (P + S0.mem (ad L j 1))
          then some (relab S0.mem L P j) else none).length ∧
        listAt st.mem O (st.regs 57) = (List.range M).filterMap (fun j =>
          if S0.mem (P + S0.mem (ad L j 0)) ≠ S0.mem (P + S0.mem (ad L j 1))
          then some (relab S0.mem L P j) else none) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos)
      (M * (60 + 64) + 20) := by
  have hk : ∀ j, keepB S0.mem L P j ≤ 1 := fun j => by unfold keepB; split_ifs <;> omega
  have key : ∀ j, ((if keepB S0.mem L P j = 1 then some (relab S0.mem L P j) else none) :
      Option _) = if S0.mem (P + S0.mem (ad L j 0)) ≠ S0.mem (P + S0.mem (ad L j 1))
        then some (relab S0.mem L P j) else none := by
    intro j; unfold keepB; split_ifs <;> simp_all
  have hk' : kept (keepB S0.mem L P) (relab S0.mem L P) M = (List.range M).filterMap (fun j =>
      if S0.mem (P + S0.mem (ad L j 0)) ≠ S0.mem (P + S0.mem (ad L j 1))
      then some (relab S0.mem L P j) else none) := by
    simp only [kept, key]
  have h := filtProg_triple (p := p) (ω := ω) (pre := compPre L P) (d := 0) (Bp := 60)
    (kb := keepB S0.mem L P) (tr := relab S0.mem L P) S0 hO hk
    (fun S hm hr hp => by
      have := compPre_spec (p := p) (ω := ω) (O := O) (n := n) S hO hL hP dLO dPO
        (by rw [hm]; exact hu)
      rw [hm] at this
      exact this)
  refine triple_conseq h (fun _ h => h) (fun o st ⟨ho, h57, hl, hF, hR, hPos⟩ => ?_) le_rfl
  rw [hk'] at h57 hl
  exact ⟨ho, h57, by rw [h57]; exact hl, hF, hR, by rw [hPos]; ring⟩

end Comp

end ExactMinCut.Model.Programs.KKTNode

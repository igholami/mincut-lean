import Mathlib
import ExactMinCut.Model.Programs.KKTNode8

/-!
# Compacted-list KKT node, part 9: writing the verifier's input layout

`KKTNode8.lightFull_triple` runs the fast verifier from a state that already holds its input
layout `KKTV.KIn`. This file writes that layout on the machine from a node list and a flag array
of the forest's original identifiers.

**Passes.**
* `extractProg` (`extract_triple`): a filter-append pass over the node list keeping the indices
  `j` whose identifier is flagged; it writes the triples `(u_j, v_j, j)` of the kept indices, in
  increasing `j`. `kept_ix`: the `i`-th kept index is `forestEmb A i` (`A.orderEmbOfFin`), so the
  kept list is the forest graph's edge list in the order the verifier expects.
* `edProg` (`ed_triple`): copies the kept triples into the verifier's forest edge array
  (`2i`, `2i+1`) and the edge map `ι` (`Z + 3M + i`).
* `zcProg` (`zc_triple`): copies the list's ends to `Z + j`, `Z + M + j` and the weights
  (by identifier, from real `RB + id_j`) to real `n' + j`.
* `lgProg` (`lg_triple`): computes `Lg = clog 2 n'` (so `n' ≤ 2^Lg`) by a counted doubling loop.
* `regProg`: loads the verifier's registers.

`layout_triple`: the composition `layoutProg` establishes exactly `KKTV.KIn` for the list graph,
the forest graph `forestG` of the flagged indices and `forestEmb`, with register `28 = clog 2 n'`.

**Empty forest.** `msfOf_empty_of_ix`: if no listed index is a forest edge, the forest is empty;
`RepL.light_empty`: then every listed edge is light, so the list itself represents the light child.

**The stage.** `lightNode_triple`: `lightNode` = layout, then (branching on the forest count in
register 1) the fast verifier and the keep pass, or a copy of the list. From a node list
representing `(B, Y)`, the weights and the forest flags of `msfOf G wt B S` (`S ⊆ Y`), it writes a
list representing `(B, lightB G wt B (msfOf G wt B S) Y)`, at cost `lightCost n' M`
`≤ 1466 (n' + M)(⌊log₂ n'⌋ + 1) + 344` (`lightCost_le`).
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTFull (eval_bin eval_load eval_const)
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### The kept indices are the forest enumeration -/

section KeptIx

/-- The kept-index list of a finset of `Fin M`: its elements in increasing order. -/
lemma filter_range_eq_sort {M : ℕ} (A : Finset (Fin M)) :
    (List.range M).filter (fun j => decide (∃ h : j < M, (⟨j, h⟩ : Fin M) ∈ A)) =
      (A.sort).map Fin.val := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_range).filter _
  · exact List.Pairwise.map _ (fun a b h => h) A.sortedLT_sort.pairwise
  · intro a
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map, mem_sort]
    constructor
    · rintro ⟨-, h, ha⟩; exact ⟨_, ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, b.2, hb⟩

variable {M : ℕ} (A : Finset (Fin M)) (tr : ℕ → ℕ × ℕ × ℕ)

/-- The keep bit of index `j` for the finset `A`. -/
def kbA (j : ℕ) : ℕ := if ∃ h : j < M, (⟨j, h⟩ : Fin M) ∈ A then 1 else 0

lemma kbA_le (j : ℕ) : kbA A j ≤ 1 := by unfold kbA; split_ifs <;> omega

lemma filterMap_ite_eq (l : List ℕ) (q : ℕ → Bool) (f : ℕ → ℕ × ℕ × ℕ) :
    l.filterMap (fun j => if q j then some (f j) else none) = (l.filter q).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : q a
    · simp [h, ih]
    · simp [h, ih]

/-- **The kept list is the image of the sorted finset.** -/
lemma kept_kbA : kept (kbA A) tr M = (A.sort).map (fun x : Fin M => tr x) := by
  unfold kept
  have h1 : (fun j => if kbA A j = 1 then some (tr j) else none) =
      (fun j => if decide (∃ h : j < M, (⟨j, h⟩ : Fin M) ∈ A) then some (tr j) else none) := by
    funext j; simp [kbA]
  rw [h1, filterMap_ite_eq, filter_range_eq_sort, List.map_map]
  rfl

lemma kept_kbA_length : (kept (kbA A) tr M).length = A.card := by
  rw [kept_kbA, List.length_map, length_sort]

/-- The `i`-th kept triple is the triple of `forestEmb A i`. -/
lemma kept_kbA_get (i : ℕ) (hi : i < A.card) :
    (kept (kbA A) tr M)[i]'(by rw [kept_kbA_length]; exact hi) =
      tr (forestEmb A ⟨i, hi⟩) := by
  simp only [kept_kbA, List.getElem_map, forestEmb, orderEmbOfFin_apply]
  rfl

end KeptIx

/-! ### The empty forest -/

section Empty

open Classical

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {Lb : Fin n → ℕ}

/-- With the empty forest every non-loop edge is light: a list representing `(B, Y)` represents
`(B, lightB G w B ∅ Y)`. -/
theorem RepL.light_empty {l : List (ℕ × ℕ × ℕ)} (hR : RepL G B Y Lb l) (wt : Fin m → ℝ) :
    RepL G B (KKTRec.lightB G wt B ∅ Y) Lb l := by
  refine ⟨hR.lab, hR.idlt, hR.nodup, hR.ends, fun e => ?_⟩
  rw [← hR.cover e]
  have hh : KKTRec.heavier wt (∅ : Finset (Fin m)) e = ∅ := by simp [KKTRec.heavier]
  constructor
  · rintro ⟨he, hne⟩
    exact ⟨(mem_filter.1 he).1, hne⟩
  · rintro ⟨he, hne⟩
    refine ⟨mem_filter.2 ⟨he, ?_⟩, hne⟩
    rw [hh, union_empty]
    exact fun hj => hne ((hR.lab _ _).2 hj)

/-- If no listed index belongs to the forest `msfOf G wt B S` (`S ⊆ Y`), the forest is empty. -/
theorem msfOf_empty_of_ix {mem : ℕ → ℕ} {L M : ℕ} (hR : RepL G B Y Lb (listAt mem L M))
    (wt : Fin m → ℝ) (R : ℕ → ℝ) (hwt : ∀ j < M, ∀ h : (entry mem L j).2.2 < m, R j = wt ⟨_, h⟩)
    {S : Finset (Fin m)} (hSY : S ⊆ Y)
    (h0 : forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S) = ∅) :
    KKTRec.msfOf G wt B S = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hne
  have heS : e ∈ S := (mem_filter.1 he).1
  have hnj : ¬G.Joined B (G.ends e).1 (G.ends e).2 := fun hj =>
    (mem_filter.1 he).2 (Section08.joined_mono _ subset_union_left hj)
  have hlab : Lb (G.ends e).1 ≠ Lb (G.ends e).2 := fun h => hnj ((hR.lab _ _).1 h)
  obtain ⟨t, ht, hte⟩ := (hR.cover e).1 ⟨hSY heS, hlab⟩
  unfold listAt at ht
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ht
  have hj : j ∈ forestIx (repOfL hR wt R hwt) (KKTRec.msfOf G wt B S) := by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have : (⟨(entry mem L j).2.2, (repOfL hR wt R hwt).idlt j j.2⟩ : Fin m) = e := Fin.ext hte
    rw [this]; exact he
  rw [h0] at hj
  exact absurd hj (Finset.notMem_empty _)

end Empty

/-! ### Extracting the forest's list indices -/

section Extract

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma entry_of_listAt {mem : ℕ → ℕ} {B c : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : listAt mem B c = l)
    (i : ℕ) (hi : i < c) : entry mem B i = l[i]'(by rw [← h]; simp [listAt]; exact hi) := by
  subst h; simp [listAt]

/-- Load the ends of entry `reg 50` of the list at `L`, its index, and the keep bit from the
flag array at `K`, indexed by the entry's identifier. -/
def ixPre (L K : ℕ) : Stmt :=
  .seq (.assign 54 (.load (aT L 50 0))) (.seq (.assign 55 (.load (aT L 50 1)))
    (.seq (.assign 56 (.reg 50)) (.assign 53 (.load (.bin .add (.const K) (.load (aT L 50 2)))))))

/-- The triple written for index `j`: its ends and `j`. -/
def ixTr (mem : ℕ → ℕ) (L j : ℕ) : ℕ × ℕ × ℕ := ((entry mem L j).1, (entry mem L j).2.1, j)

theorem ixPre_spec {L K O M : ℕ} {A : Finset (Fin M)} (S0 S : State) (hm : S.mem = S0.mem)
    (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M))
    (hK : ∀ j < M, K + (entry S0.mem L j).2.2 < 2 ^ w)
    (hKO : ∀ j < M, K + (entry S0.mem L j).2.2 < O ∨ O + 3 * M ≤ K + (entry S0.mem L j).2.2)
    (hflag : ∀ j < M, S0.mem (K + (entry S0.mem L j).2.2) = kbA A j) :
    PreSpec w p ω (ixPre L K) O M 0 40 (kbA A) (fun j => ixTr S0.mem L j) S := by
  intro k hk st hst
  obtain ⟨g50, g51, gkM, gpos, g57, glist, gF, gR⟩ := hst
  unfold Disj at dLO
  have rd : ∀ t ≤ 2, st.mem (ad L k t) = S0.mem (ad L k t) := fun t ht => by
    rw [gF _ (by simp [ad]; omega), hm]
  have hb : L + 3 * k + 3 < 2 ^ w := by omega
  set a0 := S0.mem (ad L k 0)
  set a1 := S0.mem (ad L k 1)
  set a2 := S0.mem (ad L k 2)
  set s1 : State := { st with regs := Function.update st.regs 54 a0 } with hs1
  set s2 : State := { s1 with regs := Function.update s1.regs 55 a1 } with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 56 k } with hs3
  set kv : ℕ := S0.mem (K + a2) with hkv
  set s4 : State := { s3 with regs := Function.update s3.regs 53 kv } with hs4
  have l1 : (Expr.load (aT L 50 0)).eval w st = some a0 := by
    rw [eval_load st (aT_ev st g50 (by norm_num) hb)]; simp [rd 0 (by norm_num), a0]
  have l2 : (Expr.load (aT L 50 1)).eval w s1 = some a1 := by
    rw [eval_load s1 (aT_ev s1 (by simp [hs1, g50]) (by norm_num) hb)]
    simp [hs1, rd 1 (by norm_num), a1]
  have l3 : (Expr.reg 50).eval w s2 = some k := by simp [Expr.eval, hs2, hs1, g50]
  have l4 : (Expr.load (.bin .add (.const K) (.load (aT L 50 2)))).eval w s3 = some kv := by
    have li : (Expr.load (aT L 50 2)).eval w s3 = some a2 := by
      rw [eval_load s3 (aT_ev s3 (by simp [hs3, hs2, hs1, g50]) (by norm_num) hb)]
      simp [hs3, hs2, hs1, rd 2 (by norm_num), a2]
    have hKa : K + a2 < 2 ^ w := by simpa [entry, a2] using hK k hk
    have ad' : (Expr.bin .add (.const K) (.load (aT L 50 2))).eval w s3 = some (K + a2) := by
      simpa [BinOp.eval] using eval_bin .add s3 (eval_const s3 (show K < 2 ^ w by omega)) li
        (by simp only [BinOp.eval]; exact hKa)
    rw [eval_load s3 ad']
    have hko := hKO k hk
    simp only [entry] at hko
    simp only [hs3, hs2, hs1, hkv]
    rw [gF _ hko, hm]
  refine ⟨s4, triple_cost_mono (CCLin.T_seq (CCLin.T_assign l1) (CCLin.T_seq
      (CCLin.T_assign l2) (CCLin.T_seq (CCLin.T_assign l3) (CCLin.T_assign l4)))) ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Expr.size, aT]
  · simp only [hs4, Function.update_self]
    have := hflag k hk; simp only [entry] at this; rw [hkv]; exact this
  · simp [hs4, hs3, hs2, hs1, ixTr, entry, a0]
  · simp [hs4, hs3, hs2, ixTr, entry, a1]
  · simp [hs4, hs3, ixTr]
  all_goals simp [hs4, hs3, hs2, hs1, g50, g51, gpos]

/-- The extraction pass. -/
def extractProg (L K O M : ℕ) : Stmt := filtProg (ixPre L K) O M

/-- **Extraction.** The pass writes, at `O`, the triples `(u_j, v_j, j)` of the flagged indices
in increasing order; their count `A.card` is in register 57. -/
theorem extract_triple {L K O M : ℕ} {A : Finset (Fin M)} (S0 : State)
    (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) O (3 * M))
    (hK : ∀ j < M, K + (entry S0.mem L j).2.2 < 2 ^ w)
    (hKO : ∀ j < M, K + (entry S0.mem L j).2.2 < O ∨ O + 3 * M ≤ K + (entry S0.mem L j).2.2)
    (hflag : ∀ j < M, S0.mem (K + (entry S0.mem L j).2.2) = kbA A j) :
    Triple w p ω (· = S0) (extractProg L K O M)
      (fun o st => o = .normal ∧ st.regs 57 = A.card ∧
        (∀ i (hi : i < A.card), entry st.mem O i = ixTr S0.mem L (forestEmb A ⟨i, hi⟩)) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos)
      (M * (40 + 64) + 20) := by
  have h := filtProg_triple (p := p) (ω := ω) (pre := ixPre L K) (d := 0) (Bp := 40)
    (kb := kbA A) (tr := fun j => ixTr S0.mem L j) S0 hO (kbA_le A)
    (fun S hm _ _ => ixPre_spec S0 S hm hL dLO hK hKO hflag)
  refine triple_conseq h (fun _ h => h) (fun o st ⟨ho, h57, hl, hF, hR, hP⟩ => ?_) le_rfl
  rw [kept_kbA_length] at h57 hl
  refine ⟨ho, h57, fun i hi => ?_, hF, hR, by simpa using hP⟩
  rw [entry_of_listAt hl i hi, kept_kbA_get]

end Extract

/-! ### Copying the forest edges and the edge map -/

section EdCopy

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `C + reg r`. -/
def aC (C r : ℕ) : Expr := .bin .add (.const C) (.reg r)

lemma aC_ev (st : State) {C r c : ℕ} (h : st.regs r = c) (hb : C + c < 2 ^ w) :
    (aC C r).eval w st = some (C + c) := by
  have hc := eval_const (w := w) st (show C < 2 ^ w by omega)
  have hr : (Expr.reg r).eval w st = some c := by simp [Expr.eval, h]
  simpa [aC, BinOp.eval] using eval_bin .add st hc hr (by simp only [BinOp.eval]; exact hb)

/-- Copy kept triple `reg 70` (at `O`) to the forest edge array and the edge map at `I`. -/
def edBody (O I : ℕ) : Stmt :=
  .seq (.store (aD 0 70 0) (.load (aT O 70 0)))
    (.seq (.store (aD 0 70 1) (.load (aT O 70 1)))
      (.seq (.store (aC I 70) (.load (aT O 70 2)))
        (.assign 70 (.bin .add (.reg 70) (.const 1)))))

/-- The edge-array copy (count in register 57). -/
def edProg (O I : ℕ) : Stmt :=
  .seq (.assign 70 (.const 0)) (.seq (.assign 71 (.reg 57))
    (.loop (.bin .lt (.reg 70) (.reg 71)) (edBody O I)))

/-- The copy invariant after `i` triples. -/
def EJ (O I c : ℕ) (S0 : State) (i : ℕ) (st : State) : Prop :=
  st.regs 70 = i ∧ st.regs 71 = c ∧ i ≤ c ∧
    (∀ k < i, st.mem (2 * k) = (entry S0.mem O k).1 ∧ st.mem (2 * k + 1) = (entry S0.mem O k).2.1 ∧
      st.mem (I + k) = (entry S0.mem O k).2.2) ∧
    (∀ x, (2 * c ≤ x ∧ (x < I ∨ I + c ≤ x)) → st.mem x = S0.mem x) ∧
    st.rmem = S0.rmem ∧ st.pos = S0.pos ∧ st.regs 57 = S0.regs 57

theorem edBody_T {O I c : ℕ} {S0 : State} (hcI : 2 * c ≤ I) (hIO : I + c ≤ O)
    (hO : O + 3 * c + 3 < 2 ^ w) (i : ℕ) (hi : i < c) :
    Triple w p ω (EJ O I c S0 i) (edBody O I)
      (fun o st => o = .normal ∧ EJ O I c S0 (i + 1) st) 60 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨g70, g71, gic, gdone, gF, gR, gpos, g57⟩ := hst
  have rd : ∀ t ≤ 2, st.mem (ad O i t) = S0.mem (ad O i t) := fun t ht =>
    gF _ ⟨by simp [ad]; omega, Or.inr (by simp [ad]; omega)⟩
  have hb : O + 3 * i + 3 < 2 ^ w := by omega
  have hbA : 0 + 2 * i + 2 < 2 ^ w := by omega
  have hbI : I + i < 2 ^ w := by omega
  set e0 := S0.mem (ad O i 0)
  set e1 := S0.mem (ad O i 1)
  set e2 := S0.mem (ad O i 2)
  set s1 : State := { st with mem := Function.update st.mem (0 + 2 * i + 0) e0,
                              touched := st.touch (0 + 2 * i + 0) } with hs1
  set s2 : State := { s1 with mem := Function.update s1.mem (0 + 2 * i + 1) e1,
                              touched := s1.touch (0 + 2 * i + 1) } with hs2
  set s3 : State := { s2 with mem := Function.update s2.mem (I + i) e2,
                              touched := s2.touch (I + i) } with hs3
  set s4 : State := { s3 with regs := Function.update s3.regs 70 (i + 1) } with hs4
  have a1 : (aD 0 70 0).eval w st = some (0 + 2 * i + 0) := aD_ev st g70 (by norm_num) hbA
  have l1 : (Expr.load (aT O 70 0)).eval w st = some e0 := by
    rw [eval_load st (aT_ev st g70 (by norm_num) hb), rd 0 (by norm_num)]
  have a2 : (aD 0 70 1).eval w s1 = some (0 + 2 * i + 1) :=
    aD_ev s1 (by simp [hs1, g70]) le_rfl hbA
  have l2 : (Expr.load (aT O 70 1)).eval w s1 = some e1 := by
    rw [eval_load s1 (aT_ev s1 (by simp [hs1, g70]) (by norm_num) hb)]
    have hne : ad O i 1 ≠ 0 + 2 * i + 0 := by simp [ad]; omega
    simp only [hs1, Function.update_of_ne hne]; rw [rd 1 (by norm_num)]
  have a3 : (aC I 70).eval w s2 = some (I + i) := aC_ev s2 (by simp [hs2, hs1, g70]) hbI
  have l3 : (Expr.load (aT O 70 2)).eval w s2 = some e2 := by
    rw [eval_load s2 (aT_ev s2 (by simp [hs2, hs1, g70]) (by norm_num) hb)]
    have hne0 : ad O i 2 ≠ 0 + 2 * i + 0 := by simp [ad]; omega
    have hne1 : ad O i 2 ≠ 0 + 2 * i + 1 := by simp [ad]; omega
    simp only [hs2, hs1, Function.update_of_ne hne0, Function.update_of_ne hne1]
    rw [rd 2 (by norm_num)]
  have e4 : (Expr.bin .add (.reg 70) (.const 1)).eval w s3 = some (i + 1) := by
    have h1 : (1 : ℕ) < 2 ^ w := by omega
    have : i + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs3, hs2, hs1, g70, this, h1]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store a1 l1) (CCLin.T_seq (CCLin.T_store a2 l2)
    (CCLin.T_seq (CCLin.T_store a3 l3) (CCLin.T_fin (CCLin.T_assign e4) ?_)))) ?_
  · have mem4 : s4.mem = Function.update (Function.update (Function.update st.mem
        (0 + 2 * i + 0) e0) (0 + 2 * i + 1) e1) (I + i) e2 := by simp [hs4, hs3, hs2, hs1]
    refine ⟨rfl, by simp, by simp [g71], by omega, fun k hk => ?_,
      fun x hx => ?_, by simp [gR], by simp [gpos], by simp [g57]⟩
    · rw [mem4]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨d1, d2, d3⟩ := gdone k hk
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact d1
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact d2
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact d3
      · refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          simp [entry, e0]
        · rw [Function.update_of_ne (by omega)]; simp [entry, e1]
        · simp [entry, e2]
    · rw [mem4, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact gF x hx
  · simp [Expr.size, aD, aT, aC]

/-- **The edge-array copy.** From `S0` with the count `c` in register 57, the loop writes the
first `c` triples at `O` to `2k`, `2k+1` (ends) and `I + k` (index). -/
theorem ed_triple {O I c : ℕ} (S0 : State) (h57 : S0.regs 57 = c) (hcI : 2 * c ≤ I)
    (hIO : I + c ≤ O) (hO : O + 3 * c + 3 < 2 ^ w) :
    Triple w p ω (· = S0) (edProg O I)
      (fun o st => o = .normal ∧
        (∀ k < c, st.mem (2 * k) = (entry S0.mem O k).1 ∧
          st.mem (2 * k + 1) = (entry S0.mem O k).2.1 ∧ st.mem (I + k) = (entry S0.mem O k).2.2) ∧
        (∀ x, (2 * c ≤ x ∧ (x < I ∨ I + c ≤ x)) → st.mem x = S0.mem x) ∧
        st.rmem = S0.rmem ∧ st.pos = S0.pos ∧ st.regs 57 = c)
      (c * 64 + 12) := by
  have hw1 : 1 < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := EJ O I c st) (r := 70) (rb := 71) (N := c) (body := edBody O I)
    (b := 60) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => edBody_T hcI hIO hO j hj)
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := c) (by simp [Expr.eval, h57]))
      (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ?_) le_rfl))) ?_
  · subst hx
    refine ⟨by simp, by simp, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl, rfl, by simp [h57]⟩
  · obtain ⟨-, -, -, hdone, hF, hR, hpos, h57'⟩ := h
    refine ⟨ho, hdone, hF, hR, hpos, ?_⟩
    rw [h57']; simp [h57]
  · simp [Expr.size]; omega

end EdCopy

/-! ### Copying the list's ends and weights -/

section ZcCopy

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Copy the ends of entry `reg 70` of the list at `L` to `Z + j`, `Z + M + j` and the weight
of its identifier (real `RB + id`) to real `N + j`. -/
def zcBody (L Z M N RB : ℕ) : Stmt :=
  .seq (.store (aC Z 70) (.load (aT L 70 0)))
    (.seq (.store (aC (Z + M) 70) (.load (aT L 70 1)))
      (.seq (.rstore (aC N 70) (.load (.bin .add (.const RB) (.load (aT L 70 2)))))
        (.assign 70 (.bin .add (.reg 70) (.const 1)))))

/-- The ends-and-weights copy. -/
def zcProg (L Z M N RB : ℕ) : Stmt :=
  .seq (.assign 70 (.const 0)) (.seq (.assign 71 (.const M))
    (.loop (.bin .lt (.reg 70) (.reg 71)) (zcBody L Z M N RB)))

/-- The invariant after `j` entries. -/
def ZCJ (L Z M N RB : ℕ) (S0 : State) (j : ℕ) (st : State) : Prop :=
  st.regs 70 = j ∧ st.regs 71 = M ∧ j ≤ M ∧
    (∀ k < j, st.mem (Z + k) = (entry S0.mem L k).1 ∧ st.mem (Z + M + k) = (entry S0.mem L k).2.1 ∧
      st.rmem (N + k) = S0.rmem (RB + (entry S0.mem L k).2.2)) ∧
    (∀ x, (x < Z ∨ Z + 2 * M ≤ x) → st.mem x = S0.mem x) ∧
    (∀ x, (x < N ∨ N + M ≤ x) → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
    st.regs 57 = S0.regs 57

theorem zcBody_T {L Z M N RB : ℕ} {S0 : State} (hZL : Z + 2 * M ≤ L)
    (hL : L + 3 * M + 3 < 2 ^ w) (hNR : N + M ≤ RB)
    (hid : ∀ k < M, RB + (entry S0.mem L k).2.2 < 2 ^ w) (hN : N + M < 2 ^ w) (j : ℕ)
    (hj : j < M) :
    Triple w p ω (ZCJ L Z M N RB S0 j) (zcBody L Z M N RB)
      (fun o st => o = .normal ∧ ZCJ L Z M N RB S0 (j + 1) st) 60 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨g70, g71, gjM, gdone, gF, gR, gpos, g57⟩ := hst
  have rd : ∀ t ≤ 2, st.mem (ad L j t) = S0.mem (ad L j t) := fun t ht =>
    gF _ (Or.inr (by simp [ad]; omega))
  have hb : L + 3 * j + 3 < 2 ^ w := by omega
  have hbZ : Z + j < 2 ^ w := by omega
  have hbZM : Z + M + j < 2 ^ w := by omega
  have hbN : N + j < 2 ^ w := by omega
  set e0 := S0.mem (ad L j 0)
  set e1 := S0.mem (ad L j 1)
  set e2 := S0.mem (ad L j 2)
  set s1 : State := { st with mem := Function.update st.mem (Z + j) e0,
                              touched := st.touch (Z + j) } with hs1
  set s2 : State := { s1 with mem := Function.update s1.mem (Z + M + j) e1,
                              touched := s1.touch (Z + M + j) } with hs2
  set s3 : State := { s2 with rmem := Function.update s2.rmem (N + j) (S0.rmem (RB + e2)),
                              touched := s2.touch (N + j) } with hs3
  set s4 : State := { s3 with regs := Function.update s3.regs 70 (j + 1) } with hs4
  have a1 : (aC Z 70).eval w st = some (Z + j) := aC_ev st g70 hbZ
  have l1 : (Expr.load (aT L 70 0)).eval w st = some e0 := by
    rw [eval_load st (aT_ev st g70 (by norm_num) hb), rd 0 (by norm_num)]
  have a2 : (aC (Z + M) 70).eval w s1 = some (Z + M + j) :=
    aC_ev s1 (by simp [hs1, g70]) hbZM
  have l2 : (Expr.load (aT L 70 1)).eval w s1 = some e1 := by
    rw [eval_load s1 (aT_ev s1 (by simp [hs1, g70]) (by norm_num) hb)]
    have hne : ad L j 1 ≠ Z + j := by simp [ad]; omega
    simp only [hs1, Function.update_of_ne hne]; rw [rd 1 (by norm_num)]
  have a3 : (aC N 70).eval w s2 = some (N + j) := aC_ev s2 (by simp [hs2, hs1, g70]) hbN
  have li : (Expr.load (aT L 70 2)).eval w s2 = some e2 := by
    rw [eval_load s2 (aT_ev s2 (by simp [hs2, hs1, g70]) (by norm_num) hb)]
    have hne0 : ad L j 2 ≠ Z + j := by simp [ad]; omega
    have hne1 : ad L j 2 ≠ Z + M + j := by simp [ad]; omega
    simp only [hs2, hs1, Function.update_of_ne hne0, Function.update_of_ne hne1]
    rw [rd 2 (by norm_num)]
  have hRBi : RB + e2 < 2 ^ w := by simpa [entry, e2] using hid j hj
  have ai : (Expr.bin .add (.const RB) (.load (aT L 70 2))).eval w s2 = some (RB + e2) :=
    eval_bin .add s2 (eval_const s2 (show RB < 2 ^ w by omega)) li
      (by simp only [BinOp.eval]; omega)
  have rv : (RExpr.load (.bin .add (.const RB) (.load (aT L 70 2)))).eval w s2 =
      some (S0.rmem (RB + e2)) := by
    have hR2 : s2.rmem (RB + e2) = S0.rmem (RB + e2) := by
      simp only [hs2, hs1]; exact gR _ (Or.inr (by omega))
    simp [RExpr.eval, ai, hR2]
  have e4 : (Expr.bin .add (.reg 70) (.const 1)).eval w s3 = some (j + 1) := by
    have h1 : (1 : ℕ) < 2 ^ w := by omega
    have : j + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs3, hs2, hs1, g70, this, h1]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store a1 l1) (CCLin.T_seq (CCLin.T_store a2 l2)
    (CCLin.T_seq (X_rstore a3 rv) (CCLin.T_fin (CCLin.T_assign e4) ?_)))) ?_
  · have mem4 : s4.mem = Function.update (Function.update st.mem (Z + j) e0) (Z + M + j) e1 := by
      simp [hs4, hs3, hs2, hs1]
    have rmem4 : s4.rmem = Function.update st.rmem (N + j) (S0.rmem (RB + e2)) := by
      simp [hs4, hs3, hs2, hs1]
    refine ⟨rfl, by simp, by simp [g71], by omega, fun k hk => ?_,
      fun x hx => ?_, fun x hx => ?_, by simp [gpos], by simp [g57]⟩
    · rw [mem4, rmem4]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨d1, d2, d3⟩ := gdone k hk
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact d1
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact d2
        · rw [Function.update_of_ne (by omega)]; exact d3
      · refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; simp [entry, e0]
        · simp [entry, e1]
        · simp [entry, e2]
    · rw [mem4, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact gF x hx
    · rw [rmem4, Function.update_of_ne (by omega)]; exact gR x hx
  · simp [Expr.size, RExpr.size, aC, aT]

/-- **The ends-and-weights copy.** -/
theorem zc_triple {L Z M N RB : ℕ} (S0 : State) (hZL : Z + 2 * M ≤ L)
    (hL : L + 3 * M + 3 < 2 ^ w) (hNR : N + M ≤ RB)
    (hid : ∀ k < M, RB + (entry S0.mem L k).2.2 < 2 ^ w) (hN : N + M < 2 ^ w) :
    Triple w p ω (· = S0) (zcProg L Z M N RB)
      (fun o st => o = .normal ∧
        (∀ k < M, st.mem (Z + k) = (entry S0.mem L k).1 ∧
          st.mem (Z + M + k) = (entry S0.mem L k).2.1 ∧
          st.rmem (N + k) = S0.rmem (RB + (entry S0.mem L k).2.2)) ∧
        (∀ x, (x < Z ∨ Z + 2 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, (x < N ∨ N + M ≤ x) → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        st.regs 57 = S0.regs 57)
      (M * 64 + 12) := by
  have hw1 : 1 < 2 ^ w := by omega
  have cm : M < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := ZCJ L Z M N RB st) (r := 70) (rb := 71) (N := M) (body := zcBody L Z M N RB)
    (b := 60) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => zcBody_T hZL hL hNR hid hN j hj)
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := M) (by simp [Expr.eval, cm]))
      (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ?_) le_rfl))) ?_
  · subst hx
    refine ⟨by simp, by simp, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _),
      fun _ _ => rfl, fun _ _ => rfl, rfl, by simp⟩
  · obtain ⟨-, -, -, hdone, hF, hR, hpos, h57⟩ := h
    exact ⟨ho, hdone, hF, hR, hpos, by rw [h57]⟩
  · simp [Expr.size]; omega

end ZcCopy

/-! ### `Lg = clog 2 n'` by a counted doubling loop -/

section Lg

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma pow_clog_le_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; simp
  · have hc := Nat.clog_pos (b := 2) (by norm_num) (show 1 < n by omega)
    have hl := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < n by omega)
    rw [Nat.pred_eq_sub_one] at hl
    have : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

lemma clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

/-- One doubling step: `f := [reg 29 < n']`, `reg 28 += f`, `reg 29 += reg 29 · f`. -/
def lgBody (n' : ℕ) : Stmt :=
  .seq (.assign 74 (.bin .lt (.reg 29) (.const n')))
    (.seq (.assign 28 (.bin .add (.reg 28) (.reg 74)))
      (.seq (.assign 29 (.bin .add (.reg 29) (.bin .mul (.reg 29) (.reg 74))))
        (.assign 72 (.bin .add (.reg 72) (.const 1)))))

/-- The `Lg` loop: `n'` doubling steps. -/
def lgProg (n' : ℕ) : Stmt :=
  .seq (.assign 28 (.const 0)) (.seq (.assign 29 (.const 1)) (.seq (.assign 72 (.const 0))
    (.seq (.assign 73 (.const n')) (.loop (.bin .lt (.reg 72) (.reg 73)) (lgBody n')))))

/-- The invariant after `j` steps. -/
def LJ (n' : ℕ) (S0 : State) (j : ℕ) (st : State) : Prop :=
  st.regs 72 = j ∧ st.regs 73 = n' ∧ st.regs 28 = min j (Nat.clog 2 n') ∧
    st.regs 29 = 2 ^ min j (Nat.clog 2 n') ∧ st.mem = S0.mem ∧ st.rmem = S0.rmem ∧
    st.pos = S0.pos ∧ ∀ r, r ≠ 28 → r ≠ 29 → r ≠ 72 → r ≠ 73 → r ≠ 74 → st.regs r = S0.regs r

theorem lgBody_T {n' : ℕ} {S0 : State} (hn : 1 ≤ n') (hw : 4 * n' + 4 < 2 ^ w) (j : ℕ)
    (hj : j < n') :
    Triple w p ω (LJ n' S0 j) (lgBody n') (fun o st => o = .normal ∧ LJ n' S0 (j + 1) st) 24 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨g72, g73, g28, g29, gm, gr, gp, go⟩ := hst
  set c := Nat.clog 2 n' with hc
  set a := min j c with ha
  have hac : a ≤ c := min_le_right _ _
  have h2a : 2 ^ a ≤ 2 * n' := (Nat.pow_le_pow_right (by norm_num) hac).trans
    (pow_clog_le_two_mul hn)
  have h1 : (1 : ℕ) < 2 ^ w := by omega
  -- the comparison bit
  set f : ℕ := if 2 ^ a < n' then 1 else 0 with hf
  have hf1 : f ≤ 1 := by rw [hf]; split_ifs <;> omega
  set s1 : State := { st with regs := Function.update st.regs 74 f } with hs1
  set s2 : State := { s1 with regs := Function.update s1.regs 28 (a + f) } with hs2
  set s3 : State := { s2 with regs := Function.update s2.regs 29 (2 ^ a + 2 ^ a * f) } with hs3
  set s4 : State := { s3 with regs := Function.update s3.regs 72 (j + 1) } with hs4
  have e1 : (Expr.bin .lt (.reg 29) (.const n')).eval w st = some f := by
    have hn' : n' < 2 ^ w := by omega
    have hfw : f < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, g29, hn', hf]
    split_ifs <;> simp_all
  have e2 : (Expr.bin .add (.reg 28) (.reg 74)).eval w s1 = some (a + f) := by
    have : a + f < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs1, g28, this]
  have e3 : (Expr.bin .add (.reg 29) (.bin .mul (.reg 29) (.reg 74))).eval w s2 =
      some (2 ^ a + 2 ^ a * f) := by
    have hm : 2 ^ a * f ≤ 2 ^ a := by nlinarith
    have b1 : 2 ^ a * f < 2 ^ w := by omega
    have b2 : 2 ^ a + 2 ^ a * f < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs2, hs1, g29, b1, b2]
  have e4 : (Expr.bin .add (.reg 72) (.const 1)).eval w s3 = some (j + 1) := by
    have : j + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hs3, hs2, hs1, g72, this, h1]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign e1) (CCLin.T_seq (CCLin.T_assign e2)
    (CCLin.T_seq (CCLin.T_assign e3) (CCLin.T_fin (CCLin.T_assign e4) ?_)))) ?_
  · -- the new values
    have hstep : (a + f = min (j + 1) c) ∧ (2 ^ a + 2 ^ a * f = 2 ^ min (j + 1) c) := by
      rcases Nat.lt_or_ge j c with hjc | hjc
      · have haj : a = j := min_eq_left hjc.le
        have hlt : 2 ^ j < n' := Nat.pow_lt_of_lt_clog hjc
        have hf' : f = 1 := by rw [hf, haj]; simp [hlt]
        have hm : min (j + 1) c = j + 1 := min_eq_left hjc
        rw [hm, hf', haj]; refine ⟨rfl, ?_⟩; rw [pow_succ]; ring
      · have hac' : a = c := min_eq_right hjc
        have hle : n' ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) n'
        have hf' : f = 0 := by rw [hf, hac']; simp; omega
        have hm : min (j + 1) c = c := min_eq_right (by omega)
        rw [hm, hf', hac']; simp
    refine ⟨rfl, by simp, by simp [g73], ?_, ?_, by simp [gm], by simp [gr],
      by simp [gp], fun r h28 h29 h72 h73 h74 => ?_⟩
    · simp [hstep.1]; rfl
    · simp [hstep.2]; rfl
    · simp [Function.update_of_ne h28, Function.update_of_ne h29,
        Function.update_of_ne h72, Function.update_of_ne h74, go r h28 h29 h72 h73 h74]
  · simp [Expr.size]

/-- **`Lg = clog 2 n'`.** -/
theorem lg_triple {n' : ℕ} (S0 : State) (hn : 1 ≤ n') (hw : 4 * n' + 4 < 2 ^ w) :
    Triple w p ω (· = S0) (lgProg n')
      (fun o st => o = .normal ∧ st.regs 28 = Nat.clog 2 n' ∧ n' ≤ 2 ^ st.regs 28 ∧
        st.mem = S0.mem ∧ st.rmem = S0.rmem ∧ st.pos = S0.pos ∧
        ∀ r, r ≠ 28 → r ≠ 29 → r ≠ 72 → r ≠ 73 → r ≠ 74 → st.regs r = S0.regs r)
      (n' * 28 + 20) := by
  have hw1 : 1 < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  have cn : n' < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := LJ n' st) (r := 72) (rb := 73) (N := n') (body := lgBody n')
    (b := 24) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => lgBody_T hn hw j hj)
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := 1) (by simp [Expr.eval, hw1]))
      (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
        (CCLin.T_seq (CCLin.T_assign (v := n') (by simp [Expr.eval, cn]))
          (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ?_) le_rfl))))) ?_
  · subst hx
    refine ⟨by simp, by simp, by simp, by simp, rfl, rfl, rfl, fun r h28 h29 h72 h73 _ => ?_⟩
    simp [Function.update_of_ne h28, Function.update_of_ne h29, Function.update_of_ne h72,
      Function.update_of_ne h73]
  · obtain ⟨-, -, g28, -, gm, gr, gp, go⟩ := h
    have hmin : min n' (Nat.clog 2 n') = Nat.clog 2 n' := min_eq_right (clog_le_self n')
    rw [hmin] at g28
    refine ⟨ho, g28, by rw [g28]; exact Nat.le_pow_clog (by norm_num) n', ?_, ?_, ?_,
      fun r h28 h29 h72 h73 h74 => ?_⟩
    · rw [gm]
    · rw [gr]
    · rw [gp]
    · rw [go r h28 h29 h72 h73 h74]
  · simp [Expr.size]; nlinarith

end Lg

/-! ### Loading the verifier's registers -/

section Regs

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- Load a list of constants into registers. -/
def setW : List (ℕ × ℕ) → Stmt
  | [] => .nop
  | (r, c) :: l => .seq (.assign r (.const c)) (setW l)

/-- The registers after `setW l`. -/
def updW (R : ℕ → ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ :=
  l.foldl (fun R x => Function.update R x.1 x.2) R

theorem setW_exact :
    ∀ (l : List (ℕ × ℕ)) (st : State), (∀ x ∈ l, x.2 < 2 ^ w) →
      Triple w p ω (· = st) (setW l)
        (fun o st' => o = .normal ∧ st' = { st with regs := updW st.regs l })
        (3 * l.length + 1)
  | [], st, _ => by
    refine triple_conseq (CCLin.T_nop (st := st)) (fun _ h => h) ?_ le_rfl
    rintro o x ⟨ho, rfl⟩; exact ⟨ho, rfl⟩
  | (r, c) :: l, st, hl => by
    have hc : c < 2 ^ w := hl (r, c) (by simp)
    have t1 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := st) (r := r) (e := .const c)
      (v := c) (by simp [Expr.eval, hc])
    let st1 : State := { st with regs := Function.update st.regs r c }
    have t2 := setW_exact l st1 (fun x hx => hl x (by simp [hx]))
    refine triple_cost_mono (triple_conseq (CCLin.T_seq t1 t2) (fun _ h => h) ?_ le_rfl) ?_
    · rintro o x ⟨ho, rfl⟩
      exact ⟨ho, rfl⟩
    · simp [Expr.size]; omega

/-- The verifier's constant registers. -/
def kRegs (Z M n' B0 : ℕ) : List (ℕ × ℕ) :=
  [(0, n'), (2, B0), (20, n'), (21, M), (22, Z), (23, Z + M), (26, Z + 3 * M), (27, Z + 2 * M),
    (9, 0)]

/-- The register load: the forest-dependent registers from register 57, then the constants. -/
def regProg (Z M n' B0 : ℕ) : Stmt :=
  .seq (.assign 1 (.reg 57)) (.seq (.assign 24 (.bin .add (.reg 57) (.reg 57)))
    (.seq (.assign 25 (aC (Z + 3 * M) 57)) (setW (kRegs Z M n' B0))))

/-- **The register load.** -/
theorem reg_triple {Z M n' B0 c : ℕ} (S0 : State) (h57 : S0.regs 57 = c)
    (hb : Z + 3 * M + 2 * c + n' + B0 < 2 ^ w) :
    Triple w p ω (· = S0) (regProg Z M n' B0)
      (fun o st => o = .normal ∧ st.mem = S0.mem ∧ st.rmem = S0.rmem ∧ st.pos = S0.pos ∧
        st.regs 0 = n' ∧ st.regs 1 = c ∧ st.regs 2 = B0 ∧ st.regs 20 = n' ∧ st.regs 21 = M ∧
        st.regs 22 = Z ∧ st.regs 23 = Z + M ∧ st.regs 24 = 2 * c ∧
        st.regs 25 = Z + 3 * M + c ∧ st.regs 26 = Z + 3 * M ∧ st.regs 27 = Z + 2 * M ∧
        st.regs 9 = 0 ∧ st.regs 28 = S0.regs 28)
      44 := by
  have e1 : (Expr.reg 57).eval w S0 = some c := by simp [Expr.eval, h57]
  set S1 : State := { S0 with regs := Function.update S0.regs 1 c } with hS1
  have e2 : (Expr.bin .add (.reg 57) (.reg 57)).eval w S1 = some (2 * c) := by
    have : c + c < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hS1, h57, this]; omega
  set S2 : State := { S1 with regs := Function.update S1.regs 24 (2 * c) } with hS2
  have e3 : (aC (Z + 3 * M) 57).eval w S2 = some (Z + 3 * M + c) :=
    aC_ev S2 (by simp [hS2, hS1, h57]) (by omega)
  set S3 : State := { S2 with regs := Function.update S2.regs 25 (Z + 3 * M + c) } with hS3
  have hk : ∀ x ∈ kRegs Z M n' B0, x.2 < 2 ^ w := by
    intro x hx; simp only [kRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have t4 := setW_exact (w := w) (p := p) (ω := ω) (kRegs Z M n' B0) S3 hk
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign e1) (CCLin.T_seq (CCLin.T_assign e2)
    (CCLin.T_seq (CCLin.T_assign e3) (triple_conseq t4 (fun _ h => h) ?_ le_rfl)))) ?_
  · rintro o x ⟨ho, rfl⟩
    refine ⟨ho, rfl, rfl, rfl, ?_⟩
    simp only [updW, kRegs, List.foldl_cons, List.foldl_nil, hS3, hS2, hS1]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp⟩
  · simp [Expr.size, aC, kRegs]

end Regs

/-! ### The layout -/

section Layout

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **The layout program**: extraction, the forest edge array and edge map, the ends and
weights, `Lg`, the registers. -/
def layoutProg (L K O Z M n' RB B0 : ℕ) : Stmt :=
  .seq (extractProg L K O M) (.seq (edProg O (Z + 3 * M)) (.seq (zcProg L Z M n' RB)
    (.seq (lgProg n') (regProg Z M n' B0))))

/-- **The layout establishes the verifier's input.** From a state holding the node list at `L`
(labels `< n'`) and a flag array at `K` marking (by identifier) the indices of `A`, the layout
program halts with `KKTV.KIn` for the list graph, the forest graph of `A` and its edge map, the
weights `S0.rmem (RB + id_j)`, and `Lg = clog 2 n'` in register 28. Memory at addresses
`≥ O + 3M` and real memory outside `[n', n' + M)` are unchanged; no bit is read. -/
theorem layout_triple {L K O Z M n' RB B0 : ℕ} {A : Finset (Fin M)} (S0 : State) (hn : 0 < n')
    (hlab : ∀ j < M, (entry S0.mem L j).1 < n' ∧ (entry S0.mem L j).2.1 < n')
    (hflag : ∀ j < M, S0.mem (K + (entry S0.mem L j).2.2) = kbA A j)
    (hZ : 2 * M ≤ Z) (hZO : Z + 4 * M ≤ O) (hOL : O + 3 * M ≤ L)
    (hKhi : ∀ j < M, O + 3 * M ≤ K + (entry S0.mem L j).2.2)
    (hKw : ∀ j < M, K + (entry S0.mem L j).2.2 < 2 ^ w)
    (hRB : n' + M ≤ RB) (hRBw : ∀ j < M, RB + (entry S0.mem L j).2.2 < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (hnw : 4 * n' + 4 < 2 ^ w)
    (hBw : Z + 5 * M + n' + B0 < 2 ^ w) :
    Triple w p ω (· = S0) (layoutProg L K O Z M n' RB B0)
      (fun o st => o = .normal ∧
        KKTV.KIn n' M A.card B0 Z
          (listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1))
          (forestG (listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1))
            A)
          (forestEmb A) (fun j : Fin M => S0.rmem (RB + (entry S0.mem L j).2.2)) st ∧
        st.regs 28 = Nat.clog 2 n' ∧ st.regs 9 = 0 ∧
        (∀ x, O + 3 * M ≤ x → st.mem x = S0.mem x) ∧
        (∀ x, (x < n' ∨ n' + M ≤ x) → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos)
      (M * 232 + n' * 28 + 120) := by
  have hcM : A.card ≤ M := by simpa using A.card_le_univ
  set c := A.card with hc
  set I := Z + 3 * M with hI
  have hO3 : O + 3 * M + 3 < 2 ^ w := by omega
  have dLO : Disj L (3 * M) O (3 * M) := Or.inr hOL
  have t1 := extract_triple (p := p) (ω := ω) (A := A) S0 hO3 hL dLO hKw
    (fun j hj => Or.inr (hKhi j hj)) hflag
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := c * 64 + 12 + (M * 64 + 12 + (n' * 28 + 20 + 44 + 1) + 1) + 1) fun S1 hS1 => ?_)) ?_
  · obtain ⟨h571, hent1, hF1, hR1, hP1⟩ := hS1
    have t2 := ed_triple (p := p) (ω := ω) (O := O) (I := I) (c := c) S1 h571 (by omega)
      (by omega) (lt_of_le_of_lt (by omega) hO3)
    refine triple_cost_mono (triple_seq t2 (Boruvka.lift (B := M * 64 + 12 + (n' * 28 + 20 + 44 + 1) + 1) fun S2 hS2 => ?_)) le_rfl
    obtain ⟨hed, hF2, hR2, hP2, h572⟩ := hS2
    -- the list is untouched so far
    have hL2 : ∀ x, O + 3 * M ≤ x → S2.mem x = S0.mem x := fun x hx => by
      rw [hF2 x ⟨by omega, Or.inr (by omega)⟩, hF1 x (Or.inr hx)]
    have hent2 : ∀ k < M, entry S2.mem L k = entry S0.mem L k := fun k hk => by
      simp only [entry, ad]
      rw [hL2 _ (by omega), hL2 _ (by omega), hL2 _ (by omega)]
    have t3 := zc_triple (p := p) (ω := ω) (L := L) (Z := Z) (M := M) (N := n') (RB := RB) S2
      (by omega) hL hRB (fun k hk => by rw [hent2 k hk]; exact hRBw k hk) (by omega)
    refine triple_cost_mono (triple_seq t3 (Boruvka.lift (B := n' * 28 + 20 + 44 + 1) fun S3 hS3 => ?_)) le_rfl
    obtain ⟨hzc, hF3, hR3, hP3, h573⟩ := hS3
    have t4 := lg_triple (p := p) (ω := ω) S3 hn hnw
    refine triple_cost_mono (triple_seq t4 (Boruvka.lift (B := 44) fun S4 hS4 => ?_)) le_rfl
    obtain ⟨h284, -, hm4, hr4, hp4, ho4⟩ := hS4
    have h574 : S4.regs 57 = c := by
      rw [ho4 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h573,
        h572]
    have t5 := reg_triple (p := p) (ω := ω) (Z := Z) (M := M) (n' := n') (B0 := B0) S4 h574
      (lt_of_le_of_lt (by omega) hBw)
    refine triple_conseq t5 (fun _ h => h) ?_ le_rfl
    rintro o S5 ⟨ho, hm5, hr5, hp5, r0, r1, r2, r20, r21, r22, r23, r24, r25, r26, r27, r9, r28⟩
    -- memory facts
    have mem53 : S5.mem = S3.mem := by rw [hm5, hm4]
    have rmem53 : S5.rmem = S3.rmem := by rw [hr5, hr4]
    refine ⟨ho, ?_, by rw [r28, h284], r9, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · unfold KKTV.KIn
      refine ⟨r0, r1, r2, r20, r21, r22, r23, r24, r25, r26, r27, fun j => ?_, fun i => ?_,
        fun j => ?_, fun i => ?_⟩
      · -- the forest edge array
        have hj : (j : ℕ) < c := j.2
        obtain ⟨d1, d2, -⟩ := hed j hj
        have h2j : S5.mem (2 * j) = S2.mem (2 * j) := by
          rw [mem53, hF3 _ (Or.inl (by omega))]
        have h2j1 : S5.mem (2 * j + 1) = S2.mem (2 * j + 1) := by
          rw [mem53, hF3 _ (Or.inl (by omega))]
        have hk := hent1 j hj
        set k := forestEmb A ⟨j, hj⟩ with hk'
        obtain ⟨l1, l2⟩ := hlab k k.2
        refine ⟨?_, ?_⟩
        · rw [h2j, d1, hk]
          simp only [ixTr, forestG, listG]
          exact (Nat.mod_eq_of_lt l1).symm
        · rw [h2j1, d2, hk]
          simp only [ixTr, forestG, listG]
          exact (Nat.mod_eq_of_lt l2).symm
      · -- the list ends
        obtain ⟨z1, z2, -⟩ := hzc i i.2
        obtain ⟨l1, l2⟩ := hlab i i.2
        refine ⟨?_, ?_⟩
        · rw [mem53, z1, hent2 i i.2]; simp [listG, Nat.mod_eq_of_lt l1]
        · rw [mem53, z2, hent2 i i.2]; simp [listG, Nat.mod_eq_of_lt l2]
      · -- the edge map
        have hj : (j : ℕ) < c := j.2
        obtain ⟨-, -, d3⟩ := hed j hj
        have hIj : S5.mem (Z + 3 * M + j) = S2.mem (I + j) := by
          rw [mem53, hF3 _ (Or.inr (by omega))]
        rw [hIj, d3, hent1 j hj]
        simp [ixTr, forestEmb]
      · -- the weights
        obtain ⟨-, -, z3⟩ := hzc i i.2
        rw [rmem53, z3, hent2 i i.2, hR2, hR1]
    · rw [mem53, hF3 x (Or.inr (by omega)), hL2 x hx]
    · rw [rmem53, hR3 x hx, hR2, hR1]
    · rw [hp5, hp4, hP3, hP2, hP1]
  · have : c * 64 ≤ M * 64 := by omega
    omega

end Layout

/-! ### The light filter stage of a node -/

section LightNode

open Classical

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}
variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {wt : Fin m → ℝ}
  {Lb : Fin n → ℕ}

/-- **The light filter stage**: the layout, then (if the forest is nonempty) the fast verifier
and the keep pass, or (if it is empty) a copy of the list. -/
def lightNode (L K O Z M n' RB B0 Oout : ℕ) : Stmt :=
  .seq (layoutProg L K O Z M n' RB B0)
    (.cond (.reg 1) (.seq KKTV.kktVerifyFast (keepList L (Z + 2 * M) 50 Oout M))
      (.seq (.assign 201 (.const M)) (copyList L Oout)))

/-- The cost of the light filter stage. -/
def lightCost (n' M : ℕ) : ℕ :=
  1226 * M + 837 * n' + 240 * (Nat.clog 2 n' * M) + 127 * (Nat.clog 2 n' * n') + 344

lemma clog_le_log_succ (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) n).le

/-- **The cost is `O((n' + M) log n')`.** -/
lemma lightCost_le (n' M : ℕ) :
    lightCost n' M ≤ 1466 * (n' + M) * (Nat.log 2 n' + 1) + 344 := by
  unfold lightCost
  have h := clog_le_log_succ n'
  have h1 : Nat.clog 2 n' * M ≤ (Nat.log 2 n' + 1) * M := Nat.mul_le_mul_right _ h
  have h2 : Nat.clog 2 n' * n' ≤ (Nat.log 2 n' + 1) * n' := Nat.mul_le_mul_right _ h
  nlinarith

/-- **The light filter stage of a KKT node.** From a state holding

* a node list at `L` (length `M`) representing `(B, Y)` with labels `< n'`;
* the original weights `wt` (injective) at real addresses `RB + e`;
* the flags of the forest `F = msfOf G wt B S` (`S ⊆ Y`) at `K + e`, `0`/`1`;

`lightNode` halts with a list at `Oout` (length in register 57) representing the light child
`(B, lightB G wt B F Y)`, at cost `lightCost n' M = O((n' + M) log n')` (`lightCost_le`). The
empty forest is handled by the copy branch. -/
theorem lightNode_triple {L K O Z M n' RB B0 Oout w₀ w₁ : ℕ} (S0 : State) (hn : 0 < n')
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hinj : Function.Injective wt)
    (hLb : ∀ x, Lb x < n') {S : Finset (Fin m)} (hSY : S ⊆ Y)
    (hW : ∀ e : Fin m, S0.rmem (RB + e) = wt e)
    (hflagF : ∀ e : Fin m, S0.mem (K + e) = if e ∈ KKTRec.msfOf G wt B S then 1 else 0)
    (hZ : 2 * M ≤ Z) (hZO : Z + 4 * M ≤ O) (hOL : O + 3 * M ≤ L) (hOK : O + 3 * M ≤ K)
    (hKw : K + m < 2 ^ w) (hRB : n' + M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hL : L + 3 * M + 3 < 2 ^ w) (hnw : 4 * n' + 4 < 2 ^ w) (hBw : Z + 5 * M + n' + B0 < 2 ^ w)
    (h01 : w₀ ≤ w₁) (h1 : w₁ ≤ w) (hZL : 4 * n' + 2 * (Nat.clog 2 n' * n') ≤ Z)
    (hLgw : Nat.clog 2 n' < 2 ^ w₁) (hBm : 2 * M + 4 * n' ≤ B0)
    (hW0 : B0 + 3 * n' + 2 * M + 2 < 2 ^ w₀) (hZ0 : 2 ^ w₀ ≤ Z)
    (hZw : Z + 4 * M + 3 * n' + 2 < 2 ^ w₁) (hLhi : 2 ^ w₁ ≤ L) (hOhi : 2 ^ w₁ ≤ Oout)
    (hOo : Oout + 3 * M + 3 < 2 ^ w) (dLO : Disj L (3 * M) Oout (3 * M)) :
    Triple w p ω (· = S0) (lightNode L K O Z M n' RB B0 Oout)
      (fun o st => o = .normal ∧
        RepL G B (KKTRec.lightB G wt B (KKTRec.msfOf G wt B S) Y) Lb
          (listAt st.mem Oout (st.regs 57)))
      (lightCost n' M) := by
  set F := KKTRec.msfOf G wt B S with hFd
  set R : ℕ → ℝ := fun j => S0.rmem (RB + (entry S0.mem L j).2.2) with hRd
  have hwt0 : ∀ j < M, ∀ h : (entry S0.mem L j).2.2 < m, R j = wt ⟨_, h⟩ := fun j _ h => by
    simp only [hRd]; exact hW ⟨_, h⟩
  set A0 := forestIx (repOfL hR wt R hwt0) F with hA0
  have hcM : A0.card ≤ M := by simpa using A0.card_le_univ
  have hidlt : ∀ j < M, (entry S0.mem L j).2.2 < m := fun j hj =>
    hR.idlt _ (entry_mem_listAt hj)
  have hlab : ∀ j < M, (entry S0.mem L j).1 < n' ∧ (entry S0.mem L j).2.1 < n' := fun j hj => by
    obtain ⟨e1, e2⟩ := hR.ends _ (entry_mem_listAt hj) (hidlt j hj)
    exact ⟨e1 ▸ hLb _, e2 ▸ hLb _⟩
  have hflag : ∀ j < M, S0.mem (K + (entry S0.mem L j).2.2) = kbA A0 j := fun j hj => by
    have h := hflagF ⟨_, hidlt j hj⟩
    simp only at h
    rw [h]
    unfold kbA
    have hmem : (⟨j, hj⟩ : Fin M) ∈ A0 ↔ (⟨(entry S0.mem L j).2.2, hidlt j hj⟩ : Fin m) ∈ F := by
      simp [hA0, forestIx]
    by_cases hc : (⟨(entry S0.mem L j).2.2, hidlt j hj⟩ : Fin m) ∈ F
    · have hx : ∃ h : j < M, (⟨j, h⟩ : Fin M) ∈ A0 := ⟨hj, hmem.2 hc⟩
      simp only [hc, hx, ite_true]
    · have hx : ¬∃ h : j < M, (⟨j, h⟩ : Fin M) ∈ A0 := by
        rintro ⟨h', hh⟩; exact hc (hmem.1 hh)
      simp only [hc, hx, ite_false]
  have t1 := layout_triple (p := p) (ω := ω) (A := A0) S0 hn hlab hflag hZ hZO hOL
    (fun j _ => by omega) (fun j hj => by have := hidlt j hj; omega) hRB
    (fun j hj => by have := hidlt j hj; omega) hL hnw hBw
  set Bv := 809 * n' + 640 * M + 127 * (Nat.clog 2 n' * n') + M * (240 * Nat.clog 2 n' + 250) +
    200 + (M * (40 + 64) + 20) + 1 with hBv
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := 1 + Bv + 1) fun S1 hS1 => ?_)) ?_
  · obtain ⟨hK1, h28, h9, hF1, -, -⟩ := hS1
    -- the list is unchanged
    have hE : ∀ j, entry S1.mem L j = entry S0.mem L j := fun j => by
      simp only [entry, ad]
      rw [hF1 _ (by omega), hF1 _ (by omega), hF1 _ (by omega)]
    have hlist : listAt S1.mem L M = listAt S0.mem L M := by
      unfold listAt; congr 1; funext i; exact hE i
    have hR1 : RepL G B Y Lb (listAt S1.mem L M) := hlist ▸ hR
    have hwt1 : ∀ j < M, ∀ h : (entry S1.mem L j).2.2 < m, R j = wt ⟨_, h⟩ := fun j hj h => by
      have h' : (entry S0.mem L j).2.2 < m := hE j ▸ h
      rw [hwt0 j hj h']
      congr 2; rw [hE j]
    have hA : forestIx (repOfL hR1 wt R hwt1) F = A0 := by
      ext j; simp [hA0, forestIx, hE]
    have hG : listG n' M hn (fun j => (entry S1.mem L j).1) (fun j => (entry S1.mem L j).2.1) =
        listG n' M hn (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) := by
      simp only [hE]
    have hK1' : KKTV.KIn n' M (forestIx (repOfL hR1 wt R hwt1) F).card B0 Z
        (listG n' M hn (fun j => (entry S1.mem L j).1) (fun j => (entry S1.mem L j).2.1))
        (forestG (listG n' M hn (fun j => (entry S1.mem L j).1)
          (fun j => (entry S1.mem L j).2.1)) (forestIx (repOfL hR1 wt R hwt1) F))
        (forestEmb (forestIx (repOfL hR1 wt R hwt1) F)) (fun j => R j) S1 := by
      rw [hG, hA]; exact hK1
    have hr1 : S1.regs 1 = A0.card := hK1.2.1
    rcases Nat.eq_zero_or_pos A0.card with h0 | hpos
    · -- the empty forest: copy the list
      have he : (Expr.reg 1).eval w S1 = some 0 := by simp [Expr.eval, hr1, h0]
      have hFe : F = ∅ := msfOf_empty_of_ix hR wt R hwt0 hSY (Finset.card_eq_zero.1 h0)
      have hMw : M < 2 ^ w := by omega
      set S2 : State := { S1 with regs := Function.update S1.regs 201 M } with hS2
      have ta := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S1) (r := 201)
        (e := .const M) (v := M) (by simp [Expr.eval, hMw])
      have tc := copyList_triple (p := p) (ω := ω) (L := L) (O := Oout) (M := M) S2
        (by simp [hS2]) hOo hL dLO
      refine triple_cost_mono (CCLin.T_condF he (CCLin.T_seq ta (triple_conseq tc (fun _ h => h)
        (fun o st h => ⟨h.1, ?_⟩) le_rfl))) ?_
      · obtain ⟨-, h57, hl, -⟩ := h
        rw [h57, hl, hS2, hlist, hFe]
        exact hR.light_empty wt
      · simp only [Expr.size, hBv]
        generalize M * (240 * Nat.clog 2 n' + 250) = X
        generalize Nat.clog 2 n' * n' = Y
        omega
    · -- the forest is nonempty: the fast verifier and the keep pass
      have he : (Expr.reg 1).eval w S1 = some A0.card := by simp [Expr.eval, hr1]
      have hc1 : (forestIx (repOfL hR1 wt R hwt1) F).card = A0.card := by rw [hA]
      have tl := lightFull_triple (p := p) (ω := ω) (L := L) (O := Oout) (M := M) (B0 := B0)
        (Z := Z) (Lg := Nat.clog 2 n') S1 hn hR1 R hwt1 hinj hLb hSY (by rw [hc1]; exact hpos)
        h01 h1 (Nat.le_pow_clog (by norm_num) n') hZL hLgw (by rw [hc1]; omega)
        (by rw [hc1]; omega) hZ0 (by rw [hc1]; omega) hK1' h28 (by rw [h9]; positivity) hLhi
        hOhi hOo hL dLO
      refine triple_cost_mono (CCLin.T_condT he (by omega) tl) ?_
      simp only [Expr.size, hBv]
      rw [hc1]
      generalize M * (240 * Nat.clog 2 n' + 250) = X
      generalize Nat.clog 2 n' * n' = Y
      omega
  · unfold lightCost
    simp only [hBv]
    ring_nf
    exact le_refl _

end LightNode

end

end ExactMinCut.Model.Programs.KKTNode

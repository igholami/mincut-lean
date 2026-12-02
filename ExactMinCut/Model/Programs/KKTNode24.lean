import Mathlib
import ExactMinCut.Model.Programs.KKTNode23

/-!
# Compacted-list KKT, part 24: list order through the Borůvka rounds

The rounds of `KKTNode4b` state the child list only up to the represented set. Here they are
restated with the **order** of the identifiers: the child list is a relabelled, loop-dropping
`compactL` of the input (`round1TO_triple`), so its identifiers form a sublist of the input's
(`round2RTO_triple`). With `sublist_eq_filter`, a duplicate-free sublist is determined by its
set: the child's identifier list is the input's filtered by membership.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### List facts -/

/-- The identifiers of a relabelled, loop-dropping list are a sublist of the original's. -/
lemma compactL_ids_sublist (P : ℕ → ℕ) (l : List (ℕ × ℕ × ℕ)) :
    ((compactL P l).map fun t => t.2.2).Sublist (l.map fun t => t.2.2) := by
  induction l with
  | nil => simp [compactL]
  | cons a l ih =>
    by_cases h : P a.1 ≠ P a.2.1
    · have e : compactL P (a :: l) = (P a.1, P a.2.1, a.2.2) :: compactL P l := by
        simp [compactL, h]
      rw [e]; simpa using ih
    · have e : compactL P (a :: l) = compactL P l := by simp [compactL, h]
      rw [e]; simpa using ih.cons _

/-- A sublist of a duplicate-free list is the filter of the list by membership in it. -/
lemma sublist_eq_filter {α : Type*} [DecidableEq α] {l l' : List α} (hs : l'.Sublist l)
    (hn : l.Nodup) : l' = l.filter (fun x => decide (x ∈ l')) := by
  induction hs with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    have hn' := (List.nodup_cons.1 hn)
    have ha : a ∉ l₁ := fun h' => hn'.1 (h.subset h')
    simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, ite_false]
    exact ih hn'.2
  | @cons_cons l₁ l₂ a h ih =>
    have hn' := (List.nodup_cons.1 hn)
    simp only [List.filter_cons, List.mem_cons, true_or, decide_true, ite_true]
    congr 1
    rw [ih hn'.2]
    refine List.filter_congr fun x hx => ?_
    have hxa : x ≠ a := fun e => hn'.1 (e ▸ hx)
    simp [hxa, hx]

section StageTO

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem compStageTO {n m M L P O n' : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y S : Finset (Fin m)}
    {Lb L' : Fin n → ℕ} (S0 : State) (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w)
    (hP : P + n < 2 ^ w) (dLO : KKTMachine.Disj L (3 * M) O (3 * M))
    (dPO : KKTMachine.Disj P n O (3 * M))
    (hu : ∀ j < M, S0.mem (ad L j 0) < n ∧ S0.mem (ad L j 1) < n)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hlt : ListLT (listAt S0.mem L M) n')
    (hlab' : ∀ x y, L' x = L' y ↔ G.Joined (B ∪ S) x y)
    (hPL : ∀ x, Lb x < n' → L' x = S0.mem (P + Lb x)) :
    Triple w p ω (· = S0) (compList L P O M)
      (fun o st => o = .normal ∧
        RepL G (B ∪ S) (Y \ S) L' (listAt st.mem O (st.regs 57)) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos ∧
        listAt st.mem O (st.regs 57) = compactL (fun x => S0.mem (P + x)) (listAt S0.mem L M))
      (M * 124 + 20) := by
  have h := compList_triple (w := w) (p := p) (ω := ω) S0 hO hL hP dLO dPO hu
  refine triple_conseq h (fun _ hx => hx) (fun o st hst => ?_) le_rfl
  obtain ⟨ho, -, hlist, hfr, hr, hpos⟩ := hst
  refine ⟨ho, ?_, hfr, hr, by simpa using hpos, ?_⟩
  rotate_left
  · rw [hlist]
    rw [listAt, compactL, ← range_filterMap_eq (fun j => entry S0.mem L j)]
    rfl
  rw [hlist]
  have hc := hR.compactT hlt hlab' (P := fun x => S0.mem (P + x)) hPL
  have heq : (List.range M).filterMap (fun j =>
      if S0.mem (P + S0.mem (ad L j 0)) ≠ S0.mem (P + S0.mem (ad L j 1))
      then some (relab S0.mem L P j) else none) =
      compactL (fun x => S0.mem (P + x)) (listAt S0.mem L M) := by
    rw [listAt, compactL, ← range_filterMap_eq (fun j => entry S0.mem L j)]
    rfl
  rw [heq]; exact hc

end StageTO

section RoundTO

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem round1TO_triple {n m M n' L A RB Bc Bb Co FL O w₀ : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y : Finset (Fin m)} {wt : Fin m → ℝ} {Lb : Fin n → ℕ} (S0 : State)
    (hn : 0 < n') (hn'n : n' ≤ n) (hLay : Boruvka.Lay w₀ n' M Bc Bb Co A) (hle : w₀ ≤ w)
    (hLhi : 2 ^ w₀ ≤ L) (hLF : L + 3 * M ≤ FL) (hFO : FL + m ≤ O) (hBcO : Bc + n ≤ O)
    (hOw : O + 3 * M + 3 < 2 ^ w) (hRB : M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLt : ListLT (listAt S0.mem L M) n')
    (hwt : ∀ e : Fin m, S0.rmem (RB + e) = wt e) (hw : Function.Injective wt) :
    Triple w p ω (· = S0) (round1 n' M L A RB Bc Bb Co FL O)
      (fun o st => o = .normal ∧
        (∀ e : Fin m, st.mem (FL + e) =
          if e ∈ KKTRec.boruvkaSel G wt B Y then 1 else S0.mem (FL + e)) ∧
        (∃ c, c ≤ n' ∧ ∃ L' : Fin n → ℕ,
          RepL G (B ∪ KKTRec.boruvkaSel G wt B Y) (Y \ KKTRec.boruvkaSel G wt B Y) L'
            (listAt st.mem O (st.regs 57)) ∧ ListLT (listAt st.mem O (st.regs 57)) c) ∧
        (∀ x, 2 ^ w₀ ≤ x → (x < FL ∨ FL + m ≤ x) → (x < O ∨ O + 3 * M ≤ x) →
          st.mem x = S0.mem x) ∧
        (∀ x, M ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        ∃ P : ℕ → ℕ, listAt st.mem O (st.regs 57) = compactL P (listAt S0.mem L M))
      (366 * n' + 1344 * M + 180) := by
  have W := hLay.hW; have h1 := hLay.hA; have h2 := hLay.hBb; have h3 := hLay.hCo
  have h4 := hLay.hBc
  have hpow : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hle
  set R : ℕ → ℝ := fun j => S0.rmem (RB + (entry S0.mem L j).2.2) with hRdef
  have hRep : Rep G B Y wt Lb M (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1)
      (fun j => (entry S0.mem L j).2.2) R :=
    repOfL hR wt R (fun j _ h => hwt ⟨_, h⟩)
  have hidm : ∀ j < M, (entry S0.mem L j).2.2 < m := fun j hj => hRep.idlt j hj
  have hU : ∀ j < M, (entry S0.mem L j).1 < n' ∧ (entry S0.mem L j).2.1 < n' := fun j hj =>
    hLt _ (entry_mem_listAt hj)
  -- stage 1: the adaptor
  have t1 := adapt_triple (w := w) (p := p) (ω := ω) (L := L) (A := A) (RB := RB) (M := M) S0
    (by omega) (by omega) (Or.inr (by omega)) hRB
    (fun k hk => by have := hidm k hk; omega)
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := 366 * n' + 1280 * M + 160)
    fun S1 hS1 => ?_)) (by omega)
  obtain ⟨hE1, hF1, hR1, hP1⟩ := hS1
  -- stage 2: load the Borůvka registers
  have t2 := setK_triple (w := w) (p := p) (ω := ω) (bRegs n' M Bc Bb Co A) S1
    (fun x hx => by
      simp only [bRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
  refine triple_cost_mono (triple_seq (triple_cost_mono (B' := 22) t2 (by simp [bRegs]))
    (Boruvka.lift (B := 366 * n' + 1280 * M + 137) fun S2 hS2 => ?_)) (by omega)
  subst hS2
  -- stage 3: the Borůvka step on the list graph
  have hBase : Boruvka.Base n' M Bc Bb Co A
      { S1 with regs := regsK S1.regs (bRegs n' M Bc Bb Co A) } := by
    simp [Boruvka.Base, regsK, bRegs, Function.update]
  have h9 : ({ S1 with regs := regsK S1.regs (bRegs n' M Bc Bb Co A) } : State).regs 9 < 2 ^ w₀ := by
    simp [regsK, bRegs, Function.update]
  have hE : ∀ j : Fin M,
      ({ S1 with regs := regsK S1.regs (bRegs n' M Bc Bb Co A) } : State).mem (A + 2 * j) =
        ((listG n' M hn (fun j => (entry S0.mem L j).1)
          (fun j => (entry S0.mem L j).2.1)).ends j).1 ∧
      ({ S1 with regs := regsK S1.regs (bRegs n' M Bc Bb Co A) } : State).mem (A + 2 * j + 1) =
        ((listG n' M hn (fun j => (entry S0.mem L j).1)
          (fun j => (entry S0.mem L j).2.1)).ends j).2 := fun j => by
    obtain ⟨a, b, -⟩ := hE1 j j.2
    simp only [listG]
    rw [Nat.mod_eq_of_lt (hU j j.2).1, Nat.mod_eq_of_lt (hU j j.2).2]
    exact ⟨a, b⟩
  have hRm : ∀ j : Fin M,
      ({ S1 with regs := regsK S1.regs (bRegs n' M Bc Bb Co A) } : State).rmem j = R j :=
    fun j => (hE1 j j.2).2.2
  have t3 := stepP (w := w) (p := p) (ω := ω) (G' := listG n' M hn (fun j => (entry S0.mem L j).1)
    (fun j => (entry S0.mem L j).2.1)) (R := R) hle hLay _ hBase hE hRm h9
  refine triple_cost_mono (triple_seq t3
    (Boruvka.lift (B := 188 * M + 33) fun S3 hS3 => ?_)) (by omega)
  obtain ⟨hFH, hm3, hr3, hp3⟩ := hS3
  have hm30 : ∀ x, 2 ^ w₀ ≤ x → S3.mem x = S0.mem x := fun x hx => by
    rw [hm3 x hx]; exact hF1 x (Or.inr (by omega))
  have hent3 : ∀ j, entry S3.mem L j = entry S0.mem L j := fun j => by
    simp only [entry, ad]
    rw [hm30 _ (by omega), hm30 _ (by omega), hm30 _ (by omega)]
  -- stage 4: record the selection
  have hsel : ∀ k < M, (S3.mem (4 * k) ≠ S3.mem (4 * k + 1) ↔
      ((fun j => (entry S0.mem L j).1) k ≠ (fun j => (entry S0.mem L j).2.1) k ∧
        (Boruvka.bestP (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) R M
            ((fun j => (entry S0.mem L j).1) k) = k + 1 ∨
          Boruvka.bestP (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) R M
            ((fun j => (entry S0.mem L j).2.1) k) = k + 1))) := fun k hk => by
    have h := BoruvkaMSF.sel_iff_H hFH.2 ⟨k, hk⟩
    simp only at h
    rw [Ne, h, not_not]
    simp only [Boruvka.sel, mem_filter, mem_univ, true_and]
    exact selP_listG (fun j hj => hU j hj) hk
  have t4 := rec_triple (w := w) (p := p) (ω := ω) (L := L) (FL := FL) (M := M) S3
    (by omega) (by omega) hLF (by omega)
    (fun k hk => by rw [hent3]; have := hidm k hk; omega) hsel
  refine triple_cost_mono (triple_seq t4
    (Boruvka.lift (B := M * 124 + 20) fun S4 hS4 => ?_)) (by omega)
  obtain ⟨hfl4, hlo4, hr4, hp4⟩ := hS4
  -- stage 5: contraction
  obtain ⟨c, π, -, hlab, hsurj, hπ, -⟩ := hFH.1
  have hlab' := labT hRep hw hU hn π hπ
  have hm40 : ∀ x, 2 ^ w₀ ≤ x → x < FL → S4.mem x = S0.mem x := fun x hx hxF => by
    rw [hlo4 x hxF]; exact hm30 x hx
  have hlist4 : listAt S4.mem L M = listAt S0.mem L M :=
    listAt_congr (fun i hi t ht => by unfold ad; exact hm40 _ (by omega) (by omega))
  have hR4 : RepL G B Y Lb (listAt S4.mem L M) := by rw [hlist4]; exact hR
  have hLt4 : ListLT (listAt S4.mem L M) n' := by rw [hlist4]; exact hLt
  have hu5 : ∀ j < M, S4.mem (ad L j 0) < n ∧ S4.mem (ad L j 1) < n := fun j hj => by
    rw [hm40 _ (by unfold ad; omega) (by unfold ad; omega),
      hm40 _ (by unfold ad; omega) (by unfold ad; omega)]
    exact ⟨by have := (hU j hj).1; simp only [entry] at this; omega,
      by have := (hU j hj).2; simp only [entry] at this; omega⟩
  have hPL : ∀ x, Lb x < n' → newLab Lb n' c π x = S4.mem (Bc + Lb x) := fun x hb => by
    simp only [newLab, hb, ↓reduceDIte]
    rw [hlo4 _ (by omega)]
    exact (hlab ⟨Lb x, hb⟩).symm
  have t5 := compStageTO (w := w) (p := p) (ω := ω) (n := n) (M := M) (L := L) (P := Bc) (O := O)
    (G := G) (B := B) (Y := Y) (S := KKTRec.boruvkaSel G wt B Y) (Lb := Lb)
    (L' := newLab Lb n' c π) S4 hOw (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl hBcO) hu5 hR4 hLt4 hlab' hPL
  refine triple_conseq t5 (fun _ h => h) (fun o st hst => ?_) le_rfl
  obtain ⟨ho, hrep5, hfr5, hr5, hp5, hcl5⟩ := hst
  have hLnew : ∀ x, Lb x < n' → newLab Lb n' c π x < c := fun x hb => by
    simp only [newLab, hb, ↓reduceDIte]; exact (π _).2
  refine ⟨ho, fun e => ?_, ⟨c, ?_, _, hrep5, RepL.childLT hR hLt hrep5 hLnew⟩,
    fun x hx hx1 hx2 => ?_, fun x hx => ?_, ?_, ⟨_, by rw [hcl5, hlist4]⟩⟩
  · have he := e.2
    rw [hfr5 _ (Or.inl (by omega)), hfl4 e]
    unfold recFlag
    have key : (∃ j < M, ((fun j => (entry S0.mem L j).1) j ≠ (fun j => (entry S0.mem L j).2.1) j ∧
        (Boruvka.bestP (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) R M
            ((fun j => (entry S0.mem L j).1) j) = j + 1 ∨
          Boruvka.bestP (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) R M
            ((fun j => (entry S0.mem L j).2.1) j) = j + 1)) ∧
          (entry S3.mem L j).2.2 = (e : ℕ)) ↔ e ∈ KKTRec.boruvkaSel G wt B Y := by
      simp only [hent3]
      exact exists_sel_iff hRep hw e
    by_cases hs : e ∈ KKTRec.boruvkaSel G wt B Y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (key.2 hs)), ite_eq_left_of_eq_true _ _ (eq_true hs)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hs (key.1 h))),
        ite_eq_right_of_eq_false _ _ (eq_false hs)]
      exact hm30 _ (by omega)
  · simpa using Fintype.card_le_of_surjective π hsurj
  · rw [hfr5 x hx2]
    rcases hx1 with hx1 | hx1
    · exact hm40 x hx hx1
    · have hf := hfl4 (x - FL)
      rw [show FL + (x - FL) = x by omega] at hf
      rw [hf]
      unfold recFlag
      rw [ite_eq_right_of_eq_false]
      · show S3.mem (FL + (x - FL)) = _
        rw [show FL + (x - FL) = x by omega]; exact hm30 x hx
      · refine eq_false ?_
        rintro ⟨j, hj, -, hid⟩
        simp only [hent3] at hid
        have := hidm j hj; omega
  · rw [hr5, hr4, hr3]; exact hR1 x hx
  · rw [hp5, hp4, hp3]; exact hP1

/-- `round1R` (sizes in registers) with the listed bound. -/
theorem round1RTO_triple {n m M n' L A RB Bc Bb Co FL O w₀ : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y : Finset (Fin m)} {wt : Fin m → ℝ} {Lb : Fin n → ℕ} (S0 : State)
    (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hn : 0 < n') (hn'n : n' ≤ n) (hLay : Boruvka.Lay w₀ n' M Bc Bb Co A) (hle : w₀ ≤ w)
    (hLhi : 2 ^ w₀ ≤ L) (hLF : L + 3 * M ≤ FL) (hFO : FL + m ≤ O) (hBcO : Bc + n ≤ O)
    (hOw : O + 3 * M + 3 < 2 ^ w) (hRB : M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLt : ListLT (listAt S0.mem L M) n')
    (hwt : ∀ e : Fin m, S0.rmem (RB + e) = wt e) (hw : Function.Injective wt) :
    Triple w p ω (· = S0) (round1R L A RB Bc Bb Co FL O)
      (fun o st => o = .normal ∧ ((∀ e : Fin m, st.mem (FL + e) =
          if e ∈ KKTRec.boruvkaSel G wt B Y then 1 else S0.mem (FL + e)) ∧
        (∃ c, c ≤ n' ∧ ∃ L' : Fin n → ℕ,
          RepL G (B ∪ KKTRec.boruvkaSel G wt B Y) (Y \ KKTRec.boruvkaSel G wt B Y) L'
            (listAt st.mem O (st.regs 57)) ∧ ListLT (listAt st.mem O (st.regs 57)) c) ∧
        (∀ x, 2 ^ w₀ ≤ x → (x < FL ∨ FL + m ≤ x) → (x < O ∨ O + 3 * M ≤ x) →
          st.mem x = S0.mem x) ∧
        (∀ x, M ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        ∃ P : ℕ → ℕ, listAt st.mem O (st.regs 57) = compactL P (listAt S0.mem L M)) ∧
        st.regs 200 = S0.regs 200 ∧ st.regs 201 = S0.regs 201)
      (366 * n' + 1344 * M + 180) := by
  have base := round1TO_triple (w := w) (p := p) (ω := ω) S0 hn hn'n hLay hle hLhi hLF hFO hBcO
    hOw hRB hRBw hR hLt hwt hw
  have hnw : n' < 2 ^ w := by omega
  have hMw : M < 2 ^ w := by omega
  exact triple_conseq (triple_keeps S0 (keeps_round1R L A RB Bc Bb Co FL O)
    (triple_of_sim sim_round1 (fun st h => by subst h; exact ⟨h200, h201, hnw, hMw⟩) base))
    (fun _ h => h) (fun o st ⟨⟨ho, a, b, c, d, e, q⟩, f, g⟩ => ⟨ho, ⟨a, b, c, d, e, q⟩, f, g⟩) le_rfl


/-- Two rounds, with the child's identifiers a sublist of the input's. -/
theorem round2RTO_triple {n m M n' L A RB Bc Bb Co FL O w₀ : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y : Finset (Fin m)} {wt : Fin m → ℝ} {Lb : Fin n → ℕ} (S0 : State)
    (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hn : 0 < n') (hn'n : n' ≤ n) (hLay : ∀ M' ≤ M, Boruvka.Lay w₀ n' M' Bc Bb Co A)
    (hle : w₀ ≤ w) (hLhi : 2 ^ w₀ ≤ L) (hLF : L + 3 * M ≤ FL) (hFO : FL + m ≤ O)
    (hBcO : Bc + n ≤ O) (hOw : O + 3 * M + 3 < 2 ^ w) (hRB : M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLt : ListLT (listAt S0.mem L M) n')
    (hwt : ∀ e : Fin m, S0.rmem (RB + e) = wt e) (hw : Function.Injective wt) :
    Triple w p ω (· = S0) (round2R L A RB Bc Bb Co FL O)
      (fun o st => o = .normal ∧
        (∀ e : Fin m, st.mem (FL + e) =
          if e ∈ KKTRec.boruvka2Sel G wt B Y then 1 else S0.mem (FL + e)) ∧
        st.regs 57 ≤ M ∧
        (∃ L' : Fin n → ℕ,
          RepL G (B ∪ KKTRec.boruvka2Sel G wt B Y) (Y \ KKTRec.boruvka2Sel G wt B Y) L'
            (listAt st.mem O (st.regs 57)) ∧ ListLT (listAt st.mem O (st.regs 57)) n') ∧
        (∀ x, 2 ^ w₀ ≤ x → x < FL → (x < L ∨ L + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, M ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        st.regs 200 = n' ∧
        ((listAt st.mem O (st.regs 57)).map fun t => t.2.2).Sublist
          ((listAt S0.mem L M).map fun t => t.2.2))
      (732 * n' + 2792 * M + 500) := by
  have hM0 : M ≤ M := le_rfl
  set S₁ := KKTRec.boruvkaSel G wt B Y with hS₁
  -- round 1
  have t1 := round1RTO_triple (w := w) (p := p) (ω := ω) (G := G) (B := B) (Y := Y) (wt := wt)
    (Lb := Lb) S0 h200 h201 hn hn'n (hLay M hM0) hle hLhi hLF hFO hBcO hOw hRB hRBw hR hLt hwt hw
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := 366 * n' + 1448 * M + 300)
    fun S1 hS1 => ?_)) (by omega)
  obtain ⟨⟨hfl1, ⟨c₁, hc₁, L₁, hrep₁, hlt₁⟩, hfr1, hr1, hp1, P₁, hq1⟩, g200, g201⟩ := hS1
  set M₂ := S1.regs 57 with hM₂
  have hM₂M : M₂ ≤ M := by
    have := RepL.length_le hR hrep₁ subset_union_left sdiff_subset
    simpa [listAt] using this
  -- set the length register
  set S2 : State := { S1 with regs := Function.update S1.regs 201 M₂ } with hS2
  have tA : Triple w p ω (· = S1) (.assign 201 (.reg 57)) (fun o x => o = .normal ∧ x = S2) 2 :=
    CCLin.T_assign (by simp [Expr.eval, hM₂])
  refine triple_cost_mono (triple_seq tA (Boruvka.lift (B := 366 * n' + 1448 * M + 297)
    fun S2' hS2' => ?_)) (by omega)
  subst hS2'
  -- copy the child list back to `L`
  have dOL : Disj O (3 * M₂) L (3 * M₂) := by unfold Disj; omega
  have tC := copyList_triple (w := w) (p := p) (ω := ω) (L := O) (O := L) (M := M₂) S2
    (by simp [hS2]) (by omega) (by omega) dOL
  refine triple_cost_mono (triple_seq tC (Boruvka.lift (B := 366 * n' + 1344 * M + 180)
    fun S3 hS3 => ?_)) (by nlinarith)
  obtain ⟨h57₃, hlist₃, hF3, hR3, hp3, h200₃, h201₃⟩ := hS3
  have hrep₃ : RepL G (B ∪ S₁) (Y \ S₁) L₁ (listAt S3.mem L M₂) := by
    rw [hlist₃]
    exact hrep₁
  have hlt₃ : ListLT (listAt S3.mem L M₂) n' := by
    rw [hlist₃]
    exact hlt₁.mono hc₁
  -- round 2
  have hwt3 : ∀ e : Fin m, S3.rmem (RB + e) = wt e := fun e => by
    rw [hR3]; simp only [hS2]; rw [hr1 _ (by omega)]; exact hwt e
  have t2 := round1RTO_triple (w := w) (p := p) (ω := ω) (G := G) (B := B ∪ S₁) (Y := Y \ S₁)
    (wt := wt) (Lb := L₁) S3 (by rw [h200₃]; simp [hS2, g200, h200])
    (by rw [h201₃]; simp [hS2]) hn hn'n (hLay M₂ hM₂M) hle hLhi (by omega) hFO hBcO
    (by omega) (by omega) hRBw hrep₃ hlt₃ hwt3 hw
  refine triple_conseq t2 (fun _ h => h) (fun o st hst => ?_) (by have := hM₂M; omega)
  obtain ⟨ho, ⟨hfl2, ⟨c₂, hc₂, L₂, hrep₂, hlt₂⟩, hfr2, hr2, hp2, P₂, hq2⟩, f200, f201⟩ := hst
  set S₂ := KKTRec.boruvkaSel G wt (B ∪ S₁) (Y \ S₁) with hS₂
  have e2 : KKTRec.boruvka2Sel G wt B Y = S₁ ∪ S₂ := rfl
  have hM3 : S3.regs 201 = M₂ := by rw [h201₃]; simp [hS2]
  have hlen2 : st.regs 57 ≤ M₂ := by
    have := RepL.length_le hrep₃ hrep₂ subset_union_left sdiff_subset
    simpa [listAt] using this
  refine ⟨ho, fun e => ?_, le_trans hlen2 hM₂M, ⟨L₂, ?_, hlt₂.mono hc₂⟩,
    fun x hx hxF hxL => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · -- flags
    have he := e.2
    rw [hfl2 e, hF3 _ (Or.inr (by omega))]
    show (if e ∈ S₂ then 1 else S1.mem (FL + e)) = _
    rw [hfl1 e]
    by_cases h2 : e ∈ S₂ <;> by_cases h1 : e ∈ S₁ <;> simp [e2, h1, h2, ← hS₁]
  · rw [e2, ← union_assoc,
      show Y \ (S₁ ∪ S₂) = (Y \ S₁) \ S₂ by ext; simp only [mem_sdiff, mem_union]; tauto]
    exact hrep₂
  · -- memory frame
    rw [hfr2 x hx (Or.inl hxF) (Or.inl (by omega)), hF3 x (by omega)]
    simp only [hS2]
    exact hfr1 x hx (Or.inl hxF) (Or.inl (by omega))
  · rw [hr2 x (by omega), hR3]; simp only [hS2]; exact hr1 x hx
  · rw [hp2, hp3]; simp [hS2, hp1]
  · rw [f200, h200₃]; simp [hS2, g200, h200]
  · rw [hq2, hlist₃]
    refine (compactL_ids_sublist P₂ _).trans ?_
    show ((listAt S1.mem O (S1.regs 57)).map fun t => t.2.2).Sublist _
    rw [hq1]
    exact compactL_ids_sublist P₁ _

end RoundTO

end

end ExactMinCut.Model.Programs.KKTNode

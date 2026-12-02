import Mathlib
import ExactMinCut.Model.Programs.KKTNode10

/-!
# Compacted-list KKT, part 11: register-size stages and the sample's representation

Toward instantiating `KKTNode10.NodeSpec` with the verified stages, this file provides:

* **Register-length sampling** (`sampListR`, `sampListR_triple`): the sampling pass reading its
  length from register 201 (via the `Sim` calculus of `KKTNode5`), with registers 200/201 kept.
* **Register-length renumbering** (`numProgR`, `resetProgR`, `renumProgR`, `renumProgR_triple`):
  `renumProg` with all three passes reading the length from register 201.
* **The sample's representation** (`RepL.sublist`, `sample_rep`): a sublist of a represented
  list represents the node restricted to the identifiers it contains; in particular the sampling
  pass's output represents `(B, S)` where `S` is the set of sampled identifiers (`sampSet`), which
  is determined by the coin bits read, and `S ⊆ Y`.

**Not done here** (honest): a register-size `lightNode`, per-stage memory frames (in particular
for `lightNode`), the per-level memory layout, and the assembly of `NodeSpec`.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### Register-length sampling -/

section SampR

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **The sampling pass**, length in register 201. -/
def sampListR (L O : ℕ) : Stmt := filtProgR (sampPre L) O

lemma keeps_sampPre (L : ℕ) : Keeps (sampPre L) :=
  ⟨by simp [sampPre, Stmt.Writes], by simp [sampPre, Stmt.Writes]⟩

/-- **Register-length sampling.** As `sampList_triple`, from a state whose register 201 holds
`M`, keeping registers 200 and 201. -/
theorem sampListR_triple {L O M : ℕ} (S0 : State) (h201 : S0.regs 201 = M)
    (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w)
    (dLO : Disj L (3 * M) O (3 * M)) :
    Triple w p ω (· = S0) (sampListR L O)
      (fun o st => (o = .normal ∧
        st.regs 57 = ((List.range M).filterMap fun j =>
          if ω (S0.pos + j) then some (entry S0.mem L j) else none).length ∧
        listAt st.mem O (st.regs 57) = (List.range M).filterMap (fun j =>
          if ω (S0.pos + j) then some (entry S0.mem L j) else none) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos + M) ∧ st.regs 200 = S0.regs 200 ∧ st.regs 201 = S0.regs 201)
      (M * (40 + 64) + 20) := by
  have hM : M < 2 ^ w := by omega
  have base := sampList_triple (p := p) (ω := ω) S0 hO hL dLO
  exact triple_keeps S0 (keeps_filtR O (keeps_sampPre L))
    (triple_of_sim (sim_filt (M := M)) (fun st h => by subst h; exact ⟨h201, hM⟩) base)

end SampR

/-! ### Register-length renumbering -/

section RenumR

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The numbering pass, length in register 201. -/
def numProgR (L MP : ℕ) : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 51 (.reg 201)) (.seq (.assign 59 (.const 0))
    (.loop (.bin .lt (.reg 50) (.reg 51)) (numBody L MP))))

/-- The clearing pass, length in register 201. -/
def resetProgR (L MP : ℕ) : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 51 (.reg 201))
    (.loop (.bin .lt (.reg 50) (.reg 51)) (clrBody L MP)))

/-- **The renumbering program**, length in register 201. -/
def renumProgR (L MP O : ℕ) : Stmt :=
  .seq (numProgR L MP) (.seq (compListR L MP O) (resetProgR L MP))

theorem sim_num {L MP M : ℕ} :
    Sim w p ω (fun st => st.regs 201 = M ∧ M < 2 ^ w) (numProg L MP M) (numProgR L MP) :=
  sim_head2 (by norm_num)

theorem sim_reset {L MP M : ℕ} :
    Sim w p ω (fun st => st.regs 201 = M ∧ M < 2 ^ w) (resetProg L MP M) (resetProgR L MP) :=
  sim_head2 (by norm_num)

lemma keeps_num (L MP M : ℕ) : Keeps (numProg L MP M) :=
  ⟨by simp [numProg, numBody, numHalf, Stmt.Writes],
    by simp [numProg, numBody, numHalf, Stmt.Writes]⟩

lemma keeps_reset (L MP M : ℕ) : Keeps (resetProg L MP M) :=
  ⟨by simp [resetProg, clrBody, clrHalf, Stmt.Writes],
    by simp [resetProg, clrBody, clrHalf, Stmt.Writes]⟩

lemma keeps_compList (L P O M : ℕ) : Keeps (compList L P O M) :=
  ⟨by simp [compList, filtProg, compPre, tailS, Stmt.Writes],
    by simp [compList, filtProg, compPre, tailS, Stmt.Writes]⟩

theorem sim_renum {L MP O M : ℕ} :
    Sim w p ω (fun st => st.regs 201 = M ∧ M < 2 ^ w) (renumProg L MP O M)
      (renumProgR L MP O) := by
  have kR : ∀ (s : Stmt), Keeps s → ∀ st, (st.regs 201 = M ∧ M < 2 ^ w) → ∀ n st' c,
      exec w p ω n s st = some (.normal, st', c) → (st'.regs 201 = M ∧ M < 2 ^ w) :=
    fun s hs st hI n st' c h => ⟨(regs_frame 201 n s st _ st' c h hs.2).trans hI.1, hI.2⟩
  refine sim_seq sim_num (kR _ (keeps_num L MP M)) ?_
  exact sim_seq sim_filt (kR _ (keeps_compList L MP O M)) sim_reset

/-- **Register-length renumbering.** `renumProg_triple` for `renumProgR`, from a state whose
register 201 holds `M`, keeping registers 200 and 201. -/
theorem renumProgR_triple {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)}
    {Lb : Fin n → ℕ} {L MP O M nb : ℕ} (S0 : State) (h201 : S0.regs 201 = M)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hL : L + 3 * M + 3 < 2 ^ w)
    (hO : O + 3 * M + 3 < 2 ^ w) (hMP : MP + nb < 2 ^ w) (hM : 2 * M + 2 < 2 ^ w)
    (dLM : Disj L (3 * M) MP nb) (dLO : Disj L (3 * M) O (3 * M)) (dMO : Disj MP nb O (3 * M))
    (hlab : ∀ j < M, S0.mem (ad L j 0) < nb ∧ S0.mem (ad L j 1) < nb)
    (hz : ∀ a < nb, S0.mem (MP + a) = 0) :
    Triple w p ω (· = S0) (renumProgR L MP O)
      (fun o st => (o = .normal ∧
        st.regs 57 = M ∧
        listAt st.mem O M = compactL
          (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).1 (listAt S0.mem L M) ∧
        RepL G B Y (fun x => renumP (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).1
          (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).2
          (endsL (listAt S0.mem L M)).toFinset (Lb x)) (listAt st.mem O M) ∧
        st.regs 59 = (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).2 ∧
        st.regs 59 ≤ 2 * M ∧
        (∀ t ∈ listAt st.mem O M, 1 ≤ t.1 ∧ t.1 ≤ st.regs 59 ∧ 1 ≤ t.2.1 ∧
          t.2.1 ≤ st.regs 59) ∧
        (∀ a < nb, st.mem (MP + a) = 0) ∧
        (∀ x, (x < MP ∨ MP + nb ≤ x) → (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        st.rmem = S0.rmem ∧ st.pos = S0.pos) ∧
        st.regs 200 = S0.regs 200 ∧ st.regs 201 = S0.regs 201)
      (M * 94 + 20 + (M * (60 + 64) + 20 + (M * 74 + 20) + 1) + 1) := by
  have hMw : M < 2 ^ w := by omega
  have base := renumProg_triple (p := p) (ω := ω) (G := G) S0 hR hL hO hMP hM dLM dLO dMO
    hlab hz
  have hk : Keeps (renumProgR L MP O) := by
    have a : Keeps (numProgR L MP) :=
      ⟨by simp [numProgR, numBody, numHalf, Stmt.Writes],
        by simp [numProgR, numBody, numHalf, Stmt.Writes]⟩
    have b := keeps_filtR (pre := compPre L MP) O (keeps_compPre L MP)
    have c : Keeps (resetProgR L MP) :=
      ⟨by simp [resetProgR, clrBody, clrHalf, Stmt.Writes],
        by simp [resetProgR, clrBody, clrHalf, Stmt.Writes]⟩
    simp only [Keeps, renumProgR, compListR, Stmt.Writes, not_or] at a b c ⊢
    exact ⟨⟨a.1, b.1, c.1⟩, ⟨a.2, b.2, c.2⟩⟩
  exact triple_keeps S0 hk
    (triple_of_sim sim_renum (fun st h => by subst h; exact ⟨h201, hMw⟩) base)

end RenumR

/-! ### The sample's representation -/

section Sample

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)}

/-- The identifiers carried by a list. -/
def idSet (m : ℕ) (l : List (ℕ × ℕ × ℕ)) : Finset (Fin m) :=
  univ.filter fun e : Fin m => ∃ t ∈ l, t.2.2 = e.val

/-- **A sublist of a represented list** represents the node restricted to its identifiers. -/
theorem RepL.sublist {B Y : Finset (Fin m)} {L : Fin n → ℕ} {l l' : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y L l) (hs : l'.Sublist l) :
    RepL G B (idSet m l') L l' ∧ idSet m l' ⊆ Y := by
  have hsub : ∀ t ∈ l', t ∈ l := fun t ht => hs.subset ht
  refine ⟨⟨hR.lab, fun t ht => hR.idlt t (hsub t ht), hR.nodup.sublist (hs.map _),
    fun t ht h => hR.ends t (hsub t ht) h, fun e => ?_⟩, ?_⟩
  · constructor
    · rintro ⟨he, -⟩
      obtain ⟨t, ht, hte⟩ := (mem_filter.1 he).2
      exact ⟨t, ht, hte⟩
    · rintro ⟨t, ht, hte⟩
      exact ⟨mem_filter.2 ⟨mem_univ _, t, ht, hte⟩,
        ((hR.cover e).2 ⟨t, hsub t ht, hte⟩).2⟩
  · intro e he
    obtain ⟨t, ht, hte⟩ := (mem_filter.1 he).2
    exact ((hR.cover e).2 ⟨t, hsub t ht, hte⟩).1

/-- The sampled sublist of the list at `L` of length `M`, for the bits from position `pos`. -/
def sampL (ω : ℕ → Bool) (pos : ℕ) (mem : ℕ → ℕ) (L M : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range M).filterMap fun j => if ω (pos + j) then some (entry mem L j) else none

/-- The sampled identifiers. -/
def sampSet (m : ℕ) (ω : ℕ → Bool) (pos : ℕ) (mem : ℕ → ℕ) (L M : ℕ) : Finset (Fin m) :=
  idSet m (sampL ω pos mem L M)

lemma sampL_sublist (ω : ℕ → Bool) (pos : ℕ) (mem : ℕ → ℕ) (L M : ℕ) :
    (sampL ω pos mem L M).Sublist (listAt mem L M) := by
  induction M with
  | zero => simp [sampL]
  | succ M ih =>
    have e1 : sampL ω pos mem L (M + 1) = sampL ω pos mem L M ++
        (if ω (pos + M) then [entry mem L M] else []) := by
      simp only [sampL, List.range_succ, List.filterMap_append]
      split_ifs <;> simp_all
    have e2 : listAt mem L (M + 1) = listAt mem L M ++ [entry mem L M] := listAt_succ mem L M
    rw [e1, e2]
    split_ifs
    · exact ih.append (List.Sublist.refl _)
    · simpa using ih.trans (List.sublist_append_left _ _)

/-- **The sample's representation.** If the list at `L` (length `M`) represents `(B, Y)`, the
sampling pass's output represents `(B, S)` with `S = sampSet …` (determined by the coin bits from
`pos`), and `S ⊆ Y`. -/
theorem sample_rep {B Y : Finset (Fin m)} {Lb : Fin n → ℕ} (ω : ℕ → Bool) (pos : ℕ)
    (mem : ℕ → ℕ) (L M : ℕ) (hR : RepL G B Y Lb (listAt mem L M)) :
    RepL G B (sampSet m ω pos mem L M) Lb (sampL ω pos mem L M) ∧
      sampSet m ω pos mem L M ⊆ Y :=
  hR.sublist (sampL_sublist ω pos mem L M)

end Sample

end

end ExactMinCut.Model.Programs.KKTNode

import Mathlib
import ExactMinCut.Model.Programs.KKTNode2

/-!
# Compacted-list KKT node, part 3: list representations, contraction and filtering

`KKTNode2.Rep` states, index by index, that a list of word triples `(u, v, id)` represents a node
`(B, Y)` of the KKT recursion over `G`. This file gives the list-level form `RepL` and proves that
the two list passes of a node preserve it:

* **Contraction** (`RepL.compact`): relabelling every listed edge by new labels `L' = P ∘ L` of the
  components of `B ∪ S` and dropping the edges that become loops turns a representation of
  `(B, Y)` into one of `(B ∪ S, Y \ S)`. With `S` the Borůvka selection this is the child list; two
  rounds give `(B ∪ boruvka2Sel B Y, Y \ boruvka2Sel B Y)` (`RepL.compact2`).
* **Filtering** (`RepL.filter`): keeping the listed edges whose original edge lies in any `Z ⊆ Y`
  represents `(B, Z)`; in particular the light edges `KKTRec.lightB B F Y` (`RepL.light`).
* **Back to the index form** (`RepL.toRep`): a list representation is a `KKTNode2.Rep`, so the list
  selection theorem `list_sel_iff` applies to it.
* **The contraction pass on the machine** (`compStage`): run on a represented list in memory,
  `KKTNode.compList` writes a list representing `(B ∪ S, Y \ S)`, in `124 M + 20` operations.
* **Per-stage cost** (`stage_cost_le`): the adaptor, the recording pass and the contraction pass of
  one round, with the Borůvka step, cost at most `1344 (n' + m') + 147`, linear in the node size.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset

noncomputable section

section RepList

open Classical

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)}

/-- **A list represents the node `(B, Y)`** (list form of `Rep`). -/
structure RepL (G : Multigraph (Fin n) (Fin m)) (B Y : Finset (Fin m)) (L : Fin n → ℕ)
    (l : List (ℕ × ℕ × ℕ)) : Prop where
  lab : ∀ x y, L x = L y ↔ G.Joined B x y
  idlt : ∀ t ∈ l, t.2.2 < m
  nodup : (l.map fun t => t.2.2).Nodup
  ends : ∀ t ∈ l, ∀ h : t.2.2 < m,
    t.1 = L (G.ends ⟨t.2.2, h⟩).1 ∧ t.2.1 = L (G.ends ⟨t.2.2, h⟩).2
  cover : ∀ e : Fin m, (e ∈ Y ∧ L (G.ends e).1 ≠ L (G.ends e).2) ↔ ∃ t ∈ l, t.2.2 = e.val

/-- Relabel by `P` and drop the new loops. -/
def compactL (P : ℕ → ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  l.filterMap fun t => if P t.1 ≠ P t.2.1 then some (P t.1, P t.2.1, t.2.2) else none

lemma compactL_eq (P : ℕ → ℕ) (l : List (ℕ × ℕ × ℕ)) :
    compactL P l = (l.filter fun t => decide (P t.1 ≠ P t.2.1)).map
      (fun t => (P t.1, P t.2.1, t.2.2)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a.1 ≠ P a.2.1
    · simp [compactL, h] at ih ⊢; exact ih
    · simp [compactL, h] at ih ⊢; exact ih

lemma mem_compactL {P : ℕ → ℕ} {l : List (ℕ × ℕ × ℕ)} {t' : ℕ × ℕ × ℕ} :
    t' ∈ compactL P l ↔ ∃ t ∈ l, P t.1 ≠ P t.2.1 ∧ t' = (P t.1, P t.2.1, t.2.2) := by
  rw [compactL_eq]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨ht, hc⟩, rfl⟩; exact ⟨t, ht, hc, rfl⟩
  · rintro ⟨t, ht, hc, rfl⟩; exact ⟨t, ⟨ht, hc⟩, rfl⟩

/-- **Contraction preserves the representation.** -/
theorem RepL.compact {B Y S : Finset (Fin m)} {L L' : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y L l) (hlab' : ∀ x y, L' x = L' y ↔ G.Joined (B ∪ S) x y) {P : ℕ → ℕ}
    (hP : ∀ x, L' x = P (L x)) : RepL G (B ∪ S) (Y \ S) L' (compactL P l) := by
  have hBS : ∀ x y, L x = L y → L' x = L' y := fun x y h =>
    (hlab' x y).2 (Section08.joined_mono G subset_union_left ((hR.lab x y).1 h))
  have hSl : ∀ e ∈ S, L' (G.ends e).1 = L' (G.ends e).2 := fun e he =>
    (hlab' _ _).2 (Section08.joined_of_mem G (mem_union_right _ he))
  refine ⟨hlab', fun t' ht' => ?_, ?_, fun t' ht' h => ?_, fun e => ?_⟩
  · obtain ⟨t, ht, -, rfl⟩ := mem_compactL.1 ht'
    exact hR.idlt t ht
  · rw [compactL_eq, List.map_map]
    have : ((fun t : ℕ × ℕ × ℕ => t.2.2) ∘ fun t : ℕ × ℕ × ℕ => (P t.1, P t.2.1, t.2.2)) =
        fun t : ℕ × ℕ × ℕ => t.2.2 := rfl
    rw [this]
    exact hR.nodup.sublist (List.filter_sublist.map _)
  · obtain ⟨t, ht, -, rfl⟩ := mem_compactL.1 ht'
    obtain ⟨e1, e2⟩ := hR.ends t ht h
    exact ⟨by rw [hP, ← e1], by rw [hP, ← e2]⟩
  · constructor
    · rintro ⟨hY, hne⟩
      have hYS := (mem_sdiff.1 hY).1
      have hne0 : L (G.ends e).1 ≠ L (G.ends e).2 := fun h => hne (hBS _ _ h)
      obtain ⟨t, ht, hte⟩ := (hR.cover e).1 ⟨hYS, hne0⟩
      have hlt := hR.idlt t ht
      obtain ⟨e1, e2⟩ := hR.ends t ht hlt
      have hee : (⟨t.2.2, hlt⟩ : Fin m) = e := Fin.ext hte
      rw [hee] at e1 e2
      refine ⟨_, mem_compactL.2 ⟨t, ht, ?_, rfl⟩, hte⟩
      rw [e1, e2, ← hP, ← hP]; exact hne
    · rintro ⟨t', ht', hte⟩
      obtain ⟨t, ht, hc, rfl⟩ := mem_compactL.1 ht'
      have hlt := hR.idlt t ht
      obtain ⟨e1, e2⟩ := hR.ends t ht hlt
      have hee : (⟨t.2.2, hlt⟩ : Fin m) = e := Fin.ext hte
      rw [hee] at e1 e2
      have hne' : L' (G.ends e).1 ≠ L' (G.ends e).2 := by
        rw [hP, hP, ← e1, ← e2]; exact hc
      have hold := (hR.cover e).2 ⟨t, ht, hte⟩
      exact ⟨mem_sdiff.2 ⟨hold.1, fun hS => hne' (hSl e hS)⟩, hne'⟩

/-- **Filtering by any `Z ⊆ Y` preserves the representation.** -/
theorem RepL.filter {B Y Z : Finset (Fin m)} {L : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y L l) (hZ : Z ⊆ Y) (q : ℕ × ℕ × ℕ → Bool)
    (hq : ∀ t ∈ l, ∀ h : t.2.2 < m, q t = true ↔ (⟨t.2.2, h⟩ : Fin m) ∈ Z) :
    RepL G B Z L (l.filter q) := by
  refine ⟨hR.lab, fun t ht => hR.idlt t (List.mem_filter.1 ht).1,
    hR.nodup.sublist (List.filter_sublist.map _),
    fun t ht h => hR.ends t (List.mem_filter.1 ht).1 h, fun e => ?_⟩
  constructor
  · rintro ⟨hZe, hne⟩
    obtain ⟨t, ht, hte⟩ := (hR.cover e).1 ⟨hZ hZe, hne⟩
    have hlt := hR.idlt t ht
    have hee : (⟨t.2.2, hlt⟩ : Fin m) = e := Fin.ext hte
    refine ⟨t, List.mem_filter.2 ⟨ht, (hq t ht hlt).2 (hee ▸ hZe)⟩, hte⟩
  · rintro ⟨t, ht, hte⟩
    obtain ⟨ht, hqt⟩ := List.mem_filter.1 ht
    have hlt := hR.idlt t ht
    have hee : (⟨t.2.2, hlt⟩ : Fin m) = e := Fin.ext hte
    exact ⟨hee ▸ (hq t ht hlt).1 hqt, ((hR.cover e).2 ⟨t, ht, hte⟩).2⟩

/-- **The light edges.** Filtering by membership in `lightB B F Y` represents `(B, lightB B F Y)`. -/
theorem RepL.light {B Y : Finset (Fin m)} {L : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y L l) (w : Fin m → ℝ) (F : Finset (Fin m)) (q : ℕ × ℕ × ℕ → Bool)
    (hq : ∀ t ∈ l, ∀ h : t.2.2 < m,
      q t = true ↔ (⟨t.2.2, h⟩ : Fin m) ∈ KKTRec.lightB G w B F Y) :
    RepL G B (KKTRec.lightB G w B F Y) L (l.filter q) :=
  hR.filter (filter_subset _ _) q hq

/-- **Two Borůvka rounds** produce the child of `(B, Y)` for `boruvka2Sel`. -/
theorem RepL.compact2 {B Y : Finset (Fin m)} {w : Fin m → ℝ} {L L₁ L₂ : Fin n → ℕ}
    {l : List (ℕ × ℕ × ℕ)} (hR : RepL G B Y L l)
    (h₁ : ∀ x y, L₁ x = L₁ y ↔ G.Joined (B ∪ KKTRec.boruvkaSel G w B Y) x y) {P₁ : ℕ → ℕ}
    (hP₁ : ∀ x, L₁ x = P₁ (L x))
    (h₂ : ∀ x y, L₂ x = L₂ y ↔ G.Joined (B ∪ KKTRec.boruvka2Sel G w B Y) x y) {P₂ : ℕ → ℕ}
    (hP₂ : ∀ x, L₂ x = P₂ (L₁ x)) :
    RepL G (B ∪ KKTRec.boruvka2Sel G w B Y) (Y \ KKTRec.boruvka2Sel G w B Y) L₂
      (compactL P₂ (compactL P₁ l)) := by
  set S₁ := KKTRec.boruvkaSel G w B Y
  set S₂ := KKTRec.boruvkaSel G w (B ∪ S₁) (Y \ S₁)
  have e2 : KKTRec.boruvka2Sel G w B Y = S₁ ∪ S₂ := rfl
  have r1 := hR.compact h₁ hP₁
  have hlab₂ : ∀ x y, L₂ x = L₂ y ↔ G.Joined (B ∪ S₁ ∪ S₂) x y := by
    intro x y; rw [h₂, e2, union_assoc]
  have r2 := r1.compact (S := S₂) hlab₂ hP₂
  have hY : Y \ (S₁ ∪ S₂) = (Y \ S₁) \ S₂ := by
    ext e; simp only [mem_sdiff, mem_union]; tauto
  rw [e2, ← union_assoc, hY]
  exact r2

/-- **Back to the index form.** -/
theorem RepL.toRep {B Y : Finset (Fin m)} {L : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y L l) (w : Fin m → ℝ) (R : ℕ → ℝ)
    (hw : ∀ j (hj : j < l.length), R j = w ⟨(l[j]'hj).2.2, hR.idlt _ (List.getElem_mem hj)⟩) :
    Rep G B Y w L l.length (fun j => (l.getD j (0, 0, 0)).1) (fun j => (l.getD j (0, 0, 0)).2.1)
      (fun j => (l.getD j (0, 0, 0)).2.2) R := by
  have gd : ∀ j (hj : j < l.length), l.getD j (0, 0, 0) = l[j] := fun j hj =>
    List.getD_eq_getElem _ _ hj
  have idlt : ∀ j < l.length, (l.getD j (0, 0, 0)).2.2 < m := fun j hj => by
    rw [gd j hj]; exact hR.idlt _ (List.getElem_mem hj)
  refine ⟨hR.lab, idlt, fun j hj j' hj' he => ?_, fun j hj => ?_, fun j hj => ?_,
    fun e => ?_, fun j hj => ?_⟩
  · rw [gd j hj, gd j' hj'] at he
    have hn := hR.nodup
    have hj1 : j < (l.map fun t => t.2.2).length := by simpa using hj
    have hj2 : j' < (l.map fun t => t.2.2).length := by simpa using hj'
    have := (List.Nodup.getElem_inj_iff hn (i := j) (j := j') (hi := hj1) (hj := hj2)).1
      (by simpa using he)
    exact this
  · have := hR.ends _ (List.getElem_mem hj) (by rw [← gd j hj]; exact idlt j hj)
    simp only [gd j hj]; exact this.1
  · have := hR.ends _ (List.getElem_mem hj) (by rw [← gd j hj]; exact idlt j hj)
    simp only [gd j hj]; exact this.2
  · rw [hR.cover e]
    constructor
    · rintro ⟨t, ht, hte⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      exact ⟨j, hj, by rw [gd j hj]; exact hte⟩
    · rintro ⟨j, hj, hje⟩
      exact ⟨_, List.getElem_mem hj, by rw [← gd j hj]; exact hje⟩
  · rw [hw j hj]; exact congrArg w (Fin.ext (show l[j].2.2 = (l.getD j (0, 0, 0)).2.2 by rw [gd j hj]))

end RepList

/-! ### The contraction pass on a represented list in memory -/

section Stage

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma range_filterMap_eq {M : ℕ} (e : ℕ → ℕ × ℕ × ℕ) (F : ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ)) :
    (List.range M).filterMap (fun j => F (e j)) =
      (List.ofFn (fun i : Fin M => e i)).filterMap F := by
  have h : (List.range M).map e = List.ofFn (fun i : Fin M => e i) := by
    apply List.ext_getElem <;> simp
  rw [← h, List.filterMap_map]; rfl

/-- **The contraction pass on a represented list.** If the list at `L` (length `M`) represents
`(B, Y)` with labels `Lb`, and the label table at `P` maps each old label `Lb x` to the label
`L' x` of the `B ∪ S` component, `compList` writes at `O` a list representing `(B ∪ S, Y \ S)`. -/
theorem compStage {n m M L P O : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y S : Finset (Fin m)}
    {Lb L' : Fin n → ℕ} (S0 : State) (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w)
    (hP : P + n < 2 ^ w) (dLO : KKTMachine.Disj L (3 * M) O (3 * M))
    (dPO : KKTMachine.Disj P n O (3 * M))
    (hu : ∀ j < M, S0.mem (ad L j 0) < n ∧ S0.mem (ad L j 1) < n)
    (hR : RepL G B Y Lb (listAt S0.mem L M))
    (hlab' : ∀ x y, L' x = L' y ↔ G.Joined (B ∪ S) x y) (hPL : ∀ x, L' x = S0.mem (P + Lb x)) :
    Triple w p ω (· = S0) (compList L P O M)
      (fun o st => o = .normal ∧
        RepL G (B ∪ S) (Y \ S) L' (listAt st.mem O (st.regs 57)) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos)
      (M * 124 + 20) := by
  have h := compList_triple (w := w) (p := p) (ω := ω) S0 hO hL hP dLO dPO hu
  refine triple_conseq h (fun _ hx => hx) (fun o st hst => ?_) le_rfl
  obtain ⟨ho, -, hlist, hfr, hr, hpos⟩ := hst
  refine ⟨ho, ?_, hfr, hr, by simpa using hpos⟩
  rw [hlist]
  have hc := hR.compact hlab' (P := fun x => S0.mem (P + x)) hPL
  have heq : (List.range M).filterMap (fun j =>
      if S0.mem (P + S0.mem (ad L j 0)) ≠ S0.mem (P + S0.mem (ad L j 1))
      then some (relab S0.mem L P j) else none) =
      compactL (fun x => S0.mem (P + x)) (listAt S0.mem L M) := by
    rw [listAt, compactL, ← range_filterMap_eq (fun j => entry S0.mem L j)]
    rfl
  rw [heq]; exact hc

end Stage

/-! ### Per-stage cost -/

/-- The word-level passes of one Borůvka round on a node with `m'` listed edges: the adaptor
(`64 m' + 12`), the recording pass (`64 m' + 12`) and the contraction pass (`124 m' + 20`). The
Borůvka step itself costs `366 n' + 1092 m' + 103` (`Boruvka.boruvkaStepH_triple`). -/
def roundCost (n' m' : ℕ) : ℕ :=
  (64 * m' + 12) + (366 * n' + 1092 * m' + 103) + (64 * m' + 12) + (m' * 124 + 20)

/-- **One round is linear in the node size.** -/
theorem stage_cost_le (n' m' : ℕ) : roundCost n' m' ≤ 1344 * (n' + m') + 147 := by
  unfold roundCost; nlinarith

end

end ExactMinCut.Model.Programs.KKTNode

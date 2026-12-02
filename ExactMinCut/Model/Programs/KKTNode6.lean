import Mathlib
import ExactMinCut.Model.Programs.KKTNode5

/-!
# Compacted-list KKT node, part 6: renumbering the labels of a list

A node's list carries the `B`-component labels of its edges' ends. These labels range over all
components, but the cost model of `KKTList` charges only the components the list touches. This
file renumbers a represented list so that its labels are `1, …, c`, where `c` is the number of
distinct labels in the list, and proves the representation survives.

* **The numbering fold** (`renumStep`, `renumF`): walk the list's ends in order and give each label
  a fresh number on its first occurrence. `renum_spec`: on the labels seen, the numbers are
  injective with values in `[1, c]`; every other label keeps its initial value; and `c` is the
  number of distinct labels seen.
* **The representation survives** (`RepL.renum`): with new labels `L' = P' ∘ L`, where `P'` is the
  numbering on touched labels and a shift `c + 1 + a` elsewhere, the list relabelled by the
  numbering represents the same node `(B, Y)`. No edge becomes a loop (`compactL_renum`).
* **Size** (`renumC_le`): `c ≤ 2 · length`.
* **On the machine** (`numProg`, `numProg_triple`): one pass over the list writes the numbering
  into a map array at `MP` (zero beforehand on the label range) and the count `c` into register
  59, in `O(M)` operations. The relabelling itself is the verified compaction pass `compList` read
  through the map array; `resetProg` (`resetProg_triple`) clears the touched map entries again in
  `O(M)`, so the map array is all zero for the next node.
* **The renumbering program** (`renumProg = numProg; compList; resetProg`, `renumProg_triple`):
  from a list representing `(B, Y)` with labels `< nb` and an all-zero map, it writes the same
  edges with labels in `[1, c]` (`c ≤ 2M` in register 59), still representing `(B, Y)`, drops
  no edge, leaves the map all zero, in at most `292 M + 82` operations.

The sizes `M` and the map region are program constants here; the register-length versions needed
inside the recursion follow the `Sim` pattern of `KKTNode5`.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTFull (eval_bin eval_load eval_const)
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### The numbering fold -/

section Fold

/-- One step: give `x` a fresh number if it has none. -/
def renumStep (s : (ℕ → ℕ) × ℕ) (x : ℕ) : (ℕ → ℕ) × ℕ :=
  if s.1 x = 0 then (Function.update s.1 x (s.2 + 1), s.2 + 1) else s

/-- The ends of a list, in order. -/
def endsL (l : List (ℕ × ℕ × ℕ)) : List ℕ := l.flatMap fun t => [t.1, t.2.1]

/-- The numbering of a list of labels from an initial map. -/
def renumF (f0 : ℕ → ℕ) (xs : List ℕ) : (ℕ → ℕ) × ℕ := xs.foldl renumStep (f0, 0)

/-- The invariant of the fold with seen set `s`. -/
def RInv (f0 : ℕ → ℕ) (s : Finset ℕ) (st : (ℕ → ℕ) × ℕ) : Prop :=
  (∀ x ∈ s, 1 ≤ st.1 x ∧ st.1 x ≤ st.2) ∧ Set.InjOn st.1 s ∧ (∀ x ∉ s, st.1 x = f0 x) ∧
    st.2 = s.card

lemma rinv_step {f0 : ℕ → ℕ} {s : Finset ℕ} {st : (ℕ → ℕ) × ℕ} (h : RInv f0 s st) {x : ℕ}
    (hx : x ∉ s → f0 x = 0) : RInv f0 (insert x s) (renumStep st x) := by
  obtain ⟨hr, hi, ho, hc⟩ := h
  by_cases hxs : x ∈ s
  · have hne : st.1 x ≠ 0 := by have := (hr x hxs).1; omega
    rw [insert_eq_of_mem hxs]
    simp only [renumStep, hne, ite_false]
    exact ⟨hr, hi, ho, hc⟩
  · have hz : st.1 x = 0 := (ho x hxs).trans (hx hxs)
    simp only [renumStep, hz, ite_true]
    refine ⟨fun y hy => ?_, ?_, fun y hy => ?_, ?_⟩
    · rcases mem_insert.1 hy with rfl | hy
      · simp
      · have hyx : y ≠ x := fun h => hxs (h ▸ hy)
        simp only [Function.update_of_ne hyx]
        have := hr y hy; omega
    · intro a ha b hb hab
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · have hbx : b ≠ a := fun h => hxs (h ▸ hb)
        simp only [Function.update_self, Function.update_of_ne hbx] at hab
        have := hr b hb; omega
      · have hax : a ≠ b := fun h => hxs (h ▸ ha)
        simp only [Function.update_self, Function.update_of_ne hax] at hab
        have := hr a ha; omega
      · have hax : a ≠ x := fun h => hxs (h ▸ ha)
        have hbx : b ≠ x := fun h => hxs (h ▸ hb)
        simp only [Function.update_of_ne hax, Function.update_of_ne hbx] at hab
        exact hi ha hb hab
    · have hyx : y ≠ x := fun h => hy (h ▸ mem_insert_self _ _)
      simp only [Function.update_of_ne hyx]
      exact ho y (fun h => hy (mem_insert_of_mem h))
    · simp [card_insert_of_notMem hxs, hc]

lemma rinv_fold {f0 : ℕ → ℕ} (xs : List ℕ) : ∀ (s : Finset ℕ) (st : (ℕ → ℕ) × ℕ),
    RInv f0 s st → (∀ x ∈ xs, x ∉ s → f0 x = 0) →
    RInv f0 (s ∪ xs.toFinset) (xs.foldl renumStep st) := by
  induction xs with
  | nil => intro s st h _; simpa using h
  | cons x xs ih =>
    intro s st h hz
    have h1 := rinv_step h (hz x (List.mem_cons_self))
    have := ih (insert x s) (renumStep st x) h1 (fun y hy hys =>
      hz y (List.mem_cons_of_mem _ hy) (fun h => hys (mem_insert_of_mem h)))
    simp only [List.foldl_cons, List.toFinset_cons]
    rwa [show s ∪ insert x xs.toFinset = insert x s ∪ xs.toFinset by
      ext y; simp only [mem_union, mem_insert]; tauto]

/-- **The numbering.** -/
theorem renum_spec {f0 : ℕ → ℕ} {xs : List ℕ} (hz : ∀ x ∈ xs, f0 x = 0) :
    RInv f0 xs.toFinset (renumF f0 xs) := by
  have h0 : RInv f0 ∅ (f0, 0) := ⟨by simp, by simp, fun _ _ => rfl, by simp⟩
  simpa [renumF] using rinv_fold xs ∅ (f0, 0) h0 (fun x hx _ => hz x hx)

lemma length_endsL (l : List (ℕ × ℕ × ℕ)) : (endsL l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [endsL] at ih ⊢; omega

/-- **Size.** The count is at most twice the list length. -/
theorem renumC_le {f0 : ℕ → ℕ} {l : List (ℕ × ℕ × ℕ)} (hz : ∀ x ∈ endsL l, f0 x = 0) :
    (renumF f0 (endsL l)).2 ≤ 2 * l.length := by
  rw [(renum_spec hz).2.2.2, ← length_endsL]
  exact List.toFinset_card_le _

lemma mem_endsL {l : List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} (ht : t ∈ l) :
    t.1 ∈ endsL l ∧ t.2.1 ∈ endsL l := by
  unfold endsL
  exact ⟨List.mem_flatMap.2 ⟨t, ht, by simp⟩, List.mem_flatMap.2 ⟨t, ht, by simp⟩⟩

end Fold

/-! ### The representation survives renumbering -/

section Renum

open Classical

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)}

/-- The total renumbering: the numbering on touched labels, a shift elsewhere. -/
def renumP (f : ℕ → ℕ) (c : ℕ) (T : Finset ℕ) (a : ℕ) : ℕ := if a ∈ T then f a else c + 1 + a

lemma renumP_inj {f : ℕ → ℕ} {c : ℕ} {T : Finset ℕ} (hr : ∀ x ∈ T, 1 ≤ f x ∧ f x ≤ c)
    (hi : Set.InjOn f T) : Function.Injective (renumP f c T) := by
  intro a b h
  unfold renumP at h
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp only [ha, hb, ite_true, ite_false] at h
  · exact hi ha hb h
  · have := hr a ha; omega
  · have := hr b hb; omega
  · omega

lemma compactL_congr {P Q : ℕ → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : ∀ t ∈ l, P t.1 = Q t.1 ∧ P t.2.1 = Q t.2.1) : compactL P l = compactL Q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h a List.mem_cons_self
    have ih' := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [compactL, List.filterMap_cons, h1, h2] at ih' ⊢
    rw [ih']

/-- **Renumbering preserves the representation.** -/
theorem RepL.renum {B Y : Finset (Fin m)} {L : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y L l) {f0 : ℕ → ℕ} (hz : ∀ x ∈ endsL l, f0 x = 0) :
    RepL G B Y (fun x => renumP (renumF f0 (endsL l)).1 (renumF f0 (endsL l)).2
      (endsL l).toFinset (L x)) (compactL (renumF f0 (endsL l)).1 l) := by
  obtain ⟨hr, hi, -, -⟩ := renum_spec hz
  set f := (renumF f0 (endsL l)).1
  set c := (renumF f0 (endsL l)).2
  set T := (endsL l).toFinset
  have hinj := renumP_inj (f := f) (c := c) (T := T) (by simpa using hr) (by simpa using hi)
  have hlab : ∀ x y, renumP f c T (L x) = renumP f c T (L y) ↔ G.Joined (B ∪ ∅) x y := by
    intro x y; rw [union_empty, hinj.eq_iff]; exact hR.lab x y
  have hc := RepL.compact (S := ∅) hR hlab (P := renumP f c T) (fun _ => rfl)
  rw [union_empty, sdiff_empty] at hc
  rwa [compactL_congr (Q := f) fun t ht => by
    obtain ⟨h1, h2⟩ := mem_endsL ht
    exact ⟨by simp [renumP, T, List.mem_toFinset.2 h1],
      by simp [renumP, T, List.mem_toFinset.2 h2]⟩] at hc

/-- **No edge is dropped**: every listed edge has distinct ends, which keep distinct numbers. -/
theorem compactL_renum {B Y : Finset (Fin m)} {L : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y L l) {f0 : ℕ → ℕ} (hz : ∀ x ∈ endsL l, f0 x = 0) :
    (compactL (renumF f0 (endsL l)).1 l).length = l.length := by
  obtain ⟨-, hi, -, -⟩ := renum_spec hz
  rw [compactL_eq, List.length_map]
  congr 1
  refine List.filter_eq_self.2 fun t ht => ?_
  simp only [decide_eq_true_eq]
  intro heq
  have hlt := hR.idlt t ht
  obtain ⟨e1, e2⟩ := hR.ends t ht hlt
  obtain ⟨h1, h2⟩ := mem_endsL ht
  have := hi (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2) heq
  have hin := ((hR.cover ⟨t.2.2, hlt⟩).2 ⟨t, ht, rfl⟩).2
  exact hin (by rw [← e1, ← e2]; exact this)

/-- **The new labels of the list** lie in `[1, c]`. -/
theorem renum_range {l : List (ℕ × ℕ × ℕ)} {f0 : ℕ → ℕ} (hz : ∀ x ∈ endsL l, f0 x = 0) :
    ∀ t ∈ compactL (renumF f0 (endsL l)).1 l,
      1 ≤ t.1 ∧ t.1 ≤ (renumF f0 (endsL l)).2 ∧ 1 ≤ t.2.1 ∧
        t.2.1 ≤ (renumF f0 (endsL l)).2 := by
  obtain ⟨hr, -, -, -⟩ := renum_spec hz
  intro t' ht'
  obtain ⟨t, ht, -, rfl⟩ := mem_compactL.1 ht'
  obtain ⟨h1, h2⟩ := mem_endsL ht
  have a := hr _ (List.mem_toFinset.2 h1)
  have b := hr _ (List.mem_toFinset.2 h2)
  exact ⟨a.1, a.2, b.1, b.2⟩

end Renum

/-! ### The numbering pass on the machine -/

section Machine

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

lemma foldl_renum_snd_le (xs : List ℕ) : ∀ st : (ℕ → ℕ) × ℕ,
    (xs.foldl renumStep st).2 ≤ st.2 + xs.length := by
  induction xs with
  | nil => intro st; simp
  | cons x xs ih =>
    intro st
    simp only [List.foldl_cons, List.length_cons]
    have := ih (renumStep st x)
    have h1 : (renumStep st x).2 ≤ st.2 + 1 := by
      unfold renumStep; split_ifs <;> simp
    omega

lemma renumF_snd_le (f0 : ℕ → ℕ) (xs : List ℕ) : (renumF f0 xs).2 ≤ xs.length := by
  simpa [renumF] using foldl_renum_snd_le xs (f0, 0)

lemma endsL_append (a b : List (ℕ × ℕ × ℕ)) : endsL (a ++ b) = endsL a ++ endsL b := by
  simp [endsL, List.flatMap_append]

lemma renumF_snoc2 (f0 : ℕ → ℕ) (xs : List ℕ) (u v : ℕ) :
    renumF f0 (xs ++ [u, v]) = renumStep (renumStep (renumF f0 xs) u) v := by
  simp [renumF, List.foldl_append]

lemma renumStep_congr {f g : ℕ → ℕ} {c nb u : ℕ} (hfg : ∀ a < nb, f a = g a) (hu : u < nb) :
    (∀ a < nb, (renumStep (f, c) u).1 a = (renumStep (g, c) u).1 a) ∧
      (renumStep (f, c) u).2 = (renumStep (g, c) u).2 := by
  simp only [renumStep]
  rw [hfg u hu]
  split_ifs with h
  · refine ⟨fun a ha => ?_, rfl⟩
    by_cases hau : a = u
    · subst hau; simp
    · simp [Function.update_of_ne hau, hfg a ha]
  · exact ⟨fun a ha => hfg a ha, rfl⟩

lemma length_listAt (mem : ℕ → ℕ) (B c : ℕ) : (listAt mem B c).length = c := by
  simp [listAt]

/-- One end: load the end `t` of triple `reg 50` and number it if new. -/
def numHalf (L MP t : ℕ) : Stmt :=
  .seq (.assign 58 (.load (aT L 50 t)))
    (.cond (.bin .eq (.load (aP MP)) (.const 0))
      (.seq (.assign 59 (.bin .add (.reg 59) (.const 1))) (.store (aP MP) (.reg 59))) .nop)

/-- The number map read off memory. -/
def mapOf (mem : ℕ → ℕ) (MP : ℕ) : ℕ → ℕ := fun a => mem (MP + a)

theorem numHalf_T {L MP t nb k u : ℕ} (st : State) (h50 : st.regs 50 = k)
    (hu : st.mem (ad L k t) = u) (hun : u < nb) (ht : t ≤ 2)
    (hL : L + 3 * k + 3 < 2 ^ w) (hMP : MP + nb < 2 ^ w) (hc : st.regs 59 + 1 < 2 ^ w) :
    ∃ st', Triple w p ω (· = st) (numHalf L MP t) (fun o x => o = .normal ∧ x = st') 40 ∧
      (∀ a < nb, st'.mem (MP + a) = (renumStep (mapOf st.mem MP, st.regs 59) u).1 a) ∧
      st'.regs 59 = (renumStep (mapOf st.mem MP, st.regs 59) u).2 ∧
      (∀ x, (x < MP ∨ MP + nb ≤ x) → st'.mem x = st.mem x) ∧
      st'.regs 50 = st.regs 50 ∧ st'.regs 51 = st.regs 51 ∧ st'.rmem = st.rmem ∧
      st'.pos = st.pos := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hMP; omega
  set s1 : State := { st with regs := Function.update st.regs 58 u } with hs1
  have l1 : (Expr.load (aT L 50 t)).eval w st = some u := by
    rw [eval_load st (aT_ev st h50 ht (by omega)), hu]
  have eP : (aP MP).eval w s1 = some (MP + u) := by
    have hc0 := eval_const (w := w) s1 (show MP < 2 ^ w by omega)
    have hr : (Expr.reg 58).eval w s1 = some u := by simp [Expr.eval, hs1]
    simpa [aP, BinOp.eval] using eval_bin .add s1 hc0 hr (by simp only [BinOp.eval]; omega)
  have h1 : (1 : ℕ) < 2 ^ w := by omega
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  set c := st.regs 59
  by_cases hz : st.mem (MP + u) = 0
  · set s2 : State := { s1 with regs := Function.update s1.regs 59 (c + 1) } with hs2
    set s3 : State :=
      { s2 with mem := Function.update s2.mem (MP + u) (c + 1), touched := s2.touch (MP + u) }
      with hs3
    have ec : (Expr.bin .eq (.load (aP MP)) (.const 0)).eval w s1 = some 1 := by
      have e := eval_bin .eq s1 (eval_load s1 eP) (eval_const s1 h0)
        (lt_of_le_of_lt (KKTFull.eq_le_one _ _) h1)
      simpa [BinOp.eval, hs1, hz] using e
    have e2 : (Expr.bin .add (.reg 59) (.const 1)).eval w s1 = some (c + 1) := by
      simp [Expr.eval, BinOp.eval, hs1, c, h1, hc]
    have eP2 : (aP MP).eval w s2 = some (MP + u) := by
      have hc0 := eval_const (w := w) s2 (show MP < 2 ^ w by omega)
      have hr : (Expr.reg 58).eval w s2 = some u := by simp [Expr.eval, hs2, hs1]
      simpa [aP, BinOp.eval] using eval_bin .add s2 hc0 hr (by simp only [BinOp.eval]; omega)
    have ev : (Expr.reg 59).eval w s2 = some (c + 1) := by simp [Expr.eval, hs2]
    refine ⟨s3, triple_cost_mono (CCLin.T_seq (CCLin.T_assign l1)
      (CCLin.T_condT ec one_ne_zero (CCLin.T_seq (CCLin.T_assign e2)
        (CCLin.T_store eP2 ev)))) ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Expr.size, aT, aP]
    · intro a ha
      simp only [renumStep, mapOf, hz, ite_true]
      by_cases hau : a = u
      · subst hau; simp [hs3]
      · have : MP + a ≠ MP + u := by omega
        simp [hs3, hs2, hs1, Function.update_of_ne this, Function.update_of_ne hau, mapOf]
    · simp [renumStep, mapOf, hz, hs3, hs2]
    · intro x hx
      have : x ≠ MP + u := by omega
      simp [hs3, hs2, hs1, Function.update_of_ne this]
    · simp [hs3, hs2, hs1]
    · simp [hs3, hs2, hs1]
    · simp [hs3, hs2, hs1]
    · simp [hs3, hs2, hs1]
  · have ec : (Expr.bin .eq (.load (aP MP)) (.const 0)).eval w s1 = some 0 := by
      have e := eval_bin .eq s1 (eval_load s1 eP) (eval_const s1 h0)
        (lt_of_le_of_lt (KKTFull.eq_le_one _ _) h1)
      simpa [BinOp.eval, hs1, hz] using e
    refine ⟨s1, triple_cost_mono (CCLin.T_seq (CCLin.T_assign l1)
      (CCLin.T_condF ec CCLin.T_nop)) ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Expr.size, aT, aP]
    · intro a _; simp [renumStep, mapOf, hz, hs1]
    · simp [renumStep, mapOf, hz, hs1, c]
    · intro x _; simp [hs1]
    · simp [hs1]
    · simp [hs1]
    · simp [hs1]
    · simp [hs1]

/-- The loop body. -/
def numBody (L MP : ℕ) : Stmt :=
  .seq (numHalf L MP 0) (.seq (numHalf L MP 1) (.assign 50 (.bin .add (.reg 50) (.const 1))))

/-- **The numbering pass.** -/
def numProg (L MP M : ℕ) : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 51 (.const M)) (.seq (.assign 59 (.const 0))
    (.loop (.bin .lt (.reg 50) (.reg 51)) (numBody L MP))))

/-- The loop invariant after `k` triples. -/
def NJ (L MP M nb : ℕ) (S0 : State) (k : ℕ) (st : State) : Prop :=
  st.regs 50 = k ∧ st.regs 51 = M ∧ k ≤ M ∧
    (∀ a < nb, st.mem (MP + a) =
      (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L k))).1 a) ∧
    st.regs 59 = (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L k))).2 ∧
    (∀ x, (x < MP ∨ MP + nb ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
    st.pos = S0.pos

theorem numBody_T {L MP M nb : ℕ} {S0 : State} (hL : L + 3 * M + 3 < 2 ^ w)
    (hMP : MP + nb < 2 ^ w) (hM : 2 * M + 2 < 2 ^ w) (dLM : Disj L (3 * M) MP nb)
    (hlab : ∀ j < M, S0.mem (ad L j 0) < nb ∧ S0.mem (ad L j 1) < nb) (k : ℕ) (hk : k < M) :
    Triple w p ω (NJ L MP M nb S0 k) (numBody L MP)
      (fun o st => o = .normal ∧ NJ L MP M nb S0 (k + 1) st) 90 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨g50, g51, gkM, gmap, g59, gF, gR, gP⟩ := hst
  unfold Disj at dLM
  have rd : ∀ t ≤ 2, st.mem (ad L k t) = S0.mem (ad L k t) := fun t ht =>
    gF _ (by simp [ad]; omega)
  set R := renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L k)) with hR
  have hRle : R.2 ≤ 2 * k := by
    have := renumF_snd_le (mapOf S0.mem MP) (endsL (listAt S0.mem L k))
    rwa [length_endsL, length_listAt] at this
  obtain ⟨hu0, hu1⟩ := hlab k hk
  set u := S0.mem (ad L k 0)
  set v := S0.mem (ad L k 1)
  obtain ⟨s1, T1, m1, c1, F1, r50, r51, rr1, rp1⟩ := numHalf_T (p := p) (ω := ω) (L := L)
    (MP := MP) (t := 0) (nb := nb) st g50 (rd 0 (by norm_num)) hu0 (by norm_num) (by omega) hMP
    (by rw [g59]; omega)
  have cg1 := renumStep_congr (c := R.2) (f := mapOf st.mem MP) (g := R.1)
    (fun a ha => gmap a ha) hu0
  have step1 : ∀ a < nb, s1.mem (MP + a) = (renumStep R u).1 a := by
    intro a ha; rw [m1 a ha, g59]; exact cg1.1 a ha
  have c1' : s1.regs 59 = (renumStep R u).2 := by rw [c1, g59]; exact cg1.2
  have hR1 : (renumStep R u).2 ≤ 2 * k + 1 := by
    have : (renumStep R u).2 ≤ R.2 + 1 := by unfold renumStep; split_ifs <;> simp
    omega
  have rd1 : s1.mem (ad L k 1) = v := by
    rw [F1 _ (by simp [ad]; omega)]; exact rd 1 (by norm_num)
  obtain ⟨s2, T2, m2, c2, F2, r50', r51', rr2, rp2⟩ := numHalf_T (p := p) (ω := ω) (L := L)
    (MP := MP) (t := 1) (nb := nb) s1 (by rw [r50, g50]) rd1 hu1 (by norm_num) (by omega) hMP
    (by rw [c1']; omega)
  have cg2 := renumStep_congr (c := (renumStep R u).2) (f := mapOf s1.mem MP)
    (g := (renumStep R u).1) (fun a ha => step1 a ha) hu1
  have step2 : ∀ a < nb, s2.mem (MP + a) = (renumStep (renumStep R u) v).1 a := by
    intro a ha; rw [m2 a ha, c1']; exact cg2.1 a ha
  have c2' : s2.regs 59 = (renumStep (renumStep R u) v).2 := by rw [c2, c1']; exact cg2.2
  set s3 : State := { s2 with regs := Function.update s2.regs 50 (k + 1) } with hs3
  have e3 : (Expr.bin .add (.reg 50) (.const 1)).eval w s2 = some (k + 1) := by
    have h1 : (1 : ℕ) < 2 ^ w := by omega
    have : k + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, r50', r50, g50, h1, this]
  have hlist : endsL (listAt S0.mem L (k + 1)) = endsL (listAt S0.mem L k) ++ [u, v] := by
    rw [listAt_succ, endsL_append]; simp [endsL, entry, u, v]
  have hRn : renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L (k + 1))) =
      renumStep (renumStep R u) v := by rw [hlist, renumF_snoc2]
  refine triple_cost_mono (CCLin.T_seq T1 (CCLin.T_seq T2 (CCLin.T_fin (CCLin.T_assign e3)
    ⟨rfl, by simp, by simp [r51', r51, g51], by omega, fun a ha => ?_, ?_,
      fun x hx => ?_, ?_, ?_⟩))) ?_
  · rw [hRn]; simpa [hs3] using step2 a ha
  · rw [hRn]; simpa [hs3] using c2'
  · simp [F2 x hx, F1 x hx, gF x hx]
  · simp [rr2, rr1, gR]
  · simp [rp2, rp1, gP]
  · simp [Expr.size]

/-- **The numbering pass.** From `S0`, it writes the numbering of the list's ends into the map
array at `MP` (all labels `< nb`) and the count into register 59, touching no other memory, in
`O(M)` operations. -/
theorem numProg_triple {L MP M nb : ℕ} (S0 : State) (hL : L + 3 * M + 3 < 2 ^ w)
    (hMP : MP + nb < 2 ^ w) (hM : 2 * M + 2 < 2 ^ w) (dLM : Disj L (3 * M) MP nb)
    (hlab : ∀ j < M, S0.mem (ad L j 0) < nb ∧ S0.mem (ad L j 1) < nb) :
    Triple w p ω (· = S0) (numProg L MP M)
      (fun o st => o = .normal ∧
        (∀ a < nb, st.mem (MP + a) =
          (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).1 a) ∧
        st.regs 59 = (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).2 ∧
        (∀ x, (x < MP ∨ MP + nb ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos)
      (M * 94 + 20) := by
  have hw1 : 1 < 2 ^ w := by omega
  have cm : M < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  set S1 : State := { st with regs := Function.update st.regs 50 0 } with hS1
  set S2 : State := { S1 with regs := Function.update S1.regs 51 M } with hS2
  set S3 : State := { S2 with regs := Function.update S2.regs 59 0 } with hS3
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := NJ L MP M nb st) (r := 50) (rb := 51) (N := M) (body := numBody L MP)
    (b := 90) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => numBody_T hL hMP hM dLM hlab j hj)
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := M) (by simp [Expr.eval, cm]))
      (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
        (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ?_) le_rfl)))) ?_
  · subst hx
    refine ⟨by simp, by simp, Nat.zero_le _, fun a _ => ?_,
      ?_, fun _ _ => rfl, rfl, rfl⟩
    · simp [listAt_zero, endsL, renumF, mapOf]
    · simp [listAt_zero, endsL, renumF]
  · obtain ⟨_, _, _, hm, h59, hF, hR, hP⟩ := h
    exact ⟨ho, hm, h59, hF, hR, hP⟩
  · simp [Expr.size]; nlinarith

/-! ### Clearing the map entries again -/

/-- One end: clear the map entry of end `t` of triple `reg 50`. -/
def clrHalf (L MP t : ℕ) : Stmt :=
  .seq (.assign 58 (.load (aT L 50 t))) (.store (aP MP) (.const 0))

theorem clrHalf_T {L MP t nb k u : ℕ} (st : State) (h50 : st.regs 50 = k)
    (hu : st.mem (ad L k t) = u) (hun : u < nb) (ht : t ≤ 2)
    (hL : L + 3 * k + 3 < 2 ^ w) (hMP : MP + nb < 2 ^ w) :
    ∃ st', Triple w p ω (· = st) (clrHalf L MP t) (fun o x => o = .normal ∧ x = st') 30 ∧
      st'.mem = Function.update st.mem (MP + u) 0 ∧
      st'.regs 50 = st.regs 50 ∧ st'.regs 51 = st.regs 51 ∧ st'.rmem = st.rmem ∧
      st'.pos = st.pos := by
  have h0 : (0 : ℕ) < 2 ^ w := by positivity
  set s1 : State := { st with regs := Function.update st.regs 58 u } with hs1
  have l1 : (Expr.load (aT L 50 t)).eval w st = some u := by
    rw [eval_load st (aT_ev st h50 ht (by omega)), hu]
  have eP : (aP MP).eval w s1 = some (MP + u) := by
    have hc0 := eval_const (w := w) s1 (show MP < 2 ^ w by omega)
    have hr : (Expr.reg 58).eval w s1 = some u := by simp [Expr.eval, hs1]
    simpa [aP, BinOp.eval] using eval_bin .add s1 hc0 hr (by simp only [BinOp.eval]; omega)
  refine ⟨{ s1 with mem := Function.update s1.mem (MP + u) 0, touched := s1.touch (MP + u) },
    triple_cost_mono (CCLin.T_seq (CCLin.T_assign l1) (CCLin.T_store eP (eval_const s1 h0)))
      ?_, by simp [hs1], by simp [hs1], by simp [hs1], by simp [hs1], by simp [hs1]⟩
  simp [Expr.size, aT, aP]

/-- The clearing body. -/
def clrBody (L MP : ℕ) : Stmt :=
  .seq (clrHalf L MP 0) (.seq (clrHalf L MP 1) (.assign 50 (.bin .add (.reg 50) (.const 1))))

/-- **The clearing pass.** -/
def resetProg (L MP M : ℕ) : Stmt :=
  .seq (.assign 50 (.const 0)) (.seq (.assign 51 (.const M))
    (.loop (.bin .lt (.reg 50) (.reg 51)) (clrBody L MP)))

/-- The cleared map after `k` triples. -/
def ZJ (L MP M nb : ℕ) (S0 : State) (k : ℕ) (st : State) : Prop :=
  st.regs 50 = k ∧ st.regs 51 = M ∧ k ≤ M ∧
    (∀ a < nb, st.mem (MP + a) =
      if a ∈ (endsL (listAt S0.mem L k)).toFinset then 0 else S0.mem (MP + a)) ∧
    (∀ x, (x < MP ∨ MP + nb ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
    st.pos = S0.pos

theorem clrBody_T {L MP M nb : ℕ} {S0 : State} (hL : L + 3 * M + 3 < 2 ^ w)
    (hMP : MP + nb < 2 ^ w) (hM : M + 2 < 2 ^ w) (dLM : Disj L (3 * M) MP nb)
    (hlab : ∀ j < M, S0.mem (ad L j 0) < nb ∧ S0.mem (ad L j 1) < nb) (k : ℕ) (hk : k < M) :
    Triple w p ω (ZJ L MP M nb S0 k) (clrBody L MP)
      (fun o st => o = .normal ∧ ZJ L MP M nb S0 (k + 1) st) 70 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨g50, g51, gkM, gmap, gF, gR, gP⟩ := hst
  unfold Disj at dLM
  have rd : ∀ t ≤ 2, st.mem (ad L k t) = S0.mem (ad L k t) := fun t ht =>
    gF _ (by simp [ad]; omega)
  obtain ⟨hu0, hu1⟩ := hlab k hk
  set u := S0.mem (ad L k 0)
  set v := S0.mem (ad L k 1)
  obtain ⟨s1, T1, m1, r50, r51, rr1, rp1⟩ := clrHalf_T (p := p) (ω := ω) (L := L) (MP := MP)
    (t := 0) (nb := nb) st g50 (rd 0 (by norm_num)) hu0 (by norm_num) (by omega) hMP
  have hne : ad L k 1 ≠ MP + u := by
    unfold ad; rcases dLM with h | h <;> omega
  have rd1 : s1.mem (ad L k 1) = v := by
    rw [m1, Function.update_of_ne hne]; exact rd 1 (by norm_num)
  obtain ⟨s2, T2, m2, r50', r51', rr2, rp2⟩ := clrHalf_T (p := p) (ω := ω) (L := L) (MP := MP)
    (t := 1) (nb := nb) s1 (by rw [r50, g50]) rd1 hu1 (by norm_num) (by omega) hMP
  set s3 : State := { s2 with regs := Function.update s2.regs 50 (k + 1) } with hs3
  have e3 : (Expr.bin .add (.reg 50) (.const 1)).eval w s2 = some (k + 1) := by
    have h1 : (1 : ℕ) < 2 ^ w := by omega
    have : k + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, r50', r50, g50, h1, this]
  have hlist : endsL (listAt S0.mem L (k + 1)) = endsL (listAt S0.mem L k) ++ [u, v] := by
    rw [listAt_succ, endsL_append]; simp [endsL, entry, u, v]
  have hm2 : s2.mem = Function.update (Function.update st.mem (MP + u) 0) (MP + v) 0 := by
    rw [m2, m1]
  refine triple_cost_mono (CCLin.T_seq T1 (CCLin.T_seq T2 (CCLin.T_fin (CCLin.T_assign e3)
    ⟨rfl, by simp, by simp [r51', r51, g51], by omega, fun a ha => ?_, fun x hx => ?_, ?_,
      ?_⟩))) ?_
  · simp only [hm2, hlist, List.toFinset_append, Finset.mem_union]
    by_cases hav : a = v
    · subst hav; simp
    · rw [Function.update_of_ne (by omega)]
      by_cases hau : a = u
      · subst hau; simp
      · rw [Function.update_of_ne (by omega), gmap a ha]
        simp [hau, hav]
  · simp only [hm2]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact gF x hx
  · simp [rr2, rr1, gR]
  · simp [rp2, rp1, gP]
  · simp [Expr.size]

/-- **The clearing pass.** It zeroes the map entries of every label of the list, and nothing else,
in `O(M)` operations. -/
theorem resetProg_triple {L MP M nb : ℕ} (S0 : State) (hL : L + 3 * M + 3 < 2 ^ w)
    (hMP : MP + nb < 2 ^ w) (hM : M + 2 < 2 ^ w) (dLM : Disj L (3 * M) MP nb)
    (hlab : ∀ j < M, S0.mem (ad L j 0) < nb ∧ S0.mem (ad L j 1) < nb) :
    Triple w p ω (· = S0) (resetProg L MP M)
      (fun o st => o = .normal ∧
        (∀ a < nb, st.mem (MP + a) =
          if a ∈ (endsL (listAt S0.mem L M)).toFinset then 0 else S0.mem (MP + a)) ∧
        (∀ x, (x < MP ∨ MP + nb ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos)
      (M * 74 + 20) := by
  have hw1 : 1 < 2 ^ w := by omega
  have cm : M < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  refine Boruvka.lift fun st hst => ?_
  subst hst
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := ZJ L MP M nb st) (r := 50) (rb := 51) (N := M) (body := clrBody L MP)
    (b := 70) hw1 (fun j x hx => ⟨hx.1, hx.2.1⟩)
    (fun j hj => clrBody_T hL hMP hM dLM hlab j hj)
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (v := 0) (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := M) (by simp [Expr.eval, cm]))
      (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ?_) le_rfl))) ?_
  · subst hx
    refine ⟨by simp, by simp, Nat.zero_le _, fun a _ => ?_, fun _ _ => rfl, rfl, rfl⟩
    simp [listAt_zero, endsL]
  · obtain ⟨_, _, _, hm, hF, hR, hP⟩ := h
    exact ⟨ho, hm, hF, hR, hP⟩
  · simp [Expr.size]; nlinarith

/-! ### The renumbering program -/

theorem triple_reg {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ} (r : ℕ)
    (S0 : State) (hs : ¬ s.Writes r) (ht : Triple w p ω (· = S0) s Q B) :
    Triple w p ω (· = S0) s (fun o st => Q o st ∧ st.regs r = S0.regs r) B := by
  intro st hst
  obtain ⟨n, o, st', c, he, hQ, hc⟩ := ht st hst
  subst hst
  exact ⟨n, o, st', c, he, ⟨hQ, regs_frame r n s st o st' c he hs⟩, hc⟩

lemma mem_endsL_listAt {mem : ℕ → ℕ} {L M x : ℕ} (hx : x ∈ endsL (listAt mem L M)) :
    ∃ j < M, x = mem (ad L j 0) ∨ x = mem (ad L j 1) := by
  unfold endsL listAt at hx
  obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
  refine ⟨i, i.2, ?_⟩
  simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hxt
  exact hxt

lemma compactL_listAt {f : ℕ → ℕ} {mem mem1 : ℕ → ℕ} {L MP nb : ℕ} (M : ℕ)
    (hl : ∀ j < M, ∀ t ≤ 2, mem1 (ad L j t) = mem (ad L j t))
    (hm : ∀ a < nb, mem1 (MP + a) = f a)
    (hlab : ∀ j < M, mem (ad L j 0) < nb ∧ mem (ad L j 1) < nb) :
    (List.range M).filterMap (fun j =>
      if mem1 (MP + mem1 (ad L j 0)) ≠ mem1 (MP + mem1 (ad L j 1))
      then some (relab mem1 L MP j) else none) = compactL f (listAt mem L M) := by
  induction M with
  | zero => simp [listAt_zero, compactL]
  | succ M ih =>
    rw [List.range_succ, List.filterMap_append, listAt_succ]
    rw [ih (fun j hj t ht => hl j (by omega) t ht) (fun j hj => hlab j (by omega))]
    simp only [compactL, List.filterMap_append]
    congr 1
    obtain ⟨h0, h1⟩ := hlab M (by omega)
    have e0 := hl M (by omega) 0 (by norm_num)
    have e1 := hl M (by omega) 1 (by norm_num)
    have e2 := hl M (by omega) 2 (by norm_num)
    simp only [relab, entry, e0, e1, e2, hm _ h0, hm _ h1, List.filterMap_cons,
      List.filterMap_nil]

/-- **The renumbering program.** -/
def renumProg (L MP O M : ℕ) : Stmt :=
  .seq (numProg L MP M) (.seq (compList L MP O M) (resetProg L MP M))

/-- **Renumbering a represented list.** From a list at `L` representing `(B, Y)` with labels
`< nb`, and an all-zero map array at `MP`, the program writes at `O` the same edges with labels
`1, …, c` (`c` in register 59, `c ≤ 2M`), the list still represents `(B, Y)` under the
renumbered labels, no edge is dropped, the map array is all zero again, and nothing else
outside `[O, O + 3M)` changes; the cost is `O(M)`. -/
theorem renumProg_triple {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)}
    {Lb : Fin n → ℕ} {L MP O M nb : ℕ} (S0 : State)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hL : L + 3 * M + 3 < 2 ^ w)
    (hO : O + 3 * M + 3 < 2 ^ w) (hMP : MP + nb < 2 ^ w) (hM : 2 * M + 2 < 2 ^ w)
    (dLM : Disj L (3 * M) MP nb) (dLO : Disj L (3 * M) O (3 * M)) (dMO : Disj MP nb O (3 * M))
    (hlab : ∀ j < M, S0.mem (ad L j 0) < nb ∧ S0.mem (ad L j 1) < nb)
    (hz : ∀ a < nb, S0.mem (MP + a) = 0) :
    Triple w p ω (· = S0) (renumProg L MP O M)
      (fun o st => o = .normal ∧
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
        st.rmem = S0.rmem ∧ st.pos = S0.pos)
      (M * 94 + 20 + (M * (60 + 64) + 20 + (M * 74 + 20) + 1) + 1) := by
  set l := listAt S0.mem L M with hl
  set R := renumF (mapOf S0.mem MP) (endsL l) with hRdef
  have hzl' : ∀ x ∈ endsL l, mapOf S0.mem MP x = 0 := by
    intro x hx
    obtain ⟨j, hj, h | h⟩ := mem_endsL_listAt hx
    · rw [h]; exact hz _ (hlab j hj).1
    · rw [h]; exact hz _ (hlab j hj).2
  obtain ⟨hrng, -, hout, hcard⟩ := renum_spec hzl'
  unfold Disj at dLM dLO dMO
  have h1 := numProg_triple (p := p) (ω := ω) S0 hL hMP hM (by unfold Disj; omega) hlab
  refine triple_seq h1 (Boruvka.lift fun S1 ⟨hm1, h59, hF1, hR1, hP1⟩ => ?_)
  -- the list at `L` is unchanged by the numbering
  have hl1 : ∀ j < M, ∀ t ≤ 2, S1.mem (ad L j t) = S0.mem (ad L j t) :=
    fun j hj t ht => hF1 _ (by simp [ad]; omega)
  have hlab1 : ∀ j < M, S1.mem (ad L j 0) < nb ∧ S1.mem (ad L j 1) < nb := fun j hj => by
    rw [hl1 j hj 0 (by norm_num), hl1 j hj 1 (by norm_num)]; exact hlab j hj
  have h2 := triple_reg (p := p) (ω := ω) 59 S1
    (by simp [compList, filtProg, compPre, tailS, Stmt.Writes])
    (compList_triple (p := p) (ω := ω) (n := nb) S1 hO hL hMP (by unfold Disj; omega)
      (by unfold Disj; omega) hlab1)
  set X := (List.range M).filterMap (fun j =>
      if S1.mem (MP + S1.mem (ad L j 0)) ≠ S1.mem (MP + S1.mem (ad L j 1))
      then some (relab S1.mem L MP j) else none) with hX
  have h2' : Triple w p ω (· = S1) (compList L MP O M) (fun o st => o = .normal ∧
      ((st.regs 57 = X.length ∧ listAt st.mem O (st.regs 57) = X ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S1.mem x) ∧ st.rmem = S1.rmem ∧
        st.pos = S1.pos) ∧ st.regs 59 = S1.regs 59)) (M * (60 + 64) + 20) :=
    triple_conseq h2 (fun _ h => h) (fun o st ⟨⟨ho, rest⟩, r⟩ => ⟨ho, rest, r⟩) le_rfl
  refine triple_seq h2' (Boruvka.lift fun S2 ⟨⟨h57, hl2, hF2, hR2, hP2⟩, h59'⟩ => ?_)
  have heq : X = compactL R.1 l := compactL_listAt (f := R.1) (mem := S0.mem) (mem1 := S1.mem) (L := L) (MP := MP)
    (nb := nb) M hl1 hm1 hlab
  rw [heq] at h57 hl2
  have hlen : (compactL R.1 l).length = M := by
    rw [compactL_renum hR hzl']; exact length_listAt _ _ _
  rw [hlen] at h57
  rw [h57] at hl2
  have hl2' : ∀ j < M, ∀ t ≤ 2, S2.mem (ad L j t) = S0.mem (ad L j t) := fun j hj t ht => by
    rw [hF2 _ (by simp [ad]; omega)]; exact hl1 j hj t ht
  have hlab2 : ∀ j < M, S2.mem (ad L j 0) < nb ∧ S2.mem (ad L j 1) < nb := fun j hj => by
    rw [hl2' j hj 0 (by norm_num), hl2' j hj 1 (by norm_num)]; exact hlab j hj
  have h3 := triple_reg (p := p) (ω := ω) 59 S2
    (by simp [resetProg, clrBody, clrHalf, Stmt.Writes])
    (triple_reg (p := p) (ω := ω) 57 S2
      (by simp [resetProg, clrBody, clrHalf, Stmt.Writes])
      (resetProg_triple (p := p) (ω := ω) S2 hL hMP (by omega) (by unfold Disj; omega) hlab2))
  refine triple_conseq h3 (fun _ h => h) (fun o st ⟨⟨⟨ho, hm3, hF3, hR3, hP3⟩, r57⟩, r59⟩ => ?_)
    le_rfl
  have hlist2 : listAt S2.mem L M = l := by
    rw [hl]; exact listAt_congr hl2'
  have hO3 : listAt st.mem O M = listAt S2.mem O M :=
    listAt_congr fun j hj t ht => hF3 _ (by simp [ad]; omega)
  have hlistO : listAt st.mem O M = compactL R.1 l := by rw [hO3, hl2]
  have r59' : st.regs 59 = R.2 := by rw [r59, h59', h59]
  refine ⟨ho, by rw [r57, h57], hlistO, ?_, r59', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlistO]; exact hR.renum hzl'
  · rw [r59']; have := renumC_le hzl'; rwa [hl, length_listAt] at this
  · rw [hlistO, r59']; exact renum_range hzl'
  · intro a ha
    rw [hm3 a ha, hlist2]
    split_ifs with hT
    · rfl
    · rw [hF2 _ (by omega), hm1 a ha, hout a hT]
      exact hz a ha
  · intro x hx hx'
    rw [hF3 x hx, hF2 x hx', hF1 x hx]
  · rw [hR3, hR2, hR1]
  · rw [hP3, hP2, hP1]

end Machine

end

end ExactMinCut.Model.Programs.KKTNode

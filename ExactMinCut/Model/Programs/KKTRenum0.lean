import Mathlib
import ExactMinCut.Model.Programs.KKTNode11

/-!
# Compacted-list KKT: 0-based label renumbering

`renumProgR` (KKTNode6/11) numbers the labels of a node list `1, …, c`. This file adds a decrement
pass, so the list's labels become `0, …, c − 1`, and sets register 200 to `c`.

* `decProg O`: one pass over the list at `O` (length in register 57) subtracting `1` from both
  labels of every triple (`decProg_triple`, cost `O(M)`).
* `RepL.renum0`: the list relabelled by `f − 1` represents `(B, Y)` under the ghost labelling
  `x ↦ renumP f c T (L x) − 1`.
* `renum0ProgR L MP O := renumProgR L MP O ; decProg O ; r200 := r59` and
  **`renum0ProgR_triple`**: from a list at `L` representing `(B, Y)` with labels `< nb` and a zero
  map, the list at `O` represents `(B, Y)`, every listed label is `< c`, `c ≤ 2M`, `c ≤ nb`,
  register 200 = `c`, the map is zero again, and the frames of `renumProgR` hold.

**Honest limitation.** `RepL` constrains the ghost labelling on *all* vertices
(`L x = L y ↔ G.Joined B x y`), so the components of `B` not touched by the list also need distinct
labels. Here they get `c + Lb x ≥ c`. Hence `∀ x, L' x < c` does **not** hold in general and
`round2R_triple`'s hypothesis `hLb : ∀ x, Lb x < n'` cannot be met with `n' = c`; it can be met
with `n' = c + nb` (`ghost_lt`). Using `n' = c` needs `round2R` restated with a bound only on the
listed labels.
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTFull (eval_bin eval_load eval_const)
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### Mathematics -/

section Math

open Classical

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)}

/-- Decrement both labels of a triple. -/
def decT (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1 - 1, t.2.1 - 1, t.2.2)

/-- Relabelling by `f` then decrementing is relabelling by `f − 1`, when `f ≥ 1` on the ends. -/
lemma compactL_map_dec {f : ℕ → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hf : ∀ x ∈ endsL l, 1 ≤ f x) :
    (compactL f l).map decT = compactL (fun a => f a - 1) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : 1 ≤ f a.1 := hf _ (by simp [endsL])
    have h2 : 1 ≤ f a.2.1 := hf _ (by simp [endsL])
    have ih' := ih (fun x hx => hf x (by
      unfold endsL at hx ⊢
      obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 hx
      exact List.mem_flatMap.2 ⟨t, List.mem_cons_of_mem _ ht, h⟩))
    have hiff : (f a.1 - 1 ≠ f a.2.1 - 1) ↔ (f a.1 ≠ f a.2.1) := by omega
    by_cases hc : f a.1 ≠ f a.2.1
    · have hc' : f a.1 - 1 ≠ f a.2.1 - 1 := hiff.2 hc
      simp only [compactL, List.filterMap_cons, hc, hc', ite_true, ne_eq, not_false_eq_true,
        List.map_cons] at ih' ⊢
      rw [ih']; rfl
    · have hc' : ¬ (f a.1 - 1 ≠ f a.2.1 - 1) := fun h => hc (hiff.1 h)
      simp only [compactL, List.filterMap_cons, hc, hc', ite_false] at ih' ⊢
      exact ih'

/-- **0-based renumbering preserves the representation.** -/
theorem RepL.renum0 {B Y : Finset (Fin m)} {L : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y L l) {f0 : ℕ → ℕ} (hz : ∀ x ∈ endsL l, f0 x = 0) :
    RepL G B Y (fun x => renumP (renumF f0 (endsL l)).1 (renumF f0 (endsL l)).2
      (endsL l).toFinset (L x) - 1) (compactL (fun a => (renumF f0 (endsL l)).1 a - 1) l) := by
  obtain ⟨hr, hi, -, -⟩ := renum_spec hz
  set f := (renumF f0 (endsL l)).1
  set c := (renumF f0 (endsL l)).2
  set T := (endsL l).toFinset
  have hinj := renumP_inj (f := f) (c := c) (T := T) (by simpa using hr) (by simpa using hi)
  have hpos : ∀ a, 1 ≤ renumP f c T a := by
    intro a; unfold renumP
    split_ifs with ha
    · exact (hr a ha).1
    · omega
  have hlab : ∀ x y, renumP f c T (L x) - 1 = renumP f c T (L y) - 1 ↔
      G.Joined (B ∪ ∅) x y := by
    intro x y
    rw [union_empty, ← hR.lab x y]
    have hx := hpos (L x); have hy := hpos (L y)
    constructor
    · intro h; exact hinj (by omega)
    · intro h; rw [h]
  have hc := RepL.compact (S := ∅) hR hlab (P := fun a => renumP f c T a - 1) (fun _ => rfl)
  rw [union_empty, sdiff_empty] at hc
  rwa [compactL_congr (Q := fun a => f a - 1) fun t ht => by
    obtain ⟨h1, h2⟩ := mem_endsL ht
    exact ⟨by simp [renumP, T, List.mem_toFinset.2 h1],
      by simp [renumP, T, List.mem_toFinset.2 h2]⟩] at hc

/-- The ghost labelling is `< c` on vertices whose label is listed. -/
theorem ghost_touched {f : ℕ → ℕ} {c : ℕ} {T : Finset ℕ} (hr : ∀ x ∈ T, 1 ≤ f x ∧ f x ≤ c)
    {a : ℕ} (ha : a ∈ T) : renumP f c T a - 1 < c := by
  have := hr a ha
  simp only [renumP, ha, ite_true]; omega

/-- The ghost labelling is `< c + nb` everywhere when the old labels are `< nb`. -/
theorem ghost_lt {f : ℕ → ℕ} {c nb : ℕ} {T : Finset ℕ} (hr : ∀ x ∈ T, 1 ≤ f x ∧ f x ≤ c)
    {a : ℕ} (ha : a < nb) : renumP f c T a - 1 < c + nb := by
  unfold renumP
  split_ifs with h
  · have := hr a h; omega
  · omega

end Math

/-! ### The decrement pass -/

section Dec

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- A memory write. -/
def wm0 (st : State) (a v : ℕ) : State := { st with mem := Function.update st.mem a v, touched := st.touch a }

/-- One step: decrement both labels of triple `r220`. -/
def decBody (O : ℕ) : Stmt :=
  .seq (.store (aT O 220 0) (.bin .sub (.load (aT O 220 0)) (.const 1)))
    (.seq (.store (aT O 220 1) (.bin .sub (.load (aT O 220 1)) (.const 1)))
      (.assign 220 (.bin .add (.reg 220) (.const 1))))

/-- **The decrement pass** over the list at `O`, length in register 57. -/
def decProg (O : ℕ) : Stmt :=
  .seq (.assign 220 (.const 0)) (.seq (.assign 221 (.reg 57))
    (.loop (.bin .lt (.reg 220) (.reg 221)) (decBody O)))

/-- The invariant of the decrement loop. -/
def DJ (O M : ℕ) (S0 : State) (k : ℕ) (st : State) : Prop :=
  st.regs 220 = k ∧ st.regs 221 = M ∧ k ≤ M ∧
    (∀ j < M, ∀ t ≤ 2, st.mem (ad O j t) =
      if j < k ∧ t ≤ 1 then S0.mem (ad O j t) - 1 else S0.mem (ad O j t)) ∧
    (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
    st.pos = S0.pos ∧ (∀ r, r ≠ 220 → r ≠ 221 → st.regs r = S0.regs r)

lemma ad_eq_iff {O j k t t' : ℕ} (ht : t ≤ 2) (ht' : t' ≤ 2) :
    ad O j t = ad O k t' ↔ j = k ∧ t = t' := by
  unfold ad; omega

theorem decBody_T {O M : ℕ} {S0 : State} (hO : O + 3 * M + 3 < 2 ^ w)
    (hv : ∀ j < M, ∀ t ≤ 1, S0.mem (ad O j t) < 2 ^ w) (k : ℕ) (hk : k < M) :
    Triple w p ω (DJ O M S0 k) (decBody O)
      (fun o st => o = .normal ∧ DJ O M S0 (k + 1) st) 50 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h220, h221, hkM, hW, hF, hR, hP, hRg⟩ := hst
  have hw0 : w ≠ 0 := by rintro rfl; simp at hO
  have hb : O + 3 * k + 3 < 2 ^ w := by omega
  have ea0 := aT_ev (w := w) st (t := 0) h220 (by norm_num) hb
  have ea1 := aT_ev (w := w) st (t := 1) h220 (by norm_num) hb
  have c1 := eval_const (w := w) st (show 1 < 2 ^ w by omega)
  have m0 : st.mem (ad O k 0) = S0.mem (ad O k 0) := by
    rw [hW k hk 0 (by norm_num)]; simp
  have m1 : st.mem (ad O k 1) = S0.mem (ad O k 1) := by
    rw [hW k hk 1 (by norm_num)]; simp
  set v0 := S0.mem (ad O k 0) - 1 with hv0
  set v1 := S0.mem (ad O k 1) - 1 with hv1
  have ev0 : (Expr.bin .sub (.load (aT O 220 0)) (.const 1)).eval w st = some v0 := by
    have := eval_bin (w := w) .sub st (eval_load st ea0) c1
      (by simp only [BinOp.eval]; rw [m0]; have := hv k hk 0 (by norm_num); omega)
    rw [this, m0]; rfl
  set st1 : State := wm0 st (ad O k 0) v0 with hst1
  have ea1' := aT_ev (w := w) st1 (r := 220) (t := 1) (c := k) (by simp [hst1, wm0, h220]) (by norm_num) hb
  have c1' := eval_const (w := w) st1 (show 1 < 2 ^ w by omega)
  have hne01 : ad O k 1 ≠ ad O k 0 := by unfold ad; omega
  have m1' : st1.mem (ad O k 1) = S0.mem (ad O k 1) := by
    simp only [hst1, wm0, Function.update_of_ne hne01]; exact m1
  have ev1 : (Expr.bin .sub (.load (aT O 220 1)) (.const 1)).eval w st1 = some v1 := by
    have := eval_bin (w := w) .sub st1 (eval_load st1 ea1') c1'
      (by simp only [BinOp.eval]; rw [m1']; have := hv k hk 1 (by norm_num); omega)
    rw [this, m1']; rfl
  set st2 : State := wm0 st1 (ad O k 1) v1 with hst2
  have einc : (Expr.bin .add (.reg 220) (.const 1)).eval w st2 = some (k + 1) := by
    have : k + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hst2, hst1, wm0, h220, this, hw0]
  refine triple_cost_mono (CCLin.T_seq (st₁ := st1) (CCLin.T_store ea0 ev0 : Triple w p ω (· = st) _ (fun o x => o = Outcome.normal ∧ x = st1) _)
    (CCLin.T_seq (st₁ := st2) (CCLin.T_store ea1' ev1 : Triple w p ω (· = st1) _ (fun o x => o = Outcome.normal ∧ x = st2) _)
      (CCLin.T_fin (CCLin.T_assign einc) ?_))) ?_
  · refine ⟨rfl, ?_, ?_, by omega, fun j hj t ht => ?_, fun x hx => ?_, hR, hP, fun r h1 h2 => ?_⟩
    · simp
    · simp [hst2, hst1, wm0, h221]
    · simp only [hst2, hst1, wm0]
      rw [Function.update_apply, Function.update_apply]
      by_cases e1 : ad O j t = ad O k 1
      · obtain ⟨rfl, rfl⟩ := (ad_eq_iff ht (by norm_num)).1 e1
        simp [hv1]
      · by_cases e0 : ad O j t = ad O k 0
        · obtain ⟨rfl, rfl⟩ := (ad_eq_iff ht (by norm_num)).1 e0
          have hn : ad O j 0 ≠ ad O j 1 := by unfold ad; omega
          simp [hv0, hn]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false e1), ite_eq_right_of_eq_false _ _ (eq_false e0),
            hW j hj t ht]
          have hjt : ¬ (j = k ∧ t ≤ 1) := by
            rintro ⟨rfl, ht1⟩
            interval_cases t
            · exact e0 rfl
            · exact e1 rfl
          by_cases hjk : j < k ∧ t ≤ 1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
              ite_eq_left_of_eq_true _ _ (eq_true (show j < k + 1 ∧ t ≤ 1 from ⟨by omega, hjk.2⟩))]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk),
              ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (j < k + 1 ∧ t ≤ 1) by omega))]
    · simp only [hst2, hst1, wm0]
      have a1 : x ≠ ad O k 1 := by unfold ad; omega
      have a0 : x ≠ ad O k 0 := by unfold ad; omega
      rw [Function.update_of_ne a1, Function.update_of_ne a0]; exact hF x hx
    · simp [hst2, hst1, wm0, Function.update_of_ne h1, hRg r h1 h2]
  · simp [Expr.size, aT]

/-- **The decrement pass.** From a state whose register 57 holds `M`, it subtracts `1` from both
labels of each of the first `M` triples at `O`; nothing else in memory, real memory, the stream
position, or any register other than 220 and 221 changes. -/
theorem decProg_triple {O M : ℕ} (S0 : State) (h57 : S0.regs 57 = M)
    (hO : O + 3 * M + 3 < 2 ^ w)
    (hv : ∀ j < M, ∀ t ≤ 1, S0.mem (ad O j t) < 2 ^ w) :
    Triple w p ω (· = S0) (decProg O)
      (fun o st => o = .normal ∧ listAt st.mem O M = (listAt S0.mem O M).map decT ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos ∧ (∀ r, r ≠ 220 → r ≠ 221 → st.regs r = S0.regs r))
      (M * 54 + 10) := by
  have hw1 : 1 < 2 ^ w := by omega
  have cM : M < 2 ^ w := by omega
  have c0 : (0 : ℕ) < 2 ^ w := by omega
  have hl := Boruvka.for_triple (w := w) (p := p) (ω := ω) (J := DJ O M S0) (r := 220)
    (rb := 221) (N := M) (body := decBody O) (b := 50) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => decBody_T hO hv j hj)
  refine Boruvka.lift fun st hst => ?_
  subst hst
  set s1 : State := { st with regs := Function.update st.regs 220 0 } with hs1
  refine triple_cost_mono (CCLin.T_seq (st₁ := s1) (CCLin.T_assign (v := 0)
    (by simp [Expr.eval, c0]))
    (CCLin.T_seq (CCLin.T_assign (v := M) (by simp [Expr.eval, hs1, h57]))
      (triple_conseq hl (fun x hx => ?_) (fun o x ⟨ho, h⟩ => ⟨ho, ?_, h.2.2.2.2.1,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩) le_rfl))) ?_
  · subst hx
    refine ⟨by simp [hs1], by simp [hs1], Nat.zero_le _, fun j hj t ht => by simp [hs1],
      fun _ _ => by simp [hs1], by simp [hs1], by simp [hs1],
      fun r h1 h2 => by simp [hs1, Function.update_of_ne h1, Function.update_of_ne h2]⟩
  · unfold listAt
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp, entry, decT]
    have hW := h.2.2.2.1
    rw [hW i i.2 0 (by norm_num), hW i i.2 1 (by norm_num), hW i i.2 2 (by norm_num)]
    simp [i.2]
  · simp [Expr.size]; omega

end Dec

/-! ### 0-based renumbering on the machine -/

section Renum0

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- A triple whose every outcome is normal, in the shape `triple_seq` expects. -/
lemma triple_normalize {P : State → Prop} {s : Stmt} {Q : Outcome → State → Prop} {B : ℕ}
    (h : Triple w p ω P s Q B) (hn : ∀ o st, Q o st → o = .normal) :
    Triple w p ω P s (fun o st => o = .normal ∧ Q .normal st) B :=
  triple_conseq h (fun _ h => h) (fun o st hq => by obtain rfl := hn o st hq; exact ⟨rfl, hq⟩)
    le_rfl

/-- **0-based renumbering**, length in register 201; register 200 receives the count. -/
def renum0ProgR (L MP O : ℕ) : Stmt :=
  .seq (renumProgR L MP O) (.seq (decProg O) (.assign 200 (.reg 59)))

/-- **0-based renumbering of a represented list.** From a list at `L` representing `(B, Y)` with
labels `< nb` and an all-zero map at `MP`, `renum0ProgR` writes at `O` the same edges, relabelled
`0, …, c − 1` (`c` the number of distinct listed labels, `c ≤ 2M`, `c ≤ nb`), which still
represent `(B, Y)` under the ghost labelling `x ↦ renumP f c T (Lb x) − 1`; that labelling is
`< c` on every vertex whose label is listed and `< c + nb` everywhere. Register 200 holds `c`,
registers 57 and 201 hold `M`, the map is zero again, and memory outside `[MP, MP + nb)` and
`[O, O + 3M)`, real memory and the stream position are unchanged. -/
theorem renum0ProgR_triple {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)}
    {Lb : Fin n → ℕ} {L MP O M nb : ℕ} (S0 : State) (h201 : S0.regs 201 = M)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hL : L + 3 * M + 3 < 2 ^ w)
    (hO : O + 3 * M + 3 < 2 ^ w) (hMP : MP + nb < 2 ^ w) (hM : 2 * M + 2 < 2 ^ w)
    (dLM : Disj L (3 * M) MP nb) (dLO : Disj L (3 * M) O (3 * M)) (dMO : Disj MP nb O (3 * M))
    (hlab : ∀ j < M, S0.mem (ad L j 0) < nb ∧ S0.mem (ad L j 1) < nb)
    (hz : ∀ a < nb, S0.mem (MP + a) = 0) :
    Triple w p ω (· = S0) (renum0ProgR L MP O)
      (fun o st => o = .normal ∧ st.regs 57 = M ∧
        listAt st.mem O M = compactL
          (fun a => (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).1 a - 1)
          (listAt S0.mem L M) ∧
        RepL G B Y (fun x => renumP (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).1
          (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).2
          (endsL (listAt S0.mem L M)).toFinset (Lb x) - 1) (listAt st.mem O M) ∧
        st.regs 200 = (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).2 ∧
        st.regs 200 ≤ 2 * M ∧ st.regs 200 ≤ nb ∧
        (∀ t ∈ listAt st.mem O M, t.1 < st.regs 200 ∧ t.2.1 < st.regs 200) ∧
        (∀ x, Lb x ∈ (endsL (listAt S0.mem L M)).toFinset →
          renumP (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).1
            (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).2
            (endsL (listAt S0.mem L M)).toFinset (Lb x) - 1 < st.regs 200) ∧
        (∀ x, Lb x < nb →
          renumP (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).1
            (renumF (mapOf S0.mem MP) (endsL (listAt S0.mem L M))).2
            (endsL (listAt S0.mem L M)).toFinset (Lb x) - 1 < st.regs 200 + nb) ∧
        (∀ a < nb, st.mem (MP + a) = 0) ∧
        (∀ x, (x < MP ∨ MP + nb ≤ x) → (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        st.rmem = S0.rmem ∧ st.pos = S0.pos ∧ st.regs 201 = S0.regs 201)
      (M * 94 + 20 + (M * (60 + 64) + 20 + (M * 74 + 20) + 1) + 1 +
        (M * 54 + 10 + 2 + 1) + 1) := by
  set l := listAt S0.mem L M with hl
  set R := renumF (mapOf S0.mem MP) (endsL l) with hRdef
  have hzl' : ∀ x ∈ endsL l, mapOf S0.mem MP x = 0 := by
    intro x hx
    obtain ⟨j, hj, h | h⟩ := mem_endsL_listAt hx
    · rw [h]; exact hz _ (hlab j hj).1
    · rw [h]; exact hz _ (hlab j hj).2
  obtain ⟨hrng, -, -, hcard⟩ := renum_spec hzl'
  -- the count is at most `nb`
  have hcnb : R.2 ≤ nb := by
    rw [hcard]
    calc (endsL l).toFinset.card ≤ (Finset.range nb).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨j, hj, h | h⟩ := mem_endsL_listAt (List.mem_toFinset.1 hx)
          · rw [h, Finset.mem_range]; exact (hlab j hj).1
          · rw [h, Finset.mem_range]; exact (hlab j hj).2
      _ = nb := Finset.card_range nb
  have h1 := renumProgR_triple (p := p) (ω := ω) (G := G) S0 h201 hR hL hO hMP hM dLM dLO dMO
    hlab hz
  refine triple_seq (triple_normalize h1 (fun o st h => h.1.1)) (Boruvka.lift fun S1 hS1 => ?_)
  obtain ⟨⟨-, h57, hlO, -, h59, h59le, hrange, hmap, hF1, hR1, hP1⟩, -, g201⟩ := hS1
  -- the decrement pass
  have hv : ∀ j < M, ∀ t ≤ 1, S1.mem (ad O j t) < 2 ^ w := by
    intro j hj t ht
    have hmem : entry S1.mem O j ∈ listAt S1.mem O M := by
      unfold listAt; exact List.mem_ofFn.2 ⟨⟨j, hj⟩, rfl⟩
    obtain ⟨-, a1, -, a2⟩ := hrange _ hmem
    interval_cases t
    · simp only [entry] at a1; omega
    · simp only [entry] at a2; omega
  have h2 := decProg_triple (p := p) (ω := ω) S1 h57 hO hv
  refine triple_cost_mono (triple_seq h2 (Boruvka.lift (B := 2) fun S2 hS2 => ?_)) (by omega)
  obtain ⟨hl2, hF2, hR2, hP2, hRg2⟩ := hS2
  have c59 : S2.regs 59 = R.2 := by rw [hRg2 59 (by norm_num) (by norm_num), h59]
  have cR2w : R.2 < 2 ^ w := by omega
  refine CCLin.T_fin (CCLin.T_assign (v := R.2) (by simp [Expr.eval, c59])) ?_
  -- the list after decrement
  have hfpos : ∀ x ∈ endsL l, 1 ≤ R.1 x := fun x hx => (hrng x (List.mem_toFinset.2 hx)).1
  have hlist : listAt S2.mem O M = compactL (fun a => R.1 a - 1) l := by
    rw [hl2, hlO, compactL_map_dec hfpos]
  refine ⟨rfl, ?_, hlist, ?_, by simp, by simp only [Function.update_self]; rw [← h59]; exact h59le,
    by simp only [Function.update_self]; exact hcnb, ?_, ?_, ?_, ?_, ?_,
    hR2.trans hR1, hP2.trans hP1, ?_⟩
  · simp [hRg2 57 (by norm_num) (by norm_num), h57]
  · rw [hlist]; exact hR.renum0 hzl'
  · intro t ht
    rw [hlist] at ht
    obtain ⟨t0, ht0, -, rfl⟩ := mem_compactL.1 ht
    obtain ⟨e1, e2⟩ := mem_endsL ht0
    have a : 1 ≤ R.1 t0.1 ∧ R.1 t0.1 ≤ R.2 := hrng _ (List.mem_toFinset.2 e1)
    have b : 1 ≤ R.1 t0.2.1 ∧ R.1 t0.2.1 ≤ R.2 := hrng _ (List.mem_toFinset.2 e2)
    simp only [Function.update_self]
    exact ⟨by omega, by omega⟩
  · intro x hx
    simp only [Function.update_self]
    exact ghost_touched hrng hx
  · intro x hx
    simp only [Function.update_self]
    exact ghost_lt hrng hx
  · intro a ha
    unfold Disj at dMO
    rw [hF2 _ (by omega)]; exact hmap a ha
  · intro x hx1 hx2
    rw [hF2 x hx2]; exact hF1 x hx1 hx2
  · simp [hRg2 201 (by norm_num) (by norm_num), g201]

end Renum0

end

end ExactMinCut.Model.Programs.KKTNode

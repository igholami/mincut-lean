import Mathlib
import ExactMinCut.Model.ProbLogic

/-!
# Finite bit dependence, measurability of the halting cost, and random sequencing

Extends `Model/ProbLogic.lean`.

* `exec_window`: a halting run from `st` ending in `st'` reads only the bits at positions
  `st.pos ≤ i < st'.pos`; any bit sequence agreeing there gives the same run, and `st.pos ≤ st'.pos`.
* `measurableSet_haltSet`, `measurable_haltCost`: halting events are countable unions of
  cylinders, so `ω ↦ haltCost w p s st ω` is measurable; `haltCost_congr`: it depends only on the
  bits from `st.pos` on.
* `map_splice`, `lintegral_indicator_indep`: splicing two independent fair-bit sequences at `a`
  is again fair bits; hence an event on bits `< a` is independent of a function of bits `≥ a`.
* `expCost_seq`: sequencing two randomized statements, `B₁ + B₂ + 1`, when every halting run of
  the first part ends normally in a state satisfying the middle predicate.

The loop rule for randomized loops is in `Model/ProbLoop.lean`.
-/

namespace ExactMinCut.Model

open MeasureTheory
open scoped ENNReal

variable {w : ℕ} {p : Program}

/-- **Finite bit dependence.** -/
theorem exec_window (ω : ℕ → Bool) (n : ℕ) : ∀ (s : Stmt) (st : State) (o : Outcome)
    (st' : State) (c : ℕ), exec w p ω n s st = some (o, st', c) →
      st.pos ≤ st'.pos ∧ ∀ ω' : ℕ → Bool, (∀ i, st.pos ≤ i → i < st'.pos → ω' i = ω i) →
        exec w p ω' n s st = some (o, st', c) := by
  induction n with
  | zero => intro s st o st' c h; simp [exec] at h
  | succ n ih =>
    intro s st o st' c h
    cases s with
    | nop =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨le_rfl, fun ω' _ => rfl⟩
    | assign r e =>
      have h' := h
      simp only [exec] at h'
      split at h' <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact ⟨le_rfl, fun ω' _ => h⟩
    | rassign r e =>
      have h' := h
      simp only [exec] at h'
      split at h' <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact ⟨le_rfl, fun ω' _ => h⟩
    | store a e =>
      have h' := h
      simp only [exec] at h'
      split at h' <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact ⟨le_rfl, fun ω' _ => h⟩
    | rstore a e =>
      have h' := h
      simp only [exec] at h'
      split at h' <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact ⟨le_rfl, fun ω' _ => h⟩
    | ret e =>
      have h' := h
      simp only [exec] at h'
      split at h' <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact ⟨le_rfl, fun ω' _ => h⟩
    | flip r =>
      let nx : (ℕ → Bool) → State := fun ω₀ =>
        { st with regs := Function.update st.regs r (if ω₀ st.pos then 1 else 0), pos := st.pos + 1 }
      have e : ∀ ω₀ : ℕ → Bool, exec w p ω₀ (n + 1) (.flip r) st =
          if 0 < w then some (.normal, nx ω₀, 1) else none := fun _ => rfl
      by_cases hw : 0 < w
      · rw [e, ite_eq_left hw] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨by simp [nx], fun ω' hω => ?_⟩
        rw [e, ite_eq_left hw]
        simp only [nx, hω st.pos le_rfl (by simp [nx])]
      · rw [e, ite_eq_right hw] at h; simp at h
    | seq s t =>
      rw [exec_seq_eq] at h
      split at h
      next => simp at h
      next v st1 c1 h1 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hp, hag⟩ := ih s st _ _ _ h1
        refine ⟨hp, fun ω' hω => ?_⟩
        rw [exec_seq_eq, hag ω' hω]
      next st1 c1 h1 =>
        split at h
        next => simp at h
        next o2 st2 c2 h2 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hp1, hag1⟩ := ih s st _ _ _ h1
          obtain ⟨hp2, hag2⟩ := ih t st1 _ _ _ h2
          refine ⟨hp1.trans hp2, fun ω' hω => ?_⟩
          rw [exec_seq_eq, hag1 ω' (fun i hi hi' => hω i hi (by omega))]
          dsimp only
          rw [hag2 ω' (fun i hi hi' => hω i (by omega) hi')]
    | cond e s t =>
      rw [exec_cond_eq] at h
      split at h
      next => simp at h
      next v he =>
        split at h
        next => simp at h
        next o1 st1 c1 h1 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hp, hag⟩ := ih _ st _ _ _ h1
          refine ⟨hp, fun ω' hω => ?_⟩
          rw [exec_cond_eq, he]
          dsimp only
          rw [hag ω' hω]
    | loop e body =>
      rw [exec_loop_eq] at h
      split at h
      next => simp at h
      next v he =>
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨le_rfl, fun ω' _ => ?_⟩
          rw [exec_loop_eq, he]
          dsimp only
          rw [ite_eq_left hv]
        · split at h
          next => simp at h
          next u st1 c1 h1 =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨hp, hag⟩ := ih body st _ _ _ h1
            refine ⟨hp, fun ω' hω => ?_⟩
            rw [exec_loop_eq, he]
            dsimp only
            rw [ite_eq_right hv, hag ω' hω]
          next st1 c1 h1 =>
            split at h
            next => simp at h
            next o2 st2 c2 h2 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨hp1, hag1⟩ := ih body st _ _ _ h1
              obtain ⟨hp2, hag2⟩ := ih _ st1 _ _ _ h2
              refine ⟨hp1.trans hp2, fun ω' hω => ?_⟩
              rw [exec_loop_eq, he]
              dsimp only
              rw [ite_eq_right hv, hag1 ω' (fun i hi hi' => hω i hi (by omega))]
              dsimp only
              rw [hag2 ω' (fun i hi hi' => hω i (by omega) hi')]
    | call r f args =>
      rw [exec_call_eq] at h
      split at h
      next vs body ha hb =>
        split at h
        next => simp at h
        next o1 st1 c1 h1 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨hp, hag⟩ := ih body _ _ _ _ h1
          refine ⟨hp, fun ω' hω => ?_⟩
          rw [exec_call_eq, ha, hb]
          dsimp only
          rw [hag ω' hω]
      next => simp at h

/-! ### Measurability of the halting cost -/

variable (w p) in
/-- Bit sequences on which `s` halts from `st` with cost `c`. -/
def haltSet (s : Stmt) (st : State) (c : ℕ) : Set (ℕ → Bool) :=
  {ω | ∃ n o st', exec w p ω n s st = some (o, st', c)}

/-- The cylinder fixing the bits at positions `a, …, a + k − 1`. -/
def cyl (a k : ℕ) (v : Fin k → Bool) : Set (ℕ → Bool) := {ω | ∀ i : Fin k, ω (a + i) = v i}

lemma measurableSet_cyl (a k : ℕ) (v : Fin k → Bool) : MeasurableSet (cyl a k v) := by
  have : cyl a k v = ⋂ i : Fin k, (fun ω : ℕ → Bool => ω (a + i)) ⁻¹' {v i} := by
    ext ω; simp [cyl]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

/-- The halting set is a countable union of cylinders, hence measurable. -/
theorem measurableSet_haltSet (s : Stmt) (st : State) (c : ℕ) :
    MeasurableSet (haltSet w p s st c) := by
  have heq : haltSet w p s st c =
      ⋃ (k : ℕ) (v : Fin k → Bool) (_ : cyl st.pos k v ⊆ haltSet w p s st c), cyl st.pos k v := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hω
      obtain ⟨n, o, st', he⟩ := hω
      obtain ⟨hp, hag⟩ := exec_window ω n s st o st' c he
      refine ⟨st'.pos - st.pos, fun i => ω (st.pos + i), fun ω' hω' => ?_, fun i => rfl⟩
      refine ⟨n, o, st', hag ω' fun i hi hi' => ?_⟩
      have := hω' ⟨i - st.pos, by omega⟩
      simp only at this
      rwa [show st.pos + (i - st.pos) = i by omega] at this
    · rintro ⟨k, v, hsub, hω⟩; exact hsub hω
  rw [heq]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun v =>
    MeasurableSet.iUnion fun _ => measurableSet_cyl _ _ _

/-- The halting cost as an infimum over halting sets. -/
theorem haltCost_eq_iInf (s : Stmt) (st : State) (ω : ℕ → Bool) :
    haltCost w p s st ω = ⨅ c : ℕ, Set.indicator (haltSet w p s st c)ᶜ (fun _ => ⊤)
      ω ⊔ (c : ℝ≥0∞) := by
  by_cases hs : ∃ n, (exec w p ω n s st).isSome
  · obtain ⟨n, hn⟩ := hs
    obtain ⟨⟨o, st', c0⟩, hr⟩ := Option.isSome_iff_exists.1 hn
    rw [haltCost_eq hr]
    apply le_antisymm
    · refine le_iInf fun c => ?_
      by_cases hc : ω ∈ haltSet w p s st c
      · obtain ⟨m, o', st'', hm⟩ := hc
        have := exec_unique hr hm
        simp only [Prod.mk.injEq] at this
        rw [this.2.2]; exact le_sup_right
      · rw [Set.indicator_of_mem (Set.mem_compl hc)]; simp
    · refine iInf_le_of_le c0 ?_
      have hc : ω ∈ haltSet w p s st c0 := ⟨n, o, st', hr⟩
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hc)]; simp
  · have hT : haltCost w p s st ω = ⊤ := by unfold haltCost; rw [dite_eq_right hs]
    rw [hT]
    symm
    refine iInf_eq_top.2 fun c => ?_
    have hc : ω ∉ haltSet w p s st c := by
      rintro ⟨n, o, st', he⟩; exact hs ⟨n, by rw [he]; rfl⟩
    rw [Set.indicator_of_mem (Set.mem_compl hc)]; simp

/-- **The halting cost is measurable.** -/
theorem measurable_haltCost (s : Stmt) (st : State) : Measurable (haltCost w p s st) := by
  have : haltCost w p s st = fun ω => ⨅ c : ℕ,
      Set.indicator (haltSet w p s st c)ᶜ (fun _ => ⊤) ω ⊔ (c : ℝ≥0∞) :=
    funext (haltCost_eq_iInf s st)
  rw [this]
  exact Measurable.iInf fun c =>
    ((measurable_const.indicator (measurableSet_haltSet s st c).compl)).sup measurable_const

/-- The halting cost from `st` depends only on the bits at positions `≥ st.pos`. -/
theorem haltCost_congr (s : Stmt) (st : State) {ω ω' : ℕ → Bool}
    (h : ∀ i, st.pos ≤ i → ω' i = ω i) : haltCost w p s st ω' = haltCost w p s st ω := by
  by_cases hs : ∃ n, (exec w p ω n s st).isSome
  · obtain ⟨n, hn⟩ := hs
    obtain ⟨⟨o, st', c⟩, hr⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨-, hag⟩ := exec_window ω n s st o st' c hr
    rw [haltCost_eq hr, haltCost_eq (hag ω' fun i hi _ => h i hi)]
  · have hs' : ¬∃ n, (exec w p ω' n s st).isSome := by
      rintro ⟨n, hn⟩
      obtain ⟨⟨o, st', c⟩, hr⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨-, hag⟩ := exec_window ω' n s st o st' c hr
      exact hs ⟨n, by rw [hag ω fun i hi _ => (h i hi).symm]; rfl⟩
    unfold haltCost; rw [dite_eq_right hs, dite_eq_right hs']

/-! ### Independence of disjoint bit windows -/

/-- Splice two bit sequences at position `a`. -/
def splice (a : ℕ) (x : (ℕ → Bool) × (ℕ → Bool)) : ℕ → Bool := fun i => if i < a then x.1 i else x.2 i

lemma measurable_splice (a : ℕ) : Measurable (splice a) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i < a
  · simp only [splice, hi, ite_true]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [splice, hi, ite_false]; exact (measurable_pi_apply i).comp measurable_snd

/-- **Splicing preserves the fair-bit law.** -/
theorem map_splice (a : ℕ) : (coins.prod coins).map (splice a) = coins := by
  classical
  unfold coins
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_splice a) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : splice a ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.filter (· < a) : Finset ℕ) : Set ℕ) t ×ˢ
        Set.pi ((s.filter fun i : ℕ => ¬i < a : Finset ℕ) : Set ℕ) t := by
    ext ⟨α, β⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter,
      splice]
    constructor
    · intro h
      exact ⟨fun i ⟨hi, hia⟩ => by simpa [hia] using h i hi,
        fun i ⟨hi, hia⟩ => by simpa [hia] using h i hi⟩
    · rintro ⟨h1, h2⟩ i hi
      by_cases hia : i < a
      · simpa [hia] using h1 i ⟨hi, hia⟩
      · simpa [hia] using h2 i ⟨hi, hia⟩
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (fun i : ℕ => i < a) _

/-- **Independence:** an event on the bits below `a` and a function of the bits from `a` on. -/
theorem lintegral_indicator_indep (a : ℕ) {C : Set (ℕ → Bool)} (hC : MeasurableSet C)
    (hCdep : ∀ ω ω' : ℕ → Bool, (∀ i < a, ω i = ω' i) → (ω ∈ C ↔ ω' ∈ C))
    {g : (ℕ → Bool) → ℝ≥0∞} (hg : Measurable g)
    (hgdep : ∀ ω ω' : ℕ → Bool, (∀ i, a ≤ i → ω i = ω' i) → g ω = g ω') :
    ∫⁻ ω, C.indicator g ω ∂coins = coins C * ∫⁻ ω, g ω ∂coins := by
  conv_lhs => rw [← map_splice a]
  rw [lintegral_map (hg.indicator hC) (measurable_splice a)]
  have hpt : ∀ x : (ℕ → Bool) × (ℕ → Bool),
      C.indicator g (splice a x) = C.indicator (fun _ => (1 : ℝ≥0∞)) x.1 * g x.2 := by
    intro x
    have h1 : splice a x ∈ C ↔ x.1 ∈ C :=
      hCdep _ _ fun i hi => by simp [splice, hi]
    have h2 : g (splice a x) = g x.2 :=
      hgdep _ _ fun i hi => by simp [splice, not_lt.2 hi]
    by_cases hx : x.1 ∈ C
    · rw [Set.indicator_of_mem (h1.2 hx), Set.indicator_of_mem hx, one_mul, h2]
    · rw [Set.indicator_of_notMem (fun h => hx (h1.1 h)), Set.indicator_of_notMem hx, zero_mul]
  simp_rw [hpt]
  rw [lintegral_prod_mul ((measurable_const.indicator hC).aemeasurable) hg.aemeasurable,
    lintegral_indicator_const hC, one_mul]

/-! ### Sequencing two randomized statements -/

/-- The cylinder fixing the bits at positions `a, a+1, …` to the list `l`. -/
def cylL (a : ℕ) (l : List Bool) : Set (ℕ → Bool) :=
  {ω | ∀ i (h : i < l.length), ω (a + i) = l[i]}

lemma measurableSet_cylL (a : ℕ) (l : List Bool) : MeasurableSet (cylL a l) := by
  have : cylL a l = ⋂ i : Fin l.length, (fun ω : ℕ → Bool => ω (a + i)) ⁻¹' {l[i]} := by
    ext ω; simp only [cylL, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

/-- The window of bits read: the list `ω a, …, ω (b − 1)`. -/
def window (ω : ℕ → Bool) (a k : ℕ) : List Bool := (List.range k).map fun i => ω (a + i)

lemma mem_cylL_window (ω : ℕ → Bool) (a k : ℕ) : ω ∈ cylL a (window ω a k) := by
  intro i hi
  simp [window]

/-- **Sequencing two randomized statements.** -/
theorem expCost_seq {P M : State → Prop} {s t : Stmt} {B₁ B₂ : ℝ≥0∞}
    (h₁ : ExpCost w p P s B₁)
    (hpost : ∀ st, P st → ∀ ω n o st' c, exec w p ω n s st = some (o, st', c) →
      o = .normal ∧ M st')
    (h₂ : ExpCost w p M t B₂) :
    ExpCost w p P (.seq s t) (B₁ + B₂ + 1) := by
  classical
  intro st hP
  -- windows on which `s` halts reading exactly that window
  let Good : List Bool → Prop := fun l => ∃ st1 : State, ∃ c : ℕ, st1.pos = st.pos + l.length ∧
    ∀ ω ∈ cylL st.pos l, ∃ n, exec w p ω n s st = some (.normal, st1, c)
  let fin : List Bool → State := fun l => if h : Good l then h.choose else st
  have hfin : ∀ l (hl : Good l), (fin l).pos = st.pos + l.length ∧ ∃ c, ∀ ω ∈ cylL st.pos l,
      ∃ n, exec w p ω n s st = some (.normal, fin l, c) := by
    intro l hl
    simp only [fin, dite_eq_left hl]
    obtain ⟨c, hpos, hrun⟩ := hl.choose_spec
    exact ⟨hpos, c, hrun⟩
  -- every window is nonempty
  have hne : ∀ l : List Bool, ∃ ω, ω ∈ cylL st.pos l := by
    intro l
    refine ⟨fun i => l.getD (i - st.pos) false, fun i hi => ?_⟩
    simp [List.getElem?_eq_getElem hi]
  have hM : ∀ l (hl : Good l), M (fin l) := by
    intro l hl
    obtain ⟨-, c, hrun⟩ := hfin l hl
    obtain ⟨ω, hω⟩ := hne l
    obtain ⟨n, hn⟩ := hrun ω hω
    exact (hpost st hP ω n _ _ _ hn).2
  -- the second-part terms
  let T : List Bool → (ℕ → Bool) → ℝ≥0∞ := fun l ω =>
    if Good l then (cylL st.pos l).indicator (haltCost w p t (fin l)) ω else 0
  -- pointwise bound
  have hpt : ∀ ω, haltCost w p (.seq s t) st ω ≤ haltCost w p s st ω + 1 + ∑' l, T l ω := by
    intro ω
    by_cases hs : ∃ n, (exec w p ω n s st).isSome
    · obtain ⟨n, hn⟩ := hs
      obtain ⟨⟨o, st1, c⟩, hr⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨rfl, -⟩ := hpost st hP ω n _ _ _ hr
      obtain ⟨hp, hag⟩ := exec_window ω n s st _ _ _ hr
      set l := window ω st.pos (st1.pos - st.pos)
      have hlen : l.length = st1.pos - st.pos := by simp [l, window]
      have hgood : Good l := by
        refine ⟨st1, c, by omega, fun ω' hω' => ⟨n, hag ω' fun i hi hi' => ?_⟩⟩
        have := hω' (i - st.pos) (by omega)
        simp only [l, window, List.getElem_map, List.getElem_range] at this
        rwa [show st.pos + (i - st.pos) = i by omega] at this
      have hfin1 : fin l = st1 := by
        obtain ⟨-, c', hrun⟩ := hfin l hgood
        obtain ⟨n', hn'⟩ := hrun ω (mem_cylL_window ω _ _)
        have := exec_unique hn' hr
        simp only [Prod.mk.injEq] at this
        exact this.2.1
      have hT : T l ω = haltCost w p t st1 ω := by
        show (if Good l then _ else 0) = _
        rw [ite_eq_left hgood, Set.indicator_of_mem (mem_cylL_window ω _ _), hfin1]
      have hle : haltCost w p t st1 ω ≤ ∑' l, T l ω :=
        le_trans (le_of_eq hT.symm) (ENNReal.le_tsum (f := fun l => T l ω) l)
      rw [haltCost_eq hr]
      by_cases ht : ∃ m, (exec w p ω m t st1).isSome
      · obtain ⟨m, hm⟩ := ht
        obtain ⟨⟨o2, st2, c2⟩, hr2⟩ := Option.isSome_iff_exists.1 hm
        rw [haltCost_eq (exec_seq_normal (exec_mono (le_max_left n m) hr)
          (exec_mono (le_max_right n m) hr2))]
        rw [haltCost_eq hr2] at hle
        push_cast
        calc (c : ℝ≥0∞) + c2 + 1 = c + 1 + c2 := by ring
          _ ≤ c + 1 + ∑' l, T l ω := by gcongr
      · have : haltCost w p t st1 ω = ⊤ := by unfold haltCost; rw [dite_eq_right ht]
        rw [this, top_le_iff] at hle
        rw [hle]; simp
    · have : haltCost w p s st ω = ⊤ := by unfold haltCost; rw [dite_eq_right hs]
      rw [this]; simp
  -- integrate
  have hTmeas : ∀ l, Measurable (T l) := by
    intro l
    simp only [T]
    split_ifs
    · exact (measurable_haltCost t _).indicator (measurableSet_cylL _ _)
    · exact measurable_const
  have hTint : ∀ l, ∫⁻ ω, T l ω ∂coins ≤
      (if Good l then coins (cylL st.pos l) else 0) * B₂ := by
    intro l
    simp only [T]
    split_ifs with hl
    · obtain ⟨hpos, -⟩ := hfin l hl
      rw [lintegral_indicator_indep (st.pos + l.length) (measurableSet_cylL _ _)
        (fun ω ω' h => by
          simp only [cylL, Set.mem_ofPred_eq]
          exact ⟨fun h1 i hi => by rw [← h _ (by omega)]; exact h1 i hi,
            fun h1 i hi => by rw [h _ (by omega)]; exact h1 i hi⟩)
        (measurable_haltCost t _)
        (fun ω ω' h => (haltCost_congr t (fin l) fun i hi => (h i (by omega)).symm).symm)]
      exact mul_le_mul_right (h₂ _ (hM l hl)) _
    · simp
  -- the good windows are disjoint
  let F : List Bool → Set (ℕ → Bool) := fun l => if Good l then cylL st.pos l else ∅
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro l l' hll'
    simp only [Function.onFun, F]
    split_ifs with hl hl'
    · rw [Set.disjoint_left]
      intro ω h1 h2
      obtain ⟨hpos, c, hrun⟩ := hfin l hl
      obtain ⟨hpos', c', hrun'⟩ := hfin l' hl'
      obtain ⟨n, hn⟩ := hrun ω h1
      obtain ⟨n', hn'⟩ := hrun' ω h2
      have := exec_unique hn hn'
      simp only [Prod.mk.injEq] at this
      have hlen : l.length = l'.length := by
        have := congrArg State.pos this.2.1; omega
      apply hll'
      refine List.ext_getElem hlen fun i hi hi' => ?_
      rw [← h1 i hi, ← h2 i hi']
    all_goals simp
  have hsum : ∑' l, (if Good l then coins (cylL st.pos l) else 0) ≤ 1 := by
    have : ∑' l, (if Good l then coins (cylL st.pos l) else 0) = coins (⋃ l, F l) := by
      rw [measure_iUnion hdisj fun l => by
        simp only [F]; split_ifs
        · exact measurableSet_cylL _ _
        · exact MeasurableSet.empty]
      refine tsum_congr fun l => ?_
      simp only [F]; split_ifs <;> simp
    rw [this]; exact prob_le_one
  calc ∫⁻ ω, haltCost w p (.seq s t) st ω ∂coins
      ≤ ∫⁻ ω, (haltCost w p s st ω + 1) + ∑' l, T l ω ∂coins :=
        lintegral_mono fun ω => (hpt ω).trans le_rfl
    _ = ∫⁻ ω, haltCost w p s st ω + 1 ∂coins + ∑' l, ∫⁻ ω, T l ω ∂coins := by
        rw [lintegral_add_left (f := fun ω => haltCost w p s st ω + 1)
            ((measurable_haltCost s st).add measurable_const),
          lintegral_tsum fun l => (hTmeas l).aemeasurable]
    _ ≤ (B₁ + 1) + ∑' l, (if Good l then coins (cylL st.pos l) else 0) * B₂ := by
        gcongr with l
        · rw [lintegral_add_right _ measurable_const]; simp only [lintegral_const, measure_univ,
            mul_one]; exact add_le_add (h₁ st hP) le_rfl
        · exact hTint l
    _ ≤ (B₁ + 1) + 1 * B₂ := by
        rw [ENNReal.tsum_mul_right]; gcongr
    _ = B₁ + B₂ + 1 := by ring

end ExactMinCut.Model

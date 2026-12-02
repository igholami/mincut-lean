import Mathlib
import ExactMinCut.Section10.LevelFull
import ExactMinCut.Section09.GuaranteeTransfer

/-!
# The recursion over depths: lifting on the machine, and composition of laws

Paper reference: §10.1 (the recursive step outputs `F ∪ T'` for the predecessor's tree `T'` on
the quotient by the selected forest `F`, Lemma 8.5) and §10 (the depth recursion).

**(1) Lifting on the machine.** Contraction keeps edge identifiers (the quotient edge `j` is the
original edge `j`, `Multigraph.quotient`), so lifting the recursive call's tree through the
quotient is a bitwise `or` of two flag arrays: the selected-forest flags written by
`LevelFull.levelAll` (`REC + f`) and the recursive call's tree flags.
* `liftProg` (registers `90`–`94`): `OUT + f := REC[f] ∨ TF[f]` for `f < m`.
* `liftProg_triple`: it halts with `OUT + f` holding the flag of `F ∪ T`, memory outside
  `[OUT, OUT + m)` unchanged, cost `≤ 22m + 7`.
* `lift_law`: as a map on flag vectors this is exactly the law map of `liftLaw` (Lemma 8.5 in law
  form): pushing a quotient tree law `L` to flags and applying the machine's map gives the flags
  of `liftLaw G … L`.

**(2) Composition of laws.** `Close μ ν ε` (every `[0,1]`-valued measurable test has integrals
within `ε`, both ways; it implies the same for every measurable event, `Close.set`).
* `Close.map`, `Close.bind`: a deterministic post-processing keeps the distance; composing a
  first stage at distance `ε₁` with kernels at distance `ε₂` (pointwise) gives distance
  `ε₁ + ε₂`. This is the composition theorem for one level: if the machine level's output law is
  `ε₁`-close to the mathematical step's (index, history) law and, on every quotient, the machine's
  recursive output law is `ε_r`-close to the depth-`r` law, then the lifted output is
  `(ε₁ + ε_r)`-close to depth `r + 1` (`level_compose`).
* `close_iter`: iterating over depths, the errors add: depth `s` is `(ε₀ + Σ_{r<s} δ_r)`-close.

**What is not done here.** The machine-level glue that would make these hypotheses concrete is not
written: turning `LevelFull.levelAll_law`'s event-wise two-sided bound (with its `Fits`/`Bad`
events) into a `Close` statement on the output space, copying the contracted edge array to the
next level's input position with the frames that keep the selected-forest flags, the
initial-tree / schedule-table inputs of each level (still memory inputs of `levelAll`), and a
depth-`s` machine statement assembled from these pieces.
-/

namespace ExactMinCut.Section10.RecursionProgram

open MeasureTheory ExactMinCut.Model ExactMinCut.Model.Programs ExactMinCut.Graph Finset
open scoped ENNReal

noncomputable section

/-! ### (1) Lifting on the machine -/

section Lift

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The `0/1` flag of membership. -/
def flagOf (F : Finset ℕ) (f : ℕ) : ℕ := if f ∈ F then 1 else 0

lemma flagOf_le (F : Finset ℕ) (f : ℕ) : flagOf F f ≤ 1 := by
  unfold flagOf; split_ifs <;> simp

lemma flagOf_or (F T : Finset ℕ) (f : ℕ) :
    flagOf F f ||| flagOf T f = flagOf (F ∪ T) f := by
  unfold flagOf
  by_cases hF : f ∈ F <;> by_cases hT : f ∈ T <;> simp [hF, hT]

/-- `rb + rj`. -/
def eR (rb rj : ℕ) : Expr := .bin .add (.reg rb) (.reg rj)

/-- One edge: `OUT[j] := REC[j] or TF[j]; j := j + 1`. -/
def liftBody : Stmt :=
  .seq (.store (eR 94 90) (.bin .or (.load (eR 92 90)) (.load (eR 93 90))))
    (.assign 90 (.bin .add (.reg 90) (.const 1)))

/-- **The lifting program.** Registers: `90 = j`, `91 = m`, `92 = REC`, `93 = TF`, `94 = OUT`. -/
def liftProg : Stmt :=
  .seq (.assign 90 (.const 0)) (.loop (.bin .lt (.reg 90) (.reg 91)) liftBody)

/-- The loop invariant after `j` edges. -/
def LJ (m REC TF OUT : ℕ) (F T : Finset ℕ) (M0 : ℕ → ℕ) (j : ℕ) (st : State) : Prop :=
  st.regs 90 = j ∧ st.regs 91 = m ∧ st.regs 92 = REC ∧ st.regs 93 = TF ∧ st.regs 94 = OUT ∧
    ∀ a, st.mem a = if OUT ≤ a ∧ a < OUT + j then flagOf (F ∪ T) (a - OUT) else M0 a

variable {m REC TF OUT : ℕ} {F T : Finset ℕ} {M0 : ℕ → ℕ}

theorem liftBody_T (hw1 : 1 < 2 ^ w) (hR : REC + m ≤ OUT) (hTF : TF + m ≤ OUT)
    (hO : OUT + m < 2 ^ w) (hF : ∀ f < m, M0 (REC + f) = flagOf F f)
    (hT : ∀ f < m, M0 (TF + f) = flagOf T f) (j : ℕ) (hj : j < m) :
    Triple w p ω (LJ m REC TF OUT F T M0 j) liftBody
      (fun o st => o = .normal ∧ LJ m REC TF OUT F T M0 (j + 1) st) 18 := by
  refine Boruvka.lift fun st hst => ?_
  obtain ⟨h90, h91, h92, h93, h94, hmem⟩ := hst
  have hRj : st.mem (REC + j) = flagOf F j := by
    rw [hmem]; split_ifs with h
    · omega
    · exact hF j hj
  have hTj : st.mem (TF + j) = flagOf T j := by
    rw [hmem]; split_ifs with h
    · omega
    · exact hT j hj
  have hv : flagOf (F ∪ T) j < 2 ^ w := by have := flagOf_le (F ∪ T) j; omega
  have hRw : REC + j < 2 ^ w := by omega
  have hTw : TF + j < 2 ^ w := by omega
  have hOw : OUT + j < 2 ^ w := by omega
  have hj1 : j + 1 < 2 ^ w := by omega
  have ea : (eR 94 90).eval w st = some (OUT + j) := by
    simp [eR, Expr.eval, BinOp.eval, h94, h90, hOw]
  have ee : (Expr.bin .or (.load (eR 92 90)) (.load (eR 93 90))).eval w st =
      some (flagOf (F ∪ T) j) := by
    simp [eR, Expr.eval, BinOp.eval, h92, h93, h90, hRw, hTw, hRj, hTj, flagOf_or, hv]
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_store ea ee)
    (CCLin.T_fin (CCLin.T_assign (r := 90) (v := j + 1) ?_) ?_)) ?_
  · simp [Expr.eval, BinOp.eval, h90, hw1, hj1]
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun a => ?_⟩
    · simp
    · simp [h91]
    · simp [h92]
    · simp [h93]
    · simp [h94]
    · simp only
      by_cases ha : a = OUT + j
      · subst ha
        simp only [Function.update_self]
        split_ifs with h
        · congr 1; omega
        · omega
      · rw [Function.update_of_ne ha, hmem]
        split_ifs with h1 h2 h2
        · rfl
        · omega
        · omega
        · rfl
  · simp [eR, Expr.size]

/-- **Lifting on the machine.** -/
theorem liftProg_triple (hw1 : 1 < 2 ^ w) (hR : REC + m ≤ OUT) (hTF : TF + m ≤ OUT)
    (hO : OUT + m < 2 ^ w) (hF : ∀ f < m, M0 (REC + f) = flagOf F f)
    (hT : ∀ f < m, M0 (TF + f) = flagOf T f) :
    Triple w p ω (fun st => st.regs 91 = m ∧ st.regs 92 = REC ∧ st.regs 93 = TF ∧
        st.regs 94 = OUT ∧ st.mem = M0) liftProg
      (fun o st => o = .normal ∧ (∀ f < m, st.mem (OUT + f) = flagOf (F ∪ T) f) ∧
        ∀ a, (a < OUT ∨ OUT + m ≤ a) → st.mem a = M0 a)
      (m * 22 + 7) := by
  refine Boruvka.lift fun st ⟨h91, h92, h93, h94, hM⟩ => ?_
  have hloop := Boruvka.for_triple (w := w) (p := p) (ω := ω)
    (J := LJ m REC TF OUT F T M0) (r := 90) (rb := 91) (N := m) (b := 18) hw1
    (fun j x hx => ⟨hx.1, hx.2.1⟩) (fun j hj => liftBody_T hw1 hR hTF hO hF hT j hj)
  have h0 : (0 : ℕ) < 2 ^ w := by omega
  refine triple_cost_mono (CCLin.T_seq (CCLin.T_assign (r := 90) (v := 0) (by
      simp [Expr.eval, h0])) (triple_conseq hloop (fun x hx => ?_) (fun o x hx => ?_) le_rfl))
    ?_
  · subst hx
    refine ⟨by simp, by simp [h91], by simp [h92], by simp [h93], by simp [h94], fun a => ?_⟩
    simp [hM]
  · obtain ⟨ho, _, _, _, _, _, hmem⟩ := hx
    refine ⟨ho, fun f hf => ?_, fun a ha => ?_⟩
    · rw [hmem]; split_ifs with h
      · congr 1; omega
      · omega
    · rw [hmem]; split_ifs with h
      · omega
      · rfl
  · simp [Expr.size]; omega

end Lift

/-! ### The lifting map is `liftLaw`'s map -/

section LiftLaw

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {m : ℕ}

/-- Edge identifiers of `Fin m` as natural numbers. -/
def natSet (T : Finset (Fin m)) : Finset ℕ := T.map Fin.valEmbedding

/-- The flag vector of an edge set. -/
def flagVec (T : Finset (Fin m)) : ℕ → ℕ := flagOf (natSet T)

/-- The machine's lifting map on flag vectors: `f ↦ F[f] or x[f]`. -/
def liftOut (F : Finset ℕ) (x : ℕ → ℕ) : ℕ → ℕ := fun f => flagOf F f ||| x f

lemma liftOut_flagVec (F T : Finset (Fin m)) :
    liftOut (natSet F) (flagVec T) = flagVec (F ∪ T) := by
  funext f
  simp [liftOut, flagVec, flagOf_or, natSet, Finset.map_union]

lemma measurable_liftOut (F : Finset ℕ) : Measurable (liftOut F) := by
  refine measurable_pi_iff.2 fun f => ?_
  exact (Measurable.of_discrete (f := fun y : ℕ => flagOf F f ||| y)).comp
    (measurable_pi_apply f)

lemma measurable_flagVec : Measurable (flagVec (m := m)) := measurable_from_top

/-- **Lemma 8.5 on the machine, law form.** Applying the machine's lifting map to the flags of a
quotient tree law gives exactly the flags of `liftLaw`. -/
theorem lift_law (G : Multigraph V (Fin m)) {F : Finset (Fin m)} {π : V → W}
    (hsurj : Function.Surjective π) (hπ : ∀ u v, π u = π v ↔ G.Joined F u v)
    (hloop : ∀ e ∈ F, (G.ends e).1 ≠ (G.ends e).2)
    (hforest : F.card + compCount G F = Fintype.card V)
    (L : Section08.TreeLaw (G.quotient π)) :
    (L.μ.map flagVec).map (liftOut (natSet F)) =
      (Section09.liftLaw G hsurj hπ hloop hforest L).μ.map flagVec := by
  rw [Measure.map_map (measurable_liftOut _) measurable_flagVec]
  change L.μ.map _ = (L.μ.map (F ∪ ·)).map flagVec
  rw [Measure.map_map measurable_flagVec measurable_from_top]
  congr 1
  funext T
  exact liftOut_flagVec F T

end LiftLaw

/-! ### (2) Closeness of laws and its composition -/

section Close

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Two laws are `ε`-close: every measurable `[0,1]`-valued test has integrals within `ε`, both
ways. -/
def Close (μ ν : Measure α) (ε : ℝ≥0∞) : Prop :=
  ∀ f : α → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + ε ∧ ∫⁻ x, f x ∂ν ≤ ∫⁻ x, f x ∂μ + ε

lemma close_refl (μ : Measure α) : Close μ μ 0 := fun f _ _ => by simp

lemma Close.symm {μ ν : Measure α} {ε : ℝ≥0∞} (h : Close μ ν ε) : Close ν μ ε :=
  fun f hf h1 => (h f hf h1).symm

lemma Close.mono {μ ν : Measure α} {ε ε' : ℝ≥0∞} (h : Close μ ν ε) (hε : ε ≤ ε') :
    Close μ ν ε' := fun f hf h1 =>
  ⟨(h f hf h1).1.trans (by gcongr), (h f hf h1).2.trans (by gcongr)⟩

/-- Closeness for events. -/
lemma Close.set {μ ν : Measure α} {ε : ℝ≥0∞} (h : Close μ ν ε) {A : Set α}
    (hA : MeasurableSet A) : μ A ≤ ν A + ε ∧ ν A ≤ μ A + ε := by
  have := h (A.indicator 1) (measurable_one.indicator hA)
    (fun x => by by_cases hx : x ∈ A <;> simp [hx])
  simpa [lintegral_indicator_one hA] using this

/-- A deterministic post-processing keeps the distance. -/
lemma Close.map {μ ν : Measure α} {ε : ℝ≥0∞} (h : Close μ ν ε) {g : α → β}
    (hg : Measurable g) : Close (μ.map g) (ν.map g) ε := by
  intro f hf h1
  rw [lintegral_map hf hg, lintegral_map hf hg]
  exact h (f ∘ g) (hf.comp hg) (fun x => h1 (g x))

lemma lintegral_le_one {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ≥0∞}
    (h1 : ∀ x, f x ≤ 1) : ∫⁻ x, f x ∂μ ≤ 1 := by
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono h1
    _ = 1 := by simp

/-- **Composition.** A first stage at distance `ε₁`, then pointwise kernels at distance `ε₂`. -/
theorem Close.bind {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ κ' : α → Measure β} (hκ : Measurable κ) (hκ' : Measurable κ')
    (hp : ∀ x, IsProbabilityMeasure (κ x)) (hp' : ∀ x, IsProbabilityMeasure (κ' x))
    {ε₁ ε₂ : ℝ≥0∞} (h₁ : Close μ ν ε₁) (h₂ : ∀ x, Close (κ x) (κ' x) ε₂) :
    Close (μ.bind κ) (ν.bind κ') (ε₁ + ε₂) := by
  intro f hf h1
  rw [Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable,
    Measure.lintegral_bind hκ'.aemeasurable hf.aemeasurable]
  set g : α → ℝ≥0∞ := fun x => ∫⁻ y, f y ∂κ x
  set g' : α → ℝ≥0∞ := fun x => ∫⁻ y, f y ∂κ' x
  have hg : Measurable g := (Measure.measurable_lintegral hf).comp hκ
  have hg' : Measurable g' := (Measure.measurable_lintegral hf).comp hκ'
  have hg1 : ∀ x, g x ≤ 1 := fun x => by have := hp x; exact lintegral_le_one h1
  have hg1' : ∀ x, g' x ≤ 1 := fun x => by have := hp' x; exact lintegral_le_one h1
  constructor
  · calc ∫⁻ x, g x ∂μ ≤ ∫⁻ x, g x ∂ν + ε₁ := (h₁ g hg hg1).1
      _ ≤ ∫⁻ x, (g' x + ε₂) ∂ν + ε₁ :=
          add_le_add (lintegral_mono fun x => (h₂ x f hf h1).1) le_rfl
      _ = ∫⁻ x, g' x ∂ν + (ε₁ + ε₂) := by
          rw [lintegral_add_right _ measurable_const]; simp; ring
  · calc ∫⁻ x, g' x ∂ν ≤ ∫⁻ x, g' x ∂μ + ε₁ := (h₁ g' hg' hg1').2
      _ ≤ ∫⁻ x, (g x + ε₂) ∂μ + ε₁ :=
          add_le_add (lintegral_mono fun x => (h₂ x f hf h1).2) le_rfl
      _ = ∫⁻ x, g x ∂μ + (ε₁ + ε₂) := by
          rw [lintegral_add_right _ measurable_const]; simp; ring

/-- A probability measure bound by a probability kernel is a probability measure. -/
lemma isProb_bind {μ : Measure α} [IsProbabilityMeasure μ] {κ : α → Measure β}
    (hκ : Measurable κ) (hp : ∀ x, IsProbabilityMeasure (κ x)) :
    IsProbabilityMeasure (μ.bind κ) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
  simp [measure_univ]

/-- **One level.** The machine level's output law `ν₁` is `ε₁`-close to the mathematical
(index, history) law `μ₁`; on every outcome the machine's recursive output (already lifted) is
`ε_r`-close to the mathematical lifted depth-`r` law. Then the machine's depth-`r+1` output is
`(ε₁ + ε_r)`-close to the mathematical depth-`r+1` law `μ₁.bind lift`. -/
theorem level_compose {μ₁ ν₁ : Measure α} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    {lift lift' : α → Measure β} (hl : Measurable lift) (hl' : Measurable lift')
    (hp : ∀ x, IsProbabilityMeasure (lift x)) (hp' : ∀ x, IsProbabilityMeasure (lift' x))
    {ε₁ εr : ℝ≥0∞} (h₁ : Close ν₁ μ₁ ε₁) (hr : ∀ x, Close (lift' x) (lift x) εr) :
    Close (ν₁.bind lift') (μ₁.bind lift) (ε₁ + εr) :=
  Close.bind hl' hl hp' hp h₁ hr

/-- **Iteration over depths.** If depth `r + 1` is obtained from depth `r` by a kernel on both
sides, the base laws are `ε₀`-close and the kernels pointwise `δ_r`-close, then depth `s` is
`(ε₀ + Σ_{r<s} δ_r)`-close. -/
theorem close_iter (μ ν : ℕ → Measure α) (κ κ' : ℕ → α → Measure α)
    (hμ : ∀ r, μ (r + 1) = (μ r).bind (κ r)) (hν : ∀ r, ν (r + 1) = (ν r).bind (κ' r))
    (hκ : ∀ r, Measurable (κ r)) (hκ' : ∀ r, Measurable (κ' r))
    (hp : ∀ r x, IsProbabilityMeasure (κ r x)) (hp' : ∀ r x, IsProbabilityMeasure (κ' r x))
    (hμ0 : IsProbabilityMeasure (μ 0)) (hν0 : IsProbabilityMeasure (ν 0))
    {ε₀ : ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (h0 : Close (μ 0) (ν 0) ε₀)
    (hδ : ∀ r x, Close (κ r x) (κ' r x) (δ r)) (s : ℕ) :
    IsProbabilityMeasure (μ s) ∧ IsProbabilityMeasure (ν s) ∧
      Close (μ s) (ν s) (ε₀ + ∑ r ∈ Finset.range s, δ r) := by
  induction s with
  | zero => exact ⟨hμ0, hν0, by simpa using h0⟩
  | succ s ih =>
    obtain ⟨hμs, hνs, hc⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [hμ]; exact isProb_bind (hκ s) (hp s)
    · rw [hν]; exact isProb_bind (hκ' s) (hp' s)
    · rw [hμ, hν, Finset.sum_range_succ, ← add_assoc]
      exact Close.bind (hκ s) (hκ' s) (hp s) (hp' s) hc (hδ s)

end Close

end

end ExactMinCut.Section10.RecursionProgram

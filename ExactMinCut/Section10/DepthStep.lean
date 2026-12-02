import Mathlib
import ExactMinCut.MainTheoremMSTBase
import ExactMinCut.Section10.DepthClose

/-!
# One machine depth step against the faithful step on the machine's own inner laws

Paper reference: §10 (the recursion: level step, contraction, one inner call, lift).

This file produces the per-level hypothesis `hstep` of `TowerMST.tower_close_mst` /
`MSTBase.close_mainLawB` for a machine family, from
* a closeness hypothesis for the machine **level** (its decoded (index, forest) output against a
  faithful level law `levF`, the shape of `LevelFaith.levelStepM_close_faithful`),
* the run interface of the copy / inner call / lift stages (deterministic copy and lift, the inner
  call has the machine's depth-`r` law on the quotient instance),
* the decomposition of the faithful step into `levF` bound with its inner kernel.

**The machine family.** A machine law is a probability measure on `Option (Finset E)` (failure is
`none`). It is not a tree law: failure and non-spanning outputs have positive probability in general.
`repO H hH` repairs an output (anything that is not a spanning tree of `H` becomes a fixed spanning
tree of `H`), so `famOf mach` is a `Family E 0` (guarantee `0` is trivial). This is the family the
tower theorems take; the repair map is also the final tree map (every value is a spanning tree,
as `MainTheoremMachineMST.machine_prog_two_thirds_logG` requires of `tr`).

* `exists_spanningTree`, `repT`, `repO`, `repO_spanning`, `treeLawOf`, `famOf`, `famOf_mu`.
* `treeLaw_card_one`: on a one-vertex graph every tree law is the point mass at `∅` (so the
  `λ = 0` branch of `stepRef` costs nothing).
* `close_map_of_agree`: images of one law under two maps that agree off `B` are `μ B`-close.
* `rest_law`: the exact law of `copy; inner; lift` (deterministic copy and lift) — strong Markov
  (`DepthRun.seq_law`).
* **`step_close_inst`**: the machine's `level; copy; inner; lift` is `(εL + η)`-close to `levF`
  bound with the lifted reference kernel, where `η` bounds the inner law's mass where the inner
  output is not repaired consistently (failure / non-spanning output).
* `LevelInst`: the per-instance data of one machine level (programs, start state, decoders, `levF`,
  the level closeness, the run interface with the inner law equal to the machine family's law on the
  quotient by the selected forest (`kernelOf`'s quotient), and the faithful decomposition).
* **`stepRef_close_inst`**, **`hstep_machine`**: the hypothesis `hstep` of the tower theorems for
  `M r = famOf (mach r)`, with `δ r = εL r + η r`.
* **`coins_map_repO`** (identification (2)): `coins.map (repO G hG ∘ trO) = (famOf mach … G hG).1.μ`
  when `coins.map trO = mach G hG`; `repO_spanning` gives that every value is a spanning tree.
* **`hclose_machine`**: the closeness hypothesis `hclose` against `MSTBase.mainLawB` for the
  repaired depth-`s` machine output.

**Not done (the `LevelInst` fields and `hbad` are hypotheses).**
* `decomp`: the faithful step (`rawStepMST` = `algOuterSel` with `mstSel`) as the all-time
  faithful level law `levF` bound with the lifted kernel. `levF` has to be the all-time law;
  `LevelFaith.stepFaith` uses the horizon-`x` selection `selListL` and the relabelled slot model.
* `level_close`: `LevelFaith.levelStepM_close_faithful` is stated against `stepFaith` (horizon
  `x`), on `Multigraph (Fin n) (Fin m)` with the decoder `selAbs m REC` into `ℕ × Finset (Fin m)`.
* `run`: the copy and lift run theorems with per-depth frames. The inner law must equal the family
  law on `kernelOf`'s quotient type `Quotient (jSetoid H F)`. The machine stores a relabelled
  `Fin n'`-vertex graph, so this needs the machine family on an arbitrary `W` to be defined through
  an encoding and to be invariant under vertex relabelling.
* `hbad`: the depth-`r` machine's mass on failure or non-spanning output (`η r`).
-/

namespace ExactMinCut.Section10.DepthStep

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section10 ExactMinCut.Section10.AlgStep ExactMinCut.MSTMain ExactMinCut.TowerMST
  ExactMinCut.MSTBase ExactMinCut.Model ExactMinCut.Section10.DepthRun
  ExactMinCut.Section10.DepthClose
open ExactMinCut.Section10.RecursionProgram (Close close_refl)
open scoped ENNReal

noncomputable section

/-! ### Closeness of two images of one law -/

section Agree

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Two maps agreeing off `B`.** The images of `μ` are `μ B`-close. -/
theorem close_map_of_agree (μ : Measure α) {f g : α → β} (hf : Measurable f) (hg : Measurable g)
    {B : Set α} (hB : MeasurableSet B) (hfg : ∀ x, x ∉ B → f x = g x) :
    Close (μ.map f) (μ.map g) (μ B) := by
  have key : ∀ (f g : α → β), Measurable f → Measurable g → (∀ x, x ∉ B → f x = g x) →
      ∀ φ : β → ℝ≥0∞, Measurable φ → (∀ y, φ y ≤ 1) →
        ∫⁻ y, φ y ∂(μ.map f) ≤ ∫⁻ y, φ y ∂(μ.map g) + μ B := by
    intro f g hf hg hfg φ hφ h1
    rw [lintegral_map hφ hf, lintegral_map hφ hg, ← lintegral_indicator_one hB,
      ← lintegral_add_right _ (measurable_one.indicator hB)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, Pi.one_apply]
      exact (h1 _).trans le_add_self
    · rw [hfg x hx]; exact le_self_add
  exact fun φ hφ h1 => ⟨key f g hf hg hfg φ hφ h1,
    key g f hg hf (fun x hx => (hfg x hx).symm) φ hφ h1⟩

/-- Pushing a bind forward. -/
lemma map_bind {γ : Type*} [MeasurableSpace γ] (μ : Measure α) {κ : α → Measure β}
    (hκ : Measurable κ) {f : β → γ} (hf : Measurable f) (hκf : Measurable fun a => (κ a).map f) :
    (μ.bind κ).map f = μ.bind fun a => (κ a).map f := by
  ext A hA
  rw [Measure.map_apply hf hA, Measure.bind_apply (hf hA) hκ.aemeasurable,
    Measure.bind_apply hA hκf.aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.map_apply hf hA]

end Agree

/-! ### Repair and the machine family -/

section Repair

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {W : Type} [Fintype W] [DecidableEq W]

/-- Every good graph has a spanning tree (the base family is a tree law on it). -/
lemma exists_spanningTree {H : Multigraph W E} (hH : Good H) : ∃ T, H.IsSpanningTree T := by
  obtain ⟨L, -⟩ := baseFam (E := E) W H hH
  have := L.isProb
  exact L.spanning.exists

/-- The repair of an edge set: itself if it is a spanning tree of `H`, else a fixed spanning tree. -/
def repT (H : Multigraph W E) (hH : Good H) (T : Finset E) : Finset E :=
  if H.IsSpanningTree T then T else (exists_spanningTree hH).choose

lemma repT_spanning (H : Multigraph W E) (hH : Good H) (T : Finset E) :
    H.IsSpanningTree (repT H hH T) := by
  unfold repT
  split_ifs with h
  · exact h
  · exact (exists_spanningTree hH).choose_spec

lemma repT_of_spanning {H : Multigraph W E} (hH : Good H) {T : Finset E} (h : H.IsSpanningTree T) :
    repT H hH T = T := ite_eq_left_iff.2 fun h' => absurd h h'

/-- The repaired decoding of a machine output (`none` is decoded as `∅`, then repaired). -/
def repO (H : Multigraph W E) (hH : Good H) (o : Option (Finset E)) : Finset E :=
  repT H hH (o.getD ∅)

lemma repO_spanning (H : Multigraph W E) (hH : Good H) (o : Option (Finset E)) :
    H.IsSpanningTree (repO H hH o) := repT_spanning H hH _

lemma repO_some (H : Multigraph W E) (hH : Good H) (T : Finset E) :
    repO H hH (some T) = repT H hH T := rfl

lemma measurable_repO (H : Multigraph W E) (hH : Good H) : Measurable (repO H hH) :=
  Measurable.of_discrete

/-- The tree law of a machine law: its repaired image. -/
def treeLawOf (H : Multigraph W E) (hH : Good H) (μ : Measure (Option (Finset E)))
    (hμ : IsProbabilityMeasure μ) : TreeLaw H where
  μ := μ.map (repO H hH)
  isProb := (Measure.isProbabilityMeasure_map_iff (measurable_repO H hH).aemeasurable).2
    inferInstance
  spanning := (ae_map_iff (measurable_repO H hH).aemeasurable
    MeasurableSpace.measurableSet_top).2 (Filter.Eventually.of_forall fun o => repO_spanning H hH o)

lemma guarantee_zero (H : Multigraph W E) (L : TreeLaw H) : HasCommonGuarantee H L 0 :=
  ⟨fun _ _ => measureReal_nonneg, fun _ _ => measureReal_nonneg, fun _ _ => measureReal_nonneg⟩

/-- A machine family: a law on `Option (Finset E)` for every good graph. -/
abbrev MachFam (E : Type) [Fintype E] [DecidableEq E] :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E), Good H → Measure (Option (Finset E))

/-- **The family of a machine family**: repaired laws, guarantee `0`. -/
def famOf (mach : MachFam E)
    (hp : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H),
      IsProbabilityMeasure (mach W H hH)) : Family E 0 := fun W _ _ H hH =>
  ⟨treeLawOf H hH (mach W H hH) (hp W H hH), guarantee_zero H _⟩

lemma famOf_mu (mach : MachFam E)
    (hp : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H),
      IsProbabilityMeasure (mach W H hH)) (H : Multigraph W E) (hH : Good H) :
    (famOf mach hp W H hH).1.μ = (mach W H hH).map (repO H hH) := rfl

/-- **Identification (2).** If the machine's output map `trO` has the law `mach G hG`, the repaired
tree map has the family's law. -/
theorem coins_map_repO (mach : MachFam E)
    (hp : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H),
      IsProbabilityMeasure (mach W H hH)) {V : Type} [Fintype V] [DecidableEq V]
    (G : Multigraph V E) (hG : Good G) {trO : (ℕ → Bool) → Option (Finset E)}
    (htr : Measurable trO) (hlaw : coins.map trO = mach V G hG) :
    coins.map (repO G hG ∘ trO) = (famOf mach hp V G hG).1.μ := by
  rw [← Measure.map_map (measurable_repO G hG) htr, hlaw]
  rfl

/-- On a one-vertex graph every tree law is the point mass at `∅`. -/
theorem treeLaw_card_one (H : Multigraph W E) (L : TreeLaw H) (h : Fintype.card W = 1) :
    L.μ = Measure.dirac ∅ := by
  have := L.isProb
  have hae : (fun T => T) =ᵐ[L.μ] fun _ => (∅ : Finset E) := L.spanning.mono fun T hT => by
    show T = ∅
    have h2 := hT.2.2
    rw [h] at h2
    exact Finset.card_eq_zero.1 (by omega)
  calc L.μ = L.μ.map id := Measure.map_id.symm
    _ = L.μ.map (fun _ => (∅ : Finset E)) := Measure.map_congr hae
    _ = Measure.dirac ∅ := by rw [Measure.map_const, measure_univ, one_smul]

/-- A tree law is unchanged by the repair. -/
lemma treeLaw_map_repT (H : Multigraph W E) (hH : Good H) (L : TreeLaw H) :
    L.μ.map (repT H hH) = L.μ := by
  have hae : repT H hH =ᵐ[L.μ] id := L.spanning.mono fun T hT => repT_of_spanning hH hT
  rw [Measure.map_congr hae, Measure.map_id]

end Repair

/-! ### The machine side: exact law of copy; inner; lift -/

section Rest

variable {w : ℕ} {p : Program} {E : Type} [Fintype E] [DecidableEq E]

/-- **The law of `copy; inner; lift`** (deterministic copy and lift): the inner law, lifted. -/
theorem rest_law {copy inner lift : Stmt} {st1 st2 : State} {c2 : ℕ}
    (hcopy : ∀ ω, runS w p copy st1 ω = some (.normal, st2, c2)) (dec decI : State → Finset E)
    (F : Finset E)
    (hlift : ∀ ω' st3 c3, runS w p inner st2 ω' = some (.normal, st3, c3) →
      ∃ st4 c4, (∀ ω'', runS w p lift st3 ω'' = some (.normal, st4, c4)) ∧
        dec st4 = F ∪ decI st3) :
    coins.map (outMap w p (.seq copy (.seq inner lift)) st1 dec) =
      (coins.map (outMap w p inner st2 decI)).map (Option.map (F ∪ ·)) := by
  rw [outMap_seq_det hcopy, seq_law inner lift st2 dec decI
    (fun y => Measure.dirac (some (F ∪ y))) ?_]
  · rw [← Measure.bind_dirac_eq_map _ (Measurable.of_discrete (f := Option.map (F ∪ ·)))]
    congr 1
    funext o
    cases o <;> rfl
  · intro ω' st3 c3 h
    obtain ⟨st4, c4, hl, hd⟩ := hlift ω' st3 c3 h
    rw [law_det hl, hd]

end Rest

/-! ### One level, on one instance -/

section Inst

variable {w : ℕ} {p : Program} {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {W : Type} [Fintype W] [DecidableEq W]

/-- **One machine level against the reference.** The machine runs `level; copy; inner; lift`.
The level's decoded (index, forest) law is `εL`-close to `levF`; on every state the level reaches,
the copy is deterministic, the inner call has law `Mi x` (`x` the level's output), and the lift
is deterministic with output `x.2 ∪ (inner output)`. The reference kernel's quotient law is the
image of `Mi x` under `rq x`, and the lifted machine output agrees with the lifted reference
output off `Bx x`, of `Mi x`-mass `≤ η`. Then the machine output law is `(εL + η)`-close to `levF`
bound with the lifted reference kernel. -/
theorem step_close_inst {q : ℝ} (H : Multigraph W E) (K : ForestKernel H q)
    (level copy inner lift : Stmt) (st : State) (dec : State → Finset E)
    (absL : State → ℕ × Finset E) (decI : ℕ × Finset E → State → Finset E)
    (levF : Measure (Option (ℕ × Finset E))) (Mi : ℕ × Finset E → Measure (Option (Finset E)))
    (rq : ℕ × Finset E → Option (Finset E) → Finset E) (Bx : ℕ × Finset E → Set (Option (Finset E)))
    {εL η : ℝ≥0∞}
    (hlev : Close (coins.map (outMap w p level st absL)) levF εL)
    (hrun : ∀ ω st1 c, runS w p level st ω = some (.normal, st1, c) →
      ∃ st2 c2, (∀ ω', runS w p copy st1 ω' = some (.normal, st2, c2)) ∧
        coins.map (outMap w p inner st2 (decI (absL st1))) = Mi (absL st1) ∧
        ∀ ω' st3 c3, runS w p inner st2 ω' = some (.normal, st3, c3) →
          ∃ st4 c4, (∀ ω'', runS w p lift st3 ω'' = some (.normal, st4, c4)) ∧
            dec st4 = (absL st1).2 ∪ decI (absL st1) st3)
    (hK : ∀ x, (K.law x.2).μ = (Mi x).map (rq x))
    (hagree : ∀ x o, o ∉ Bx x → Option.map (x.2 ∪ ·) o = some (x.2 ∪ rq x o))
    (hbad : ∀ x, Mi x (Bx x) ≤ η) :
    Close (coins.map (outMap w p (.seq level (.seq copy (.seq inner lift))) st dec))
      (levF.bind fun o => o.elim (Measure.dirac none)
        (fun x => (K.law x.2).μ.map (fun T => some (x.2 ∪ T)))) (εL + η) := by
  have hκp : ∀ x : ℕ × Finset E,
      IsProbabilityMeasure ((K.law x.2).μ.map (fun T => some (x.2 ∪ T))) := fun x => by
    have := (K.law x.2).isProb
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  refine seq_close level (.seq copy (.seq inner lift)) st dec absL levF _ hκp hlev ?_
  intro ω st1 c hl
  obtain ⟨st2, c2, hcopy, hlaw, hlift⟩ := hrun ω st1 c hl
  set x := absL st1
  rw [rest_law hcopy dec (decI x) x.2 hlift, hlaw, hK x,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact (close_map_of_agree (Mi x) Measurable.of_discrete Measurable.of_discrete
    MeasurableSpace.measurableSet_top (hagree x)).mono (hbad x)

end Inst

/-! ### The machine family's level against `stepRef` -/

section Family

variable {w : ℕ} {p : Program} {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable (σ : E ≃ E) (lst : Finset E → List E) (ids : List E)

/-- The probability hypothesis of a depth-indexed machine family. -/
def MachProb (mach : ℕ → MachFam E) : Prop :=
  ∀ r (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H),
    IsProbabilityMeasure (mach r W H hH)

/-- The machine family at depth `r`. -/
def famM (mach : ℕ → MachFam E) (hp : MachProb mach) (r : ℕ) : Family E 0 :=
  famOf (mach r) (fun W _ _ H hH => hp r W H hH)

/-- **The data of one machine level on one instance** `H` (depth `r + 1`): the four stages, the
start state, the decoders, the faithful level law `levF`; the depth-`(r+1)` machine law is the law
of `level; copy; inner; lift`; the level is `εL`-close to `levF`; the copy is deterministic and
produces a state from which `inner` has the machine family's depth-`r` law on the quotient of `H`
by the selected forest — **the quotient `kernelOf` uses** — and the lift is deterministic, adding
the selected forest; the faithful step on the family `famM mach r` is `levF` bound with the lifted
inner kernel `kernelOf (famM mach r)`. -/
structure LevelInst (mach : ℕ → MachFam E) (hp : MachProb mach) (s r : ℕ) (v : ℕ → ℕ)
    {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H) (εL : ℝ≥0∞) where
  level : Stmt
  copy : Stmt
  inner : Stmt
  lift : Stmt
  st : State
  dec : State → Finset E
  absL : State → ℕ × Finset E
  decI : ℕ × Finset E → State → Finset E
  levF : Measure (Option (ℕ × Finset E))
  law_eq : mach (r + 1) W H hH =
    coins.map (outMap w p (.seq level (.seq copy (.seq inner lift))) st dec)
  level_close : Close (coins.map (outMap w p level st absL)) levF εL
  run : ∀ ω st1 c, runS w p level st ω = some (.normal, st1, c) →
    ∃ st2 c2, (∀ ω', runS w p copy st1 ω' = some (.normal, st2, c2)) ∧
      coins.map (outMap w p inner st2 (decI (absL st1))) =
        mach r _ (H.quotient (Quotient.mk (jSetoid H (absL st1).2)))
          (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩)) ∧
      ∀ ω' st3 c3, runS w p inner st2 ω' = some (.normal, st3, c3) →
        ∃ st4 c4, (∀ ω'', runS w p lift st3 ω'' = some (.normal, st4, c4)) ∧
          dec st4 = (absL st1).2 ∪ decI (absL st1) st3
  decomp : (rawStepMST σ lst ids s r v (famM mach hp r) H hH).μ =
    levF.bind fun o => o.elim (Measure.dirac ∅)
      (fun x => ((kernelOf (famM mach hp r) hH).law x.2).μ.map (x.2 ∪ ·))

/-- The mass of the machine outputs that are not spanning trees of `H` (failure included). -/
def badSet {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) : Set (Option (Finset E)) :=
  {o | ¬ ∃ T, o = some T ∧ H.IsSpanningTree T}

/-- **One machine level is close to `stepRef` of the machine's own depth-`r` family** (one
instance, `λ > 0`). -/
theorem stepRef_close_inst (mach : ℕ → MachFam E) (hp : MachProb mach) (s r : ℕ) (v : ℕ → ℕ)
    {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut)
    {εL η : ℝ≥0∞} (I : LevelInst (w := w) (p := p) σ lst ids mach hp s r v H hH εL)
    (hbad : ∀ (W' : Type) [Fintype W'] [DecidableEq W'] (H' : Multigraph W' E) (hH' : Good H'),
      mach r W' H' hH' (badSet H') ≤ η) :
    Close (famM mach hp (r + 1) W H hH).1.μ (stepRef σ lst ids s r v (famM mach hp r) H hH)
      (εL + η) := by
  set K := kernelOf (famM mach hp r) hH with hKdef
  -- the quotient instance of a level output
  have hcl := step_close_inst (w := w) (p := p) H K I.level I.copy I.inner I.lift I.st I.dec
    I.absL I.decI I.levF
    (fun x => mach r _ (H.quotient (Quotient.mk (jSetoid H x.2)))
      (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩)))
    (fun x => repO (H.quotient (Quotient.mk (jSetoid H x.2)))
      (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩)))
    (fun x => badSet (H.quotient (Quotient.mk (jSetoid H x.2))))
    I.level_close I.run (fun x => rfl)
    (fun x o ho => by
      simp only [badSet, Set.mem_ofPred_eq, not_not] at ho
      obtain ⟨T, rfl, hT⟩ := ho
      simp only [Option.map_some, repO_some, repT_of_spanning _ hT])
    (fun x => hbad _ _ _)
  have hmap := hcl.map (measurable_repO H hH)
  rw [← I.law_eq] at hmap
  unfold stepRef
  rw [dite_eq_left hlam]
  show Close ((mach (r + 1) W H hH).map (repO H hH)) _ _
  convert hmap using 1
  -- the reference side: repairing the faithful step changes nothing
  rw [← treeLaw_map_repT H hH (rawStepMST σ lst ids s r v (famM mach hp r) H hH), I.decomp,
    map_bind _ Measurable.of_discrete measurable_from_top Measurable.of_discrete,
    map_bind _ Measurable.of_discrete (measurable_repO H hH) Measurable.of_discrete]
  congr 1
  funext o
  cases o with
  | none =>
    simp only [Option.elim_none]
    rw [Measure.map_dirac' measurable_from_top, Measure.map_dirac' (measurable_repO H hH)]
    rfl
  | some x =>
    simp only [Option.elim_some]
    rw [Measure.map_map measurable_from_top measurable_from_top,
      Measure.map_map (measurable_repO H hH) measurable_from_top]
    rfl

/-- **The hypothesis `hstep` of the tower theorems** for the machine family `famM mach`, with
`δ r = εL r + η r`: every machine level (on graphs with `λ > 0`) carries its `LevelInst` data, and
the depth-`r` machine law puts mass `≤ η r` on non-spanning outputs (failure included). On
one-vertex graphs both sides are the point mass at `∅`. -/
theorem hstep_machine (mach : ℕ → MachFam E) (hp : MachProb mach) (s : ℕ) (v : ℕ → ℕ)
    {εL η : ℕ → ℝ≥0∞}
    (hinst : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), 0 < H.minCut →
        Nonempty (LevelInst (w := w) (p := p) σ lst ids mach hp s r v H hH (εL r)))
    (hbad : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), mach r W H hH (badSet H) ≤ η r) :
    ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H),
      Close (famM mach hp (r + 1) W H hH).1.μ (stepRef σ lst ids s r v (famM mach hp r) H hH)
        (εL r + η r) := by
  intro r hr W _ _ H hH
  by_cases hlam : 0 < H.minCut
  · obtain ⟨I⟩ := hinst r hr W H hH hlam
    exact stepRef_close_inst σ lst ids mach hp s r v H hH hlam I (hbad r hr)
  · have h1 := card_one_of_good hH hlam
    unfold stepRef
    rw [dite_eq_right hlam, treeLaw_card_one H _ h1]
    exact (close_refl _).mono (by simp)

/-- **`hclose` for the repaired machine output.** With the base closeness `h0` and the per-level
data, the repaired depth-`s` machine tree map is within `ε₀ + Σ_{l<s} (εL l + η l)` of the
faithful main law over the base family `B0`. -/
theorem hclose_machine {lst : Finset E → List E} (hlst : ∀ s a, a ∈ lst s ↔ a ∈ s)
    (B0 : Family E (targetProb 0)) (mach : ℕ → MachFam E) (hp : MachProb mach) (s : ℕ)
    (v : ℕ → ℕ) {ε₀ : ℝ≥0∞} {εL η : ℕ → ℝ≥0∞} (h0 : FamClose (famM mach hp 0) B0 ε₀)
    (hinst : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), 0 < H.minCut →
        Nonempty (LevelInst (w := w) (p := p) σ lst ids mach hp s r v H hH (εL r)))
    (hbad : ∀ r < s, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E)
      (hH : Good H), mach r W H hH (badSet H) ≤ η r)
    {V : Type} [Fintype V] [DecidableEq V] (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) (hG : Good G) {trO : (ℕ → Bool) → Option (Finset E)}
    (htr : Measurable trO) (hlaw : coins.map trO = mach s V G hG) :
    Close (coins.map (repO G hG ∘ trO)) (mainLawB σ hlst ids B0 s v G hpos hlam).μ
      (ε₀ + ∑ l ∈ Finset.range s, (εL l + η l)) := by
  rw [coins_map_repO (mach s) (fun W _ _ H hH => hp s W H hH) G hG htr hlaw]
  exact close_mainLawB σ ids hlst B0 s v (famM mach hp) h0
    (hstep_machine (w := w) (p := p) σ lst ids mach hp s v hinst hbad) G hpos hlam hG

end Family

end

end ExactMinCut.Section10.DepthStep

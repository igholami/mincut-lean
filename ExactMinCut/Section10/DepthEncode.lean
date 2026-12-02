import Mathlib
import ExactMinCut.Section10.DepthStep

/-!
# The machine family on arbitrary vertex types, and the kernel matching

Paper reference: §10.1 (the recursive call runs on the contracted graph, whose vertices are the
components of the selected forest).

The machine runs on graphs `Multigraph (Fin n) E`. The tower theorems need a family on every vertex
type `W`, and the inner call of `TowerMST.stepRef` / `kernelOf` is the family on the quotient type
`Quotient (jSetoid H F)`. This file
* defines the family `machOf M` of a machine law `M` on `Fin`-graphs through the encoding
  `Fintype.equivFin W` (`machOf`, `machOf_prob`);
* **`machOf_eq_of_equiv`**: if `M` is invariant under vertex relabelling (`RelabInv`), the family on
  `W` is `M` on the graph relabelled by **any** bijection `W ≃ Fin n`, not only the chosen one;
* `equivOfFib`, **`machOf_quotient`**: if the machine stores the contracted graph as
  `H.quotient κ` for a labelling `κ : W → Fin n` of the components of `F` (surjective, fibres the
  `F`-components), then the family on `kernelOf`'s quotient is `M n (H.quotient κ)`;
* **`inner_law_eq`**: the kernel-matching field of `StepDecomp.LevelRun.run` / `LevelInst.run` from
  the inner call's law on the stored graph.
-/

namespace ExactMinCut.Section10.DepthEncode

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section10 ExactMinCut.Section10.DepthStep
open scoped ENNReal

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]

/-- A machine law on graphs with vertex set `Fin n`. -/
abbrev MachFin (E : Type) [Fintype E] [DecidableEq E] :=
  ∀ n : ℕ, Multigraph (Fin n) E → Measure (Option (Finset E))

/-- **Invariance under vertex relabelling.** -/
def RelabInv (M : MachFin E) : Prop :=
  ∀ (n n' : ℕ) (π : Fin n ≃ Fin n') (G : Multigraph (Fin n) E), M n' (G.quotient π) = M n G

/-- **The machine family** on every vertex type, through the encoding `Fintype.equivFin`. -/
def machOf (M : MachFin E) : MachFam E := fun W _ _ H _ =>
  M (Fintype.card W) (H.quotient (Fintype.equivFin W))

lemma machOf_prob (M : MachFin E) (hM : ∀ n G, IsProbabilityMeasure (M n G))
    (W : Type) [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H) :
    IsProbabilityMeasure (machOf M W H hH) := hM _ _

lemma quotient_quotient {V W U : Type*} (G : Multigraph V E) (f : V → W) (g : W → U) :
    (G.quotient f).quotient g = G.quotient (g ∘ f) := rfl

/-- **The family does not depend on the encoding.** -/
theorem machOf_eq_of_equiv {M : MachFin E} (hM : RelabInv M) {W : Type} [Fintype W]
    [DecidableEq W] (H : Multigraph W E) (hH : Good H) {n : ℕ} (e : W ≃ Fin n) :
    machOf M W H hH = M n (H.quotient e) := by
  have h := hM _ _ ((Fintype.equivFin W).symm.trans e) (H.quotient (Fintype.equivFin W))
  rw [quotient_quotient] at h
  have hc : (⇑((Fintype.equivFin W).symm.trans e) ∘ ⇑(Fintype.equivFin W)) = ⇑e := by
    funext x; simp
  rw [hc] at h
  exact h.symm

/-- The bijection between the components of `F` and the labels of a component labelling `κ`. -/
def equivOfFib {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (F : Finset E) {n : ℕ}
    (κ : W → Fin n) (hsurj : Function.Surjective κ) (hfib : ∀ u v, κ u = κ v ↔ H.Joined F u v) :
    Quotient (jSetoid H F) ≃ Fin n :=
  Equiv.ofBijective (Quotient.lift κ fun a b hab => (hfib a b).2 hab)
    ⟨fun x y hxy => by
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound ((hfib _ _).1 hxy),
     fun k => by
      obtain ⟨u, hu⟩ := hsurj k
      exact ⟨Quotient.mk _ u, hu⟩⟩

/-- **The family on `kernelOf`'s quotient is the machine law on the stored contracted graph.** -/
theorem machOf_quotient {M : MachFin E} (hM : RelabInv M) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (F : Finset E) (hQ : Good (H.quotient (Quotient.mk (jSetoid H F))))
    {n : ℕ} (κ : W → Fin n) (hsurj : Function.Surjective κ)
    (hfib : ∀ u v, κ u = κ v ↔ H.Joined F u v) :
    machOf M _ (H.quotient (Quotient.mk (jSetoid H F))) hQ = M n (H.quotient κ) := by
  rw [machOf_eq_of_equiv hM _ hQ (equivOfFib H F κ hsurj hfib), quotient_quotient]
  rfl

/-- **The kernel matching of `LevelRun.run`.** If the inner call (from the copied state) has the law
of the machine on the stored contracted graph `H.quotient κ`, it has the family's law on
`kernelOf`'s quotient by the selected forest. -/
theorem inner_law_eq {M : MachFin E} (hM : RelabInv M) {W : Type} [Fintype W] [DecidableEq W]
    {H : Multigraph W E} (hH : Good H) (F : Finset E) {n : ℕ} (κ : W → Fin n)
    (hsurj : Function.Surjective κ) (hfib : ∀ u v, κ u = κ v ↔ H.Joined F u v)
    {μ : Measure (Option (Finset E))} (hμ : μ = M n (H.quotient κ)) :
    μ = machOf M _ (H.quotient (Quotient.mk (jSetoid H F)))
      (good_quotient hH (fun q => Quotient.inductionOn q fun a => ⟨a, rfl⟩)) := by
  rw [hμ, machOf_quotient hM H F _ κ hsurj hfib]

end

end ExactMinCut.Section10.DepthEncode

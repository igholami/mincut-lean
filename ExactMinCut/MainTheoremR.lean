import Mathlib
import ExactMinCut.MainTheorem
import ExactMinCut.Section10.Theorem_10_1_Random

/-!
# Main correctness theorem with a literal base law and random initial trees

Paper reference: §1, Theorems 1.1 and 1.2 (probabilistic part); §6 (base distribution); §8.2
(initial trees drawn from the predecessor distribution); §10.

`MainTheorem.lean` states `main_correctness` for `lawAt tp`, which has two modelling caveats:
* a deterministic initial-tree selector `tp` (removed in `Theorem_10_1_Random.lean`, `lawAtR`);
* a depth-0 law picked by `choose` among laws with Section 6's guarantee (`baseFam`).

This file removes both.

**The literal base law.** `litLaw` is *literally* the law of Section 6's composed procedure
`Section06.full` (scale tests, forest process, uniform prefix index, proportional representatives),
pushed forward through the returned tree and repaired on non-spanning outputs (`repairLaw`: keep
the returned set when it is a spanning tree, else output a fixed spanning tree `T₀`).
`litLaw_guarantee` proves the common guarantee `1/200` for **every** spanning fallback `T₀`.

`baseLitPos H` instantiates it on a good graph with `λ > 0`: loops deleted (`loopDel`), the pair
graph `aggG`, explicit parameters
* `L = max 32000 ⌈2·5120000·log(2·5120000(n−1)·4000)⌉`,
* `L_s = 20·log(8000(T+1)n⁴)` with `T = scaleT`,
* the approximation `a = sampMin` (exact sampled minimum, within Matula's guarantee),
then relabelled back to `H` (`Relabel.law`). No law is chosen. The only uses of `choose` are the
algorithm's own arbitrary choices: an MA ordering, a maximum spanning tree and its least edge
(`base_distribution_choices`), and the spanning fallback tree `T₀` of the repair (any spanning tree
works; it is used only on the probability-`≤ 1/2000` event that the output is not spanning).

* `litLaw`, `litLaw_guarantee`: the literal Section 6 law and its guarantee.
* `baseLitPos`, `baseFamLit`: the literal base family on good graphs (one vertex: point law).
* `baseFamLit_pos`: on a good graph with `λ > 0` the base family is `baseLitPos`, whose law is
  by definition the relabelled `litLaw` for the explicit parameters (the definition is transparent:
  no law is chosen).
* `lawAtLit`: the recursion of `lawAtR` (initial trees drawn from the predecessor law) started at
  `baseFamLit`; `theorem_10_1_lit`: common guarantee `targetProb s`.
* `main_correctness_R`, `main_correctness_R_depth`: `main_correctness` for `lawAtLit`, with no
  selector parameter.

Still not covered (unchanged from `MainTheorem.lean`): running times; a machine-level program for
the recursion; the recursion's work cap (abort as a number `≤ 1/6`); the `λ = 0` case.
-/

namespace ExactMinCut

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08 ExactMinCut.Section09
  ExactMinCut.Section10 ExactMinCut.Probability
open scoped ENNReal

noncomputable section

/-! ## Any tree law witnesses a spanning tree -/

lemma TreeLaw.exists_spanning {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {H : Multigraph V E} (L : TreeLaw H) : ∃ T, H.IsSpanningTree T := by
  by_contra h
  push Not at h
  have hs := L.spanning
  have hP := L.isProb
  rw [ae_iff] at hs
  have hu : {T : Finset E | ¬H.IsSpanningTree T} = Set.univ :=
    Set.eq_univ_of_forall fun T => h T
  rw [hu, measure_univ] at hs
  exact one_ne_zero hs

/-! ## The literal Section 6 law -/

section Lit

variable {V E O : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
  [Fintype O]

open Section06

/-- **The literal base law**: the law of the returned tree of Section 6's composed procedure
`full`, repaired on non-spanning outputs by the fallback spanning tree `T₀`. -/
def litLaw (G : Multigraph V E) (L : ℕ) {ord : V → ℕ}
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card V) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair) {w Ls : ℝ} (hw : 0 < w) (T : ℕ)
    (a : ℕ → (E × Fin (nDraw Ls) → Draw E) → ℝ) (T₀ : Finset O)
    (hT₀ : (origGraph G pair c hc).IsSpanningTree T₀) : TreeLaw (origGraph G pair c hc) :=
  repairLaw (origGraph G pair c hc)
    (full G L hinj hloop hsimple hV (testPMF G ord w Ls T)
      (Ubs (testOut (T := T) a) w T) (Ubs_pos (testOut (T := T) a) hw T) hc hsurj).toMeasure
    (fun ω : Outcome (TestΩ E Ls T) E O => tree ω) T₀ hT₀ (outcome_measurable _)

/-- Non-spanning outputs of Section 6's procedure have probability at most `1/2000`. -/
lemma base_not_spanning_le (G : Multigraph V E) (L : ℕ) {ord : V → ℕ}
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card V) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair)
    (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (_hcap : ∀ e, G.cap e = pcap pair c e)
    {w Ls : ℝ} (hw : 0 < w) {T : ℕ} (hT : 0 < T) (hwl : w ≤ G.minCut)
    (hTl : 16 * G.minCut ≤ 2 ^ T * w)
    (hLs : 20 * Real.log (8000 * (T + 1) * (Fintype.card V : ℝ) ^ 4) ≤ Ls)
    (a : ℕ → (E × Fin (nDraw Ls) → Draw E) → ℝ)
    (hlo : ∀ i ω, sampMin G ord hV (2 ^ i * w) Ls ω ≤ a i ω)
    (hhi : ∀ i ω, a i ω ≤ 3 * sampMin G ord hV (2 ^ i * w) Ls ω)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / (1 / 4000)) ≤ L) :
    (full G L hinj hloop hsimple hV (testPMF G ord w Ls T)
      (Ubs (testOut (T := T) a) w T) (Ubs_pos (testOut (T := T) a) hw T) hc hsurj).toMeasure.real
      {ω : Outcome (TestΩ E Ls T) E O | ¬(origGraph G pair c hc).IsSpanningTree (tree ω)} ≤
      1 / 2000 := by
  set P := full G L hinj hloop hsimple hV (testPMF G ord w Ls T)
    (Ubs (testOut (T := T) a) w T) (Ubs_pos (testOut (T := T) a) hw T) hc hsurj with hPdef
  set μ := P.toMeasure with hμdef
  set H := origGraph G pair c hc with hHdef
  have hn : (1 : ℝ) ≤ Fintype.card V := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
    linarith
  have hLs0 := (Ls_facts hn hLs).1
  have hsum := sum_testBound_le G ord (lam := G.minCut) (w := w) hLs hn
  have hδ1 := scale_bad_le (μS := testPMF G ord w Ls T) (testOut (T := T) a) hT hwl hTl
    (testBound G ord G.minCut w Ls) (testBound_nonneg G ord G.minCut w Ls)
    (fun i hi => testErr_le hV (hinj := hinj) hloop hsimple hMA hlam hw hLs0 a hlo hhi i hi)
  have hbad := full_bad (hinj := hinj) (hloop := hloop) (hsimple := hsimple) (hV := hV)
    (hpos := Ubs_pos (testOut (T := T) a) hw T) (hc := hc) (hsurj := hsurj) hMA hlam hL
    (sum_nonneg fun i _ => testBound_nonneg G ord G.minCut w Ls i)
    (by norm_num : (0 : ℝ) < 1 / 4000) hδ1 hLc
  have hEvc : μ.real (Ev G L (Ubs (testOut (T := T) a) w T))ᶜ ≤ 1 / 2000 := by
    have := hbad; rw [← hμdef] at this; linarith
  have hz := full_not_spanning_zero (G := G) (L := L) (hinj := hinj) (hloop := hloop)
    (hsimple := hsimple) (hV := hV) (μS := testPMF G ord w Ls T)
    (Uof := Ubs (testOut (T := T) a) w T)
    (hpos := Ubs_pos (testOut (T := T) a) hw T) (hc := hc) (hsurj := hsurj) hlam hL
  have hsub : {ω : Outcome (TestΩ E Ls T) E O | ¬H.IsSpanningTree (tree ω)} ⊆
      (Ev G L (Ubs (testOut (T := T) a) w T))ᶜ ∪
      {ω : Outcome (TestΩ E Ls T) E O | ω ∈ Ev G L (Ubs (testOut (T := T) a) w T) ∧
        ¬H.IsSpanningTree (tree ω)} := by
    intro ω hω
    by_cases h : ω ∈ Ev G L (Ubs (testOut (T := T) a) w T)
    · exact Or.inr ⟨h, hω⟩
    · exact Or.inl h
  have h0 : μ.real {ω : Outcome (TestΩ E Ls T) E O | ω ∈ Ev G L (Ubs (testOut (T := T) a) w T) ∧
      ¬H.IsSpanningTree (tree ω)} = 0 := by
    rw [measureReal_def, hμdef, hz, ENNReal.toReal_zero]
  have := (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  linarith

/-- **The literal base law has common guarantee `1/200`**, for every spanning fallback tree. -/
theorem litLaw_guarantee (G : Multigraph V E) (L : ℕ) {ord : V → ℕ}
    (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G)
    (hV : 1 < Fintype.card V) {pair : O → E} {c : O → ℝ} (hc : ∀ a, 0 < c a)
    (hsurj : Function.Surjective pair)
    (hMA : MAOrder G ord) (hlam : 0 < G.minCut) (hL : 32000 ≤ L)
    (hcap : ∀ e, G.cap e = pcap pair c e)
    {w Ls : ℝ} (hw : 0 < w) {T : ℕ} (hT : 0 < T) (hwl : w ≤ G.minCut)
    (hTl : 16 * G.minCut ≤ 2 ^ T * w)
    (hLs : 20 * Real.log (8000 * (T + 1) * (Fintype.card V : ℝ) ^ 4) ≤ Ls)
    (a : ℕ → (E × Fin (nDraw Ls) → Draw E) → ℝ)
    (hlo : ∀ i ω, sampMin G ord hV (2 ^ i * w) Ls ω ≤ a i ω)
    (hhi : ∀ i ω, a i ω ≤ 3 * sampMin G ord hV (2 ^ i * w) Ls ω)
    (hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card V : ℝ) - 1) / (1 / 4000)) ≤ L)
    (T₀ : Finset O) (hT₀ : (origGraph G pair c hc).IsSpanningTree T₀) :
    HasCommonGuarantee _ (litLaw G L hinj hloop hsimple hV hc hsurj hw T a T₀ hT₀) (1 / 200) := by
  set P := full G L hinj hloop hsimple hV (testPMF G ord w Ls T)
    (Ubs (testOut (T := T) a) w T) (Ubs_pos (testOut (T := T) a) hw T) hc hsurj with hPdef
  set μ := P.toMeasure with hμdef
  set H := origGraph G pair c hc with hHdef
  have hn : (1 : ℝ) ≤ Fintype.card V := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
    linarith
  have hmeas : Measurable (repairF H T₀ (fun ω : Outcome (TestΩ E Ls T) E O => tree ω)) :=
    outcome_measurable _
  have hmin : H.minCut = G.minCut := origGraph_minCut G hc hcap
  show HasCommonGuarantee H
    (repairLaw H μ (fun ω : Outcome (TestΩ E Ls T) E O => tree ω) T₀ hT₀ hmeas) (1 / 200)
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    have hcB : ∑ x ∈ B, c x ≤ 49 / 100 * G.minCut := by rw [← hmin]; exact hB
    have hcor := (base_distribution_cor_6_2' G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap
      hw hT hwl hTl hLs a hlo hhi hLc B ∅ ∅ hcB (by simp; positivity) (by simp; positivity)).1
    have hlow := repair_lower H μ (fun ω : Outcome (TestΩ E Ls T) E O => tree ω) T₀ hT₀ hmeas
      (fun T => Disjoint T B)
    have heq : {ω : Outcome (TestΩ E Ls T) E O | Disjoint (tree ω) B} =
        {ω : Outcome (TestΩ E Ls T) E O | (tree ω ∩ B).card ≤ 0} := by
      ext ω
      simp [Finset.disjoint_iff_inter_eq_empty]
    rw [heq] at hlow
    have : μ.real {ω : Outcome (TestΩ E Ls T) E O | (tree ω ∩ B).card ≤ 0} ≥ 97 / 10000 := hcor
    have hns := base_not_spanning_le G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap hw hT hwl
      hTl hLs a hlo hhi hLc
    linarith
  · intro B hB
    have hcB : ∑ x ∈ B, c x ≤ 37 / 50 * G.minCut := by rw [← hmin]; exact hB
    have hcor := (base_distribution_cor_6_2' G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap
      hw hT hwl hTl hLs a hlo hhi hLc ∅ B ∅ (by simp; positivity) hcB (by simp; positivity)).2.1
    have hlow := repair_lower H μ (fun ω : Outcome (TestΩ E Ls T) E O => tree ω) T₀ hT₀ hmeas
      (fun T => (T ∩ B).card ≤ 1)
    have : μ.real {ω : Outcome (TestΩ E Ls T) E O | (tree ω ∩ B).card ≤ 1} ≥ 2521 / 10000 := hcor
    have hns := base_not_spanning_le G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap hw hT hwl
      hTl hLs a hlo hhi hLc
    linarith
  · intro S hS
    have hcB : ∑ x ∈ H.boundary S, c x ≤ G.minCut := by
      have h1 : ∑ x ∈ H.boundary S, c x = H.cutCap S := rfl
      rw [h1, hS.2, hmin]
    have hcor := (base_distribution_cor_6_2' G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap
      hw hT hwl hTl hLs a hlo hhi hLc ∅ ∅ (H.boundary S) (by simp; positivity)
      (by simp; positivity) hcB).2.2
    have hlow := repair_lower H μ (fun ω : Outcome (TestΩ E Ls T) E O => tree ω) T₀ hT₀ hmeas
      (fun T => (T ∩ H.boundary S).card ≤ 2)
    have : μ.real {ω : Outcome (TestΩ E Ls T) E O | (tree ω ∩ H.boundary S).card ≤ 2} >
        326 / 1000 := hcor
    have hns := base_not_spanning_le G L hinj hloop hsimple hV hc hsurj hMA hlam hL hcap hw hT hwl
      hTl hLs a hlo hhi hLc
    linarith

end Lit

/-! ## The literal base family on good graphs -/

section BaseLit

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The forest-process length `L` used at the base level, for `n` vertices. -/
def baseLnum (n : ℕ) : ℕ :=
  max 32000 ⌈2 * 5120000 * Real.log (2 * 5120000 * ((n : ℝ) - 1) / (1 / 4000))⌉₊

/-- The scale-test sample size `L_s` used at the base level. -/
def baseLs {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) : ℝ :=
  20 * Real.log (8000 * ((Section06.scaleT (loopDel H) : ℕ) + 1) * (Fintype.card W : ℝ) ^ 4)

/-- **The literal base law on a good graph with `λ > 0`**: Section 6's procedure run on the
loop-deleted pair graph with the explicit parameters `baseLnum`, `baseLs`, `a = sampMin`, its
returned tree repaired (`litLaw`) and relabelled back to `H`. The only choices are the algorithm's
own (MA ordering, maximum spanning tree and its least edge) and the spanning fallback tree of the
repair. -/
def baseLitPos {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (H : Multigraph W E)
    (hpos : ∀ e, 0 < H.cap e) (hlam : 0 < H.minCut) :
    {L : TreeLaw H // HasCommonGuarantee H L (targetProb 0)} := by
  have h0 : targetProb 0 = 1 / 200 := by simp [targetProb]
  have hV := one_lt_card_of_minCut_pos hlam
  let Go := loopDel H
  have hloop : ∀ a, (Go.ends a).1 ≠ (Go.ends a).2 := fun a => a.2
  have hposo : ∀ a, 0 < Go.cap a := fun a => hpos a.1
  have hR0 : Relabel H Go (Function.Embedding.subtype _) :=
    ⟨fun _ => Or.inl rfl, fun _ => rfl, fun a ha => by
      by_contra h; exact ha ⟨a, h⟩ rfl⟩
  have hlamo : 0 < Go.minCut := by rw [← hR0.minCut]; exact hlam
  have hch := Section06.base_distribution_choices Go hloop hV hlamo
  -- the algorithm's own choices
  let ord := hch.1.choose
  have hinj : Function.Injective ord := hch.1.choose_spec.1
  have hMA := hch.1.choose_spec.2
  let Tm := hch.2.choose
  have hTm := hch.2.choose_spec.1
  let f := hch.2.choose_spec.2.choose
  have hf : f ∈ Tm := hch.2.choose_spec.2.choose_spec.1
  have hmin := hch.2.choose_spec.2.choose_spec.2
  obtain ⟨hwl, hTl⟩ := Section06.bracket_agg Go hloop hV hTm hf hmin
  have hw : 0 < (Section06.aggG Go hloop).cap f := Section06.agg_cap_pos Go hloop hposo f
  have hlamG : 0 < (Section06.aggG Go hloop).minCut := by
    rw [Section06.minCut_agg]; exact hlamo
  -- the explicit parameters
  let L : ℕ := baseLnum (Fintype.card W)
  have hL : 32000 ≤ L := le_max_left _ _
  have hLc : 2 * 5120000 * Real.log (2 * 5120000 * ((Fintype.card W : ℝ) - 1) / (1 / 4000)) ≤
      (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  let Ls : ℝ := baseLs H
  let a := fun i ω => Section06.sampMin (Section06.aggG Go hloop) ord hV
    (2 ^ i * (Section06.aggG Go hloop).cap f) Ls ω
  have hsm : ∀ i ω, 0 ≤ a i ω := fun i ω => le_inf' _ _ fun S _ => Nat.cast_nonneg _
  have hLs : 20 * Real.log (8000 * ((Section06.scaleT Go : ℕ) + 1) *
      (Fintype.card W : ℝ) ^ 4) ≤ Ls := le_rfl
  -- a spanning fallback tree of the original multigraph (it exists: any tree law witnesses one)
  have hex : ∃ T₀, (Section06.origGraph (Section06.aggG Go hloop) (Section06.aggPair Go hloop)
      Go.cap hposo).IsSpanningTree T₀ := by
    obtain ⟨Lw, -⟩ := base_guarantee (Section06.aggG Go hloop) L hinj
      (Section06.agg_loopless Go hloop) (Section06.agg_simple Go hloop) hV (c := Go.cap) hposo
      (Section06.aggPair_surj Go hloop) hMA hlamG hL (fun e => Section06.agg_cap Go hloop e) hw
      (Section06.scaleT_pos Go) hwl hTl hLs a (fun i ω => le_rfl)
      (fun i ω => by have := hsm i ω; linarith) hLc
    exact TreeLaw.exists_spanning Lw
  let T₀ := hex.choose
  have hT₀ := hex.choose_spec
  have hR : Relabel H (Section06.origGraph (Section06.aggG Go hloop) (Section06.aggPair Go hloop)
      Go.cap hposo) (Function.Embedding.subtype _) := by
    refine ⟨fun e => ?_, fun _ => rfl, hR0.loop⟩
    have hs := matSort_ends (Section06.aggPairV_spec Go hloop e)
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hLw := litLaw_guarantee (Section06.aggG Go hloop) L hinj
    (Section06.agg_loopless Go hloop) (Section06.agg_simple Go hloop) hV (c := Go.cap) hposo
    (Section06.aggPair_surj Go hloop) hMA hlamG hL (fun e => Section06.agg_cap Go hloop e) hw
    (Section06.scaleT_pos Go) hwl hTl hLs a (fun i ω => le_rfl)
    (fun i ω => by have := hsm i ω; linarith) hLc T₀ hT₀
  exact ⟨hR.law (litLaw (Section06.aggG Go hloop) L hinj (Section06.agg_loopless Go hloop)
      (Section06.agg_simple Go hloop) hV hposo (Section06.aggPair_surj Go hloop) hw
      (Section06.scaleT Go) a T₀ hT₀),
    by rw [h0]; exact hR.guarantee _ (by convert hLw)⟩

/-- **The literal base family**: the point law on one-vertex graphs, `baseLitPos` otherwise. -/
def baseFamLit : Family E (targetProb 0) := fun W _ _ H hH =>
  if h1 : Fintype.card W = 1 then
    ⟨diracLaw H h1, diracLaw_guarantee H h1 (targetProb_le_one 0)⟩
  else
    haveI : Nonempty W := hH.1
    baseLitPos H hH.2.1 (hH.2.2.resolve_left h1)

/-- On a good graph with `λ > 0` the base family is `baseLitPos` (no choice among laws). -/
lemma baseFamLit_pos {W : Type} [Fintype W] [DecidableEq W] (H : Multigraph W E) (hH : Good H)
    (hlam : 0 < H.minCut) :
    haveI : Nonempty W := hH.1
    baseFamLit W H hH = baseLitPos H hH.2.1 hlam := by
  have h1 : Fintype.card W ≠ 1 := by have := one_lt_card_of_minCut_pos hlam; omega
  simp only [baseFamLit, h1, dite_false]

end BaseLit

/-! ## The tower with random initial trees and the literal base -/

section TowerLit

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- **The laws by depth**: depth `0` is the literal base family; depth `r+1` draws the initial
trees from the depth-`r` law on the same graph (`stepFamR`). -/
def lawAtLit (s : ℕ) (v : ℕ → ℕ) : (r : ℕ) → r ≤ s → Family E (targetProb r)
  | 0, _ => baseFamLit
  | r + 1, h => stepFamR s r v (by omega) (lawAtLit s v r (by omega))

/-- **Theorem 10.1, literal base and random initial trees.** -/
theorem theorem_10_1_lit (s : ℕ) (v : ℕ → ℕ) {W : Type} [Fintype W] [DecidableEq W]
    (H : Multigraph W E) (hpos : ∀ e, 0 < H.cap e) (hlam : 0 < H.minCut) :
    HasCommonGuarantee H
      (lawAtLit s v s le_rfl W H
        ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
          Or.inr hlam⟩).1
      (targetProb s) :=
  (lawAtLit s v s le_rfl W H _).2

/-- At depth `r+1` with `λ > 0` the law is the mixture over the predecessor's trees. -/
theorem lawAtLit_succ_of_pos (s r : ℕ) (v : ℕ → ℕ) (h : r + 1 ≤ s) {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W] (H : Multigraph W E) (hH : Good H) (hlam : 0 < H.minCut) :
    (lawAtLit s v (r + 1) h W H hH).1 =
      mixLaw (lawAtLit s v r (by omega) W H hH).1
        (fun T₀ => stepLawAt T₀ s r v (by omega) (lawAtLit s v r (by omega)) H hH hlam) := by
  show (stepFamR s r v _ (lawAtLit s v r _) W H hH).1 = _
  unfold stepFamR
  simp only [hlam, ↓reduceDIte]

end TowerLit

/-! ## The main correctness theorem for the literal tower -/

section MainR

variable {E : Type} [Fintype E] [DecidableEq E] {V : Type} [Fintype V] [DecidableEq V]

/-- The tree law at depth `s`: literal base, initial trees drawn from the predecessor law. -/
def mainLawLit (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) : TreeLaw G :=
  haveI := nonempty_edges_of_minCut_pos hlam
  (lawAtLit s v s le_rfl V G
    ⟨Fintype.card_pos_iff.1 (by have := one_lt_card_of_minCut_pos hlam; omega), hpos,
      Or.inr hlam⟩).1

lemma mainLawLit_guarantee (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) :
    HasCommonGuarantee G (mainLawLit s v G hpos hlam) (targetProb s) := by
  have := nonempty_edges_of_minCut_pos hlam
  exact theorem_10_1_lit s v G hpos hlam

/-- **Main correctness theorem, literal version** (probabilistic part of Theorems 1.1/1.2), with
the tree law `mainLawLit` (Section 6's literal base, initial trees drawn from the predecessor
law): `4000·1000^s` independent trials, minimum of the outputs:
* always the capacity of a nontrivial cut, hence `≥ λ`;
* equal to `λ` with probability `> 5/6`;
* for any abort probability `≤ 1/6`, success `> 2/3`. -/
theorem main_correctness_R (s : ℕ) (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) (r : V) :
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos s) ω) ∧
      5 / 6 < (trials G (mainLawLit s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} ∧
      ∀ abort : ℝ, abort ≤ 1 / 6 →
        2 / 3 < (trials G (mainLawLit s v G hpos hlam) (trialsCount s)).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos s) ω = G.minCut} - abort := by
  obtain ⟨S, hS, hSeq⟩ := G.exists_minCut (one_lt_card_of_minCut_pos hlam)
  have hmin : G.IsMinCut S := ⟨hS, hSeq⟩
  have h := theorem_10_2_final G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam) s
    (mainLawLit s v G hpos hlam) (mainLawLit_guarantee s v G hpos hlam) hmin hlam
    (abort := 1 / 6) le_rfl (trialsCount_pos s)
  obtain ⟨h1, h2, -, -, h5, -⟩ := h
  refine ⟨h1, h2, h5, fun abort ha => ?_⟩
  unfold trialsCount
  linarith

/-- **Main correctness theorem, literal version, with the paper's depth** `s(n)` of (26). -/
theorem main_correctness_R_depth (v : ℕ → ℕ) (G : Multigraph V E) (hpos : ∀ e, 0 < G.cap e)
    (hlam : 0 < G.minCut) (r : V) :
    depth (Fintype.card V) ≤ logStar (Fintype.card V) + 1 ∧
    (∀ ω, ∃ S, Multigraph.IsCut S ∧
        G.cutCap S = minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos (depth (Fintype.card V))) ω) ∧
      (∀ ω, G.minCut ≤ minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
          (trialsCount_pos (depth (Fintype.card V))) ω) ∧
      5 / 6 < (trials G (mainLawLit (depth (Fintype.card V)) v G hpos hlam)
          (trialsCount (depth (Fintype.card V)))).real
          {ω | minOut G (spans_of_pos hlam) r (one_lt_card_of_minCut_pos hlam)
            (trialsCount_pos (depth (Fintype.card V))) ω = G.minCut} :=
  ⟨depth_le_logStar_add_one _,
    (main_correctness_R (depth (Fintype.card V)) v G hpos hlam r).1,
    (main_correctness_R (depth (Fintype.card V)) v G hpos hlam r).2.1,
    (main_correctness_R (depth (Fintype.card V)) v G hpos hlam r).2.2.1⟩

end MainR

end

end ExactMinCut

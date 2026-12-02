import Mathlib
import ExactMinCut.Model.Programs.KKTNode9
import ExactMinCut.Model.Programs.KKTMachine

/-!
# Compacted-list KKT, part 10: the recursive node program from a stage interface

The compacted-list KKT node at level `ℓ` with depth budget `d + 1` runs

1. `pre ℓ`: renumbering, two Borůvka rounds (recording `B' = bsel B Y`), sampling the child list,
   and placing the sample as the input of level `ℓ + 1`;
2. the recursive call on the sample (level `ℓ + 1`, budget `d`);
3. `mid ℓ`: the light filter of the child list against the returned forest, placing the light list
   as the input of level `ℓ + 1`;
4. the recursive call on the light list;
5. `post ℓ`: the union of the recorded Borůvka edges with the returned forest.

At budget `0` a leaf stage computes the forest directly.

This file proves the recursion **correct for every bit stream** from an interface (`NodeSpec`)
that states, for each stage, a cost-annotated triple over abstract state predicates
(`In`, `Out`, `Sel`, `Kid`) and a frame relation `Fr`. The interface fixes exactly what each stage
must guarantee, including the frames (what lower levels must keep), so that the induction closes
via `KKTMachine.kkt_step`:

* `listNode_ok`: from `In ℓ B Y`, with `Disjoint B Y`, the node halts with
  `Out ℓ (msfOf B Y)` and `Fr ℓ`, at cost at most `listNodeCost d`;
* `listNode_maxST`: from `B = ∅` with distinct weights, the output is the maximum spanning tree.

**Scope (honest).** The stage triples are hypotheses of the interface. The verified stages of
`KKTNode5` (`round2R_triple`), `KKTNode6` (`renumProg_triple`), `KKTNode` (`sampList_triple`) and
`KKTNode9` (`lightNode_triple`) are the intended instances; instantiating the interface needs
(i) a per-level memory layout, (ii) register-read sizes for `renumProg`/`lightNode` (as `KKTNode5`
did with `Sim`), (iii) a memory frame for `lightNode_triple` (its postcondition currently states no
frame), and (iv) the representation of the sampled sub-list (`RepL.filter`). None of these is
done here. The cost `listNodeCost` uses constant per-stage bounds, so it is deterministic and
exponential in `d`; the expected `O((log n + 1)(m + n))` bound of `KKTList.Ex_listCost_log`, which
needs size-dependent stage costs and the identification of the coin reads with `KKTCost.treeOf`, is
not derived here.
-/

namespace ExactMinCut.Model.Programs.KKTNode10

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset

noncomputable section

/-- The stage programs of the list node, indexed by the level. -/
structure Stages where
  pre : ℕ → Stmt
  mid : ℕ → Stmt
  post : ℕ → Stmt
  leaf : ℕ → Stmt

/-- **The recursive list node** at level `ℓ` with depth budget `d`. -/
def listNode (St : Stages) : ℕ → ℕ → Stmt
  | ℓ, 0 => St.leaf ℓ
  | ℓ, d + 1 =>
    .seq (St.pre ℓ) <|
    .seq (listNode St (ℓ + 1) d) <|
    .seq (St.mid ℓ) <|
    .seq (listNode St (ℓ + 1) d) (St.post ℓ)

/-- The cost bound of the list node from constant stage bounds. -/
def listNodeCost (cpre cmid cpost cleaf : ℕ) : ℕ → ℕ
  | 0 => cleaf
  | d + 1 => cpre + (listNodeCost cpre cmid cpost cleaf d +
      (cmid + (listNodeCost cpre cmid cpost cleaf d + cpost + 1) + 1) + 1) + 1

section Interface

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The stage interface.** `In ℓ B Y` (level `ℓ` holds a list representing the node `(B, Y)`),
`Out ℓ F` (level `ℓ`'s output flags are `F`), `Sel ℓ B'` (level `ℓ` holds the recorded Borůvka
edges `B'`), `Kid ℓ B₁ Y₁` (level `ℓ` holds the child list of `(B₁, Y₁)`), and the frame `Fr ℓ`
(everything a level-`ℓ` node must keep). Each stage is a triple over these predicates, for every
bit stream; levels range below `D`. -/
structure NodeSpec (w : ℕ) (p : Program) (G : Multigraph V E) (wt : E → ℝ)
    (bsel : Finset E → Finset E → Finset E) (St : Stages) (D cpre cmid cpost cleaf : ℕ) where
  In : ℕ → Finset E → Finset E → State → Prop
  Out : ℕ → Finset E → State → Prop
  Sel : ℕ → Finset E → State → Prop
  Kid : ℕ → Finset E → Finset E → State → Prop
  Fr : ℕ → State → State → Prop
  fr_refl : ∀ ℓ a, Fr ℓ a a
  fr_trans : ∀ ℓ a b c, Fr ℓ a b → Fr ℓ b c → Fr ℓ a c
  fr_succ : ∀ ℓ a b, Fr (ℓ + 1) a b → Fr ℓ a b
  sel_stab : ∀ ℓ B' a b, Sel ℓ B' a → Fr (ℓ + 1) a b → Sel ℓ B' b
  kid_stab : ∀ ℓ B Y a b, Kid ℓ B Y a → Fr (ℓ + 1) a b → Kid ℓ B Y b
  pre_ok : ∀ (ω : ℕ → Bool) ℓ, ℓ < D → ∀ B Y S0, Disjoint B Y → In ℓ B Y S0 →
    Triple w p ω (· = S0) (St.pre ℓ)
      (fun o st => o = .normal ∧ Sel ℓ (bsel B Y) st ∧
        Kid ℓ (B ∪ bsel B Y) (Y \ bsel B Y) st ∧
        (∃ S, S ⊆ Y \ bsel B Y ∧ In (ℓ + 1) (B ∪ bsel B Y) S st) ∧ Fr ℓ S0 st) cpre
  mid_ok : ∀ (ω : ℕ → Bool) ℓ, ℓ < D → ∀ B₁ Y₁ S B' S1, S ⊆ Y₁ → Sel ℓ B' S1 →
    Kid ℓ B₁ Y₁ S1 → Out (ℓ + 1) (KKTRec.msfOf G wt B₁ S) S1 →
    Triple w p ω (· = S1) (St.mid ℓ)
      (fun o st => o = .normal ∧ Sel ℓ B' st ∧
        In (ℓ + 1) B₁ (KKTRec.lightB G wt B₁ (KKTRec.msfOf G wt B₁ S) Y₁) st ∧
        Fr ℓ S1 st) cmid
  post_ok : ∀ (ω : ℕ → Bool) ℓ, ℓ < D → ∀ B' F S2, Sel ℓ B' S2 → Out (ℓ + 1) F S2 →
    Triple w p ω (· = S2) (St.post ℓ)
      (fun o st => o = .normal ∧ Out ℓ (B' ∪ F) st ∧ Fr ℓ S2 st) cpost
  leaf_ok : ∀ (ω : ℕ → Bool) ℓ, ℓ ≤ D → ∀ B Y S0, In ℓ B Y S0 →
    Triple w p ω (· = S0) (St.leaf ℓ)
      (fun o st => o = .normal ∧ Out ℓ (KKTRec.msfOf G wt B Y) st ∧ Fr ℓ S0 st) cleaf

variable {w : ℕ} {p : Program} {G : Multigraph V E} {wt : E → ℝ}
  {bsel : Finset E → Finset E → Finset E} {St : Stages} {D cpre cmid cpost cleaf : ℕ}

/-- **Correctness of the recursive list node for every bit stream.** -/
theorem listNode_ok (NS : NodeSpec w p G wt bsel St D cpre cmid cpost cleaf)
    (hw : Function.Injective wt)
    (hsel : ∀ B Y, Disjoint B Y → bsel B Y ⊆ KKTRec.msfOf G wt B Y) :
    ∀ d ℓ, ℓ + d ≤ D → ∀ (ω : ℕ → Bool) (B Y : Finset E) (S0 : State), Disjoint B Y →
      NS.In ℓ B Y S0 →
      Triple w p ω (· = S0) (listNode St ℓ d)
        (fun o st => o = .normal ∧ NS.Out ℓ (KKTRec.msfOf G wt B Y) st ∧ NS.Fr ℓ S0 st)
        (listNodeCost cpre cmid cpost cleaf d) := by
  intro d
  induction d with
  | zero =>
    intro ℓ hℓ ω B Y S0 _ hI
    exact NS.leaf_ok ω ℓ (by omega) B Y S0 hI
  | succ d ih =>
    intro ℓ hℓ ω B Y S0 hd hI
    set B' := bsel B Y with hB'
    set B₁ := B ∪ B' with hB₁
    set Y₁ := Y \ B' with hY₁
    have hlt : ℓ < D := by omega
    have hℓ1 : ℓ + 1 + d ≤ D := by omega
    have hd₁ : Disjoint B₁ Y₁ := KKTMachine.disj_step hd
    -- stage `pre`
    refine triple_seq (NS.pre_ok ω ℓ hlt B Y S0 hd hI) (Boruvka.lift fun S1 hS1 => ?_)
    obtain ⟨hsel1, hkid1, ⟨S, hSY, hIn1⟩, hfr1⟩ := hS1
    have hdS : Disjoint B₁ S := disjoint_of_subset_right hSY hd₁
    -- first recursive call
    have t1 := ih (ℓ + 1) hℓ1 ω B₁ S S1 hdS hIn1
    refine triple_seq (triple_conseq t1 (fun _ h => h) (Q' := fun o st => o = .normal ∧
        (NS.Sel ℓ B' st ∧ NS.Kid ℓ B₁ Y₁ st ∧ NS.Out (ℓ + 1) (KKTRec.msfOf G wt B₁ S) st ∧
          NS.Fr ℓ S0 st)) ?_ le_rfl) (Boruvka.lift fun S2 hS2 => ?_)
    · rintro o st ⟨ho, hout, hfr⟩
      exact ⟨ho, NS.sel_stab ℓ B' S1 st hsel1 hfr, NS.kid_stab ℓ B₁ Y₁ S1 st hkid1 hfr, hout,
        NS.fr_trans ℓ S0 S1 st hfr1 (NS.fr_succ ℓ S1 st hfr)⟩
    obtain ⟨hsel2, hkid2, hout2, hfr2⟩ := hS2
    -- stage `mid`
    refine triple_seq (NS.mid_ok ω ℓ hlt B₁ Y₁ S B' S2 hSY hsel2 hkid2 hout2)
      (Boruvka.lift fun S3 hS3 => ?_)
    obtain ⟨hsel3, hIn3, hfr3⟩ := hS3
    set Lt := KKTRec.lightB G wt B₁ (KKTRec.msfOf G wt B₁ S) Y₁ with hLt
    have hLY : Lt ⊆ Y₁ := by
      classical
      intro x hx; rw [hLt] at hx; unfold KKTRec.lightB at hx; exact (Finset.mem_filter.1 hx).1
    have hdL : Disjoint B₁ Lt := disjoint_of_subset_right hLY hd₁
    -- second recursive call
    have t2 := ih (ℓ + 1) hℓ1 ω B₁ Lt S3 hdL hIn3
    refine triple_seq (triple_conseq t2 (fun _ h => h) (Q' := fun o st => o = .normal ∧
        (NS.Sel ℓ B' st ∧ NS.Out (ℓ + 1) (KKTRec.msfOf G wt B₁ Lt) st ∧
          NS.Fr ℓ S0 st)) ?_ le_rfl) (Boruvka.lift fun S4 hS4 => ?_)
    · rintro o st ⟨ho, hout, hfr⟩
      exact ⟨ho, NS.sel_stab ℓ B' S3 st hsel3 hfr, hout,
        NS.fr_trans ℓ S0 S3 st (NS.fr_trans ℓ S0 S2 S3 hfr2 hfr3) (NS.fr_succ ℓ S3 st hfr)⟩
    obtain ⟨hsel4, hout4, hfr4⟩ := hS4
    -- stage `post`
    refine triple_conseq (NS.post_ok ω ℓ hlt B' _ S4 hsel4 hout4) (fun _ h => h) ?_ le_rfl
    rintro o st ⟨ho, hout, hfr⟩
    refine ⟨ho, ?_, NS.fr_trans ℓ S0 S4 st hfr4 hfr⟩
    have hstep := KKTMachine.kkt_step (G := G) (w := wt) hw hd (hsel B Y hd) hSY
    rw [← hstep]
    exact hout

/-- **The maximum spanning tree.** From `B = ∅` with distinct weights, the list node returns the
maximum spanning tree of `Y = univ` for every bit stream. -/
theorem listNode_maxST (NS : NodeSpec w p G wt bsel St D cpre cmid cpost cleaf)
    (hw : Function.Injective wt)
    (hsel : ∀ B Y, Disjoint B Y → bsel B Y ⊆ KKTRec.msfOf G wt B Y)
    {d : ℕ} (hd : d ≤ D) (ω : ℕ → Bool) (S0 : State) (hI : NS.In 0 ∅ univ S0)
    {T : Finset E} (hT : G.IsMaxSTOn univ wt T) :
    Triple w p ω (· = S0) (listNode St 0 d)
      (fun o st => o = .normal ∧ NS.Out 0 T st ∧ NS.Fr 0 S0 st)
      (listNodeCost cpre cmid cpost cleaf d) := by
  have h := listNode_ok NS hw hsel d 0 (by omega) ω ∅ univ S0 (disjoint_empty_left _) hI
  have hT' : KKTRec.msfOf G wt ∅ univ = T := KKTRec.msfOf_eq_maxST (G := G) hT (hw.injOn)
  rw [hT'] at h
  exact h

/-- The deterministic cost bound: `listNodeCost d + K ≤ 2^{d+1}·K` with `K` the sum of the stage
bounds plus `4`; in particular `listNodeCost d ≤ 2^{d+1}·K`. -/
theorem listNodeCost_le (cpre cmid cpost cleaf : ℕ) :
    ∀ d, listNodeCost cpre cmid cpost cleaf d + (cpre + cmid + cpost + cleaf + 4) ≤
      2 ^ (d + 1) * (cpre + cmid + cpost + cleaf + 4) := by
  intro d
  induction d with
  | zero => simp only [listNodeCost]; omega
  | succ d ih =>
    simp only [listNodeCost]
    have h2 : 2 ^ (d + 1 + 1) * (cpre + cmid + cpost + cleaf + 4) =
        2 * (2 ^ (d + 1) * (cpre + cmid + cpost + cleaf + 4)) := by ring
    rw [h2]
    omega

end Interface

end

end ExactMinCut.Model.Programs.KKTNode10

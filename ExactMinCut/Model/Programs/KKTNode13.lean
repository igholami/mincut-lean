import Mathlib
import ExactMinCut.Model.Programs.KKTNode10
import ExactMinCut.Model.Programs.KKTNode12
import ExactMinCut.Graph.KKTCost

/-!
# Compacted-list KKT, part 13: a leaf-at-the-bottom interface and the level layout

`KKTNode10.NodeSpec` asks the leaf stage to be correct at every level `ℓ ≤ D`. A concrete leaf
that is correct at every level would itself have to compute a maximum spanning forest. Here the
recursion is run from level `0` with budget exactly `D`, so leaves occur only at level `D`; the
variant interface `NodeSpecD` asks the leaf to be correct only there, and `listNode_okD` is the
corresponding correctness theorem (same proof as `listNode_ok`, with `ℓ + d = D`).

The second part fixes the per-level memory layout used by the concrete stages (`KKTNode14`):
level `ℓ` occupies `[base ℓ, base ℓ + 8m + 4)` with `base ℓ = H + ℓ·(8m + 4)`, holding

* the node list at `Lst ℓ` (`3m` words) and its length at `LEN ℓ`;
* the child list's length at `CLEN ℓ`;
* the Borůvka flags at `FL ℓ` (`m` words);
* the child list at `CH ℓ` (`3m` words);
* the output flags at `OUT ℓ` (`m` words).

It also proves the rank facts that make the bottom level empty: the rank of the node at level `ℓ`
is at most `n / 4^ℓ`, so with `n < 4^D` the level-`D` node has no non-loop edge and its forest is
empty (`msfOf_empty_of_rank`).
-/

namespace ExactMinCut.Model.Programs.KKTNode13

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTNode10 (Stages listNode listNodeCost)

noncomputable section

/-! ### The interface with leaves at the bottom level only -/

section InterfaceD

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- As `KKTNode10.NodeSpec`, with the leaf required only at level `D`. -/
structure NodeSpecD (w : ℕ) (p : Program) (G : Multigraph V E) (wt : E → ℝ)
    (bsel : Finset E → Finset E → Finset E) (St : Stages) (D cpre cmid cpost cleaf : ℕ) where
  In : ℕ → Finset E → Finset E → State → Prop
  Out : ℕ → Finset E → State → Prop
  Sel : ℕ → Finset E → State → Prop
  Kid : ℕ → Finset E → Finset E → State → Prop
  Fr : ℕ → State → State → Prop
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
  leaf_ok : ∀ (ω : ℕ → Bool) B Y S0, In D B Y S0 →
    Triple w p ω (· = S0) (St.leaf D)
      (fun o st => o = .normal ∧ Out D (KKTRec.msfOf G wt B Y) st ∧ Fr D S0 st) cleaf

variable {w : ℕ} {p : Program} {G : Multigraph V E} {wt : E → ℝ}
  {bsel : Finset E → Finset E → Finset E} {St : Stages} {D cpre cmid cpost cleaf : ℕ}

/-- **Correctness of the recursive list node for every bit stream**, leaves at level `D`. -/
theorem listNode_okD (NS : NodeSpecD w p G wt bsel St D cpre cmid cpost cleaf)
    (hw : Function.Injective wt)
    (hsel : ∀ B Y, Disjoint B Y → bsel B Y ⊆ KKTRec.msfOf G wt B Y) :
    ∀ d ℓ, ℓ + d = D → ∀ (ω : ℕ → Bool) (B Y : Finset E) (S0 : State), Disjoint B Y →
      NS.In ℓ B Y S0 →
      Triple w p ω (· = S0) (listNode St ℓ d)
        (fun o st => o = .normal ∧ NS.Out ℓ (KKTRec.msfOf G wt B Y) st ∧ NS.Fr ℓ S0 st)
        (listNodeCost cpre cmid cpost cleaf d) := by
  intro d
  induction d with
  | zero =>
    intro ℓ hℓ ω B Y S0 _ hI
    have hℓD : ℓ = D := by omega
    subst hℓD
    exact NS.leaf_ok ω B Y S0 hI
  | succ d ih =>
    intro ℓ hℓ ω B Y S0 hd hI
    set B' := bsel B Y with hB'
    set B₁ := B ∪ B' with hB₁
    set Y₁ := Y \ B' with hY₁
    have hlt : ℓ < D := by omega
    have hℓ1 : ℓ + 1 + d = D := by omega
    have hd₁ : Disjoint B₁ Y₁ := KKTMachine.disj_step hd
    refine triple_seq (NS.pre_ok ω ℓ hlt B Y S0 hd hI) (Boruvka.lift fun S1 hS1 => ?_)
    obtain ⟨hsel1, hkid1, ⟨S, hSY, hIn1⟩, hfr1⟩ := hS1
    have hdS : Disjoint B₁ S := disjoint_of_subset_right hSY hd₁
    have t1 := ih (ℓ + 1) hℓ1 ω B₁ S S1 hdS hIn1
    refine triple_seq (triple_conseq t1 (fun _ h => h) (Q' := fun o st => o = .normal ∧
        (NS.Sel ℓ B' st ∧ NS.Kid ℓ B₁ Y₁ st ∧ NS.Out (ℓ + 1) (KKTRec.msfOf G wt B₁ S) st ∧
          NS.Fr ℓ S0 st)) ?_ le_rfl) (Boruvka.lift fun S2 hS2 => ?_)
    · rintro o st ⟨ho, hout, hfr⟩
      exact ⟨ho, NS.sel_stab ℓ B' S1 st hsel1 hfr, NS.kid_stab ℓ B₁ Y₁ S1 st hkid1 hfr, hout,
        NS.fr_trans ℓ S0 S1 st hfr1 (NS.fr_succ ℓ S1 st hfr)⟩
    obtain ⟨hsel2, hkid2, hout2, hfr2⟩ := hS2
    refine triple_seq (NS.mid_ok ω ℓ hlt B₁ Y₁ S B' S2 hSY hsel2 hkid2 hout2)
      (Boruvka.lift fun S3 hS3 => ?_)
    obtain ⟨hsel3, hIn3, hfr3⟩ := hS3
    set Lt := KKTRec.lightB G wt B₁ (KKTRec.msfOf G wt B₁ S) Y₁ with hLt
    have hLY : Lt ⊆ Y₁ := by
      classical
      intro x hx; rw [hLt] at hx; unfold KKTRec.lightB at hx; exact (Finset.mem_filter.1 hx).1
    have hdL : Disjoint B₁ Lt := disjoint_of_subset_right hLY hd₁
    have t2 := ih (ℓ + 1) hℓ1 ω B₁ Lt S3 hdL hIn3
    refine triple_seq (triple_conseq t2 (fun _ h => h) (Q' := fun o st => o = .normal ∧
        (NS.Sel ℓ B' st ∧ NS.Out (ℓ + 1) (KKTRec.msfOf G wt B₁ Lt) st ∧
          NS.Fr ℓ S0 st)) ?_ le_rfl) (Boruvka.lift fun S4 hS4 => ?_)
    · rintro o st ⟨ho, hout, hfr⟩
      exact ⟨ho, NS.sel_stab ℓ B' S3 st hsel3 hfr, hout,
        NS.fr_trans ℓ S0 S3 st (NS.fr_trans ℓ S0 S2 S3 hfr2 hfr3) (NS.fr_succ ℓ S3 st hfr)⟩
    obtain ⟨hsel4, hout4, hfr4⟩ := hS4
    refine triple_conseq (NS.post_ok ω ℓ hlt B' _ S4 hsel4 hout4) (fun _ h => h) ?_ le_rfl
    rintro o st ⟨ho, hout, hfr⟩
    refine ⟨ho, ?_, NS.fr_trans ℓ S0 S4 st hfr4 hfr⟩
    have hstep := KKTMachine.kkt_step (G := G) (w := wt) hw hd (hsel B Y hd) hSY
    rw [← hstep]
    exact hout

/-- **The maximum spanning tree**, leaves at level `D`. -/
theorem listNode_maxSTD (NS : NodeSpecD w p G wt bsel St D cpre cmid cpost cleaf)
    (hw : Function.Injective wt)
    (hsel : ∀ B Y, Disjoint B Y → bsel B Y ⊆ KKTRec.msfOf G wt B Y)
    (ω : ℕ → Bool) (S0 : State) (hI : NS.In 0 ∅ univ S0)
    {T : Finset E} (hT : G.IsMaxSTOn univ wt T) :
    Triple w p ω (· = S0) (listNode St 0 D)
      (fun o st => o = .normal ∧ NS.Out 0 T st ∧ NS.Fr 0 S0 st)
      (listNodeCost cpre cmid cpost cleaf D) := by
  have h := listNode_okD NS hw hsel D 0 (by omega) ω ∅ univ S0 (disjoint_empty_left _) hI
  have hT' : KKTRec.msfOf G wt ∅ univ = T := KKTRec.msfOf_eq_maxST (G := G) hT (hw.injOn)
  rw [hT'] at h
  exact h

end InterfaceD

/-! ### Rank facts -/

section Rank

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Multigraph V E}

/-- The top rank is at most the number of vertices. -/
lemma rk_le_card (B Y : Finset E) : KKTCost.rk G B Y ≤ Fintype.card V := by
  unfold KKTCost.rk
  have h1 : (compCount G B : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
  have h2 : (0 : ℝ) ≤ compCount G (B ∪ Y) := Nat.cast_nonneg _
  linarith

/-- Connectivity is monotone in the edge set. -/
lemma joined_mono {F F' : Finset E} (h : F ⊆ F') {u v : V} (hj : G.Joined F u v) :
    G.Joined F' u v := by
  unfold Multigraph.Joined at hj ⊢
  induction hj with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨f, hf, hfe⟩ := hab
    exact ih.tail ⟨f, h hf, hfe⟩

/-- A node with no non-loop edge has an empty forest. -/
lemma msfOf_empty_of_nl {wt : E → ℝ} {B Y : Finset E} (h : KKTCost.nl G B Y = 0) :
    KKTRec.msfOf G wt B Y = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun e he => ?_
  unfold KKTRec.msfOf at he
  obtain ⟨heY, hnj⟩ := Finset.mem_filter.1 he
  have hj : G.Joined B (G.ends e).1 (G.ends e).2 := by
    by_contra hc
    unfold KKTCost.nl at h
    have hpos : 0 < (Y.filter fun e => ¬G.Joined B (G.ends e).1 (G.ends e).2).card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨heY, hc⟩⟩
    have : (0 : ℝ) < ((Y.filter fun e => ¬G.Joined B (G.ends e).1 (G.ends e).2).card : ℝ) := by
      exact_mod_cast hpos
    linarith
  exact hnj (joined_mono Finset.subset_union_left hj)

/-- **The bottom level is empty**: if `rk · 4^D ≤ N < 4^D` then the forest is empty. -/
lemma msfOf_empty_of_rank {wt : E → ℝ} {B Y : Finset E} {D : ℕ} {N : ℝ}
    (hr : KKTCost.rk G B Y * 4 ^ D ≤ N) (hN : N < 4 ^ D) : KKTRec.msfOf G wt B Y = ∅ := by
  have h4 : (0 : ℝ) < 4 ^ D := by positivity
  have hlt : KKTCost.rk G B Y < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have : (4 : ℝ) ^ D ≤ KKTCost.rk G B Y * 4 ^ D := by nlinarith
    linarith
  exact msfOf_empty_of_nl (KKTCost.nl_eq_zero_of_rk_lt_one (G := G) hlt)

/-- **The rank drops by four per level**, for both children. -/
lemma rank_child {wt : E → ℝ} {B Y Z : Finset E} {ℓ : ℕ} {N : ℝ}
    (hr : KKTCost.rk G B Y * 4 ^ ℓ ≤ N)
    (hZ : Z ⊆ Y \ KKTRec.boruvka2Sel G wt B Y) :
    KKTCost.rk G (B ∪ KKTRec.boruvka2Sel G wt B Y) Z * 4 ^ (ℓ + 1) ≤ N := by
  have h := KKTCost.rk_child_le (G := G) (w := wt) (B := B) (Y := Y) (Z := Z) hZ
  have h4 : (0 : ℝ) ≤ 4 ^ ℓ := by positivity
  have e : KKTCost.rk G (B ∪ KKTRec.boruvka2Sel G wt B Y) Z =
      KKTCost.rk G (KKTCost.B1 G wt B Y) Z := rfl
  rw [e, pow_succ]
  nlinarith

end Rank

/-! ### The level layout -/

section Layout

/-- The size of a level region. -/
def Sz (m : ℕ) : ℕ := 8 * m + 4

/-- The base of level `ℓ`. -/
def bs (H m ℓ : ℕ) : ℕ := H + ℓ * Sz m

/-- The node list of level `ℓ`. -/
def Lst (H m ℓ : ℕ) : ℕ := bs H m ℓ
/-- Its length. -/
def LEN (H m ℓ : ℕ) : ℕ := bs H m ℓ + 3 * m
/-- The child list's length. -/
def CLEN (H m ℓ : ℕ) : ℕ := bs H m ℓ + 3 * m + 1
/-- The Borůvka flags. -/
def FL (H m ℓ : ℕ) : ℕ := bs H m ℓ + 3 * m + 2
/-- The child list. -/
def CH (H m ℓ : ℕ) : ℕ := bs H m ℓ + 4 * m + 2
/-- The output flags. -/
def OUT (H m ℓ : ℕ) : ℕ := bs H m ℓ + 7 * m + 2

lemma bs_succ (H m ℓ : ℕ) : bs H m (ℓ + 1) = bs H m ℓ + 8 * m + 4 := by
  unfold bs Sz; ring

lemma bs_mono {H m ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : bs H m ℓ ≤ bs H m ℓ' := by
  unfold bs; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

lemma H_le_bs (H m ℓ : ℕ) : H ≤ bs H m ℓ := Nat.le_add_right _ _

end Layout

/-! ### Length of a represented list -/

section RepLen

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)}

/-- A represented list has at most `m` entries. -/
lemma RepL.length_le_m {B Y : Finset (Fin m)} {L : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : KKTNode.RepL G B Y L l) : l.length ≤ m := by
  have hsub : (l.map fun t => t.2.2).toFinset ⊆ Finset.range m := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact Finset.mem_range.2 (hR.idlt t ht)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hR.nodup, List.length_map, Finset.card_range] at this
  exact this

end RepLen

end

end ExactMinCut.Model.Programs.KKTNode13

import Mathlib
import ExactMinCut.Model.Programs.KKTNode14
import ExactMinCut.Model.Programs.KKTNode16
import ExactMinCut.Model.Programs.KKTNode19
import ExactMinCut.Model.Programs.KKTRenum0
import ExactMinCut.Model.Programs.KKTNode4b

/-!
# Compacted-list KKT, part 20: the per-node-size node — interface, layout, stages

This file sets up the per-node-size compacted-list KKT node (the design of `KKTNode19`):

* **`NodeSpecL`**: the stage interface of `KKTNode13.NodeSpecD` with one change: `post_ok` may
  assume that the recorded Borůvka edges and the returned forest are disjoint (they always are:
  `B' = bsel B Y` and the forest lies in `Y \ B'`). This lets outputs be **lists** of original
  identifiers with distinct identifiers (the union is a concatenation). `listNode_okL` /
  `listNode_maxSTL` are the correctness theorems (same induction as `listNode_okD`).
* **`KPar2` / `KOK2`**: parameters and layout inequalities.
* **The level layout** (size `16m + 4` per level, base `bs2 H m ℓ = H + ℓ(16m+4)`):
  `Lst` (node list, `3m`), `LEN`, `RN` (renumbered list, `3m`), `FL` (Borůvka flags, `m`),
  `NC` (the node's label bound `n'`), `CH` (child list, `3m`), `CLEN`, `SL` (selected/output
  list, `6m`), `SLEN`. Globals below `H` and above `2^{w₁}`: the forest-flag array `K` (`m`
  words, kept all-zero between stages) and the renumbering map `MP` (`n` words, kept all-zero).
* **The stages** `preS2`, `midS2`, `postS2`, `leafS2` (definitions only; their triples are in
  `KKTNode21`, `KKTNode22`).
* **The level predicates** `In2`, `Kid2`, `Sel2`, `Out2` and the frame `Fr2`.
-/

namespace ExactMinCut.Model.Programs.KKTNode20

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTNode10 (Stages listNode listNodeCost)
open ExactMinCut.Model.Programs.KKTNode (RepL listAt round2R sampListR lightNodeR ListLT)

noncomputable section

/-! ### The interface with disjoint union in `post` -/

section InterfaceL

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- As `KKTNode13.NodeSpecD`, with `post_ok` assuming `Disjoint B' F`. -/
structure NodeSpecL (w : ℕ) (p : Program) (G : Multigraph V E) (wt : E → ℝ)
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
  post_ok : ∀ (ω : ℕ → Bool) ℓ, ℓ < D → ∀ B' F S2, Disjoint B' F → Sel ℓ B' S2 →
    Out (ℓ + 1) F S2 →
    Triple w p ω (· = S2) (St.post ℓ)
      (fun o st => o = .normal ∧ Out ℓ (B' ∪ F) st ∧ Fr ℓ S2 st) cpost
  leaf_ok : ∀ (ω : ℕ → Bool) B Y S0, In D B Y S0 →
    Triple w p ω (· = S0) (St.leaf D)
      (fun o st => o = .normal ∧ Out D (KKTRec.msfOf G wt B Y) st ∧ Fr D S0 st) cleaf

variable {w : ℕ} {p : Program} {G : Multigraph V E} {wt : E → ℝ}
  {bsel : Finset E → Finset E → Finset E} {St : Stages} {D cpre cmid cpost cleaf : ℕ}

lemma msfOf_sub {B Y : Finset E} : KKTRec.msfOf G wt B Y ⊆ Y := by
  classical
  intro x hx; unfold KKTRec.msfOf at hx; exact (Finset.mem_filter.1 hx).1

lemma lightB_sub {B F Y : Finset E} : KKTRec.lightB G wt B F Y ⊆ Y := by
  classical
  intro x hx; unfold KKTRec.lightB at hx; exact (Finset.mem_filter.1 hx).1

/-- **Correctness of the recursive list node for every bit stream** (list outputs). -/
theorem listNode_okL (NS : NodeSpecL w p G wt bsel St D cpre cmid cpost cleaf)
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
    have hLY : Lt ⊆ Y₁ := lightB_sub
    have hdL : Disjoint B₁ Lt := disjoint_of_subset_right hLY hd₁
    have t2 := ih (ℓ + 1) hℓ1 ω B₁ Lt S3 hdL hIn3
    refine triple_seq (triple_conseq t2 (fun _ h => h) (Q' := fun o st => o = .normal ∧
        (NS.Sel ℓ B' st ∧ NS.Out (ℓ + 1) (KKTRec.msfOf G wt B₁ Lt) st ∧
          NS.Fr ℓ S0 st)) ?_ le_rfl) (Boruvka.lift fun S4 hS4 => ?_)
    · rintro o st ⟨ho, hout, hfr⟩
      exact ⟨ho, NS.sel_stab ℓ B' S3 st hsel3 hfr, hout,
        NS.fr_trans ℓ S0 S3 st (NS.fr_trans ℓ S0 S2 S3 hfr2 hfr3) (NS.fr_succ ℓ S3 st hfr)⟩
    obtain ⟨hsel4, hout4, hfr4⟩ := hS4
    have hdisj : Disjoint B' (KKTRec.msfOf G wt B₁ Lt) := by
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      have h1 : x ∈ Y₁ := hLY (msfOf_sub hx')
      rw [hY₁, Finset.mem_sdiff] at h1
      exact h1.2 hx
    refine triple_conseq (NS.post_ok ω ℓ hlt B' _ S4 hdisj hsel4 hout4) (fun _ h => h) ?_ le_rfl
    rintro o st ⟨ho, hout, hfr⟩
    refine ⟨ho, ?_, NS.fr_trans ℓ S0 S4 st hfr4 hfr⟩
    have hstep := KKTMachine.kkt_step (G := G) (w := wt) hw hd (hsel B Y hd) hSY
    rw [← hstep]
    exact hout

/-- **The maximum spanning tree** (list outputs, leaves at level `D`). -/
theorem listNode_maxSTL (NS : NodeSpecL w p G wt bsel St D cpre cmid cpost cleaf)
    (hw : Function.Injective wt)
    (hsel : ∀ B Y, Disjoint B Y → bsel B Y ⊆ KKTRec.msfOf G wt B Y)
    (ω : ℕ → Bool) (S0 : State) (hI : NS.In 0 ∅ univ S0)
    {T : Finset E} (hT : G.IsMaxSTOn univ wt T) :
    Triple w p ω (· = S0) (listNode St 0 D)
      (fun o st => o = .normal ∧ NS.Out 0 T st ∧ NS.Fr 0 S0 st)
      (listNodeCost cpre cmid cpost cleaf D) := by
  have h := listNode_okL NS hw hsel D 0 (by omega) ω ∅ univ S0 (disjoint_empty_left _) hI
  have hT' : KKTRec.msfOf G wt ∅ univ = T := KKTRec.msfOf_eq_maxST (G := G) hT (hw.injOn)
  rw [hT'] at h
  exact h

end InterfaceL

/-! ### Parameters, layout -/

/-- The parameters of the per-node-size program. -/
structure KPar2 where
  RB : ℕ
  v₀ : ℕ
  A : ℕ
  Bc : ℕ
  Bb : ℕ
  Co : ℕ
  w₀ : ℕ
  w₁ : ℕ
  Z : ℕ
  B0 : ℕ
  K : ℕ
  MP : ℕ
  H : ℕ
  D : ℕ

/-- The size of a level region. -/
def Sz2 (m : ℕ) : ℕ := 16 * m + 4

/-- The base of level `ℓ`. -/
def bs2 (H m ℓ : ℕ) : ℕ := H + ℓ * Sz2 m

def Lst (H m ℓ : ℕ) : ℕ := bs2 H m ℓ
def LEN (H m ℓ : ℕ) : ℕ := bs2 H m ℓ + 3 * m
def RN (H m ℓ : ℕ) : ℕ := bs2 H m ℓ + 3 * m + 1
def FL (H m ℓ : ℕ) : ℕ := bs2 H m ℓ + 6 * m + 1
def NC (H m ℓ : ℕ) : ℕ := bs2 H m ℓ + 7 * m + 1
def CH (H m ℓ : ℕ) : ℕ := bs2 H m ℓ + 7 * m + 2
def CLEN (H m ℓ : ℕ) : ℕ := bs2 H m ℓ + 10 * m + 2
def SL (H m ℓ : ℕ) : ℕ := bs2 H m ℓ + 10 * m + 3
def SLEN (H m ℓ : ℕ) : ℕ := bs2 H m ℓ + 16 * m + 3

lemma bs2_succ (H m ℓ : ℕ) : bs2 H m (ℓ + 1) = bs2 H m ℓ + 16 * m + 4 := by
  unfold bs2 Sz2; ring

lemma bs2_mono {H m ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : bs2 H m ℓ ≤ bs2 H m ℓ' := by
  unfold bs2; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

lemma H_le_bs2 (H m ℓ : ℕ) : H ≤ bs2 H m ℓ := Nat.le_add_right _ _

/-- The layout inequalities (all hypotheses are monotone in the node sizes, stated at the top
sizes `n`, `m`, and for the Borůvka layout at every `n' ≤ n`, `M' ≤ m`). -/
structure KOK2 (w n m : ℕ) (k : KPar2) : Prop where
  hn : 0 < n
  hw2 : 2 < 2 ^ w
  lay : ∀ n' ≤ n, 0 < n' → ∀ M' ≤ m, Boruvka.Lay k.v₀ n' M' k.Bc k.Bb k.Co k.A
  v0w : k.v₀ ≤ w
  BcH : k.Bc + n ≤ k.H
  top : k.H + (k.D + 2) * Sz2 m + 4 < 2 ^ w
  RBm : n + m ≤ k.RB
  RB1 : 2 ^ k.w₁ ≤ k.RB
  RBw : k.RB + m < 2 ^ w
  w01 : k.w₀ ≤ k.w₁
  v01 : k.v₀ ≤ k.w₁
  w1w : k.w₁ ≤ w
  w1K : 2 ^ k.w₁ ≤ k.K
  KMP : k.K + m ≤ k.MP
  MPH : k.MP + n ≤ k.H
  Zm : 2 * m ≤ k.Z
  Z0 : 2 ^ k.w₀ ≤ k.Z
  ZL : 4 * n + 2 * (Nat.clog 2 n * n) ≤ k.Z
  Z1 : k.Z + 7 * m + 3 * n + 2 < 2 ^ k.w₁
  Lg : Nat.clog 2 n < 2 ^ k.w₁
  nw : 4 * n + 4 < 2 ^ w
  Bw : k.Z + 5 * m + n + k.B0 < 2 ^ w
  B0m : 2 * m + 4 * n ≤ k.B0
  B0w : k.B0 + 3 * n + 2 * m + 2 < 2 ^ k.w₀

/-! ### The stages -/

section Stages

variable (n m : ℕ) (k : KPar2)

/-- The `pre` stage of level `ℓ`: renumber, clear the listed Borůvka flags, two Borůvka rounds
(label bound `max(c, 1)`), record the bound and the child length, the selected list, the sample
into level `ℓ + 1`. -/
def preS2 (ℓ : ℕ) : Stmt :=
  .seq (.assign 201 (.load (.const (LEN k.H m ℓ)))) <|
  .seq (KKTNode.renum0ProgR (Lst k.H m ℓ) k.MP (RN k.H m ℓ)) <|
  .seq (.assign 200 (.bin .add (.reg 200) (.bin .sub (.const 1) (.reg 200)))) <|
  .seq (KKTNode16.flagProg (Lst k.H m ℓ) (FL k.H m ℓ) 0 201) <|
  .seq (round2R (RN k.H m ℓ) k.A k.RB k.Bc k.Bb k.Co (FL k.H m ℓ) (CH k.H m ℓ)) <|
  .seq (.store (.const (NC k.H m ℓ)) (.reg 200)) <|
  .seq (.store (.const (CLEN k.H m ℓ)) (.reg 57)) <|
  .seq (.assign 201 (.load (.const (LEN k.H m ℓ)))) <|
  .seq (KKTNode19.selListR (Lst k.H m ℓ) (FL k.H m ℓ) (SL k.H m ℓ)) <|
  .seq (.store (.const (SLEN k.H m ℓ)) (.reg 57)) <|
  .seq (.assign 201 (.load (.const (CLEN k.H m ℓ)))) <|
  .seq (sampListR (CH k.H m ℓ) (Lst k.H m (ℓ + 1)))
    (.store (.const (LEN k.H m (ℓ + 1))) (.reg 57))

/-- The `mid` stage of level `ℓ`: set the forest flags from the returned list, the light filter
at the node's label bound, record the light list's length, clear the forest flags. -/
def midS2 (ℓ : ℕ) : Stmt :=
  .seq (.assign 250 (.load (.const (SLEN k.H m (ℓ + 1))))) <|
  .seq (KKTNode16.flagProg (SL k.H m (ℓ + 1)) k.K 1 250) <|
  .seq (.assign 200 (.load (.const (NC k.H m ℓ)))) <|
  .seq (.assign 201 (.load (.const (CLEN k.H m ℓ)))) <|
  .seq (lightNodeR (CH k.H m ℓ) k.K (k.Z + 4 * m) k.Z k.RB k.B0 (Lst k.H m (ℓ + 1))) <|
  .seq (.store (.const (LEN k.H m (ℓ + 1))) (.reg 57)) <|
  .seq (.assign 250 (.load (.const (SLEN k.H m (ℓ + 1)))))
    (KKTNode16.flagProg (SL k.H m (ℓ + 1)) k.K 0 250)

/-- The `post` stage of level `ℓ`: append the returned list to the selected list. -/
def postS2 (ℓ : ℕ) : Stmt :=
  .seq (.assign 251 (.load (.const (SLEN k.H m ℓ)))) <|
  .seq (.assign 252 (.load (.const (SLEN k.H m (ℓ + 1))))) <|
  .seq (KKTNode16.appProg (SL k.H m (ℓ + 1)) (SL k.H m ℓ) 251 252)
    (.store (.const (SLEN k.H m ℓ)) (.reg 243))

/-- The leaf stage of level `ℓ`: the empty output list. -/
def leafS2 (ℓ : ℕ) : Stmt := .store (.const (SLEN k.H m ℓ)) (.const 0)

/-- The concrete stages. -/
def stages2 : Stages where
  pre := preS2 m k
  mid := midS2 m k
  post := postS2 m k
  leaf := leafS2 m k

end Stages

/-! ### The level predicates -/

section Preds

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (wt : Fin m → ℝ) (k : KPar2)

/-- The globals: weights in real memory, the forest flags and the renumbering map all zero. -/
def Glob (st : State) : Prop :=
  (∀ e : Fin m, st.rmem (k.RB + e) = wt e) ∧ (∀ j < m, st.mem (k.K + j) = 0) ∧
    (∀ a < n, st.mem (k.MP + a) = 0)

/-- A list at `a` with length cell `c` represents `(B, Y)` with listed labels `< nb`. -/
def LRep (B Y : Finset (Fin m)) (a c nb : ℕ) (st : State) : Prop :=
  ∃ Lb : Fin n → ℕ, RepL G B Y Lb (listAt st.mem a (st.mem c)) ∧
    ListLT (listAt st.mem a (st.mem c)) nb

/-- Level `ℓ` holds the node `(B, Y)` (listed labels `< n`). -/
def In2 (ℓ : ℕ) (B Y : Finset (Fin m)) (st : State) : Prop :=
  LRep G B Y (Lst k.H m ℓ) (LEN k.H m ℓ) n st ∧ Glob (n := n) wt k st ∧
    KKTCost.rk G B Y * 4 ^ ℓ ≤ n

/-- Level `ℓ` holds the child `(B, Y)` with label bound `NC ∈ (0, n]`. -/
def Kid2 (ℓ : ℕ) (B Y : Finset (Fin m)) (st : State) : Prop :=
  LRep G B Y (CH k.H m ℓ) (CLEN k.H m ℓ) (st.mem (NC k.H m ℓ)) st ∧
    0 < st.mem (NC k.H m ℓ) ∧ st.mem (NC k.H m ℓ) ≤ n ∧ Glob (n := n) wt k st ∧
    KKTCost.rk G B Y * 4 ^ (ℓ + 1) ≤ n

/-- A list of identifiers: distinct identifiers `< m` whose set is `F`. -/
def IdList (F : Finset (Fin m)) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  (l.map fun t => t.2.2).Nodup ∧ (∀ t ∈ l, t.2.2 < m) ∧ KKTNode.idSet m l = F

/-- Level `ℓ`'s selected list (at `SL`, length `SLEN`) has identifier set `B'`. -/
def Sel2 (ℓ : ℕ) (B' : Finset (Fin m)) (st : State) : Prop :=
  IdList B' (listAt st.mem (SL k.H m ℓ) (st.mem (SLEN k.H m ℓ)))

/-- Level `ℓ`'s output list (at `SL`, length `SLEN`) has identifier set `F`. -/
def Out2 (ℓ : ℕ) (F : Finset (Fin m)) (st : State) : Prop :=
  IdList F (listAt st.mem (SL k.H m ℓ) (st.mem (SLEN k.H m ℓ)))

end Preds

/-- The frame of level `ℓ`: the globals and the levels below `ℓ`, and real memory above
`2^{w₁}`, are kept. -/
def Fr2 (m : ℕ) (k : KPar2) (ℓ : ℕ) (a b : State) : Prop :=
  (∀ x, k.K ≤ x → x < bs2 k.H m ℓ → b.mem x = a.mem x) ∧
    (∀ x, 2 ^ k.w₁ ≤ x → b.rmem x = a.rmem x)

/-! ### Basic facts -/

section Facts

variable {m : ℕ}

/-- A list with distinct identifiers `< m` has at most `m` entries. -/
lemma IdList.length_le {F : Finset (Fin m)} {l : List (ℕ × ℕ × ℕ)} (h : IdList F l) :
    l.length ≤ m := by
  have hsub : (l.map fun t => t.2.2).toFinset ⊆ Finset.range m := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact Finset.mem_range.2 (h.2.1 t ht)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.1, List.length_map, Finset.card_range] at this
  exact this

/-- The empty list represents the empty set. -/
lemma IdList.nil : IdList (∅ : Finset (Fin m)) [] := by
  refine ⟨List.nodup_nil, fun t ht => by simp at ht, ?_⟩
  ext e; simp [KKTNode.idSet]

/-- Concatenation of identifier lists with disjoint sets. -/
lemma IdList.append {F₁ F₂ : Finset (Fin m)} {l₁ l₂ : List (ℕ × ℕ × ℕ)}
    (h₁ : IdList F₁ l₁) (h₂ : IdList F₂ l₂) (hd : Disjoint F₁ F₂) :
    IdList (F₁ ∪ F₂) (l₁ ++ l₂) := by
  obtain ⟨hn₁, hl₁, hs₁⟩ := h₁
  obtain ⟨hn₂, hl₂, hs₂⟩ := h₂
  refine ⟨?_, fun t ht => ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hn₁, hn₂, fun a ha b hb hab => ?_⟩
    rw [List.mem_map] at ha hb
    obtain ⟨t₁, ht₁, rfl⟩ := ha
    obtain ⟨t₂, ht₂, rfl⟩ := hb
    have e₁ : (⟨t₁.2.2, hl₁ t₁ ht₁⟩ : Fin m) ∈ KKTNode.idSet m l₁ := by
      simp only [KKTNode.idSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨t₁, ht₁, rfl⟩
    have e₂ : (⟨t₂.2.2, hl₂ t₂ ht₂⟩ : Fin m) ∈ KKTNode.idSet m l₂ := by
      simp only [KKTNode.idSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨t₂, ht₂, rfl⟩
    rw [hs₁] at e₁
    rw [hs₂] at e₂
    have : (⟨t₁.2.2, hl₁ t₁ ht₁⟩ : Fin m) = ⟨t₂.2.2, hl₂ t₂ ht₂⟩ := Fin.ext hab
    rw [this] at e₁
    exact Finset.disjoint_left.1 hd e₁ e₂
  · rcases List.mem_append.1 ht with h | h
    · exact hl₁ t h
    · exact hl₂ t h
  · rw [KKTNode16.idSet_append, hs₁, hs₂]

lemma fr2_trans {k : KPar2} (ℓ : ℕ) (a b c : State) (h1 : Fr2 m k ℓ a b) (h2 : Fr2 m k ℓ b c) :
    Fr2 m k ℓ a c :=
  ⟨fun x h h' => (h2.1 x h h').trans (h1.1 x h h'), fun x h => (h2.2 x h).trans (h1.2 x h)⟩

lemma fr2_succ {k : KPar2} (ℓ : ℕ) (a b : State) (h : Fr2 m k (ℓ + 1) a b) : Fr2 m k ℓ a b :=
  ⟨fun x h1 h2 => h.1 x h1 (lt_of_lt_of_le h2 (bs2_mono (Nat.le_succ ℓ))), h.2⟩

lemma listAt_len (mem : ℕ → ℕ) (a c : ℕ) : (listAt mem a c).length = c := by
  simp [listAt]

lemma listAt_eq_of {m1 m2 : ℕ → ℕ} {a c : ℕ}
    (h : ∀ x, a ≤ x → x < a + 3 * c → m1 x = m2 x) : listAt m1 a c = listAt m2 a c :=
  KKTNode.listAt_congr fun i hi t ht => h _ (by unfold KKTNode.ad; omega)
    (by unfold KKTNode.ad; omega)

end Facts

end

end ExactMinCut.Model.Programs.KKTNode20

import Mathlib
import ExactMinCut.Model.Programs.KKTNode13

/-!
# Compacted-list KKT, part 14: the concrete stages and the `pre` stage

The concrete stages of the list node (layout of `KKTNode13`):

* `preS ℓ`: zero the Borůvka flags, load the sizes, two Borůvka rounds (`round2R`), store the
  child length, sample the child list into level `ℓ + 1` (`sampListR`), store its length;
* `midS ℓ`: load the sizes, the light filter (`lightNodeR`) of the child list against the
  returned forest (the output flags of level `ℓ + 1`), writing the light list into level
  `ℓ + 1`, store its length;
* `postS ℓ`: the flag union `FL ℓ ∪ OUT (ℓ+1)` into `OUT ℓ` (`mapProg .or`);
* `leafS ℓ`: zero the output flags (`mapProg .sub`).

The level predicates (`InP`, `KidP`, `SelP`, `OutP`, `FrP`) and the parameter bundle `KOK` are
defined here. `pre_T`, `mid_T`, `post_T`, `leaf_T` prove the four stage fields;
`nodeSpec` assembles the interface `KKTNode13.NodeSpecD`, and **`kktListProg_maxST`**: for every
bit stream the concrete program `listNode (stages n m k) 0 D` writes the flags of the maximum
spanning tree at `OUT 0`.

**Scope (honest).** Hypotheses: the layout inequalities `KOK`, `n < 4^D` (so the level-`D` node is
empty by the rank bound), distinct weights, and the input list at level `0` (a representation of
`(∅, univ)` with labels `< n`) with the weights in real memory. No renumbering is used: every level
keeps vertex bound `n`, so the cost is the deterministic `listNodeCost` with constant per-stage
bounds (`cpreC`, `cmidC`, `mapC`), exponential in `D`; the expected linear bound is not derived.
-/

namespace ExactMinCut.Model.Programs.KKTNode14

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTNode13
open ExactMinCut.Model.Programs.KKTNode (RepL listAt round2R sampListR lightNodeR)
open ExactMinCut.Model.Programs.KKTMachine (Disj mapProg mapC)

noncomputable section

/-- The parameters of the concrete program. -/
structure KPar where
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
  H : ℕ
  D : ℕ

/-- The layout inequalities. -/
structure KOK (w n m : ℕ) (k : KPar) : Prop where
  hn : 0 < n
  hw2 : 2 < 2 ^ w
  lay : ∀ M' ≤ m, Boruvka.Lay k.v₀ n M' k.Bc k.Bb k.Co k.A
  v0w : k.v₀ ≤ w
  v0H : 2 ^ k.v₀ ≤ k.H
  BcH : k.Bc + n ≤ k.H
  top : k.H + (k.D + 2) * Sz m + 4 < 2 ^ w
  RBm : n + m ≤ k.RB
  RB1 : 2 ^ k.w₁ ≤ k.RB
  RBw : k.RB + m < 2 ^ w
  w01 : k.w₀ ≤ k.w₁
  w1w : k.w₁ ≤ w
  w1H : 2 ^ k.w₁ ≤ k.H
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

variable (n m : ℕ) (k : KPar)

/-- The `pre` stage of level `ℓ`. -/
def preS (ℓ : ℕ) : Stmt :=
  .seq (mapProg .sub m (CH k.H m ℓ) (CH k.H m ℓ) (FL k.H m ℓ)) <|
  .seq (.assign 200 (.const n)) <|
  .seq (.assign 201 (.load (.const (LEN k.H m ℓ)))) <|
  .seq (round2R (Lst k.H m ℓ) k.A k.RB k.Bc k.Bb k.Co (FL k.H m ℓ) (CH k.H m ℓ)) <|
  .seq (.store (.const (CLEN k.H m ℓ)) (.reg 57)) <|
  .seq (.assign 201 (.reg 57)) <|
  .seq (sampListR (CH k.H m ℓ) (Lst k.H m (ℓ + 1)))
    (.store (.const (LEN k.H m (ℓ + 1))) (.reg 57))

/-- The `mid` stage of level `ℓ`. -/
def midS (ℓ : ℕ) : Stmt :=
  .seq (.assign 200 (.const n)) <|
  .seq (.assign 201 (.load (.const (CLEN k.H m ℓ)))) <|
  .seq (lightNodeR (CH k.H m ℓ) (OUT k.H m (ℓ + 1)) (k.Z + 4 * m) k.Z k.RB k.B0
      (Lst k.H m (ℓ + 1)))
    (.store (.const (LEN k.H m (ℓ + 1))) (.reg 57))

/-- The `post` stage of level `ℓ`. -/
def postS (ℓ : ℕ) : Stmt := mapProg .or m (FL k.H m ℓ) (OUT k.H m (ℓ + 1)) (OUT k.H m ℓ)

/-- The leaf stage of level `ℓ`. -/
def leafS (ℓ : ℕ) : Stmt := mapProg .sub m (Lst k.H m ℓ) (Lst k.H m ℓ) (OUT k.H m ℓ)

/-- The concrete stages. -/
def stages : KKTNode10.Stages where
  pre := preS n m k
  mid := midS n m k
  post := postS m k
  leaf := leafS m k

end Stages

/-! ### The level predicates -/

section Preds

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (wt : Fin m → ℝ) (k : KPar)

/-- The weights are in real memory. -/
def Wt (st : State) : Prop := ∀ e : Fin m, st.rmem (k.RB + e) = wt e

/-- A list at `a` with length cell `c` represents `(B, Y)` with labels `< n`. -/
def ListRep (B Y : Finset (Fin m)) (a c : ℕ) (st : State) : Prop :=
  ∃ Lb : Fin n → ℕ, (∀ x, Lb x < n) ∧ RepL G B Y Lb (listAt st.mem a (st.mem c))

/-- Level `ℓ` holds the node `(B, Y)`. -/
def InP (ℓ : ℕ) (B Y : Finset (Fin m)) (st : State) : Prop :=
  ListRep G B Y (Lst k.H m ℓ) (LEN k.H m ℓ) st ∧ Wt wt k st ∧
    KKTCost.rk G B Y * 4 ^ ℓ ≤ n

/-- Level `ℓ` holds the child `(B, Y)`. -/
def KidP (ℓ : ℕ) (B Y : Finset (Fin m)) (st : State) : Prop :=
  ListRep G B Y (CH k.H m ℓ) (CLEN k.H m ℓ) st ∧ Wt wt k st ∧
    KKTCost.rk G B Y * 4 ^ (ℓ + 1) ≤ n

/-- Level `ℓ`'s Borůvka flags are `B'`. -/
def SelP (ℓ : ℕ) (B' : Finset (Fin m)) (st : State) : Prop :=
  ∀ e : Fin m, st.mem (FL k.H m ℓ + e) = if e ∈ B' then 1 else 0

/-- Level `ℓ`'s output flags are `F`. -/
def OutP (ℓ : ℕ) (F : Finset (Fin m)) (st : State) : Prop :=
  ∀ e : Fin m, st.mem (OUT k.H m ℓ + e) = if e ∈ F then 1 else 0

end Preds

/-- The frame of level `ℓ`: the levels below `ℓ` and the weights are kept. -/
def FrP (m : ℕ) (k : KPar) (ℓ : ℕ) (a b : State) : Prop :=
  (∀ x, k.H ≤ x → x < bs k.H m ℓ → b.mem x = a.mem x) ∧
    (∀ x, 2 ^ k.w₁ ≤ x → b.rmem x = a.rmem x)

/-! ### Address arithmetic -/

section Arith

variable {w n m : ℕ} {k : KPar}

lemma top_lvl (hk : KOK w n m k) {ℓ : ℕ} (hℓ : ℓ ≤ k.D) :
    bs k.H m ℓ + 2 * Sz m + 4 < 2 ^ w := by
  have h := hk.top
  have : (ℓ + 2) * Sz m ≤ (k.D + 2) * Sz m := Nat.mul_le_mul_right _ (by omega)
  unfold bs
  nlinarith

lemma m_lt_w1 (hk : KOK w n m k) : m < 2 ^ k.w₁ := by have := hk.Z1; omega

lemma w1_le_w (hk : KOK w n m k) : 2 ^ k.w₁ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hk.w1w

end Arith

/-! ### Length and congruence of lists -/

section ListFacts

lemma listAt_len (mem : ℕ → ℕ) (a c : ℕ) : (listAt mem a c).length = c := by
  simp [listAt]

lemma listAt_eq_of {m1 m2 : ℕ → ℕ} {a c : ℕ}
    (h : ∀ x, a ≤ x → x < a + 3 * c → m1 x = m2 x) : listAt m1 a c = listAt m2 a c :=
  KKTNode.listAt_congr fun i hi t ht => h _ (by unfold KKTNode.ad; omega)
    (by unfold KKTNode.ad; omega)

end ListFacts


/-! ### The `pre` stage -/

/-- The cost bound of the `pre` stage. -/
def cpreC (n m : ℕ) : ℕ := mapC m + 732 * n + 2896 * m + 600

section Pre

theorem triple_norm {w : ℕ} {p : Program} {ω : ℕ → Bool} {P : State → Prop} {s : Stmt}
    {Q : Outcome → State → Prop} {B : ℕ} (h : Triple w p ω P s Q B)
    (hQ : ∀ o st, Q o st → o = .normal) :
    Triple w p ω P s (fun o st => o = .normal ∧ Q .normal st) B :=
  triple_conseq h (fun _ h => h) (fun o st hq => by
    have ho := hQ o st hq; subst ho; exact ⟨rfl, hq⟩) le_rfl

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar}

theorem pre_T (hk : KOK w n m k) {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ}
    (hw : Function.Injective wt) (ω : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ < k.D)
    {B Y : Finset (Fin m)} (S0 : State) (hI : InP G wt k ℓ B Y S0) :
    Triple w p ω (· = S0) (preS n m k ℓ)
      (fun o st => o = .normal ∧ SelP k ℓ (KKTRec.boruvka2Sel G wt B Y) st ∧
        KidP G wt k ℓ (B ∪ KKTRec.boruvka2Sel G wt B Y) (Y \ KKTRec.boruvka2Sel G wt B Y) st ∧
        (∃ S, S ⊆ Y \ KKTRec.boruvka2Sel G wt B Y ∧
          InP G wt k (ℓ + 1) (B ∪ KKTRec.boruvka2Sel G wt B Y) S st) ∧ FrP m k ℓ S0 st)
      (cpreC n m) := by
  simp only [InP, ListRep, Wt, SelP, KidP, FrP, preS, Lst, LEN, CLEN, FL, CH, bs_succ] at hI ⊢
  obtain ⟨⟨Lb, hLb, hR⟩, hW, hrk⟩ := hI
  set sel := KKTRec.boruvka2Sel G wt B Y with hsel
  have htop := top_lvl hk (le_of_lt hℓ)
  have hHb : k.H ≤ bs k.H m ℓ := H_le_bs _ _ _
  set b := bs k.H m ℓ with hb
  set M := S0.mem (b + 3 * m) with hMdef
  have hM : M ≤ m := by have := RepL.length_le_m hR; rwa [listAt_len] at this
  unfold Sz at htop
  have hm1 := m_lt_w1 hk
  have hw1 := w1_le_w hk
  -- step 1: zero the flags
  have t1 := KKTMachine.mapProg_triple (w := w) (p := p) (ω := ω) (op := .sub) (m := m)
    (A := b + 4 * m + 2) (Bb := b + 4 * m + 2) (O := b + 3 * m + 2) S0 (by omega) (by omega)
    (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (fun j _ => by simp only [BinOp.eval, Nat.sub_self]; omega)
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := 732 * n + 2896 * m + 590)
    fun S1 hS1 => ?_)) (by unfold cpreC; omega)
  obtain ⟨hz1, hfr1, hr1, -⟩ := hS1
  have hz1' : ∀ j < m, S1.mem (b + 3 * m + 2 + j) = 0 := fun j hj => by
    rw [hz1 j hj]; try simp [BinOp.eval]
  -- step 2: `r200 := n`
  have hnw : n < 2 ^ w := by have := hk.nw; omega
  have t2 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S1) (r := 200) (e := .const n)
    (v := n) (by simp [Expr.eval, hnw])
  refine triple_cost_mono (triple_seq t2 (Boruvka.lift (B := 732 * n + 2896 * m + 580)
    fun S2 hS2 => ?_)) (by simp only [Expr.size]; omega)
  have h2mem : S2.mem = S1.mem := by rw [hS2]
  have h2r : S2.rmem = S1.rmem := by rw [hS2]
  have h2200 : S2.regs 200 = n := by rw [hS2]; simp
  -- step 3: `r201 := mem LEN`
  have hLENv : S2.mem (b + 3 * m) = M := by rw [h2mem, hfr1 _ (Or.inl (by omega))]
  have hLENw : b + 3 * m < 2 ^ w := by omega
  have t3 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S2) (r := 201)
    (e := .load (.const (b + 3 * m))) (v := M) (by simp [Expr.eval, hLENw, hLENv])
  refine triple_cost_mono (triple_seq t3 (Boruvka.lift (B := 732 * n + 2896 * m + 570)
    fun S3 hS3 => ?_)) (by simp only [Expr.size]; omega)
  have h3mem : S3.mem = S1.mem := by rw [hS3, ← h2mem]
  have h3r : S3.rmem = S1.rmem := by rw [hS3, ← h2r]
  have h3200 : S3.regs 200 = n := by rw [hS3]; simp [h2200]
  have h3201 : S3.regs 201 = M := by rw [hS3]; simp
  -- step 4: two Borůvka rounds
  have hR3 : RepL G B Y Lb (listAt S3.mem b M) := by
    rw [h3mem, listAt_eq_of (m2 := S0.mem) (fun x _ hx => hfr1 x (Or.inl (by omega)))]
    exact hR
  have hW3 : ∀ e : Fin m, S3.rmem (k.RB + e) = wt e := fun e => by
    rw [h3r, hr1]; exact hW e
  have t4 := KKTNode.round2R_triple (w := w) (p := p) (ω := ω) (G := G) (B := B) (Y := Y)
    (wt := wt) (Lb := Lb) (L := b) (A := k.A) (RB := k.RB) (Bc := k.Bc) (Bb := k.Bb)
    (Co := k.Co) (FL := b + 3 * m + 2) (O := b + 4 * m + 2) (w₀ := k.v₀) (n' := n) (M := M) S3
    h3200 h3201 hk.hn le_rfl (fun M' hM' => hk.lay M' (by omega))
    hk.v0w (le_trans hk.v0H hHb) (by omega) (by omega) (by have := hk.BcH; omega) (by omega)
    (by have := hk.RBm; omega) hk.RBw hR3 hLb hW3 hw
  refine triple_cost_mono (triple_seq t4 (Boruvka.lift (B := 104 * m + 40)
    fun S4 hS4 => ?_)) (by omega)
  obtain ⟨hfl4, h57, ⟨L', hL', hrep4⟩, hfr4, hr4, -, -⟩ := hS4
  set M₂ := S4.regs 57 with hM₂
  have hM₂m : M₂ ≤ m := le_trans h57 hM
  -- step 5: store the child length
  have t5 := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S4) (a := .const (b + 3 * m + 1))
    (e := .reg 57) (x := b + 3 * m + 1) (v := M₂) (by simp [Expr.eval]; omega)
    (by simp [Expr.eval, hM₂])
  refine triple_cost_mono (triple_seq t5 (Boruvka.lift (B := 104 * m + 30)
    fun S5 hS5 => ?_)) (by simp only [Expr.size]; omega)
  have h5mem : S5.mem = Function.update S4.mem (b + 3 * m + 1) M₂ := by rw [hS5]
  have h5r : S5.rmem = S4.rmem := by rw [hS5]
  have h557 : S5.regs 57 = M₂ := by rw [hS5]
  -- step 6: `r201 := r57`
  have t6 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S5) (r := 201) (e := .reg 57)
    (v := M₂) (by simp [Expr.eval, h557])
  refine triple_cost_mono (triple_seq t6 (Boruvka.lift (B := 104 * m + 24)
    fun S6 hS6 => ?_)) (by simp only [Expr.size]; omega)
  have h6mem : S6.mem = Function.update S4.mem (b + 3 * m + 1) M₂ := by rw [hS6, ← h5mem]
  have h6r : S6.rmem = S4.rmem := by rw [hS6, ← h5r]
  have h6201 : S6.regs 201 = M₂ := by rw [hS6]; simp
  have h6list : listAt S6.mem (b + 4 * m + 2) M₂ = listAt S4.mem (b + 4 * m + 2) M₂ :=
    listAt_eq_of fun x hx _ => by rw [h6mem, Function.update_of_ne (by omega)]
  have hrep6 : RepL G (B ∪ sel) (Y \ sel) L' (listAt S6.mem (b + 4 * m + 2) M₂) := by
    rw [h6list]; exact hrep4
  -- step 7: sampling
  have t7 := KKTNode.sampListR_triple (w := w) (p := p) (ω := ω) (L := b + 4 * m + 2)
    (O := b + 8 * m + 4) (M := M₂) S6 h6201 (by omega) (by omega) (Or.inl (by omega))
  refine triple_cost_mono (triple_seq (triple_norm t7 fun _ _ h => h.1.1) (Boruvka.lift (B := 3)
    fun S7 hS7 => ?_)) (by omega)
  obtain ⟨⟨-, h57₇, hlist7, hfr7, hr7, -⟩, -, -⟩ := hS7
  set len := S7.regs 57 with hlen
  -- step 8: store the sample length
  have t8 := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S7)
    (a := .const (b + 8 * m + 4 + 3 * m)) (e := .reg 57) (x := b + 8 * m + 4 + 3 * m) (v := len)
    (by simp [Expr.eval]; omega) (by simp [Expr.eval, hlen])
  refine triple_conseq t8 (fun _ h => h) (fun o st hst => ?_) (by simp only [Expr.size]; omega)
  obtain ⟨ho, rfl⟩ := hst
  -- facts
  set S := KKTNode.sampSet m ω S6.pos S6.mem (b + 4 * m + 2) M₂ with hSdef
  obtain ⟨hrepS, hSY⟩ := KKTNode.sample_rep ω S6.pos S6.mem (b + 4 * m + 2) M₂ hrep6
  have hlenS : len = (KKTNode.sampL ω S6.pos S6.mem (b + 4 * m + 2) M₂).length := h57₇
  have hlenm : len ≤ m := by
    have := RepL.length_le_m hrepS; rw [← hlenS] at this; exact this
  have mem8 : ∀ x, x ≠ b + 8 * m + 4 + 3 * m →
      (Function.update S7.mem (b + 8 * m + 4 + 3 * m) len) x = S7.mem x :=
    fun x hx => Function.update_of_ne hx _ _
  have rm8 : ∀ x, S7.rmem x = S4.rmem x := fun x => by rw [hr7, h6r]
  have low7 : ∀ x, x < b + 8 * m + 4 → S7.mem x = S6.mem x :=
    fun x hx => hfr7 x (Or.inl hx)
  have wt8 : ∀ e : Fin m, S7.rmem (k.RB + e) = wt e := fun e => by
    rw [rm8, hr4 _ (by have := hk.RBm; omega), h3r, hr1]; exact hW e
  refine ⟨ho, fun e => ?_, ⟨⟨L', hL', ?_⟩, wt8, rank_child hrk subset_rfl⟩,
    ⟨S, hSY, ⟨L', hL', ?_⟩, wt8, rank_child hrk hSY⟩, fun x hx1 hx2 => ?_, fun x hx => ?_⟩
  · -- the Borůvka flags
    have he := e.2
    simp only
    rw [mem8 _ (by omega), low7 _ (by omega), h6mem, Function.update_of_ne (by omega), hfl4 e]
    by_cases hs : e ∈ sel
    · have hs' : e ∈ KKTRec.boruvka2Sel G wt B Y := hs
      simp [hs', hs]
    · have hs' : e ∉ KKTRec.boruvka2Sel G wt B Y := hs
      simp only [hs', hs, ite_false]
      rw [h3mem]; exact hz1' e he
  · -- the child list
    simp only
    have hc : (Function.update S7.mem (b + 8 * m + 4 + 3 * m) len) (b + 3 * m + 1) = M₂ := by
      rw [mem8 _ (by omega), low7 _ (by omega), h6mem, Function.update_self]
    rw [hc, listAt_eq_of (m2 := S6.mem) (fun x _ hx => by
      rw [mem8 _ (by omega), low7 _ (by omega)])]
    exact hrep6
  · -- the sample
    simp only
    rw [Function.update_self, listAt_eq_of (m2 := S7.mem) (fun x _ hx => by
      rw [mem8 _ (by omega)]), hlist7]
    exact hrepS
  · -- the frame
    simp only
    rw [mem8 _ (by omega), low7 _ (by omega), h6mem, Function.update_of_ne (by omega),
      hfr4 x (le_trans hk.v0H hx1) (by omega) (Or.inl (by omega)), h3mem,
      hfr1 x (Or.inl (by omega))]
  · simp only
    rw [rm8, hr4 _ (by omega), h3r, hr1]

end Pre


/-! ### The `mid` stage -/

/-- The cost bound of the `mid` stage. -/
def cmidC (n m : ℕ) : ℕ := KKTNode.lightCost n m + 40

lemma lightCost_mono {n M m : ℕ} (h : M ≤ m) : KKTNode.lightCost n M ≤ KKTNode.lightCost n m := by
  unfold KKTNode.lightCost
  have := Nat.mul_le_mul_left (Nat.clog 2 n) h
  omega

section Mid

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar}

theorem mid_T (hk : KOK w n m k) {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ}
    (hw : Function.Injective wt) (ω : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ < k.D)
    {B₁ Y₁ S B' : Finset (Fin m)} (S1 : State) (hSY : S ⊆ Y₁) (hsel : SelP k ℓ B' S1)
    (hkid : KidP G wt k ℓ B₁ Y₁ S1) (hout : OutP k (ℓ + 1) (KKTRec.msfOf G wt B₁ S) S1) :
    Triple w p ω (· = S1) (midS n m k ℓ)
      (fun o st => o = .normal ∧ SelP k ℓ B' st ∧
        InP G wt k (ℓ + 1) B₁ (KKTRec.lightB G wt B₁ (KKTRec.msfOf G wt B₁ S) Y₁) st ∧
        FrP m k ℓ S1 st)
      (cmidC n m) := by
  simp only [InP, ListRep, Wt, SelP, KidP, OutP, FrP, midS, Lst, LEN, CLEN, FL, CH, OUT,
    bs_succ] at hsel hkid hout ⊢
  obtain ⟨⟨Lb, hLb, hR⟩, hW, hrk⟩ := hkid
  have htop := top_lvl hk (le_of_lt hℓ)
  have hHb : k.H ≤ bs k.H m ℓ := H_le_bs _ _ _
  set b := bs k.H m ℓ with hb
  set M := S1.mem (b + 3 * m + 1) with hMdef
  have hM : M ≤ m := by have := RepL.length_le_m hR; rwa [listAt_len] at this
  unfold Sz at htop
  have hm1 := m_lt_w1 hk
  have hw1 := w1_le_w hk
  have h1H := hk.w1H
  have hZ1 := hk.Z1
  have hnw : n < 2 ^ w := by have := hk.nw; omega
  -- step 1
  have t2 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S1) (r := 200) (e := .const n)
    (v := n) (by simp [Expr.eval, hnw])
  refine triple_cost_mono (triple_seq t2 (Boruvka.lift (B := KKTNode.lightCost n m + 35)
    fun S2 hS2 => ?_)) (by unfold cmidC; simp only [Expr.size]; omega)
  have h2mem : S2.mem = S1.mem := by rw [hS2]
  have h2r : S2.rmem = S1.rmem := by rw [hS2]
  have h2200 : S2.regs 200 = n := by rw [hS2]; simp
  -- step 2
  have hCw : b + 3 * m + 1 < 2 ^ w := by omega
  have t3 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := S2) (r := 201)
    (e := .load (.const (b + 3 * m + 1))) (v := M) (by simp [Expr.eval, hCw, h2mem, hMdef])
  refine triple_cost_mono (triple_seq t3 (Boruvka.lift (B := KKTNode.lightCost n m + 30)
    fun S3 hS3 => ?_)) (by simp only [Expr.size]; omega)
  have h3mem : S3.mem = S1.mem := by rw [hS3, ← h2mem]
  have h3r : S3.rmem = S1.rmem := by rw [hS3, ← h2r]
  have h3200 : S3.regs 200 = n := by rw [hS3]; simp [h2200]
  have h3201 : S3.regs 201 = M := by rw [hS3]; simp
  -- step 3: the light filter
  have hR3 : RepL G B₁ Y₁ Lb (listAt S3.mem (b + 4 * m + 2) M) := by rw [h3mem]; exact hR
  have hW3 : ∀ e : Fin m, S3.rmem (k.RB + e) = wt e := fun e => by rw [h3r]; exact hW e
  have hF3 : ∀ e : Fin m, S3.mem (b + 8 * m + 4 + 7 * m + 2 + e) =
      if e ∈ KKTRec.msfOf G wt B₁ S then 1 else 0 := fun e => by rw [h3mem]; exact hout e
  have t4 := KKTNode.lightNodeR_triple (w := w) (p := p) (ω := ω) (G := G) (B := B₁) (Y := Y₁)
    (wt := wt) (Lb := Lb) (L := b + 4 * m + 2) (K := b + 8 * m + 4 + 7 * m + 2)
    (O := k.Z + 4 * m) (Z := k.Z) (M := M) (n' := n) (RB := k.RB) (B0 := k.B0)
    (Oout := b + 8 * m + 4) (w₀ := k.w₀) (w₁ := k.w₁) S3 hk.hn h3200 h3201 hR3 hw hLb hSY hW3
    hF3 (by have := hk.Zm; omega) (by omega) (by omega) (by omega) (by omega)
    (by have := hk.RBm; omega) hk.RBw (by omega) hk.nw (by have := hk.Bw; omega) hk.w01 hk.w1w
    hk.ZL hk.Lg (by have := hk.B0m; omega) (by have := hk.B0w; omega) hk.Z0 (by omega)
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
  refine triple_cost_mono (triple_seq t4 (Boruvka.lift (B := 3)
    fun S4 hS4 => ?_)) (by have := lightCost_mono (n := n) hM; omega)
  obtain ⟨hrep4, hfr4, hr4, -, -, -⟩ := hS4
  set len := S4.regs 57 with hlen
  have hlenm : len ≤ m := by have := RepL.length_le_m hrep4; rwa [listAt_len] at this
  -- step 4: store the length
  have t5 := CCLin.T_store (w := w) (p := p) (ω := ω) (st := S4)
    (a := .const (b + 8 * m + 4 + 3 * m)) (e := .reg 57) (x := b + 8 * m + 4 + 3 * m) (v := len)
    (by simp [Expr.eval]; omega) (by simp [Expr.eval, hlen])
  refine triple_conseq t5 (fun _ h => h) (fun o st hst => ?_) (by simp only [Expr.size]; omega)
  obtain ⟨ho, rfl⟩ := hst
  have mem5 : ∀ x, x ≠ b + 8 * m + 4 + 3 * m →
      (Function.update S4.mem (b + 8 * m + 4 + 3 * m) len) x = S4.mem x :=
    fun x hx => Function.update_of_ne hx _ _
  have low4 : ∀ x, 2 ^ k.w₁ ≤ x → x < b + 8 * m + 4 → S4.mem x = S1.mem x :=
    fun x h1 h2 => by rw [hfr4 x h1 (Or.inl h2), h3mem]
  refine ⟨ho, fun e => ?_, ⟨⟨Lb, hLb, ?_⟩, fun e => ?_, ?_⟩, fun x hx1 hx2 => ?_,
    fun x hx => ?_⟩
  · have he := e.2
    simp only
    rw [mem5 _ (by omega), low4 _ (by omega) (by omega)]
    exact hsel e
  · simp only
    rw [Function.update_self, listAt_eq_of (m2 := S4.mem) (fun x _ hx => by
      rw [mem5 _ (by omega)])]
    exact hrep4
  · simp only
    rw [hr4 _ (by have := hk.RB1; omega), h3r]; exact hW e
  · have hsub : KKTRec.lightB G wt B₁ (KKTRec.msfOf G wt B₁ S) Y₁ ⊆ Y₁ := by
      classical
      intro x hx; unfold KKTRec.lightB at hx; exact (Finset.mem_filter.1 hx).1
    have := KKTCost.rk_anti (G := G) (B := B₁) hsub
    have h4 : (0 : ℝ) ≤ 4 ^ (ℓ + 1) := by positivity
    nlinarith
  · simp only
    rw [mem5 _ (by omega), low4 _ (by omega) (by omega)]
  · simp only
    rw [hr4 _ hx, h3r]

end Mid

/-! ### The `post` and leaf stages -/

lemma or_ind (a c : Prop) [Decidable a] [Decidable c] :
    BinOp.eval .or (if a then 1 else 0) (if c then 1 else 0) = if a ∨ c then 1 else 0 := by
  by_cases ha : a <;> by_cases hc : c <;> simp [ha, hc, BinOp.eval]

section PostLeaf

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar}

theorem post_T (hk : KOK w n m k) (ω : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ < k.D)
    {B' F : Finset (Fin m)} (S2 : State) (hsel : SelP k ℓ B' S2) (hout : OutP k (ℓ + 1) F S2) :
    Triple w p ω (· = S2) (postS m k ℓ)
      (fun o st => o = .normal ∧ OutP k ℓ (B' ∪ F) st ∧ FrP m k ℓ S2 st) (mapC m) := by
  simp only [SelP, OutP, FrP, postS, FL, OUT, bs_succ] at hsel hout ⊢
  have htop := top_lvl hk (le_of_lt hℓ)
  unfold Sz at htop
  have hw2 := hk.hw2
  set b := bs k.H m ℓ with hb
  have t := KKTMachine.mapProg_triple (w := w) (p := p) (ω := ω) (op := .or) (m := m)
    (A := b + 3 * m + 2) (Bb := b + 8 * m + 4 + 7 * m + 2) (O := b + 7 * m + 2) S2 (by omega)
    (by omega) (by omega) (Or.inl (by omega)) (Or.inr (by omega)) (fun j hj => by
      have h1 := hsel ⟨j, hj⟩
      have h2 := hout ⟨j, hj⟩
      simp only at h1 h2
      rw [h1, h2, or_ind]; split_ifs <;> omega)
  refine triple_conseq t (fun _ h => h) (fun o st hst => ?_) le_rfl
  obtain ⟨ho, hv, hfr, hr, -⟩ := hst
  refine ⟨ho, fun e => ?_, fun x hx1 hx2 => hfr x (Or.inl (by omega)), fun x _ => by rw [hr]⟩
  have h1 := hsel e
  have h2 := hout e
  rw [hv e e.2, h1, h2, or_ind]
  simp [Finset.mem_union]

theorem leaf_T (hk : KOK w n m k) (hD : (n : ℝ) < 4 ^ k.D) {G : Multigraph (Fin n) (Fin m)}
    {wt : Fin m → ℝ} (ω : ℕ → Bool) {B Y : Finset (Fin m)} (S0 : State)
    (hI : InP G wt k k.D B Y S0) :
    Triple w p ω (· = S0) (leafS m k k.D)
      (fun o st => o = .normal ∧ OutP k k.D (KKTRec.msfOf G wt B Y) st ∧ FrP m k k.D S0 st)
      (mapC m) := by
  have hemp : KKTRec.msfOf G wt B Y = ∅ := msfOf_empty_of_rank hI.2.2 hD
  rw [hemp]
  simp only [OutP, FrP, leafS, Lst, OUT]
  have htop := top_lvl hk (le_refl k.D)
  unfold Sz at htop
  set b := bs k.H m k.D with hb
  have t := KKTMachine.mapProg_triple (w := w) (p := p) (ω := ω) (op := .sub) (m := m)
    (A := b) (Bb := b) (O := b + 7 * m + 2) S0 (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega))
    (fun j _ => by simp only [BinOp.eval, Nat.sub_self]; omega)
  refine triple_conseq t (fun _ h => h) (fun o st hst => ?_) le_rfl
  obtain ⟨ho, hv, hfr, hr, -⟩ := hst
  refine ⟨ho, fun e => ?_, fun x hx1 hx2 => hfr x (Or.inl (by omega)), fun x _ => by rw [hr]⟩
  rw [hv e e.2]
  simp [BinOp.eval]

end PostLeaf


/-! ### The interface instance and the concrete correctness theorem -/

section Instance

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar}

lemma fr_trans' (ℓ : ℕ) (a b c : State) (h1 : FrP m k ℓ a b) (h2 : FrP m k ℓ b c) :
    FrP m k ℓ a c :=
  ⟨fun x h h' => (h2.1 x h h').trans (h1.1 x h h'), fun x h => (h2.2 x h).trans (h1.2 x h)⟩

lemma fr_succ' (ℓ : ℕ) (a b : State) (h : FrP m k (ℓ + 1) a b) : FrP m k ℓ a b :=
  ⟨fun x h1 h2 => h.1 x h1 (lt_of_lt_of_le h2 (bs_mono (Nat.le_succ ℓ))), h.2⟩

lemma sel_stab' (ℓ : ℕ) (B' : Finset (Fin m)) (a b : State) (hs : SelP k ℓ B' a)
    (h : FrP m k (ℓ + 1) a b) : SelP k ℓ B' b := fun e => by
  have he := e.2
  have hb := bs_succ k.H m ℓ
  rw [h.1 _ (by unfold FL; have := H_le_bs k.H m ℓ; omega) (by unfold FL; omega)]
  exact hs e

lemma kid_stab' (hk : KOK w n m k) {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ}
    (ℓ : ℕ) (B Y : Finset (Fin m)) (a b : State) (hkid : KidP G wt k ℓ B Y a)
    (h : FrP m k (ℓ + 1) a b) : KidP G wt k ℓ B Y b := by
  obtain ⟨⟨Lb, hLb, hR⟩, hW, hr⟩ := hkid
  have hlen := RepL.length_le_m hR
  rw [listAt_len] at hlen
  have hb := bs_succ k.H m ℓ
  have hH := H_le_bs k.H m ℓ
  have hc : b.mem (CLEN k.H m ℓ) = a.mem (CLEN k.H m ℓ) :=
    h.1 _ (by unfold CLEN; omega) (by unfold CLEN; omega)
  refine ⟨⟨Lb, hLb, ?_⟩, fun e => ?_, hr⟩
  · rw [hc, listAt_eq_of (m2 := a.mem) (fun x hx1 hx2 =>
      h.1 x (by unfold CH at hx1; omega) (by unfold CH at hx1 hx2; omega))]
    exact hR
  · rw [h.2 _ (by have := hk.RB1; omega)]; exact hW e

/-- **The concrete stages satisfy the interface.** -/
def nodeSpec (hk : KOK w n m k) (hD : (n : ℝ) < 4 ^ k.D) (G : Multigraph (Fin n) (Fin m))
    (wt : Fin m → ℝ) (hw : Function.Injective wt) :
    NodeSpecD w p G wt (KKTRec.boruvka2Sel G wt) (stages n m k) k.D (cpreC n m) (cmidC n m)
      (mapC m) (mapC m) where
  In := InP G wt k
  Out := OutP k
  Sel := SelP k
  Kid := KidP G wt k
  Fr := FrP m k
  fr_trans := fr_trans'
  fr_succ := fr_succ'
  sel_stab := sel_stab'
  kid_stab := kid_stab' hk
  pre_ok := fun ω _ hℓ _ _ S0 _ hI => pre_T hk hw ω hℓ S0 hI
  mid_ok := fun ω _ hℓ _ _ _ _ S1 hSY hsel hkid hout => mid_T hk hw ω hℓ S1 hSY hsel hkid hout
  post_ok := fun ω _ hℓ _ _ S2 hsel hout => post_T hk ω hℓ S2 hsel hout
  leaf_ok := fun ω _ _ S0 hI => leaf_T hk hD ω S0 hI

/-- **The concrete KKT list program computes the maximum spanning tree for every bit stream.**
From a state holding, at level `0`, a list representing `(∅, univ)` (the input graph's
non-loop edges with vertex labels `< n`) and the weights at `RB`, the program
`listNode (stages n m k) 0 k.D` halts with the flags of the maximum spanning tree `T` at
`OUT 0`, within `listNodeCost` of the stage bounds. Hypotheses: the layout `KOK`, `n < 4^D`, and
distinct weights. -/
theorem kktListProg_maxST (hk : KOK w n m k) (hD : (n : ℝ) < 4 ^ k.D)
    {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ} (hw : Function.Injective wt)
    (ω : ℕ → Bool) (S0 : State)
    (hin : ListRep G ∅ univ (Lst k.H m 0) (LEN k.H m 0) S0) (hW : Wt wt k S0)
    {T : Finset (Fin m)} (hT : G.IsMaxSTOn univ wt T) :
    Triple w p ω (· = S0) (KKTNode10.listNode (stages n m k) 0 k.D)
      (fun o st => o = .normal ∧ (∀ e : Fin m, st.mem (OUT k.H m 0 + e) = if e ∈ T then 1 else 0))
      (KKTNode10.listNodeCost (cpreC n m) (cmidC n m) (mapC m) (mapC m) k.D) := by
  have hI : InP G wt k 0 ∅ univ S0 := by
    refine ⟨hin, hW, ?_⟩
    have := rk_le_card (G := G) (∅ : Finset (Fin m)) univ
    simp only [Fintype.card_fin, pow_zero, mul_one] at this ⊢
    exact this
  have h := listNode_maxSTD (nodeSpec (p := p) hk hD G wt hw) hw
    (fun B Y hd => KKTRec.boruvka2Sel_subset hw hd) ω S0 hI hT
  exact triple_conseq h (fun _ h => h) (fun o st hst => ⟨hst.1, hst.2.1⟩) le_rfl

end Instance

end

end ExactMinCut.Model.Programs.KKTNode14

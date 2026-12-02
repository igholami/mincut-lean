import Mathlib
import ExactMinCut.Model.Programs.KKTNode3
import ExactMinCut.Section06.Section6Raw2

/-!
# Compacted-list KKT node, part 4: one Borůvka round as a single verified program

`round1` runs, on a node list represented in memory (`KKTNode3.RepL`):

1. the adaptor `adaptProg` (list at high addresses → the Borůvka step's edge array and weights at
   low addresses);
2. a register load (`setK`) of the Borůvka step's parameters;
3. the Borůvka step `boruvkaStep` (run at a smaller word size `w₀` and widened, `stepF`);
4. the recording pass `recProg` (flags of the selected original identifiers, at high addresses);
5. the contraction pass `compList`, reading the Borůvka step's label array as the table old label
   ↦ new label.

**Results.**

* `listG`: the list graph on `Fin n'` (vertices are the node's labels, edges the listed triples).
* `joined_list`: connectivity in the quotient of `G` by the node labels, through a set `S` of
  listed edges, is connectivity in the list graph through the corresponding list indices.
* `sel_listG`: the Borůvka step's selection on the list graph is exactly the indices of
  `KKTRec.boruvkaSel G w B Y` (from `list_sel_iff`).
* `lab_new`: the Borůvka step's labels, composed with the node labels, are labels of the
  components of `B ∪ boruvkaSel G w B Y`.
* `round1_triple`: from a represented list in memory, `round1` halts with the flags of
  `boruvkaSel G w B Y` set, a child list representing `(B ∪ sel, Y \ sel)` with new labels `< c`
  (`c ≤ n'`), the stated frames, and cost at most `366 n' + 1344 M + 160` (linear).

Hypothesis: the weights `w` are injective (as in `KKTNode2.list_sel_iff`).
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-! ### The list graph and its connectivity -/

section ListGraph

variable {n m : ℕ}

/-- The list graph: vertices `Fin n'`, edge `j` joins `u j` and `v j` (reduced mod `n'`). -/
def listG (n' M : ℕ) (hn : 0 < n') (u v : ℕ → ℕ) : Multigraph (Fin n') (Fin M) where
  ends j := (⟨u j % n', Nat.mod_lt _ hn⟩, ⟨v j % n', Nat.mod_lt _ hn⟩)
  cap _ := 0
  cap_nonneg _ := le_rfl

lemma EU_listG {n' M : ℕ} {hn : 0 < n'} {u v : ℕ → ℕ} {k : ℕ} (hk : k < M) (hu : u k < n') :
    Boruvka.EU (listG n' M hn u v) k = u k := by
  simp [Boruvka.EU, hk, listG, Nat.mod_eq_of_lt hu]

lemma EV_listG {n' M : ℕ} {hn : 0 < n'} {u v : ℕ → ℕ} {k : ℕ} (hk : k < M) (hv : v k < n') :
    Boruvka.EV (listG n' M hn u v) k = v k := by
  simp [Boruvka.EV, hk, listG, Nat.mod_eq_of_lt hv]

/-- `bestP` only reads the ends of the first `N` edges. -/
lemma bestP_congr_ends {EU EV EU' EV' : ℕ → ℕ} {R : ℕ → ℝ} (x : ℕ) :
    ∀ N, (∀ k < N, EU k = EU' k ∧ EV k = EV' k) →
      Boruvka.bestP EU EV R N x = Boruvka.bestP EU' EV' R N x
  | 0, _ => rfl
  | N + 1, h => by
    have hk := h N (by omega)
    have ih := bestP_congr_ends (R := R) x N (fun k hk' => h k (by omega))
    simp only [Boruvka.bestP, Boruvka.AtV, hk.1, hk.2, ih]

/-- The Borůvka selection predicate on the list graph, in list terms. -/
lemma selP_listG {n' M : ℕ} {hn : 0 < n'} {u v : ℕ → ℕ} {R : ℕ → ℝ}
    (hU : ∀ j < M, u j < n' ∧ v j < n') {k : ℕ} (hk : k < M) :
    Boruvka.selP (listG n' M hn u v) R k ↔
      (u k ≠ v k ∧ (Boruvka.bestP u v R M (u k) = k + 1 ∨ Boruvka.bestP u v R M (v k) = k + 1)) := by
  have hb : ∀ x, Boruvka.bestP (Boruvka.EU (listG n' M hn u v)) (Boruvka.EV (listG n' M hn u v))
      R M x = Boruvka.bestP u v R M x := fun x =>
    bestP_congr_ends x M (fun j hj => ⟨EU_listG hj (hU j hj).1, EV_listG hj (hU j hj).2⟩)
  unfold Boruvka.selP
  rw [hb, hb, EU_listG hk (hU k hk).1, EV_listG hk (hU k hk).2]

variable {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {w : Fin m → ℝ}
  {Lb : Fin n → ℕ} {M n' : ℕ} {u v id : ℕ → ℕ} {R : ℕ → ℝ}

/-- The node labels as vertices of the list graph. -/
def piL (Lb : Fin n → ℕ) (hLb : ∀ x, Lb x < n') (x : Fin n) : Fin n' := ⟨Lb x, hLb x⟩

/-- List edge `j` has the quotient ends of its original edge. -/
lemma listG_ends (hR : Rep G B Y w Lb M u v id R) (hLb : ∀ x, Lb x < n') (hn : 0 < n')
    (j : Fin M) :
    (listG n' M hn u v).ends j = (G.quotient (piL Lb hLb)).ends ⟨id j, hR.idlt j j.2⟩ := by
  have h1 := hR.hu j j.2
  have h2 := hR.hv j j.2
  simp only [listG, Multigraph.quotient, piL]
  ext
  · simp [h1, Nat.mod_eq_of_lt (hLb _)]
  · simp [h2, Nat.mod_eq_of_lt (hLb _)]

/-- **Connectivity through listed edges.** -/
theorem joined_list (hR : Rep G B Y w Lb M u v id R) (hLb : ∀ x, Lb x < n') (hn : 0 < n')
    (S : Finset (Fin m)) (hS : ∀ e ∈ S, e ∈ Y ∧ Lb (G.ends e).1 ≠ Lb (G.ends e).2) :
    (G.quotient (piL Lb hLb)).Joined S =
      (listG n' M hn u v).Joined
        (univ.filter fun j : Fin M => (⟨id j, hR.idlt j j.2⟩ : Fin m) ∈ S) := by
  unfold Multigraph.Joined
  congr 1
  funext a b
  apply propext
  constructor
  · rintro ⟨e, he, hends⟩
    obtain ⟨j, hj, hje⟩ := (hR.cover e).1 (hS e he)
    have hid : (⟨id j, hR.idlt j hj⟩ : Fin m) = e := Fin.ext hje
    refine ⟨⟨j, hj⟩, by simp [hid, he], ?_⟩
    rw [listG_ends hR hLb hn ⟨j, hj⟩]
    simpa [hid] using hends
  · rintro ⟨j, hj, hends⟩
    refine ⟨⟨id j, hR.idlt j j.2⟩, by simpa using hj, ?_⟩
    rw [← listG_ends hR hLb hn j]; exact hends

/-- **The list graph's Borůvka selection is the node's.** -/
theorem sel_listG (hR : Rep G B Y w Lb M u v id R) (hw : Function.Injective w)
    (hLb : ∀ x, Lb x < n') (hn : 0 < n') :
    Boruvka.sel (listG n' M hn u v) R =
      univ.filter fun j : Fin M =>
        (⟨id j, hR.idlt j j.2⟩ : Fin m) ∈ KKTRec.boruvkaSel G w B Y := by
  have hU : ∀ j < M, u j < n' ∧ v j < n' := fun j hj => by
    rw [hR.hu j hj, hR.hv j hj]; exact ⟨hLb _, hLb _⟩
  ext j
  simp only [Boruvka.sel, mem_filter, mem_univ, true_and]
  rw [selP_listG hU j.2]
  exact list_sel_iff hR hw j j.2

/-- **The new labels.** If `π` labels the components of the list graph's selection, then
`π ∘ (node labels)` labels the components of `B ∪ boruvkaSel G w B Y`. -/
theorem lab_new (hR : Rep G B Y w Lb M u v id R) (hw : Function.Injective w)
    (hLb : ∀ x, Lb x < n') (hn : 0 < n') {c : ℕ} (π : Fin n' → Fin c)
    (hπ : ∀ a b, π a = π b ↔ (listG n' M hn u v).Joined (Boruvka.sel (listG n' M hn u v) R) a b)
    (x y : Fin n) :
    ((π (piL Lb hLb x) : ℕ) = π (piL Lb hLb y)) ↔
      G.Joined (B ∪ KKTRec.boruvkaSel G w B Y) x y := by
  have hS : ∀ e ∈ KKTRec.boruvkaSel G w B Y, e ∈ Y ∧ Lb (G.ends e).1 ≠ Lb (G.ends e).2 :=
    fun e he => by
      obtain ⟨h1, h2, -⟩ := (KKTMachine.mem_boruvkaSel_iff hR.lab w Y e).1 he
      exact ⟨h1, h2⟩
  have hπ0 : ∀ a b, piL Lb hLb a = piL Lb hLb b ↔ G.Joined B a b := fun a b => by
    rw [← hR.lab]; simp [piL, Fin.ext_iff]
  rw [← Fin.ext_iff, hπ, sel_listG hR hw hLb hn, ← joined_list hR hLb hn _ hS,
    ← joined_quotient_iff hπ0, union_comm]

end ListGraph

/-! ### From the list form to the index form -/

section RepOf

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)} {Lb : Fin n → ℕ}

lemma entry_mem_listAt {mem : ℕ → ℕ} {L M j : ℕ} (hj : j < M) :
    entry mem L j ∈ listAt mem L M := by
  unfold listAt
  rw [List.mem_ofFn]
  exact ⟨⟨j, hj⟩, rfl⟩

/-- A list representation gives the index representation with the list's own entries. -/
theorem repOfL {mem : ℕ → ℕ} {L M : ℕ} (hR : RepL G B Y Lb (listAt mem L M)) (w : Fin m → ℝ)
    (R : ℕ → ℝ) (hwt : ∀ j < M, ∀ h : (entry mem L j).2.2 < m, R j = w ⟨_, h⟩) :
    Rep G B Y w Lb M (fun j => (entry mem L j).1) (fun j => (entry mem L j).2.1)
      (fun j => (entry mem L j).2.2) R := by
  have idlt : ∀ j < M, (entry mem L j).2.2 < m := fun j hj =>
    hR.idlt _ (entry_mem_listAt hj)
  have hmap : (listAt mem L M).map (fun t => t.2.2) =
      List.ofFn (fun i : Fin M => (entry mem L i).2.2) := by
    simp [listAt, List.map_ofFn]; rfl
  have hinj : Function.Injective (fun i : Fin M => (entry mem L i).2.2) :=
    List.nodup_ofFn.1 (hmap ▸ hR.nodup)
  refine ⟨hR.lab, idlt, fun j hj j' hj' he => ?_, fun j hj => ?_, fun j hj => ?_,
    fun e => ?_, fun j hj => hwt j hj _⟩
  · exact Fin.ext_iff.1 (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨j', hj'⟩) he)
  · exact (hR.ends _ (entry_mem_listAt hj) (idlt j hj)).1
  · exact (hR.ends _ (entry_mem_listAt hj) (idlt j hj)).2
  · rw [hR.cover e]
    constructor
    · rintro ⟨t, ht, hte⟩
      unfold listAt at ht
      rw [List.mem_ofFn] at ht
      obtain ⟨i, rfl⟩ := ht
      exact ⟨i, i.2, hte⟩
    · rintro ⟨j, hj, hje⟩
      exact ⟨_, entry_mem_listAt hj, hje⟩

end RepOf


/-! ### Loading constants into registers -/

section SetK

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- `r₁ := c₁; r₂ := c₂; …`. -/
def setK : List (ℕ × ℕ) → Stmt
  | [] => .nop
  | (r, c) :: l => .seq (.assign r (.const c)) (setK l)

/-- Registers after `setK l`. -/
def regsK (R : ℕ → ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ :=
  l.foldl (fun R x => Function.update R x.1 x.2) R

theorem setK_triple :
    ∀ (l : List (ℕ × ℕ)) (st : State), (∀ x ∈ l, x.2 < 2 ^ w) →
      Triple w p ω (· = st) (setK l)
        (fun o st' => o = .normal ∧ st' = { st with regs := regsK st.regs l })
        (3 * l.length + 1)
  | [], st, _ => by
    refine triple_conseq (CCLin.T_nop (st := st)) (fun _ h => h) ?_ le_rfl
    rintro o x ⟨ho, rfl⟩; exact ⟨ho, rfl⟩
  | (r, c) :: l, st, hl => by
    have hc : c < 2 ^ w := hl (r, c) (by simp)
    have t1 := CCLin.T_assign (w := w) (p := p) (ω := ω) (st := st) (r := r) (e := .const c)
      (v := c) (by simp [Expr.eval, hc])
    have t2 := setK_triple l { st with regs := Function.update st.regs r c }
      (fun x hx => hl x (by simp [hx]))
    refine triple_cost_mono (triple_conseq (CCLin.T_seq t1 t2) (fun _ h => h) ?_ le_rfl) ?_
    · rintro o x ⟨ho, hx⟩
      exact ⟨ho, hx⟩
    · simp [Expr.size]; omega

end SetK

/-! ### One Borůvka round on a node list -/

section Round

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- The Borůvka step's parameter registers. -/
def bRegs (n' M Bc Bb Co A : ℕ) : List (ℕ × ℕ) :=
  [(20, n'), (21, M), (22, Bc), (23, Bb), (24, Co), (25, A), (9, 0)]

/-- **One Borůvka round on a node list.** -/
def round1 (n' M L A RB Bc Bb Co FL O : ℕ) : Stmt :=
  .seq (adaptProg L A RB M) (.seq (setK (bRegs n' M Bc Bb Co A)) (.seq Boruvka.boruvkaStep
    (.seq (recProg L FL M) (compList L Bc O M))))

/-- The Borůvka step, with the position frame. -/
theorem stepP {w₀ n' M Bc Bb Co A : ℕ} {G' : Multigraph (Fin n') (Fin M)} {R : ℕ → ℝ}
    (hle : w₀ ≤ w) (hL : Boruvka.Lay w₀ n' M Bc Bb Co A) (S : State)
    (hB : Boruvka.Base n' M Bc Bb Co A S)
    (hE : ∀ j : Fin M, S.mem (A + 2 * j) = (G'.ends j).1 ∧ S.mem (A + 2 * j + 1) = (G'.ends j).2)
    (hR : ∀ j : Fin M, S.rmem j = R j) (h9 : S.regs 9 < 2 ^ w₀) :
    Triple w p ω (· = S) Boruvka.boruvkaStep
      (fun o st => o = .normal ∧ BoruvkaMSF.FinalH n' M Bc Co G' R st ∧
        (∀ x, 2 ^ w₀ ≤ x → st.mem x = S.mem x) ∧ st.rmem = S.rmem ∧ st.pos = S.pos)
      (366 * n' + 1092 * M + 103) := by
  rintro st rfl
  obtain ⟨N, o, st', c, he, ⟨ho, hF, hm, hr, -⟩, hc⟩ :=
    BoruvkaMSF.stepF (p := p) (ω := ω) (G := G') (R := R) hle hL st st ⟨rfl, hB, hE, hR, h9⟩
  exact ⟨N, o, st', c, he, ⟨ho, hF, hm, hr,
    Section06.ScaleChain.pos_frame N _ _ _ _ _ he Section06.Section6Raw2.noFlip_boruvkaStep⟩, hc⟩

/-- The selection condition, as the list sees it. -/
lemma exists_sel_iff {n m M : ℕ} {G : Multigraph (Fin n) (Fin m)} {B Y : Finset (Fin m)}
    {wt : Fin m → ℝ} {Lb : Fin n → ℕ} {u v id : ℕ → ℕ} {R : ℕ → ℝ}
    (hR : Rep G B Y wt Lb M u v id R) (hw : Function.Injective wt) (e : Fin m) :
    (∃ j < M, (u j ≠ v j ∧ (Boruvka.bestP u v R M (u j) = j + 1 ∨
        Boruvka.bestP u v R M (v j) = j + 1)) ∧ id j = e) ↔
      e ∈ KKTRec.boruvkaSel G wt B Y := by
  constructor
  · rintro ⟨j, hj, hs, hid⟩
    have := (list_sel_iff hR hw j hj).1 hs
    have he : (⟨id j, hR.idlt j hj⟩ : Fin m) = e := Fin.ext hid
    rwa [he] at this
  · intro he
    obtain ⟨hY, hne, -⟩ := (KKTMachine.mem_boruvkaSel_iff hR.lab wt Y e).1 he
    obtain ⟨j, hj, hjid⟩ := (hR.cover e).1 ⟨hY, hne⟩
    refine ⟨j, hj, (list_sel_iff hR hw j hj).2 ?_, hjid⟩
    have : (⟨id j, hR.idlt j hj⟩ : Fin m) = e := Fin.ext hjid
    rwa [this]

/-- **One Borůvka round on a node list.** From a list at `L` (length `M`) representing the node
`(B, Y)` with labels `< n'`, and the original weights at real addresses `RB + e`, `round1` halts
with the flags of `boruvkaSel G wt B Y` set at `FL + e` (other flags unchanged), a child list at
`O` representing `(B ∪ sel, Y \ sel)` with new labels `< c ≤ n'`, word memory at addresses
`≥ 2 ^ w₀` outside the flag and output regions unchanged, real memory at addresses `≥ M` unchanged,
and the stream position unchanged, in at most `366 n' + 1344 M + 180` operations. -/
theorem round1_triple {n m M n' L A RB Bc Bb Co FL O w₀ : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y : Finset (Fin m)} {wt : Fin m → ℝ} {Lb : Fin n → ℕ} (S0 : State)
    (hn : 0 < n') (hn'n : n' ≤ n) (hLay : Boruvka.Lay w₀ n' M Bc Bb Co A) (hle : w₀ ≤ w)
    (hLhi : 2 ^ w₀ ≤ L) (hLF : L + 3 * M ≤ FL) (hFO : FL + m ≤ O) (hBcO : Bc + n ≤ O)
    (hOw : O + 3 * M + 3 < 2 ^ w) (hRB : M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLb : ∀ x, Lb x < n')
    (hwt : ∀ e : Fin m, S0.rmem (RB + e) = wt e) (hw : Function.Injective wt) :
    Triple w p ω (· = S0) (round1 n' M L A RB Bc Bb Co FL O)
      (fun o st => o = .normal ∧
        (∀ e : Fin m, st.mem (FL + e) =
          if e ∈ KKTRec.boruvkaSel G wt B Y then 1 else S0.mem (FL + e)) ∧
        (∃ c, c ≤ n' ∧ ∃ L' : Fin n → ℕ, (∀ x, L' x < c) ∧
          RepL G (B ∪ KKTRec.boruvkaSel G wt B Y) (Y \ KKTRec.boruvkaSel G wt B Y) L'
            (listAt st.mem O (st.regs 57))) ∧
        (∀ x, 2 ^ w₀ ≤ x → (x < FL ∨ FL + m ≤ x) → (x < O ∨ O + 3 * M ≤ x) →
          st.mem x = S0.mem x) ∧
        (∀ x, M ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos)
      (366 * n' + 1344 * M + 180) := by
  have W := hLay.hW; have h1 := hLay.hA; have h2 := hLay.hBb; have h3 := hLay.hCo
  have h4 := hLay.hBc
  have hpow : 2 ^ w₀ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hle
  set R : ℕ → ℝ := fun j => S0.rmem (RB + (entry S0.mem L j).2.2) with hRdef
  have hRep : Rep G B Y wt Lb M (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1)
      (fun j => (entry S0.mem L j).2.2) R :=
    repOfL hR wt R (fun j _ h => hwt ⟨_, h⟩)
  have hidm : ∀ j < M, (entry S0.mem L j).2.2 < m := fun j hj => hRep.idlt j hj
  have hU : ∀ j < M, (entry S0.mem L j).1 < n' ∧ (entry S0.mem L j).2.1 < n' := fun j hj => by
    have e1 := hRep.hu j hj; have e2 := hRep.hv j hj
    rw [e1, e2]; exact ⟨hLb _, hLb _⟩
  -- stage 1: the adaptor
  have t1 := adapt_triple (w := w) (p := p) (ω := ω) (L := L) (A := A) (RB := RB) (M := M) S0
    (by omega) (by omega) (Or.inr (by omega)) hRB
    (fun k hk => by have := hidm k hk; omega)
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := 366 * n' + 1280 * M + 160)
    fun S1 hS1 => ?_)) (by omega)
  obtain ⟨hE1, hF1, hR1, hP1⟩ := hS1
  -- stage 2: load the Borůvka registers
  have t2 := setK_triple (w := w) (p := p) (ω := ω) (bRegs n' M Bc Bb Co A) S1
    (fun x hx => by
      simp only [bRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
  refine triple_cost_mono (triple_seq (triple_cost_mono (B' := 22) t2 (by simp [bRegs]))
    (Boruvka.lift (B := 366 * n' + 1280 * M + 137) fun S2 hS2 => ?_)) (by omega)
  subst hS2
  -- stage 3: the Borůvka step on the list graph
  have hBase : Boruvka.Base n' M Bc Bb Co A
      { S1 with regs := regsK S1.regs (bRegs n' M Bc Bb Co A) } := by
    simp [Boruvka.Base, regsK, bRegs, Function.update]
  have h9 : ({ S1 with regs := regsK S1.regs (bRegs n' M Bc Bb Co A) } : State).regs 9 < 2 ^ w₀ := by
    simp [regsK, bRegs, Function.update]
  have hE : ∀ j : Fin M,
      ({ S1 with regs := regsK S1.regs (bRegs n' M Bc Bb Co A) } : State).mem (A + 2 * j) =
        ((listG n' M hn (fun j => (entry S0.mem L j).1)
          (fun j => (entry S0.mem L j).2.1)).ends j).1 ∧
      ({ S1 with regs := regsK S1.regs (bRegs n' M Bc Bb Co A) } : State).mem (A + 2 * j + 1) =
        ((listG n' M hn (fun j => (entry S0.mem L j).1)
          (fun j => (entry S0.mem L j).2.1)).ends j).2 := fun j => by
    obtain ⟨a, b, -⟩ := hE1 j j.2
    simp only [listG]
    rw [Nat.mod_eq_of_lt (hU j j.2).1, Nat.mod_eq_of_lt (hU j j.2).2]
    exact ⟨a, b⟩
  have hRm : ∀ j : Fin M,
      ({ S1 with regs := regsK S1.regs (bRegs n' M Bc Bb Co A) } : State).rmem j = R j :=
    fun j => (hE1 j j.2).2.2
  have t3 := stepP (w := w) (p := p) (ω := ω) (G' := listG n' M hn (fun j => (entry S0.mem L j).1)
    (fun j => (entry S0.mem L j).2.1)) (R := R) hle hLay _ hBase hE hRm h9
  refine triple_cost_mono (triple_seq t3
    (Boruvka.lift (B := 188 * M + 33) fun S3 hS3 => ?_)) (by omega)
  obtain ⟨hFH, hm3, hr3, hp3⟩ := hS3
  have hm30 : ∀ x, 2 ^ w₀ ≤ x → S3.mem x = S0.mem x := fun x hx => by
    rw [hm3 x hx]; exact hF1 x (Or.inr (by omega))
  have hent3 : ∀ j, entry S3.mem L j = entry S0.mem L j := fun j => by
    simp only [entry, ad]
    rw [hm30 _ (by omega), hm30 _ (by omega), hm30 _ (by omega)]
  -- stage 4: record the selection
  have hsel : ∀ k < M, (S3.mem (4 * k) ≠ S3.mem (4 * k + 1) ↔
      ((fun j => (entry S0.mem L j).1) k ≠ (fun j => (entry S0.mem L j).2.1) k ∧
        (Boruvka.bestP (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) R M
            ((fun j => (entry S0.mem L j).1) k) = k + 1 ∨
          Boruvka.bestP (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) R M
            ((fun j => (entry S0.mem L j).2.1) k) = k + 1))) := fun k hk => by
    have h := BoruvkaMSF.sel_iff_H hFH.2 ⟨k, hk⟩
    simp only at h
    rw [Ne, h, not_not]
    simp only [Boruvka.sel, mem_filter, mem_univ, true_and]
    exact selP_listG (fun j hj => hU j hj) hk
  have t4 := rec_triple (w := w) (p := p) (ω := ω) (L := L) (FL := FL) (M := M) S3
    (by omega) (by omega) hLF (by omega)
    (fun k hk => by rw [hent3]; have := hidm k hk; omega) hsel
  refine triple_cost_mono (triple_seq t4
    (Boruvka.lift (B := M * 124 + 20) fun S4 hS4 => ?_)) (by omega)
  obtain ⟨hfl4, hlo4, hr4, hp4⟩ := hS4
  -- stage 5: contraction
  obtain ⟨c, π, -, hlab, hsurj, hπ, -⟩ := hFH.1
  have hlab' := lab_new hRep hw hLb hn π hπ
  have hm40 : ∀ x, 2 ^ w₀ ≤ x → x < FL → S4.mem x = S0.mem x := fun x hx hxF => by
    rw [hlo4 x hxF]; exact hm30 x hx
  have hR4 : RepL G B Y Lb (listAt S4.mem L M) := by
    rw [listAt_congr (m2 := S0.mem) (fun i hi t ht => by
      unfold ad; exact hm40 _ (by omega) (by omega))]
    exact hR
  have hu5 : ∀ j < M, S4.mem (ad L j 0) < n ∧ S4.mem (ad L j 1) < n := fun j hj => by
    rw [hm40 _ (by unfold ad; omega) (by unfold ad; omega),
      hm40 _ (by unfold ad; omega) (by unfold ad; omega)]
    exact ⟨by have := (hU j hj).1; simp only [entry] at this; omega,
      by have := (hU j hj).2; simp only [entry] at this; omega⟩
  have hPL : ∀ x, (fun x => ((π (piL Lb hLb x) : Fin c) : ℕ)) x = S4.mem (Bc + Lb x) := fun x => by
    have hb := hLb x
    rw [hlo4 _ (by omega)]
    exact (hlab (piL Lb hLb x)).symm
  have t5 := compStage (w := w) (p := p) (ω := ω) (n := n) (M := M) (L := L) (P := Bc) (O := O)
    (G := G) (B := B) (Y := Y) (S := KKTRec.boruvkaSel G wt B Y) (Lb := Lb)
    (L' := fun x => ((π (piL Lb hLb x) : Fin c) : ℕ)) S4 hOw (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl hBcO) hu5 hR4 hlab' hPL
  refine triple_conseq t5 (fun _ h => h) (fun o st hst => ?_) le_rfl
  obtain ⟨ho, hrep5, hfr5, hr5, hp5⟩ := hst
  refine ⟨ho, fun e => ?_, ⟨c, ?_, _, fun x => (π _).2, hrep5⟩, fun x hx hx1 hx2 => ?_,
    fun x hx => ?_, ?_⟩
  · have he := e.2
    rw [hfr5 _ (Or.inl (by omega)), hfl4 e]
    unfold recFlag
    have key : (∃ j < M, ((fun j => (entry S0.mem L j).1) j ≠ (fun j => (entry S0.mem L j).2.1) j ∧
        (Boruvka.bestP (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) R M
            ((fun j => (entry S0.mem L j).1) j) = j + 1 ∨
          Boruvka.bestP (fun j => (entry S0.mem L j).1) (fun j => (entry S0.mem L j).2.1) R M
            ((fun j => (entry S0.mem L j).2.1) j) = j + 1)) ∧
          (entry S3.mem L j).2.2 = (e : ℕ)) ↔ e ∈ KKTRec.boruvkaSel G wt B Y := by
      simp only [hent3]
      exact exists_sel_iff hRep hw e
    by_cases hs : e ∈ KKTRec.boruvkaSel G wt B Y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (key.2 hs)), ite_eq_left_of_eq_true _ _ (eq_true hs)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hs (key.1 h))),
        ite_eq_right_of_eq_false _ _ (eq_false hs)]
      exact hm30 _ (by omega)
  · simpa using Fintype.card_le_of_surjective π hsurj
  · rw [hfr5 x hx2]
    rcases hx1 with hx1 | hx1
    · exact hm40 x hx hx1
    · have hf := hfl4 (x - FL)
      rw [show FL + (x - FL) = x by omega] at hf
      rw [hf]
      unfold recFlag
      rw [ite_eq_right_of_eq_false]
      · show S3.mem (FL + (x - FL)) = _
        rw [show FL + (x - FL) = x by omega]; exact hm30 x hx
      · refine eq_false ?_
        rintro ⟨j, hj, -, hid⟩
        simp only [hent3] at hid
        have := hidm j hj; omega
  · rw [hr5, hr4, hr3]; exact hR1 x hx
  · rw [hp5, hp4, hp3]; exact hP1

end Round

end

end ExactMinCut.Model.Programs.KKTNode

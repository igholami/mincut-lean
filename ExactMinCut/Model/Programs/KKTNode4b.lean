import Mathlib
import ExactMinCut.Model.Programs.KKTNode5

/-!
# Compacted-list KKT node, part 4b: Borůvka rounds with a bound on the *listed* labels only

`KKTNode4.round1_triple` and `KKTNode5.round2R_triple` require the ghost labelling of the node to
satisfy `Lb x < n'` for **every** vertex. After the 0-based renumbering (`KKTRenum0`), only the
labels that appear in the list are below the label count `c`; the components the list never
touches keep ghost labels `≥ c`. The Borůvka step on the list graph only sees listed labels, so
this file restates the rounds with the hypothesis

  `ListLT l n'` : every listed triple has both labels `< n'`,

keeping `RepL` (whose labelling is constrained by `lab` for all vertices, but only bounded on the
listed labels).

**Results.**

* `ListLT`, `ListLT.mono`, `RepL.listLT_of_lab` (an all-vertex bound gives a listed bound).
* `qjoined_big`: in the quotient by the node labels, a path through selected edges cannot reach a
  label `≥ n'` from a different label (selected edges have listed, hence small, ends).
* `joined_listN`: connectivity in the quotient through selected edges, between labels `< n'`, is
  connectivity in the list graph through the corresponding indices.
* `sel_listGT`: the Borůvka selection on the list graph, under the listed bound.
* `newLab`, `labT`: the child's ghost labelling — `π ∘ label` on labels `< n'`, and `c + label`
  on the untouched ones — labels exactly the components of `B ∪ boruvkaSel`.
* `RepL.compactT`, `compStageT`: contraction needs the relabelling table only on labels `< n'`.
* `RepL.childLT`: the child's listed labels are `< c`.
* `round1T_triple`, `round1RT_triple`, `round2RT_triple`: one and two rounds with the listed bound
  as hypothesis and conclusion (the child list has listed labels `< c ≤ n'`).

The 0-based renumbering `KKTRenum0.renum0ProgR_triple` produces exactly the hypotheses used here:
`RepL` for the node and `ListLT` with bound `c` (register 200).
-/

namespace ExactMinCut.Model.Programs.KKTNode

open ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Model.Programs Finset
open ExactMinCut.Model.Programs.KKTMachine (Disj)

noncomputable section

/-- Every listed triple has both labels below `k`. -/
def ListLT (l : List (ℕ × ℕ × ℕ)) (k : ℕ) : Prop := ∀ t ∈ l, t.1 < k ∧ t.2.1 < k

lemma ListLT.mono {l : List (ℕ × ℕ × ℕ)} {a b : ℕ} (h : ListLT l a) (hab : a ≤ b) :
    ListLT l b := fun t ht => ⟨lt_of_lt_of_le (h t ht).1 hab, lt_of_lt_of_le (h t ht).2 hab⟩

section Touched

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)}

/-- An all-vertex label bound gives the listed bound. -/
lemma RepL.listLT_of_lab {B Y : Finset (Fin m)} {L : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)} {k : ℕ}
    (hR : RepL G B Y L l) (hL : ∀ x, L x < k) : ListLT l k := fun t ht => by
  have h := hR.idlt t ht
  obtain ⟨e1, e2⟩ := hR.ends t ht h
  rw [e1, e2]; exact ⟨hL _, hL _⟩

variable {B Y : Finset (Fin m)} {w : Fin m → ℝ} {Lb : Fin n → ℕ} {M n' : ℕ} {u v id : ℕ → ℕ}
  {R : ℕ → ℝ}

/-- A listed non-loop edge has labels below the listed bound. -/
lemma rep_lab_lt (hR : Rep G B Y w Lb M u v id R) (hU : ∀ j < M, u j < n' ∧ v j < n')
    (e : Fin m) (he : e ∈ Y ∧ Lb (G.ends e).1 ≠ Lb (G.ends e).2) :
    Lb (G.ends e).1 < n' ∧ Lb (G.ends e).2 < n' := by
  obtain ⟨j, hj, hje⟩ := (hR.cover e).1 he
  have hid : (⟨id j, hR.idlt j hj⟩ : Fin m) = e := Fin.ext hje
  have h1 := hR.hu j hj
  have h2 := hR.hv j hj
  rw [hid] at h1 h2
  rw [← h1, ← h2]; exact hU j hj

/-- A finite label range containing the labels and `n'`. -/
def labK (Lb : Fin n → ℕ) (n' : ℕ) : ℕ := max (univ.sup Lb + 1) n'

lemma lb_lt_labK (Lb : Fin n → ℕ) (n' : ℕ) (x : Fin n) : Lb x < labK Lb n' :=
  lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := Lb) (mem_univ x))) (le_max_left _ _)

lemma le_labK (Lb : Fin n → ℕ) (n' : ℕ) : n' ≤ labK Lb n' := le_max_right _ _

/-- The labels as vertices of a finite type. -/
def piK (Lb : Fin n → ℕ) (n' : ℕ) (x : Fin n) : Fin (labK Lb n') := ⟨Lb x, lb_lt_labK Lb n' x⟩

lemma piK_iff (hlab : ∀ x y, Lb x = Lb y ↔ G.Joined B x y) (a b : Fin n) :
    piK Lb n' a = piK Lb n' b ↔ G.Joined B a b := by
  rw [← hlab]; simp [piK, Fin.ext_iff]

/-- **Big labels are isolated.** In the quotient by the node labels, through edges that are
listed non-loops, a label `≥ n'` is joined only to itself. -/
lemma qjoined_big (hR : Rep G B Y w Lb M u v id R) (hU : ∀ j < M, u j < n' ∧ v j < n')
    {S : Finset (Fin m)} (hS : ∀ e ∈ S, e ∈ Y ∧ Lb (G.ends e).1 ≠ Lb (G.ends e).2)
    {a b : Fin (labK Lb n')} (h : (G.quotient (piK Lb n')).Joined S a b) (hb : n' ≤ (b : ℕ)) :
    a = b := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨y, -, e, he, hends⟩
  · exact h.symm
  · exfalso
    obtain ⟨hl1, hl2⟩ := rep_lab_lt hR hU e (hS e he)
    simp only [Multigraph.quotient, piK, Prod.mk.injEq, Fin.ext_iff] at hends
    rcases hends with ⟨-, h2⟩ | ⟨h1, -⟩ <;> omega

/-- **Connectivity through listed edges, between small labels.** -/
theorem joined_listN (hR : Rep G B Y w Lb M u v id R) (hU : ∀ j < M, u j < n' ∧ v j < n')
    (hn : 0 < n') {S : Finset (Fin m)}
    (hS : ∀ e ∈ S, e ∈ Y ∧ Lb (G.ends e).1 ≠ Lb (G.ends e).2) (a b : Fin n') :
    (G.quotient (piK Lb n')).Joined S (Fin.castLE (le_labK Lb n') a)
        (Fin.castLE (le_labK Lb n') b) ↔
      (listG n' M hn u v).Joined
        (univ.filter fun j : Fin M => (⟨id j, hR.idlt j j.2⟩ : Fin m) ∈ S) a b := by
  have hends : ∀ j : Fin M, (listG n' M hn u v).ends j =
      (⟨u j, (hU j j.2).1⟩, ⟨v j, (hU j j.2).2⟩) := fun j => by
    simp only [listG, Nat.mod_eq_of_lt (hU j j.2).1, Nat.mod_eq_of_lt (hU j j.2).2]
  constructor
  · intro h
    have key : ∀ z, (G.quotient (piK Lb n')).Joined S (Fin.castLE (le_labK Lb n') a) z →
        ∀ hz : (z : ℕ) < n',
        (listG n' M hn u v).Joined
          (univ.filter fun j : Fin M => (⟨id j, hR.idlt j j.2⟩ : Fin m) ∈ S) a ⟨z, hz⟩ := by
      intro z hz'
      induction hz' with
      | refl =>
        intro hz
        have : (⟨((Fin.castLE (le_labK Lb n') a : Fin (labK Lb n')) : ℕ), hz⟩ : Fin n') = a :=
          Fin.ext rfl
        rw [this]; exact Section08.joined_refl _ _ _
      | tail _ hstep ih =>
        rename_i y z' _
        intro hz
        obtain ⟨e, he, hee⟩ := hstep
        obtain ⟨j, hj, hje⟩ := (hR.cover e).1 (hS e he)
        have hid : (⟨id j, hR.idlt j hj⟩ : Fin m) = e := Fin.ext hje
        have h1 := hR.hu j hj
        have h2 := hR.hv j hj
        rw [hid] at h1 h2
        simp only [Multigraph.quotient, piK, Prod.mk.injEq, Fin.ext_iff] at hee
        have hUj := hU j hj
        have hy : (y : ℕ) < n' := by rcases hee with h | h <;> omega
        refine Relation.ReflTransGen.tail (ih hy) ⟨⟨j, hj⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · have : (⟨id (⟨j, hj⟩ : Fin M), hR.idlt _ (⟨j, hj⟩ : Fin M).2⟩ : Fin m) = e :=
            Fin.ext hje
          rw [this]; exact he
        · rw [hends ⟨j, hj⟩]
          simp only [Prod.mk.injEq, Fin.mk.injEq]
          omega
    exact key (Fin.castLE (le_labK Lb n') b) h b.2
  · intro h
    refine Relation.ReflTransGen.lift (Fin.castLE (le_labK Lb n')) (fun x y hxy => ?_) _ _ h
    obtain ⟨j, hj, hee⟩ := hxy
    rw [hends j] at hee
    refine ⟨⟨id j, hR.idlt j j.2⟩, (mem_filter.1 hj).2, ?_⟩
    have h1 := hR.hu j j.2
    have h2 := hR.hv j j.2
    simp only [Multigraph.quotient, piK, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE]
    simp only [Prod.mk.injEq, Fin.ext_iff] at hee
    omega

/-- **The list graph's Borůvka selection**, under the listed bound. -/
theorem sel_listGT (hR : Rep G B Y w Lb M u v id R) (hw : Function.Injective w)
    (hU : ∀ j < M, u j < n' ∧ v j < n') (hn : 0 < n') :
    Boruvka.sel (listG n' M hn u v) R =
      univ.filter fun j : Fin M =>
        (⟨id j, hR.idlt j j.2⟩ : Fin m) ∈ KKTRec.boruvkaSel G w B Y := by
  ext j
  simp only [Boruvka.sel, mem_filter, mem_univ, true_and]
  rw [selP_listG hU j.2]
  exact list_sel_iff hR hw j j.2

/-- The child's ghost labelling: `π ∘ label` on small labels, `c + label` on the untouched ones. -/
def newLab (Lb : Fin n → ℕ) (n' c : ℕ) (π : Fin n' → Fin c) (x : Fin n) : ℕ :=
  if h : Lb x < n' then (π ⟨Lb x, h⟩ : ℕ) else c + Lb x

/-- **The child labelling labels the components of `B ∪ boruvkaSel`.** -/
theorem labT (hR : Rep G B Y w Lb M u v id R) (hw : Function.Injective w)
    (hU : ∀ j < M, u j < n' ∧ v j < n') (hn : 0 < n') {c : ℕ} (π : Fin n' → Fin c)
    (hπ : ∀ a b, π a = π b ↔ (listG n' M hn u v).Joined (Boruvka.sel (listG n' M hn u v) R) a b)
    (x y : Fin n) :
    newLab Lb n' c π x = newLab Lb n' c π y ↔ G.Joined (B ∪ KKTRec.boruvkaSel G w B Y) x y := by
  have hS : ∀ e ∈ KKTRec.boruvkaSel G w B Y, e ∈ Y ∧ Lb (G.ends e).1 ≠ Lb (G.ends e).2 :=
    fun e he => by
      obtain ⟨h1, h2, -⟩ := (KKTMachine.mem_boruvkaSel_iff hR.lab w Y e).1 he
      exact ⟨h1, h2⟩
  have hQ : ∀ a b, G.Joined (B ∪ KKTRec.boruvkaSel G w B Y) a b ↔
      (G.quotient (piK Lb n')).Joined (KKTRec.boruvkaSel G w B Y) (piK Lb n' a)
        (piK Lb n' b) := fun a b => by
    rw [union_comm]; exact joined_quotient_iff (piK_iff hR.lab) a b
  have hv : ∀ a, ((piK Lb n' a : Fin (labK Lb n')) : ℕ) = Lb a := fun _ => rfl
  unfold newLab
  by_cases hx : Lb x < n' <;> by_cases hy : Lb y < n'
  · have ex : piK Lb n' x = Fin.castLE (le_labK Lb n') ⟨Lb x, hx⟩ := Fin.ext rfl
    have ey : piK Lb n' y = Fin.castLE (le_labK Lb n') ⟨Lb y, hy⟩ := Fin.ext rfl
    simp only [hx, hy, ↓reduceDIte]
    rw [← Fin.ext_iff, hπ, sel_listGT hR hw hU hn, hQ, ex, ey,
      joined_listN hR hU hn hS ⟨Lb x, hx⟩ ⟨Lb y, hy⟩]
  · simp only [hx, hy, ↓reduceDIte]
    rw [hQ]
    constructor
    · intro h; have := (π ⟨Lb x, hx⟩).2; omega
    · intro h
      have := congrArg Fin.val (qjoined_big hR hU hS h (by rw [hv]; omega))
      rw [hv, hv] at this; omega
  · simp only [hx, hy, ↓reduceDIte]
    constructor
    · intro h; have := (π ⟨Lb y, hy⟩).2; omega
    · intro h
      have h' := (hQ y x).1 (Section08.joined_symm _ h)
      have := congrArg Fin.val (qjoined_big hR hU hS h' (by rw [hv]; omega))
      rw [hv, hv] at this; omega
  · simp only [hx, hy, ↓reduceDIte]
    rw [hQ]
    constructor
    · intro h
      have : piK Lb n' x = piK Lb n' y := Fin.ext (by rw [hv, hv]; omega)
      rw [this]; exact Section08.joined_refl _ _ _
    · intro h
      have := congrArg Fin.val (qjoined_big hR hU hS h (by rw [hv]; omega))
      rw [hv, hv] at this; omega

/-- **Contraction needs the relabelling only on listed labels.** -/
theorem RepL.compactT {B Y S : Finset (Fin m)} {L L' : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y L l) (hlt : ListLT l n')
    (hlab' : ∀ x y, L' x = L' y ↔ G.Joined (B ∪ S) x y) {P : ℕ → ℕ}
    (hP : ∀ x, L x < n' → L' x = P (L x)) : RepL G (B ∪ S) (Y \ S) L' (compactL P l) := by
  have hBS : ∀ x y, L x = L y → L' x = L' y := fun x y h =>
    (hlab' x y).2 (Section08.joined_mono G subset_union_left ((hR.lab x y).1 h))
  have hSl : ∀ e ∈ S, L' (G.ends e).1 = L' (G.ends e).2 := fun e he =>
    (hlab' _ _).2 (Section08.joined_of_mem G (mem_union_right _ he))
  refine ⟨hlab', fun t' ht' => ?_, ?_, fun t' ht' h => ?_, fun e => ?_⟩
  · obtain ⟨t, ht, -, rfl⟩ := mem_compactL.1 ht'
    exact hR.idlt t ht
  · rw [compactL_eq, List.map_map]
    have : ((fun t : ℕ × ℕ × ℕ => t.2.2) ∘ fun t : ℕ × ℕ × ℕ => (P t.1, P t.2.1, t.2.2)) =
        fun t : ℕ × ℕ × ℕ => t.2.2 := rfl
    rw [this]
    exact hR.nodup.sublist (List.filter_sublist.map _)
  · obtain ⟨t, ht, -, rfl⟩ := mem_compactL.1 ht'
    obtain ⟨e1, e2⟩ := hR.ends t ht h
    have b1 : L (G.ends ⟨t.2.2, h⟩).1 < n' := by rw [← e1]; exact (hlt t ht).1
    have b2 : L (G.ends ⟨t.2.2, h⟩).2 < n' := by rw [← e2]; exact (hlt t ht).2
    exact ⟨by rw [hP _ b1, ← e1], by rw [hP _ b2, ← e2]⟩
  · constructor
    · rintro ⟨hY, hne⟩
      have hYS := (mem_sdiff.1 hY).1
      have hne0 : L (G.ends e).1 ≠ L (G.ends e).2 := fun h => hne (hBS _ _ h)
      obtain ⟨t, ht, hte⟩ := (hR.cover e).1 ⟨hYS, hne0⟩
      have hlt0 := hR.idlt t ht
      obtain ⟨e1, e2⟩ := hR.ends t ht hlt0
      have hee : (⟨t.2.2, hlt0⟩ : Fin m) = e := Fin.ext hte
      rw [hee] at e1 e2
      have b1 : L (G.ends e).1 < n' := by rw [← e1]; exact (hlt t ht).1
      have b2 : L (G.ends e).2 < n' := by rw [← e2]; exact (hlt t ht).2
      refine ⟨_, mem_compactL.2 ⟨t, ht, ?_, rfl⟩, hte⟩
      rw [e1, e2, ← hP _ b1, ← hP _ b2]; exact hne
    · rintro ⟨t', ht', hte⟩
      obtain ⟨t, ht, hc, rfl⟩ := mem_compactL.1 ht'
      have hlt0 := hR.idlt t ht
      obtain ⟨e1, e2⟩ := hR.ends t ht hlt0
      have hee : (⟨t.2.2, hlt0⟩ : Fin m) = e := Fin.ext hte
      rw [hee] at e1 e2
      have b1 : L (G.ends e).1 < n' := by rw [← e1]; exact (hlt t ht).1
      have b2 : L (G.ends e).2 < n' := by rw [← e2]; exact (hlt t ht).2
      have hne' : L' (G.ends e).1 ≠ L' (G.ends e).2 := by
        rw [hP _ b1, hP _ b2, ← e1, ← e2]; exact hc
      have hold := (hR.cover e).2 ⟨t, ht, hte⟩
      exact ⟨mem_sdiff.2 ⟨hold.1, fun hS => hne' (hSl e hS)⟩, hne'⟩

/-- **The child's listed labels are small.** -/
theorem RepL.childLT {B Y S : Finset (Fin m)} {Lb L' : Fin n → ℕ} {l l' : List (ℕ × ℕ × ℕ)}
    {c : ℕ} (hR : RepL G B Y Lb l) (hlt : ListLT l n')
    (hR' : RepL G (B ∪ S) (Y \ S) L' l') (hL' : ∀ x, Lb x < n' → L' x < c) : ListLT l' c := by
  intro t' ht'
  have h := hR'.idlt t' ht'
  obtain ⟨e1, e2⟩ := hR'.ends t' ht' h
  obtain ⟨hY, hne⟩ := (hR'.cover ⟨t'.2.2, h⟩).2 ⟨t', ht', rfl⟩
  have hne0 : Lb (G.ends ⟨t'.2.2, h⟩).1 ≠ Lb (G.ends ⟨t'.2.2, h⟩).2 := fun hh =>
    hne ((hR'.lab _ _).2 (Section08.joined_mono G subset_union_left ((hR.lab _ _).1 hh)))
  obtain ⟨t, ht, hte⟩ := (hR.cover ⟨t'.2.2, h⟩).1 ⟨(mem_sdiff.1 hY).1, hne0⟩
  have hlt0 := hR.idlt t ht
  obtain ⟨f1, f2⟩ := hR.ends t ht hlt0
  have hee : (⟨t.2.2, hlt0⟩ : Fin m) = ⟨t'.2.2, h⟩ := Fin.ext hte
  rw [hee] at f1 f2
  have b1 : Lb (G.ends ⟨t'.2.2, h⟩).1 < n' := by rw [← f1]; exact (hlt t ht).1
  have b2 : Lb (G.ends ⟨t'.2.2, h⟩).2 < n' := by rw [← f2]; exact (hlt t ht).2
  rw [e1, e2]
  exact ⟨hL' _ b1, hL' _ b2⟩

end Touched

/-! ### The contraction stage with a listed bound -/

section StageT

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

theorem compStageT {n m M L P O n' : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y S : Finset (Fin m)}
    {Lb L' : Fin n → ℕ} (S0 : State) (hO : O + 3 * M + 3 < 2 ^ w) (hL : L + 3 * M + 3 < 2 ^ w)
    (hP : P + n < 2 ^ w) (dLO : KKTMachine.Disj L (3 * M) O (3 * M))
    (dPO : KKTMachine.Disj P n O (3 * M))
    (hu : ∀ j < M, S0.mem (ad L j 0) < n ∧ S0.mem (ad L j 1) < n)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hlt : ListLT (listAt S0.mem L M) n')
    (hlab' : ∀ x y, L' x = L' y ↔ G.Joined (B ∪ S) x y)
    (hPL : ∀ x, Lb x < n' → L' x = S0.mem (P + Lb x)) :
    Triple w p ω (· = S0) (compList L P O M)
      (fun o st => o = .normal ∧
        RepL G (B ∪ S) (Y \ S) L' (listAt st.mem O (st.regs 57)) ∧
        (∀ x, (x < O ∨ O + 3 * M ≤ x) → st.mem x = S0.mem x) ∧ st.rmem = S0.rmem ∧
        st.pos = S0.pos)
      (M * 124 + 20) := by
  have h := compList_triple (w := w) (p := p) (ω := ω) S0 hO hL hP dLO dPO hu
  refine triple_conseq h (fun _ hx => hx) (fun o st hst => ?_) le_rfl
  obtain ⟨ho, -, hlist, hfr, hr, hpos⟩ := hst
  refine ⟨ho, ?_, hfr, hr, by simpa using hpos⟩
  rw [hlist]
  have hc := hR.compactT hlt hlab' (P := fun x => S0.mem (P + x)) hPL
  have heq : (List.range M).filterMap (fun j =>
      if S0.mem (P + S0.mem (ad L j 0)) ≠ S0.mem (P + S0.mem (ad L j 1))
      then some (relab S0.mem L P j) else none) =
      compactL (fun x => S0.mem (P + x)) (listAt S0.mem L M) := by
    rw [listAt, compactL, ← range_filterMap_eq (fun j => entry S0.mem L j)]
    rfl
  rw [heq]; exact hc

end StageT

/-! ### One round with a listed bound -/

section RoundT

variable {w : ℕ} {p : Program} {ω : ℕ → Bool}

/-- **One Borůvka round, listed bound.** As `round1_triple`, with `hLb : ∀ x, Lb x < n'`
replaced by the listed bound `ListLT`, and the child list's listed labels `< c ≤ n'`. -/
theorem round1T_triple {n m M n' L A RB Bc Bb Co FL O w₀ : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y : Finset (Fin m)} {wt : Fin m → ℝ} {Lb : Fin n → ℕ} (S0 : State)
    (hn : 0 < n') (hn'n : n' ≤ n) (hLay : Boruvka.Lay w₀ n' M Bc Bb Co A) (hle : w₀ ≤ w)
    (hLhi : 2 ^ w₀ ≤ L) (hLF : L + 3 * M ≤ FL) (hFO : FL + m ≤ O) (hBcO : Bc + n ≤ O)
    (hOw : O + 3 * M + 3 < 2 ^ w) (hRB : M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLt : ListLT (listAt S0.mem L M) n')
    (hwt : ∀ e : Fin m, S0.rmem (RB + e) = wt e) (hw : Function.Injective wt) :
    Triple w p ω (· = S0) (round1 n' M L A RB Bc Bb Co FL O)
      (fun o st => o = .normal ∧
        (∀ e : Fin m, st.mem (FL + e) =
          if e ∈ KKTRec.boruvkaSel G wt B Y then 1 else S0.mem (FL + e)) ∧
        (∃ c, c ≤ n' ∧ ∃ L' : Fin n → ℕ,
          RepL G (B ∪ KKTRec.boruvkaSel G wt B Y) (Y \ KKTRec.boruvkaSel G wt B Y) L'
            (listAt st.mem O (st.regs 57)) ∧ ListLT (listAt st.mem O (st.regs 57)) c) ∧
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
  have hU : ∀ j < M, (entry S0.mem L j).1 < n' ∧ (entry S0.mem L j).2.1 < n' := fun j hj =>
    hLt _ (entry_mem_listAt hj)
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
  have hlab' := labT hRep hw hU hn π hπ
  have hm40 : ∀ x, 2 ^ w₀ ≤ x → x < FL → S4.mem x = S0.mem x := fun x hx hxF => by
    rw [hlo4 x hxF]; exact hm30 x hx
  have hlist4 : listAt S4.mem L M = listAt S0.mem L M :=
    listAt_congr (fun i hi t ht => by unfold ad; exact hm40 _ (by omega) (by omega))
  have hR4 : RepL G B Y Lb (listAt S4.mem L M) := by rw [hlist4]; exact hR
  have hLt4 : ListLT (listAt S4.mem L M) n' := by rw [hlist4]; exact hLt
  have hu5 : ∀ j < M, S4.mem (ad L j 0) < n ∧ S4.mem (ad L j 1) < n := fun j hj => by
    rw [hm40 _ (by unfold ad; omega) (by unfold ad; omega),
      hm40 _ (by unfold ad; omega) (by unfold ad; omega)]
    exact ⟨by have := (hU j hj).1; simp only [entry] at this; omega,
      by have := (hU j hj).2; simp only [entry] at this; omega⟩
  have hPL : ∀ x, Lb x < n' → newLab Lb n' c π x = S4.mem (Bc + Lb x) := fun x hb => by
    simp only [newLab, hb, ↓reduceDIte]
    rw [hlo4 _ (by omega)]
    exact (hlab ⟨Lb x, hb⟩).symm
  have t5 := compStageT (w := w) (p := p) (ω := ω) (n := n) (M := M) (L := L) (P := Bc) (O := O)
    (G := G) (B := B) (Y := Y) (S := KKTRec.boruvkaSel G wt B Y) (Lb := Lb)
    (L' := newLab Lb n' c π) S4 hOw (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl hBcO) hu5 hR4 hLt4 hlab' hPL
  refine triple_conseq t5 (fun _ h => h) (fun o st hst => ?_) le_rfl
  obtain ⟨ho, hrep5, hfr5, hr5, hp5⟩ := hst
  have hLnew : ∀ x, Lb x < n' → newLab Lb n' c π x < c := fun x hb => by
    simp only [newLab, hb, ↓reduceDIte]; exact (π _).2
  refine ⟨ho, fun e => ?_, ⟨c, ?_, _, hrep5, RepL.childLT hR hLt hrep5 hLnew⟩,
    fun x hx hx1 hx2 => ?_, fun x hx => ?_, ?_⟩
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

/-- `round1R` (sizes in registers) with the listed bound. -/
theorem round1RT_triple {n m M n' L A RB Bc Bb Co FL O w₀ : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y : Finset (Fin m)} {wt : Fin m → ℝ} {Lb : Fin n → ℕ} (S0 : State)
    (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hn : 0 < n') (hn'n : n' ≤ n) (hLay : Boruvka.Lay w₀ n' M Bc Bb Co A) (hle : w₀ ≤ w)
    (hLhi : 2 ^ w₀ ≤ L) (hLF : L + 3 * M ≤ FL) (hFO : FL + m ≤ O) (hBcO : Bc + n ≤ O)
    (hOw : O + 3 * M + 3 < 2 ^ w) (hRB : M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLt : ListLT (listAt S0.mem L M) n')
    (hwt : ∀ e : Fin m, S0.rmem (RB + e) = wt e) (hw : Function.Injective wt) :
    Triple w p ω (· = S0) (round1R L A RB Bc Bb Co FL O)
      (fun o st => o = .normal ∧ ((∀ e : Fin m, st.mem (FL + e) =
          if e ∈ KKTRec.boruvkaSel G wt B Y then 1 else S0.mem (FL + e)) ∧
        (∃ c, c ≤ n' ∧ ∃ L' : Fin n → ℕ,
          RepL G (B ∪ KKTRec.boruvkaSel G wt B Y) (Y \ KKTRec.boruvkaSel G wt B Y) L'
            (listAt st.mem O (st.regs 57)) ∧ ListLT (listAt st.mem O (st.regs 57)) c) ∧
        (∀ x, 2 ^ w₀ ≤ x → (x < FL ∨ FL + m ≤ x) → (x < O ∨ O + 3 * M ≤ x) →
          st.mem x = S0.mem x) ∧
        (∀ x, M ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos) ∧
        st.regs 200 = S0.regs 200 ∧ st.regs 201 = S0.regs 201)
      (366 * n' + 1344 * M + 180) := by
  have base := round1T_triple (w := w) (p := p) (ω := ω) S0 hn hn'n hLay hle hLhi hLF hFO hBcO
    hOw hRB hRBw hR hLt hwt hw
  have hnw : n' < 2 ^ w := by omega
  have hMw : M < 2 ^ w := by omega
  exact triple_conseq (triple_keeps S0 (keeps_round1R L A RB Bc Bb Co FL O)
    (triple_of_sim sim_round1 (fun st h => by subst h; exact ⟨h200, h201, hnw, hMw⟩) base))
    (fun _ h => h) (fun o st ⟨⟨ho, a, b, c, d, e⟩, f, g⟩ => ⟨ho, ⟨a, b, c, d, e⟩, f, g⟩) le_rfl

/-- **Two Borůvka rounds, listed bound.** As `round2R_triple`, with the listed bound as
hypothesis and conclusion. -/
theorem round2RT_triple {n m M n' L A RB Bc Bb Co FL O w₀ : ℕ} {G : Multigraph (Fin n) (Fin m)}
    {B Y : Finset (Fin m)} {wt : Fin m → ℝ} {Lb : Fin n → ℕ} (S0 : State)
    (h200 : S0.regs 200 = n') (h201 : S0.regs 201 = M)
    (hn : 0 < n') (hn'n : n' ≤ n) (hLay : ∀ M' ≤ M, Boruvka.Lay w₀ n' M' Bc Bb Co A)
    (hle : w₀ ≤ w) (hLhi : 2 ^ w₀ ≤ L) (hLF : L + 3 * M ≤ FL) (hFO : FL + m ≤ O)
    (hBcO : Bc + n ≤ O) (hOw : O + 3 * M + 3 < 2 ^ w) (hRB : M ≤ RB) (hRBw : RB + m < 2 ^ w)
    (hR : RepL G B Y Lb (listAt S0.mem L M)) (hLt : ListLT (listAt S0.mem L M) n')
    (hwt : ∀ e : Fin m, S0.rmem (RB + e) = wt e) (hw : Function.Injective wt) :
    Triple w p ω (· = S0) (round2R L A RB Bc Bb Co FL O)
      (fun o st => o = .normal ∧
        (∀ e : Fin m, st.mem (FL + e) =
          if e ∈ KKTRec.boruvka2Sel G wt B Y then 1 else S0.mem (FL + e)) ∧
        st.regs 57 ≤ M ∧
        (∃ L' : Fin n → ℕ,
          RepL G (B ∪ KKTRec.boruvka2Sel G wt B Y) (Y \ KKTRec.boruvka2Sel G wt B Y) L'
            (listAt st.mem O (st.regs 57)) ∧ ListLT (listAt st.mem O (st.regs 57)) n') ∧
        (∀ x, 2 ^ w₀ ≤ x → x < FL → (x < L ∨ L + 3 * M ≤ x) → st.mem x = S0.mem x) ∧
        (∀ x, M ≤ x → st.rmem x = S0.rmem x) ∧ st.pos = S0.pos ∧
        st.regs 200 = n')
      (732 * n' + 2792 * M + 500) := by
  have hM0 : M ≤ M := le_rfl
  set S₁ := KKTRec.boruvkaSel G wt B Y with hS₁
  -- round 1
  have t1 := round1RT_triple (w := w) (p := p) (ω := ω) (G := G) (B := B) (Y := Y) (wt := wt)
    (Lb := Lb) S0 h200 h201 hn hn'n (hLay M hM0) hle hLhi hLF hFO hBcO hOw hRB hRBw hR hLt hwt hw
  refine triple_cost_mono (triple_seq t1 (Boruvka.lift (B := 366 * n' + 1448 * M + 300)
    fun S1 hS1 => ?_)) (by omega)
  obtain ⟨⟨hfl1, ⟨c₁, hc₁, L₁, hrep₁, hlt₁⟩, hfr1, hr1, hp1⟩, g200, g201⟩ := hS1
  set M₂ := S1.regs 57 with hM₂
  have hM₂M : M₂ ≤ M := by
    have := RepL.length_le hR hrep₁ subset_union_left sdiff_subset
    simpa [listAt] using this
  -- set the length register
  set S2 : State := { S1 with regs := Function.update S1.regs 201 M₂ } with hS2
  have tA : Triple w p ω (· = S1) (.assign 201 (.reg 57)) (fun o x => o = .normal ∧ x = S2) 2 :=
    CCLin.T_assign (by simp [Expr.eval, hM₂])
  refine triple_cost_mono (triple_seq tA (Boruvka.lift (B := 366 * n' + 1448 * M + 297)
    fun S2' hS2' => ?_)) (by omega)
  subst hS2'
  -- copy the child list back to `L`
  have dOL : Disj O (3 * M₂) L (3 * M₂) := by unfold Disj; omega
  have tC := copyList_triple (w := w) (p := p) (ω := ω) (L := O) (O := L) (M := M₂) S2
    (by simp [hS2]) (by omega) (by omega) dOL
  refine triple_cost_mono (triple_seq tC (Boruvka.lift (B := 366 * n' + 1344 * M + 180)
    fun S3 hS3 => ?_)) (by nlinarith)
  obtain ⟨h57₃, hlist₃, hF3, hR3, hp3, h200₃, h201₃⟩ := hS3
  have hrep₃ : RepL G (B ∪ S₁) (Y \ S₁) L₁ (listAt S3.mem L M₂) := by
    rw [hlist₃]
    exact hrep₁
  have hlt₃ : ListLT (listAt S3.mem L M₂) n' := by
    rw [hlist₃]
    exact hlt₁.mono hc₁
  -- round 2
  have hwt3 : ∀ e : Fin m, S3.rmem (RB + e) = wt e := fun e => by
    rw [hR3]; simp only [hS2]; rw [hr1 _ (by omega)]; exact hwt e
  have t2 := round1RT_triple (w := w) (p := p) (ω := ω) (G := G) (B := B ∪ S₁) (Y := Y \ S₁)
    (wt := wt) (Lb := L₁) S3 (by rw [h200₃]; simp [hS2, g200, h200])
    (by rw [h201₃]; simp [hS2]) hn hn'n (hLay M₂ hM₂M) hle hLhi (by omega) hFO hBcO
    (by omega) (by omega) hRBw hrep₃ hlt₃ hwt3 hw
  refine triple_conseq t2 (fun _ h => h) (fun o st hst => ?_) (by have := hM₂M; omega)
  obtain ⟨ho, ⟨hfl2, ⟨c₂, hc₂, L₂, hrep₂, hlt₂⟩, hfr2, hr2, hp2⟩, f200, f201⟩ := hst
  set S₂ := KKTRec.boruvkaSel G wt (B ∪ S₁) (Y \ S₁) with hS₂
  have e2 : KKTRec.boruvka2Sel G wt B Y = S₁ ∪ S₂ := rfl
  have hM3 : S3.regs 201 = M₂ := by rw [h201₃]; simp [hS2]
  have hlen2 : st.regs 57 ≤ M₂ := by
    have := RepL.length_le hrep₃ hrep₂ subset_union_left sdiff_subset
    simpa [listAt] using this
  refine ⟨ho, fun e => ?_, le_trans hlen2 hM₂M, ⟨L₂, ?_, hlt₂.mono hc₂⟩,
    fun x hx hxF hxL => ?_, fun x hx => ?_, ?_, ?_⟩
  · -- flags
    have he := e.2
    rw [hfl2 e, hF3 _ (Or.inr (by omega))]
    show (if e ∈ S₂ then 1 else S1.mem (FL + e)) = _
    rw [hfl1 e]
    by_cases h2 : e ∈ S₂ <;> by_cases h1 : e ∈ S₁ <;> simp [e2, h1, h2, ← hS₁]
  · rw [e2, ← union_assoc,
      show Y \ (S₁ ∪ S₂) = (Y \ S₁) \ S₂ by ext; simp only [mem_sdiff, mem_union]; tauto]
    exact hrep₂
  · -- memory frame
    rw [hfr2 x hx (Or.inl hxF) (Or.inl (by omega)), hF3 x (by omega)]
    simp only [hS2]
    exact hfr1 x hx (Or.inl hxF) (Or.inl (by omega))
  · rw [hr2 x (by omega), hR3]; simp only [hS2]; exact hr1 x hx
  · rw [hp2, hp3]; simp [hS2, hp1]
  · rw [f200, h200₃]; simp [hS2, g200, h200]

end RoundT

end

end ExactMinCut.Model.Programs.KKTNode

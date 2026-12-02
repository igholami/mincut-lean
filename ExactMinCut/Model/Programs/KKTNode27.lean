import Mathlib
import ExactMinCut.Model.Programs.KKTNode23
import ExactMinCut.Model.Programs.KKTNode26

/-!
# Compacted-list KKT, part 27: the concrete program's expected cost

**The interface.** `KKTNode23.NodeSpecR` gives `post` no access to the node, so a `post` cost
bound must hold for every node; the concrete `post` (appending the returned forest) costs in
proportion to the returned list, which is bounded only through the node. `NodeSpecK` is
`NodeSpecR` with `mid` re-establishing `Kid ℓ x` and `post` receiving it; `run_okK`,
`run_expectedK` are `run_ok`, `run_expected` for it (same proofs, `Kid` carried through the
light recursion by `kid_stab`).

**The node type.** `Nd G`: a node `(B, Y)` with the machine's order `ord` of its list
(duplicate-free, with set `nlSet B Y`). `lstN x` (the child list, in the machine's order) is
`ord` filtered by `nlSet (B₁, Y₁)`; `childL x r` keeps `lstN x` filtered by the coins, `childR x r`
filters by the light set. `compatN`: this is a `KKTNode23.Compat` structure.

**The instance (`nodeSpecN`).** The stages `stages2` of `KKTNode20` satisfy `NodeSpecK` with
`In` = `In2` plus the exact identifier order, `Kid` = `Kid2` plus the child's order, the label
bound `NC ≤ 2|ord| + 1` and `LEN (ℓ + 1) ≤ CLEN ℓ`, `Sel`/`Out` with length bookkeeping, `Fr` =
`Fr2` plus the length cell; stage costs `cpreF N`, `cmidF (min (2N + 1) n) N`, `cpostF N`, `3`
with `N = |ord| = |nlSet B Y|`. The order facts come from `preO_T2`/`midO_T2` (the Borůvka
compaction and the light filter keep the order; the sample is the coin filter at the starting
stream position: `samp_filter`), and a duplicate-free sublist is the filter of its list by its
set (`ids_eq_filter`).

**Main theorem (`kktProg_expected`).** For every bit stream the program `listNode (stages2 m k)
0 D` halts with the maximum spanning tree's identifiers at level 0 within the pointwise bound
`costT … (rd …).1`, whose expectation is at most
`3268 + 2(3a + 6536)(m + n) + 2^{D+1}·3268` with `a = 8800(⌈log₂ n⌉ + 1)`;
`kktProg_expected_log`: if moreover `4^{D−1} ≤ n`, at most
`3268 + 2(3a + 6536)(m + n) + 4n·3268 = O((log n + 1)(m + n))`.
-/

universe u

namespace ExactMinCut.Model.Programs.KKTNode23

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Graph.KKTRec
  ExactMinCut.Graph.KKTCost ExactMinCut.Model.Programs.KKTList ExactMinCut.Model.Programs.KKTNode17
  ExactMinCut.Model.Programs.KKTNode18 ExactMinCut.Model.Programs.KKTCostIface
open ExactMinCut.Model.Programs.KKTNode10 (Stages listNode)

noncomputable section

variable {V : Type*} {E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Multigraph V E} {w : E → ℝ}
variable {X : Type*} {α : X → Finset E × Finset E} {Lst : X → List E}
  {L R : X → (E → Bool) → X}

section RunK

variable {w' : ℕ} {p : Program}

/-- **`NodeSpecR` with the child kept through `mid` and available to `post`**: `mid` also
re-establishes `Kid ℓ x`, and `post` receives it, so that the cost of `post` can depend on the
node `x`. -/
structure NodeSpecK (w' : ℕ) (p : Program) (ω : ℕ → Bool) (G : Multigraph V E) (w : E → ℝ)
    (α : X → Finset E × Finset E) (Lst : X → List E) (L R : X → (E → Bool) → X) (St : Stages)
    (D : ℕ) (cpre cmid cpost cleaf : X → ℕ) where
  In : ℕ → X → State → Prop
  Out : ℕ → Finset E → State → Prop
  Sel : ℕ → Finset E → State → Prop
  Kid : ℕ → X → State → Prop
  Fr : ℕ → State → State → Prop
  fr_trans : ∀ ℓ a b c, Fr ℓ a b → Fr ℓ b c → Fr ℓ a c
  fr_succ : ∀ ℓ a b, Fr (ℓ + 1) a b → Fr ℓ a b
  sel_stab : ∀ ℓ B' a b, Sel ℓ B' a → Fr (ℓ + 1) a b → Sel ℓ B' b
  kid_stab : ∀ ℓ x a b, Kid ℓ x a → Fr (ℓ + 1) a b → Kid ℓ x b
  pre_ok : ∀ ℓ, ℓ < D → ∀ x S0, In ℓ x S0 →
    Triple w' p ω (· = S0) (St.pre ℓ)
      (fun o st => o = .normal ∧ Sel ℓ (boruvka2Sel G w (α x).1 (α x).2) st ∧ Kid ℓ x st ∧
        In (ℓ + 1) (L x (rOf Lst x S0.pos ω)) st ∧ st.pos = S0.pos + (Lst x).length ∧
        Fr ℓ S0 st) (cpre x)
  mid_ok : ∀ ℓ, ℓ < D → ∀ x B' (r : E → Bool) S1, Sel ℓ B' S1 → Kid ℓ x S1 →
    Out (ℓ + 1) (msfOf G w (α (L x r)).1 (α (L x r)).2) S1 →
    Triple w' p ω (· = S1) (St.mid ℓ)
      (fun o st => o = .normal ∧ Sel ℓ B' st ∧ Kid ℓ x st ∧ In (ℓ + 1) (R x r) st ∧
        st.pos = S1.pos ∧
        Fr ℓ S1 st) (cmid x)
  post_ok : ∀ ℓ, ℓ < D → ∀ x B' F S2, Disjoint B' F → Sel ℓ B' S2 → Kid ℓ x S2 →
    Out (ℓ + 1) F S2 →
    Triple w' p ω (· = S2) (St.post ℓ)
      (fun o st => o = .normal ∧ Out ℓ (B' ∪ F) st ∧ st.pos = S2.pos ∧ Fr ℓ S2 st) (cpost x)
  leaf_ok : ∀ x S0, In D x S0 →
    Triple w' p ω (· = S0) (St.leaf D)
      (fun o st => o = .normal ∧ Out D (msfOf G w (α x).1 (α x).2) st ∧ st.pos = S0.pos ∧
        Fr D S0 st) (cleaf x)

variable {ω : ℕ → Bool} {St : Stages} {D : ℕ} {cpre cmid cpost cleaf : X → ℕ}

/-- **The run theorem** (`run_ok` for `NodeSpecK`). For the bit stream `ω`, the recursion halts with the maximum spanning
forest of the node in its output, the stream position at the end position of the reader, and
cost at most the cost of the coin tree the reader reads. -/
theorem run_okK (NS : NodeSpecK w' p ω G w α Lst L R St D cpre cmid cpost cleaf)
    (hc : Compat G w α Lst L R) (hw : Function.Injective w) :
    ∀ d ℓ, ℓ + d = D → ∀ (x : X) (S0 : State), Disjoint (α x).1 (α x).2 → NS.In ℓ x S0 →
      Triple w' p ω (· = S0) (listNode St ℓ d)
        (fun o st => o = .normal ∧ NS.Out ℓ (msfOf G w (α x).1 (α x).2) st ∧
          st.pos = (rd Lst L R d x S0.pos ω).2 ∧ NS.Fr ℓ S0 st)
        (costT L R cpre cmid cpost cleaf d x (rd Lst L R d x S0.pos ω).1) := by
  intro d
  induction d with
  | zero =>
    intro ℓ hℓ x S0 _ hI
    have hℓD : ℓ = D := by omega
    subst hℓD
    refine triple_conseq (NS.leaf_ok x S0 hI) (fun _ h => h) ?_ (by simp [costT, rd])
    rintro o st ⟨ho, hout, hpos, hfr⟩
    exact ⟨ho, hout, by simp [rd, hpos], hfr⟩
  | succ d ih =>
    intro ℓ hℓ x S0 hd hI
    have hlt : ℓ < D := by omega
    have hℓ1 : ℓ + 1 + d = D := by omega
    set pos := S0.pos with hpos
    set r := rOf Lst x pos ω with hr
    set B := (α x).1
    set Y := (α x).2
    set B' := boruvka2Sel G w B Y with hB'
    have hd₁ := Y1_disj (G := G) (w := w) hd
    have hαL : α (L x r) = (B1 G w B Y, Sm G w B Y r) := hc.hL x r
    have hαR : α (R x r) = (B1 G w B Y, Lt G w B Y r) := hc.hR x r
    have hSm : Sm G w B Y r ⊆ Y1 G w B Y := Finset.filter_subset _ _
    have hLt : Lt G w B Y r ⊆ Y1 G w B Y := KKTNode20.lightB_sub
    have hdL : Disjoint (α (L x r)).1 (α (L x r)).2 := by
      rw [hαL]; exact disjoint_of_subset_right hSm hd₁
    have hdR : Disjoint (α (R x r)).1 (α (R x r)).2 := by
      rw [hαR]; exact disjoint_of_subset_right hLt hd₁
    -- the reader's tree and positions
    set pL := pos + (Lst x).length with hpL
    set tL := rd Lst L R d (L x r) pL ω with htL
    set tR := rd Lst L R d (R x r) tL.2 ω with htR
    have hrd : rd Lst L R (d + 1) x pos ω = (.node r tL.1 tR.1, tR.2) := rfl
    rw [hrd]
    simp only [costT]
    refine triple_seq (NS.pre_ok ℓ hlt x S0 hI) (Boruvka.lift fun S1 hS1 => ?_)
    obtain ⟨hsel1, hkid1, hIn1, hpos1, hfr1⟩ := hS1
    have t1 := ih (ℓ + 1) hℓ1 (L x r) S1 hdL hIn1
    rw [hpos1] at t1
    refine triple_seq (triple_conseq t1 (fun _ h => h) (Q' := fun o st => o = .normal ∧
        (NS.Sel ℓ B' st ∧ NS.Kid ℓ x st ∧
          NS.Out (ℓ + 1) (msfOf G w (α (L x r)).1 (α (L x r)).2) st ∧
          st.pos = tL.2 ∧ NS.Fr ℓ S0 st)) ?_ le_rfl) (Boruvka.lift fun S2 hS2 => ?_)
    · rintro o st ⟨ho, hout, hp, hfr⟩
      exact ⟨ho, NS.sel_stab ℓ B' S1 st hsel1 hfr, NS.kid_stab ℓ x S1 st hkid1 hfr, hout, hp,
        NS.fr_trans ℓ S0 S1 st hfr1 (NS.fr_succ ℓ S1 st hfr)⟩
    obtain ⟨hsel2, hkid2, hout2, hpos2, hfr2⟩ := hS2
    refine triple_seq (NS.mid_ok ℓ hlt x B' r S2 hsel2 hkid2 hout2)
      (Boruvka.lift fun S3 hS3 => ?_)
    obtain ⟨hsel3, hkid3, hIn3, hpos3, hfr3⟩ := hS3
    have t2 := ih (ℓ + 1) hℓ1 (R x r) S3 hdR hIn3
    rw [hpos3, hpos2] at t2
    refine triple_seq (triple_conseq t2 (fun _ h => h) (Q' := fun o st => o = .normal ∧
        (NS.Sel ℓ B' st ∧ NS.Kid ℓ x st ∧
          NS.Out (ℓ + 1) (msfOf G w (α (R x r)).1 (α (R x r)).2) st ∧
          st.pos = tR.2 ∧ NS.Fr ℓ S0 st)) ?_ le_rfl) (Boruvka.lift fun S4 hS4 => ?_)
    · rintro o st ⟨ho, hout, hp, hfr⟩
      exact ⟨ho, NS.sel_stab ℓ B' S3 st hsel3 hfr, NS.kid_stab ℓ x S3 st hkid3 hfr, hout, hp,
        NS.fr_trans ℓ S0 S3 st (NS.fr_trans ℓ S0 S2 S3 hfr2 hfr3) (NS.fr_succ ℓ S3 st hfr)⟩
    obtain ⟨hsel4, hkid4, hout4, hpos4, hfr4⟩ := hS4
    have hdisj : Disjoint B' (msfOf G w (α (R x r)).1 (α (R x r)).2) := by
      refine Finset.disjoint_left.2 fun e he he' => ?_
      rw [hαR] at he'
      have h1 : e ∈ Y1 G w B Y := hLt (KKTNode20.msfOf_sub he')
      unfold Y1 at h1
      rw [Finset.mem_sdiff] at h1
      exact h1.2 he
    refine triple_conseq (NS.post_ok ℓ hlt x B' _ S4 hdisj hsel4 hkid4 hout4) (fun _ h => h) ?_
      le_rfl
    rintro o st ⟨ho, hout, hp, hfr⟩
    refine ⟨ho, ?_, hp.trans hpos4, NS.fr_trans ℓ S0 S4 st hfr4 hfr⟩
    have hstep := KKTMachine.kkt_step (G := G) (w := w) hw hd
      (boruvka2Sel_subset hw hd) (S := Sm G w B Y r) hSm
    rw [hαR] at hout
    unfold Lt B1 Y1 at hout
    rw [hstep] at hout
    exact hout

/-- **Expected cost of the recursion run** (`run_expected` for `NodeSpecK`). For every bit stream the recursion halts within the
pointwise bound `costT … (rd …).1` (with the maximum spanning forest as output), and this bound
has expectation at most `b + 2(3a + 2b)(|X| + n) + 2^{D+1} b`. -/
theorem run_expectedK (hc : Compat G w α Lst L R) (hw : Function.Injective w)
    (NS : ∀ ω, NodeSpecK w' p ω G w α Lst L R St D cpre cmid cpost cleaf)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {sc lc : Finset E → Finset E → ℝ}
    (hS : StageBound G a b sc lc)
    (hsc : ∀ x, ((cpre x + cmid x + cpost x + 4 : ℕ) : ℝ) ≤ sc (α x).1 (α x).2)
    (hlc : ∀ x, (cleaf x : ℝ) ≤ lc (α x).1 (α x).2)
    (x₀ : X) (Xs : Finset E) (hx₀ : α x₀ = (∅, Xs)) (S0 : State)
    (hI : ∀ ω, (NS ω).In 0 x₀ S0) :
    (∀ ω, Triple w' p ω (· = S0) (listNode St 0 D)
      (fun o st => o = .normal ∧ (NS ω).Out 0 (msfOf G w ∅ Xs) st)
      (costT L R cpre cmid cpost cleaf D x₀ (rd Lst L R D x₀ S0.pos ω).1)) ∧
    ∫ ω, (costT L R cpre cmid cpost cleaf D x₀ (rd Lst L R D x₀ S0.pos ω).1 : ℝ) ∂coins ≤
      b + 2 * (3 * a + 2 * b) * (Xs.card + Fintype.card V) + 2 ^ (D + 1) * b := by
  refine ⟨fun ω => ?_, ?_⟩
  · have hd : Disjoint (α x₀).1 (α x₀).2 := by rw [hx₀]; exact disjoint_empty_left _
    have h := run_okK (NS ω) hc hw D 0 (by omega) x₀ S0 hd (hI ω)
    rw [hx₀] at h
    exact triple_conseq h (fun _ h => h) (fun o st hst => ⟨hst.1, hst.2.1⟩) le_rfl
  · have hint := integrable_rd (Lst := Lst) (L := L) (R := R) D x₀ S0.pos hc.nodup
      (fun t => (costT L R cpre cmid cpost cleaf D x₀ t : ℝ))
    refine machineX_expected hc hw ha hb hS D x₀ Xs hx₀ S0.pos _ hint.aestronglyMeasurable
      (fun ω => Nat.cast_nonneg _) fun ω => ?_
    have := costT_le_mcostT hc hsc hlc D x₀ (rd Lst L R D x₀ S0.pos ω).1
    rw [hx₀] at this
    exact this

end RunK

end

end ExactMinCut.Model.Programs.KKTNode23

namespace ExactMinCut.Model.Programs.KKTNode27

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Graph.KKTCost
  ExactMinCut.Model.Programs ExactMinCut.Model.Programs.KKTList
  ExactMinCut.Model.Programs.KKTNode17 ExactMinCut.Model.Programs.KKTCostIface
  ExactMinCut.Model.Programs.KKTNode23 ExactMinCut.Model.Programs.KKTNode20
  ExactMinCut.Model.Programs.KKTNode21 ExactMinCut.Model.Programs.KKTNode22
open ExactMinCut.Model.Programs.KKTNode (RepL listAt entry ad ListLT)

noncomputable section

/-! ### List facts -/

section Lists

/-- A duplicate-free sublist of an identifier list is its filter by the listed set. -/
lemma ids_eq_filter {m : ℕ} {l : List (ℕ × ℕ × ℕ)} {ord : List (Fin m)}
    (hs : (l.map fun t => t.2.2).Sublist (ord.map Fin.val)) (hnd : ord.Nodup)
    {S : Finset (Fin m)} (hS : ∀ e : Fin m, (∃ t ∈ l, t.2.2 = e.val) ↔ e ∈ S) :
    l.map (fun t => t.2.2) = (ord.filter fun e => decide (e ∈ S)).map Fin.val := by
  have hnd' : (ord.map Fin.val).Nodup := List.Nodup.map Fin.val_injective hnd
  rw [KKTNode.sublist_eq_filter hs hnd', List.filter_map]
  congr 1
  refine List.filter_congr fun e _ => ?_
  simp only [Function.comp_apply, decide_eq_decide, List.mem_map]
  exact hS e

/-- The coin filter of a duplicate-free list read by indices is a filter by positions. -/
lemma samp_filter {β γ δ : Type*} [DecidableEq β] (φ : β → δ) (k : γ → δ) :
    ∀ (Lx : List β), Lx.Nodup → ∀ (c : ℕ → Bool) (g : ℕ → γ),
      (∀ j (h : j < Lx.length), k (g j) = φ Lx[j]) →
      ((List.range Lx.length).filterMap fun j => if c j then some (g j) else none).map k =
        (Lx.filter fun e => c (Lx.idxOf e)).map φ
  | [], _, c, g, _ => by simp
  | a :: t, hn, c, g, hg => by
    have hn' := List.nodup_cons.1 hn
    have ih := samp_filter φ k t hn'.2 (fun j => c (j + 1)) (fun j => g (j + 1))
      (fun j h => by
        have := hg (j + 1) (by simp; omega)
        simpa only [List.getElem_cons_succ] using this)
    have h0 : k (g 0) = φ a := by
      have := hg 0 (by simp)
      simpa only [List.getElem_cons_zero] using this
    have hcg : (t.filter fun e => c ((a :: t).idxOf e)) = t.filter fun e => c (t.idxOf e + 1) :=
      List.filter_congr fun e he => by
        rw [List.idxOf_cons_ne _ (fun h : a = e => hn'.1 (h ▸ he))]
    have hL : (List.range (a :: t).length).filterMap (fun j => if c j then some (g j) else none) =
        (if c 0 then [g 0] else []) ++ (List.range t.length).filterMap
          (fun j => if c (j + 1) then some (g (j + 1)) else none) := by
      rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
      by_cases h : c 0 <;> simp [h]
    have hR : (a :: t).filter (fun e => c ((a :: t).idxOf e)) =
        (if c 0 then [a] else []) ++ t.filter (fun e => c (t.idxOf e + 1)) := by
      rw [← hcg]
      by_cases h : c 0 <;> simp [h]
    rw [hL, hR, List.map_append, List.map_append, ih]
    by_cases h : c 0 <;> simp [h, h0]

/-- A duplicate-free identifier list with listed set `S` has length `|S|`. -/
lemma len_of_listed {m : ℕ} {l : List (ℕ × ℕ × ℕ)} {S : Finset (Fin m)}
    (hnd : (l.map fun t => t.2.2).Nodup) (hlt : ∀ t ∈ l, t.2.2 < m)
    (hS : ∀ e : Fin m, (∃ t ∈ l, t.2.2 = e.val) ↔ e ∈ S) : l.length = S.card := by
  have h1 : (l.map fun t => t.2.2).toFinset = S.map Fin.valEmbedding := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t.2.2, hlt t ht⟩, (hS _).1 ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact (hS e).2 he
  rw [← Finset.card_map Fin.valEmbedding, ← h1, List.toFinset_card_of_nodup hnd, List.length_map]

lemma idList_len {m : ℕ} {F : Finset (Fin m)} {l : List (ℕ × ℕ × ℕ)} (h : IdList F l) :
    l.length = F.card :=
  len_of_listed h.1 h.2.1 fun e => by
    rw [← h.2.2]
    unfold KKTNode.idSet
    exact ⟨fun hh => Finset.mem_filter.2 ⟨Finset.mem_univ e, hh⟩, fun hh => (Finset.mem_filter.1 hh).2⟩

end Lists

/-! ### Represented lists -/

section Rep

variable {n m : ℕ} {G : Multigraph (Fin n) (Fin m)}

/-- A represented list lists exactly the non-loop edges. -/
lemma rep_listed {B Y : Finset (Fin m)} {Lb : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y Lb l) (e : Fin m) : (∃ t ∈ l, t.2.2 = e.val) ↔ e ∈ nlSet G B Y := by
  rw [← hR.cover e]
  simp only [nlSet, Finset.mem_filter, ne_eq, hR.lab]

lemma rep_length {B Y : Finset (Fin m)} {Lb : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y Lb l) : l.length = (nlSet G B Y).card :=
  len_of_listed hR.nodup hR.idlt (rep_listed hR)

variable (wt : Fin m → ℝ)

lemma nl_step_sub (B Y : Finset (Fin m)) :
    nlSet G (B1 G wt B Y) (Y1 G wt B Y) ⊆ nlSet G B Y := by
  intro e he
  simp only [nlSet, Finset.mem_filter] at he ⊢
  exact ⟨Y1_sub G wt B Y he.1, fun hj => he.2
    (joined_mono' G (show B ⊆ B1 G wt B Y from Finset.subset_union_left) hj)⟩

/-- The selected edges and the child's list are disjoint parts of the node's list. -/
lemma card_step (hw : Function.Injective wt) {B Y : Finset (Fin m)} (hd : Disjoint B Y) :
    (KKTRec.boruvka2Sel G wt B Y).card + (nlSet G (B1 G wt B Y) (Y1 G wt B Y)).card ≤
      (nlSet G B Y).card := by
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun e he => ?_
    rcases Finset.mem_union.1 he with h | h
    · have hm := KKTRec.boruvka2Sel_subset hw hd h
      unfold KKTRec.msfOf at hm
      simp only [Finset.mem_filter] at hm
      simp only [nlSet, Finset.mem_filter]
      exact ⟨hm.1, fun hj => hm.2 (joined_mono' G Finset.subset_union_left hj)⟩
    · exact nl_step_sub wt B Y h
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [nlSet, Finset.mem_filter, Y1, Finset.mem_sdiff] at h2
    exact h2.1.2 h1

end Rep

/-! ### The node type -/

section Nodes

variable {n m : ℕ}

/-- A node `(B, Y)` with the machine's order of its list. -/
structure Nd (G : Multigraph (Fin n) (Fin m)) where
  B : Finset (Fin m)
  Y : Finset (Fin m)
  ord : List (Fin m)
  nd : ord.Nodup
  st : ord.toFinset = nlSet G B Y
  dj : Disjoint B Y

variable (G : Multigraph (Fin n) (Fin m)) (wt : Fin m → ℝ)

/-- The child list in the machine's order. -/
def lstN (x : Nd G) : List (Fin m) :=
  x.ord.filter fun e => decide (e ∈ nlSet G (B1 G wt x.B x.Y) (Y1 G wt x.B x.Y))

variable {G wt}

lemma ord_len (x : Nd G) : x.ord.length = (nlSet G x.B x.Y).card := by
  rw [← x.st, List.toFinset_card_of_nodup x.nd]

lemma mem_lstN (x : Nd G) (e : Fin m) :
    e ∈ lstN G wt x ↔ e ∈ nlSet G (B1 G wt x.B x.Y) (Y1 G wt x.B x.Y) := by
  unfold lstN
  rw [List.mem_filter, decide_eq_true_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [← List.mem_toFinset, x.st]
  exact nl_step_sub wt x.B x.Y h

lemma lstN_nodup (x : Nd G) : (lstN G wt x).Nodup := x.nd.filter _

lemma lstN_len (x : Nd G) : (lstN G wt x).length ≤ x.ord.length := List.length_filter_le _ _

variable (G wt)

/-- The sample child: the coin filter of the child list. -/
def childL (x : Nd G) (r : Fin m → Bool) : Nd G where
  B := B1 G wt x.B x.Y
  Y := Sm G wt x.B x.Y r
  ord := (lstN G wt x).filter r
  nd := (lstN_nodup x).filter _
  st := by
    ext e
    simp only [List.mem_toFinset, List.mem_filter, mem_lstN, nlSet, Sm, Finset.mem_filter]
    tauto
  dj := disjoint_of_subset_right (Finset.filter_subset _ _) (KKTMachine.disj_step x.dj)

/-- The light child: the light filter of the child list. -/
def childR (x : Nd G) (r : Fin m → Bool) : Nd G where
  B := B1 G wt x.B x.Y
  Y := Lt G wt x.B x.Y r
  ord := (lstN G wt x).filter fun e => decide (e ∈ nlSet G (B1 G wt x.B x.Y) (Lt G wt x.B x.Y r))
  nd := (lstN_nodup x).filter _
  st := by
    ext e
    rw [List.mem_toFinset, List.mem_filter, mem_lstN, decide_eq_true_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    simp only [nlSet, Finset.mem_filter] at h ⊢
    exact ⟨KKTNode20.lightB_sub h.1, h.2⟩
  dj := disjoint_of_subset_right KKTNode20.lightB_sub (KKTMachine.disj_step x.dj)

variable {G wt}

/-- **The node structure is compatible with the KKT recursion.** -/
theorem compatN : Compat G wt (fun x : Nd G => (x.B, x.Y)) (lstN G wt) (childL G wt)
    (childR G wt) where
  nodup x := lstN_nodup x
  mem x e := mem_lstN x e
  hL _ _ := rfl
  hR _ _ := rfl

end Nodes

/-! ### The predicates of the instance -/

section Preds

variable {n m : ℕ} (G : Multigraph (Fin n) (Fin m)) (wt : Fin m → ℝ) (k : KPar2)

/-- Level `ℓ` holds node `x`: `In2` and the list's identifiers in `x`'s order. -/
def InN (ℓ : ℕ) (x : Nd G) (st : State) : Prop :=
  In2 G wt k ℓ x.B x.Y st ∧
    (listAt st.mem (Lst k.H m ℓ) (st.mem (LEN k.H m ℓ))).map (fun t => t.2.2) =
      x.ord.map Fin.val

/-- The child of node `x` at level `ℓ`, in order, with its label bound and the sample/light
list of level `ℓ + 1` no longer than the child list. -/
def KidN (ℓ : ℕ) (x : Nd G) (st : State) : Prop :=
  Kid2 G wt k ℓ (B1 G wt x.B x.Y) (Y1 G wt x.B x.Y) st ∧
    (listAt st.mem (CH k.H m ℓ) (st.mem (CLEN k.H m ℓ))).map (fun t => t.2.2) =
      (lstN G wt x).map Fin.val ∧
    st.mem (NC k.H m ℓ) ≤ 2 * x.ord.length + 1 ∧
    st.mem (LEN k.H m (ℓ + 1)) ≤ st.mem (CLEN k.H m ℓ)

/-- The selected list, with `|sel| + |child| ≤ |node|`. -/
def SelN (ℓ : ℕ) (B' : Finset (Fin m)) (st : State) : Prop :=
  Sel2 k ℓ B' st ∧ st.mem (SLEN k.H m ℓ) + st.mem (CLEN k.H m ℓ) ≤ st.mem (LEN k.H m ℓ)

/-- The output list, no longer than the node's list. -/
def OutN (ℓ : ℕ) (F : Finset (Fin m)) (st : State) : Prop :=
  Out2 k ℓ F st ∧ st.mem (SLEN k.H m ℓ) ≤ st.mem (LEN k.H m ℓ)

variable (m) in
/-- The frame: `Fr2` and the length cell of level `ℓ`. -/
def FrN (ℓ : ℕ) (a b : State) : Prop :=
  Fr2 m k ℓ a b ∧ b.mem (LEN k.H m ℓ) = a.mem (LEN k.H m ℓ)

/-- The stage costs as functions of the node's list length. -/
def cNpre (x : Nd G) : ℕ := cpreF x.ord.length
def cNmid (x : Nd G) : ℕ := cmidF (min (2 * x.ord.length + 1) n) x.ord.length
def cNpost (x : Nd G) : ℕ := cpostF x.ord.length

end Preds

/-! ### Stability -/

section Stab

variable {w n m : ℕ} {k : KPar2} {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ}

lemma kid2_of_keep {ℓ : ℕ} {B Y : Finset (Fin m)} {a b : State} (h : Kid2 G wt k ℓ B Y a)
    (keep : ∀ x, bs2 k.H m ℓ ≤ x → x < bs2 k.H m ℓ + 16 * m + 4 → b.mem x = a.mem x)
    (hg : Glob (n := n) wt k b) : Kid2 G wt k ℓ B Y b := by
  obtain ⟨⟨Lb, hR, hLT⟩, h0, hn, -, hrk⟩ := h
  simp only [CH, CLEN, NC] at hR hLT h0 hn ⊢
  have hlen := KKTNode13.RepL.length_le_m hR
  rw [listAt_len] at hlen
  have e1 : b.mem (bs2 k.H m ℓ + 10 * m + 2) = a.mem (bs2 k.H m ℓ + 10 * m + 2) :=
    keep _ (by omega) (by omega)
  have e2 : b.mem (bs2 k.H m ℓ + 7 * m + 1) = a.mem (bs2 k.H m ℓ + 7 * m + 1) :=
    keep _ (by omega) (by omega)
  have hl : listAt b.mem (bs2 k.H m ℓ + 7 * m + 2) (a.mem (bs2 k.H m ℓ + 10 * m + 2)) =
      listAt a.mem (bs2 k.H m ℓ + 7 * m + 2) (a.mem (bs2 k.H m ℓ + 10 * m + 2)) :=
    listAt_eq_of fun x hx1 hx2 => keep x (by omega) (by omega)
  refine ⟨⟨Lb, ?_, ?_⟩, ?_, ?_, hg, hrk⟩
  · simp only [CH, CLEN]; rw [e1, hl]; exact hR
  · simp only [CH, CLEN, NC]; rw [e1, e2, hl]; exact hLT
  · simp only [NC]; rw [e2]; exact h0
  · simp only [NC]; rw [e2]; exact hn

lemma kidN_of_keep {ℓ : ℕ} {x : Nd G} {a b : State} (h : KidN G wt k ℓ x a)
    (keep : ∀ x, bs2 k.H m ℓ ≤ x → x < bs2 k.H m ℓ + 16 * m + 4 → b.mem x = a.mem x)
    (hg : Glob (n := n) wt k b) (hlen : b.mem (LEN k.H m (ℓ + 1)) ≤ b.mem (CLEN k.H m ℓ)) :
    KidN G wt k ℓ x b := by
  obtain ⟨h2, hord, hnc, -⟩ := h
  have hlen' := KKTNode13.RepL.length_le_m h2.1.choose_spec.1
  rw [listAt_len] at hlen'
  refine ⟨kid2_of_keep h2 keep hg, ?_, ?_, hlen⟩
  · simp only [CH, CLEN] at hord hlen' ⊢
    rw [keep (bs2 k.H m ℓ + 10 * m + 2) (by omega) (by omega),
      listAt_eq_of (m2 := a.mem) (fun x hx1 hx2 => keep x (by omega) (by omega))]
    exact hord
  · simp only [NC] at hnc ⊢
    rw [keep _ (by omega) (by omega)]; exact hnc

lemma selN_of_keep {ℓ : ℕ} {B' : Finset (Fin m)} {a b : State} (h : SelN k ℓ B' a)
    (keep : ∀ x, bs2 k.H m ℓ ≤ x → x < bs2 k.H m ℓ + 16 * m + 4 → b.mem x = a.mem x) :
    SelN k ℓ B' b := by
  obtain ⟨h1, h2⟩ := h
  simp only [SelN, Sel2, SL, SLEN, CLEN, LEN] at h1 h2 ⊢
  have hlen := h1.length_le
  rw [listAt_len] at hlen
  rw [keep (bs2 k.H m ℓ + 16 * m + 3) (by omega) (by omega),
    keep (bs2 k.H m ℓ + 10 * m + 2) (by omega) (by omega),
    keep (bs2 k.H m ℓ + 3 * m) (by omega) (by omega),
    listAt_eq_of (m2 := a.mem) (fun x hx1 hx2 => keep x (by omega) (by omega))]
  exact ⟨h1, h2⟩

lemma keep_of_fr (hk : KOK2 w n m k) {ℓ : ℕ} {a b : State} (hf : Fr2 m k (ℓ + 1) a b) :
    ∀ x, bs2 k.H m ℓ ≤ x → x < bs2 k.H m ℓ + 16 * m + 4 → b.mem x = a.mem x := by
  intro x h1 h2
  have := hk.KMP
  have := hk.MPH
  have := H_le_bs2 k.H m ℓ
  exact hf.1 x (by omega) (by rw [bs2_succ]; omega)

lemma frN_succ (hk : KOK2 w n m k) (ℓ : ℕ) (a b : State) (h : FrN m k (ℓ + 1) a b) :
    FrN m k ℓ a b :=
  ⟨fr2_succ ℓ a b h.1, keep_of_fr hk h.1 _ (by simp only [LEN]; omega)
    (by simp only [LEN]; omega)⟩

lemma frN_trans (ℓ : ℕ) (a b c : State) (h1 : FrN m k ℓ a b) (h2 : FrN m k ℓ b c) :
    FrN m k ℓ a c :=
  ⟨fr2_trans ℓ a b c h1.1 h2.1, h2.2.trans h1.2⟩

lemma kidN_stab (hk : KOK2 w n m k) (ℓ : ℕ) (x : Nd G) (a b : State) (h : KidN G wt k ℓ x a)
    (hf : FrN m k (ℓ + 1) a b) : KidN G wt k ℓ x b := by
  have keep := keep_of_fr hk hf.1
  refine kidN_of_keep h keep (glob_of_fr hk (fr2_succ ℓ a b hf.1) h.1.2.2.2.1) ?_
  rw [hf.2, keep (CLEN k.H m ℓ) (by simp only [CLEN]; omega) (by simp only [CLEN]; omega)]
  exact h.2.2.2

lemma selN_stab (hk : KOK2 w n m k) (ℓ : ℕ) (B' : Finset (Fin m)) (a b : State)
    (h : SelN k ℓ B' a) (hf : FrN m k (ℓ + 1) a b) : SelN k ℓ B' b :=
  selN_of_keep h (keep_of_fr hk hf.1)

end Stab

/-! ### The stages -/

section Stages

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar2} {G : Multigraph (Fin n) (Fin m)}
  {wt : Fin m → ℝ}

lemma len_of_ids {l : List (ℕ × ℕ × ℕ)} {o : List (Fin m)}
    (h : l.map (fun t => t.2.2) = o.map Fin.val) : l.length = o.length := by
  simpa using congrArg List.length h

theorem pre_okN (hk : KOK2 w n m k) (hw : Function.Injective wt) (ω : ℕ → Bool) {ℓ : ℕ}
    (hℓ : ℓ < k.D) (x : Nd G) (S0 : State) (hI : InN G wt k ℓ x S0) :
    Triple w p ω (· = S0) (preS2 m k ℓ)
      (fun o st => o = .normal ∧ SelN k ℓ (KKTRec.boruvka2Sel G wt x.B x.Y) st ∧
        KidN G wt k ℓ x st ∧
        InN G wt k (ℓ + 1) (childL G wt x (rOf (lstN G wt) x S0.pos ω)) st ∧
        st.pos = S0.pos + (lstN G wt x).length ∧ FrN m k ℓ S0 st) (cNpre G x) := by
  obtain ⟨hI2, hord⟩ := hI
  have hd := x.dj
  have hlen0 : S0.mem (LEN k.H m ℓ) = x.ord.length := by
    have := len_of_ids hord; rwa [listAt_len] at this
  refine triple_cost_mono (triple_conseq (preO_T2 hk hw ω hℓ hd S0 hI2) (fun _ h => h)
    (fun o st h => ?_) le_rfl) (by unfold cNpre; rw [hlen0])
  obtain ⟨ho, hsel, hkid, ⟨S, hSY, hSmem, hIn⟩, hfr, hpos, hsub, hsamp, hNC, hLEN⟩ := h
  obtain ⟨Lb, hR, -⟩ := hkid.1
  have hCH : (listAt st.mem (CH k.H m ℓ) (st.mem (CLEN k.H m ℓ))).map (fun t => t.2.2) =
      (lstN G wt x).map Fin.val := by
    rw [hord] at hsub
    exact ids_eq_filter hsub x.nd (rep_listed hR)
  have hclen : st.mem (CLEN k.H m ℓ) = (lstN G wt x).length := by
    have := len_of_ids hCH; rwa [listAt_len] at this
  set r := rOf (lstN G wt) x S0.pos ω with hr
  -- the sample's identifiers, in order
  have hsampIds : (listAt st.mem (Lst k.H m (ℓ + 1)) (st.mem (LEN k.H m (ℓ + 1)))).map
      (fun t => t.2.2) = ((lstN G wt x).filter r).map Fin.val := by
    rw [hsamp]
    unfold KKTNode.sampL
    rw [hclen, samp_filter Fin.val (fun t : ℕ × ℕ × ℕ => t.2.2) (lstN G wt x) (lstN_nodup x)
      (fun j => ω (S0.pos + j)) (fun j => entry st.mem (CH k.H m ℓ) j) ?_]
    · congr 1
      refine List.filter_congr fun e he => ?_
      simp [hr, rOf, he]
    · intro j hj
      have h1 := List.getElem_of_eq hCH (i := j) (by simp [listAt_len, hclen, hj])
      simpa [listAt, List.getElem_map, List.getElem_ofFn] using h1
  -- the sample set is `Sm r`
  have hSeq : S = Sm G wt x.B x.Y r := by
    ext e
    rw [hSmem e]
    have h1 : (∃ t ∈ listAt st.mem (Lst k.H m (ℓ + 1)) (st.mem (LEN k.H m (ℓ + 1))),
        t.2.2 = e.val) ↔ e.val ∈ (listAt st.mem (Lst k.H m (ℓ + 1))
          (st.mem (LEN k.H m (ℓ + 1)))).map (fun t => t.2.2) := by
      rw [List.mem_map]
    rw [h1, hsampIds, List.mem_map_of_injective Fin.val_injective, List.mem_filter, mem_lstN]
    simp only [Sm, Finset.mem_filter, nlSet]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have he : e ∈ lstN G wt x := by
        by_contra hne
        simp [hr, rOf, hne] at h2
      have := (mem_lstN x e).1 he
      simp only [nlSet, Finset.mem_filter] at this
      exact ⟨this, h2⟩
  have hsellen : st.mem (SLEN k.H m ℓ) = (KKTRec.boruvka2Sel G wt x.B x.Y).card := by
    have := idList_len hsel; rwa [listAt_len] at this
  have hchlen : st.mem (CLEN k.H m ℓ) = (nlSet G (B1 G wt x.B x.Y) (Y1 G wt x.B x.Y)).card := by
    have := rep_length hR; rwa [listAt_len] at this
  have hstep := card_step (G := G) wt hw hd
  have hnl := ord_len x
  have hsl : st.mem (LEN k.H m (ℓ + 1)) ≤ st.mem (CLEN k.H m ℓ) := by
    have h1 := congrArg List.length hsamp
    have h2 := (KKTNode.sampL_sublist ω S0.pos st.mem (CH k.H m ℓ) (st.mem (CLEN k.H m ℓ))).length_le
    rw [listAt_len] at h1 h2
    omega
  refine ⟨ho, ⟨hsel, ?_⟩, ⟨hkid, hCH, ?_, hsl⟩, ⟨?_, hsampIds⟩, ?_, hfr, hLEN⟩
  · rw [hsellen, hchlen, hLEN, hlen0, hnl]; exact hstep
  · rw [← hlen0]; exact hNC
  · show In2 G wt k (ℓ + 1) (B1 G wt x.B x.Y) (Sm G wt x.B x.Y r) st
    rw [← hSeq]; exact hIn
  · rw [hpos, hclen]

theorem mid_okN (hk : KOK2 w n m k) (hw : Function.Injective wt) (ω : ℕ → Bool) {ℓ : ℕ}
    (hℓ : ℓ < k.D) (x : Nd G) (B' : Finset (Fin m)) (r : Fin m → Bool) (S1 : State)
    (hsel : SelN k ℓ B' S1) (hkid : KidN G wt k ℓ x S1)
    (hout : OutN k (ℓ + 1) (KKTRec.msfOf G wt (B1 G wt x.B x.Y) (Sm G wt x.B x.Y r)) S1) :
    Triple w p ω (· = S1) (midS2 m k ℓ)
      (fun o st => o = .normal ∧ SelN k ℓ B' st ∧ KidN G wt k ℓ x st ∧
        InN G wt k (ℓ + 1) (childR G wt x r) st ∧ st.pos = S1.pos ∧ FrN m k ℓ S1 st)
      (cNmid G x) := by
  have h := midO_T2 (p := p) hk hw ω hℓ (Finset.filter_subset _ _) S1 hsel.1 hkid.1 hout.1
  have hclen1 : S1.mem (CLEN k.H m ℓ) = (lstN G wt x).length := by
    have := len_of_ids hkid.2.1; rwa [listAt_len] at this
  refine triple_cost_mono (triple_conseq h (fun _ h => h) (fun o st h => ?_) le_rfl) ?_
  · obtain ⟨ho, hsel2, hIn2, hfr, hpos, hlow, hsubL⟩ := h
    have := hk.KMP
    have := hk.MPH
    have := H_le_bs2 k.H m ℓ
    have keep : ∀ x, bs2 k.H m ℓ ≤ x → x < bs2 k.H m ℓ + 16 * m + 4 → st.mem x = S1.mem x :=
      fun x h1 h2 => hlow x (by omega) h2
    obtain ⟨Lb, hRl, -⟩ := hIn2.1
    rw [hkid.2.1] at hsubL
    have hids := ids_eq_filter hsubL (lstN_nodup x) (rep_listed hRl)
    have hlenL : st.mem (LEN k.H m (ℓ + 1)) ≤ st.mem (CLEN k.H m ℓ) := by
      have h1 := hsubL.length_le
      simp only [List.length_map, listAt_len] at h1
      rw [keep (CLEN k.H m ℓ) (by simp only [CLEN]; omega) (by simp only [CLEN]; omega), hclen1]
      exact h1
    exact ⟨ho, selN_of_keep hsel keep, kidN_of_keep hkid keep hIn2.2.1 hlenL,
      ⟨hIn2, hids⟩, hpos, hfr, keep _ (by simp only [LEN]; omega)
        (by simp only [LEN]; omega)⟩
  · have h1 : S1.mem (NC k.H m ℓ) ≤ n := hkid.1.2.2.1
    have h2 := hkid.2.2.1
    have h3 : S1.mem (CLEN k.H m ℓ) ≤ x.ord.length := hclen1 ▸ lstN_len x
    unfold cNmid cmidF
    have := lightCost_mono2 (le_min h2 h1) h3
    omega

theorem post_okN (hk : KOK2 w n m k) (ω : ℕ → Bool) {ℓ : ℕ} (hℓ : ℓ < k.D) (x : Nd G)
    (B' F : Finset (Fin m)) (S2 : State) (hd : Disjoint B' F) (hsel : SelN k ℓ B' S2)
    (hkid : KidN G wt k ℓ x S2) (hout : OutN k (ℓ + 1) F S2) :
    Triple w p ω (· = S2) (postS2 m k ℓ)
      (fun o st => o = .normal ∧ OutN k ℓ (B' ∪ F) st ∧ st.pos = S2.pos ∧ FrN m k ℓ S2 st)
      (cNpost G x) := by
  have hclen : S2.mem (CLEN k.H m ℓ) = (lstN G wt x).length := by
    have := len_of_ids hkid.2.1; rwa [listAt_len] at this
  have h1 := hsel.2
  have h2 := hout.2
  have h3 := hkid.2.2.2
  have h4 := lstN_len (wt := wt) x
  refine triple_cost_mono (triple_conseq (postO_T2 hk ω hℓ hd S2 hsel.1 hout.1) (fun _ h => h)
    (fun o st h => ?_) le_rfl) (by unfold cNpost cpostF; omega)
  obtain ⟨ho, hO, hfr, hpos, hLEN, hSLEN⟩ := h
  exact ⟨ho, ⟨hO, by rw [hSLEN, hLEN]; omega⟩, hpos, hfr, hLEN⟩

theorem leaf_okN (hk : KOK2 w n m k) (hD : (n : ℝ) < 4 ^ k.D) (ω : ℕ → Bool) (x : Nd G)
    (S0 : State) (hI : InN G wt k k.D x S0) :
    Triple w p ω (· = S0) (leafS2 m k k.D)
      (fun o st => o = .normal ∧ OutN k k.D (KKTRec.msfOf G wt x.B x.Y) st ∧ st.pos = S0.pos ∧
        FrN m k k.D S0 st) 3 := by
  refine triple_conseq (leafO_T2 hk hD ω S0 hI.1) (fun _ h => h) (fun o st h => ?_) le_rfl
  obtain ⟨ho, hO, hfr, hpos, hLEN, hS⟩ := h
  exact ⟨ho, ⟨hO, by rw [hS]; omega⟩, hpos, hfr, hLEN⟩

end Stages

/-! ### The instance, the root node and the stage bounds -/

section Instance

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar2} {G : Multigraph (Fin n) (Fin m)}
  {wt : Fin m → ℝ}

/-- **The concrete stages satisfy the interface**, for every bit stream. -/
def nodeSpecN (hk : KOK2 w n m k) (hD : (n : ℝ) < 4 ^ k.D) (hw : Function.Injective wt)
    (ω : ℕ → Bool) :
    NodeSpecK w p ω G wt (fun x : Nd G => (x.B, x.Y)) (lstN G wt) (childL G wt) (childR G wt)
      (stages2 m k) k.D (cNpre G) (cNmid G) (cNpost G) (fun _ => 3) where
  In := InN G wt k
  Out := OutN k
  Sel := SelN k
  Kid := KidN G wt k
  Fr := FrN m k
  fr_trans := frN_trans
  fr_succ := frN_succ hk
  sel_stab := selN_stab hk
  kid_stab := kidN_stab hk
  pre_ok := fun _ hℓ x S0 hI => pre_okN hk hw ω hℓ x S0 hI
  mid_ok := fun _ hℓ x B' r S1 hsel hkid hout => mid_okN hk hw ω hℓ x B' r S1 hsel hkid hout
  post_ok := fun _ hℓ x B' F S2 hd hsel hkid hout =>
    post_okN hk ω hℓ x B' F S2 hd hsel hkid hout
  leaf_ok := fun x S0 hI => leaf_okN hk hD ω x S0 hI

/-- The identifiers of a list as edges. -/
def toFins (m : ℕ) (l : List ℕ) : List (Fin m) :=
  l.filterMap fun v => if h : v < m then some ⟨v, h⟩ else none

lemma toFins_map {m : ℕ} : ∀ {l : List ℕ}, (∀ v ∈ l, v < m) → (toFins m l).map Fin.val = l
  | [], _ => rfl
  | v :: l, h => by
    have hv : v < m := h v List.mem_cons_self
    have ih := toFins_map (l := l) (fun u hu => h u (List.mem_cons_of_mem _ hu))
    unfold toFins at ih ⊢
    simp [hv, ih]

lemma ids_lt {B Y : Finset (Fin m)} {Lb : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G B Y Lb l) : ∀ v ∈ l.map (fun t => t.2.2), v < m := by
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  exact hR.idlt t ht

/-- The root node: the input list's order. -/
def node0 (G : Multigraph (Fin n) (Fin m)) {Lb : Fin n → ℕ} {l : List (ℕ × ℕ × ℕ)}
    (hR : RepL G ∅ univ Lb l) : Nd G where
  B := ∅
  Y := univ
  ord := toFins m (l.map fun t => t.2.2)
  nd := List.Nodup.of_map Fin.val (by rw [toFins_map (ids_lt hR)]; exact hR.nodup)
  st := by
    ext e
    rw [List.mem_toFinset, ← List.mem_map_of_injective Fin.val_injective,
      toFins_map (ids_lt hR), ← rep_listed hR, List.mem_map]
  dj := Finset.disjoint_empty_left _

/-- The per-node stage bound as a function of `(B, Y)`. -/
def scN (G : Multigraph (Fin n) (Fin m)) (B Y : Finset (Fin m)) : ℝ :=
  ((cpreF (nlSet G B Y).card + cmidF (min (2 * (nlSet G B Y).card + 1) n) (nlSet G B Y).card +
    cpostF (nlSet G B Y).card + 4 : ℕ) : ℝ)

lemma scN_le (n N : ℕ) :
    cpreF N + cmidF (min (2 * N + 1) n) N + cpostF N + 4 ≤
      8800 * (Nat.clog 2 n * N) + 8800 * N + 3268 := by
  unfold cpreF cmidF cpostF KKTNode.lightCost
  have h1 : min (2 * N + 1) n ≤ 2 * N + 1 := min_le_left _ _
  have h2 : min (2 * N + 1) n ≤ n := min_le_right _ _
  have hc : Nat.clog 2 (min (2 * N + 1) n) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 h2
  have hA : Nat.clog 2 (min (2 * N + 1) n) * N ≤ Nat.clog 2 n * N := Nat.mul_le_mul_right _ hc
  have hB : Nat.clog 2 (min (2 * N + 1) n) * min (2 * N + 1) n ≤ 3 * (Nat.clog 2 n * N) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [Nat.clog_of_right_le_one (by omega)]; simp
    · calc Nat.clog 2 (min (2 * N + 1) n) * min (2 * N + 1) n ≤ Nat.clog 2 n * (3 * N) :=
            Nat.mul_le_mul hc (by omega)
        _ = 3 * (Nat.clog 2 n * N) := by ring
  generalize Nat.clog 2 (min (2 * N + 1) n) * N = X1 at hA ⊢
  generalize Nat.clog 2 (min (2 * N + 1) n) * min (2 * N + 1) n = X2 at hB ⊢
  generalize Nat.clog 2 n * N = P at hA hB ⊢
  omega

/-- **The stage bounds**: `a = 8800(⌈log₂ n⌉ + 1)`, `b = 3268`. -/
lemma stageBoundN :
    StageBound G (8800 * ((Nat.clog 2 n : ℝ) + 1)) 3268 (scN G) (fun _ _ => 3) := by
  have ha : (0 : ℝ) ≤ 8800 * ((Nat.clog 2 n : ℝ) + 1) := by positivity
  refine ⟨fun B Y => ?_, fun B Y => ?_⟩
  · have h := scN_le n (nlSet G B Y).card
    have h' : scN G B Y ≤ 8800 * ((Nat.clog 2 n : ℝ) * (nlSet G B Y).card) +
        8800 * (nlSet G B Y).card + 3268 := by
      unfold scN; exact_mod_cast h
    have hnt := mul_nonneg ha (nt_nonneg G B Y)
    rw [nl_eq_card]
    nlinarith
  · have hnl : 0 ≤ nl G B Y := by rw [nl_eq_card]; exact Nat.cast_nonneg _
    have := mul_nonneg ha (add_nonneg (nt_nonneg G B Y) hnl)
    show (3 : ℝ) ≤ _
    linarith

end Instance

/-! ### The expected cost of the concrete program -/

section Main

variable {w : ℕ} {p : Program} {n m : ℕ} {k : KPar2}

/-- The pointwise run-cost bound of the concrete program on the bit stream `ω` (the cost of the
coin tree the run reads). -/
def kktCostN (G : Multigraph (Fin n) (Fin m)) (wt : Fin m → ℝ) (k : KPar2) {Lb : Fin n → ℕ}
    {l : List (ℕ × ℕ × ℕ)} (hR : RepL G ∅ univ Lb l) (pos : ℕ) (ω : ℕ → Bool) : ℕ :=
  costT (childL G wt) (childR G wt) (cNpre G) (cNmid G) (cNpost G) (fun _ => 3) k.D
    (node0 G hR) (rd (lstN G wt) (childL G wt) (childR G wt) k.D (node0 G hR) pos ω).1

/-- **The concrete compacted-list KKT program: correctness for every bit stream and expected
cost.** From the edge list of `G` at level 0, the weights and the zero arrays, for every bit
stream `listNode (stages2 m k) 0 D` halts with the maximum spanning tree's identifiers at level 0
within `kktCostN … ω` operations, and
`E[kktCostN] ≤ 3268 + 2(3a + 6536)(m + n) + 2^{D+1}·3268` with `a = 8800(⌈log₂ n⌉ + 1)`. -/
theorem kktProg_expected (hk : KOK2 w n m k) (hD : (n : ℝ) < 4 ^ k.D)
    {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ} (hw : Function.Injective wt)
    (S0 : State) {Lb : Fin n → ℕ}
    (hR : RepL G ∅ univ Lb (listAt S0.mem (Lst k.H m 0) (S0.mem (LEN k.H m 0))))
    (hLT : ListLT (listAt S0.mem (Lst k.H m 0) (S0.mem (LEN k.H m 0))) n)
    (hW : Glob (n := n) wt k S0) {T : Finset (Fin m)} (hT : G.IsMaxSTOn univ wt T) :
    (∀ ω, Triple w p ω (· = S0) (KKTNode10.listNode (stages2 m k) 0 k.D)
      (fun o st => o = .normal ∧ IdList T (listAt st.mem (SL k.H m 0) (st.mem (SLEN k.H m 0))))
      (kktCostN G wt k hR S0.pos ω)) ∧
    ∫ ω, (kktCostN G wt k hR S0.pos ω : ℝ) ∂coins ≤
      3268 + 2 * (3 * (8800 * ((Nat.clog 2 n : ℝ) + 1)) + 2 * 3268) * ((m : ℝ) + n) +
        2 ^ (k.D + 1) * 3268 := by
  have hI : ∀ ω, (nodeSpecN (p := p) hk hD hw ω).In 0 (node0 G hR) S0 := fun ω => by
    refine ⟨⟨⟨Lb, hR, hLT⟩, hW, ?_⟩, (toFins_map (ids_lt hR)).symm⟩
    have := KKTNode13.rk_le_card (G := G) (∅ : Finset (Fin m)) univ
    simp only [Fintype.card_fin, pow_zero, mul_one] at this ⊢
    exact this
  have h := run_expectedK compatN hw (fun ω => nodeSpecN (p := p) hk hD hw ω)
    (by positivity) (by norm_num) stageBoundN
    (fun x => le_of_eq (by unfold scN cNpre cNmid cNpost; rw [ord_len x]))
    (fun _ => by norm_num) (node0 G hR) univ rfl S0 hI
  refine ⟨fun ω => triple_conseq (h.1 ω) (fun _ h => h) (fun o st hst => ⟨hst.1, ?_⟩) le_rfl, ?_⟩
  · have := hst.2.1
    rwa [KKTRec.msfOf_eq_maxST hT hw.injOn] at this
  · have h2 := h.2
    rw [Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h2
    exact h2

/-- **`O((log n + 1)(m + n))`**: with `4^{D−1} ≤ n` (e.g. `D = ⌊log₄ n⌋ + 1`), the expected cost
is at most `3268 + 2(3a + 6536)(m + n) + 4n·3268`, `a = 8800(⌈log₂ n⌉ + 1)`. -/
theorem kktProg_expected_log (hk : KOK2 w n m k) (hD : (n : ℝ) < 4 ^ k.D)
    (hDn : 4 ^ (k.D - 1) ≤ n)
    {G : Multigraph (Fin n) (Fin m)} {wt : Fin m → ℝ} (hw : Function.Injective wt)
    (S0 : State) {Lb : Fin n → ℕ}
    (hR : RepL G ∅ univ Lb (listAt S0.mem (Lst k.H m 0) (S0.mem (LEN k.H m 0))))
    (hLT : ListLT (listAt S0.mem (Lst k.H m 0) (S0.mem (LEN k.H m 0))) n)
    (hW : Glob (n := n) wt k S0) {T : Finset (Fin m)} (hT : G.IsMaxSTOn univ wt T) :
    (∀ ω, Triple w p ω (· = S0) (KKTNode10.listNode (stages2 m k) 0 k.D)
      (fun o st => o = .normal ∧ IdList T (listAt st.mem (SL k.H m 0) (st.mem (SLEN k.H m 0))))
      (kktCostN G wt k hR S0.pos ω)) ∧
    ∫ ω, (kktCostN G wt k hR S0.pos ω : ℝ) ∂coins ≤
      3268 + 2 * (3 * (8800 * ((Nat.clog 2 n : ℝ) + 1)) + 2 * 3268) * ((m : ℝ) + n) +
        4 * n * 3268 := by
  obtain ⟨h1, h2⟩ := kktProg_expected (p := p) hk hD hw S0 hR hLT hW hT
  refine ⟨h1, h2.trans ?_⟩
  have hD1 : 1 ≤ k.D := by
    by_contra h0
    have h00 : k.D = 0 := by omega
    rw [h00, pow_zero] at hD
    have := hk.hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast this
    linarith
  have h3 := two_pow_le hDn
  rw [show k.D - 1 + 2 = k.D + 1 by omega] at h3
  nlinarith

end Main

end

end ExactMinCut.Model.Programs.KKTNode27

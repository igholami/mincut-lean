import Mathlib
import ExactMinCut.Model.Programs.KKTNode17

/-!
# KKT: sampling only the compacted list (closing the reader–machine gap)

`KKTNode17` connects the shared bit stream to the coin-tree law for a reader that, at a node
`(B, Y)`, reads one coin per edge of `Y₁ = Y \ boruvka2Sel B Y`. The verified machine node instead
samples only its **compacted list**: the edges of `Y₁` that are not loops after contracting
`B₁ = B ∪ boruvka2Sel B Y` (`KKTList.nlSet B₁ Y₁`). This file shows that this changes nothing.

**(1) Loops are irrelevant.** Write `Y ≈_B Y'` for `nlSet B Y = nlSet B Y'` (same non-loop edges
modulo `B`).
* `joined_heavier_congr`: connectivity through `B ∪ heavier Y e` only depends on `nlSet B Y`.
* `msfOf_congr`, `msfOf_nl`: `msfOf B Y = msfOf B (nlSet B Y)`; in general `msfOf` only depends on
  `nlSet B Y`.
* `lightB_congrF`, `lightB_congrY`, `lightB_nl`: `lightB B F Y` only depends on `nlSet B F` and
  `nlSet B Y`.
* `boruvkaSel_congr`, `boruvka2Sel_congr`: the Borůvka selections only see non-loop edges.
* `kkt_congr`: the KKT recursion's output (two Borůvka rounds per level) only depends on `nlSet`.
* `B1_congr`, `Y1_nl`, `Sm_nl`, `Lt_congr` and **`listCost_congr`**: the per-node data of the
  recursion and the whole list cost only depend on `nlSet B Y`.

**(2) The compacted-list reader.** For any listing `ls` of the compacted lists (`NLList`: `ls p`
is duplicate-free with members exactly `nlSet B₁ Y₁`, in whatever order the machine stores them;
`kLstNL` is one such listing), the reader `rd ls kL kR` reads one coin per compacted-list entry.
* `Sm_maskNL`: the masked sample is the compacted part of the full sample.
* `Lt_maskNL`: the light set is unchanged by masking.
* **`listCost_maskT_NL`**: the list cost of the masked tree equals that of the full tree.

**(3) Expected cost.** **`kkt_stream_listCost_NL`**: `E_coins[listCost (rd ls …)] ≤
b + 2(3a + 2b)(|X| + n)`; `kkt_stream_listCost_NL_log` with `a = C(log₂ n + 1)`.

**(4) The machine condition.** **`machine_cost_le_NL`**: a measurable machine cost
`0 ≤ c ω ≤ listCost (rd ls … ω).1 ∅ X` for every stream `ω` has the same expected bound. The
reader's reads are explicit:
* `rd_succ`: at a node `p` from position `pos` the run reads the compacted-list coins, then the
  left child from `pos + |ls p|`, then the right child from where the left subtree ended
  (`KKTNode17.rd_snd` gives that end position);
* `rOf_getElem`: the `i`-th listed entry `(ls p)[i]` gets the bit `ω (pos + i)`;
* `Sm_rOf`: the left child's edge set (the sample) is exactly the listed entries whose bit is set,
  `{(ls p)[i] | ω (pos + i)}`.

So a machine meets the condition if, at each node, it reads one fair bit per entry of its
compacted list in the order `ls p` at consecutive positions, keeps the entries whose bit is set,
recurses on that sample and then on the light set, and costs at most the list cost per node.
This is the order of `KKTNode11.sampListR` (bit `pos + j` for list entry `j`).

**Not covered.** No machine program is shown here to satisfy the pointwise hypothesis of
`machine_cost_le_NL`; that needs the concrete node program's per-node costs and its read positions
(`KKTNode14`-style) matched to `rd`.
-/

universe u

namespace ExactMinCut.Model.Programs.KKTNode18

open MeasureTheory Finset Classical ExactMinCut.Graph ExactMinCut.Graph.KKTRec
  ExactMinCut.Graph.KKTCost ExactMinCut.Model.Programs.KKTList ExactMinCut.Model.Programs.KKTNode17

noncomputable section

variable {V : Type*} {E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E) (w : E → ℝ)

/-! ### Loops are irrelevant -/

section Loops

lemma mem_nlSet {B Y : Finset E} {e : E} :
    e ∈ nlSet G B Y ↔ e ∈ Y ∧ ¬G.Joined B (G.ends e).1 (G.ends e).2 := mem_filter

lemma nlSet_idem (B Y : Finset E) : nlSet G B (nlSet G B Y) = nlSet G B Y := by
  ext e; simp only [mem_nlSet]; tauto

/-- An edge of `Y` that is not a loop modulo `B` lies in every `Y'` with the same non-loop part. -/
lemma mem_of_nl {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') {e : E} (heY : e ∈ Y)
    (hn : ¬G.Joined B (G.ends e).1 (G.ends e).2) : e ∈ Y' := by
  have : e ∈ nlSet G B Y := (mem_nlSet G).2 ⟨heY, hn⟩
  rw [h] at this
  exact ((mem_nlSet G).1 this).1

lemma joined_union_left {B H : Finset E} {u v : V} (hj : G.Joined B u v) :
    G.Joined (B ∪ H) u v := Section08.joined_mono G subset_union_left hj

/-- Connectivity through `B ∪ heavier Y e` only sees the non-loop part of `Y`. -/
lemma joined_heavier_nl (B Y : Finset E) (e : E) {u v : V} :
    G.Joined (B ∪ heavier w Y e) u v ↔ G.Joined (B ∪ heavier w (nlSet G B Y) e) u v := by
  constructor
  · intro h
    refine Section08.joined_lift G (fun f hf => ?_) h
    rcases mem_union.1 hf with hf | hf
    · exact Section08.joined_of_mem G (mem_union_left _ hf)
    by_cases hj : G.Joined B (G.ends f).1 (G.ends f).2
    · exact joined_union_left G hj
    · refine Section08.joined_of_mem G (mem_union_right _ ?_)
      obtain ⟨hfY, hw'⟩ := mem_filter.1 hf
      exact mem_filter.2 ⟨(mem_nlSet G).2 ⟨hfY, hj⟩, hw'⟩
  · exact Section08.joined_mono G
      (union_subset_union (subset_refl _) (heavier_mono (filter_subset _ _) e))

lemma joined_heavier_congr {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') (e : E)
    {u v : V} :
    G.Joined (B ∪ heavier w Y e) u v ↔ G.Joined (B ∪ heavier w Y' e) u v := by
  rw [joined_heavier_nl G w B Y, joined_heavier_nl G w B Y', h]

lemma msfOf_sub {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') :
    msfOf G w B Y ⊆ msfOf G w B Y' := by
  intro e he
  obtain ⟨heY, hn⟩ := mem_filter.1 he
  refine mem_filter.2 ⟨mem_of_nl G h heY (fun hj => hn (joined_union_left G hj)), ?_⟩
  exact fun hj => hn ((joined_heavier_congr G w h e).2 hj)

/-- **`msfOf` only depends on the non-loop part.** -/
theorem msfOf_congr {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') :
    msfOf G w B Y = msfOf G w B Y' :=
  Subset.antisymm (msfOf_sub G w h) (msfOf_sub G w h.symm)

/-- **Dropping loops leaves the forest unchanged.** -/
theorem msfOf_nl (B Y : Finset E) : msfOf G w B (nlSet G B Y) = msfOf G w B Y :=
  msfOf_congr G w (nlSet_idem G B Y)

/-- `lightB` only depends on the non-loop part of the forest. -/
theorem lightB_congrF {B F F' : Finset E} (h : nlSet G B F = nlSet G B F') (Y : Finset E) :
    lightB G w B F Y = lightB G w B F' Y := by
  ext e
  simp only [lightB, mem_filter]
  rw [joined_heavier_congr G w h e]

lemma lightB_sub {B F Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') :
    lightB G w B F Y ⊆ lightB G w B F Y' := by
  intro e he
  obtain ⟨heY, hn⟩ := mem_filter.1 he
  exact mem_filter.2 ⟨mem_of_nl G h heY (fun hj => hn (joined_union_left G hj)), hn⟩

/-- `lightB` only depends on the non-loop part of the edge set it filters. -/
theorem lightB_congrY {B F Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') :
    lightB G w B F Y = lightB G w B F Y' :=
  Subset.antisymm (lightB_sub G w h) (lightB_sub G w h.symm)

theorem lightB_nl (B F Y : Finset E) : lightB G w B F (nlSet G B Y) = lightB G w B F Y :=
  lightB_congrY G w (nlSet_idem G B Y)

/-- An edge crossing a `B`-component is not a loop modulo `B`. -/
lemma not_joined_of_crosses {B : Finset E} {v : V} {f : E} (hc : G.Crosses (comp G B v) f) :
    ¬G.Joined B (G.ends f).1 (G.ends f).2 := by
  intro hj
  unfold Multigraph.Crosses at hc
  apply hc
  simp only [comp, mem_filter, mem_univ, true_and]
  exact propext ⟨fun h1 => Section08.joined_trans G h1 hj,
    fun h2 => Section08.joined_trans G h2 (Section08.joined_symm G hj)⟩

lemma boruvkaSel_sub {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') :
    boruvkaSel G w B Y ⊆ boruvkaSel G w B Y' := by
  intro e he
  obtain ⟨heY, v, hc, hmax⟩ := mem_filter.1 he
  refine mem_filter.2 ⟨mem_of_nl G h heY (not_joined_of_crosses G hc), v, hc, fun f hf hcf => ?_⟩
  exact hmax f (mem_of_nl G h.symm hf (not_joined_of_crosses G hcf)) hcf

/-- **The Borůvka selection only sees non-loop edges.** -/
theorem boruvkaSel_congr {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') :
    boruvkaSel G w B Y = boruvkaSel G w B Y' :=
  Subset.antisymm (boruvkaSel_sub G w h) (boruvkaSel_sub G w h.symm)

/-- Restricting by a common predicate and contracting more preserves `≈`. -/
lemma nlSet_congr_sub {B B' Y Y' Z Z' : Finset E} (h : nlSet G B Y = nlSet G B Y')
    (hB : B ⊆ B') (q : E → Prop) (hZ : ∀ e, e ∈ Z ↔ e ∈ Y ∧ q e)
    (hZ' : ∀ e, e ∈ Z' ↔ e ∈ Y' ∧ q e) : nlSet G B' Z = nlSet G B' Z' := by
  ext e
  simp only [mem_nlSet, hZ, hZ']
  constructor
  · rintro ⟨⟨heY, hq⟩, hn⟩
    exact ⟨⟨mem_of_nl G h heY (fun hj => hn (Section08.joined_mono G hB hj)), hq⟩, hn⟩
  · rintro ⟨⟨heY, hq⟩, hn⟩
    exact ⟨⟨mem_of_nl G h.symm heY (fun hj => hn (Section08.joined_mono G hB hj)), hq⟩, hn⟩

/-- **Two Borůvka rounds only see non-loop edges.** -/
theorem boruvka2Sel_congr {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') :
    boruvka2Sel G w B Y = boruvka2Sel G w B Y' := by
  have h1 := boruvkaSel_congr G w h
  unfold boruvka2Sel
  rw [h1]
  congr 1
  refine boruvkaSel_congr G w ?_
  exact nlSet_congr_sub G h subset_union_left (fun e => e ∉ boruvkaSel G w B Y')
    (fun _ => mem_sdiff) (fun _ => mem_sdiff)

/-- **The KKT recursion's output only depends on the non-loop part.** -/
theorem kkt_congr (hw : Function.Injective w) (d : ℕ) (p : List Bool)
    (ω : List Bool → E → Bool) {B Y Y' : Finset E} (hd : Disjoint B Y) (hd' : Disjoint B Y')
    (h : nlSet G B Y = nlSet G B Y') :
    kkt G w (boruvka2Sel G w) d p ω B Y = kkt G w (boruvka2Sel G w) d p ω B Y' := by
  rw [kkt_boruvka2_correct hw d p ω hd, kkt_boruvka2_correct hw d p ω hd', msfOf_congr G w h]

/-! #### The per-node data and the list cost -/

theorem B1_congr {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') :
    B1 G w B Y = B1 G w B Y' := by
  unfold B1; rw [boruvka2Sel_congr G w h]

theorem Y1_nl {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') :
    nlSet G (B1 G w B Y) (Y1 G w B Y) = nlSet G (B1 G w B Y) (Y1 G w B Y') :=
  nlSet_congr_sub G h subset_union_left (fun e => e ∉ boruvka2Sel G w B Y)
    (fun e => by simp only [Y1, mem_sdiff])
    (fun e => by simp only [Y1, mem_sdiff, boruvka2Sel_congr G w h])

theorem Sm_nl {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') (r : E → Bool) :
    nlSet G (B1 G w B Y) (Sm G w B Y r) = nlSet G (B1 G w B Y) (Sm G w B Y' r) :=
  nlSet_congr_sub G h subset_union_left (fun e => e ∉ boruvka2Sel G w B Y ∧ r e = true)
    (fun e => by simp only [Sm, Y1, mem_filter, mem_sdiff, and_assoc])
    (fun e => by simp only [Sm, Y1, mem_filter, mem_sdiff, and_assoc, boruvka2Sel_congr G w h])

theorem Lt_congr {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') (r : E → Bool) :
    Lt G w B Y r = Lt G w B Y' r := by
  have hB := B1_congr G w h
  unfold Lt
  rw [msfOf_congr G w (Sm_nl G w h r), lightB_congrY G w (Y1_nl G w h), hB]

lemma nl_congr {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') : nl G B Y = nl G B Y' := by
  rw [nl_eq_card, nl_eq_card, h]

lemma nt_congr {B Y Y' : Finset E} (h : nlSet G B Y = nlSet G B Y') : nt G B Y = nt G B Y' := by
  unfold nt ntSet; rw [h]

/-- **The list cost only depends on the non-loop part of the node's edge set.** -/
theorem listCost_congr (a b : ℝ) : ∀ (d : ℕ) (t : CT E d) (B Y Y' : Finset E),
    nlSet G B Y = nlSet G B Y' → listCost G w a b d t B Y = listCost G w a b d t B Y'
  | 0, _, B, Y, Y', h => by simp only [listCost, nl_congr G h, nt_congr G h]
  | d + 1, .node r tl tr, B, Y, Y', h => by
    simp only [listCost]
    rw [nl_congr G h, nt_congr G h, listCost_congr a b d tl _ _ _ (Sm_nl G w h r),
      Lt_congr G w h r, B1_congr G w h]

end Loops

/-! ### The compacted-list reader -/

section Reader

/-- A listing of every node's compacted list: duplicate-free, with members exactly the edges of
`Y₁` that are not loops modulo `B₁`. The order is arbitrary (the machine's list order). -/
def NLList (ls : Finset E × Finset E → List E) : Prop :=
  ∀ p, (ls p).Nodup ∧ ∀ e, e ∈ ls p ↔ e ∈ nlSet G (B1 G w p.1 p.2) (Y1 G w p.1 p.2)

/-- One such listing. -/
def kLstNL (p : Finset E × Finset E) : List E := (nlSet G (B1 G w p.1 p.2) (Y1 G w p.1 p.2)).toList

theorem kLstNL_ok : NLList G w (kLstNL G w) := fun _ =>
  ⟨Finset.nodup_toList _, fun _ => Finset.mem_toList⟩

variable {G w} {ls : Finset E × Finset E → List E}

/-- **The masked sample is the compacted part of the full sample.** -/
theorem Sm_maskNL (hls : NLList G w ls) (p : Finset E × Finset E) (r : E → Bool) :
    Sm G w p.1 p.2 (mask ls p r) = nlSet G (B1 G w p.1 p.2) (Sm G w p.1 p.2 r) := by
  ext e
  have hmem := (hls p).2 e
  rw [mem_nlSet] at hmem
  simp only [Sm, mem_filter, mem_nlSet]
  rw [show mask ls p r e = if e ∈ ls p then r e else false from rfl]
  by_cases he : e ∈ ls p
  · simp only [he, ↓reduceIte]
    have := hmem.1 he
    tauto
  · simp only [he, ↓reduceIte]
    constructor
    · rintro ⟨-, h⟩; exact absurd h (by simp)
    · rintro ⟨⟨h1, -⟩, h3⟩; exact absurd (hmem.2 ⟨h1, h3⟩) he

/-- **The light set is unchanged by masking.** -/
theorem Lt_maskNL (hls : NLList G w ls) (p : Finset E × Finset E) (r : E → Bool) :
    Lt G w p.1 p.2 (mask ls p r) = Lt G w p.1 p.2 r := by
  unfold Lt
  rw [Sm_maskNL hls, msfOf_nl]

/-- **The list cost of the masked tree equals that of the full tree.** -/
theorem listCost_maskT_NL (hls : NLList G w ls) (a b : ℝ) :
    ∀ (d : ℕ) (p : Finset E × Finset E) (t : CT E d),
      listCost G w a b d (maskT ls (kL G w) (kR G w) d p t) p.1 p.2 =
        listCost G w a b d t p.1 p.2
  | 0, _, _ => by simp [maskT]
  | d + 1, p, .node r tl tr => by
    have hl := listCost_maskT_NL hls a b d (kL G w p (mask ls p r)) tl
    have hr := listCost_maskT_NL hls a b d (kR G w p (mask ls p r)) tr
    simp only [kL, kR] at hl hr
    simp only [maskT, listCost, kL, kR]
    rw [hl, hr, Lt_maskNL hls p r,
      listCost_congr G w a b d tl (B1 G w p.1 p.2) (Sm G w p.1 p.2 (mask ls p r))
        (Sm G w p.1 p.2 r) (by rw [Sm_maskNL hls p r, nlSet_idem])]

/-- **Expected list cost of the stream-driven KKT recursion sampling only the compacted lists.** -/
theorem kkt_stream_listCost_NL (hls : NLList G w ls) (hw : Function.Injective w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) (X : Finset E) (pos : ℕ) :
    ∫ ω, listCost G w a b d (rd ls (kL G w) (kR G w) d (∅, X) pos ω).1 ∅ X ∂coins ≤
      b + 2 * (3 * a + 2 * b) * (X.card + Fintype.card V) := by
  rw [integral_rd ls (kL G w) (kR G w) (fun p => (hls p).1) d (∅, X) pos
    (fun t => listCost G w a b d t ∅ X)]
  have h := fun t => listCost_maskT_NL hls a b d (∅, X) t
  simp only at h
  simp_rw [h]
  exact Ex_listCost G w hw ha hb d X

/-- With the logarithmic filter factor `a = C(log₂ n + 1)`. -/
theorem kkt_stream_listCost_NL_log (hls : NLList G w ls) (hw : Function.Injective w) {C b : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) (d : ℕ) (X : Finset E) (pos : ℕ) :
    ∫ ω, listCost G w (C * (Real.logb 2 (Fintype.card V) + 1)) b d
        (rd ls (kL G w) (kR G w) d (∅, X) pos ω).1 ∅ X ∂coins ≤
      b + 2 * (3 * (C * (Real.logb 2 (Fintype.card V) + 1)) + 2 * b) *
        (X.card + Fintype.card V) := by
  have hl : 0 ≤ Real.logb 2 (Fintype.card V) + 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · rw [h]; simp
    · have : 0 ≤ Real.logb 2 (Fintype.card V) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
      linarith
  exact kkt_stream_listCost_NL hls hw (mul_nonneg hC hl) hb d X pos

/-- **The machine condition.** A measurable machine cost bounded pointwise by the list cost of the
coin tree the compacted-list reader reads has the same expected bound. -/
theorem machine_cost_le_NL (hls : NLList G w ls) (hw : Function.Injective w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) (X : Finset E) (pos : ℕ) (c : (ℕ → Bool) → ℝ)
    (hc : Measurable c) (hc0 : ∀ ω, 0 ≤ c ω)
    (hcle : ∀ ω, c ω ≤ listCost G w a b d (rd ls (kL G w) (kR G w) d (∅, X) pos ω).1 ∅ X) :
    ∫ ω, c ω ∂coins ≤ b + 2 * (3 * a + 2 * b) * (X.card + Fintype.card V) := by
  have hg := integrable_rd (Lst := ls) (L := kL G w) (R := kR G w) d (∅, X) pos
    (fun p => (hls p).1) (fun t => listCost G w a b d t ∅ X)
  have hci : Integrable c coins :=
    hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 ω)]; exact hcle ω)
  exact (integral_mono hci hg hcle).trans (kkt_stream_listCost_NL hls hw ha hb d X pos)

/-! ### The reads, explicitly -/

/-- One node of the run: the node's coins from `pos`, the left child from `pos + |ls p|`, the right
child from where the left subtree ended. -/
theorem rd_succ (d : ℕ) (p : Finset E × Finset E) (pos : ℕ) (ω : ℕ → Bool) :
    rd ls (kL G w) (kR G w) (d + 1) p pos ω =
      (.node (rOf ls p pos ω)
          (rd ls (kL G w) (kR G w) d (kL G w p (rOf ls p pos ω)) (pos + (ls p).length) ω).1
          (rd ls (kL G w) (kR G w) d (kR G w p (rOf ls p pos ω))
            (rd ls (kL G w) (kR G w) d (kL G w p (rOf ls p pos ω))
              (pos + (ls p).length) ω).2 ω).1,
        (rd ls (kL G w) (kR G w) d (kR G w p (rOf ls p pos ω))
            (rd ls (kL G w) (kR G w) d (kL G w p (rOf ls p pos ω))
              (pos + (ls p).length) ω).2 ω).2) := rfl

/-- **The `i`-th listed entry gets the bit at position `pos + i`.** -/
theorem rOf_getElem (hls : NLList G w ls) (p : Finset E × Finset E) (pos : ℕ) (ω : ℕ → Bool)
    (i : ℕ) (hi : i < (ls p).length) : rOf ls p pos ω (ls p)[i] = ω (pos + i) := by
  unfold rOf
  simp only [List.getElem_mem hi, ↓reduceIte, List.Nodup.idxOf_getElem (hls p).1 i hi]

/-- **The sample is the listed entries whose bit is set.** -/
theorem Sm_rOf (hls : NLList G w ls) (p : Finset E × Finset E) (pos : ℕ) (ω : ℕ → Bool) (e : E) :
    e ∈ Sm G w p.1 p.2 (rOf ls p pos ω) ↔
      ∃ i, ∃ hi : i < (ls p).length, (ls p)[i] = e ∧ ω (pos + i) = true := by
  have hmem := (hls p).2 e
  rw [mem_nlSet] at hmem
  simp only [Sm, mem_filter]
  constructor
  · rintro ⟨-, h⟩
    unfold rOf at h
    by_cases he : e ∈ ls p
    · simp only [he, ↓reduceIte] at h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact ⟨i, hi, rfl, by rwa [List.Nodup.idxOf_getElem (hls p).1 i hi] at h⟩
    · simp [he] at h
  · rintro ⟨i, hi, rfl, hb⟩
    refine ⟨(hmem.1 (List.getElem_mem hi)).1, ?_⟩
    rw [rOf_getElem hls p pos ω i hi]; exact hb

end Reader

end

end ExactMinCut.Model.Programs.KKTNode18

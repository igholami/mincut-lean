import Mathlib
import ExactMinCut.Model.Programs.KKTCostIface
import ExactMinCut.Model.Programs.KKTNode20

/-!
# KKT: the run cost of the node recursion, history-dependent listings, expected cost

`KKTCostIface.machine_expected_depth` bounds the expected cost of a machine whose cost on the
stream `ω` is at most the fixed-depth cost model `mcostT` of the coin tree that the compacted-list
reader `rd` reads, **with a listing `ls` that is a function of the node `(B, Y)` only**. The
machine's list order at a node, however, is produced by the run (renumbering, Borůvka compaction,
sampling, light filtering all keep the order of their input), so it depends on the history of
the run, not only on the sets `(B, Y)`.

This file removes that restriction and connects the cost model to the actual recursion
`KKTNode10.listNode`:

* **History-dependent nodes.** The reader `KKTNode17.rd` is generic in its node type `X`. A
  `Compat` node structure is an `X` with a projection `α : X → (B, Y)`, a listing `Lst x` that is
  duplicate-free with members exactly the compacted list of `α x` (in *any* order, which may
  depend on the history stored in `x`), and children `L`, `R` that project to the KKT children.
  * `Sm_maskX`, `Lt_maskX`, `listCost_maskX`: masking with such a listing changes neither the
    light set nor the list cost.
  * **`streamX_listCost`**: the expected list cost of the stream-driven recursion is at most
    `b + 2(3a + 2b)(|X| + n)` for every compatible history-dependent listing.
  * **`machineX_expected`**: the corresponding bound for any measurable cost below `mcostT`.
* **The run cost of the recursion (`NodeSpecR`).** A stage interface over `X` in which
  * `pre` records the Borůvka edges of `α x`, leaves the child, puts the node `L x r` with
    `r = rOf Lst x pos ω` (the coins at the current stream position) into the next level, and
    advances the stream position by exactly `|Lst x|`;
  * `mid` puts the light node `R x r` into the next level, `post` appends, `leaf` outputs the
    forest, all without reading bits;
  * every stage cost is a function `cpre x`, `cmid x`, `cpost x`, `cleaf x` of the node.

  **`run_ok`**: for every bit stream, `listNode` halts with the maximum spanning forest of the
  node in its output, the stream position at the reader's end position, and cost at most
  `costT d x (rd …).1`, the cost of the coin tree the reader reads.
  **`costT_le_mcostT`**: with stage costs bounded by functions of `α x`, this is at most
  `mcostT`. **`run_expected`**: hence, for every bit stream the program halts within the
  pointwise bound `costT … (rd …).1`, and this bound has expectation at most
  `b + 2(3a + 2b)(|X| + n) + 2^{d+1} b`.

**Not covered.** The concrete per-node-size stages of `KKTNode20`–`22` are not shown to satisfy
`NodeSpecR`: their triples state the child lists only up to the represented set (`RepL`) and do
not state the stream position, so the exact list order (needed to identify `Lst x` with the
machine's order) and the position after `pre` are not established there.
-/

universe u

namespace ExactMinCut.Model.Programs.KKTNode23

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Graph.KKTRec
  ExactMinCut.Graph.KKTCost ExactMinCut.Model.Programs.KKTList ExactMinCut.Model.Programs.KKTNode17
  ExactMinCut.Model.Programs.KKTNode18 ExactMinCut.Model.Programs.KKTCostIface
open ExactMinCut.Model.Programs.KKTNode10 (Stages listNode)

noncomputable section

variable {V : Type*} {E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E) (w : E → ℝ)
variable {X : Type*} (α : X → Finset E × Finset E) (Lst : X → List E)
  (L R : X → (E → Bool) → X)

/-! ### History-dependent compatible listings -/

/-- A node structure compatible with the KKT recursion: `Lst x` lists exactly the compacted list
of `α x` (in any order), and the children project to the KKT children. -/
structure Compat : Prop where
  nodup : ∀ x, (Lst x).Nodup
  mem : ∀ x e, e ∈ Lst x ↔ e ∈ nlSet G (B1 G w (α x).1 (α x).2) (Y1 G w (α x).1 (α x).2)
  hL : ∀ x r, α (L x r) = kL G w (α x) r
  hR : ∀ x r, α (R x r) = kR G w (α x) r

variable {G w α Lst L R}

open Classical in
/-- A pair listing that agrees with `Lst x` at `α x` and is the canonical compacted list
elsewhere. -/
def lsAt (x : X) (q : Finset E × Finset E) : List E :=
  if q = α x then Lst x else kLstNL G w q

lemma lsAt_ok (hc : Compat G w α Lst L R) (x : X) :
    NLList G w (lsAt (G := G) (w := w) (α := α) (Lst := Lst) x) := by
  intro q
  unfold lsAt
  split_ifs with h
  · subst h; exact ⟨hc.nodup x, hc.mem x⟩
  · exact kLstNL_ok G w q

lemma mask_lsAt (x : X) (r : E → Bool) :
    mask (lsAt (G := G) (w := w) (α := α) (Lst := Lst) x) (α x) r = mask Lst x r := by
  funext e
  simp only [mask, lsAt]
  simp

/-- Masking with a compatible listing: the masked sample is the compacted full sample. -/
theorem Sm_maskX (hc : Compat G w α Lst L R) (x : X) (r : E → Bool) :
    Sm G w (α x).1 (α x).2 (mask Lst x r) =
      nlSet G (B1 G w (α x).1 (α x).2) (Sm G w (α x).1 (α x).2 r) := by
  rw [← mask_lsAt (G := G) (w := w) (α := α) (Lst := Lst) x r]
  exact Sm_maskNL (lsAt_ok hc x) (α x) r

/-- Masking with a compatible listing leaves the light set unchanged. -/
theorem Lt_maskX (hc : Compat G w α Lst L R) (x : X) (r : E → Bool) :
    Lt G w (α x).1 (α x).2 (mask Lst x r) = Lt G w (α x).1 (α x).2 r := by
  rw [← mask_lsAt (G := G) (w := w) (α := α) (Lst := Lst) x r]
  exact Lt_maskNL (lsAt_ok hc x) (α x) r

/-- **The list cost only sees the listed coins**, for any compatible history-dependent listing. -/
theorem listCost_maskX (hc : Compat G w α Lst L R) (a b : ℝ) :
    ∀ (d : ℕ) (x : X) (t : CT E d),
      listCost G w a b d (maskT Lst L R d x t) (α x).1 (α x).2 =
        listCost G w a b d t (α x).1 (α x).2
  | 0, _, _ => by simp [maskT]
  | d + 1, x, .node r tl tr => by
    have hl := listCost_maskX hc a b d (L x (mask Lst x r)) tl
    have hr := listCost_maskX hc a b d (R x (mask Lst x r)) tr
    rw [hc.hL] at hl
    rw [hc.hR] at hr
    simp only [kL, kR] at hl hr
    simp only [maskT, listCost]
    rw [hl, hr, Lt_maskX hc x r,
      listCost_congr G w a b d tl (B1 G w (α x).1 (α x).2) (Sm G w (α x).1 (α x).2 (mask Lst x r))
        (Sm G w (α x).1 (α x).2 r) (by rw [Sm_maskX hc x r, nlSet_idem])]

/-- **Expected list cost with a history-dependent compatible listing.** -/
theorem streamX_listCost (hc : Compat G w α Lst L R) (hw : Function.Injective w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) (x₀ : X) (Xs : Finset E) (hx₀ : α x₀ = (∅, Xs))
    (pos : ℕ) :
    ∫ ω, listCost G w a b d (rd Lst L R d x₀ pos ω).1 ∅ Xs ∂coins ≤
      b + 2 * (3 * a + 2 * b) * (Xs.card + Fintype.card V) := by
  rw [integral_rd Lst L R hc.nodup d x₀ pos (fun t => listCost G w a b d t ∅ Xs)]
  have h : ∀ t, listCost G w a b d (maskT Lst L R d x₀ t) ∅ Xs = listCost G w a b d t ∅ Xs := by
    intro t
    have := listCost_maskX hc a b d x₀ t
    rw [hx₀] at this
    exact this
  simp_rw [h]
  exact Ex_listCost G w hw ha hb d Xs

/-- **Expected cost of a machine bounded by the fixed-depth cost model**, history-dependent
listing. -/
theorem machineX_expected (hc : Compat G w α Lst L R) (hw : Function.Injective w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {sc lc : Finset E → Finset E → ℝ} (hS : StageBound G a b sc lc)
    (d : ℕ) (x₀ : X) (Xs : Finset E) (hx₀ : α x₀ = (∅, Xs)) (pos : ℕ)
    (c : (ℕ → Bool) → ℝ) (hcm : AEStronglyMeasurable c coins) (hc0 : ∀ ω, 0 ≤ c ω)
    (hcle : ∀ ω, c ω ≤ mcostT G w sc lc d (rd Lst L R d x₀ pos ω).1 ∅ Xs) :
    ∫ ω, c ω ∂coins ≤
      b + 2 * (3 * a + 2 * b) * (Xs.card + Fintype.card V) + 2 ^ (d + 1) * b := by
  have : IsProbabilityMeasure coins := by unfold coins; infer_instance
  set K : ℝ := 2 ^ (d + 1) * b
  have hg := integrable_rd (Lst := Lst) (L := L) (R := R) d x₀ pos hc.nodup
    (fun t => listCost G w a b d t ∅ Xs + K)
  have hle : ∀ ω, c ω ≤ listCost G w a b d (rd Lst L R d x₀ pos ω).1 ∅ Xs + K :=
    fun ω => (hcle ω).trans (mcostT_le hb hS d _ ∅ Xs)
  have hci : Integrable c coins :=
    hg.mono' hcm (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 ω)]; exact hle ω)
  have hl := integrable_rd (Lst := Lst) (L := L) (R := R) d x₀ pos hc.nodup
    (fun t => listCost G w a b d t ∅ Xs)
  calc ∫ ω, c ω ∂coins
      ≤ ∫ ω, (listCost G w a b d (rd Lst L R d x₀ pos ω).1 ∅ Xs + K) ∂coins :=
        integral_mono hci hg hle
    _ = ∫ ω, listCost G w a b d (rd Lst L R d x₀ pos ω).1 ∅ Xs ∂coins + K := by
        rw [integral_add hl (integrable_const K), integral_const]
        simp
    _ ≤ b + 2 * (3 * a + 2 * b) * (Xs.card + Fintype.card V) + K := by
        have := streamX_listCost hc hw ha hb d x₀ Xs hx₀ pos
        linarith

/-! ### The run cost of the coin tree -/

variable (L R)

/-- The cost of the fixed-depth recursion on the coin tree `t`, with per-node stage costs, in the
shape of `KKTNode10.listNodeCost`. -/
def costT (cpre cmid cpost cleaf : X → ℕ) : (d : ℕ) → X → CT E d → ℕ
  | 0, x, _ => cleaf x
  | d + 1, x, .node r tl tr =>
    cpre x + (costT cpre cmid cpost cleaf d (L x r) tl +
      (cmid x + (costT cpre cmid cpost cleaf d (R x r) tr + cpost x + 1) + 1) + 1) + 1

variable {L R}

/-- **The run cost is at most the cost model**, when the stage costs are bounded by functions of
the projection `α x`. -/
theorem costT_le_mcostT (hc : Compat G w α Lst L R) {cpre cmid cpost cleaf : X → ℕ}
    {sc lc : Finset E → Finset E → ℝ}
    (hsc : ∀ x, ((cpre x + cmid x + cpost x + 4 : ℕ) : ℝ) ≤ sc (α x).1 (α x).2)
    (hlc : ∀ x, (cleaf x : ℝ) ≤ lc (α x).1 (α x).2) :
    ∀ (d : ℕ) (x : X) (t : CT E d),
      (costT L R cpre cmid cpost cleaf d x t : ℝ) ≤ mcostT G w sc lc d t (α x).1 (α x).2
  | 0, x, _ => by simpa [costT, mcostT] using hlc x
  | d + 1, x, .node r tl tr => by
    have hl := costT_le_mcostT hc hsc hlc d (L x r) tl
    have hr := costT_le_mcostT hc hsc hlc d (R x r) tr
    rw [hc.hL] at hl
    rw [hc.hR] at hr
    simp only [kL, kR] at hl hr
    simp only [costT, mcostT]
    have hs := hsc x
    push_cast at hs ⊢
    linarith

/-! ### The stage interface with node-dependent costs and stream positions -/

section Run

variable {w' : ℕ} {p : Program}

/-- **Stage interface over history-dependent nodes**, for one bit stream `ω`: the stages of
`KKTNode10.listNode` with node-dependent costs, the sample read at the current stream position
(`rOf Lst x st.pos ω`), and the stream position tracked exactly. -/
structure NodeSpecR (w' : ℕ) (p : Program) (ω : ℕ → Bool) (G : Multigraph V E) (w : E → ℝ)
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
      (fun o st => o = .normal ∧ Sel ℓ B' st ∧ In (ℓ + 1) (R x r) st ∧ st.pos = S1.pos ∧
        Fr ℓ S1 st) (cmid x)
  post_ok : ∀ ℓ, ℓ < D → ∀ x B' F S2, Disjoint B' F → Sel ℓ B' S2 → Out (ℓ + 1) F S2 →
    Triple w' p ω (· = S2) (St.post ℓ)
      (fun o st => o = .normal ∧ Out ℓ (B' ∪ F) st ∧ st.pos = S2.pos ∧ Fr ℓ S2 st) (cpost x)
  leaf_ok : ∀ x S0, In D x S0 →
    Triple w' p ω (· = S0) (St.leaf D)
      (fun o st => o = .normal ∧ Out D (msfOf G w (α x).1 (α x).2) st ∧ st.pos = S0.pos ∧
        Fr D S0 st) (cleaf x)

variable {ω : ℕ → Bool} {St : Stages} {D : ℕ} {cpre cmid cpost cleaf : X → ℕ}

lemma Y1_disj {B Y : Finset E} (hd : Disjoint B Y) :
    Disjoint (B1 G w B Y) (Y1 G w B Y) := KKTMachine.disj_step hd

/-- **The run theorem.** For the bit stream `ω`, the recursion halts with the maximum spanning
forest of the node in its output, the stream position at the end position of the reader, and
cost at most the cost of the coin tree the reader reads. -/
theorem run_ok (NS : NodeSpecR w' p ω G w α Lst L R St D cpre cmid cpost cleaf)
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
    obtain ⟨hsel3, hIn3, hpos3, hfr3⟩ := hS3
    have t2 := ih (ℓ + 1) hℓ1 (R x r) S3 hdR hIn3
    rw [hpos3, hpos2] at t2
    refine triple_seq (triple_conseq t2 (fun _ h => h) (Q' := fun o st => o = .normal ∧
        (NS.Sel ℓ B' st ∧ NS.Out (ℓ + 1) (msfOf G w (α (R x r)).1 (α (R x r)).2) st ∧
          st.pos = tR.2 ∧ NS.Fr ℓ S0 st)) ?_ le_rfl) (Boruvka.lift fun S4 hS4 => ?_)
    · rintro o st ⟨ho, hout, hp, hfr⟩
      exact ⟨ho, NS.sel_stab ℓ B' S3 st hsel3 hfr, hout, hp,
        NS.fr_trans ℓ S0 S3 st (NS.fr_trans ℓ S0 S2 S3 hfr2 hfr3) (NS.fr_succ ℓ S3 st hfr)⟩
    obtain ⟨hsel4, hout4, hpos4, hfr4⟩ := hS4
    have hdisj : Disjoint B' (msfOf G w (α (R x r)).1 (α (R x r)).2) := by
      refine Finset.disjoint_left.2 fun e he he' => ?_
      rw [hαR] at he'
      have h1 : e ∈ Y1 G w B Y := hLt (KKTNode20.msfOf_sub he')
      unfold Y1 at h1
      rw [Finset.mem_sdiff] at h1
      exact h1.2 he
    refine triple_conseq (NS.post_ok ℓ hlt x B' _ S4 hdisj hsel4 hout4) (fun _ h => h) ?_
      le_rfl
    rintro o st ⟨ho, hout, hp, hfr⟩
    refine ⟨ho, ?_, hp.trans hpos4, NS.fr_trans ℓ S0 S4 st hfr4 hfr⟩
    have hstep := KKTMachine.kkt_step (G := G) (w := w) hw hd
      (boruvka2Sel_subset hw hd) (S := Sm G w B Y r) hSm
    rw [hαR] at hout
    unfold Lt B1 Y1 at hout
    rw [hstep] at hout
    exact hout

/-- **Expected cost of the recursion run.** For every bit stream the recursion halts within the
pointwise bound `costT … (rd …).1` (with the maximum spanning forest as output), and this bound
has expectation at most `b + 2(3a + 2b)(|X| + n) + 2^{D+1} b`. -/
theorem run_expected (hc : Compat G w α Lst L R) (hw : Function.Injective w)
    (NS : ∀ ω, NodeSpecR w' p ω G w α Lst L R St D cpre cmid cpost cleaf)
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
    have h := run_ok (NS ω) hc hw D 0 (by omega) x₀ S0 hd (hI ω)
    rw [hx₀] at h
    exact triple_conseq h (fun _ h => h) (fun o st hst => ⟨hst.1, hst.2.1⟩) le_rfl
  · have hint := integrable_rd (Lst := Lst) (L := L) (R := R) D x₀ S0.pos hc.nodup
      (fun t => (costT L R cpre cmid cpost cleaf D x₀ t : ℝ))
    refine machineX_expected hc hw ha hb hS D x₀ Xs hx₀ S0.pos _ hint.aestronglyMeasurable
      (fun ω => Nat.cast_nonneg _) fun ω => ?_
    have := costT_le_mcostT hc hsc hlc D x₀ (rd Lst L R D x₀ S0.pos ω).1
    rw [hx₀] at this
    exact this

end Run

end

end ExactMinCut.Model.Programs.KKTNode23

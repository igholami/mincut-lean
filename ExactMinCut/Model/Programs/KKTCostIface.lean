import Mathlib
import ExactMinCut.Model.Programs.KKTNode18

/-!
# KKT: a size-dependent cost interface for the fixed-depth machine recursion

`KKTNode18.machine_cost_le_NL` bounds the expected cost of any machine whose cost on the stream
`ω` is at most the list cost `KKTList.listCost` of the coin tree that the compacted-list reader
`rd` collects. The concrete node program (`KKTNode10.listNode`) however recurses to a **fixed**
depth `D`, also below empty nodes, whereas `listCost` charges an empty node `b` and stops. This
file closes that gap abstractly, so a concrete node can plug in by proving per-stage bounds.

**The machine cost model.** `mcostT sc lc d t B Y` is the cost of a depth-`d` run on the coin
tree `t` (the tree `rd` reads from the stream): every internal node `(B, Y)` pays its stage cost
`sc B Y` and recurses on *both* children (sample and light set) regardless of emptiness; a depth-0
node pays the leaf cost `lc B Y`. The children are exactly those of the reader (`kL`, `kR`:
`(B₁, Sm)` and `(B₁, Lt)`), so `mcostT … (rd …).1` follows the run's read positions
(`KKTNode17.rd_succ`).

**Size-dependent stage bounds (`StageBound a b sc lc`).** `sc B Y ≤ a(nt + nl) + b` and the same
for `lc`, where `nl = |nlSet B Y|` is the compacted list length `M` and `nt` the number of touched
components. `stage_of_sizes` turns a per-node bound `a'(c + M) + b'` with renumbered label count
`c ≤ 2M` into this form (with `a = 3a'`).

**Results.**
* `nl_child_zero`: below an empty node (`nl = 0`) both children are empty.
* `mcostT_empty`: an empty depth-`d` subtree costs at most `(2^{d+1} − 1)·b`.
* **`mcostT_le`**: `mcostT d t B Y ≤ listCost a b d t B Y + 2^{d+1}·b` for every coin tree.
* **`machine_expected`**: a measurable machine cost `0 ≤ c ω ≤ mcostT … (rd ls …).1 ∅ X` has
  `E[c] ≤ b + 2(3a + 2b)(|X| + n) + 2^{d+1}·b`; `machine_expected_log` with `a = C(log₂ n + 1)`.
* `two_pow_le`: if `4^k ≤ n` then `2^{k+2} ≤ 4n`; so with depth `D = k + 1` and `4^k ≤ n` the
  overhead is `≤ 4nb` (**`machine_expected_depth`**: `E[c] = O((log n + 1)(m + n))`).

**Not covered.** No concrete machine program is shown here to satisfy the pointwise hypothesis
`c ω ≤ mcostT … (rd ls …).1 ∅ X`; that is the per-stage cost and read-position bookkeeping of the
concrete node.
-/

universe u

namespace ExactMinCut.Model.Programs.KKTCostIface

open MeasureTheory Finset Classical ExactMinCut.Graph ExactMinCut.Graph.KKTRec
  ExactMinCut.Graph.KKTCost ExactMinCut.Model.Programs.KKTList ExactMinCut.Model.Programs.KKTNode17
  ExactMinCut.Model.Programs.KKTNode18

noncomputable section

variable {V : Type*} {E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Multigraph V E) (w : E → ℝ)

/-! ### The machine cost model -/

/-- Cost of the fixed-depth recursion on a coin tree: stage cost `sc` at every internal node,
leaf cost `lc` at depth 0; both children are always visited. -/
def mcostT (sc lc : Finset E → Finset E → ℝ) : (d : ℕ) → CT E d → Finset E → Finset E → ℝ
  | 0, _, B, Y => lc B Y
  | d + 1, .node r tl tr, B, Y =>
    sc B Y + mcostT sc lc d tl (B1 G w B Y) (Sm G w B Y r) +
      mcostT sc lc d tr (B1 G w B Y) (Lt G w B Y r)

/-- Size-dependent stage bounds: every stage and leaf costs at most `a(nt + nl) + b`. -/
def StageBound (a b : ℝ) (sc lc : Finset E → Finset E → ℝ) : Prop :=
  (∀ B Y, sc B Y ≤ a * (nt G B Y + nl G B Y) + b) ∧
    (∀ B Y, lc B Y ≤ a * (nt G B Y + nl G B Y) + b)

/-- A per-node bound `a'(c + M) + b'` with `c ≤ 2M` and `M = nl` gives the stage bound form. -/
lemma stage_of_sizes {a' b' c M : ℝ} (ha : 0 ≤ a') (hc : c ≤ 2 * M) {B Y : Finset E}
    (hM : M = nl G B Y) :
    a' * (c + M) + b' ≤ 3 * a' * (nt G B Y + nl G B Y) + b' := by
  have h0 := nt_nonneg G B Y
  have : a' * (c + M) ≤ a' * (3 * nl G B Y) :=
    mul_le_mul_of_nonneg_left (by rw [← hM]; linarith) ha
  nlinarith

/-! ### Empty subtrees -/

lemma joined_mono' {F F' : Finset E} (h : F ⊆ F') {u v : V} (hj : G.Joined F u v) :
    G.Joined F' u v := by
  unfold Multigraph.Joined at hj ⊢
  induction hj with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨f, hf, hfe⟩ := hab
    exact ih.tail ⟨f, h hf, hfe⟩

lemma nl_zero_iff {B Y : Finset E} :
    nl G B Y = 0 ↔ ∀ e ∈ Y, G.Joined B (G.ends e).1 (G.ends e).2 := by
  unfold nl
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

lemma nl_mono_zero {B B' Y Y' : Finset E} (hB : B ⊆ B') (hY : Y' ⊆ Y) (h : nl G B Y = 0) :
    nl G B' Y' = 0 := by
  rw [nl_zero_iff] at h ⊢
  exact fun e he => joined_mono' G hB (h e (hY he))

lemma Y1_sub (B Y : Finset E) : Y1 G w B Y ⊆ Y := Finset.sdiff_subset

lemma Sm_sub (B Y : Finset E) (r : E → Bool) : Sm G w B Y r ⊆ Y :=
  (Finset.filter_subset _ _).trans (Y1_sub G w B Y)

lemma Lt_sub (B Y : Finset E) (r : E → Bool) : Lt G w B Y r ⊆ Y :=
  (Finset.filter_subset _ _).trans (Y1_sub G w B Y)

/-- Below an empty node both children are empty. -/
lemma nl_child_zero {B Y : Finset E} (h : nl G B Y = 0) (r : E → Bool) :
    nl G (B1 G w B Y) (Sm G w B Y r) = 0 ∧ nl G (B1 G w B Y) (Lt G w B Y r) = 0 :=
  ⟨nl_mono_zero G Finset.subset_union_left (Sm_sub G w B Y r) h,
    nl_mono_zero G Finset.subset_union_left (Lt_sub G w B Y r) h⟩

lemma nt_zero_of_nl {B Y : Finset E} (h : nl G B Y = 0) : nt G B Y = 0 := by
  have h1 := nt_le_two_nl G B Y
  have h2 := nt_nonneg G B Y
  rw [h] at h1
  linarith

variable {G w}

/-- An empty depth-`d` subtree costs at most `(2^{d+1} − 1)·b`. -/
theorem mcostT_empty {a b : ℝ} {sc lc : Finset E → Finset E → ℝ} (hS : StageBound G a b sc lc) :
    ∀ (d : ℕ) (t : CT E d) (B Y : Finset E), nl G B Y = 0 →
      mcostT G w sc lc d t B Y ≤ (2 ^ (d + 1) - 1) * b
  | 0, _, B, Y, h => by
    have := hS.2 B Y
    rw [h, nt_zero_of_nl G h] at this
    simp only [mcostT]
    norm_num
    linarith
  | d + 1, .node r tl tr, B, Y, h => by
    have hsc := hS.1 B Y
    rw [h, nt_zero_of_nl G h] at hsc
    obtain ⟨hl, hr⟩ := nl_child_zero G w h r
    have il := mcostT_empty hS d tl _ _ hl
    have ir := mcostT_empty hS d tr _ _ hr
    simp only [mcostT]
    have hp : (2 : ℝ) ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
    rw [hp]
    linarith

/-- **Fixed-depth overhead.** The machine cost of a depth-`d` run is at most the list cost of the
same coin tree plus `2^{d+1}·b`. -/
theorem mcostT_le {a b : ℝ} (hb : 0 ≤ b) {sc lc : Finset E → Finset E → ℝ}
    (hS : StageBound G a b sc lc) :
    ∀ (d : ℕ) (t : CT E d) (B Y : Finset E),
      mcostT G w sc lc d t B Y ≤ listCost G w a b d t B Y + 2 ^ (d + 1) * b
  | 0, t, B, Y => by
    simp only [mcostT, listCost]
    have hlc := hS.2 B Y
    split_ifs with h
    · rw [h, nt_zero_of_nl G h] at hlc
      norm_num
      linarith
    · norm_num
      linarith
  | d + 1, .node r tl tr, B, Y => by
    have hp : (2 : ℝ) ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
    by_cases h : nl G B Y = 0
    · have he := mcostT_empty (w := w) hS (d + 1) (.node r tl tr) B Y h
      simp only [listCost, h, ite_true]
      rw [hp] at he ⊢
      linarith
    · have il := mcostT_le hb hS d tl (B1 G w B Y) (Sm G w B Y r)
      have ir := mcostT_le hb hS d tr (B1 G w B Y) (Lt G w B Y r)
      have hsc := hS.1 B Y
      simp only [mcostT, listCost, h, ite_false]
      rw [hp]
      linarith

/-! ### Expected cost -/

variable {ls : Finset E × Finset E → List E}

/-- **Expected cost of a fixed-depth machine.** A measurable machine cost bounded pointwise by the
fixed-depth cost model of the coin tree the compacted-list reader reads satisfies
`E[c] ≤ b + 2(3a + 2b)(|X| + n) + 2^{d+1}·b`. -/
theorem machine_expected (hls : NLList G w ls) (hw : Function.Injective w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {sc lc : Finset E → Finset E → ℝ} (hS : StageBound G a b sc lc)
    (d : ℕ) (X : Finset E) (pos : ℕ) (c : (ℕ → Bool) → ℝ) (hc : Measurable c)
    (hc0 : ∀ ω, 0 ≤ c ω)
    (hcle : ∀ ω, c ω ≤ mcostT G w sc lc d (rd ls (kL G w) (kR G w) d (∅, X) pos ω).1 ∅ X) :
    ∫ ω, c ω ∂coins ≤
      b + 2 * (3 * a + 2 * b) * (X.card + Fintype.card V) + 2 ^ (d + 1) * b := by
  have : IsProbabilityMeasure coins := by unfold coins; infer_instance
  set K : ℝ := 2 ^ (d + 1) * b
  have hg := integrable_rd (Lst := ls) (L := kL G w) (R := kR G w) d (∅, X) pos
    (fun p => (hls p).1) (fun t => listCost G w a b d t ∅ X + K)
  have hle : ∀ ω, c ω ≤ listCost G w a b d (rd ls (kL G w) (kR G w) d (∅, X) pos ω).1 ∅ X + K :=
    fun ω => (hcle ω).trans (mcostT_le hb hS d _ ∅ X)
  have hci : Integrable c coins :=
    hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 ω)]; exact hle ω)
  have hl := integrable_rd (Lst := ls) (L := kL G w) (R := kR G w) d (∅, X) pos
    (fun p => (hls p).1) (fun t => listCost G w a b d t ∅ X)
  calc ∫ ω, c ω ∂coins
      ≤ ∫ ω, (listCost G w a b d (rd ls (kL G w) (kR G w) d (∅, X) pos ω).1 ∅ X + K) ∂coins :=
        integral_mono hci hg hle
    _ = ∫ ω, listCost G w a b d (rd ls (kL G w) (kR G w) d (∅, X) pos ω).1 ∅ X ∂coins + K := by
        rw [integral_add hl (integrable_const K), integral_const]
        simp
    _ ≤ b + 2 * (3 * a + 2 * b) * (X.card + Fintype.card V) + K := by
        have := kkt_stream_listCost_NL hls hw ha hb d X pos
        linarith

/-- `machine_expected` with `a = C(log₂ n + 1)`. -/
theorem machine_expected_log (hls : NLList G w ls) (hw : Function.Injective w) {C b : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) {sc lc : Finset E → Finset E → ℝ}
    (hS : StageBound G (C * (Real.logb 2 (Fintype.card V) + 1)) b sc lc)
    (d : ℕ) (X : Finset E) (pos : ℕ) (c : (ℕ → Bool) → ℝ) (hc : Measurable c)
    (hc0 : ∀ ω, 0 ≤ c ω)
    (hcle : ∀ ω, c ω ≤ mcostT G w sc lc d (rd ls (kL G w) (kR G w) d (∅, X) pos ω).1 ∅ X) :
    ∫ ω, c ω ∂coins ≤
      b + 2 * (3 * (C * (Real.logb 2 (Fintype.card V) + 1)) + 2 * b) *
        (X.card + Fintype.card V) + 2 ^ (d + 1) * b := by
  have hl : 0 ≤ Real.logb 2 (Fintype.card V) + 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · rw [h]; simp
    · have : 0 ≤ Real.logb 2 (Fintype.card V) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
      linarith
  exact machine_expected hls hw (mul_nonneg hC hl) hb hS d X pos c hc hc0 hcle

/-! ### The depth overhead -/

/-- If `4^k ≤ n` then `2^{k+2} ≤ 4n`. -/
lemma two_pow_le {k n : ℕ} (h : 4 ^ k ≤ n) : (2 : ℝ) ^ (k + 2) ≤ 4 * n := by
  have h1 : (2 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h2 : (2 : ℝ) ^ k ≤ n := by exact_mod_cast h1.trans h
  have : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
  rw [this]
  linarith

/-- **Expected cost at the depth `D = k + 1` with `4^k ≤ n`**:
`E[c] ≤ b + 2(3a + 2b)(|X| + n) + 4nb`, i.e. `O((log n + 1)(m + n))` with `a = C(log₂ n + 1)`. -/
theorem machine_expected_depth (hls : NLList G w ls) (hw : Function.Injective w) {C b : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) {sc lc : Finset E → Finset E → ℝ}
    (hS : StageBound G (C * (Real.logb 2 (Fintype.card V) + 1)) b sc lc)
    {k : ℕ} (hk : 4 ^ k ≤ Fintype.card V) (X : Finset E) (pos : ℕ) (c : (ℕ → Bool) → ℝ)
    (hc : Measurable c) (hc0 : ∀ ω, 0 ≤ c ω)
    (hcle : ∀ ω, c ω ≤
      mcostT G w sc lc (k + 1) (rd ls (kL G w) (kR G w) (k + 1) (∅, X) pos ω).1 ∅ X) :
    ∫ ω, c ω ∂coins ≤
      b + 2 * (3 * (C * (Real.logb 2 (Fintype.card V) + 1)) + 2 * b) *
        (X.card + Fintype.card V) + 4 * Fintype.card V * b := by
  have h := machine_expected_log hls hw hC hb hS (k + 1) X pos c hc hc0 hcle
  have h2 : (2 : ℝ) ^ (k + 1 + 1) * b ≤ 4 * Fintype.card V * b :=
    mul_le_mul_of_nonneg_right (two_pow_le hk) hb
  linarith

end

end ExactMinCut.Model.Programs.KKTCostIface

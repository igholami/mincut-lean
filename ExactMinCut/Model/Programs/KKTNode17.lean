import Mathlib
import ExactMinCut.Model.ProbLogic2
import ExactMinCut.Model.Programs.KKTList

/-!
# The shared bit stream and the coin-tree law of the KKT recursion

The machine KKT recursion reads its sample bits sequentially from one shared stream of fair bits:
at a node with input `x` it reads one bit per listed edge (the list `Lst x`, in list order), then
runs the left child (on an input `L x r` determined by the node's coins `r`) from the next
position, then the right child (input `R x r`) from wherever the left subtree stopped. The
positions therefore depend on the list lengths met at earlier nodes.

`KKTCost` analyses the recursion under the **coin-tree law** `ExT`: independent fair coins, one
per edge, at every node. This file connects the two.

**Abstract reader.** For any node type `X`, listing `Lst : X → List E` (duplicate-free) and child
maps `L R : X → (E → Bool) → X`:

* `rOf x pos ω` — the node's coins read from position `pos` (listed edges get their bit, unlisted
  edges `false`);
* `rd d x pos ω : CT E d × ℕ` — the coin tree a depth-`d` run collects, and its end position;
* `bitsOf d x t` — the bits a run producing the tree `t` reads, in order; `Valid d x t` — `t` has
  `false` at every unlisted edge of every node.

**Results.**
* `rd_snd`: the end position is the start plus the number of bits read.
* **`rd_fst_eq_iff`**: the run produces `t` exactly on the cylinder of `t`'s bits:
  `(rd d x pos ω).1 = t ↔ Valid d x t ∧ ω ∈ cylL pos (bitsOf d x t)`.
* `coins_cylL`: a cylinder fixing `k` bits has probability `2⁻ᵏ`.
* **`coins_rd_eq`**: `coins {ω | (rd d x pos ω).1 = t} = ofReal (W d x t)`, where
  `W d x t = [Valid] · (1/2)^|bitsOf|` — the reader's law.
* **`ExT_maskT`**: the coin-tree law of the masked tree has the same weights:
  `ExT d (F ∘ maskT d x) = ∑ t, W d x t * F t`, where `maskT` zeroes every node's unlisted coins.
* **`integral_rd`** (goal 2): for every `F : CT E d → ℝ`,
  `∫ F (rd d x pos ω).1 ∂coins = ExT d (F ∘ maskT d x)`. The machine's stream, read at the run's
  data-dependent positions, has exactly the product coin-tree law on the coins that matter.
  No strong Markov argument is needed: the set of streams producing a given tree is a single
  cylinder, because the run reads one contiguous block determined by the tree.

**KKT instance and cost transfer (goal 3).**
* `kLst`/`kL`/`kR`: the KKT reader — a node `(B, Y)` reads one coin per edge of
  `Y₁ = Y \ boruvka2Sel B Y`; children are the sample and the light set.
* `listCost_maskT`: `KKTList.listCost` only sees the coins the reader reads.
* **`kkt_stream_listCost`**: `E_coins[listCost (rd …)] ≤ b + 2(3a + 2b)(|X| + n)`.
* **`machine_cost_le`**: any measurable machine cost `0 ≤ c ω ≤ listCost (rd … ω)` (pointwise in the
  stream) has `E[c] ≤ b + 2(3a + 2b)(|X| + n)`.

**Not covered.** This reader lists *all* of `Y₁` at a node, while the verified machine node
(`KKTNode14`) samples only its compacted list (the non-loop edges modulo `B₁`), so the machine's
read positions are not yet identified with `rd`'s, and no machine program is shown to satisfy the
pointwise hypothesis of `machine_cost_le`.
-/

universe u

namespace ExactMinCut.Model.Programs.KKTNode17

open MeasureTheory Finset ExactMinCut.Model ExactMinCut.Graph ExactMinCut.Graph.KKTCost
open scoped ENNReal

noncomputable section

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

variable {E : Type u} [Fintype E] [DecidableEq E] {X : Type*}

/-! ### Coin trees are finite -/

/-- `CT E (d+1)` as a product. -/
def ctEquivS (d : ℕ) : CT E (d + 1) ≃ (E → Bool) × CT E d × CT E d where
  toFun | .node r tl tr => (r, tl, tr)
  invFun p := .node p.1 p.2.1 p.2.2
  left_inv := by rintro ⟨⟩; rfl
  right_inv := fun _ => rfl

/-- `CT E 0` is a single leaf. -/
def ctEquiv0 : CT E 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .leaf
  left_inv := by rintro ⟨⟩; rfl
  right_inv := fun _ => rfl

/-- Coin trees form a finite type. -/
@[instance_reducible] def ctFintype : (d : ℕ) → Fintype (CT E d)
  | 0 => Fintype.ofEquiv Unit ctEquiv0.symm
  | d + 1 => letI := ctFintype d; Fintype.ofEquiv _ (ctEquivS d).symm

instance (d : ℕ) : Fintype (CT E d) := ctFintype d

lemma sum_ct0 (f : CT E 0 → ℝ) : ∑ t, f t = f .leaf := by
  rw [← Fintype.sum_equiv (ctEquiv0 (E := E)).symm (fun u => f (ctEquiv0.symm u)) f
    (fun _ => rfl)]
  simp [ctEquiv0]

lemma sum_ctS (d : ℕ) (f : CT E (d + 1) → ℝ) :
    ∑ t, f t = ∑ r : E → Bool, ∑ tl : CT E d, ∑ tr : CT E d, f (.node r tl tr) := by
  rw [← Fintype.sum_equiv (ctEquivS (E := E) d).symm (fun p => f ((ctEquivS d).symm p)) f
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-! ### The abstract reader -/

variable (Lst : X → List E) (L R : X → (E → Bool) → X)

/-- The node's coins read from position `pos`: listed edges get their bit, unlisted ones `false`. -/
def rOf (x : X) (pos : ℕ) (ω : ℕ → Bool) : E → Bool :=
  fun e => if e ∈ Lst x then ω (pos + (Lst x).idxOf e) else false

/-- The coin tree a depth-`d` run collects from position `pos`, and its end position. -/
def rd : (d : ℕ) → X → ℕ → (ℕ → Bool) → CT E d × ℕ
  | 0, _, pos, _ => (.leaf, pos)
  | d + 1, x, pos, ω =>
    (.node (rOf Lst x pos ω)
        (rd d (L x (rOf Lst x pos ω)) (pos + (Lst x).length) ω).1
        (rd d (R x (rOf Lst x pos ω))
          (rd d (L x (rOf Lst x pos ω)) (pos + (Lst x).length) ω).2 ω).1,
      (rd d (R x (rOf Lst x pos ω))
          (rd d (L x (rOf Lst x pos ω)) (pos + (Lst x).length) ω).2 ω).2)

/-- The bits a run producing `t` reads, in order. -/
def bitsOf : (d : ℕ) → X → CT E d → List Bool
  | 0, _, _ => []
  | d + 1, x, .node r tl tr => (Lst x).map r ++ bitsOf d (L x r) tl ++ bitsOf d (R x r) tr

/-- `t` has `false` at every unlisted edge of every node. -/
def Valid : (d : ℕ) → X → CT E d → Prop
  | 0, _, _ => True
  | d + 1, x, .node r tl tr =>
    (∀ e, e ∉ Lst x → r e = false) ∧ Valid d (L x r) tl ∧ Valid d (R x r) tr

/-- Zero a node's unlisted coins. -/
def mask (x : X) (r : E → Bool) : E → Bool := fun e => if e ∈ Lst x then r e else false

/-- Zero every node's unlisted coins, following the inputs along the tree. -/
def maskT : (d : ℕ) → X → CT E d → CT E d
  | 0, _, t => t
  | d + 1, x, .node r tl tr =>
    .node (mask Lst x r) (maskT d (L x (mask Lst x r)) tl) (maskT d (R x (mask Lst x r)) tr)

/-- The reader's probability weights. -/
def W (d : ℕ) (x : X) (t : CT E d) : ℝ :=
  open Classical in if Valid Lst L R d x t then (1 / 2 : ℝ) ^ (bitsOf Lst L R d x t).length else 0

variable {Lst L R}

/-! ### Cylinders -/

lemma mem_cylL_append (ω : ℕ → Bool) (a : ℕ) (l₁ l₂ : List Bool) :
    ω ∈ cylL a (l₁ ++ l₂) ↔ ω ∈ cylL a l₁ ∧ ω ∈ cylL (a + l₁.length) l₂ := by
  simp only [cylL, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (l₁.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [add_assoc] using this
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hil : i < l₁.length
    · rw [List.getElem_append_left hil]; exact h₁ i hil
    · rw [List.getElem_append_right (by omega)]
      have := h₂ (i - l₁.length) (by simp at hi; omega)
      rwa [show a + l₁.length + (i - l₁.length) = a + i by omega] at this

lemma rOf_eq_iff {x : X} (hnd : (Lst x).Nodup) (pos : ℕ) (ω : ℕ → Bool) (r : E → Bool) :
    rOf Lst x pos ω = r ↔ (∀ e, e ∉ Lst x → r e = false) ∧ ω ∈ cylL pos ((Lst x).map r) := by
  constructor
  · rintro rfl
    refine ⟨fun e he => by simp [rOf, he], fun i hi => ?_⟩
    simp only [List.length_map] at hi
    simp [rOf, List.getElem_mem, hnd.idxOf_getElem]
  · rintro ⟨hout, hcyl⟩
    funext e
    by_cases he : e ∈ Lst x
    · have hlt : (Lst x).idxOf e < (Lst x).length := List.idxOf_lt_length_of_mem he
      have := hcyl ((Lst x).idxOf e) (by simpa using hlt)
      simp only [List.getElem_map, List.getElem_idxOf] at this
      simp [rOf, he, this]
    · simp [rOf, he, hout e he]

variable (Lst L R)

/-- The end position is the start plus the number of bits read. -/
theorem rd_snd : ∀ (d : ℕ) (x : X) (pos : ℕ) (ω : ℕ → Bool),
    (rd Lst L R d x pos ω).2 = pos + (bitsOf Lst L R d x (rd Lst L R d x pos ω).1).length
  | 0, _, _, _ => rfl
  | d + 1, x, pos, ω => by
    simp only [rd, bitsOf, List.length_append, List.length_map]
    rw [rd_snd d, rd_snd d]
    ring

variable {Lst L R}

/-- **The run produces `t` exactly on the cylinder of `t`'s bits.** -/
theorem rd_fst_eq_iff (hnd : ∀ x, (Lst x).Nodup) :
    ∀ (d : ℕ) (x : X) (pos : ℕ) (ω : ℕ → Bool) (t : CT E d),
      (rd Lst L R d x pos ω).1 = t ↔ Valid Lst L R d x t ∧ ω ∈ cylL pos (bitsOf Lst L R d x t)
  | 0, x, pos, ω, .leaf => by simp [rd, Valid, bitsOf, cylL]
  | d + 1, x, pos, ω, .node r tl tr => by
    simp only [rd, CT.node.injEq, Valid, bitsOf]
    rw [mem_cylL_append, mem_cylL_append]
    simp only [List.length_append, List.length_map, ← add_assoc]
    constructor
    · rintro ⟨hr, hl, hrr⟩
      subst hr
      have hL := (rd_fst_eq_iff hnd d _ _ ω tl).1 hl
      have hsnd := rd_snd Lst L R d (L x (rOf Lst x pos ω)) (pos + (Lst x).length) ω
      rw [hl] at hsnd
      rw [hsnd] at hrr
      have hR := (rd_fst_eq_iff hnd d _ _ ω tr).1 hrr
      have hr0 := (rOf_eq_iff (hnd x) pos ω (rOf Lst x pos ω)).1 rfl
      exact ⟨⟨hr0.1, hL.1, hR.1⟩, ⟨hr0.2, hL.2⟩, hR.2⟩
    · rintro ⟨⟨hout, hvl, hvr⟩, ⟨hc0, hcl⟩, hcr⟩
      have hr : rOf Lst x pos ω = r := (rOf_eq_iff (hnd x) pos ω r).2 ⟨hout, hc0⟩
      subst hr
      have hl : (rd Lst L R d (L x (rOf Lst x pos ω)) (pos + (Lst x).length) ω).1 = tl :=
        (rd_fst_eq_iff hnd d _ _ ω tl).2 ⟨hvl, hcl⟩
      have hsnd := rd_snd Lst L R d (L x (rOf Lst x pos ω)) (pos + (Lst x).length) ω
      rw [hl] at hsnd
      refine ⟨rfl, hl, ?_⟩
      rw [hsnd]
      exact (rd_fst_eq_iff hnd d _ _ ω tr).2 ⟨hvr, hcr⟩

/-! ### The probability of a cylinder -/

/-- A cylinder fixing `k` bits has probability `2⁻ᵏ`. -/
theorem coins_cylL (a : ℕ) (l : List Bool) : coins (cylL a l) = 2⁻¹ ^ l.length := by
  have hset : cylL a l = Set.pi (((Finset.range l.length).map (addLeftEmbedding a) : Finset ℕ) :
      Set ℕ) (fun j => {l.getD (j - a) false}) := by
    ext ω
    simp only [cylL, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_map, Finset.coe_range,
      Set.mem_image, Set.mem_Iio, addLeftEmbedding_apply, Set.mem_singleton_iff]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      rw [h i hi]
      simp [List.getElem?_eq_getElem hi]
    · intro h i hi
      have := h (a + i) ⟨i, hi, rfl⟩
      simpa [List.getElem?_eq_getElem hi] using this
  rw [hset]
  unfold coins
  rw [Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _), Finset.prod_map]
  simp [PMF.uniformOfFintype_apply]

variable (Lst L R) in
/-- **The reader's law.** -/
theorem coins_rd_eq (hnd : ∀ x, (Lst x).Nodup) (d : ℕ) (x : X) (pos : ℕ) (t : CT E d) :
    coins {ω | (rd Lst L R d x pos ω).1 = t} = ENNReal.ofReal (W Lst L R d x t) := by
  classical
  have hset : {ω | (rd Lst L R d x pos ω).1 = t} =
      if Valid Lst L R d x t then cylL pos (bitsOf Lst L R d x t) else ∅ := by
    ext ω
    rw [Set.mem_ofPred_eq, rd_fst_eq_iff hnd]
    split_ifs with hv <;> simp [hv]
  rw [hset, W]
  split_ifs with hv
  · rw [coins_cylL, ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  · simp

lemma measurableSet_rd (hnd : ∀ x, (Lst x).Nodup) (d : ℕ) (x : X) (pos : ℕ) (t : CT E d) :
    MeasurableSet {ω | (rd Lst L R d x pos ω).1 = t} := by
  classical
  have hset : {ω | (rd Lst L R d x pos ω).1 = t} =
      if Valid Lst L R d x t then cylL pos (bitsOf Lst L R d x t) else ∅ := by
    ext ω
    rw [Set.mem_ofPred_eq, rd_fst_eq_iff hnd]
    split_ifs with hv <;> simp [hv]
  rw [hset]
  split_ifs
  · exact measurableSet_cylL _ _
  · exact MeasurableSet.empty

/-! ### The coin-tree law of the masked tree -/

lemma prob_half (r : E → Bool) : prob (1 / 2 : ℝ) r = (1 / 2) ^ Fintype.card E := by
  unfold prob
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> norm_num

lemma mask_valid (x : X) (r : E → Bool) : ∀ e, e ∉ Lst x → mask Lst x r e = false := by
  intro e he; simp [mask, he]

/-- The fibre of the mask over a valid `r'` has `2^(|E| − |Lst x|)` elements. -/
lemma card_mask_fiber {x : X} (hnd : (Lst x).Nodup) (r' : E → Bool)
    (hv : ∀ e, e ∉ Lst x → r' e = false) :
    (univ.filter fun r : E → Bool => mask Lst x r = r').card =
      2 ^ (Fintype.card E - (Lst x).length) := by
  classical
  set S := (Lst x).toFinset
  have hS : S.card = (Lst x).length := List.toFinset_card_of_nodup hnd
  have heq : (univ.filter fun r : E → Bool => mask Lst x r = r') =
      univ.filter fun r : E → Bool => ∀ e ∈ S, r e = r' e := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, List.mem_toFinset]
    constructor
    · rintro rfl e he; simp [mask, he]
    · intro h; funext e
      by_cases he : e ∈ Lst x
      · simp [mask, he, h e he]
      · simp [mask, he, hv e he]
  rw [heq]
  have h1 : (univ.filter fun r : E → Bool => ∀ e ∈ S, r e = r' e).card =
      Fintype.card {r : E → Bool // ∀ e ∈ S, r e = r' e} := (Fintype.card_subtype _).symm
  let eqv : {r : E → Bool // ∀ e ∈ S, r e = r' e} ≃ ({e // e ∉ S} → Bool) :=
    { toFun := fun r e => r.1 e
      invFun := fun g => ⟨fun e => if h : e ∈ S then r' e else g ⟨e, h⟩,
        fun e he => by simp [he]⟩
      left_inv := fun r => Subtype.ext (funext fun e => by
        by_cases he : e ∈ S
        · simp [he, r.2 e he]
        · simp [he])
      right_inv := fun g => by funext ⟨e, he⟩; simp [he] }
  rw [h1, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
  congr 1
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff,
    Finset.card_univ, Finset.inter_univ, hS]

lemma length_le_card {x : X} (hnd : (Lst x).Nodup) : (Lst x).length ≤ Fintype.card E := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_univ _

/-- Averaging over a node's coins only sees the masked coins: each valid `r'` gets `2⁻ᵏ`. -/
lemma Ex_mask {x : X} (hnd : (Lst x).Nodup) (H : (E → Bool) → ℝ) :
    Ex (1 / 2 : ℝ) (fun r => H (mask Lst x r)) =
      ∑ r', (if (∀ e, e ∉ Lst x → r' e = false) then (1 / 2 : ℝ) ^ (Lst x).length else 0) *
        H r' := by
  classical
  unfold Ex
  simp_rw [prob_half]
  rw [← Finset.sum_fiberwise (s := univ) (g := mask Lst x)
    (fun r => (1 / 2 : ℝ) ^ Fintype.card E * H (mask Lst x r))]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.1 hr).2]), Finset.sum_const,
    nsmul_eq_mul]
  split_ifs with hv
  · rw [card_mask_fiber hnd r' hv]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (length_le_card hnd)
    rw [hj, Nat.add_sub_cancel_left, pow_add]
    push_cast
    rw [← mul_assoc, ← mul_assoc, mul_comm ((2 : ℝ) ^ j), mul_assoc ((1 / 2 : ℝ) ^ _),
      ← mul_pow]
    norm_num
  · have hemp : (univ.filter fun r : E → Bool => mask Lst x r = r') = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro rfl
      exact hv (mask_valid x r)
    simp [hemp]

variable (Lst L R) in
/-- **The coin-tree law of the masked tree has the reader's weights.** -/
theorem ExT_maskT (hnd : ∀ x, (Lst x).Nodup) :
    ∀ (d : ℕ) (x : X) (F : CT E d → ℝ),
      ExT d (fun t => F (maskT Lst L R d x t)) = ∑ t, W Lst L R d x t * F t
  | 0, x, F => by
    rw [sum_ct0]
    simp [ExT, maskT, W, Valid, bitsOf]
  | d + 1, x, F => by
    have key : ∀ r, ExT d (fun tl => ExT d (fun tr => F (maskT Lst L R (d + 1) x (.node r tl tr))))
        = (fun r' => ∑ tl, W Lst L R d (L x r') tl *
            ∑ tr, W Lst L R d (R x r') tr * F (.node r' tl tr)) (mask Lst x r) := by
      intro r
      have e1 : ∀ tl, ExT d (fun tr => F (maskT Lst L R (d + 1) x (.node r tl tr))) =
          ∑ tr, W Lst L R d (R x (mask Lst x r)) tr *
            F (.node (mask Lst x r) (maskT Lst L R d (L x (mask Lst x r)) tl) tr) :=
        fun tl => ExT_maskT hnd d (R x (mask Lst x r))
          (fun tr => F (.node (mask Lst x r) (maskT Lst L R d (L x (mask Lst x r)) tl) tr))
      simp_rw [e1]
      exact ExT_maskT hnd d (L x (mask Lst x r))
        (fun tl => ∑ tr, W Lst L R d (R x (mask Lst x r)) tr * F (.node (mask Lst x r) tl tr))
    show Ex (1 / 2 : ℝ) (fun r => ExT d (fun tl => ExT d
      (fun tr => F (maskT Lst L R (d + 1) x (.node r tl tr))))) = _
    simp_rw [key]
    rw [Ex_mask (hnd x) (fun r' => ∑ tl, W Lst L R d (L x r') tl *
      ∑ tr, W Lst L R d (R x r') tr * F (.node r' tl tr)), sum_ctS]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun tl _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tr _ => ?_
    classical
    simp only [W, Valid, bitsOf, List.length_append, List.length_map, pow_add]
    by_cases h0 : ∀ e, e ∉ Lst x → r e = false
    · by_cases h1 : Valid Lst L R d (L x r) tl
      · by_cases h2 : Valid Lst L R d (R x r) tr
        · simp only [h1, h2, and_self, ite_true]
          rw [ite_eq_left h0, ite_eq_left ⟨h0, trivial⟩]; ring
        · simp [h2]
      · simp [h1]
    · simp [h0]

variable (Lst L R) in
/-- **Goal (2): the machine stream, read at the run's positions, has the coin-tree law.** -/
theorem integral_rd (hnd : ∀ x, (Lst x).Nodup) (d : ℕ) (x : X) (pos : ℕ) (F : CT E d → ℝ) :
    ∫ ω, F (rd Lst L R d x pos ω).1 ∂coins = ExT d (fun t => F (maskT Lst L R d x t)) := by
  let _ : MeasurableSpace (CT E d) := ⊤
  have hmeas : Measurable (fun ω => (rd Lst L R d x pos ω).1) :=
    measurable_to_countable' fun t => measurableSet_rd hnd d x pos t
  rw [← integral_map hmeas.aemeasurable (measurable_from_top.aestronglyMeasurable),
    integral_fintype (Integrable.of_finite), ExT_maskT Lst L R hnd]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hmeas (measurableSet_singleton t)]
  have hpre : (fun ω => (rd Lst L R d x pos ω).1) ⁻¹' {t} = {ω | (rd Lst L R d x pos ω).1 = t} :=
    rfl
  rw [hpre, coins_rd_eq Lst L R hnd, ENNReal.toReal_ofReal]
  unfold W
  split_ifs <;> positivity

/-! ### The KKT instance and the cost bound -/

section KKT

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V E) (w : E → ℝ)

/-- The KKT reader: a node `(B, Y)` reads one coin per edge of `Y₁ = Y \ boruvka2Sel B Y`;
its children are the sample and the light set (`KKTCost.Sm`, `KKTCost.Lt`). -/
def kLst (p : Finset E × Finset E) : List E := (Y1 G w p.1 p.2).toList

/-- The left child: contract the Borůvka edges, keep the sample. -/
def kL (p : Finset E × Finset E) (r : E → Bool) : Finset E × Finset E :=
  (B1 G w p.1 p.2, Sm G w p.1 p.2 r)

/-- The right child: contract the Borůvka edges, keep the light set. -/
def kR (p : Finset E × Finset E) (r : E → Bool) : Finset E × Finset E :=
  (B1 G w p.1 p.2, Lt G w p.1 p.2 r)

lemma kLst_nodup (p : Finset E × Finset E) : (kLst G w p).Nodup := Finset.nodup_toList _

lemma Sm_mask (p : Finset E × Finset E) (r : E → Bool) :
    Sm G w p.1 p.2 (mask (kLst G w) p r) = Sm G w p.1 p.2 r := by
  ext e
  simp only [Sm, Finset.mem_filter, mask, kLst, Finset.mem_toList]
  constructor
  · rintro ⟨he, h⟩; exact ⟨he, by simpa [he] using h⟩
  · rintro ⟨he, h⟩; exact ⟨he, by simpa [he] using h⟩

lemma Lt_mask (p : Finset E × Finset E) (r : E → Bool) :
    Lt G w p.1 p.2 (mask (kLst G w) p r) = Lt G w p.1 p.2 r := by
  simp only [Lt, Sm_mask]

/-- The list cost only sees the coins the reader reads. -/
theorem listCost_maskT (a b : ℝ) : ∀ (d : ℕ) (p : Finset E × Finset E) (t : CT E d),
    KKTList.listCost G w a b d (maskT (kLst G w) (kL G w) (kR G w) d p t) p.1 p.2 =
      KKTList.listCost G w a b d t p.1 p.2
  | 0, _, _ => by simp [maskT, KKTList.listCost]
  | d + 1, p, .node r tl tr => by
    have hl := listCost_maskT a b d (kL G w p (mask (kLst G w) p r)) tl
    have hr := listCost_maskT a b d (kR G w p (mask (kLst G w) p r)) tr
    simp only [kL, kR, Sm_mask, Lt_mask] at hl hr
    simp only [maskT, KKTList.listCost, Sm_mask, Lt_mask, kL, kR, hl, hr]

/-- **Expected list cost of the stream-driven KKT recursion**: reading the coins from the shared
stream at the run's positions, `E[listCost] ≤ b + 2(3a + 2b)(|X| + n)`. -/
theorem kkt_stream_listCost (hw : Function.Injective w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (d : ℕ) (X : Finset E) (pos : ℕ) :
    ∫ ω, KKTList.listCost G w a b d
        (rd (kLst G w) (kL G w) (kR G w) d (∅, X) pos ω).1 ∅ X ∂coins ≤
      b + 2 * (3 * a + 2 * b) * (X.card + Fintype.card V) := by
  rw [integral_rd (kLst G w) (kL G w) (kR G w) (kLst_nodup G w) d (∅, X) pos
    (fun t => KKTList.listCost G w a b d t ∅ X)]
  have h := fun t => listCost_maskT G w a b d (∅, X) t
  simp only at h
  simp_rw [h]
  exact KKTList.Ex_listCost G w hw ha hb d X

lemma integrable_rd (d : ℕ) (x : X) (pos : ℕ) (hnd : ∀ x, (Lst x).Nodup) (F : CT E d → ℝ) :
    Integrable (fun ω => F (rd Lst L R d x pos ω).1) coins := by
  let _ : MeasurableSpace (CT E d) := ⊤
  have hmeas : Measurable (fun ω => (rd Lst L R d x pos ω).1) :=
    measurable_to_countable' fun t => measurableSet_rd hnd d x pos t
  exact (Integrable.of_finite (μ := coins.map (fun ω => (rd Lst L R d x pos ω).1))
    (f := F)).comp_measurable hmeas

/-- **Cost interface (`NodeSpecC`-style transfer).** If a machine's cost on stream `ω` is at most
the list cost of the coin tree the run reads (`rd`), its expected cost obeys the same bound. -/
theorem machine_cost_le (hw : Function.Injective w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (d : ℕ) (X : Finset E) (pos : ℕ) (c : (ℕ → Bool) → ℝ) (hc : Measurable c)
    (hc0 : ∀ ω, 0 ≤ c ω)
    (hcle : ∀ ω, c ω ≤ KKTList.listCost G w a b d
      (rd (kLst G w) (kL G w) (kR G w) d (∅, X) pos ω).1 ∅ X) :
    ∫ ω, c ω ∂coins ≤ b + 2 * (3 * a + 2 * b) * (X.card + Fintype.card V) := by
  have hg := integrable_rd (Lst := kLst G w) (L := kL G w) (R := kR G w) d (∅, X) pos
    (kLst_nodup G w) (fun t => KKTList.listCost G w a b d t ∅ X)
  have hci : Integrable c coins :=
    hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 ω)]; exact hcle ω)
  exact (integral_mono hci hg hcle).trans (kkt_stream_listCost G w hw ha hb d X pos)

end KKT

end

end ExactMinCut.Model.Programs.KKTNode17

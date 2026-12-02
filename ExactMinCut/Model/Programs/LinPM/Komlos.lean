import Mathlib
import ExactMinCut.Graph.PathExtrema

/-!
# Komlós's scheme: answer lists and the comparison count on a full branching tree

Paper reference: §4 ("minima on their tree paths can be found in linear time … [DRT1992,
BuchsbaumEtAl2008]"). Second half of the King–Komlós route (the first half, King's reduction to a
full branching tree, is `LinPM/King.lean`). Komlós (1985): for the leaf-to-ancestor queries of a
full branching tree, every node `x` keeps the *answer list* of the vertical minima from `x` up to
the depths in `A(x)` (the depths of the upper ends of queries passing through the edge above
`x`); the list of `x` is obtained from the list of its parent by one binary search, and the total
number of comparisons is linear.

**Conventions** (those of `Graph/PathExtrema.lean`): `T : RootedTree V`, tree edges are non-root
vertices, weights `wt : T.TEdge → β` in a linear order with top. `ancAt x d` is the ancestor of `x`
at depth `d ≤ depth x`; `vm x d` is the minimum weight on the vertical segment from `x` up to it.

**Answer lists.**
* `vm_mono`: `vm x d ≤ vm x d'` for `d ≤ d' ≤ depth x` (the list is monotone).
* `vm_step`: `vm x d = wt x ⊓ vm (parent x) d` for `d ≤ depth (parent x)`.
* `upd_upper`: the depths where the parent's answer exceeds `wt x` form an upper set, so the new
  list is the parent's list with one suffix replaced by `wt x` (found by one binary search).

**Query depths.** For half-queries `Qs` (pairs `(x₀, a)` with `a` an ancestor of `x₀`),
`A x` is the set of depths of the upper ends `a` of the queries whose path contains the edge above
`x`.
* `A_sub`: `A x ⊆ A (parent x) ∪ {depth (parent x)}` (the parent's list suffices).
* `mem_A_self`: every proper query `(x₀, a)` has `depth a ∈ A x₀` (its answer is in the list of `x₀`).
* **`level_budget`**: on each depth level, `∑ |A x| ≤ |Qs|`.

**Comparison count.**
* `sum_log_le` (tangent-line form of Jensen), `level_log_le`, and
  **`komlos_log`**: if the tree has at most `n / 2^k` nodes at height `k` (a full branching tree
  with `n` leaves, `Hier.ncomp_mul_pow_le`), then `∑_x log (1 + |A x|) ≤ 7n + 2|Qs|`.
* **`komlos_comparisons`**: the binary searches use `∑_x (⌊log₂ |A x|⌋ + 1) ≤ |V| + 11n + 3|Qs|`
  comparisons — linear in `n + |Qs|`.
-/

namespace ExactMinCut.Model.Programs.LinPM

open ExactMinCut.Graph Finset

noncomputable section

/-! ### Answer lists -/

section Answers

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V)
variable {β : Type*} [LinearOrder β] [OrderTop β] (wt : T.TEdge → β)

/-- The ancestor of `x` at depth `d` (for `d ≤ depth x`). -/
def ancAt (x : V) (d : ℕ) : V := T.parent^[T.depth x - d] x

/-- The vertical minimum from `x` up to depth `d`. -/
def vm (x : V) (d : ℕ) : β := (T.vert x (ancAt T x d)).inf wt

variable {T}

lemma ancAt_anc (x : V) (d : ℕ) : T.Anc x (ancAt T x d) := ⟨_, rfl⟩

lemma depth_iterate (hr : T.depth T.root = 0) {x : V} {k : ℕ} (hk : k ≤ T.depth x) :
    T.depth (T.parent^[k] x) = T.depth x - k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hx : x ≠ T.root := by
      intro h; subst h
      omega
    rw [Function.iterate_succ_apply, ih (by have := T.depth_parent x hx; omega)]
    have := T.depth_parent x hx
    omega

lemma depth_ancAt (hr : T.depth T.root = 0) {x : V} {d : ℕ} (hd : d ≤ T.depth x) :
    T.depth (ancAt T x d) = d := by
  unfold ancAt; rw [depth_iterate hr (Nat.sub_le _ _)]; omega

lemma ancAt_anc_ancAt {x : V} {d d' : ℕ} (hdd : d ≤ d') (hd' : d' ≤ T.depth x) :
    T.Anc (ancAt T x d') (ancAt T x d) := by
  refine ⟨d' - d, ?_⟩
  unfold ancAt
  rw [← Function.iterate_add_apply]
  congr 1; omega

/-- **The answer list is monotone**: a longer segment has a smaller minimum. -/
theorem vm_mono {x : V} {d d' : ℕ} (hdd : d ≤ d') (hd' : d' ≤ T.depth x) :
    vm T wt x d ≤ vm T wt x d' := by
  unfold vm
  apply inf_mono
  intro g hg
  rw [RootedTree.mem_vert] at hg ⊢
  exact ⟨hg.1, fun h => hg.2 (T.anc_trans (ancAt_anc_ancAt hdd hd') h)⟩

lemma ancAt_parent {x : V} (hx : x ≠ T.root) {d : ℕ} (hd : d ≤ T.depth (T.parent x)) :
    ancAt T x d = ancAt T (T.parent x) d := by
  unfold ancAt
  have h := T.depth_parent x hx
  have : T.depth x - d = (T.depth (T.parent x) - d) + 1 := by omega
  rw [this, Function.iterate_succ_apply]

/-- **The answer-list recursion.** -/
theorem vm_step (hr : T.depth T.root = 0) {x : V} (hx : x ≠ T.root) {d : ℕ}
    (hd : d ≤ T.depth (T.parent x)) :
    vm T wt x d = wt ⟨x, hx⟩ ⊓ vm T wt (T.parent x) d := by
  have h := T.depth_parent x hx
  have hne : x ≠ ancAt T x d := by
    intro hxe
    have := depth_ancAt hr (T := T) (x := x) (d := d) (by omega)
    rw [← hxe] at this; omega
  have e := ancAt_parent hx hd
  unfold vm
  rw [RootedTree.vertMin_step wt (ancAt_anc x d) hne]
  congr 1
  rw [e]

/-- **The update is a suffix.** The depths at which the parent's answer exceeds `wt x` form an
upper set; there the new answer is `wt x`, elsewhere the parent's answer. -/
theorem upd_upper {x : V} (hx : x ≠ T.root) {d d' : ℕ} (hdd : d ≤ d')
    (hd' : d' ≤ T.depth (T.parent x)) (h : wt ⟨x, hx⟩ < vm T wt (T.parent x) d) :
    wt ⟨x, hx⟩ < vm T wt (T.parent x) d' :=
  lt_of_lt_of_le h (vm_mono wt hdd hd')

end Answers

/-! ### Query depths -/

section Queries

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) (Qs : Finset (V × V))

/-- The query `q` passes through the edge above `x`. -/
def Thru (x : V) (q : V × V) : Prop := T.Anc q.1 x ∧ T.Anc x q.2 ∧ x ≠ q.2

instance (x : V) (q : V × V) : Decidable (Thru T x q) := Classical.dec _

/-- The depths of the upper ends of the queries through the edge above `x`. -/
def A (x : V) : Finset ℕ := (Qs.filter (Thru T x)).image fun q => T.depth q.2

variable {T Qs}

/-- **The parent's list suffices.** -/
theorem A_sub (x : V) :
    A T Qs x ⊆ insert (T.depth (T.parent x)) (A T Qs (T.parent x)) := by
  intro d hd
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hd
  rw [mem_filter] at hq
  obtain ⟨hq1, hq2, hq3⟩ := hq.2
  have hpa : T.Anc (T.parent x) q.2 := ((T.anc_iff_of_ne_root (x := x) q.2).1 hq2).resolve_left
    (Ne.symm hq3)
  by_cases hp : T.parent x = q.2
  · rw [hp]; exact mem_insert_self _ _
  · refine mem_insert_of_mem (mem_image.2 ⟨q, mem_filter.2 ⟨hq.1, ?_, hpa, hp⟩, rfl⟩)
    exact T.anc_trans hq1 (T.anc_parent x)

/-- The answer to a proper query is in the list of its lower end. -/
theorem mem_A_self {q : V × V} (hq : q ∈ Qs) (ha : T.Anc q.1 q.2) (hne : q.1 ≠ q.2) :
    T.depth q.2 ∈ A T Qs q.1 :=
  mem_image.2 ⟨q, mem_filter.2 ⟨hq, T.anc_refl _, ha, hne⟩, rfl⟩

/-- Two ancestors of one vertex at equal depth are equal. -/
lemma anc_eq_of_depth {x y y' : V} (hy : T.Anc x y) (hy' : T.Anc x y')
    (hd : T.depth y = T.depth y') : y = y' := by
  rcases T.anc_chain hy hy' with h | h
  · by_contra hne
    have := RootedTree.depth_lt_of_anc T h hne; omega
  · by_contra hne
    have := RootedTree.depth_lt_of_anc T h (Ne.symm hne); omega

/-- **Level budget.** On one depth level the lists have total size at most the number of
queries (each query passes through at most one node per level). -/
theorem level_budget (d : ℕ) :
    ∑ x ∈ univ.filter (fun x => T.depth x = d), (A T Qs x).card ≤ Qs.card := by
  set S := univ.filter (fun x => T.depth x = d)
  calc ∑ x ∈ S, (A T Qs x).card ≤ ∑ x ∈ S, (Qs.filter (Thru T x)).card :=
        sum_le_sum fun x _ => card_image_le
    _ = ∑ q ∈ Qs, (S.filter fun x => Thru T x q).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ q ∈ Qs, 1 := by
        refine sum_le_sum fun q _ => card_le_one.2 fun x hx y hy => ?_
        simp only [S, mem_filter, mem_univ, true_and] at hx hy
        exact anc_eq_of_depth hx.2.1 hy.2.1 (hx.1.trans hy.1.symm)
    _ = Qs.card := by simp

end Queries

/-! ### The comparison count -/

section Count

open Real

/-- **Jensen in tangent-line form.** For nonnegative `a_i` with sum at most `Q` over `s > 0`
indices, `∑ log (1 + a_i) ≤ s · log (1 + Q/s)`. -/
theorem sum_log_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) {Q : ℝ}
    (hQ : ∑ i ∈ S, a i ≤ Q) (hS : 0 < S.card) :
    ∑ i ∈ S, log (1 + a i) ≤ S.card * log (1 + Q / S.card) := by
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hQ0 : 0 ≤ Q := (sum_nonneg ha).trans hQ
  set b := Q / S.card
  have hb : 0 ≤ b := div_nonneg hQ0 hs.le
  have key : ∀ i ∈ S, log (1 + a i) ≤ log (1 + b) + (a i - b) / (1 + b) := by
    intro i hi
    have h1 : 0 < 1 + a i := by linarith [ha i hi]
    have h2 : 0 < 1 + b := by linarith
    have := log_le_sub_one_of_pos (div_pos h1 h2)
    rw [log_div h1.ne' h2.ne'] at this
    have e : (1 + a i) / (1 + b) - 1 = (a i - b) / (1 + b) := by field_simp; ring
    linarith
  calc ∑ i ∈ S, log (1 + a i) ≤ ∑ i ∈ S, (log (1 + b) + (a i - b) / (1 + b)) := sum_le_sum key
    _ = S.card * log (1 + b) + (∑ i ∈ S, a i - S.card * b) / (1 + b) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, sum_sub_distrib, sum_const,
          nsmul_eq_mul]
    _ ≤ S.card * log (1 + b) := by
        have : ∑ i ∈ S, a i - S.card * b ≤ 0 := by
          have : (S.card : ℝ) * b = Q := by simp only [b]; field_simp
          linarith
        have : (∑ i ∈ S, a i - S.card * b) / (1 + b) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg this (by linarith)
        linarith

/-- `r = √(1/2)`, the ratio of the per-level bound. -/
def r2 : ℝ := sqrt (1 / 2)

lemma r2_sq : r2 ^ 2 = 1 / 2 := sq_sqrt (by norm_num)

lemma r2_nonneg : 0 ≤ r2 := sqrt_nonneg _

lemma r2_le : r2 ≤ 5 / 7 := by nlinarith [r2_sq, r2_nonneg]

/-- **One level.** With `s · 2^k ≤ n` nodes, `s · log (1 + Q/s) ≤ Q/2^k + 2n·r^k`. -/
theorem level_log_le {s n Q : ℝ} (k : ℕ) (hs : 0 < s) (hsn : s * 2 ^ k ≤ n) (hQ : 0 ≤ Q) :
    s * log (1 + Q / s) ≤ Q / 2 ^ k + 2 * n * r2 ^ k := by
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hn : 0 < n := by nlinarith
  have hsn' : s ≤ n := by nlinarith
  -- `1 + Q/s ≤ (n/s)(1 + Q/n)`
  have h1 : log (1 + Q / s) ≤ log (n / s) + log (1 + Q / n) := by
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    rw [div_mul_eq_mul_div, mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hn.ne']
    rw [add_div]
    have : 1 ≤ n / s := (one_le_div hs).2 hsn'
    linarith
  -- `s · log (1 + Q/n) ≤ s·Q/n ≤ Q/2^k`
  have h2 : s * log (1 + Q / n) ≤ Q / 2 ^ k := by
    have := log_le_sub_one_of_pos (show 0 < 1 + Q / n by positivity)
    have h3 : s * log (1 + Q / n) ≤ s * (Q / n) := by
      apply mul_le_mul_of_nonneg_left _ hs.le; linarith
    refine h3.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ hn (by positivity)]
    nlinarith
  -- `s · log (n/s) ≤ 2 √(s n) ≤ 2 n r^k`
  have h4 : s * log (n / s) ≤ 2 * n * r2 ^ k := by
    have hy : 0 < n / s := by positivity
    have hl : log (n / s) ≤ 2 * sqrt (n / s) := by
      have := log_le_sub_one_of_pos (sqrt_pos.2 hy)
      rw [log_sqrt hy.le] at this
      linarith [sqrt_nonneg (n / s)]
    have hss : s * sqrt (n / s) = sqrt (s * n) := by
      rw [show s * n = s ^ 2 * (n / s) by field_simp, sqrt_mul (by positivity), sqrt_sq hs.le]
    have hsq : sqrt (s * n) ≤ n * r2 ^ k := by
      have hrk : (r2 ^ k) ^ 2 = 1 / 2 ^ k := by
        rw [← pow_mul, mul_comm, pow_mul, r2_sq, one_div_pow]
      have hnr : 0 ≤ n * r2 ^ k := mul_nonneg hn.le (pow_nonneg r2_nonneg k)
      rw [← sqrt_sq hnr]
      apply sqrt_le_sqrt
      rw [mul_pow, hrk]
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    calc s * log (n / s) ≤ s * (2 * sqrt (n / s)) := mul_le_mul_of_nonneg_left hl hs.le
      _ = 2 * sqrt (s * n) := by rw [← hss]; ring
      _ ≤ 2 * (n * r2 ^ k) := by linarith
      _ = 2 * n * r2 ^ k := by ring
  calc s * log (1 + Q / s) ≤ s * (log (n / s) + log (1 + Q / n)) :=
        mul_le_mul_of_nonneg_left h1 hs.le
    _ = s * log (n / s) + s * log (1 + Q / n) := by ring
    _ ≤ 2 * n * r2 ^ k + Q / 2 ^ k := by linarith
    _ = Q / 2 ^ k + 2 * n * r2 ^ k := by ring

lemma geom_r2 (K : ℕ) : ∑ k ∈ range K, r2 ^ k ≤ 7 / 2 := by
  have hr : r2 < 1 := by linarith [r2_le]
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) r2_nonneg hr
  rw [Nat.Ico_zero_eq_range, pow_zero] at this
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith [r2_le]

lemma geom_half (K : ℕ) : ∑ k ∈ range K, (1 : ℝ) / 2 ^ k ≤ 2 := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) (x := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)
  rw [Nat.Ico_zero_eq_range, pow_zero] at this
  have e : ∀ k : ℕ, (1 : ℝ) / 2 ^ k = (1 / 2) ^ k := fun k => (one_div_pow 2 k).symm
  simp only [e]
  linarith [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) (Qs : Finset (V × V))

/-- **Komlós's count, logarithmic form.** If every node has depth `≤ D` and there are at most
`n / 2^k` nodes at depth `D − k` (a full branching tree with `n` leaves at depth `D`), then
`∑_x log (1 + |A x|) ≤ 7n + 2|Qs|`. -/
theorem komlos_log (D n : ℕ) (hD : ∀ x, T.depth x ≤ D)
    (hlev : ∀ k ≤ D, (univ.filter fun x => T.depth x = D - k).card * 2 ^ k ≤ n) :
    ∑ x, log (1 + (A T Qs x).card) ≤ 7 * n + 2 * Qs.card := by
  have hsplit : ∑ x, log (1 + ((A T Qs x).card : ℝ)) =
      ∑ k ∈ range (D + 1), ∑ x ∈ univ.filter (fun x => T.depth x = D - k),
        log (1 + ((A T Qs x).card : ℝ)) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (D + 1)) (g := fun x => D - T.depth x)
      (fun x _ => by rw [mem_range]; omega)]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    have := hD x
    omega
  rw [hsplit]
  have hlevel : ∀ k ∈ range (D + 1), ∑ x ∈ univ.filter (fun x => T.depth x = D - k),
      log (1 + ((A T Qs x).card : ℝ)) ≤ Qs.card / 2 ^ k + 2 * n * r2 ^ k := by
    intro k hk
    rw [mem_range] at hk
    set S := univ.filter (fun x => T.depth x = D - k)
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [card_eq_zero.1 h0, sum_empty]
      have : 0 ≤ (n : ℝ) * r2 ^ k := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg r2_nonneg k)
      have : (0 : ℝ) ≤ Qs.card / 2 ^ k := by positivity
      linarith
    · have hb : ∑ x ∈ S, ((A T Qs x).card : ℝ) ≤ Qs.card := by
        exact_mod_cast level_budget (T := T) (Qs := Qs) (D - k)
      refine (sum_log_le S _ (fun x _ => Nat.cast_nonneg _) hb hpos).trans ?_
      apply level_log_le k (by exact_mod_cast hpos) (by exact_mod_cast hlev k (by omega))
        (Nat.cast_nonneg _)
  refine (sum_le_sum hlevel).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h1 := geom_half (D + 1)
  have h2 := geom_r2 (D + 1)
  have hq : (0 : ℝ) ≤ Qs.card := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e : ∑ k ∈ range (D + 1), (Qs.card : ℝ) / 2 ^ k =
      (Qs.card : ℝ) * ∑ k ∈ range (D + 1), (1 / 2 ^ k) := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; ring
  rw [e]
  have : (Qs.card : ℝ) * ∑ k ∈ range (D + 1), (1 / 2 ^ k) ≤ Qs.card * 2 :=
    mul_le_mul_of_nonneg_left h1 hq
  have : 2 * (n : ℝ) * ∑ k ∈ range (D + 1), r2 ^ k ≤ 2 * n * (7 / 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- `⌊log₂ a⌋ ≤ log (1 + a) / log 2`. -/
lemma natLog_le (a : ℕ) : (Nat.log 2 a : ℝ) ≤ log (1 + a) / log 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [le_div_iff₀ (log_pos (by norm_num))]
    have h := Nat.pow_log_le_self 2 ha.ne'
    have h' : ((2 : ℝ) ^ Nat.log 2 a) ≤ 1 + a := by
      have : ((2 ^ Nat.log 2 a : ℕ) : ℝ) ≤ a := by exact_mod_cast h
      push_cast at this; linarith
    have := log_le_log (by positivity) h'
    rw [log_pow] at this
    linarith

/-- **Komlós's comparison count.** One binary search per node on a list of `|A x|` answers costs
`⌊log₂ |A x|⌋ + 1` comparisons; on a full branching tree with `n` leaves the total is at most
`|V| + 11n + 3|Qs|`. -/
theorem komlos_comparisons (D n : ℕ) (hD : ∀ x, T.depth x ≤ D)
    (hlev : ∀ k ≤ D, (univ.filter fun x => T.depth x = D - k).card * 2 ^ k ≤ n) :
    ∑ x, (Nat.log 2 (A T Qs x).card + 1) ≤ Fintype.card V + 11 * n + 3 * Qs.card := by
  have hlog := komlos_log T Qs D n hD hlev
  have hl2 : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
  have hsum : (∑ x, (Nat.log 2 (A T Qs x).card : ℝ)) ≤ (7 * n + 2 * Qs.card) / log 2 := by
    refine (sum_le_sum fun x _ => natLog_le _).trans ?_
    rw [← sum_div]
    exact div_le_div_of_nonneg_right hlog (log_pos (by norm_num)).le
  have hdiv : (7 * (n : ℝ) + 2 * Qs.card) / log 2 ≤ 11 * n + 3 * Qs.card := by
    rw [div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Qs.card := Nat.cast_nonneg _
    nlinarith
  have : (∑ x, ((Nat.log 2 (A T Qs x).card + 1 : ℕ) : ℝ)) ≤
      Fintype.card V + 11 * n + 3 * Qs.card := by
    push_cast
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    linarith
  exact_mod_cast this

end Count

end

end ExactMinCut.Model.Programs.LinPM

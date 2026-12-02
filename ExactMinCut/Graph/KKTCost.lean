import Mathlib
import ExactMinCut.Model.Programs.KKTRec

/-!
# Expected work of the Karger–Klein–Tarjan recursion

This file bounds the expected work of the recursion `KKTRec.kkt` with two Borůvka rounds per level
(`boruvka2Sel`), maximum-spanning-forest convention, injective weights.

**Work model.** A node with contracted set `B` and edge set `Y` costs `c · nl B Y`, where
`nl B Y` is the number of edges of `Y` that are not loops after contracting `B` (a contracted
graph is processed after deleting its loops). The two children are the recursive calls of
`kkt`: on the sample `S` of the remaining edges and on the edges light for the forest of `S`.
`workT` is this work, as a function of the coins the recursion reads.

**Coin law.** The coins read by `kkt` with budget `d` at node `p` are exactly the entries of a
binary coin tree (`CT E d`, extracted from `ω` by `treeOf`): one coin per edge at each node.
`ExT` is the expectation under independent fair coins at every node and edge — the product law,
written as nested finite sums over `E → Bool` (`ExT (d+1) f = E_r E_tl E_tr f (node r tl tr)`).
`kktWork_eq` shows that the work of `kkt` itself (with the forest returned by the left recursive
call) equals `workT` on `treeOf`, for every coin assignment `ω`.

**Results.**
* `two_mul_compCount_boruvka`: one Borůvka round on `Y` over `B` satisfies
  `2·c(B ∪ sel) ≤ c(B) + c(B ∪ Y)`; hence the rank `rk B Y = c(B) − c(B ∪ Y)` (the number of
  merges `Y` can still perform) at least halves (`rk_round`) and two rounds divide it by four
  (`rk_two_rounds`).
* `acc_card_le`: the accepted light edges form a forest over `B`, so their number is at most `rk`;
  `Ex_lit_le`: **`E[#light edges] ≤ 2·rk`** (the KKT sampling lemma with `B` contracted,
  `p = 1/2`).
* `Ex_nl_sample`: the sample keeps half the non-loop edges in expectation.
* **`Ex_workT`**: for every budget, `E[work] ≤ 2c·(nl B Y + rk B Y)`.
* **`kkt_expected_work`**: from `B = ∅` on any edge set `X`, `E[work] ≤ 2c·(|X| + n)`.
* `rk_child_le`, `nl_eq_zero_of_rk_lt_one`: every child input has rank at most a quarter of its
  parent's, and a node of rank `< 1` has no non-loop edge. Hence, with budget `d` and `4^d > n`,
  every budget-0 leaf has `nl = 0`, so the leaf cost `c · nl` charged by the work model is `0`
  (the direct fallback `msfOf` at budget 0 is never reached with a non-loop edge). This
  composition along a root-to-leaf path is argued here from the two lemmas; it is not stated as a
  separate theorem. `Ex_workT` holds for every budget regardless.

**Not covered.** This is the cost of the mathematical recursion in the work model above, not of a
machine program; no machine implementation of the recursion is verified here.
-/

universe u

namespace ExactMinCut.Graph.KKTCost

open Finset Classical ExactMinCut.Section08 ExactMinCut.Graph ExactMinCut.Graph.KKTRec

noncomputable section

variable {V : Type*} {E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### Expectation helpers -/

lemma Ex_add' (p : ℝ) (f g : (E → Bool) → ℝ) :
    Ex p (fun r => f r + g r) = Ex p f + Ex p g := by
  unfold Ex; rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring

lemma Ex_const' (p k : ℝ) : Ex p (fun _ : E → Bool => k) = k := by
  unfold Ex; rw [← sum_mul, sum_prob, one_mul]

lemma Ex_mono' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : (E → Bool) → ℝ}
    (h : ∀ r, f r ≤ g r) : Ex p f ≤ Ex p g := by
  unfold Ex
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (prob_nonneg hp0 hp1 r)

lemma Ex_affine (p K α β : ℝ) (f g : (E → Bool) → ℝ) :
    Ex p (fun r => K + α * f r + β * g r) = K + α * Ex p f + β * Ex p g := by
  unfold Ex
  have h1 : ∑ r, prob p r * (K + α * f r + β * g r) =
      K * ∑ r : E → Bool, prob p r + α * ∑ r, prob p r * f r + β * ∑ r, prob p r * g r := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [h1, sum_prob, mul_one]

/-! ### Coin trees and their product law -/

/-- A binary coin tree of depth `d`: one coin per edge at every node. -/
inductive CT (E : Type u) : ℕ → Type u
  | leaf : CT E 0
  | node {d : ℕ} (r : E → Bool) (tl tr : CT E d) : CT E (d + 1)

/-- Expectation under independent fair coins at every node and edge of a coin tree. -/
def ExT : (d : ℕ) → (CT E d → ℝ) → ℝ
  | 0, f => f .leaf
  | d + 1, f => Ex (1 / 2) (fun r => ExT d (fun tl => ExT d (fun tr => f (.node r tl tr))))

lemma ExT_const : ∀ (d : ℕ) (k : ℝ), ExT d (fun _ : CT E d => k) = k
  | 0, _ => rfl
  | d + 1, k => by simp only [ExT, ExT_const d k, Ex_const']

lemma ExT_add : ∀ (d : ℕ) (f g : CT E d → ℝ),
    ExT d (fun t => f t + g t) = ExT d f + ExT d g
  | 0, _, _ => rfl
  | d + 1, f, g => by
    have h1 : ∀ r tl, ExT d (fun tr => f (.node r tl tr) + g (.node r tl tr)) =
        ExT d (fun tr => f (.node r tl tr)) + ExT d (fun tr => g (.node r tl tr)) :=
      fun r tl => ExT_add d _ _
    have h2 : ∀ r, ExT d (fun tl => ExT d (fun tr => f (.node r tl tr)) +
        ExT d (fun tr => g (.node r tl tr))) =
        ExT d (fun tl => ExT d (fun tr => f (.node r tl tr))) +
          ExT d (fun tl => ExT d (fun tr => g (.node r tl tr))) :=
      fun r => ExT_add d _ _
    simp only [ExT, h1, h2]
    exact Ex_add' _ _ _

lemma ExT_mono : ∀ (d : ℕ) {f g : CT E d → ℝ}, (∀ t, f t ≤ g t) → ExT d f ≤ ExT d g
  | 0, _, _, h => h .leaf
  | d + 1, _, _, h => Ex_mono' (by norm_num) (by norm_num) fun _ =>
      ExT_mono d fun _ => ExT_mono d fun _ => h _

lemma ExT_const_add (d : ℕ) (k : ℝ) (f : CT E d → ℝ) :
    ExT d (fun t => k + f t) = k + ExT d f := by
  have := ExT_add d (fun _ => k) f
  rw [this, ExT_const]

lemma ExT_add_const (d : ℕ) (f : CT E d → ℝ) (k : ℝ) :
    ExT d (fun t => f t + k) = ExT d f + k := by
  have := ExT_add d f (fun _ => k)
  rw [this, ExT_const]

/-! ### Measures of a node -/

variable (G : Multigraph V E) (w : E → ℝ)

/-- Non-loop edges of `Y` after contracting `B`. -/
def nl (B Y : Finset E) : ℝ :=
  ((Y.filter fun e => ¬G.Joined B (G.ends e).1 (G.ends e).2).card : ℝ)

/-- The rank of `Y` over `B`: the number of merges the edges of `Y` perform on the components of
`B`. -/
def rk (B Y : Finset E) : ℝ := (compCount G B : ℝ) - compCount G (B ∪ Y)

/-- Contracted set after two Borůvka rounds. -/
def B1 (B Y : Finset E) : Finset E := B ∪ boruvka2Sel G w B Y

/-- Remaining edges after two Borůvka rounds. -/
def Y1 (B Y : Finset E) : Finset E := Y \ boruvka2Sel G w B Y

/-- The sample with coins `r`. -/
def Sm (B Y : Finset E) (r : E → Bool) : Finset E := (Y1 G w B Y).filter fun e => r e = true

/-- The light edges for the sample's forest. -/
def Lt (B Y : Finset E) (r : E → Bool) : Finset E :=
  lightB G w (B1 G w B Y) (msfOf G w (B1 G w B Y) (Sm G w B Y r)) (Y1 G w B Y)

/-- Edges of `Y` whose ends are not joined by `B` and the heavier sampled edges. -/
def litSet (B Y : Finset E) (r : E → Bool) : Finset E :=
  Y.filter fun e =>
    ¬G.Joined (B ∪ heavier w (Y.filter fun x => r x = true) e) (G.ends e).1 (G.ends e).2

/-- The sampled such edges (they enter the sampled forest). -/
def accSet (B Y : Finset E) (r : E → Bool) : Finset E :=
  Y.filter fun e => r e = true ∧
    ¬G.Joined (B ∪ heavier w (Y.filter fun x => r x = true) e) (G.ends e).1 (G.ends e).2

/-- **The work model** of the KKT recursion on a coin tree: `c · nl` per node. -/
def workT (c : ℝ) : (d : ℕ) → CT E d → Finset E → Finset E → ℝ
  | 0, _, B, Y => c * nl G B Y
  | d + 1, .node r tl tr, B, Y =>
    c * nl G B Y + workT c d tl (B1 G w B Y) (Sm G w B Y r) +
      workT c d tr (B1 G w B Y) (Lt G w B Y r)

/-- The coins read by `kkt` with budget `d` at node `p`. -/
def treeOf : (d : ℕ) → List Bool → (List Bool → E → Bool) → CT E d
  | 0, _, _ => .leaf
  | d + 1, p, ω => .node (ω p) (treeOf d (false :: p) ω) (treeOf d (true :: p) ω)

/-- The work of `kkt` itself (two Borůvka rounds per level), with the right child's input computed
from the forest actually returned by the left recursive call. -/
def kktWork (c : ℝ) : ℕ → List Bool → (List Bool → E → Bool) → Finset E → Finset E → ℝ
  | 0, _, _, B, Y => c * nl G B Y
  | d + 1, p, ω, B, Y =>
    let B' := boruvka2Sel G w B Y
    let B₁ := B ∪ B'
    let Y₁ := Y \ B'
    let S := Y₁.filter fun e => ω p e
    let F := kkt G w (boruvka2Sel G w) d (false :: p) ω B₁ S
    c * nl G B Y + kktWork c d (false :: p) ω B₁ S +
      kktWork c d (true :: p) ω B₁ (lightB G w B₁ F Y₁)

variable {G w}

/-! ### The work of `kkt` is `workT` on its coins -/

theorem kktWork_eq (hw : Function.Injective w) (c : ℝ) :
    ∀ (d : ℕ) (p : List Bool) (ω : List Bool → E → Bool) (B Y : Finset E), Disjoint B Y →
      kktWork G w c d p ω B Y = workT G w c d (treeOf d p ω) B Y
  | 0, _, _, _, _, _ => rfl
  | d + 1, p, ω, B, Y, hd => by
    have hd₁ : Disjoint (B ∪ boruvka2Sel G w B Y) (Y \ boruvka2Sel G w B Y) := by
      refine disjoint_union_left.2 ⟨disjoint_of_subset_right sdiff_subset hd, ?_⟩
      exact disjoint_sdiff
    have hS : Disjoint (B ∪ boruvka2Sel G w B Y)
        ((Y \ boruvka2Sel G w B Y).filter fun e => ω p e = true) :=
      disjoint_of_subset_right (filter_subset _ _) hd₁
    simp only [kktWork, treeOf, workT, B1, Y1, Sm, Lt]
    have hL : Disjoint (B ∪ boruvka2Sel G w B Y)
        (lightB G w (B ∪ boruvka2Sel G w B Y)
          (msfOf G w (B ∪ boruvka2Sel G w B Y)
            ((Y \ boruvka2Sel G w B Y).filter fun e => ω p e = true))
          (Y \ boruvka2Sel G w B Y)) :=
      disjoint_of_subset_right (filter_subset _ _) hd₁
    rw [kkt_boruvka2_correct hw d (false :: p) ω hS]
    rw [kktWork_eq hw c d (false :: p) ω _ _ hS, kktWork_eq hw c d (true :: p) ω _ _ hL]

/-! ### Components -/

lemma compCount_insert_le' (F : Finset E) (e : E) : compCount G (insert e F) ≤ compCount G F := by
  by_cases hj : G.Joined F (G.ends e).1 (G.ends e).2
  · rw [compCount_insert_of_joined hj]
  · have := compCount_insert_of_not_joined (G := G) hj; omega

lemma compCount_union_le (F X : Finset E) : compCount G (F ∪ X) ≤ compCount G F := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert e X _ ih => rw [union_insert]; exact (compCount_insert_le' _ e).trans ih

lemma comp_union_eq {B X : Finset E} {v : V} (h : ∀ e ∈ X, ¬G.Crosses (comp G B v) e) :
    comp G (B ∪ X) v = comp G B v := by
  ext x
  rw [mem_comp, mem_comp]
  constructor
  · intro hj
    by_contra hx
    obtain ⟨e, he, hc⟩ :=
      exists_crosses_of_joined' hj (self_mem_comp B v) (fun h => hx (mem_comp.1 h))
    rcases mem_union.1 he with heB | heX
    · exact not_crosses_comp heB hc
    · exact h e heX hc
  · exact joined_mono G subset_union_left

lemma mem_boruvkaSel_of {B Y : Finset E} {v : V} {e : E} (heY : e ∈ Y)
    (hc : G.Crosses (comp G B v) e) (hmax : ∀ f ∈ Y, G.Crosses (comp G B v) f → w f ≤ w e) :
    e ∈ boruvkaSel G w B Y :=
  mem_filter.2 ⟨heY, v, hc, hmax⟩

/-- **One Borůvka round.** `2·c(B ∪ sel) ≤ c(B) + c(B ∪ Y)`. -/
theorem two_mul_compCount_boruvka (B Y : Finset E) :
    2 * compCount G (B ∪ boruvkaSel G w B Y) ≤ compCount G B + compCount G (B ∪ Y) := by
  have hselY : boruvkaSel G w B Y ⊆ Y := filter_subset _ _
  set sel := boruvkaSel G w B Y with hsel
  set fC : Finset V → Finset V := fun C => univ.filter fun x => ∃ y ∈ C, G.Joined (B ∪ sel) y x
  have hf : ∀ v, fC (comp G B v) = comp G (B ∪ sel) v := by
    intro v; ext x
    simp only [fC, mem_filter, mem_univ, true_and, mem_comp]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact joined_trans G (joined_mono G subset_union_left hy) hyx
    · intro h; exact ⟨v, joined_refl G B v, h⟩
  have hmaps : ∀ C ∈ comps G B, fC C ∈ comps G (B ∪ sel) := by
    intro C hC
    obtain ⟨v, rfl⟩ := mem_comps.1 hC
    rw [hf]; exact mem_comps.2 ⟨v, rfl⟩
  have hfib := card_eq_sum_card_fiberwise hmaps
  set inact := (comps G (B ∪ sel)).filter fun D =>
    ¬∃ v, comp G (B ∪ sel) v = D ∧ ∃ e ∈ Y, G.Crosses (comp G B v) e
  have hinact : inact ⊆ comps G (B ∪ Y) := by
    intro D hD
    obtain ⟨hDc, hn⟩ := mem_filter.1 hD
    obtain ⟨v, rfl⟩ := mem_comps.1 hDc
    have h1 : ∀ e ∈ Y, ¬G.Crosses (comp G B v) e := fun e he hc => hn ⟨v, rfl, e, he, hc⟩
    rw [comp_union_eq (fun e he => h1 e (hselY he)), ← comp_union_eq h1]
    exact mem_comps.2 ⟨v, rfl⟩
  have hge : ∀ D ∈ comps G (B ∪ sel),
      2 ≤ ((comps G B).filter fun C => fC C = D).card + (if D ∈ inact then 1 else 0) := by
    intro D hD
    by_cases hact : ∃ v, comp G (B ∪ sel) v = D ∧ ∃ e ∈ Y, G.Crosses (comp G B v) e
    · obtain ⟨v, rfl, e0, he0Y, hc0⟩ := hact
      have hne : (Y.filter fun e => G.Crosses (comp G B v) e).Nonempty :=
        ⟨e0, mem_filter.2 ⟨he0Y, hc0⟩⟩
      obtain ⟨e, heX, hmax⟩ := exists_max_image _ w hne
      obtain ⟨heY, hcross⟩ := mem_filter.1 heX
      have heB : e ∈ sel :=
        mem_boruvkaSel_of heY hcross fun g hg hgc => hmax g (mem_filter.2 ⟨hg, hgc⟩)
      obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, a ∈ comp G B v ∧ b ∉ comp G B v ∧
          G.Joined (B ∪ sel) a b := by
        have hj := joined_of_mem G (mem_union_right B heB)
        unfold Multigraph.Crosses at hcross
        by_cases h1 : (G.ends e).1 ∈ comp G B v
        · have h2 : (G.ends e).2 ∉ comp G B v := fun h2 =>
            hcross (propext ⟨fun _ => h2, fun _ => h1⟩)
          exact ⟨_, _, h1, h2, hj⟩
        · have h2 : (G.ends e).2 ∈ comp G B v := by
            by_contra h2; exact hcross (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
          exact ⟨_, _, h2, h1, joined_symm G hj⟩
      have hvb : G.Joined (B ∪ sel) v b :=
        joined_trans G (joined_mono G subset_union_left (mem_comp.1 ha)) hab
      have hC0 : comp G B v ∈ (comps G B).filter fun C => fC C = comp G (B ∪ sel) v :=
        mem_filter.2 ⟨mem_comps.2 ⟨v, rfl⟩, hf v⟩
      have hC1 : comp G B b ∈ (comps G B).filter fun C => fC C = comp G (B ∪ sel) v := by
        refine mem_filter.2 ⟨mem_comps.2 ⟨b, rfl⟩, ?_⟩
        rw [hf]; exact (comp_eq_iff.2 hvb).symm
      have hne' : comp G B b ≠ comp G B v := fun h => hb (h ▸ self_mem_comp B b)
      have := card_le_card (show ({comp G B v, comp G B b} : Finset (Finset V)) ⊆ _ by
        intro C hC
        rcases mem_insert.1 hC with rfl | hC
        · exact hC0
        · rw [mem_singleton.1 hC]; exact hC1)
      rw [card_pair (Ne.symm hne')] at this
      omega
    · have hDin : D ∈ inact := mem_filter.2 ⟨hD, hact⟩
      obtain ⟨v, rfl⟩ := mem_comps.1 hD
      have h1 : 1 ≤ ((comps G B).filter fun C => fC C = comp G (B ∪ sel) v).card :=
        card_pos.2 ⟨comp G B v, mem_filter.2 ⟨mem_comps.2 ⟨v, rfl⟩, hf v⟩⟩
      simp only [hDin, ite_true]
      omega
  have hsum : ∑ D ∈ comps G (B ∪ sel), (if D ∈ inact then 1 else 0) = inact.card := by
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _)]
  unfold compCount
  calc 2 * (comps G (B ∪ sel)).card = ∑ _D ∈ comps G (B ∪ sel), 2 := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ D ∈ comps G (B ∪ sel),
          (((comps G B).filter fun C => fC C = D).card + (if D ∈ inact then 1 else 0)) :=
        sum_le_sum hge
    _ = (comps G B).card + inact.card := by rw [sum_add_distrib, ← hfib, hsum]
    _ ≤ (comps G B).card + (comps G (B ∪ Y)).card := by
        have := card_le_card hinact; omega

/-! ### The rank -/

lemma rk_nonneg (B Y : Finset E) : 0 ≤ rk G B Y := by
  unfold rk
  have : (compCount G (B ∪ Y) : ℝ) ≤ compCount G B := by exact_mod_cast compCount_union_le B Y
  linarith

/-- The rank grows with the edge set. -/
lemma rk_anti {B Y Y' : Finset E} (h : Y' ⊆ Y) : rk G B Y' ≤ rk G B Y := by
  unfold rk
  have h1 := compCount_union_le (G := G) (B ∪ Y') Y
  rw [union_assoc, union_eq_right.2 h] at h1
  have : (compCount G (B ∪ Y) : ℝ) ≤ compCount G (B ∪ Y') := by exact_mod_cast h1
  linarith

/-- **One Borůvka round halves the rank.** -/
theorem rk_round (B Y : Finset E) :
    rk G (B ∪ boruvkaSel G w B Y) (Y \ boruvkaSel G w B Y) ≤ rk G B Y / 2 := by
  have hsub : boruvkaSel G w B Y ⊆ Y := filter_subset _ _
  have hU : B ∪ boruvkaSel G w B Y ∪ (Y \ boruvkaSel G w B Y) = B ∪ Y := by
    ext x
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr (hsub h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hs : x ∈ boruvkaSel G w B Y
        · exact Or.inl (Or.inr hs)
        · exact Or.inr ⟨h, hs⟩
  unfold rk
  rw [hU]
  have h2 := two_mul_compCount_boruvka (G := G) (w := w) B Y
  have : (2 * compCount G (B ∪ boruvkaSel G w B Y) : ℝ) ≤
      compCount G B + compCount G (B ∪ Y) := by exact_mod_cast h2
  linarith

/-- **Two Borůvka rounds divide the rank by four.** -/
theorem rk_two_rounds (B Y : Finset E) : rk G (B1 G w B Y) (Y1 G w B Y) ≤ rk G B Y / 4 := by
  have h1 := rk_round (G := G) (w := w) B Y
  have h2 := rk_round (G := G) (w := w) (B ∪ boruvkaSel G w B Y) (Y \ boruvkaSel G w B Y)
  have e1 : B1 G w B Y = B ∪ boruvkaSel G w B Y ∪
      boruvkaSel G w (B ∪ boruvkaSel G w B Y) (Y \ boruvkaSel G w B Y) := by
    ext x; simp only [B1, boruvka2Sel, mem_union]; tauto
  have e2 : Y1 G w B Y = (Y \ boruvkaSel G w B Y) \
      boruvkaSel G w (B ∪ boruvkaSel G w B Y) (Y \ boruvkaSel G w B Y) := by
    ext x; simp only [Y1, boruvka2Sel, mem_sdiff, mem_union]; tauto
  rw [e1, e2]
  linarith

/-- Every child input has at most a quarter of the parent's rank. -/
theorem rk_child_le {B Y Z : Finset E} (hZ : Z ⊆ Y1 G w B Y) :
    rk G (B1 G w B Y) Z ≤ rk G B Y / 4 :=
  (rk_anti hZ).trans (rk_two_rounds B Y)

lemma Sm_subset (B Y : Finset E) (r : E → Bool) : Sm G w B Y r ⊆ Y1 G w B Y := filter_subset _ _

lemma Lt_subset (B Y : Finset E) (r : E → Bool) : Lt G w B Y r ⊆ Y1 G w B Y := filter_subset _ _

/-- A node of rank `< 1` has only loops. -/
theorem nl_eq_zero_of_rk_lt_one {B Y : Finset E} (h : rk G B Y < 1) : nl G B Y = 0 := by
  unfold nl
  have : (Y.filter fun e => ¬G.Joined B (G.ends e).1 (G.ends e).2) = ∅ := by
    refine filter_eq_empty_iff.2 fun e heY hne => ?_
    have h1 := compCount_insert_of_not_joined (G := G) hne
    have h2 := compCount_union_le (G := G) (insert e B) Y
    have h3 : insert e B ∪ Y = B ∪ Y := by
      rw [insert_union, insert_eq_of_mem (mem_union_right B heY)]
    rw [h3] at h2
    unfold rk at h
    have : (compCount G (B ∪ Y) : ℝ) + 1 ≤ compCount G B := by exact_mod_cast (by omega)
    linarith
  rw [this]; simp

/-! ### Non-loop edges -/

lemma nl_nonneg (B Y : Finset E) : 0 ≤ nl G B Y := Nat.cast_nonneg _

lemma nl_mono {B B' Y Y' : Finset E} (hB : B ⊆ B') (hY : Y' ⊆ Y) : nl G B' Y' ≤ nl G B Y := by
  unfold nl
  exact_mod_cast card_le_card fun e he => by
    obtain ⟨heY, hn⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨hY heY, fun hj => hn (joined_mono G hB hj)⟩

lemma nl_le_card (B Y : Finset E) : nl G B Y ≤ Y.card := by
  unfold nl; exact_mod_cast card_le_card (filter_subset _ _)

/-- The sample keeps half of the non-loop edges in expectation. -/
theorem Ex_nl_sample (B Y : Finset E) :
    Ex (1 / 2) (fun r => nl G B (Y.filter fun e => r e = true)) = 1 / 2 * nl G B Y := by
  have h : ∀ r : E → Bool, nl G B (Y.filter fun e => r e = true) =
      (((Y.filter fun e => ¬G.Joined B (G.ends e).1 (G.ends e).2).filter
        fun e => r e = true).card : ℝ) := by
    intro r; unfold nl; congr 2; ext x; simp only [mem_filter]; tauto
  simp_rw [h]
  rw [Ex_sample_card]; rfl

/-! ### Light edges with `B` contracted -/

/-- A set each of whose edges is not joined by `B` and its heavier members is a forest over `B`. -/
theorem card_add_compCount_of_indep (hw : Function.Injective w) (B : Finset E) :
    ∀ n, ∀ A : Finset E, A.card = n →
      (∀ e ∈ A, ¬G.Joined (B ∪ A.filter fun x => w e < w x) (G.ends e).1 (G.ends e).2) →
      A.card + compCount G (B ∪ A) = compCount G B := by
  intro n
  induction n with
  | zero => intro A hA _; rw [card_eq_zero.1 hA]; simp
  | succ n ih =>
    intro A hA hind
    have hne : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨e, heA, hmin⟩ := exists_min_image A w hne
    have hA' : (A.erase e).card = n := by rw [card_erase_of_mem heA]; omega
    have hind' : ∀ f ∈ A.erase e,
        ¬G.Joined (B ∪ (A.erase e).filter fun x => w f < w x) (G.ends f).1 (G.ends f).2 := by
      intro f hf hj
      apply hind f (mem_of_mem_erase hf)
      exact joined_mono G
        (union_subset_union (subset_refl _) (filter_subset_filter _ (erase_subset e A))) hj
    have hsub : A.erase e ⊆ A.filter fun x => w e < w x := by
      intro x hx
      refine mem_filter.2 ⟨mem_of_mem_erase hx, ?_⟩
      exact lt_of_le_of_ne (hmin x (mem_of_mem_erase hx))
        (fun h => ne_of_mem_erase hx (hw h).symm)
    have hnj : ¬G.Joined (B ∪ A.erase e) (G.ends e).1 (G.ends e).2 := fun hj =>
      hind e heA (joined_mono G (union_subset_union (subset_refl _) hsub) hj)
    have h1 := compCount_insert_of_not_joined (G := G) hnj
    rw [← union_insert, insert_erase heA] at h1
    have h2 := ih (A.erase e) hA' hind'
    rw [card_erase_of_mem heA] at h2
    have : 1 ≤ A.card := card_pos.2 hne
    omega

/-- **Accepted light edges are at most the rank.** -/
theorem acc_card_le (hw : Function.Injective w) (B Y : Finset E) (r : E → Bool) :
    ((accSet G w B Y r).card : ℝ) ≤ rk G B Y := by
  set A := accSet G w B Y r
  have hA : A ⊆ Y := filter_subset _ _
  have hind : ∀ e ∈ A, ¬G.Joined (B ∪ A.filter fun x => w e < w x) (G.ends e).1 (G.ends e).2 := by
    intro e he hj
    obtain ⟨-, -, hn⟩ := mem_filter.1 he
    apply hn
    refine joined_mono G (union_subset_union (subset_refl _) fun x hx => ?_) hj
    obtain ⟨hxA, hlt⟩ := mem_filter.1 hx
    obtain ⟨hxY, hrx, -⟩ := mem_filter.1 hxA
    exact mem_filter.2 ⟨mem_filter.2 ⟨hxY, hrx⟩, hlt⟩
  have h := card_add_compCount_of_indep hw B _ A rfl hind
  have hle := compCount_union_le (G := G) (B ∪ A) Y
  rw [union_assoc, union_eq_right.2 hA] at hle
  unfold rk
  have h' : (A.card : ℝ) + compCount G (B ∪ A) = compCount G B := by exact_mod_cast h
  have hle' : (compCount G (B ∪ Y) : ℝ) ≤ compCount G (B ∪ A) := by exact_mod_cast hle
  linarith

/-- **The KKT sampling lemma with `B` contracted:** `E[#light edges] ≤ 2·rk`. -/
theorem Ex_lit_le (hw : Function.Injective w) (B Y : Finset E) :
    Ex (1 / 2) (fun r => ((litSet G w B Y r).card : ℝ)) ≤ 2 * rk G B Y := by
  set g : E → (E → Bool) → ℝ := fun e r =>
    if ¬G.Joined (B ∪ heavier w (Y.filter fun x => r x = true) e) (G.ends e).1 (G.ends e).2
    then 1 else 0 with hg
  have hlit : ∀ r, ((litSet G w B Y r).card : ℝ) = ∑ e ∈ Y, g e r := by
    intro r; unfold litSet; rw [card_filter]; push_cast; rfl
  have hacc : ∀ r, ((accSet G w B Y r).card : ℝ) =
      ∑ e ∈ Y, (if r e = true then g e r else 0) := by
    intro r; unfold accSet; rw [card_filter]; push_cast
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : r e = true <;>
      by_cases h2 : G.Joined (B ∪ heavier w (Y.filter fun x => r x = true) e)
        (G.ends e).1 (G.ends e).2 <;> simp [hg, h1, h2]
  have hflip : ∀ e, Ex (1 / 2) (fun r => if r e = true then g e r else 0) =
      1 / 2 * Ex (1 / 2) (g e) := by
    intro e
    refine indep_flip (1 / 2) e (g e) (fun r => ?_)
    have : heavier w (Y.filter fun x => ExactMinCut.Graph.flip e r x = true) e =
        heavier w (Y.filter fun x => r x = true) e := by
      ext x
      simp only [heavier, mem_filter]
      constructor
      · rintro ⟨⟨hx, hr⟩, hlt⟩
        have hne : x ≠ e := fun h => lt_irrefl (w e) (h ▸ hlt)
        refine ⟨⟨hx, ?_⟩, hlt⟩
        unfold ExactMinCut.Graph.flip at hr; rwa [Function.update_of_ne hne] at hr
      · rintro ⟨⟨hx, hr⟩, hlt⟩
        have hne : x ≠ e := fun h => lt_irrefl (w e) (h ▸ hlt)
        refine ⟨⟨hx, ?_⟩, hlt⟩
        unfold ExactMinCut.Graph.flip; rwa [Function.update_of_ne hne]
    simp only [hg, this]
  have hEacc : Ex (1 / 2) (fun r => ((accSet G w B Y r).card : ℝ)) ≤ rk G B Y := by
    calc _ ≤ Ex (1 / 2) (fun _ => rk G B Y) :=
          Ex_mono' (by norm_num) (by norm_num) fun r => acc_card_le hw B Y r
      _ = rk G B Y := Ex_const' _ _
  have hEq : Ex (1 / 2) (fun r => ((litSet G w B Y r).card : ℝ)) =
      2 * Ex (1 / 2) (fun r => ((accSet G w B Y r).card : ℝ)) := by
    simp_rw [hlit, hacc]
    simp only [Ex_sum]
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [hflip e]; ring
  linarith

/-- The light edges for the sample's forest are light for the sample's heavier edges. -/
theorem Lt_subset_lit (B Y : Finset E) (r : E → Bool) :
    Lt G w B Y r ⊆ litSet G w (B1 G w B Y) (Y1 G w B Y) r := by
  intro e he
  obtain ⟨heY, hn⟩ := mem_filter.1 he
  refine mem_filter.2 ⟨heY, fun hj => hn ?_⟩
  refine joined_lift G (fun g hg => ?_) hj
  rcases mem_union.1 hg with hgB | hgH
  · exact joined_of_mem G (mem_union_left _ hgB)
  · obtain ⟨hgS, hlt⟩ := mem_filter.1 hgH
    have := ends_joined_msf' (G := G) (w := w) (B1 G w B Y) (Sm G w B Y r) hgS
    refine joined_mono G (union_subset_union (subset_refl _) fun x hx => ?_) this
    obtain ⟨hxF, hx⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hxF, hlt.trans_le hx⟩

/-! ### The expected work -/

lemma ExT_workT_succ (c : ℝ) (d : ℕ) (B Y : Finset E) :
    ExT (d + 1) (fun t => workT G w c (d + 1) t B Y) =
      Ex (1 / 2) (fun r => c * nl G B Y + ExT d (fun tl => workT G w c d tl (B1 G w B Y)
        (Sm G w B Y r)) + ExT d (fun tr => workT G w c d tr (B1 G w B Y) (Lt G w B Y r))) := by
  simp only [ExT, workT]
  congr 1; funext r
  simp only [ExT_const_add, ExT_add_const]

/-- **Expected work of the KKT recursion:** `E[work] ≤ 2c·(nl B Y + rk B Y)` for every budget. -/
theorem Ex_workT (hw : Function.Injective w) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (d : ℕ) (B Y : Finset E),
      ExT d (fun t => workT G w c d t B Y) ≤ 2 * c * (nl G B Y + rk G B Y)
  | 0, B, Y => by
    have h1 := nl_nonneg (G := G) B Y
    have h2 := rk_nonneg (G := G) B Y
    show c * nl G B Y ≤ _
    nlinarith
  | d + 1, B, Y => by
    rw [ExT_workT_succ]
    have hpt : ∀ r : E → Bool,
        c * nl G B Y + ExT d (fun tl => workT G w c d tl (B1 G w B Y) (Sm G w B Y r)) +
          ExT d (fun tr => workT G w c d tr (B1 G w B Y) (Lt G w B Y r)) ≤
        (c * nl G B Y + 4 * c * rk G (B1 G w B Y) (Y1 G w B Y)) +
          2 * c * nl G (B1 G w B Y) (Sm G w B Y r) +
          2 * c * ((litSet G w (B1 G w B Y) (Y1 G w B Y) r).card : ℝ) := by
      intro r
      have e1 := Ex_workT hw hc d (B1 G w B Y) (Sm G w B Y r)
      have e2 := Ex_workT hw hc d (B1 G w B Y) (Lt G w B Y r)
      have r1 := rk_anti (G := G) (B := B1 G w B Y) (Sm_subset (G := G) (w := w) B Y r)
      have r2 := rk_anti (G := G) (B := B1 G w B Y) (Lt_subset (G := G) (w := w) B Y r)
      have n2 : nl G (B1 G w B Y) (Lt G w B Y r) ≤
          ((litSet G w (B1 G w B Y) (Y1 G w B Y) r).card : ℝ) :=
        (nl_le_card _ _).trans (by exact_mod_cast card_le_card (Lt_subset_lit B Y r))
      have hc2 : 0 ≤ 2 * c := by linarith
      have m1 := mul_le_mul_of_nonneg_left (add_le_add_left r1 (nl G (B1 G w B Y) (Sm G w B Y r)))
        hc2
      have m2 := mul_le_mul_of_nonneg_left (add_le_add n2 r2) hc2
      linarith
    have hE := Ex_mono' (p := 1 / 2) (by norm_num) (by norm_num) hpt
    rw [Ex_affine] at hE
    have hS := Ex_nl_sample (G := G) (B1 G w B Y) (Y1 G w B Y)
    have hL := Ex_lit_le (G := G) hw (B1 G w B Y) (Y1 G w B Y)
    have hR := rk_two_rounds (G := G) (w := w) B Y
    have hN := nl_mono (G := G) (B := B) (B' := B1 G w B Y) (Y := Y) (Y' := Y1 G w B Y)
      subset_union_left sdiff_subset
    have hR0 := rk_nonneg (G := G) (B1 G w B Y) (Y1 G w B Y)
    have hSdef : (fun r => nl G (B1 G w B Y) (Sm G w B Y r)) =
        fun r => nl G (B1 G w B Y) ((Y1 G w B Y).filter fun e => r e = true) := rfl
    rw [hSdef, hS] at hE
    have hc2 : 0 ≤ 2 * c := by linarith
    have m1 := mul_le_mul_of_nonneg_left hL hc2
    have m2 := mul_le_mul_of_nonneg_left hR (by linarith : (0 : ℝ) ≤ 4 * c)
    have m3 := mul_le_mul_of_nonneg_left hN hc
    nlinarith

/-- **KKT expected work from the top call.** With nothing contracted, on any edge set `X`, the
expected work is at most `2c·(|X| + n)`, for every budget. -/
theorem kkt_expected_work (hw : Function.Injective w) {c : ℝ} (hc : 0 ≤ c) (d : ℕ)
    (X : Finset E) :
    ExT d (fun t => workT G w c d t ∅ X) ≤ 2 * c * (X.card + Fintype.card V) := by
  have h := Ex_workT (G := G) hw hc d ∅ X
  have h1 := nl_le_card (G := G) (∅ : Finset E) X
  have h2 : rk G ∅ X ≤ Fintype.card V := by
    unfold rk
    rw [compCount_empty G]
    have : (0 : ℝ) ≤ compCount G (∅ ∪ X) := Nat.cast_nonneg _
    linarith
  have hc2 : 0 ≤ 2 * c := by linarith
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc2
  linarith

/-- The work of `kkt` from the top call is the work model on its coins. -/
theorem kktWork_top (hw : Function.Injective w) (c : ℝ) (d : ℕ) (ω : List Bool → E → Bool)
    (X : Finset E) : kktWork G w c d [] ω ∅ X = workT G w c d (treeOf d [] ω) ∅ X :=
  kktWork_eq hw c d [] ω ∅ X (disjoint_empty_left X)

end

end ExactMinCut.Graph.KKTCost

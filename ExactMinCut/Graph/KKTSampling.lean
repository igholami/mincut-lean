import Mathlib
import ExactMinCut.Graph.Kruskal
import ExactMinCut.Graph.MaxSpanningTree

/-!
# The Karger–Klein–Tarjan sampling lemma

External result used by Lemma 7.2 and Lemma 8.4 (the expected-linear minimum spanning tree
algorithm of Karger, Klein and Tarjan). The mathematical core of its analysis is the *sampling
lemma*: sample every edge independently with probability `p` and let `F` be the (maximum)
spanning forest of the sample; then the expected number of `F`-light edges is at most `(n − 1)/p`.

**Formulation.** Edges are processed in a list `l` (in decreasing weight order for the maximum
spanning forest convention of this repository). A coin vector `ω : E → Bool` chooses the sample.
An edge `e` processed after the prefix `l₁` is *light* (`Light G ω l₁ e`) if its endpoints are not
joined by the sampled edges of `l₁`; heavy otherwise.

* `kkt_sampling`: for `l` without repetitions, `p · E[#light edges] ≤ n − 1` under the product
  Bernoulli(`p`) law (`prob`, `Ex` are the explicit finite sums).
  The proof is the standard one: a light edge enters the sampled forest exactly when its own coin
  is heads, which is independent of the earlier coins (`indep_flip`), and the forest has at most
  `n − 1` edges (`accept_add_compCount`).
* `kruskal_filter_prefix`, `light_iff_forest`: lightness is the forest notion — for a strictly
  decreasing list, `e` is light iff its endpoints are not joined by the edges of the Kruskal forest
  `F` of the sample that are heavier than `e`.
* `heavy_not_mem_maxST`: the cycle property — a heavy edge is not in the maximum spanning tree of
  any edge set containing the sample (and `e`), with distinct weights.
-/

namespace ExactMinCut.Graph

open Finset Classical ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E)

/-- The sampled edges of a list. -/
def sampledSet (ω : E → Bool) (l : List E) : Finset E := (l.filter fun e => ω e).toFinset

/-- `e`, processed after the prefix `l`, is light: the sampled prefix does not join its ends. -/
def Light (ω : E → Bool) (l : List E) (e : E) : Prop :=
  ¬G.Joined (sampledSet ω l) (G.ends e).1 (G.ends e).2

/-- Number of light edges of a list. -/
def lightCount (ω : E → Bool) (l : List E) : ℕ :=
  (l.foldl (fun (s : List E × ℕ) e => (s.1 ++ [e], s.2 + if Light G ω s.1 e then 1 else 0))
    ([], 0)).2

/-- Number of light edges whose coin is heads (they enter the sampled forest). -/
def acceptCount (ω : E → Bool) (l : List E) : ℕ :=
  (l.foldl (fun (s : List E × ℕ) e =>
    (s.1 ++ [e], s.2 + if Light G ω s.1 e ∧ ω e = true then 1 else 0)) ([], 0)).2

lemma lightCount_fst (ω : E → Bool) (l : List E) :
    (l.foldl (fun (s : List E × ℕ) e => (s.1 ++ [e], s.2 + if Light G ω s.1 e then 1 else 0))
      ([], 0)).1 = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih => rw [List.foldl_append]; simp [ih]

lemma acceptCount_fst (ω : E → Bool) (l : List E) :
    (l.foldl (fun (s : List E × ℕ) e =>
      (s.1 ++ [e], s.2 + if Light G ω s.1 e ∧ ω e = true then 1 else 0)) ([], 0)).1 = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih => rw [List.foldl_append]; simp [ih]

lemma lightCount_snoc (ω : E → Bool) (l : List E) (e : E) :
    lightCount G ω (l ++ [e]) = lightCount G ω l + if Light G ω l e then 1 else 0 := by
  unfold lightCount; rw [List.foldl_append]; simp [lightCount_fst]

lemma acceptCount_snoc (ω : E → Bool) (l : List E) (e : E) :
    acceptCount G ω (l ++ [e]) =
      acceptCount G ω l + if Light G ω l e ∧ ω e = true then 1 else 0 := by
  unfold acceptCount; rw [List.foldl_append]; simp [acceptCount_fst]

lemma sampledSet_snoc (ω : E → Bool) (l : List E) (e : E) :
    sampledSet (ω := ω) (l ++ [e]) =
      if ω e = true then insert e (sampledSet ω l) else sampledSet ω l := by
  unfold sampledSet
  rw [List.filter_append]
  split_ifs with h
  · ext x; simp [h]
  · simp [h]

/-! ### The forest bound -/

/-- **Accepted light edges and components.** `#accepted + c(sampled) = n`. -/
theorem accept_add_compCount (ω : E → Bool) (l : List E) :
    acceptCount G ω l + compCount G (sampledSet ω l) = Fintype.card V := by
  induction l using List.reverseRecOn with
  | nil => simp [acceptCount, sampledSet, compCount_empty]
  | append_singleton l e ih =>
    rw [acceptCount_snoc, sampledSet_snoc]
    by_cases hω : ω e = true
    · rw [ite_eq_left hω]
      by_cases hL : Light G ω l e
      · rw [ite_eq_left ⟨hL, hω⟩]
        have := compCount_insert_of_not_joined (G := G) hL
        omega
      · rw [ite_eq_right (fun h => hL h.1)]
        unfold Light at hL; push Not at hL
        rw [compCount_insert_of_joined hL]
        omega
    · rw [ite_eq_right hω, ite_eq_right (fun h => hω h.2)]
      omega

theorem acceptCount_le [Nonempty V] (ω : E → Bool) (l : List E) :
    acceptCount G ω l ≤ Fintype.card V - 1 := by
  have h1 := accept_add_compCount G ω l
  have h2 := compCount_pos (G := G) (sampledSet ω l)
  omega

/-! ### The product Bernoulli law as a finite sum -/

/-- Probability of a coin vector under independent Bernoulli(`p`) coins. -/
def prob (p : ℝ) (ω : E → Bool) : ℝ := ∏ e, if ω e then p else 1 - p

/-- Expectation under the product law. -/
def Ex (p : ℝ) (f : (E → Bool) → ℝ) : ℝ := ∑ ω, prob p ω * f ω

/-- Flip the coin of `e`. -/
def flip (e : E) (ω : E → Bool) : E → Bool := Function.update ω e (!ω e)

lemma flip_flip (e : E) (ω : E → Bool) : flip e (flip e ω) = ω := by
  funext x
  unfold flip
  by_cases hx : x = e
  · subst hx; simp
  · simp [Function.update_of_ne hx]

lemma prob_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : E → Bool) : 0 ≤ prob p ω :=
  prod_nonneg fun e _ => by split_ifs <;> linarith

lemma sum_prob (p : ℝ) : ∑ ω : E → Bool, prob p ω = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun (_ : E) (b : Bool) => if b then p else 1 - p)]
  simp

lemma prob_flip (p : ℝ) (e : E) (ω : E → Bool) :
    prob p ω * (if ω e then 1 - p else p) = prob p (flip e ω) * (if ω e then p else 1 - p) := by
  unfold prob
  rw [← mul_prod_erase univ _ (mem_univ e), ← mul_prod_erase univ _ (mem_univ e)]
  have hrest : ∏ x ∈ univ.erase e, (if flip e ω x then p else 1 - p) =
      ∏ x ∈ univ.erase e, (if ω x then p else 1 - p) :=
    prod_congr rfl fun x hx => by
      unfold flip; rw [Function.update_of_ne (ne_of_mem_erase hx)]
  rw [hrest]
  unfold flip
  rw [Function.update_self]
  cases ω e <;> simp <;> ring

/-- Reindexing by the flip. -/
lemma sum_flip (e : E) (F : (E → Bool) → ℝ) : ∑ ω, F (flip e ω) = ∑ ω, F ω :=
  Equiv.sum_comp (Function.Involutive.toPerm (flip e) (flip_flip e)) F

/-- **Independence of one coin.** If `g` does not depend on the coin of `e`, then
`E[g · 1[ω e]] = p · E[g]`. -/
theorem indep_flip (p : ℝ) (e : E) (g : (E → Bool) → ℝ) (hg : ∀ ω, g (flip e ω) = g ω) :
    Ex p (fun ω => if ω e = true then g ω else 0) = p * Ex p g := by
  unfold Ex
  set A := ∑ ω, prob p ω * (if ω e = true then g ω else 0)
  set B := ∑ ω, prob p ω * (if ω e = true then 0 else g ω)
  have hT : ∑ ω, prob p ω * g ω = A + B := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  -- `(1 − p) A = p B`
  have hpt : ∀ ω, prob p ω * (1 - p) * (if ω e = true then g ω else 0) =
      p * (prob p (flip e ω) * (if flip e ω e = true then 0 else g (flip e ω))) := by
    intro ω
    have hfe : flip e ω e = !ω e := by unfold flip; rw [Function.update_self]
    rw [hfe, hg]
    have h := prob_flip p e ω
    cases hω : ω e
    · simp
    · simp only [hω, ite_true] at h
      simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      rw [h]; ring
  have hAB : (1 - p) * A = p * B := by
    have : (1 - p) * A = ∑ ω, prob p ω * (1 - p) * (if ω e = true then g ω else 0) := by
      rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
    rw [this, sum_congr rfl fun ω _ => hpt ω, ← mul_sum]
    congr 1
    exact sum_flip e (fun ω => prob p ω * (if ω e = true then 0 else g ω))
  rw [hT]
  linarith

/-! ### The sampling lemma -/

lemma light_flip {ω : E → Bool} {l : List E} {e x : E} (hx : x ∉ l) :
    Light G (flip x ω) l e ↔ Light G ω l e := by
  have : sampledSet (flip x ω) l = sampledSet ω l := by
    unfold sampledSet
    congr 1
    refine List.filter_congr fun y hy => ?_
    have hne : y ≠ x := fun h => hx (h ▸ hy)
    unfold flip; rw [Function.update_of_ne hne]
  unfold Light; rw [this]

/-- **`E[#accepted] = p · E[#light]`** for a list without repetitions. -/
theorem Ex_accept (p : ℝ) (l : List E) (hl : l.Nodup) :
    Ex p (fun ω => (acceptCount G ω l : ℝ)) = p * Ex p (fun ω => (lightCount G ω l : ℝ)) := by
  induction l using List.reverseRecOn with
  | nil => simp [Ex, acceptCount, lightCount]
  | append_singleton l e ih =>
    rw [List.nodup_append] at hl
    obtain ⟨hl1, -, hdisj⟩ := hl
    have he : e ∉ l := fun h => hdisj e h e (List.mem_singleton_self e) rfl
    have h1 : Ex p (fun ω => (acceptCount G ω (l ++ [e]) : ℝ)) =
        Ex p (fun ω => (acceptCount G ω l : ℝ)) +
          Ex p (fun ω => if ω e = true then (if Light G ω l e then (1 : ℝ) else 0) else 0) := by
      unfold Ex
      rw [← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      simp only [acceptCount_snoc]
      by_cases hω : ω e = true <;> by_cases hL : Light G ω l e <;> (simp [hω, hL]; try ring)
    have h2 : Ex p (fun ω => (lightCount G ω (l ++ [e]) : ℝ)) =
        Ex p (fun ω => (lightCount G ω l : ℝ)) +
          Ex p (fun ω => if Light G ω l e then (1 : ℝ) else 0) := by
      unfold Ex
      rw [← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      simp only [lightCount_snoc]
      by_cases hL : Light G ω l e <;> (simp [hL]; try ring)
    have h3 := indep_flip p e (fun ω => if Light G ω l e then (1 : ℝ) else 0) (fun ω => by
      simp only [light_flip G he])
    rw [h1, h2, ih hl1, h3]
    ring

/-- **The KKT sampling lemma:** `p · E[#light edges] ≤ n − 1`. -/
theorem kkt_sampling [Nonempty V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : List E)
    (hl : l.Nodup) :
    p * Ex p (fun ω => (lightCount G ω l : ℝ)) ≤ (Fintype.card V : ℝ) - 1 := by
  rw [← Ex_accept G p l hl]
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hb : ∀ ω, (acceptCount G ω l : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    intro ω
    have := acceptCount_le G ω l
    have : ((acceptCount G ω l : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub hn, Nat.cast_one] at this
  unfold Ex
  calc ∑ ω, prob p ω * (acceptCount G ω l : ℝ)
      ≤ ∑ ω, prob p ω * ((Fintype.card V : ℝ) - 1) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hb ω) (prob_nonneg hp0 hp1 ω)
    _ = (Fintype.card V : ℝ) - 1 := by rw [← sum_mul, sum_prob, one_mul]

/-! ### Lightness in terms of the sampled forest, and the cycle property -/

/-- Kruskal on `l₁ ++ l₂`, restricted to the edges of `l₁`, is Kruskal on `l₁`. -/
theorem kruskal_filter_prefix (l₁ l₂ : List E) (hdisj : ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b) :
    (kruskal G (l₁ ++ l₂)).filter (· ∈ l₁) = kruskal G l₁ := by
  induction l₂ using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil]
    ext x
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hx; exact List.mem_toFinset.1 (kruskal_subset G l₁ hx)
  | append_singleton l₂ e ih =>
    have he : e ∉ l₁ := fun h => hdisj e h e (List.mem_append_right _ (List.mem_singleton_self e))
      rfl
    rw [← List.append_assoc, kruskal_snoc]
    have ih' := ih fun a ha b hb => hdisj a ha b (List.mem_append_left _ hb)
    unfold kstepE
    split_ifs
    · exact ih'
    · rw [filter_insert, ite_eq_right he]; exact ih'

lemma sampledSet_eq (ω : E → Bool) (l : List E) : sampledSet ω l = (l.filter fun e => ω e).toFinset :=
  rfl

/-- **Lightness is the forest notion.** With `l = l₁ ++ e :: l₂` in strictly decreasing weight
order, `e` is light iff its endpoints are not joined by the edges of the sampled Kruskal forest
heavier than `e`. -/
theorem light_iff_forest (ω : E → Bool) {w : E → ℝ} {l₁ l₂ : List E} {e : E}
    (hl : (l₁ ++ e :: l₂).Pairwise fun a b => w b < w a) :
    Light G ω l₁ e ↔
      ¬G.Joined ((kruskal G ((l₁ ++ e :: l₂).filter fun x => ω x)).filter fun x => w e < w x)
        (G.ends e).1 (G.ends e).2 := by
  set F := kruskal G ((l₁ ++ e :: l₂).filter fun x => ω x)
  rw [List.pairwise_append] at hl
  obtain ⟨-, hl2, hcross⟩ := hl
  rw [List.pairwise_cons] at hl2
  -- heavier forest edges are exactly the forest edges from `l₁`
  have hsplit : (l₁ ++ e :: l₂).filter (fun x => ω x) =
      l₁.filter (fun x => ω x) ++ (e :: l₂).filter (fun x => ω x) := List.filter_append _ _
  have hdisj : ∀ a ∈ l₁.filter (fun x => ω x), ∀ b ∈ (e :: l₂).filter (fun x => ω x), a ≠ b := by
    intro a ha b hb hab
    have ha' := (List.mem_filter.1 ha).1
    have hb' := (List.mem_filter.1 hb).1
    have := hcross a ha' b hb'
    rw [hab] at this; exact lt_irrefl _ this
  have hF : F.filter (fun x => w e < w x) = kruskal G (l₁.filter fun x => ω x) := by
    rw [← kruskal_filter_prefix G _ _ hdisj, ← hsplit]
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hxF, hlt⟩
      refine ⟨hxF, ?_⟩
      have hxl := List.mem_toFinset.1 (kruskal_subset G _ hxF)
      rw [hsplit, List.mem_append] at hxl
      rcases hxl with h | h
      · exact h
      · exfalso
        rcases List.mem_cons.1 (List.mem_filter.1 h).1 with rfl | h'
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hl2.1 x h')
    · rintro ⟨hxF, hx⟩
      exact ⟨hxF, hcross x (List.mem_filter.1 hx).1 e (List.mem_cons_self)⟩
  rw [hF, Light, joined_kruskal]
  rfl

/-- **Cycle property.** A heavy edge is not in the maximum spanning tree (distinct weights) of any
edge set `X` containing `e` whose heavier part contains the sampled prefix. -/
theorem heavy_not_mem_maxST {X : Finset E} {w : E → ℝ} {T : Finset E} (hT : G.IsMaxSTOn X w T)
    (hw : Set.InjOn w X) {ω : E → Bool} {l₁ : List E} {e : E} (heX : e ∈ X)
    (hsub : sampledSet ω l₁ ⊆ X.filter fun f => w e < w f) (hheavy : ¬Light G ω l₁ e) :
    e ∉ T := by
  rw [mem_maxST_iff hT hw heX, not_not]
  unfold Light at hheavy; push Not at hheavy
  exact joined_mono G hsub hheavy

end

end ExactMinCut.Graph

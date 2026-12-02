import Mathlib
import ExactMinCut.Section08.ForestProcess

/-!
# One certificate for all thresholds (§6.1, inequality (3))

Paper reference: §6.1. A maximum adjacency (MA) ordering scans vertices in an order `ord`; when a
vertex is scanned, each unscanned neighbour `u` has key equal to its capacity to the scanned set.
For a pair `e` with later endpoint `u`, `ℓ_e` is the key of `u` just before the pair is processed
and `h_e = ℓ_e + c_e`; the clipped capacity is `c_k(e) = max{0, min{k, h_e} − ℓ_e}`. Claim (3):

  `∑_e c_k(e) ≤ (n − 1) k`  and  `min{k, c(δ(S))} ≤ c_k(δ(S)) ≤ c(δ(S))` for every cut `S`.

**Formulation.** Pairs are aggregated (no two pairs join the same two vertices: `Simple`), have no
loops, and the scan order `ord : V → ℕ` is injective with the MA property
`key i w ≤ key i v` whenever `ord v = i ≤ ord w`. Then `ℓ_e = key_{ord(earlier e)}(later e)`.

* `active_joined` (**the layer-forest invariant**): at a generic layer `t > 0`, all vertices that
  are unscanned at stage `i` and have key `> t` are joined by the pairs `f` scanned before stage `i`
  with `ℓ_f < t < h_f`.
* `pair_joined`: the endpoints of every pair are joined by the layer forest `F_t` for every
  generic `t ∈ (0, h_e)`.
* `cut_lower` (**the lower bound in (3)**) and `cut_upper`, `total_le` (the other two bounds).
-/

namespace ExactMinCut.Section06

open Finset Classical MeasureTheory ExactMinCut.Graph ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E) (ord : V → ℕ)

/-- `f` joins `v` to a vertex scanned before stage `i`. -/
def ScannedNbr (i : ℕ) (v : V) (f : E) : Prop :=
  ((G.ends f).1 = v ∧ ord (G.ends f).2 < i) ∨ ((G.ends f).2 = v ∧ ord (G.ends f).1 < i)

/-- The key of `v` at stage `i`: its capacity to the vertices scanned before stage `i`. -/
def key (i : ℕ) (v : V) : ℝ := ∑ f ∈ univ.filter (ScannedNbr G ord i v), G.cap f

/-- Earlier and later endpoints of a pair. -/
def earlier (e : E) : V :=
  if ord (G.ends e).1 < ord (G.ends e).2 then (G.ends e).1 else (G.ends e).2
def later (e : E) : V :=
  if ord (G.ends e).1 < ord (G.ends e).2 then (G.ends e).2 else (G.ends e).1

/-- `ℓ_e` and `h_e`. -/
def lo (e : E) : ℝ := key G ord (ord (earlier G ord e)) (later G ord e)
def hi (e : E) : ℝ := lo G ord e + G.cap e

/-- The clipped capacity `c_k(e)`. -/
def clipped (k : ℝ) (e : E) : ℝ := max 0 (min k (hi G ord e) - lo G ord e)

/-- The layer forest at `t`, restricted to pairs scanned before stage `i`. -/
def layer (t : ℝ) (i : ℕ) : Finset E :=
  univ.filter fun f => lo G ord f < t ∧ t < hi G ord f ∧ ord (earlier G ord f) < i

/-- The full layer forest at `t`. -/
def layerAll (t : ℝ) : Finset E := univ.filter fun f => lo G ord f < t ∧ t < hi G ord f

/-- No two pairs join the same two vertices. -/
def Simple : Prop :=
  ∀ e f, ((G.ends e).1 = (G.ends f).1 ∧ (G.ends e).2 = (G.ends f).2) ∨
    ((G.ends e).1 = (G.ends f).2 ∧ (G.ends e).2 = (G.ends f).1) → e = f

/-- The maximum adjacency property. -/
def MAOrder : Prop := ∀ i v w, ord v = i → i ≤ ord w → key G ord i w ≤ key G ord i v

variable {G ord}

lemma key_zero (v : V) : key G ord 0 v = 0 := by
  unfold key
  rw [Finset.sum_eq_zero]
  intro f hf
  simp [ScannedNbr] at hf

lemma key_nonneg (i : ℕ) (v : V) : 0 ≤ key G ord i v :=
  Finset.sum_nonneg fun f _ => G.cap_nonneg f

lemma key_mono {i j : ℕ} (hij : i ≤ j) (v : V) : key G ord i v ≤ key G ord j v := by
  unfold key
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, ScannedNbr] at hf ⊢
    rcases hf with h | h
    · exact Or.inl ⟨h.1, by omega⟩
    · exact Or.inr ⟨h.1, by omega⟩
  · intro f _ _; exact G.cap_nonneg f

lemma lo_nonneg (e : E) : 0 ≤ lo G ord e := key_nonneg _ _

lemma earlier_later (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (e : E) : ord (earlier G ord e) < ord (later G ord e) := by
  unfold earlier later
  split_ifs with h
  · exact h
  · have hne : ord (G.ends e).1 ≠ ord (G.ends e).2 := fun h' => hloop e (hinj h')
    omega

lemma ends_earlier_later (e : E) :
    (G.ends e = (earlier G ord e, later G ord e)) ∨ (G.ends e = (later G ord e, earlier G ord e)) := by
  unfold earlier later
  split_ifs
  · left; rfl
  · right; rfl

/-! ### One scan step -/

/-- Pairs joining `w` to a vertex of order exactly `i`. -/
def ExactNbr (G : Multigraph V E) (ord : V → ℕ) (i : ℕ) (w : V) (f : E) : Prop :=
  ((G.ends f).1 = w ∧ ord (G.ends f).2 = i) ∨ ((G.ends f).2 = w ∧ ord (G.ends f).1 = i)

lemma scannedNbr_succ (i : ℕ) (w : V) (f : E) :
    ScannedNbr G ord (i + 1) w f ↔ ScannedNbr G ord i w f ∨ ExactNbr G ord i w f := by
  unfold ScannedNbr ExactNbr
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
      · exact Or.inl (Or.inl ⟨h1, h⟩)
      · exact Or.inr (Or.inl ⟨h1, h⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
      · exact Or.inl (Or.inr ⟨h1, h⟩)
      · exact Or.inr (Or.inr ⟨h1, h⟩)
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩

lemma not_scanned_and_exact (i : ℕ) (w : V) (f : E) :
    ¬(ScannedNbr G ord i w f ∧ ExactNbr G ord i w f) := by
  unfold ScannedNbr ExactNbr
  rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩
  · omega
  · have he := h1.trans h3.symm; rw [he] at h4; omega
  · have he := h1.trans h3.symm; rw [he] at h4; omega
  · omega

lemma key_succ (i : ℕ) (w : V) :
    key G ord (i + 1) w = key G ord i w + ∑ f ∈ univ.filter (ExactNbr G ord i w), G.cap f := by
  unfold key
  rw [← Finset.sum_union]
  · congr 1; ext f; simp only [mem_filter, mem_univ, true_and, mem_union]
    exact scannedNbr_succ i w f
  · rw [Finset.disjoint_filter]; intro f _ h1 h2; exact not_scanned_and_exact i w f ⟨h1, h2⟩

/-- If the key of `w` grows at stage `i`, a unique pair `f` joins `w` to the vertex scanned at
stage `i`, and its interval is `[key_i w, key_{i+1} w)`. -/
lemma exists_pair_of_key_lt (hinj : Function.Injective ord) (hsimple : Simple G) {i : ℕ} {w : V}
    (hw : i < ord w) (hlt : key G ord i w < key G ord (i + 1) w) :
    ∃ f, ord (earlier G ord f) = i ∧ later G ord f = w ∧ lo G ord f = key G ord i w ∧
      hi G ord f = key G ord (i + 1) w := by
  rw [key_succ] at hlt
  have hne : (univ.filter (ExactNbr G ord i w)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hlt; linarith
  obtain ⟨f, hf⟩ := hne
  have hf' : ExactNbr G ord i w f := (mem_filter.1 hf).2
  -- the set is `{f}`
  have hsing : univ.filter (ExactNbr G ord i w) = {f} := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hg
      apply hsimple
      unfold ExactNbr at hf' hg
      rcases hf' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hg with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · left; exact ⟨b1.trans a1.symm, hinj (b2.trans a2.symm)⟩
      · right; exact ⟨hinj (b2.trans a2.symm), b1.trans a1.symm⟩
      · right; exact ⟨b1.trans a1.symm, hinj (b2.trans a2.symm)⟩
      · left; exact ⟨hinj (b2.trans a2.symm), b1.trans a1.symm⟩
    · rintro rfl; exact hf'
  -- earlier and later endpoints of `f`
  have hlat : later G ord f = w ∧ ord (earlier G ord f) = i := by
    unfold ExactNbr at hf'
    unfold earlier later
    rcases hf' with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have hc : ¬ord (G.ends f).1 < ord (G.ends f).2 := by rw [a1, a2]; omega
      rw [ite_eq_right hc, ite_eq_right hc]; exact ⟨a1, a2⟩
    · have hc : ord (G.ends f).1 < ord (G.ends f).2 := by rw [a1, a2]; omega
      rw [ite_eq_left hc, ite_eq_left hc]; exact ⟨a1, a2⟩
  have hel : later G ord f = w ∧ later G ord f = w := ⟨hlat.1, hlat.1⟩
  have hord : ord (earlier G ord f) = i := hlat.2
  refine ⟨f, hord, hel.2, ?_, ?_⟩
  · unfold lo; rw [hord, hel.2]
  · unfold hi lo; rw [hord, hel.2, key_succ, hsing, sum_singleton]

/-- If no vertex has order `i`, keys do not change at stage `i`. -/
lemma key_succ_of_none {i : ℕ} (hnone : ∀ z, ord z ≠ i) (w : V) :
    key G ord (i + 1) w = key G ord i w := by
  rw [key_succ, add_eq_left]
  apply Finset.sum_eq_zero
  intro f hf
  have := (mem_filter.1 hf).2
  unfold ExactNbr at this
  rcases this with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd h (hnone _)
  · exact absurd h (hnone _)

lemma layer_mono {t : ℝ} {i j : ℕ} (hij : i ≤ j) : layer G ord t i ⊆ layer G ord t j := by
  intro f hf
  simp only [layer, mem_filter, mem_univ, true_and] at hf ⊢
  exact ⟨hf.1, hf.2.1, by omega⟩

/-- **The layer-forest invariant.** -/
theorem active_joined (hinj : Function.Injective ord) (hsimple : Simple G) (hMA : MAOrder G ord)
    {t : ℝ} (ht0 : 0 < t) (hgen : ∀ e, lo G ord e ≠ t) :
    ∀ i, ∀ v w, i ≤ ord v → t < key G ord i v → i ≤ ord w → t < key G ord i w →
      G.Joined (layer G ord t i) v w := by
  intro i
  induction i with
  | zero => intro v w _ hv; rw [key_zero] at hv; linarith
  | succ i ih =>
    intro v w hv hkv hw hkw
    by_cases hz : ∃ z, ord z = i
    · obtain ⟨z, hz⟩ := hz
      -- every active vertex is joined to `z`
      have hcenter : ∀ x, i + 1 ≤ ord x → t < key G ord (i + 1) x →
          G.Joined (layer G ord t (i + 1)) z x := by
        intro x hx hkx
        by_cases hold : t < key G ord i x
        · have hzact : t < key G ord i z := lt_of_lt_of_le hold (hMA i z x hz (by omega))
          exact joined_mono G (layer_mono (by omega)) (ih z x (by omega) hzact (by omega) hold)
        · push Not at hold
          obtain ⟨f, hfo, hfl, hflo, hfhi⟩ :=
            exists_pair_of_key_lt hinj hsimple (by omega : i < ord x) (lt_of_le_of_lt hold hkx)
          have hflt : lo G ord f < t := lt_of_le_of_ne (hflo ▸ hold) (hgen f)
          have hfmem : f ∈ layer G ord t (i + 1) := by
            simp only [layer, mem_filter, mem_univ, true_and]
            exact ⟨hflt, hfhi ▸ hkx, by omega⟩
          have hj := joined_of_mem G hfmem
          have hez : earlier G ord f = z := hinj (hfo.trans hz.symm)
          rcases ends_earlier_later (G := G) (ord := ord) f with h | h
          · rw [h, hez, hfl] at hj; exact hj
          · rw [h, hez, hfl] at hj; exact joined_symm G hj
      exact joined_trans G (joined_symm G (hcenter v hv hkv)) (hcenter w hw hkw)
    · push Not at hz
      rw [key_succ_of_none hz] at hkv hkw
      exact joined_mono G (layer_mono (by omega)) (ih v w (by omega) hkv (by omega) hkw)

lemma layer_sub_all {t : ℝ} (i : ℕ) : layer G ord t i ⊆ layerAll G ord t := by
  intro f hf
  simp only [layer, layerAll, mem_filter, mem_univ, true_and] at hf ⊢
  exact ⟨hf.1, hf.2.1⟩

/-- **Pairs are joined below their right endpoint.** -/
theorem pair_joined (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Simple G) (hMA : MAOrder G ord) (e : E) {t : ℝ} (ht0 : 0 < t)
    (hgen : ∀ e, lo G ord e ≠ t) (hth : t < hi G ord e) :
    G.Joined (layerAll G ord t) (G.ends e).1 (G.ends e).2 := by
  by_cases h : lo G ord e < t
  · exact joined_of_mem G (by simp [layerAll, h, hth])
  · have hlt : t < lo G ord e := lt_of_le_of_ne (not_lt.1 h) (hgen e).symm
    set i := ord (earlier G ord e)
    have hel := earlier_later (G := G) (ord := ord) hinj hloop e
    have hw : t < key G ord i (later G ord e) := hlt
    have hu : t < key G ord i (earlier G ord e) :=
      lt_of_lt_of_le hw (hMA i _ _ rfl hel.le)
    have hj := joined_mono G (layer_sub_all i)
      (active_joined hinj hsimple hMA ht0 hgen i _ _ le_rfl hu hel.le hw)
    rcases ends_earlier_later (G := G) (ord := ord) e with h' | h'
    · rw [h']; exact hj
    · rw [h']; exact joined_symm G hj

lemma ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max 0 x) = ENNReal.ofReal x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

lemma clipped_nonneg (k : ℝ) (e : E) : 0 ≤ clipped G ord k e := le_max_left _ _

/-- **The upper bound in (3).** -/
theorem cut_upper (S : Finset V) (k : ℝ) :
    ∑ e ∈ G.boundary S, clipped G ord k e ≤ G.cutCap S := by
  unfold Multigraph.cutCap Multigraph.capOf
  refine Finset.sum_le_sum fun e _ => max_le (G.cap_nonneg e) ?_
  have h1 : min k (hi G ord e) ≤ hi G ord e := min_le_right _ _
  have h2 : hi G ord e = lo G ord e + G.cap e := rfl
  linarith

/-- **The lower bound in (3)**: `min{k, c(δ(S))} ≤ c_k(δ(S))`. -/
theorem cut_lower (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Simple G) (hMA : MAOrder G ord) (S : Finset V) {k : ℝ} (_hk : 0 < k) :
    min k (G.cutCap S) ≤ ∑ e ∈ G.boundary S, clipped G ord k e := by
  by_cases hbig : ∃ e ∈ G.boundary S, k < hi G ord e
  · obtain ⟨e, heS, hek⟩ := hbig
    -- every generic layer below `k` meets the cut
    have hcover : Set.Ioo 0 k ⊆ (⋃ f ∈ G.boundary S, Set.Ioo (lo G ord f) (min k (hi G ord f))) ∪
        Set.range (lo G ord) := by
      intro t ht
      by_cases hgen : ∀ f, lo G ord f ≠ t
      · left
        have hj := pair_joined hinj hloop hsimple hMA e ht.1 hgen (ht.2.trans hek)
        by_contra hno
        simp only [Set.mem_iUnion, not_exists] at hno
        have hside := side_of_joined G (C := S) (F := layerAll G ord t) (fun f hf hcr => by
          simp only [layerAll, mem_filter, mem_univ, true_and] at hf
          exact hno f (by simp [Multigraph.boundary, hcr]) ⟨hf.1, lt_min ht.2 hf.2⟩) hj
        have hcr : G.Crosses S e := by simpa [Multigraph.boundary] using heS
        exact hcr (propext hside)
      · right
        push Not at hgen
        obtain ⟨f, hf⟩ := hgen
        exact ⟨f, hf⟩
    have hvol : ENNReal.ofReal k ≤ ∑ f ∈ G.boundary S, ENNReal.ofReal (clipped G ord k f) := by
      calc ENNReal.ofReal k = volume (Set.Ioo 0 k) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ volume ((⋃ f ∈ G.boundary S, Set.Ioo (lo G ord f) (min k (hi G ord f))) ∪
              Set.range (lo G ord)) := measure_mono hcover
        _ ≤ volume (⋃ f ∈ G.boundary S, Set.Ioo (lo G ord f) (min k (hi G ord f))) +
              volume (Set.range (lo G ord)) := measure_union_le _ _
        _ = volume (⋃ f ∈ G.boundary S, Set.Ioo (lo G ord f) (min k (hi G ord f))) := by
              rw [(Set.finite_range _).measure_zero, add_zero]
        _ ≤ ∑ f ∈ G.boundary S, volume (Set.Ioo (lo G ord f) (min k (hi G ord f))) :=
              measure_biUnion_finset_le _ _
        _ = ∑ f ∈ G.boundary S, ENNReal.ofReal (clipped G ord k f) := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [Real.volume_Ioo, clipped, ofReal_max_zero]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ => clipped_nonneg k f),
      ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun f _ => clipped_nonneg k f)] at hvol
    exact (min_le_left _ _).trans hvol
  · push Not at hbig
    have : ∑ e ∈ G.boundary S, clipped G ord k e = G.cutCap S := by
      unfold Multigraph.cutCap Multigraph.capOf
      refine Finset.sum_congr rfl fun e he => ?_
      unfold clipped
      rw [min_eq_right (hbig e he)]
      unfold hi; rw [add_sub_cancel_left, max_eq_right (G.cap_nonneg e)]
    rw [this]; exact min_le_right _ _

/-! ### The total bound -/

lemma exact_of_pair (e : E) : ExactNbr G ord (ord (earlier G ord e)) (later G ord e) e := by
  unfold ExactNbr
  rcases ends_earlier_later (G := G) (ord := ord) e with h | h
  · right; rw [h]; exact ⟨rfl, rfl⟩
  · left; rw [h]; exact ⟨rfl, rfl⟩

/-- Intervals at a common later endpoint are disjoint (ordered by the earlier endpoint). -/
lemma hi_le_lo (_hinj : Function.Injective ord) (_hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    {e f : E} (hl : later G ord e = later G ord f)
    (hord : ord (earlier G ord e) < ord (earlier G ord f)) : hi G ord e ≤ lo G ord f := by
  set i := ord (earlier G ord e)
  have h1 : hi G ord e ≤ key G ord (i + 1) (later G ord e) := by
    rw [key_succ]
    unfold hi lo
    have : G.cap e ≤ ∑ g ∈ univ.filter (ExactNbr G ord i (later G ord e)), G.cap g :=
      Finset.single_le_sum (fun g _ => G.cap_nonneg g)
        (by simp [exact_of_pair e, i])
    linarith
  have h2 := key_mono (G := G) (ord := ord) (show i + 1 ≤ ord (earlier G ord f) by omega)
    (later G ord e)
  unfold lo; rw [← hl]; linarith

lemma earlier_ne (_hinj : Function.Injective ord) (hsimple : Simple G) {e f : E} (hef : e ≠ f)
    (hl : later G ord e = later G ord f) : earlier G ord e ≠ earlier G ord f := by
  intro he
  apply hef
  apply hsimple
  rcases ends_earlier_later (G := G) (ord := ord) e with h1 | h1 <;>
    rcases ends_earlier_later (G := G) (ord := ord) f with h2 | h2 <;> rw [h1, h2, he, hl] <;> simp

/-- The clipped intervals at one later endpoint have total length at most `k`. -/
lemma sum_at_later_le (hinj : Function.Injective ord) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (hsimple : Simple G) {k : ℝ} (hk : 0 ≤ k) (w : V) :
    ∑ e ∈ univ.filter (fun e => later G ord e = w), clipped G ord k e ≤ k := by
  set s := univ.filter (fun e => later G ord e = w)
  have hdisj : (s : Set E).PairwiseDisjoint fun e => Set.Ioo (lo G ord e) (min k (hi G ord e)) := by
    intro e he f hf hef
    simp only [s, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at he hf
    have hl : later G ord e = later G ord f := he.trans hf.symm
    have hne := earlier_ne hinj hsimple hef hl
    have hno : ord (earlier G ord e) ≠ ord (earlier G ord f) := fun h => hne (hinj h)
    rw [Function.onFun, Set.disjoint_iff]
    rintro t ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases lt_or_gt_of_ne hno with h | h
    · have := hi_le_lo hinj hloop hl h
      have := min_le_right k (hi G ord e); linarith
    · have := hi_le_lo hinj hloop hl.symm h
      have := min_le_right k (hi G ord f); linarith
  have hvol : ∑ e ∈ s, ENNReal.ofReal (clipped G ord k e) ≤ ENNReal.ofReal k := by
    calc ∑ e ∈ s, ENNReal.ofReal (clipped G ord k e)
        = ∑ e ∈ s, volume (Set.Ioo (lo G ord e) (min k (hi G ord e))) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Real.volume_Ioo, clipped, ofReal_max_zero]
      _ = volume (⋃ e ∈ s, Set.Ioo (lo G ord e) (min k (hi G ord e))) :=
          (measure_biUnion_finset hdisj fun _ _ => measurableSet_Ioo).symm
      _ ≤ volume (Set.Ioo 0 k) := by
          refine measure_mono (Set.iUnion₂_subset fun e _ => ?_)
          exact Set.Ioo_subset_Ioo (lo_nonneg e) (min_le_left _ _)
      _ = ENNReal.ofReal k := by rw [Real.volume_Ioo, sub_zero]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ => clipped_nonneg k f),
    ENNReal.ofReal_le_ofReal_iff hk] at hvol
  exact hvol

/-- **The total bound in (3)**: `∑_e c_k(e) ≤ (n − 1) k`. -/
theorem total_le [Nonempty V] (hinj : Function.Injective ord)
    (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) (hsimple : Simple G) {k : ℝ} (hk : 0 ≤ k) :
    ∑ e, clipped G ord k e ≤ ((Fintype.card V : ℝ) - 1) * k := by
  -- the first scanned vertex is never a later endpoint
  obtain ⟨w₀, -, hw₀⟩ := (univ : Finset V).exists_min_image ord univ_nonempty
  rw [← Finset.sum_fiberwise univ (later G ord) (clipped G ord k)]
  rw [← Finset.add_sum_erase _ _ (mem_univ w₀)]
  have h0 : ∑ e ∈ univ.filter (fun e => later G ord e = w₀), clipped G ord k e = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have hl := (mem_filter.1 he).2
    have := earlier_later (G := G) (ord := ord) hinj hloop e
    rw [hl] at this
    have := hw₀ (earlier G ord e) (mem_univ _)
    omega
  rw [h0, zero_add]
  calc ∑ w ∈ univ.erase w₀, ∑ e ∈ univ.filter (fun e => later G ord e = w), clipped G ord k e
      ≤ ∑ w ∈ univ.erase w₀, k := Finset.sum_le_sum fun w _ => sum_at_later_le hinj hloop hsimple hk w
    _ = ((Fintype.card V : ℝ) - 1) * k := by
        rw [Finset.sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
        have : 1 ≤ Fintype.card V := Fintype.card_pos
        push_cast [Nat.cast_sub this]; ring

/-! ### Existence of a maximum adjacency ordering (greedy scan) -/

variable (G)

/-- Key with respect to a scanned set. -/
def keyS (S : Finset V) (w : V) : ℝ :=
  ∑ f ∈ univ.filter (fun f => ((G.ends f).1 = w ∧ (G.ends f).2 ∈ S) ∨
    ((G.ends f).2 = w ∧ (G.ends f).1 ∈ S)), G.cap f

/-- The next scanned vertex: an unscanned vertex of maximum key. -/
def nextV (S : Finset V) (h : (univ \ S).Nonempty) : V :=
  ((univ \ S).exists_max_image (keyS G S) h).choose

/-- The scanned sets of the greedy scan. -/
def gS : ℕ → Finset V
  | 0 => ∅
  | i + 1 => if h : (univ \ gS i).Nonempty then insert (nextV G (gS i) h) (gS i) else gS i

lemma gS_mono {i j : ℕ} (hij : i ≤ j) : gS G i ⊆ gS G j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    rw [gS]; split_ifs
    · exact subset_insert _ _
    · exact le_rfl

lemma card_gS (i : ℕ) : (gS G i).card = min i (Fintype.card V) := by
  induction i with
  | zero => simp [gS]
  | succ i ih =>
    rw [gS]
    split_ifs with h
    · have hnot : nextV G (gS G i) h ∉ gS G i := by
        have h1 : nextV G (gS G i) h ∈ univ \ gS G i :=
          ((univ \ gS G i).exists_max_image (keyS G (gS G i)) h).choose_spec.1
        exact (mem_sdiff.1 h1).2
      rw [card_insert_of_notMem hnot, ih]
      have : (gS G i).card < Fintype.card V := by
        rw [← card_univ]; apply card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨subset_univ _, fun he => ?_⟩
        rw [he, sdiff_self] at h; simp at h
      omega
    · rw [ih]
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
      have := card_le_card h
      rw [card_univ] at this
      omega

lemma gS_univ : gS G (Fintype.card V) = univ := by
  apply eq_univ_of_card
  rw [card_gS]; simp

/-- The greedy order: the stage at which a vertex is scanned. -/
def gOrd (v : V) : ℕ := Nat.find (⟨Fintype.card V, by
    have := gS_univ G
    exact (gS_mono G (Nat.le_succ _)) (this ▸ mem_univ v)⟩ : ∃ i, v ∈ gS G (i + 1))

lemma gOrd_spec (v : V) : v ∈ gS G (gOrd G v + 1) := by
  unfold gOrd; exact Nat.find_spec (p := fun i => v ∈ gS G (i + 1)) _

lemma gOrd_min {v : V} {i : ℕ} (h : v ∈ gS G (i + 1)) : gOrd G v ≤ i := by
  unfold gOrd; exact Nat.find_min' (p := fun i => v ∈ gS G (i + 1)) _ h

lemma mem_gS_iff (v : V) (i : ℕ) : v ∈ gS G i ↔ gOrd G v < i := by
  constructor
  · intro h
    rcases i with _ | i
    · simp [gS] at h
    · exact Nat.lt_succ_of_le (gOrd_min G h)
  · intro h
    exact gS_mono G (by omega) (gOrd_spec G v)

/-- The vertex scanned at stage `i` is the greedy choice. -/
lemma eq_nextV {v : V} {i : ℕ} (hv : gOrd G v = i) :
    ∃ h : (univ \ gS G i).Nonempty, v = nextV G (gS G i) h := by
  have h1 : v ∈ gS G (i + 1) := (mem_gS_iff G v _).2 (by omega)
  have h2 : v ∉ gS G i := fun h => by have := (mem_gS_iff G v _).1 h; omega
  rw [gS] at h1
  split_ifs at h1 with h
  · refine ⟨h, ?_⟩
    rcases mem_insert.1 h1 with h3 | h3
    · exact h3
    · exact absurd h3 h2
  · exact absurd h1 h2

lemma key_gOrd (i : ℕ) (w : V) : key G (gOrd G) i w = keyS G (gS G i) w := by
  unfold key keyS ScannedNbr
  congr 1; ext f
  simp only [mem_filter, mem_univ, true_and, mem_gS_iff]

/-- **MA orderings exist.** -/
theorem exists_MAOrder : ∃ ord : V → ℕ, Function.Injective ord ∧ MAOrder G ord := by
  refine ⟨gOrd G, ?_, ?_⟩
  · intro v w hvw
    obtain ⟨h, hv⟩ := eq_nextV G (v := v) rfl
    obtain ⟨h', hw⟩ := eq_nextV G (v := w) hvw.symm
    rw [hv, hw]
  · intro i v w hv hw
    obtain ⟨h, rfl⟩ := eq_nextV G hv
    rw [key_gOrd, key_gOrd]
    have hwS : w ∈ univ \ gS G i := by
      simp only [mem_sdiff, mem_univ, true_and, mem_gS_iff]; omega
    exact ((univ \ gS G i).exists_max_image (keyS G (gS G i)) h).choose_spec.2 w hwS

end

end ExactMinCut.Section06

import Mathlib
import ExactMinCut.Graph.Matula

/-!
# Matula's three-approximation: the whole recursion

Paper reference: §6.2 ("apply Matula's linear-time unweighted three-approximation to `H(k)`
[9, Section 3.5] … `λ(H(k)) ≤ a_k ≤ 3λ(H(k))`").

`Graph/Matula.lean` proves one contraction step (`matula_step_MA`). Here the recursion is defined
and proved correct and terminating.

**Representation.** A multigraph `G` (loops and parallel edges allowed) is first *aggregated*
(`matAgg G`): one edge per unordered pair of distinct vertices, carrying the total capacity of the
parallel edges between them. The aggregate is simple and loopless and has the same capacity on every
cut (`cutCap_matAgg`), hence the same minimum cut. On the aggregate, with an MA ordering `ord` and
minimum degree `δ > 0`, the pairs with `h_e > δ/3` are contracted (`matW`, the quotient by their
connectivity) and the recursion continues on the contracted multigraph `matQ`.

* `MatulaRun G a` (inductive): `a` is a value returned by Matula's recursion on `G` (for any choice
  of MA ordering at every level): `0` if some vertex has degree `0`; otherwise `δ` if the
  contraction leaves one vertex, else `min δ a_Q` with `a_Q` returned on the contracted graph.
* `matulaRun_correct`: every returned value satisfies `λ ≤ a ≤ 3λ`.
* `matulaRun_exists` (termination): every multigraph with at least two vertices has a run; each
  contraction strictly decreases the number of vertices, because some pair has `h_e > δ/3`
  (the uncontracted capacity is at most `(n−1)δ/3 < nδ/2 ≤` total capacity).
* `matula_three_approx`: hence for every multigraph with `n ≥ 2` vertices there is a returned value
  `a`, and every returned value satisfies `λ ≤ a ≤ 3λ`.

The linear-time implementation (bucket MA ordering) on the machine model is not formalized here.
-/

namespace ExactMinCut.Graph

open Finset Classical ExactMinCut.Section06 ExactMinCut.Section08

noncomputable section

/-! ### Aggregation -/

section Agg

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A rank on vertices (injective). -/
def matRk (v : V) : ℕ := (Fintype.equivFin V v : ℕ)

lemma matRk_inj : Function.Injective (matRk (V := V)) := fun _ _ h =>
  (Fintype.equivFin V).injective (Fin.ext h)

/-- Unordered pairs of distinct vertices, listed with increasing rank. -/
abbrev MatAE (V : Type) [Fintype V] [DecidableEq V] := {p : V × V // matRk p.1 < matRk p.2}

/-- The sorted pair of two endpoints (`none` for a loop). -/
def matSort (a b : V) : Option (MatAE V) :=
  if h : matRk a < matRk b then some ⟨(a, b), h⟩
  else if h' : matRk b < matRk a then some ⟨(b, a), h'⟩ else none

variable (G : Multigraph V E)

/-- **The aggregated multigraph**: one edge per unordered pair. -/
def matAgg : Multigraph V (MatAE V) where
  ends p := p.1
  cap p := ∑ e ∈ univ.filter (fun e => matSort (G.ends e).1 (G.ends e).2 = some p), G.cap e
  cap_nonneg _ := sum_nonneg fun e _ => G.cap_nonneg e

lemma matAgg_loopless : ∀ p, ((matAgg G).ends p).1 ≠ ((matAgg G).ends p).2 := by
  intro p h
  have := p.2
  simp only [matAgg] at h
  rw [h] at this
  exact lt_irrefl _ this

lemma matAgg_simple : Simple (matAgg G) := by
  intro p q h
  simp only [matAgg] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · have hp := p.2; have hq := q.2
    rw [h1, h2] at hp
    exact absurd (lt_trans hp hq) (lt_irrefl _)

lemma matSort_crosses {a b : V} {p : MatAE V} (h : matSort a b = some p) (S : Finset V) :
    ((a ∈ S) ≠ (b ∈ S)) ↔ ((p.1.1 ∈ S) ≠ (p.1.2 ∈ S)) := by
  unfold matSort at h
  split_ifs at h with h1 h2
  · cases h; rfl
  · cases h; exact ⟨fun h => fun h' => h h'.symm, fun h => fun h' => h h'.symm⟩

lemma matSort_isSome {a b : V} (hab : a ≠ b) : ∃ p, matSort a b = some p := by
  unfold matSort
  have hne : matRk a ≠ matRk b := fun h => hab (matRk_inj h)
  split_ifs with h1 h2
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact absurd (lt_or_gt_of_ne hne) (by push Not; exact ⟨not_lt.1 h1, not_lt.1 h2⟩)

/-- **Aggregation preserves every cut capacity.** -/
theorem cutCap_matAgg (S : Finset V) : (matAgg G).cutCap S = G.cutCap S := by
  unfold Multigraph.cutCap Multigraph.capOf
  set g : E → Option (MatAE V) := fun e => matSort (G.ends e).1 (G.ends e).2
  set t : Finset (Option (MatAE V)) := ((matAgg G).boundary S).map Function.Embedding.some
  have hmaps : ∀ e ∈ G.boundary S, g e ∈ t := by
    intro e he
    have hc : G.Crosses S e := (mem_filter.1 he).2
    have hab : (G.ends e).1 ≠ (G.ends e).2 := fun h => hc (by rw [h])
    obtain ⟨p, hp⟩ := matSort_isSome hab
    exact mem_map.2 ⟨p, mem_filter.2 ⟨mem_univ _, (matSort_crosses hp S).1 hc⟩, hp.symm⟩
  rw [← sum_fiberwise_of_maps_to hmaps, sum_map]
  refine sum_congr rfl fun p hp => ?_
  simp only [matAgg]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [mem_filter, mem_univ, true_and, Function.Embedding.some_apply]
  constructor
  · intro he
    exact ⟨mem_filter.2 ⟨mem_univ _, (matSort_crosses he S).2 (mem_filter.1 hp).2⟩, he⟩
  · exact fun h => h.2

theorem minCut_matAgg : (matAgg G).minCut = G.minCut := by
  unfold Multigraph.minCut
  split_ifs with h
  · congr 1; funext S; exact cutCap_matAgg G S
  · rfl

/-- **Handshake** for the aggregate: `∑_v deg v = 2 · total capacity`. -/
theorem sum_degree_matAgg : ∑ v, (matAgg G).cutCap {v} = 2 * ∑ p, (matAgg G).cap p := by
  unfold Multigraph.cutCap Multigraph.capOf Multigraph.boundary
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hne : p.1.1 ≠ p.1.2 := fun h => by have := p.2; rw [h] at this; exact lt_irrefl _ this
  have hcr : ∀ v, (matAgg G).Crosses {v} p ↔ v = p.1.1 ∨ v = p.1.2 := by
    intro v
    simp only [Multigraph.Crosses, matAgg, mem_singleton]
    constructor
    · intro h; by_contra hc; push Not at hc
      exact h (by rw [eq_iff_iff]; exact ⟨fun h1 => absurd h1.symm hc.1,
        fun h2 => absurd h2.symm hc.2⟩)
    · rintro (rfl | rfl)
      · intro h; exact hne (((eq_iff_iff.1 h).1 rfl).symm)
      · intro h; exact hne ((eq_iff_iff.1 h).2 rfl)
  rw [← sum_filter, show univ.filter (fun v => (matAgg G).Crosses {v} p) = {p.1.1, p.1.2} by
    ext v; simp [hcr]]
  rw [sum_pair hne]; ring

end Agg

/-! ### One level of the recursion -/

section Level

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E) (δ : ℝ) (ord : V → ℕ)

/-- The contracted pairs `h_e > δ/3` of the aggregate. -/
def matX : Finset (MatAE V) := univ.filter fun p => δ / 3 < hi (matAgg G) ord p

/-- Connectivity by the contracted pairs. -/
def matSetoid : Setoid V where
  r u v := (matAgg G).Joined (matX G δ ord) u v
  iseqv := ⟨fun u => joined_refl _ _ u, fun h => joined_symm _ h, fun h1 h2 => joined_trans _ h1 h2⟩

/-- The contracted vertex type. -/
abbrev matW := Quotient (matSetoid G δ ord)

/-- The contracted multigraph. -/
def matQ : Multigraph (matW G δ ord) (MatAE V) :=
  (matAgg G).quotient (Quotient.mk (matSetoid G δ ord))

/-- `δ` is the minimum degree. -/
def IsMinDeg : Prop := (∃ v, G.cutCap {v} = δ) ∧ ∀ v, δ ≤ G.cutCap {v}

end Level

/-! ### The recursion -/

/-- `MatulaRun G a`: `a` is a value returned by Matula's recursion on `G`. -/
inductive MatulaRun : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E],
    Multigraph V E → ℝ → Prop
  | isolated {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : Multigraph V E) (hn : 1 < Fintype.card V) (v : V) (h0 : G.cutCap {v} = 0) :
      MatulaRun G 0
  | single {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : Multigraph V E) (hn : 1 < Fintype.card V) (δ : ℝ) (hδ : IsMinDeg G δ) (hpos : 0 < δ)
      (ord : V → ℕ) (hinj : Function.Injective ord) (hMA : MAOrder (matAgg G) ord)
      (hW : ¬1 < Fintype.card (matW G δ ord)) :
      MatulaRun G δ
  | step {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : Multigraph V E) (hn : 1 < Fintype.card V) (δ : ℝ) (hδ : IsMinDeg G δ) (hpos : 0 < δ)
      (ord : V → ℕ) (hinj : Function.Injective ord) (hMA : MAOrder (matAgg G) ord)
      (hW : 1 < Fintype.card (matW G δ ord)) (aQ : ℝ) (hrec : MatulaRun (matQ G δ ord) aQ) :
      MatulaRun G (min δ aQ)

/-- **Correctness**: every value returned by the recursion satisfies `λ ≤ a ≤ 3λ`. -/
theorem matulaRun_correct {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Multigraph V E} {a : ℝ} (h : MatulaRun G a) : G.minCut ≤ a ∧ a ≤ 3 * G.minCut := by
  induction h with
  | isolated G hn v h0 =>
    have h1 := minCut_le_degree (G := G) hn v
    have h2 := G.minCut_nonneg
    constructor <;> linarith
  | single G hn δ hδ hpos ord hinj hMA hW =>
    have hδA : ∃ v, (matAgg G).cutCap {v} = δ := by
      obtain ⟨v, hv⟩ := hδ.1; exact ⟨v, by rw [cutCap_matAgg]; exact hv⟩
    have hstep := (matula_step_MA (G := matAgg G) hinj (matAgg_loopless G) (matAgg_simple G) hMA
      hpos hδA (π := Quotient.mk (matSetoid G δ ord)) Quotient.mk_surjective
      (fun u v huv => Quotient.exact huv) hn (aQ := δ) (fun h => absurd h hW)).1
    rw [ite_eq_right hW, minCut_matAgg] at hstep
    exact hstep
  | step G hn δ hδ hpos ord hinj hMA hW aQ hrec ih =>
    have hδA : ∃ v, (matAgg G).cutCap {v} = δ := by
      obtain ⟨v, hv⟩ := hδ.1; exact ⟨v, by rw [cutCap_matAgg]; exact hv⟩
    have hstep := (matula_step_MA (G := matAgg G) hinj (matAgg_loopless G) (matAgg_simple G) hMA
      hpos hδA (π := Quotient.mk (matSetoid G δ ord)) Quotient.mk_surjective
      (fun u v huv => Quotient.exact huv) hn (aQ := aQ) (fun _ => ih)).1
    rw [ite_eq_left hW, minCut_matAgg] at hstep
    exact hstep

/-- Each contraction removes at least one vertex. -/
theorem card_matW_lt {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (hn : 1 < Fintype.card V) {δ : ℝ} (hδ : IsMinDeg G δ) (hpos : 0 < δ)
    {ord : V → ℕ} (hinj : Function.Injective ord) :
    Fintype.card (matW G δ ord) < Fintype.card V := by
  have : Nonempty V := ⟨(Fintype.exists_pair_of_one_lt_card hn).choose⟩
  -- some aggregated pair is contracted
  obtain ⟨p, hp⟩ : ∃ p, δ / 3 < hi (matAgg G) ord p := by
    by_contra hno
    push Not at hno
    have hlight := contracted_light (G := matAgg G) hinj (matAgg_loopless G) (matAgg_simple G)
      (k := δ / 3) (by positivity)
    have hall : univ.filter (fun e => ¬δ / 3 < hi (matAgg G) ord e) = univ :=
      filter_true_of_mem fun e _ => not_lt.2 (hno e)
    rw [hall] at hlight
    have hdeg := sum_degree_matAgg G
    have hlow : (Fintype.card V : ℝ) * δ ≤ ∑ v, (matAgg G).cutCap {v} := by
      calc (Fintype.card V : ℝ) * δ = ∑ _v : V, δ := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ ∑ v, (matAgg G).cutCap {v} :=
            sum_le_sum fun v _ => by rw [cutCap_matAgg]; exact hδ.2 v
    have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    nlinarith
  -- its distinct endpoints are identified
  have hne : p.1.1 ≠ p.1.2 := matAgg_loopless G p
  refine Fintype.card_lt_of_surjective_not_injective (Quotient.mk (matSetoid G δ ord))
    Quotient.mk_surjective fun hinj' => hne (hinj' ?_)
  apply Quotient.sound
  show (matAgg G).Joined (matX G δ ord) p.1.1 p.1.2
  exact joined_of_mem (matAgg G) (mem_filter.2 ⟨mem_univ _, hp⟩)

/-- **Termination**: every multigraph with at least two vertices has a run. -/
theorem matulaRun_exists : ∀ (n : ℕ) (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : Multigraph V E), Fintype.card V = n → 1 < n → ∃ a, MatulaRun G a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V E _ _ _ _ G hcard hn
    have hn' : 1 < Fintype.card V := hcard ▸ hn
    have hne : (univ : Finset V).Nonempty :=
      ⟨(Fintype.exists_pair_of_one_lt_card hn').choose, mem_univ _⟩
    obtain ⟨v0, -, hv0⟩ := exists_mem_eq_inf' hne fun v => G.cutCap {v}
    set δ := univ.inf' hne fun v => G.cutCap {v}
    have hδ : IsMinDeg G δ := ⟨⟨v0, hv0.symm⟩, fun v => inf'_le _ (mem_univ v)⟩
    have hδ0 : 0 ≤ δ := by rw [hv0]; exact G.cutCap_nonneg _
    rcases eq_or_lt_of_le hδ0 with h0 | hpos
    · exact ⟨0, MatulaRun.isolated G hn' v0 (by rw [← hv0, ← h0])⟩
    · obtain ⟨ord, hinj, hMA⟩ := exists_MAOrder (matAgg G)
      by_cases hW : 1 < Fintype.card (matW G δ ord)
      · have hlt := card_matW_lt G hn' hδ hpos hinj
        obtain ⟨aQ, hQ⟩ := ih _ (hcard ▸ hlt) (matW G δ ord) (MatAE V) (matQ G δ ord) rfl hW
        exact ⟨_, MatulaRun.step G hn' δ hδ hpos ord hinj hMA hW aQ hQ⟩
      · exact ⟨δ, MatulaRun.single G hn' δ hδ hpos ord hinj hMA hW⟩

/-- **Matula's three-approximation.** For every multigraph with at least two vertices the
recursion returns a value, and every returned value `a` satisfies `λ ≤ a ≤ 3λ`. -/
theorem matula_three_approx {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (hn : 1 < Fintype.card V) :
    (∃ a, MatulaRun G a) ∧ ∀ a, MatulaRun G a → G.minCut ≤ a ∧ a ≤ 3 * G.minCut :=
  ⟨matulaRun_exists _ V E G rfl hn, fun _ h => matulaRun_correct h⟩

end

end ExactMinCut.Graph

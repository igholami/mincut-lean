import Mathlib
import ExactMinCut.Graph.MaxSpanningTree
import ExactMinCut.Section08.Lemma_8_4

/-!
# Kruskal's algorithm and the ordered maximum spanning tree

Paper reference: §8.3, proof of Lemma 8.4: "Compute an MST of the event graph under its distinct
total keys … Kruskal's characterization shows that its ordinary edges are precisely the first
partition's accepted occurrences … Uniqueness of the ordered MST means these private bits affect
work but do not change any forest."

* `kruskal l`: the greedy pass over the list `l` (insert an edge iff its endpoints are not yet
  joined).
* `joined_kruskal`: the pass has the connectivity of all of `l`.
* `mem_kruskal_iff`: for `l` in strictly decreasing weight order, `e` is selected iff `e ∈ l` and
  its endpoints are not joined by heavier edges of `l`.
* `kruskal_eq_maxST`: **any** maximum spanning tree inside the edges of `l` (e.g. the output of the
  Karger–Klein–Tarjan algorithm, whatever its private random bits) equals the Kruskal pass.
  (Minimum spanning trees under keys are maximum spanning trees under negated keys.)
-/

namespace ExactMinCut.Graph

open Finset Classical ExactMinCut.Section08

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Multigraph V E)

/-- One greedy step. -/
def kstepE (F : Finset E) (e : E) : Finset E :=
  if G.Joined F (G.ends e).1 (G.ends e).2 then F else insert e F

/-- The Kruskal pass over a list. -/
def kruskal (l : List E) : Finset E := l.foldl (kstepE G) ∅

lemma kruskal_snoc (l : List E) (e : E) : kruskal G (l ++ [e]) = kstepE G (kruskal G l) e := by
  simp [kruskal, List.foldl_append]

/-- The pass has the connectivity of the whole list. -/
theorem joined_kruskal (l : List E) (u v : V) :
    G.Joined (kruskal G l) u v ↔ G.Joined l.toFinset u v := by
  induction l using List.reverseRecOn generalizing u v with
  | nil => simp [kruskal]
  | append_singleton l e ih =>
    have hset : (l ++ [e]).toFinset = insert e l.toFinset := by ext; simp
    rw [kruskal_snoc, hset]
    unfold kstepE
    split_ifs with hj
    · rw [joined_insert_iff_of_joined G ((ih _ _).1 hj)]
      exact ih u v
    · exact joined_insert_congr G ih e u v

lemma kruskal_subset (l : List E) : kruskal G l ⊆ l.toFinset := by
  induction l using List.reverseRecOn with
  | nil => simp [kruskal]
  | append_singleton l e ih =>
    have hsub : l.toFinset ⊆ (l ++ [e]).toFinset := fun x hx => by
      simp only [List.mem_toFinset, List.mem_append] at hx ⊢; exact Or.inl hx
    rw [kruskal_snoc]
    unfold kstepE
    split_ifs
    · exact ih.trans hsub
    · exact insert_subset (by simp) (ih.trans hsub)

variable {G}

/-- **Kruskal selection rule.** For a list in strictly decreasing weight order, an edge is selected
iff it occurs and its endpoints are not joined by heavier listed edges. -/
theorem mem_kruskal_iff {w : E → ℝ} {l : List E} (hl : l.Pairwise fun a b => w b < w a) (e : E) :
    e ∈ kruskal G l ↔
      e ∈ l ∧ ¬G.Joined (l.toFinset.filter fun f => w e < w f) (G.ends e).1 (G.ends e).2 := by
  induction l using List.reverseRecOn generalizing e with
  | nil => simp [kruskal]
  | append_singleton l a ih =>
    rw [List.pairwise_append] at hl
    obtain ⟨hl, -, hla⟩ := hl
    have hla' : ∀ x ∈ l, w a < w x := fun x hx => hla x hx a (List.mem_singleton_self a)
    have ha : a ∉ l := fun h => lt_irrefl _ (hla' a h)
    rw [kruskal_snoc]
    by_cases hea : e = a
    · subst hea
      have hset : ((l ++ [e]).toFinset.filter fun f => w e < w f) = l.toFinset := by
        ext x
        simp only [mem_filter, List.mem_toFinset, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨hx | rfl, hlt⟩
          · exact hx
          · exact absurd hlt (lt_irrefl _)
        · intro hx; exact ⟨Or.inl hx, hla' x hx⟩
      rw [hset, ← joined_kruskal G l]
      have heK : e ∉ kruskal G l := fun h => ha (List.mem_toFinset.1 (kruskal_subset G l h))
      unfold kstepE
      split_ifs with hj
      · simp [heK, hj]
      · simp [hj]
    · have hstep : e ∈ kstepE G (kruskal G l) a ↔ e ∈ kruskal G l := by
        unfold kstepE; split_ifs
        · rfl
        · rw [mem_insert]; exact ⟨fun h => h.resolve_left hea, Or.inr⟩
      rw [hstep, ih hl e]
      have hmem : e ∈ l ++ [a] ↔ e ∈ l := by simp [hea]
      rw [hmem]
      refine and_congr_right fun he => ?_
      have hset : ((l ++ [a]).toFinset.filter fun f => w e < w f) =
          l.toFinset.filter fun f => w e < w f := by
        ext x
        simp only [mem_filter, List.mem_toFinset, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨hx | rfl, hlt⟩
          · exact ⟨hx, hlt⟩
          · exact absurd (hla' e he) (not_lt.2 hlt.le)
        · rintro ⟨hx, hlt⟩; exact ⟨Or.inl hx, hlt⟩
      rw [hset]

/-- Strictly decreasing weights are distinct. -/
lemma injOn_of_pairwise {w : E → ℝ} {l : List E} (hl : l.Pairwise fun a b => w b < w a) :
    ∀ x ∈ l, ∀ y ∈ l, w x = w y → x = y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    intro x hx y hy hxy
    rcases List.mem_cons.1 hx with hx' | hx' <;> rcases List.mem_cons.1 hy with hy' | hy'
    · rw [hx', hy']
    · rw [hx'] at hxy; exact absurd hxy (ne_of_gt (hl.1 y hy'))
    · rw [hy'] at hxy; exact absurd hxy (ne_of_lt (hl.1 x hx'))
    · exact ih hl.2 x hx' y hy' hxy

/-- **Ordered MST = Kruskal pass.** For a list in strictly decreasing weight order, every maximum
spanning tree inside its edges equals the Kruskal pass. -/
theorem kruskal_eq_maxST {w : E → ℝ} {l : List E} (hl : l.Pairwise fun a b => w b < w a)
    {T : Finset E} (hT : G.IsMaxSTOn l.toFinset w T) : T = kruskal G l := by
  have hw : Set.InjOn w l.toFinset := fun x hx y hy hxy =>
    injOn_of_pairwise hl x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy) hxy
  ext e
  by_cases he : e ∈ l
  · rw [mem_maxST_iff hT hw (List.mem_toFinset.2 he), mem_kruskal_iff hl]
    exact ⟨fun h => ⟨he, h⟩, fun h => h.2⟩
  · constructor
    · intro h; exact absurd (List.mem_toFinset.1 (hT.1 h)) he
    · intro h; exact absurd (List.mem_toFinset.1 (kruskal_subset G l h)) he

end

end ExactMinCut.Graph

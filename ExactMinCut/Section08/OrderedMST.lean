import Mathlib
import ExactMinCut.Graph.Kruskal

/-!
# The ordered MST of the event graph is the Kruskal pass (Lemma 8.4, MST identification)

Paper reference: §8.3, proof of Lemma 8.4: "Compute an MST of the event graph under its distinct
total keys and call it `B₁`. Kruskal's characterization shows that its ordinary edges are precisely
the first partition's accepted occurrences … Uniqueness of the ordered MST means these private bits
affect work but do not change any forest or its probability law."

`Lemma_8_4.lean` analyses the passes as greedy (Kruskal) passes over the event list in key order.
Here the event graph has one edge per event (`eventGraph`, indexed by positions `Fin l.length`;
position order is the key order), and:

* `pass_eq_image_kruskal`: the pass forest is the image of the Kruskal pass of the event graph;
* `ordered_mst_eq_pass`: **any** minimum spanning tree of the event graph under the key order
  (i.e. maximum under negated positions), whatever algorithm and private randomness produced it,
  maps onto exactly the forest of the pass.
-/

namespace ExactMinCut.Section08

open Finset Classical ExactMinCut.Graph

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (G : Graph.Multigraph V E)

/-- The original edge of an event. -/
def Event.edge : Event E → E
  | .tree e => e
  | .occ e => e

/-- The multigraph with one edge per index, pulled back along `f`. -/
def pullback {ι : Type*} (f : ι → E) : Graph.Multigraph V ι where
  ends i := G.ends (f i)
  cap i := G.cap (f i)
  cap_nonneg i := G.cap_nonneg (f i)

lemma joined_pullback {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → E) (S : Finset ι)
    (u v : V) : (pullback G f).Joined S u v ↔ G.Joined (S.image f) u v := by
  constructor
  · intro h
    induction h with
    | refl => exact joined_refl G _ _
    | tail _ hab ih =>
      obtain ⟨i, hi, hends⟩ := hab
      refine joined_trans G ih ?_
      have hj := joined_of_mem G (mem_image_of_mem f hi)
      rcases hends with h | h
      · rw [show G.ends (f i) = _ from h] at hj; exact hj
      · rw [show G.ends (f i) = _ from h] at hj; exact joined_symm G hj
  · intro h
    induction h with
    | refl => exact joined_refl _ _ _
    | tail _ hab ih =>
      obtain ⟨e, he, hends⟩ := hab
      obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      refine joined_trans _ ih ?_
      have hj := joined_of_mem (pullback G f) hi
      rcases hends with h | h
      · rw [show (pullback G f).ends i = G.ends (f i) from rfl, h] at hj; exact hj
      · rw [show (pullback G f).ends i = G.ends (f i) from rfl, h] at hj
        exact joined_symm _ hj

lemma kstep_fst (s : Finset E × List (Event E)) (ev : Event E) :
    (kstep G s ev).1 = kstepE G s.1 ev.edge := by
  cases ev with
  | tree e =>
    simp only [kstep, kstepE, Event.edge]
    by_cases h : G.Joined s.1 (G.ends e).1 (G.ends e).2 <;> simp [h]
  | occ e =>
    simp only [kstep, kstepE, Event.edge]
    by_cases h : G.Joined s.1 (G.ends e).1 (G.ends e).2 <;> simp [h]

/-- The pass forest is the image of the Kruskal pass of the pulled-back graph. -/
theorem pass_eq_image_kruskal {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → Event E)
    (js : List ι) :
    (pass G (js.map g)).1 = (kruskal (pullback G (Event.edge ∘ g)) js).image (Event.edge ∘ g) := by
  induction js using List.reverseRecOn with
  | nil => simp [pass, kruskal]
  | append_singleton js j ih =>
    rw [List.map_append, List.map_singleton, pass, List.foldl_append, ← pass, List.foldl_cons,
      List.foldl_nil, kstep_fst, kruskal_snoc, ih]
    unfold kstepE
    have hj := joined_pullback G (Event.edge ∘ g)
      (kruskal (pullback G (Event.edge ∘ g)) js) (G.ends ((Event.edge ∘ g) j)).1
      (G.ends ((Event.edge ∘ g) j)).2
    have hends : (pullback G (Event.edge ∘ g)).ends j = G.ends ((Event.edge ∘ g) j) := rfl
    rw [hends]
    by_cases hJ : G.Joined ((kruskal (pullback G (Event.edge ∘ g)) js).image (Event.edge ∘ g))
        (G.ends ((Event.edge ∘ g) j)).1 (G.ends ((Event.edge ∘ g) j)).2
    · have hJ' := hj.2 hJ
      simp only [Function.comp_apply] at hJ
      simp only [hJ, hJ', ite_true]
    · have hJ' : ¬(pullback G (Event.edge ∘ g)).Joined (kruskal (pullback G (Event.edge ∘ g)) js)
          (G.ends ((Event.edge ∘ g) j)).1 (G.ends ((Event.edge ∘ g) j)).2 := fun h => hJ (hj.1 h)
      simp only [Function.comp_apply] at hJ hJ'
      simp only [hJ, hJ', ite_false, image_insert, Function.comp_apply]

/-- The event graph of a list: one edge per position. -/
def eventGraph (l : List (Event E)) : Graph.Multigraph V (Fin l.length) :=
  pullback G (Event.edge ∘ l.get)

/-- **Ordered MST = pass.** Any minimum spanning tree `B` of the event graph under the position
(key) order — formally a maximum spanning tree for the weights `-position` — has image exactly the
pass forest. -/
theorem ordered_mst_eq_pass (l : List (Event E)) {B : Finset (Fin l.length)}
    (hB : (eventGraph G l).IsMaxST (fun i => -(i : ℝ)) B) :
    B.image (Event.edge ∘ l.get) = (pass G l).1 := by
  have hl : (List.finRange l.length).Pairwise
      fun (a b : Fin l.length) => -((b : ℕ) : ℝ) < -((a : ℕ) : ℝ) := by
    refine (List.pairwise_lt_finRange l.length).imp fun {a b} hab => ?_
    have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hab
    linarith
  have hset : (List.finRange l.length).toFinset = (univ : Finset (Fin l.length)) := by
    ext; simp
  have hB' : (eventGraph G l).IsMaxSTOn (List.finRange l.length).toFinset
      (fun i => -((i : ℕ) : ℝ)) B := by
    rw [hset]; exact IsMaxST.on hB
  rw [kruskal_eq_maxST hl hB']
  have := pass_eq_image_kruskal G l.get (List.finRange l.length)
  rw [List.map_get_finRange] at this
  rw [this]; rfl

end

end ExactMinCut.Section08
